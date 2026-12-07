/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Heller86RandomCodingOracleCore
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Relativized `BPP`–`EXP` Collapse, Separation, and Sharpness Theorems (Heller 1986)

This module proves the flagship relativization barriers of Hans Heller,
*"On relativized exponential and probabilistic complexity classes"*,
*Information and Control* 71(3):231–243 (December 1986),
`doi:10.1016/s0019-9958(86)80012-2`, over the concrete clocked oracle machine model
(`PNP.Heller86RelBPPAndExpCore`) and priority-freezing majority-block oracles
(`PNP.Heller86RandomCodingOracleCore`).

## Core Results

1. **Relativized Sipser–Gács–Lautemann (`BPP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A}` for EVERY oracle `A`):**
   - Generating-function majority amplification (`majority_error_bound_nat`, `lautemann_amp_ineq`),
     XOR-shift covering existence and obstruction (`exists_covering_shifts_of_large`,
     `no_covering_shifts_of_small`), `relativized_lautemann_shift_covering`,
     `inBPPA_subset_inSigma2PA`, `inBPPA_subset_inPi2PA`,
     `inBPPA_subset_inSigma2PA_inter_inPi2PA`, and `inBPPA_subset_inEXPA`.
2. **Concrete 1-Query `BPP^A` Decider for `MajLang A` & Separation Oracle `sepOracle`:**
   - Explicit total computable 1-query `OracleProgram` (`majLangProgram`) proving
     `majLang_mem_inBPPA_of_promise` for every oracle satisfying the `3/4`-vs-`1/4` block promise.
   - **Flagship Separation (`heller86_oracle_bpp_not_in_np_union_conp`):**
     `∃ A_sep, (∃ L, InBPPA A_sep L ∧ ¬ InNPA A_sep L ∧ ¬ InCoNPA A_sep L) ∧
      (∀ L, InBPPA A_sep L → InSigma2PA A_sep L ∧ InPi2PA A_sep L)` witnessed by `sepOracle`.
3. **Flagship Exponential Collapse + Simultaneous Separation (`hellerOracle`):**
   - Concrete 1-query computable `BPP^{hellerOracle}` decoder for EVERY `NEXP^{hellerOracle}`
     language (`nexp_subset_bpp_hellerOracle`), proving `heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp`:
     `BPP^{hellerOracle} = Σ_2^{P,hellerOracle} = Π_2^{P,hellerOracle} = EXP^{hellerOracle} =
      NEXP^{hellerOracle}` WHILE SIMULTANEOUSLY
     `MajLang hellerOracle ∈ BPP^{hellerOracle} \ (NP^{hellerOracle} ∪ co-NP^{hellerOracle})`!
4. **Tight Relativization Boundaries & Kernel-Checked `n = 4` `decide` Witnesses:**
   - `heller86_tight_relativization_boundaries`, concrete `n = 4` (`16` strings, `q = 3 < 4`)
     adversary witnesses proved strictly by `decide` (including exhaustive verification over all
     `4096` triples in `Fin 16 × Fin 16 × Fin 16`), and `16`-query exact-counting sharpness.
-/

namespace PNP.Heller86

/-! ## Section 1: Relativized Sipser–Gács–Lautemann (`BPP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A}`) -/

/-- Generating-function majority amplification bound over finite trial tuples:
if at most `1/3` of base outcomes are `bad`, then at most `(8/9)^s` of `(2*s)`-tuples hit
`bad` at least `s` times. -/
theorem majority_error_bound_nat (N s : ℕ) (bad : Fin N → Bool)
    (hbad : 3 * (Finset.univ.filter (fun a : Fin N => bad a = true)).card ≤ N) :
    9 ^ s * (Finset.univ.filter (fun c : Fin (2 * s) → Fin N =>
      s ≤ (Finset.univ.filter (fun i : Fin (2 * s) => bad (c i) = true)).card)).card ≤
      8 ^ s * N ^ (2 * s) := by
  let w : Fin N → ℕ := fun a => if bad a then 2 else 1
  let B := Finset.univ.filter (fun a : Fin N => bad a = true)
  let T := Finset.univ.filter (fun c : Fin (2 * s) → Fin N =>
    s ≤ (Finset.univ.filter (fun i : Fin (2 * s) => bad (c i) = true)).card)
  have hsumW : ∑ a : Fin N, w a = N + B.card := by
    have hsplit : ∑ a : Fin N, w a = ∑ a : Fin N, (1 + if bad a = true then 1 else 0) :=
      Finset.sum_congr rfl fun a _ => by cases h : bad a <;> simp [w, h]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ,
      Fintype.card_fin, mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const_nat (fun _ _ => rfl), mul_one]
  have hprod : ∑ c : Fin (2 * s) → Fin N, ∏ i : Fin (2 * s), w (c i) = (N + B.card) ^ (2 * s) := by
    rw [← Fintype.prod_sum]
    simp [hsumW]
  have hterm : ∀ c : Fin (2 * s) → Fin N,
      ∏ i : Fin (2 * s), w (c i) =
        2 ^ (Finset.univ.filter (fun i : Fin (2 * s) => bad (c i) = true)).card := by
    intro c
    have h1 : ∏ i : Fin (2 * s), w (c i) =
        ∏ i : Fin (2 * s), (if bad (c i) = true then (2 : ℕ) else 1) :=
      Finset.prod_congr rfl fun i _ => by cases h : bad (c i) <;> simp [w, h]
    rw [h1, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hmarkov : 2 ^ s * T.card ≤ (N + B.card) ^ (2 * s) := by
    calc
      2 ^ s * T.card = ∑ _c ∈ T, 2 ^ s := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), mul_comm]
      _ ≤ ∑ c ∈ T, ∏ i : Fin (2 * s), w (c i) := by
        refine Finset.sum_le_sum fun c hc => ?_
        rw [hterm c]
        exact Nat.pow_le_pow_right (by omega) (Finset.mem_filter.mp hc).2
      _ ≤ ∑ c : Fin (2 * s) → Fin N, ∏ i : Fin (2 * s), w (c i) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = (N + B.card) ^ (2 * s) := hprod
  have hmul3 : 3 * (N + B.card) ≤ 4 * N := by
    have hB : 3 * B.card ≤ N := hbad
    omega
  have hpow3 : 3 ^ (2 * s) * (2 ^ s * T.card) ≤ (4 * N) ^ (2 * s) := by
    calc
      3 ^ (2 * s) * (2 ^ s * T.card) ≤ 3 ^ (2 * s) * (N + B.card) ^ (2 * s) :=
        Nat.mul_le_mul_left _ hmarkov
      _ = (3 * (N + B.card)) ^ (2 * s) := (Nat.mul_pow _ _ _).symm
      _ ≤ (4 * N) ^ (2 * s) := Nat.pow_le_pow_left hmul3 _
  have hL : 3 ^ (2 * s) * (2 ^ s * T.card) = 2 ^ s * (9 ^ s * T.card) := by
    rw [pow_mul, show (3 : ℕ) ^ 2 = 9 by norm_num]; ring
  have hR : (4 * N) ^ (2 * s) = 2 ^ s * (8 ^ s * N ^ (2 * s)) := by
    rw [Nat.mul_pow, pow_mul 4 2 s, show (4 : ℕ) ^ 2 = 2 * 8 by norm_num, Nat.mul_pow]; ring
  rw [hL, hR] at hpow3
  exact Nat.le_of_mul_le_mul_left hpow3 (Nat.pos_of_ne_zero (by positivity))

/-- Exact amplification arithmetic: for `s = 8 * (r + 10)`, `(16 * (r + 10) * r + 1) * 8^s < 9^s`. -/
theorem lautemann_amp_ineq (r : ℕ) :
    (16 * (r + 10) * r + 1) * 8 ^ (8 * (r + 10)) < 9 ^ (8 * (r + 10)) := by
  have hpoly : 16 * (r + 10) * r + 1 < 2 ^ (r + 10) := by
    induction r with
    | zero => norm_num
    | succ r ih =>
      have h1 : 2 ^ (r + 1 + 10) = 2 * 2 ^ (r + 10) := by
        rw [show r + 1 + 10 = (r + 10) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have h2 : 1024 ≤ 2 ^ (r + 10) := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 10 ≤ r + 10 by omega)
        simpa using this
      nlinarith
  have h89 : 2 * 8 ^ 8 < 9 ^ 8 := by norm_num
  have hpow : 2 ^ (r + 10) * 8 ^ (8 * (r + 10)) < 9 ^ (8 * (r + 10)) := by
    calc
      2 ^ (r + 10) * 8 ^ (8 * (r + 10)) = (2 * 8 ^ 8) ^ (r + 10) := by
        rw [Nat.mul_pow, ← pow_mul]
      _ < (9 ^ 8) ^ (r + 10) := Nat.pow_lt_pow_left h89 (by omega)
      _ = 9 ^ (8 * (r + 10)) := (pow_mul 9 8 (r + 10)).symm
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpoly (by positivity)) (le_of_lt hpow)

/-- Exact XOR-shift covering existence: if `S ⊆ allWordsOfLen m` satisfies
`2 ^ m * (2 ^ m - |S|) ^ k < (2 ^ m) ^ k`, then `k` shifts cover all of `allWordsOfLen m`. -/
theorem exists_covering_shifts_of_large {m k : ℕ} {S : Finset Word}
    (hS : S ⊆ allWordsOfLen m) (hcard : 2 ^ m * (2 ^ m - S.card) ^ k < (2 ^ m) ^ k) :
    ∃ shifts : Fin k → Word, (∀ j, (shifts j).length = m) ∧
      ∀ z ∈ allWordsOfLen m, ∃ j, xorWord z (shifts j) ∈ S := by
  classical
  let Dom := Fin (2 ^ m)
  let good (z : Dom) (s : Dom) : Bool := decide (xorWord (wordOfFin m z) (wordOfFin m s) ∈ S)
  have hBadCount : ∀ z : Dom,
      (Finset.univ.filter (fun s : Dom => good z s = false)).card = 2 ^ m - S.card := by
    intro z
    have hGoodCard : (Finset.univ.filter (fun s : Dom => good z s = true)).card = S.card := by
      refine Finset.card_bij (fun s _ => xorWord (wordOfFin m z) (wordOfFin m s)) ?_ ?_ ?_
      · intro s hs; simpa [good] using (Finset.mem_filter.mp hs).2
      · intro s₁ _ s₂ _ h
        apply wordOfFin_injective m
        have h1 := congrArg (fun w => xorWord w (wordOfFin m z)) h
        rw [xorWord_comm (wordOfFin m z), xorWord_comm (wordOfFin m z),
          xorWord_cancel_right (by simp), xorWord_cancel_right (by simp)] at h1
        exact h1
      · intro w hw
        have hwLen : w.length = m := (mem_allWordsOfLen m w).mp (hS hw)
        let sWord := xorWord w (wordOfFin m z)
        have hsLen : sWord.length = m := by simp [sWord, hwLen]
        let s : Dom := ⟨natOfWord sWord, hsLen ▸ natOfWord_lt sWord⟩
        have hws : wordOfFin m s = sWord := by
          change wordOfNat m (natOfWord sWord) = sWord
          rw [← hsLen]; exact wordOfNat_natOfWord sWord
        have hxor : xorWord (wordOfFin m z) (wordOfFin m s) = w := by
          rw [hws, xorWord_comm, xorWord_cancel_right (by simp [hwLen])]
        exact ⟨s, by simp [good, hxor, hw], hxor⟩
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Dom))
      (p := fun s : Dom => good z s = true)
    have hnot : (Finset.univ.filter (fun s : Dom => ¬ good z s = true)) =
        (Finset.univ.filter (fun s : Dom => good z s = false)) := by
      ext s; simp
    rw [hGoodCard, hnot, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  let badSet (z : Dom) : Finset (Fin k → Dom) :=
    Finset.univ.filter (fun f : Fin k → Dom => ∀ j : Fin k, good z (f j) = false)
  have hBadSetCard : ∀ z : Dom, (badSet z).card = (2 ^ m - S.card) ^ k := by
    intro z
    have hpi : badSet z = Fintype.piFinset (fun _ : Fin k =>
        Finset.univ.filter (fun s : Dom => good z s = false)) := by
      ext f; simp [badSet, Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset]
    simp [hBadCount z]
  have hUnionLt :
      (Finset.univ.biUnion badSet).card < (Finset.univ : Finset (Fin k → Dom)).card := by
    have h1 := Finset.card_biUnion_le (s := (Finset.univ : Finset Dom)) (t := badSet)
    have h2 : ∑ z : Dom, (badSet z).card = 2 ^ m * (2 ^ m - S.card) ^ k := by
      simp [hBadSetCard, Dom]
    have h3 : (Finset.univ : Finset (Fin k → Dom)).card = (2 ^ m) ^ k := by
      simp [Dom]
    rw [h2] at h1; rw [h3]; omega
  obtain ⟨f, _, hfNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hUnionLt
  refine ⟨fun j => wordOfFin m (f j), fun j => wordOfFin_length m (f j), fun z hz => ?_⟩
  have hzLen : z.length = m := (mem_allWordsOfLen m z).mp hz
  let zFin : Dom := ⟨natOfWord z, hzLen ▸ natOfWord_lt z⟩
  have hzEq : wordOfFin m zFin = z := by
    change wordOfNat m (natOfWord z) = z; rw [← hzLen]; exact wordOfNat_natOfWord z
  have hnotBad : f ∉ badSet zFin :=
    fun hmem => hfNot (Finset.mem_biUnion.mpr ⟨zFin, Finset.mem_univ _, hmem⟩)
  simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnotBad
  obtain ⟨j, hj⟩ := hnotBad
  refine ⟨j, ?_⟩
  have hgt : good zFin (f j) = true := by cases h : good zFin (f j) <;> simp_all
  simpa [good, hzEq] using hgt

/-- Exact XOR-shift covering obstruction: if `S ⊆ allWordsOfLen m` satisfies `k * |S| < 2 ^ m`,
then NO `k` shifts can cover `allWordsOfLen m`. -/
theorem no_covering_shifts_of_small {m k : ℕ} {S : Finset Word}
    (hS : S ⊆ allWordsOfLen m) (hcard : k * S.card < 2 ^ m)
    (shifts : Fin k → Word) (hLen : ∀ j, (shifts j).length = m) :
    ∃ z ∈ allWordsOfLen m, ∀ j, xorWord z (shifts j) ∉ S := by
  classical
  let hit (j : Fin k) : Finset Word :=
    (allWordsOfLen m).filter (fun z => xorWord z (shifts j) ∈ S)
  have hHitCard : ∀ j : Fin k, (hit j).card = S.card := by
    intro j
    refine Finset.card_bij (fun z _ => xorWord z (shifts j)) ?_ ?_ ?_
    · intro z hz; exact (Finset.mem_filter.mp hz).2
    · intro z₁ hz₁ z₂ hz₂ h
      have h1 := congrArg (fun w => xorWord w (shifts j)) h
      have hl1 : z₁.length = (shifts j).length := by
        rw [(mem_allWordsOfLen m z₁).mp (Finset.mem_filter.mp hz₁).1, hLen j]
      have hl2 : z₂.length = (shifts j).length := by
        rw [(mem_allWordsOfLen m z₂).mp (Finset.mem_filter.mp hz₂).1, hLen j]
      rw [xorWord_cancel_right hl1, xorWord_cancel_right hl2] at h1
      exact h1
    · intro w hw
      have hwLen : w.length = m := (mem_allWordsOfLen m w).mp (hS hw)
      let z := xorWord w (shifts j)
      have hzLen : z.length = m := by simp [z, hwLen, hLen j]
      have hxor : xorWord z (shifts j) = w := xorWord_cancel_right (by rw [hwLen, hLen j])
      exact ⟨z, Finset.mem_filter.mpr ⟨(mem_allWordsOfLen m z).mpr hzLen, hxor ▸ hw⟩, hxor⟩
  have hUnionLt : (Finset.univ.biUnion hit).card < (allWordsOfLen m).card := by
    have h1 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin k))) (t := hit)
    have h2 : ∑ j : Fin k, (hit j).card = k * S.card := by simp [hHitCard]
    rw [h2] at h1; rw [card_allWordsOfLen]; omega
  obtain ⟨z, hz, hzNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hUnionLt
  refine ⟨z, hz, fun j hmem => hzNot (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨hz, hmem⟩⟩)⟩

/-- Amplified majority-of-`2*s` trial acceptance predicate on a concatenated coin word `c`. -/
def ampAccept (M : OracleMachine) (A : Oracle) (x : Word) (r s : ℕ) (c : Word) : Bool :=
  decide (s < (Finset.univ.filter (fun i : Fin (2 * s) =>
    runMachine M A x ((c.drop (i.val * r)).take r) = true)).card)

/-- Concatenation of `T` fixed-length-`r` words from a tuple `f : Fin T → Fin (2 ^ r)`. -/
def concatFinWords (T r : ℕ) (f : Fin T → Fin (2 ^ r)) : Word :=
  (List.finRange T).flatMap (fun i => wordOfFin r (f i))

/-- Length of `concatFinWords T r f` is `T * r`. -/
theorem concatFinWords_length (T r : ℕ) (f : Fin T → Fin (2 ^ r)) :
    (concatFinWords T r f).length = T * r := by
  unfold concatFinWords
  rw [List.length_flatMap]
  have hmap : ((List.finRange T).map (fun i => (wordOfFin r (f i)).length)) =
      List.replicate T r := by
    apply List.ext_getElem
    · simp
    · intro i hi _; simp
  rw [hmap, List.sum_replicate_nat]

/-- Extracting block `i` from `concatFinWords T r f` recovers `wordOfFin r (f i)` verbatim. -/
theorem concatFinWords_block (T r : ℕ) (f : Fin T → Fin (2 ^ r)) (i : Fin T) :
    ((concatFinWords T r f).drop (i.val * r)).take r = wordOfFin r (f i) := by
  have hgen : ∀ (l : List (Fin T)) (k : ℕ) (hk : k < l.length),
      ((l.flatMap (fun j => wordOfFin r (f j))).drop (k * r)).take r =
        wordOfFin r (f (l[k]'hk)) := by
    intro l
    induction l with
    | nil => intro k hk; simp at hk
    | cons a as ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [Nat.zero_mul, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
        exact List.take_left' (wordOfFin_length r (f a))
      | succ k' =>
        simp only [List.flatMap_cons, List.getElem_cons_succ, Nat.succ_mul,
          Nat.add_comm (k' * r) r]
        rw [← List.drop_drop, List.drop_left' (wordOfFin_length r (f a))]
        exact ih k' (Nat.lt_of_succ_lt_succ hk)
  have hlen : i.val < (List.finRange T).length := by simp
  simpa [concatFinWords] using hgen (List.finRange T) i.val hlen

/-- **Relativized Sipser–Gács–Lautemann Shift-Covering Theorem:** For EVERY oracle `A`,
machine `M`, input `x`, and coin length `r`, with `s = 8 * (r + 10)`, `m' = 2 * s * r`,
and `k = m' + 1`, `acceptProb ≥ 2/3` implies `k` shifts cover `{0,1}^{m'}` while
`acceptProb ≤ 1/3` implies NO `k` shifts cover `{0,1}^{m'}`. -/
theorem relativized_lautemann_shift_covering (M : OracleMachine) (A : Oracle) (x : Word) (r : ℕ) :
    let s := 8 * (r + 10)
    let m' := 2 * s * r
    let k := m' + 1
    ((2 : ℚ) / 3 ≤ acceptProb M A x r →
      ∃ shifts : Fin k → Word, (∀ j, (shifts j).length = m') ∧
        ∀ z ∈ allWordsOfLen m', ∃ j, ampAccept M A x r s (xorWord z (shifts j)) = true) ∧
    (acceptProb M A x r ≤ (1 : ℚ) / 3 →
      ∀ shifts : Fin k → Word, (∀ j, (shifts j).length = m') →
        ∃ z ∈ allWordsOfLen m', ∀ j, ampAccept M A x r s (xorWord z (shifts j)) = false) := by
  intro s m' k
  have hineq : k * 8 ^ s < 9 ^ s := by
    simpa [k, m', s, show 2 * (8 * (r + 10)) * r = 16 * (r + 10) * r by ring] using
      lautemann_amp_ineq r
  have h28 : 2 * 8 ^ s ≤ 9 ^ s := by
    have h89 : 2 * 8 ^ 8 < 9 ^ 8 := by norm_num
    have hpow : 2 ^ (r + 10) * 8 ^ s < 9 ^ s := by
      calc 2 ^ (r + 10) * 8 ^ s = (2 * 8 ^ 8) ^ (r + 10) := by rw [Nat.mul_pow, ← pow_mul]
        _ < (9 ^ 8) ^ (r + 10) := Nat.pow_lt_pow_left h89 (by omega)
        _ = 9 ^ s := (pow_mul 9 8 (r + 10)).symm
    have h2le : 2 ≤ 2 ^ (r + 10) := Nat.le_trans (by norm_num)
      (Nat.pow_le_pow_right (by omega) (show 1 ≤ r + 10 by omega))
    exact le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ h2le) hpow)
  let S := (allWordsOfLen m').filter (fun c => ampAccept M A x r s c = true)
  have hSsub : S ⊆ allWordsOfLen m' := Finset.filter_subset _ _
  have hBij : ∀ (P : Word → Bool),
      ((allWordsOfLen m').filter (fun c => P c = true)).card =
      (Finset.univ.filter (fun f : Fin (2 * s) → Fin (2 ^ r) =>
        P (concatFinWords (2 * s) r f) = true)).card := by
    intro P
    symm
    refine Finset.card_bij (fun f _ => concatFinWords (2 * s) r f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact Finset.mem_filter.mpr ⟨(mem_allWordsOfLen m' _).mpr (concatFinWords_length _ _ _), hf⟩
    · intro f₁ _ f₂ _ h
      funext i
      apply wordOfFin_injective r
      have hb1 := concatFinWords_block (2 * s) r f₁ i
      have hb2 := concatFinWords_block (2 * s) r f₂ i
      rw [← hb1, ← hb2, h]
    · intro c hc
      simp only [Finset.mem_filter, mem_allWordsOfLen] at hc
      let f : Fin (2 * s) → Fin (2 ^ r) := fun i =>
        let blk := (c.drop (i.val * r)).take r
        have hbl : blk.length = r := by
          rw [List.length_take, List.length_drop, hc.1]
          have h1 : (i.val + 1) * r ≤ 2 * s * r := Nat.mul_le_mul_right r i.isLt
          have h2 : i.val * r + r = (i.val + 1) * r := by ring
          omega
        ⟨natOfWord blk, hbl ▸ natOfWord_lt blk⟩
      have hcf : concatFinWords (2 * s) r f = c := by
        apply List.ext_getElem
        · rw [concatFinWords_length, hc.1]
        · intro idx hi1 hi2
          have hrpos : 0 < r := by
            by_contra hr0
            have hr0' : r = 0 := by omega
            have hc0 : c.length = 0 := by simpa [hr0', m'] using hc.1
            omega
          let q := idx / r
          let rem := idx % r
          have hq : q < 2 * s :=
            Nat.div_lt_of_lt_mul (by
              have hi2' : idx < 2 * s * r := by simpa [hc.1, m'] using hi2
              rw [Nat.mul_comm]; exact hi2')
          have hrem : rem < r := Nat.mod_lt idx hrpos
          have hidx : q * r + rem = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx r
          have hblk := concatFinWords_block (2 * s) r f ⟨q, hq⟩
          have hwf : wordOfFin r (f ⟨q, hq⟩) = (c.drop (q * r)).take r := by
            dsimp only [wordOfFin, f]
            have hbl : ((c.drop (q * r)).take r).length = r := by
              rw [List.length_take, List.length_drop, hc.1]
              have h1 : (q + 1) * r ≤ 2 * s * r := Nat.mul_le_mul_right r hq
              have h2 : q * r + r = (q + 1) * r := by ring
              omega
            have hwn := wordOfNat_natOfWord ((c.drop (q * r)).take r)
            rw [hbl] at hwn
            exact hwn
          rw [hwf] at hblk
          have hg := congrArg (fun l => l[rem]?) hblk
          simp only [List.getElem?_take_of_lt hrem, List.getElem?_drop, hidx,
            List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hg
          exact Option.some.inj hg
      exact ⟨f, by simp [hcf, hc.2], hcf⟩
  constructor
  · intro hYes
    have hMaj := (two_thirds_le_acceptProb_iff M A x r).mp hYes
    let bad : Fin (2 ^ r) → Bool := fun a => !(runMachine M A x (wordOfFin r a))
    have hBadLe : 3 * (Finset.univ.filter (fun a : Fin (2 ^ r) => bad a = true)).card ≤ 2 ^ r := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 ^ r))))
        (p := fun a => runMachine M A x (wordOfFin r a) = true)
      have hEq : (Finset.univ.filter (fun a : Fin (2 ^ r) => bad a = true)) =
          (Finset.univ.filter (fun a : Fin (2 ^ r) =>
            ¬ runMachine M A x (wordOfFin r a) = true)) := by
        ext a; simp [bad]
      rw [hEq]; simp only [Finset.card_univ, Fintype.card_fin] at hsum
      change 3 * _ ≤ 2 ^ r; unfold acceptCount at hMaj; omega
    have hBound := majority_error_bound_nat (2 ^ r) s bad hBadLe
    have hCompCard : 2 ^ m' - S.card ≤ (Finset.univ.filter (fun f : Fin (2 * s) → Fin (2 ^ r) =>
        s ≤ (Finset.univ.filter (fun i : Fin (2 * s) => bad (f i) = true)).card)).card := by
      have hnotS : 2 ^ m' - S.card =
          ((allWordsOfLen m').filter (fun c => (!ampAccept M A x r s c) = true)).card := by
        have hsum := Finset.card_filter_add_card_filter_not (s := allWordsOfLen m')
          (p := fun c => ampAccept M A x r s c = true)
        rw [card_allWordsOfLen] at hsum
        have heq : (allWordsOfLen m').filter (fun c => ¬ ampAccept M A x r s c = true) =
            (allWordsOfLen m').filter (fun c => (!ampAccept M A x r s c) = true) := by
          ext c; simp
        rw [heq] at hsum
        change S.card + _ = 2 ^ m' at hsum
        omega
      rw [hnotS, hBij]
      refine Finset.card_le_card fun f hf => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true', ampAccept,
        decide_eq_false_iff_not, not_lt] at hf ⊢
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * s))))
        (p := fun i => runMachine M A x (wordOfFin r (f i)) = true)
      have h1 : Finset.univ.filter (fun i : Fin (2 * s) =>
          runMachine M A x (((concatFinWords (2 * s) r f).drop (i.val * r)).take r) = true) =
          Finset.univ.filter (fun i : Fin (2 * s) =>
            runMachine M A x (wordOfFin r (f i)) = true) := by
        ext i; simp [concatFinWords_block]
      have h2 : Finset.univ.filter (fun i : Fin (2 * s) => bad (f i) = true) =
          Finset.univ.filter (fun i : Fin (2 * s) =>
            ¬ runMachine M A x (wordOfFin r (f i)) = true) := by
        ext i; simp [bad]
      rw [h1] at hf; rw [h2]; simp only [Finset.card_univ, Fintype.card_fin] at hsum; omega
    have h2Bad : 2 * (2 ^ m' - S.card) ≤ 2 ^ m' := by
      have hpowEq : (2 ^ r) ^ (2 * s) = 2 ^ m' := by rw [← pow_mul, Nat.mul_comm r (2 * s)]
      rw [hpowEq] at hBound
      have h1 : 9 ^ s * (2 ^ m' - S.card) ≤ 8 ^ s * 2 ^ m' :=
        le_trans (Nat.mul_le_mul_left _ hCompCard) hBound
      have h2 : 2 * 9 ^ s * (2 ^ m' - S.card) ≤ 9 ^ s * 2 ^ m' := by
        calc
          2 * 9 ^ s * (2 ^ m' - S.card) = 2 * (9 ^ s * (2 ^ m' - S.card)) := by ring
          _ ≤ 2 * (8 ^ s * 2 ^ m') := Nat.mul_le_mul_left 2 h1
          _ = (2 * 8 ^ s) * 2 ^ m' := by ring
          _ ≤ 9 ^ s * 2 ^ m' := Nat.mul_le_mul_right _ h28
      exact Nat.le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 9 ^ s)
    have hCoverIneq : 2 ^ m' * (2 ^ m' - S.card) ^ k < (2 ^ m') ^ k := by
      have hpowK : (2 * (2 ^ m' - S.card)) ^ k ≤ (2 ^ m') ^ k := Nat.pow_le_pow_left h2Bad k
      rw [Nat.mul_pow] at hpowK
      have h2k : 2 ^ m' < 2 ^ k := Nat.pow_lt_pow_right (by omega) (by omega : m' < k)
      by_cases h0 : (2 ^ m' - S.card) ^ k = 0
      · rw [h0, mul_zero]; positivity
      · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2k (Nat.pos_of_ne_zero h0)) hpowK
    obtain ⟨shifts, hshLen, hcov⟩ := exists_covering_shifts_of_large hSsub hCoverIneq
    exact ⟨shifts, hshLen, fun z hz => let ⟨j, hj⟩ := hcov z hz; ⟨j, (Finset.mem_filter.mp hj).2⟩⟩
  · intro hNo shifts hshLen
    have hMin := (acceptProb_le_one_third_iff M A x r).mp hNo
    let good : Fin (2 ^ r) → Bool := fun a => runMachine M A x (wordOfFin r a)
    have hGoodLe :
        3 * (Finset.univ.filter (fun a : Fin (2 ^ r) => good a = true)).card ≤ 2 ^ r := hMin
    have hBound := majority_error_bound_nat (2 ^ r) s good hGoodLe
    have hSCardLe : S.card ≤ (Finset.univ.filter (fun f : Fin (2 * s) → Fin (2 ^ r) =>
        s ≤ (Finset.univ.filter (fun i : Fin (2 * s) => good (f i) = true)).card)).card := by
      rw [show S.card = ((allWordsOfLen m').filter (fun c => ampAccept M A x r s c = true)).card
        from rfl, hBij]
      refine Finset.card_le_card fun f hf => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ampAccept,
        decide_eq_true_eq] at hf ⊢
      have h1 : Finset.univ.filter (fun i : Fin (2 * s) =>
          runMachine M A x (((concatFinWords (2 * s) r f).drop (i.val * r)).take r) = true) =
          Finset.univ.filter (fun i : Fin (2 * s) => good (f i) = true) := by
        ext i; simp [good, concatFinWords_block]
      rw [h1] at hf; omega
    have hSmall : k * S.card < 2 ^ m' := by
      have hpowEq : (2 ^ r) ^ (2 * s) = 2 ^ m' := by rw [← pow_mul, Nat.mul_comm r (2 * s)]
      rw [hpowEq] at hBound
      have h1 : 9 ^ s * (k * S.card) ≤ (k * 8 ^ s) * 2 ^ m' := by
        calc
          9 ^ s * (k * S.card) = k * (9 ^ s * S.card) := by ring
          _ ≤ k * (8 ^ s * 2 ^ m') :=
            Nat.mul_le_mul_left k (le_trans (Nat.mul_le_mul_left _ hSCardLe) hBound)
          _ = (k * 8 ^ s) * 2 ^ m' := by ring
      have h2 : (k * 8 ^ s) * 2 ^ m' < 9 ^ s * 2 ^ m' :=
        Nat.mul_lt_mul_of_pos_right hineq (by positivity)
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
    obtain ⟨z, hz, hmiss⟩ := no_covering_shifts_of_small hSsub hSmall shifts hshLen
    refine ⟨z, hz, fun j => ?_⟩
    cases h : ampAccept M A x r s (xorWord z (shifts j))
    · rfl
    · exfalso
      have hxorLen : (xorWord z (shifts j)).length = m' := by
        simp [(mem_allWordsOfLen m' z).mp hz, hshLen j]
      exact hmiss j (Finset.mem_filter.mpr ⟨(mem_allWordsOfLen m' _).mpr hxorLen, h⟩)

private def lautCtrl (j i acc : ℕ) : ℕ := 3 + 2 * Nat.pair j (Nat.pair i acc)
private def lautSub (j i acc pRem pSt : ℕ) : ℕ :=
  4 + 2 * Nat.pair (Nat.pair j (Nat.pair i acc)) (Nat.pair pRem pSt)

private noncomputable def lautStepFn (P : OracleProgram) (rc rd yC yD : ℕ)
    (t : Word × Word × ℕ) : ℕ :=
  let x := t.1
  let aux := t.2.1
  let st := t.2.2
  let r := polyBound rc rd x.length
  let s := 8 * (r + 10)
  let T := 2 * s
  let m' := T * r
  let k := m' + 1
  let yLen := polyBound yC yD x.length
  let y := aux.take yLen
  let z0 := (aux.drop yLen).take m'
  match st with
  | 0 => encodeSilentAction (lautCtrl 0 0 0)
  | 1 => encodeHaltAction false
  | 2 => encodeHaltAction true
  | u + 3 =>
    let pay := u / 2
    if u % 2 = 0 then
      let j := pay.unpair.1
      let i := pay.unpair.2.unpair.1
      let acc := pay.unpair.2.unpair.2
      if k ≤ j then encodeHaltAction false
      else if T ≤ i then
        if s < acc then encodeHaltAction true else encodeSilentAction (lautCtrl (j + 1) 0 0)
      else encodeSilentAction (lautSub j i acc (P.polyStepBound x.length) P.initState)
    else
      let j := pay.unpair.1.unpair.1
      let i := pay.unpair.1.unpair.2.unpair.1
      let acc := pay.unpair.1.unpair.2.unpair.2
      let pRem := pay.unpair.2.unpair.1
      let pSt := pay.unpair.2.unpair.2
      let sj := (y.drop (j * m')).take m'
      let c := xorWord z0 sj
      let coin := (c.drop (i * r)).take r
      let raw := evalTotal P.actionCode (Nat.pair (Nat.pair (encodeWord x) (encodeWord coin)) pSt)
      simInnerAction raw (P.polyMaxQueryLen x.length) pRem
        (fun r' s' => lautSub j i acc r' s') (lautCtrl j (i + 1) acc) (lautCtrl j (i + 1) (acc + 1))

private theorem computable_lautStepFn (P : OracleProgram) (hP : P.IsTotal) (rc rd yC yD : ℕ) :
    Computable (lautStepFn P rc rd yC yD) := by
  let fx : Word × Word × ℕ → Word := fun t => t.1
  let faux : Word × Word × ℕ → Word := fun t => t.2.1
  let fst : Word × Word × ℕ → ℕ := fun t => t.2.2
  have hx : Computable fx := Computable.fst
  have haux : Computable faux := Computable.fst.comp Computable.snd
  have hst : Computable fst := Computable.snd.comp Computable.snd
  have hxlen := Primrec.list_length.to_comp.comp hx
  have hr := (primrec_polyBound rc rd).to_comp.comp hxlen
  have hs := Primrec.nat_mul.to_comp.comp (Computable.const 8)
    (Primrec.nat_add.to_comp.comp hr (Computable.const 10))
  have hT := Primrec.nat_mul.to_comp.comp (Computable.const 2) hs
  have hm' := Primrec.nat_mul.to_comp.comp hT hr
  have hk := Primrec.succ.to_comp.comp hm'
  have hyLen := (primrec_polyBound yC yD).to_comp.comp hxlen
  have hy := Primrec.list_take.to_comp.comp hyLen haux
  have hz0 := Primrec.list_take.to_comp.comp hm' (Primrec.list_drop.to_comp.comp hyLen haux)
  have hsb := (primrec_polyBound P.stepCoeff P.stepDeg).to_comp.comp hxlen
  have hml := (primrec_polyBound P.lenCoeff P.lenDeg).to_comp.comp hxlen
  have hs3 := Primrec.nat_sub.to_comp.comp hst (Computable.const 3)
  have hPay := Primrec.nat_div.to_comp.comp hs3 (Computable.const 2)
  have hMod := Primrec.nat_mod.to_comp.comp hs3 (Computable.const 2)
  have hP1 := Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp hPay)
  have hP2 := Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp hPay)
  have hI0 := Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp hP2)
  have hAcc0 := Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp hP2)
  have hNextJ := primrec_encodeSilentAction.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.const 3)
      (Primrec.nat_mul.to_comp.comp (Computable.const 2)
        (primrec₂_natPair.to_comp.comp (Primrec.succ.to_comp.comp hP1)
          (Computable.const (Nat.pair 0 0)))))
  have hSubInit := primrec_encodeSilentAction.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.const 4)
      (Primrec.nat_mul.to_comp.comp (Computable.const 2)
        (primrec₂_natPair.to_comp.comp (primrec₂_natPair.to_comp.comp hP1 hP2)
          (primrec₂_natPair.to_comp.comp hsb (Computable.const P.initState)))))
  have hCtrl := computable_ite_le hk hP1 (Computable.const (encodeHaltAction false))
    (computable_ite_le hT hI0
      (computable_ite_le (Primrec.succ.to_comp.comp hs) hAcc0
        (Computable.const (encodeHaltAction true)) hNextJ) hSubInit)
  have hJ1 := Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp hP1)
  have hP12 := Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp hP1)
  have hI1 := Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp hP12)
  have hAcc1 := Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp hP12)
  have hPRem := Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp hP2)
  have hPSt := Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp hP2)
  have hSj := Primrec.list_take.to_comp.comp hm'
    (Primrec.list_drop.to_comp.comp (Primrec.nat_mul.to_comp.comp hJ1 hm') hy)
  have hC := primrec₂_xorWord.to_comp.comp hz0 hSj
  have hCoin := Primrec.list_take.to_comp.comp hr
    (Primrec.list_drop.to_comp.comp (Primrec.nat_mul.to_comp.comp hI1 hr) hC)
  have hRaw := (computable_evalTotal_of_isTotal hP).comp
    (primrec₂_natPair.to_comp.comp
      (primrec₂_natPair.to_comp.comp (primrec_encodeWord.to_comp.comp hx)
        (primrec_encodeWord.to_comp.comp hCoin)) hPSt)
  have hOnF := Primrec.nat_add.to_comp.comp (Computable.const 3)
    (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (primrec₂_natPair.to_comp.comp hJ1
        (primrec₂_natPair.to_comp.comp (Primrec.succ.to_comp.comp hI1) hAcc1)))
  have hOnT := Primrec.nat_add.to_comp.comp (Computable.const 3)
    (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (primrec₂_natPair.to_comp.comp hJ1
        (primrec₂_natPair.to_comp.comp (Primrec.succ.to_comp.comp hI1)
          (Primrec.succ.to_comp.comp hAcc1))))
  let fEnc : (Word × Word × ℕ) → ℕ → ℕ → ℕ := fun t r' s' =>
    lautSub ((fst t - 3) / 2).unpair.1.unpair.1 ((fst t - 3) / 2).unpair.1.unpair.2.unpair.1
      ((fst t - 3) / 2).unpair.1.unpair.2.unpair.2 r' s'
  have hEnc : Computable (fun q : (Word × Word × ℕ) × ℕ × ℕ => fEnc q.1 q.2.1 q.2.2) :=
    (Primrec.nat_add.to_comp.comp (Computable.const 4)
      (Primrec.nat_mul.to_comp.comp (Computable.const 2)
        (primrec₂_natPair.to_comp.comp (hP1.comp Computable.fst)
          (primrec₂_natPair.to_comp.comp
            (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))))).of_eq
      fun q => by simp [fEnc, lautSub, fst]
  have hInner := computable_simInnerAction (fEnc := fEnc) hRaw hml hPRem hOnF hOnT hEnc
  have hGe3 := computable_ite_eq hMod (Computable.const 0) hCtrl hInner
  have hAll := computable_ite_eq hst (Computable.const 0)
    (Computable.const (encodeSilentAction (lautCtrl 0 0 0)))
    (computable_ite_eq hst (Computable.const 1) (Computable.const (encodeHaltAction false))
      (computable_ite_eq hst (Computable.const 2) (Computable.const (encodeHaltAction true)) hGe3))
  refine hAll.of_eq fun t => ?_
  unfold lautStepFn
  cases hstval : t.2.2 with
  | zero => simp [fst, hstval]
  | succ s1 =>
    cases s1 with
    | zero => simp [fst, hstval]
    | succ s2 =>
      cases s2 with
      | zero => simp [fst, hstval]
      | succ s3 =>
        have hsub : s3 + 3 - 3 = s3 := by omega
        simp only [fst, fx, faux, hstval, Nat.add_eq_zero_iff, and_false, ↓reduceIte,
          Nat.reduceEqDiff, hsub]
        by_cases hm : s3 % 2 = 0
        · simp only [hm, ↓reduceIte, lautCtrl, lautSub, OracleProgram.polyStepBound,
            Nat.succ_eq_add_one, Nat.lt_iff_add_one_le, Nat.pair_unpair]
        · simp only [hm, ↓reduceIte, Nat.succ_eq_add_one]
          have hEqFn : fEnc t = fun r' s' =>
              lautSub (s3 / 2).unpair.1.unpair.1 (s3 / 2).unpair.1.unpair.2.unpair.1
                (s3 / 2).unpair.1.unpair.2.unpair.2 r' s' := by
            funext r' s'; simp [fEnc, fst, hstval, hsub]
          rw [hEqFn]
          rfl

/-- **Relativized Sipser–Gács–Lautemann (`BPP^A ⊆ Σ_2^{P,A}`):** For EVERY oracle `A`,
every language in `BPP^A` lies in `Σ_2^{P,A}`. -/
theorem inBPPA_subset_inSigma2PA {A : Oracle} {L : Word → Prop} (h : InBPPA A L) :
    InSigma2PA A L := by
  obtain ⟨P, rc, rd, hP, hYes, hNo⟩ := h
  let tC := 16 * (rc + 10)
  let mC := tC * rc
  let mD := 2 * rd
  let kC := mC + 1
  let yC := kC * mC
  let yD := 2 * mD
  let zC := mC
  let zD := mD
  have hComp := computable_of_triple (computable_lautStepFn P hP rc rd yC yD)
  obtain ⟨c, hcTot, hcSpec⟩ := exists_total_code_of_computable hComp
  let stepC := kC * (tC * (P.stepCoeff + 2) + 2) + 3
  let stepD := mD + rd + P.stepDeg
  let ML : OracleProgram :=
    { stepCoeff := stepC, stepDeg := stepD, lenCoeff := P.lenCoeff, lenDeg := P.lenDeg,
      initState := 0, actionCode := c }
  refine ⟨ML, yC, yD, zC, zD, hcTot, fun x => ?_⟩
  let r := polyBound rc rd x.length
  let s := 8 * (r + 10)
  let T := 2 * s
  let m' := T * r
  let k := m' + 1
  let pS := P.polyStepBound x.length
  let yLen := polyBound yC yD x.length
  let zLen := polyBound zC zD x.length
  have hTle : T ≤ polyBound tC rd x.length := by
    have h1 := polyBound_add_const_le rc rd 10 x.length
    have h2 : T = 16 * (r + 10) := by dsimp [T, s]; ring
    rw [h2]
    have h3 : 16 * polyBound (rc + 10) rd x.length = polyBound tC rd x.length := by
      unfold polyBound; dsimp [tC]; ring
    rw [← h3]
    exact Nat.mul_le_mul_left 16 h1
  have hmLe : m' ≤ zLen := by
    have h1 := Nat.mul_le_mul hTle (le_refl r)
    rw [polyBound_mul_eq] at h1
    simpa [zLen, zC, zD, mC, mD, two_mul] using h1
  have hkLe : k ≤ polyBound kC mD x.length :=
    le_trans (Nat.add_le_add_right hmLe 1) (polyBound_add_const_le mC mD 1 x.length)
  have hyLe : k * m' ≤ yLen := by
    have h1 := Nat.mul_le_mul hkLe hmLe
    rw [polyBound_mul_eq] at h1
    simpa [yLen, yC, yD, two_mul] using h1
  have hBudget : k * (T * (pS + 2) + 2) + 2 ≤ ML.toPolyMachine.stepBound x.length := by
    have hp2 : pS + 2 ≤ polyBound (P.stepCoeff + 2) P.stepDeg x.length :=
      polyBound_add_const_le P.stepCoeff P.stepDeg 2 x.length
    have htp := Nat.mul_le_mul hTle hp2
    rw [polyBound_mul_eq] at htp
    have htp2 := le_trans (Nat.add_le_add_right htp 2)
      (polyBound_add_const_le (tC * (P.stepCoeff + 2)) (rd + P.stepDeg) 2 x.length)
    have hktp := Nat.mul_le_mul hkLe htp2
    rw [polyBound_mul_eq] at hktp
    have hfin := le_trans (Nat.add_le_add_right hktp 2)
      (polyBound_add_const_le _ _ 2 x.length)
    have hdeg : mD + (rd + P.stepDeg) = stepD := by dsimp [stepD]; omega
    rw [hdeg] at hfin
    have hcoeff : kC * (tC * (P.stepCoeff + 2) + 2) + 2 ≤ stepC := by dsimp [stepC]; omega
    exact le_trans hfin (Nat.mul_le_mul_right _ hcoeff)
  have hEval : ∀ (y z : Word), y.length = yLen → z.length = zLen →
      runMachine ML.toPolyMachine A x (y ++ z) =
        decide (∃ j : Fin k, ampAccept P.toPolyMachine A x r s
          (xorWord (z.take m') ((y.drop (j.val * m')).take m')) = true) := by
    intro y z hy hz
    have hty : (y ++ z).take (polyBound yC yD x.length) = y := by
      change (y ++ z).take yLen = y; rw [← hy, List.take_left]
    have hdz : (y ++ z).drop (polyBound yC yD x.length) = z := by
      change (y ++ z).drop yLen = z; rw [← hy, List.drop_left]
    have hStepSub : ∀ j i acc pRem pSt,
        ML.toPolyMachine.step x (y ++ z) (lautSub j i acc pRem pSt) =
          decodeMAction (simInnerAction
            (evalTotal P.actionCode (Nat.pair (Nat.pair (encodeWord x)
              (encodeWord (((xorWord (z.take m')
                ((y.drop (j * m')).take m')).drop (i * r)).take r))) pSt))
            (P.polyMaxQueryLen x.length) pRem (fun r' s' => lautSub j i acc r' s')
            (lautCtrl j (i + 1) acc) (lautCtrl j (i + 1) (acc + 1))) := by
      intro j i acc pRem pSt
      have hst : lautSub j i acc pRem pSt =
          (2 * Nat.pair (Nat.pair j (Nat.pair i acc)) (Nat.pair pRem pSt) + 1) + 3 := by
        unfold lautSub; omega
      simp only [OracleProgram.toPolyMachine, ML, hcSpec]; rw [hst]
      simp only [Nat.unpair_pair, decodeWord_encodeWord, lautStepFn, hty, hdz]
      have hm1 : (2 * Nat.pair (Nat.pair j (Nat.pair i acc)) (Nat.pair pRem pSt) + 1) % 2 = 1 := by
        omega
      have hd1 : (2 * Nat.pair (Nat.pair j (Nat.pair i acc)) (Nat.pair pRem pSt) + 1) / 2 =
          Nat.pair (Nat.pair j (Nat.pair i acc)) (Nat.pair pRem pSt) := by omega
      simp [hm1, hd1, r, s, T, m']
    have hStepCtrl : ∀ j i acc,
        ML.toPolyMachine.step x (y ++ z) (lautCtrl j i acc) =
          if k ≤ j then .halt false
          else if T ≤ i then
            if s < acc then .halt true else .silent (lautCtrl (j + 1) 0 0)
          else .silent (lautSub j i acc pS P.initState) := by
      intro j i acc
      have hst : lautCtrl j i acc = (2 * Nat.pair j (Nat.pair i acc)) + 3 := by
        unfold lautCtrl; omega
      simp only [OracleProgram.toPolyMachine, ML, hcSpec]; rw [hst]
      simp only [Nat.unpair_pair, decodeWord_encodeWord, lautStepFn, Nat.mul_mod_right, ↓reduceIte,
        Nat.mul_div_right _ (by omega : 0 < 2)]
      split_ifs <;> simp [pS]
    let anyFrom (j0 : ℕ) : Bool :=
      decide (∃ j : Fin k, j0 ≤ j.val ∧
        ampAccept P.toPolyMachine A x r s
          (xorWord (z.take m') ((y.drop (j.val * m')).take m')) = true)
    have hJInd : ∀ dj, dj ≤ k →
        HaltsWith ML.toPolyMachine A x (y ++ z) (dj * (T * (pS + 2) + 2) + 1)
          (lautCtrl (k - dj) 0 0) (anyFrom (k - dj)) := by
      intro dj
      induction dj with
      | zero =>
        intro _
        simp only [Nat.sub_zero, Nat.zero_mul, Nat.zero_add]
        have hf0 : anyFrom k = false := by
          simp only [anyFrom, decide_eq_false_iff_not, not_exists]; intro j hj; omega
        rw [hf0]
        exact haltsWith_mono _ _ _ _ (f₁ := 0) (by simp [HaltsWith, hStepCtrl]) (by omega)
      | succ dj' ihj =>
        intro hdj
        set j := k - (dj' + 1)
        have hjLt : j < k := by omega
        have hjSucc : j + 1 = k - dj' := by omega
        have hNextJ := ihj (by omega)
        rw [← hjSucc] at hNextJ
        let cj := xorWord (z.take m') ((y.drop (j * m')).take m')
        let tailCnt (i0 : ℕ) : ℕ :=
          (Finset.univ.filter (fun idx : Fin T =>
            i0 ≤ idx.val ∧
              runMachine P.toPolyMachine A x ((cj.drop (idx.val * r)).take r) = true)).card
        have hIInd : ∀ di acc, di ≤ T →
            HaltsWith ML.toPolyMachine A x (y ++ z)
              (di * (pS + 2) + 1 + (dj' * (T * (pS + 2) + 2) + 1))
              (lautCtrl j (T - di) acc)
              (decide (s < acc + tailCnt (T - di)) || anyFrom (j + 1)) := by
          intro di
          induction di with
          | zero =>
            intro acc _
            simp only [Nat.sub_zero, Nat.zero_mul, Nat.zero_add]
            have ht0 : tailCnt T = 0 := by
              simp only [tailCnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro idx _ h; exact absurd h.1 (Nat.not_le_of_lt idx.isLt)
            simp only [ht0, Nat.add_zero]
            have hst : ML.toPolyMachine.step x (y ++ z) (lautCtrl j T acc) =
                if s < acc then .halt true else .silent (lautCtrl (j + 1) 0 0) := by
              rw [hStepCtrl]; simp [Nat.not_le_of_lt hjLt]
            by_cases hgt : s < acc
            · simp only [hgt, decide_true, Bool.true_or]
              exact haltsWith_mono _ _ _ _ (f₁ := 0) (by simp [HaltsWith, hst, hgt]) (by omega)
            · simp only [hgt, decide_false, Bool.false_or]
              rw [Nat.add_comm 1]
              simp only [HaltsWith, hst, hgt, ↓reduceIte]
              exact hNextJ
          | succ di' ihi =>
            intro acc hdi
            set i := T - (di' + 1)
            have hiLt : i < T := by omega
            have hiSucc : i + 1 = T - di' := by omega
            have hfuel : (di' + 1) * (pS + 2) + 1 + (dj' * (T * (pS + 2) + 2) + 1) =
                (pS + 1 + (di' * (pS + 2) + 1 + (dj' * (T * (pS + 2) + 2) + 1))) + 1 := by ring
            rw [hfuel]
            have hstC : ML.toPolyMachine.step x (y ++ z) (lautCtrl j i acc) =
                .silent (lautSub j i acc pS P.initState) := by
              rw [hStepCtrl]; simp [Nat.not_le_of_lt hjLt, Nat.not_le_of_lt hiLt]
            have hStepWrap : HaltsWith ML.toPolyMachine A x (y ++ z)
                (pS + 1 + (di' * (pS + 2) + 1 + (dj' * (T * (pS + 2) + 2) + 1)))
                (lautSub j i acc pS P.initState)
                (decide (s < acc + tailCnt i) || anyFrom (j + 1)) →
                HaltsWith ML.toPolyMachine A x (y ++ z)
                  ((pS + 1 + (di' * (pS + 2) + 1 + (dj' * (T * (pS + 2) + 2) + 1))) + 1)
                  (lautCtrl j i acc) (decide (s < acc + tailCnt i) || anyFrom (j + 1)) := by
              intro hs'; simp only [HaltsWith, hstC]; exact hs'
            apply hStepWrap
            refine haltsWith_simInnerAction ML.toPolyMachine P A x (y ++ z) x
              ((cj.drop (i * r)).take r) (fun r' s' => lautSub j i acc r' s')
              (lautCtrl j (i + 1) acc) (lautCtrl j (i + 1) (acc + 1)) le_rfl (hStepSub j i acc)
              pS P.initState _ _ ?_
            have hTailSplit : tailCnt i =
                (if runMachine P.toPolyMachine A x ((cj.drop (i * r)).take r) = true then 1 else 0) +
                  tailCnt (i + 1) := by
              let cur : Fin T := ⟨i, hiLt⟩
              let S1 := Finset.univ.filter (fun idx : Fin T =>
                i + 1 ≤ idx.val ∧
                  runMachine P.toPolyMachine A x ((cj.drop (idx.val * r)).take r) = true)
              let S0 := Finset.univ.filter (fun idx : Fin T =>
                i ≤ idx.val ∧
                  runMachine P.toPolyMachine A x ((cj.drop (idx.val * r)).take r) = true)
              have hnotMem : cur ∉ S1 := by simp [S1, cur]
              by_cases hr : runMachine P.toPolyMachine A x ((cj.drop (i * r)).take r) = true
              · have hEq : S0 = insert cur S1 := by
                  ext idx; simp only [S0, S1, cur, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_insert, Fin.ext_iff]
                  constructor
                  · rintro ⟨hge, hrun⟩
                    by_cases he : idx.val = i
                    · exact Or.inl he
                    · exact Or.inr ⟨by omega, hrun⟩
                  · rintro (he | ⟨hge, hrun⟩)
                    · rw [he]; exact ⟨le_rfl, hr⟩
                    · exact ⟨by omega, hrun⟩
                simp only [tailCnt, hr, ↓reduceIte]
                change S0.card = 1 + S1.card
                rw [hEq, Finset.card_insert_of_notMem hnotMem]; omega
              · have hEq : S0 = S1 := by
                  ext idx; simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨hge, hrun⟩
                    have hne : idx.val ≠ i := fun he => hr (he ▸ hrun)
                    exact ⟨by omega, hrun⟩
                  · rintro ⟨hge, hrun⟩; exact ⟨by omega, hrun⟩
                simp only [hr, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                exact congrArg Finset.card hEq
            cases hrun : (execSteps P.toPolyMachine A x ((cj.drop (i * r)).take r) pS P.initState).1
            · have hrun' : runMachine P.toPolyMachine A x ((cj.drop (i * r)).take r) = false := hrun
              rw [hTailSplit, hrun']
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hiSucc]
              exact ihi acc (by omega)
            · have hrun' : runMachine P.toPolyMachine A x ((cj.drop (i * r)).take r) = true := hrun
              rw [hTailSplit, hrun']
              simp only [↓reduceIte, hiSucc, ← Nat.add_assoc]
              exact ihi (acc + 1) (by omega)
        have hFullI := hIInd T 0 le_rfl
        simp only [Nat.sub_self, Nat.zero_add] at hFullI
        have hTail0 : decide (s < tailCnt 0) = ampAccept P.toPolyMachine A x r s cj := by
          simp [tailCnt, ampAccept, T]
        rw [hTail0] at hFullI
        have hOrEq : (ampAccept P.toPolyMachine A x r s cj || anyFrom (j + 1)) = anyFrom j := by
          apply Bool.eq_iff_iff.mpr
          simp only [anyFrom, Bool.or_eq_true, decide_eq_true_eq]
          constructor
          · rintro (hcur | ⟨j', hj'1, hj'2⟩)
            · exact ⟨⟨j, hjLt⟩, le_rfl, hcur⟩
            · exact ⟨j', by omega, hj'2⟩
          · rintro ⟨j', hj'1, hj'2⟩
            by_cases he : j'.val = j
            · exact Or.inl (by simpa [cj, he] using hj'2)
            · exact Or.inr ⟨j', by omega, hj'2⟩
        rw [hOrEq] at hFullI
        exact haltsWith_mono _ _ _ _ hFullI (by
          have : (dj' + 1) * (T * (pS + 2) + 2) + 1 =
              T * (pS + 2) + 2 + (dj' * (T * (pS + 2) + 2) + 1) := by ring
          omega)
    have hMain := hJInd k le_rfl
    simp only [Nat.sub_self] at hMain
    have hH0 : HaltsWith ML.toPolyMachine A x (y ++ z) (k * (T * (pS + 2) + 2) + 2) 0
        (anyFrom 0) := by
      have hst0 : ML.toPolyMachine.step x (y ++ z) 0 = .silent (lautCtrl 0 0 0) := by
        simp [OracleProgram.toPolyMachine, ML, hcSpec, lautStepFn]
      rw [show k * (T * (pS + 2) + 2) + 2 = (k * (T * (pS + 2) + 2) + 1) + 1 by rfl]
      simp only [HaltsWith, hst0]
      exact hMain
    have hRun := execSteps_fst_of_haltsWith _ _ _ _ _ _ _ (haltsWith_mono _ _ _ _ hH0 hBudget)
    unfold runMachine runMachinePair
    rw [show ML.toPolyMachine.initState = 0 from rfl, hRun]
    simp [anyFrom]
  have hLaut := relativized_lautemann_shift_covering P.toPolyMachine A x r
  constructor
  · intro hLx
    obtain ⟨shifts, hshLen, hcov⟩ := hLaut.1 (hYes x hLx)
    let packed : Word := (List.finRange k).flatMap shifts
    have hPackLen : packed.length = k * m' := by
      unfold packed; rw [List.length_flatMap]
      have hmap : ((List.finRange k).map (fun j => (shifts j).length)) = List.replicate k m' := by
        apply List.ext_getElem
        · simp
        · intro i hi _; simp [hshLen, m', T, s]
      rw [hmap, List.sum_replicate_nat]
    let y := packed ++ List.replicate (yLen - k * m') false
    have hyEq : y.length = yLen := by
      simp only [y, List.length_append, List.length_replicate, hPackLen]; omega
    have hPackBlk : ∀ j : Fin k, (y.drop (j.val * m')).take m' = shifts j := by
      intro j
      have hgen : ∀ (l : List (Fin k)) (idx : ℕ) (hidx : idx < l.length) (tail : Word),
          (((l.flatMap shifts) ++ tail).drop (idx * m')).take m' = shifts (l[idx]'hidx) := by
        intro l; induction l with
        | nil => intro _ hidx; simp at hidx
        | cons a as ih =>
          intro idx hidx tail
          cases idx with
          | zero =>
            simp only [Nat.zero_mul, List.drop_zero, List.flatMap_cons, List.append_assoc,
              List.getElem_cons_zero]
            exact List.take_left' (hshLen a)
          | succ idx' =>
            simp only [List.flatMap_cons, List.append_assoc, List.getElem_cons_succ, Nat.succ_mul,
              Nat.add_comm (idx' * m') m']
            rw [← List.drop_drop, List.drop_left' (hshLen a)]
            exact ih idx' (Nat.lt_of_succ_lt_succ hidx) tail
      simpa [y, packed] using hgen (List.finRange k) j.val (by simp) _
    refine ⟨y, hyEq, fun z hz => ?_⟩
    rw [hEval y z hyEq hz, decide_eq_true_eq]
    have hzTake : (z.take m').length = m' := by rw [List.length_take, hz]; omega
    obtain ⟨j, hj⟩ := hcov (z.take m') ((mem_allWordsOfLen m' _).mpr hzTake)
    exact ⟨j, by rw [hPackBlk j]; exact hj⟩
  · rintro ⟨y, hy, hallZ⟩
    by_contra hNotLx
    let shifts : Fin k → Word := fun j => (y.drop (j.val * m')).take m'
    have hshLen : ∀ j : Fin k, (shifts j).length = m' := by
      intro j
      rw [List.length_take, List.length_drop, hy]
      have h1 : (j.val + 1) * m' ≤ k * m' := Nat.mul_le_mul_right m' j.isLt
      have h2 : j.val * m' + m' = (j.val + 1) * m' := by ring
      omega
    obtain ⟨z0, hz0Mem, hmiss⟩ := hLaut.2 (hNo x hNotLx) shifts hshLen
    have hz0Len : z0.length = m' := (mem_allWordsOfLen m' z0).mp hz0Mem
    let z := z0 ++ List.replicate (zLen - m') false
    have hzLen : z.length = zLen := by
      simp only [z, List.length_append, List.length_replicate, hz0Len]; omega
    have hzt : z.take m' = z0 := by rw [show z = z0 ++ _ from rfl, ← hz0Len, List.take_left]
    have hAcc := hallZ z hzLen
    rw [hEval y z hy hzLen, hzt, decide_eq_true_eq] at hAcc
    obtain ⟨j, hj⟩ := hAcc
    have hf := hmiss j
    rw [hj] at hf
    exact Bool.noConfusion hf

/-- **Relativized Sipser–Gács–Lautemann (`BPP^A ⊆ Π_2^{P,A}`):** Immediate from
`inBPPA_subset_inSigma2PA` and complement closure of `BPP^A`. -/
theorem inBPPA_subset_inPi2PA {A : Oracle} {L : Word → Prop} (h : InBPPA A L) :
    InPi2PA A L :=
  (inPi2PA_iff_compl_inSigma2PA A L).mpr (inBPPA_subset_inSigma2PA (inBPPA_compl h))

/-- **Relativized Sipser–Gács–Lautemann (`BPP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A}`):** Holds for EVERY
oracle `A`. -/
theorem inBPPA_subset_inSigma2PA_inter_inPi2PA {A : Oracle} {L : Word → Prop} (h : InBPPA A L) :
    InSigma2PA A L ∧ InPi2PA A L :=
  ⟨inBPPA_subset_inSigma2PA h, inBPPA_subset_inPi2PA h⟩

/-- **Relativizing Inclusion:** `BPP^A ⊆ EXP^A` for every oracle `A`. -/
theorem inBPPA_subset_inEXPA {A : Oracle} {L : Word → Prop} (h : InBPPA A L) :
    InEXPA A L :=
  inSigma2PA_subset_inEXPA (inBPPA_subset_inSigma2PA h)

/-! ## Section 2: Concrete 1-Query `BPP^A` Decider for `MajLang A` & `sepOracle` Separation -/

/-- `encodeQueryAction` is primitive recursive in `(w, sF, sT)`. -/
theorem primrec_encodeQueryAction_triple :
    Primrec (fun t : Word × ℕ × ℕ => encodeQueryAction t.1 t.2.1 t.2.2) := by
  unfold encodeQueryAction
  have hw : Primrec (fun t : Word × ℕ × ℕ => encodeWord t.1) :=
    primrec_encodeWord.comp Primrec.fst
  have hF : Primrec (fun t : Word × ℕ × ℕ => t.2.1) := Primrec.fst.comp Primrec.snd
  have hT : Primrec (fun t : Word × ℕ × ℕ => t.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2)
      (primrec₂_natPair.comp hw (primrec₂_natPair.comp hF hT)))
    (Primrec.const 3)

/-- Transition function for the 1-query `BPP^A` decider of `MajLang A`: checks `x = 1^|x|` and
queries `A (false :: aux.take (blockCoins |x|))`. -/
def majLangStepFn (t : Word × Word × ℕ) : ℕ :=
  let x := t.1
  let aux := t.2.1
  match t.2.2 with
  | 0 =>
    if x = unaryWord x.length then
      encodeQueryAction (false :: aux.take (blockCoins x.length)) 1 2
    else
      encodeHaltAction false
  | 1 => encodeHaltAction false
  | _ => encodeHaltAction true

/-- `majLangStepFn` is computable. -/
theorem computable_majLangStepFn : Computable majLangStepFn := by
  have hx : Primrec (fun t : Word × Word × ℕ => t.1) := Primrec.fst
  have haux : Primrec (fun t : Word × Word × ℕ => t.2.1) := Primrec.fst.comp Primrec.snd
  have hst : Primrec (fun t : Word × Word × ℕ => t.2.2) := Primrec.snd.comp Primrec.snd
  have hxlen : Primrec (fun t : Word × Word × ℕ => t.1.length) := Primrec.list_length.comp hx
  have hbc : Primrec (fun t : Word × Word × ℕ => blockCoins t.1.length) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) hxlen) (Primrec.const 8)
  have hqWord : Primrec (fun t : Word × Word × ℕ => false :: t.2.1.take (blockCoins t.1.length)) :=
    Primrec.list_cons.comp (Primrec.const false) (Primrec.list_take.comp hbc haux)
  have hqAct : Primrec (fun t : Word × Word × ℕ =>
      encodeQueryAction (false :: t.2.1.take (blockCoins t.1.length)) 1 2) :=
    primrec_encodeQueryAction_triple.comp
      (Primrec.pair hqWord (Primrec.pair (Primrec.const 1) (Primrec.const 2)))
  have hUnaryPred : PrimrecPred (fun t : Word × Word × ℕ => t.1 = unaryWord t.1.length) :=
    Primrec.eq.comp hx (primrec_unaryWord.comp hxlen)
  have hSt0 : Primrec (fun t : Word × Word × ℕ =>
      if t.1 = unaryWord t.1.length then
        encodeQueryAction (false :: t.2.1.take (blockCoins t.1.length)) 1 2
      else encodeHaltAction false) :=
    Primrec.ite hUnaryPred hqAct (Primrec.const (encodeHaltAction false))
  have hAll : Primrec (fun t : Word × Word × ℕ =>
      if t.2.2 = 0 then
        (if t.1 = unaryWord t.1.length then
          encodeQueryAction (false :: t.2.1.take (blockCoins t.1.length)) 1 2
        else encodeHaltAction false)
      else if t.2.2 = 1 then encodeHaltAction false else encodeHaltAction true) :=
    Primrec.ite (Primrec.eq.comp hst (Primrec.const 0)) hSt0
      (Primrec.ite (Primrec.eq.comp hst (Primrec.const 1))
        (Primrec.const (encodeHaltAction false))
        (Primrec.const (encodeHaltAction true)))
  refine hAll.to_comp.of_eq fun t => ?_
  unfold majLangStepFn
  cases h : t.2.2 with
  | zero => simp
  | succ s1 =>
    cases s1 with
    | zero => simp
    | succ s2 => simp

/-- Concrete total 1-query `OracleProgram` deciding `MajLang A` under the `3/4`-vs-`1/4` promise. -/
noncomputable def majLangProgram : OracleProgram :=
  let c := Classical.choose (exists_total_code_of_computable
    (computable_of_triple computable_majLangStepFn))
  { stepCoeff := 2
    stepDeg := 0
    lenCoeff := 10
    lenDeg := 1
    initState := 0
    actionCode := c }

/-- `majLangProgram` is total and realizes `majLangStepFn`. -/
theorem majLangProgram_spec :
    majLangProgram.IsTotal ∧
    ∀ x aux st,
      evalTotal majLangProgram.actionCode (Nat.pair (Nat.pair (encodeWord x) (encodeWord aux)) st) =
        majLangStepFn (x, aux, st) := by
  have h := Classical.choose_spec (exists_total_code_of_computable
    (computable_of_triple computable_majLangStepFn))
  refine ⟨h.1, fun x aux st => ?_⟩
  have hspec := h.2 (Nat.pair (Nat.pair (encodeWord x) (encodeWord aux)) st)
  simpa [majLangProgram, Nat.unpair_pair, decodeWord_encodeWord] using hspec

/-- Exact 1-query evaluation of `majLangProgram` on any oracle `A`, input `x`, and coin word `w`. -/
theorem runMachine_majLangProgram (A : Oracle) (x w : Word) :
    runMachine majLangProgram.toPolyMachine A x w =
      if x = unaryWord x.length then A (false :: w.take (blockCoins x.length)) else false := by
  have hspec := majLangProgram_spec.2
  have hStep0 : majLangProgram.toPolyMachine.step x w 0 =
      if x = unaryWord x.length then
        .query (false :: w.take (blockCoins x.length)) 1 2
      else .halt false := by
    simp only [OracleProgram.toPolyMachine, hspec, majLangStepFn]
    split_ifs <;> simp
  have hStep1 : majLangProgram.toPolyMachine.step x w 1 = .halt false := by
    simp [OracleProgram.toPolyMachine, hspec, majLangStepFn]
  have hStep2 : majLangProgram.toPolyMachine.step x w 2 = .halt true := by
    simp [OracleProgram.toPolyMachine, hspec, majLangStepFn]
  have hLen : (false :: w.take (blockCoins x.length)).length ≤
      majLangProgram.toPolyMachine.maxQueryLen x.length := by
    change (false :: w.take (blockCoins x.length)).length ≤ 10 * (x.length + 1) ^ 1
    simp only [List.length_cons, List.length_take, blockCoins, pow_one]
    omega
  unfold runMachine runMachinePair
  have hsb : majLangProgram.toPolyMachine.stepBound x.length = 2 := by
    change 2 * (x.length + 1) ^ 0 = 2; simp
  have hinit : majLangProgram.toPolyMachine.initState = 0 := rfl
  rw [hsb, hinit]
  by_cases hx : x = unaryWord x.length
  · simp only [eq_true hx, ↓reduceIte] at hStep0 ⊢
    dsimp only [execSteps]
    rw [hStep0]
    simp only [hLen, ↓reduceIte]
    cases hA : A (false :: w.take (blockCoins x.length))
    · simp [hStep1]
    · simp [hStep2]
  · simp only [eq_false hx, ↓reduceIte] at hStep0 ⊢
    dsimp only [execSteps]
    rw [hStep0]

/-- **Generic `BPP^A` Promise Theorem for `MajLang A`:** For EVERY oracle `A` satisfying the
`3/4`-vs-`1/4` density promise on every `diagBlock n`, `MajLang A ∈ BPP^A`. -/
theorem majLang_mem_inBPPA_of_promise {A : Oracle}
    (hProm : ∀ n : ℕ,
      3 * 2 ^ blockCoins n ≤
        4 * ((allWordsOfLen (blockCoins n)).filter (fun r => A (false :: r) = true)).card ∨
      4 * ((allWordsOfLen (blockCoins n)).filter (fun r => A (false :: r) = true)).card ≤
        2 ^ blockCoins n) :
    InBPPA A (MajLang A) := by
  refine ⟨majLangProgram, 10, 1, majLangProgram_spec.1, ?_, ?_⟩
  · intro x hLx
    have hLe : blockCoins x.length ≤ polyBound 10 1 x.length := by
      unfold blockCoins polyBound; simp only [pow_one]; omega
    have hPad : acceptProb majLangProgram.toPolyMachine A x (polyBound 10 1 x.length) =
        acceptProb majLangProgram.toPolyMachine A x (blockCoins x.length) := by
      have hEq : polyBound 10 1 x.length =
          blockCoins x.length + (polyBound 10 1 x.length - blockCoins x.length) := by omega
      rw [hEq]
      refine acceptProb_pad_coins majLangProgram.toPolyMachine majLangProgram.toPolyMachine A x
        (blockCoins x.length) (polyBound 10 1 x.length - blockCoins x.length) fun w _ => ?_
      rw [runMachine_majLangProgram, runMachine_majLangProgram, List.take_take, min_self]
    rw [hPad, two_thirds_le_acceptProb_iff, acceptCount_eq_card_allWordsOfLen]
    have hFilt : ((allWordsOfLen (blockCoins x.length)).filter
        (fun w => runMachine majLangProgram.toPolyMachine A x w = true)) =
        ((allWordsOfLen (blockCoins x.length)).filter (fun r => A (false :: r) = true)) := by
      ext r
      simp only [Finset.mem_filter, mem_allWordsOfLen]
      refine and_congr_right fun hr => ?_
      rw [runMachine_majLangProgram]
      simp only [eq_true hLx.1, ↓reduceIte, ← hr, List.take_length]
    rw [hFilt]
    have h34 := hLx.2
    omega
  · intro x hNotLx
    have hLe : blockCoins x.length ≤ polyBound 10 1 x.length := by
      unfold blockCoins polyBound; simp only [pow_one]; omega
    have hPad : acceptProb majLangProgram.toPolyMachine A x (polyBound 10 1 x.length) =
        acceptProb majLangProgram.toPolyMachine A x (blockCoins x.length) := by
      have hEq : polyBound 10 1 x.length =
          blockCoins x.length + (polyBound 10 1 x.length - blockCoins x.length) := by omega
      rw [hEq]
      refine acceptProb_pad_coins majLangProgram.toPolyMachine majLangProgram.toPolyMachine A x
        (blockCoins x.length) (polyBound 10 1 x.length - blockCoins x.length) fun w _ => ?_
      rw [runMachine_majLangProgram, runMachine_majLangProgram, List.take_take, min_self]
    rw [hPad, acceptProb_le_one_third_iff, acceptCount_eq_card_allWordsOfLen]
    by_cases hx : x = unaryWord x.length
    · have hFilt : ((allWordsOfLen (blockCoins x.length)).filter
          (fun w => runMachine majLangProgram.toPolyMachine A x w = true)) =
          ((allWordsOfLen (blockCoins x.length)).filter (fun r => A (false :: r) = true)) := by
        ext r
        simp only [Finset.mem_filter, mem_allWordsOfLen]
        refine and_congr_right fun hr => ?_
        rw [runMachine_majLangProgram]
        simp only [eq_true hx, ↓reduceIte, ← hr, List.take_length]
      rw [hFilt]
      rcases hProm x.length with hHi | hLo
      · exact False.elim (hNotLx ⟨hx, hHi⟩)
      · omega
    · have hFilt : ((allWordsOfLen (blockCoins x.length)).filter
          (fun w => runMachine majLangProgram.toPolyMachine A x w = true)) = ∅ := by
        ext r
        simp [runMachine_majLangProgram, hx]
      rw [hFilt, Finset.card_empty]
      simp

/-- `MajLang sepOracle ∈ BPP^{sepOracle}`. -/
theorem sepOracle_majLang_in_bpp : InBPPA sepOracle (MajLang sepOracle) :=
  majLang_mem_inBPPA_of_promise sepOracle_diagBlock_promise

/-- `MajLang hellerOracle ∈ BPP^{hellerOracle}`. -/
theorem hellerOracle_majLang_in_bpp : InBPPA hellerOracle (MajLang hellerOracle) :=
  majLang_mem_inBPPA_of_promise hellerOracle_diagBlock_promise

/-- **Flagship Heller 1986 Separation Theorem (`BPP ⊄ NP ∪ co-NP` Relative to `sepOracle`):**
There exists a concrete oracle `A_sep` (`sepOracle`) separating `BPP^{A_sep}` from
`NP^{A_sep} ∪ co-NP^{A_sep}`, while Sipser–Gács–Lautemann still forces
`BPP^{A_sep} ⊆ Σ_2^{P,A_sep} ∩ Π_2^{P,A_sep}`! Thus no relativizing argument can improve
Sipser–Gács–Lautemann to `NP` or `co-NP`. -/
theorem heller86_oracle_bpp_not_in_np_union_conp :
    ∃ A_sep : Oracle,
      (∃ L : Word → Prop, InBPPA A_sep L ∧ ¬ InNPA A_sep L ∧ ¬ InCoNPA A_sep L) ∧
      (∀ L : Word → Prop, InBPPA A_sep L → InSigma2PA A_sep L ∧ InPi2PA A_sep L) :=
  ⟨sepOracle,
    ⟨MajLang sepOracle, sepOracle_majLang_in_bpp, sepOracle_majLang_not_in_np,
      sepOracle_majLang_not_in_conp⟩,
    fun _ h => inBPPA_subset_inSigma2PA_inter_inPi2PA h⟩

/-! ## Section 3: Flagship Exponential Collapse Theorem (`NEXP^{hellerOracle} ⊆ BPP^{hellerOracle}`) -/

/-- `codeTag (pIdx, x, polyBound wc wd |x|, polyBound sc sd |x|)` is primitive recursive in `x`. -/
theorem primrec_codeTag_param (pIdx wc wd sc sd : ℕ) :
    Primrec (fun x : Word =>
      codeTag (pIdx, x, polyBound wc wd x.length, polyBound sc sd x.length)) := by
  unfold codeTag
  have hxlen : Primrec (fun x : Word => x.length) := Primrec.list_length
  have hwExp : Primrec (fun x : Word => polyBound wc wd x.length) :=
    (primrec_polyBound wc wd).comp hxlen
  have ht : Primrec (fun x : Word => polyBound sc sd x.length) :=
    (primrec_polyBound sc sd).comp hxlen
  have h1 : Primrec (fun _ : Word => unaryWord pIdx ++ [false]) :=
    Primrec.const (unaryWord pIdx ++ [false])
  have h2 : Primrec (fun x : Word => unaryWord (polyBound wc wd x.length) ++ [false]) :=
    Primrec.list_append.comp (primrec_unaryWord.comp hwExp) (Primrec.const [false])
  have h3 : Primrec (fun x : Word => unaryWord (polyBound sc sd x.length) ++ [false]) :=
    Primrec.list_append.comp (primrec_unaryWord.comp ht) (Primrec.const [false])
  have h4 : Primrec (fun x : Word => unaryWord x.length ++ [false]) :=
    Primrec.list_append.comp (primrec_unaryWord.comp hxlen) (Primrec.const [false])
  have hBody : Primrec (fun x : Word =>
      ((((((unaryWord pIdx ++ [false]) ++ unaryWord (polyBound wc wd x.length)) ++ [false]) ++
        unaryWord (polyBound sc sd x.length)) ++ [false]) ++
        unaryWord x.length) ++ [false] ++ x) := by
    have ha := Primrec.list_append.comp h1 (primrec_unaryWord.comp hwExp)
    have hb := Primrec.list_append.comp ha (Primrec.const [false])
    have hc := Primrec.list_append.comp hb (primrec_unaryWord.comp ht)
    have hd := Primrec.list_append.comp hc (Primrec.const [false])
    have he := Primrec.list_append.comp hd (primrec_unaryWord.comp hxlen)
    have hf := Primrec.list_append.comp he (Primrec.const [false])
    exact Primrec.list_append.comp hf Primrec.id
  exact (Primrec.list_cons.comp (Primrec.const true) hBody).of_eq fun x => by
    simp [List.append_assoc]

/-- Transition function for the 1-query `BPP^{hellerOracle}` decoder of any `NEXP^{hellerOracle}`
language indexed by `(pIdx, wc, wd, sc, sd)`. -/
def nexpDecodeStepFn (pIdx wc wd sc sd : ℕ) (t : Word × Word × ℕ) : ℕ :=
  let x := t.1
  let aux := t.2.1
  let u : NExpQuery := (pIdx, x, polyBound wc wd x.length, polyBound sc sd x.length)
  let m := blockCoins (queryWeight u)
  match t.2.2 with
  | 0 => encodeQueryAction (codeTag u ++ aux.take m) 1 2
  | 1 => encodeHaltAction false
  | _ => encodeHaltAction true

/-- `nexpDecodeStepFn` is computable for all parameters `(pIdx, wc, wd, sc, sd)`. -/
theorem computable_nexpDecodeStepFn (pIdx wc wd sc sd : ℕ) :
    Computable (nexpDecodeStepFn pIdx wc wd sc sd) := by
  have hx : Primrec (fun t : Word × Word × ℕ => t.1) := Primrec.fst
  have haux : Primrec (fun t : Word × Word × ℕ => t.2.1) := Primrec.fst.comp Primrec.snd
  have hst : Primrec (fun t : Word × Word × ℕ => t.2.2) := Primrec.snd.comp Primrec.snd
  have hxlen : Primrec (fun t : Word × Word × ℕ => t.1.length) := Primrec.list_length.comp hx
  have hwExp := (primrec_polyBound wc wd).comp hxlen
  have ht := (primrec_polyBound sc sd).comp hxlen
  have hW : Primrec (fun t : Word × Word × ℕ =>
      pIdx + t.1.length + polyBound wc wd t.1.length + polyBound sc sd t.1.length) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const pIdx) hxlen) hwExp) ht
  have hm : Primrec (fun t : Word × Word × ℕ =>
      5 * (pIdx + t.1.length + polyBound wc wd t.1.length + polyBound sc sd t.1.length) + 8) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) hW) (Primrec.const 8)
  have hTag := (primrec_codeTag_param pIdx wc wd sc sd).comp hx
  have hqWord := Primrec.list_append.comp hTag (Primrec.list_take.comp hm haux)
  have hqAct := primrec_encodeQueryAction_triple.comp
    (Primrec.pair hqWord (Primrec.pair (Primrec.const 1) (Primrec.const 2)))
  have hAll := Primrec.ite (Primrec.eq.comp hst (Primrec.const 0)) hqAct
    (Primrec.ite (Primrec.eq.comp hst (Primrec.const 1))
      (Primrec.const (encodeHaltAction false))
      (Primrec.const (encodeHaltAction true)))
  refine hAll.to_comp.of_eq fun t => ?_
  unfold nexpDecodeStepFn queryWeight blockCoins
  cases h : t.2.2 with
  | zero => simp
  | succ s1 =>
    cases s1 with
    | zero => simp
    | succ s2 => simp

/-- **Flagship Collapse Inclusion (`NEXP^{hellerOracle} ⊆ BPP^{hellerOracle}`):**
Every language in `NEXP^{hellerOracle}` is decided in `BPP^{hellerOracle}` by a single-query
randomized polynomial-time machine reading `codeBlock (pIdx, x, wExp, t)`. -/
theorem nexp_subset_bpp_hellerOracle {L : Word → Prop} (h : InNEXPA hellerOracle L) :
    InBPPA hellerOracle L := by
  obtain ⟨P, wc, wd, _, hL⟩ := h
  obtain ⟨pIdx, hpIdx⟩ := enumProgram_surjective P
  let sc := P.stepCoeff
  let sd := P.stepDeg
  let deg := max (max wd sd) 1
  let wC := pIdx + 1 + wc + sc
  let rC := 5 * wC + 8
  let lC := 6 * wC + 14
  have hComp := computable_of_triple (computable_nexpDecodeStepFn pIdx wc wd sc sd)
  obtain ⟨c, hcTot, hcSpec⟩ := exists_total_code_of_computable hComp
  let MDec : OracleProgram :=
    { stepCoeff := 2
      stepDeg := 0
      lenCoeff := lC
      lenDeg := deg
      initState := 0
      actionCode := c }
  have hWBound : ∀ n : ℕ,
      pIdx + n + polyBound wc wd n + polyBound sc sd n ≤ polyBound wC deg n := by
    intro n
    have hpow1 : 1 ≤ (n + 1) ^ deg := Nat.one_le_pow deg (n + 1) (Nat.succ_pos n)
    have hpowN : n ≤ (n + 1) ^ deg := by
      have h1 : n + 1 ≤ (n + 1) ^ deg := by
        simpa only [pow_one] using
          Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right (max wd sd) 1)
      omega
    have hwd : (n + 1) ^ wd ≤ (n + 1) ^ deg :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_trans (le_max_left wd sd) (le_max_left _ 1))
    have hsd : (n + 1) ^ sd ≤ (n + 1) ^ deg :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_trans (le_max_right wd sd) (le_max_left _ 1))
    have hp : pIdx ≤ pIdx * (n + 1) ^ deg := by simpa using Nat.mul_le_mul_left pIdx hpow1
    have hwc : polyBound wc wd n ≤ wc * (n + 1) ^ deg := Nat.mul_le_mul_left wc hwd
    have hsc : polyBound sc sd n ≤ sc * (n + 1) ^ deg := Nat.mul_le_mul_left sc hsd
    unfold polyBound at hwc hsc ⊢
    have hexp : wC * (n + 1) ^ deg =
        pIdx * (n + 1) ^ deg + (n + 1) ^ deg + wc * (n + 1) ^ deg + sc * (n + 1) ^ deg := by
      dsimp [wC]; ring
    omega
  have hmBound : ∀ n : ℕ,
      blockCoins (pIdx + n + polyBound wc wd n + polyBound sc sd n) ≤ polyBound rC deg n := by
    intro n
    have hW := hWBound n
    have hpow1 : 1 ≤ (n + 1) ^ deg := Nat.one_le_pow deg (n + 1) (Nat.succ_pos n)
    unfold blockCoins polyBound at hW ⊢
    have hexp : rC * (n + 1) ^ deg = 5 * (wC * (n + 1) ^ deg) + 8 * (n + 1) ^ deg := by
      dsimp [rC]; ring
    omega
  have hLenBound : ∀ x w : Word,
      let u : NExpQuery := (pIdx, x, polyBound wc wd x.length, polyBound sc sd x.length)
      (codeTag u ++ w.take (blockCoins (queryWeight u))).length ≤
        MDec.toPolyMachine.maxQueryLen x.length := by
    intro x w
    dsimp only
    rw [List.length_append, codeTag_length, List.length_take]
    have hW := hWBound x.length
    have hpow1 : 1 ≤ (x.length + 1) ^ deg := Nat.one_le_pow deg (x.length + 1) (Nat.succ_pos _)
    have hpowN : x.length ≤ (x.length + 1) ^ deg := by
      have h1 : x.length + 1 ≤ (x.length + 1) ^ deg := by
        simpa only [pow_one] using
          Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_right (max wd sd) 1)
      omega
    simp only [OracleProgram.toPolyMachine, OracleProgram.polyMaxQueryLen, MDec, polyBound,
      queryWeight, blockCoins] at hW ⊢
    have hexp : lC * (x.length + 1) ^ deg =
        6 * (wC * (x.length + 1) ^ deg) + (x.length + 1) ^ deg + 13 * (x.length + 1) ^ deg := by
      dsimp [lC]; ring
    omega
  have hRunDec : ∀ x w : Word,
      let u : NExpQuery := (pIdx, x, polyBound wc wd x.length, polyBound sc sd x.length)
      runMachine MDec.toPolyMachine hellerOracle x w =
        hellerOracle (codeTag u ++ w.take (blockCoins (queryWeight u))) := by
    intro x w
    dsimp only
    let u : NExpQuery := (pIdx, x, polyBound wc wd x.length, polyBound sc sd x.length)
    have hStep0 : MDec.toPolyMachine.step x w 0 =
        .query (codeTag u ++ w.take (blockCoins (queryWeight u))) 1 2 := by
      simp [OracleProgram.toPolyMachine, MDec, hcSpec, nexpDecodeStepFn, u]
    have hStep1 : MDec.toPolyMachine.step x w 1 = .halt false := by
      simp [OracleProgram.toPolyMachine, MDec, hcSpec, nexpDecodeStepFn]
    have hStep2 : MDec.toPolyMachine.step x w 2 = .halt true := by
      simp [OracleProgram.toPolyMachine, MDec, hcSpec, nexpDecodeStepFn]
    have hLen : (codeTag u ++ w.take (blockCoins (queryWeight u))).length ≤
        MDec.toPolyMachine.maxQueryLen x.length := hLenBound x w
    unfold runMachine runMachinePair
    have hsb : MDec.toPolyMachine.stepBound x.length = 2 := by
      simp [OracleProgram.toPolyMachine, OracleProgram.polyStepBound, MDec, polyBound]
    have hinit : MDec.toPolyMachine.initState = 0 := rfl
    rw [hsb, hinit]
    dsimp only [execSteps]
    rw [hStep0]
    simp only [hLen, ↓reduceIte]
    cases hA : hellerOracle (codeTag u ++ w.take (blockCoins (queryWeight u)))
    · simp [hStep1]
    · simp [hStep2]
  refine ⟨MDec, rC, deg, hcTot, ?_, ?_⟩
  · intro x hLx
    let u : NExpQuery := (pIdx, x, polyBound wc wd x.length, polyBound sc sd x.length)
    have hmLe : blockCoins (queryWeight u) ≤ polyBound rC deg x.length := hmBound x.length
    have hPad : acceptProb MDec.toPolyMachine hellerOracle x (polyBound rC deg x.length) =
        acceptProb MDec.toPolyMachine hellerOracle x (blockCoins (queryWeight u)) := by
      have hEq : polyBound rC deg x.length =
          blockCoins (queryWeight u) + (polyBound rC deg x.length - blockCoins (queryWeight u)) := by
        omega
      rw [hEq]
      refine acceptProb_pad_coins MDec.toPolyMachine MDec.toPolyMachine hellerOracle x
        (blockCoins (queryWeight u)) (polyBound rC deg x.length - blockCoins (queryWeight u))
        fun w _ => ?_
      rw [hRunDec, hRunDec, List.take_take, min_self]
    rw [hPad, two_thirds_le_acceptProb_iff, acceptCount_eq_card_allWordsOfLen]
    have hFilt : ((allWordsOfLen (blockCoins (queryWeight u))).filter
        (fun w => runMachine MDec.toPolyMachine hellerOracle x w = true)) =
        ((allWordsOfLen (blockCoins (queryWeight u))).filter
          (fun r => hellerOracle (codeTag u ++ r) = true)) := by
      ext r
      simp only [Finset.mem_filter, mem_allWordsOfLen]
      refine and_congr_right fun hr => ?_
      rw [hRunDec, ← hr, List.take_length]
    rw [hFilt]
    have hAcc : NExpAccepts hellerOracle u := by
      obtain ⟨w, hwLen, hwRun⟩ := (hL x).mp hLx
      refine ⟨w, hwLen, ?_⟩
      simpa [u, hpIdx, runMachine, runMachinePair, OracleProgram.toExpMachine,
        OracleProgram.polyStepBound, sc, sd] using hwRun
    have h34 := (hellerOracle_codeBlock_density u).1 hAcc
    omega
  · intro x hNotLx
    let u : NExpQuery := (pIdx, x, polyBound wc wd x.length, polyBound sc sd x.length)
    have hmLe : blockCoins (queryWeight u) ≤ polyBound rC deg x.length := hmBound x.length
    have hPad : acceptProb MDec.toPolyMachine hellerOracle x (polyBound rC deg x.length) =
        acceptProb MDec.toPolyMachine hellerOracle x (blockCoins (queryWeight u)) := by
      have hEq : polyBound rC deg x.length =
          blockCoins (queryWeight u) + (polyBound rC deg x.length - blockCoins (queryWeight u)) := by
        omega
      rw [hEq]
      refine acceptProb_pad_coins MDec.toPolyMachine MDec.toPolyMachine hellerOracle x
        (blockCoins (queryWeight u)) (polyBound rC deg x.length - blockCoins (queryWeight u))
        fun w _ => ?_
      rw [hRunDec, hRunDec, List.take_take, min_self]
    rw [hPad, acceptProb_le_one_third_iff, acceptCount_eq_card_allWordsOfLen]
    have hFilt : ((allWordsOfLen (blockCoins (queryWeight u))).filter
        (fun w => runMachine MDec.toPolyMachine hellerOracle x w = true)) =
        ((allWordsOfLen (blockCoins (queryWeight u))).filter
          (fun r => hellerOracle (codeTag u ++ r) = true)) := by
      ext r
      simp only [Finset.mem_filter, mem_allWordsOfLen]
      refine and_congr_right fun hr => ?_
      rw [hRunDec, ← hr, List.take_length]
    rw [hFilt]
    have hNoAcc : ¬ NExpAccepts hellerOracle u := by
      intro hAcc
      apply hNotLx
      rw [hL x]
      obtain ⟨w, hwLen, hwRun⟩ := hAcc
      refine ⟨w, hwLen, ?_⟩
      simpa [u, hpIdx, runMachine, runMachinePair, OracleProgram.toExpMachine,
        OracleProgram.polyStepBound, sc, sd] using hwRun
    have h14 := (hellerOracle_codeBlock_density u).2 hNoAcc
    omega

/-- **Flagship Heller 1986 Collapse + Simultaneous Separation Theorem:**
Relative to `hellerOracle`:
1. `BPP^{hellerOracle} = Σ_2^{P,hellerOracle} = Π_2^{P,hellerOracle} = EXP^{hellerOracle} =
    NEXP^{hellerOracle}` (exact set-theoretic equalities), AND
2. SIMULTANEOUSLY `MajLang hellerOracle ∈ BPP^{hellerOracle} \ (NP^{hellerOracle} ∪
   co-NP^{hellerOracle})`, hence `P`, `NP`, and `co-NP` are ALL strictly separated from `BPP`
   relative to `hellerOracle`! -/
theorem heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp :
    InBPPA hellerOracle = InSigma2PA hellerOracle ∧
    InSigma2PA hellerOracle = InPi2PA hellerOracle ∧
    InPi2PA hellerOracle = InEXPA hellerOracle ∧
    InEXPA hellerOracle = InNEXPA hellerOracle ∧
    (InBPPA hellerOracle (MajLang hellerOracle) ∧
      ¬ InNPA hellerOracle (MajLang hellerOracle) ∧
      ¬ InCoNPA hellerOracle (MajLang hellerOracle)) ∧
    InPA hellerOracle ≠ InBPPA hellerOracle ∧
    InNPA hellerOracle ≠ InBPPA hellerOracle ∧
    InCoNPA hellerOracle ≠ InBPPA hellerOracle := by
  have h1 : InBPPA hellerOracle = InSigma2PA hellerOracle := by
    funext L; apply propext
    exact ⟨inBPPA_subset_inSigma2PA,
      fun h => nexp_subset_bpp_hellerOracle (inEXPA_subset_inNEXPA (inSigma2PA_subset_inEXPA h))⟩
  have h2 : InSigma2PA hellerOracle = InPi2PA hellerOracle := by
    funext L; apply propext
    exact ⟨fun h => inBPPA_subset_inPi2PA (h1.symm ▸ h),
      fun h => inBPPA_subset_inSigma2PA
        (nexp_subset_bpp_hellerOracle (inEXPA_subset_inNEXPA (inPi2PA_subset_inEXPA h)))⟩
  have h3 : InPi2PA hellerOracle = InEXPA hellerOracle := by
    funext L; apply propext
    exact ⟨inPi2PA_subset_inEXPA,
      fun h => inBPPA_subset_inPi2PA (nexp_subset_bpp_hellerOracle (inEXPA_subset_inNEXPA h))⟩
  have h4 : InEXPA hellerOracle = InNEXPA hellerOracle := by
    funext L; apply propext
    exact ⟨inEXPA_subset_inNEXPA, fun h => inBPPA_subset_inEXPA (nexp_subset_bpp_hellerOracle h)⟩
  have hPne : InPA hellerOracle ≠ InBPPA hellerOracle := by
    intro hEq
    have hP : InPA hellerOracle (MajLang hellerOracle) := hEq ▸ hellerOracle_majLang_in_bpp
    exact hellerOracle_majLang_not_in_np (inPA_subset_inNPA hP)
  have hNPne : InNPA hellerOracle ≠ InBPPA hellerOracle := by
    intro hEq
    exact hellerOracle_majLang_not_in_np (hEq ▸ hellerOracle_majLang_in_bpp)
  have hCoNPne : InCoNPA hellerOracle ≠ InBPPA hellerOracle := by
    intro hEq
    exact hellerOracle_majLang_not_in_conp (hEq ▸ hellerOracle_majLang_in_bpp)
  exact ⟨h1, h2, h3, h4,
    ⟨hellerOracle_majLang_in_bpp, hellerOracle_majLang_not_in_np, hellerOracle_majLang_not_in_conp⟩,
    hPne, hNPne, hCoNPne⟩

/-- Existential form of Heller's exponential collapse theorem. -/
theorem heller86_exists_oracle_bpp_eq_nexp :
    ∃ A_exp : Oracle,
      InBPPA A_exp = InSigma2PA A_exp ∧
      InSigma2PA A_exp = InPi2PA A_exp ∧
      InPi2PA A_exp = InEXPA A_exp ∧
      InEXPA A_exp = InNEXPA A_exp ∧
      InNPA A_exp ≠ InBPPA A_exp ∧
      InCoNPA A_exp ≠ InBPPA A_exp :=
  ⟨hellerOracle,
    heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp.1,
    heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp.2.1,
    heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp.2.2.1,
    heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp.2.2.2.1,
    heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp.2.2.2.2.2.2.1,
    heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp.2.2.2.2.2.2.2⟩

/-! ## Section 4: Tight Relativization Boundaries & Kernel-Checked `n = 4` `decide` Witnesses -/

/-- **Tight Relativization Boundaries of `BPP` (Heller 1986):**
Unites the universal relativizing ceiling (`∀ A, BPP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A}`),
the lower separation oracle `sepOracle` (`BPP ⊄ NP ∪ co-NP`), and the upper collapse oracle
`hellerOracle` (`NP, co-NP ⊊ BPP = Σ_2^P = Π_2^P = EXP = NEXP`). -/
theorem heller86_tight_relativization_boundaries :
    (∀ (A : Oracle) (L : Word → Prop), InBPPA A L → InSigma2PA A L ∧ InPi2PA A L) ∧
    (InBPPA sepOracle (MajLang sepOracle) ∧
      ¬ InNPA sepOracle (MajLang sepOracle) ∧ ¬ InCoNPA sepOracle (MajLang sepOracle)) ∧
    (InBPPA hellerOracle = InSigma2PA hellerOracle ∧
      InSigma2PA hellerOracle = InPi2PA hellerOracle ∧
      InPi2PA hellerOracle = InEXPA hellerOracle ∧
      InEXPA hellerOracle = InNEXPA hellerOracle) ∧
    (InBPPA hellerOracle (MajLang hellerOracle) ∧
      ¬ InNPA hellerOracle (MajLang hellerOracle) ∧
      ¬ InCoNPA hellerOracle (MajLang hellerOracle)) :=
  ⟨fun _ _ h => inBPPA_subset_inSigma2PA_inter_inPi2PA h,
    ⟨sepOracle_majLang_in_bpp, sepOracle_majLang_not_in_np, sepOracle_majLang_not_in_conp⟩,
    ⟨heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp.1,
      heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp.2.1,
      heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp.2.2.1,
      heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp.2.2.2.1⟩,
    heller86_oracle_bpp_eq_sigma2_eq_pi2_eq_exp_eq_nexp.2.2.2.2.1⟩

/-- Concrete `n = 4` (`16` strings) adversary query set `Q = {0, 5, 10}` (`q = 3 < 4`). -/
def witnessQ4 : List (Fin 16) := [⟨0, by decide⟩, ⟨5, by decide⟩, ⟨10, by decide⟩]

/-- Concrete YES block on `Fin 16`: `false` on `witnessQ4`, `true` on all `13` remaining strings. -/
def witnessYesBlock4 (i : Fin 16) : Bool := !(i ∈ witnessQ4)

/-- Concrete NO block on `Fin 16`: `true` on `witnessQ4`, `false` on all `13` remaining strings. -/
def witnessNoBlock4 (i : Fin 16) : Bool := decide (i ∈ witnessQ4)

/-- Count of `true` entries in a Boolean table on `Fin 16`. -/
def countTrue16 (f : Fin 16 → Bool) : ℕ :=
  ((List.finRange 16).filter (fun i => f i)).length

/-- **Kernel-Checked `n = 4` Concrete Adversary Witness (`decide`):**
For `n = 4` (`16` strings) and `q = 3 < 4` queried indices `{0, 5, 10}`:
- `witnessYesBlock4` matches all-`false` on every query in `witnessQ4` yet has `13/16 ≥ 3/4 ≥ 2/3`
  `true` strings;
- `witnessNoBlock4` matches all-`true` on every query in `witnessQ4` yet has `3/16 ≤ 1/4 ≤ 1/3`
  `true` strings;
- A `16`-query exact count cleanly separates them (`13 ≥ 12` vs `3 ≤ 4`). -/
theorem witness_n4_heller_adversary_decide :
    witnessQ4.length = 3 ∧
    (∀ i ∈ witnessQ4, witnessYesBlock4 i = false) ∧
    (∀ i ∈ witnessQ4, witnessNoBlock4 i = true) ∧
    countTrue16 witnessYesBlock4 = 13 ∧
    countTrue16 witnessNoBlock4 = 3 ∧
    3 * 16 ≤ 4 * countTrue16 witnessYesBlock4 ∧
    2 * 16 ≤ 3 * countTrue16 witnessYesBlock4 ∧
    4 * countTrue16 witnessNoBlock4 ≤ 16 ∧
    3 * countTrue16 witnessNoBlock4 ≤ 16 := by
  decide

/-- **Kernel-Checked Exhaustive `n = 4` `≤ 3`-Query Adversary Theorem (`decide`):**
Over ALL `4096` triples `(a, b, c) : Fin 16 × Fin 16 × Fin 16`, hiding a `3`-query branch inside a
`16`-element block ALWAYS leaves at least `13/16 ≥ 3/4 ≥ 2/3` YES mass and at most `3/16 ≤ 1/4 ≤ 1/3`
NO mass, killing EVERY `≤ 3`-query deterministic or nondeterministic branch! -/
theorem witness_n4_all_3query_branches_fooled_decide :
    ∀ a b c : Fin 16,
      let yesCnt := countTrue16 (fun i => !(i == a || i == b || i == c))
      let noCnt := countTrue16 (fun i => i == a || i == b || i == c)
      3 * 16 ≤ 4 * yesCnt ∧ 2 * 16 ≤ 3 * yesCnt ∧
      4 * noCnt ≤ 16 ∧ 3 * noCnt ≤ 16 := by
  decide

/-- **Kernel-Checked `n = 4` Sharpness Witness (`decide`):**
Full `16`-query exact counting on `Fin 16` decides the `3/4`-vs-`1/4` threshold with zero error
on both concrete blocks and matches their densities (`12 ≤ 13` and `¬ 12 ≤ 3`). -/
theorem witness_n4_exact_16query_sharpness_decide :
    (12 ≤ countTrue16 witnessYesBlock4) ∧ ¬ (12 ≤ countTrue16 witnessNoBlock4) ∧
    (4 ≤ countTrue16 witnessYesBlock4) ∧ (countTrue16 witnessNoBlock4 ≤ 4) := by
  decide

end PNP.Heller86
