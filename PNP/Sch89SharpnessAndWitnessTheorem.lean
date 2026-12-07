/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Sch89OracleMachineAndClassesCore
import PNP.Sch89BPOperatorAndAmplificationCore
import PNP.Sch89UniversalLownessAndPHCollapseCore

/-!
# Sharpness Contrasts and Executable `decide` Witnesses (Schöning 1989)

Building on `PNP.Sch89OracleMachineAndClassesCore`, `PNP.Sch89BPOperatorAndAmplificationCore`, and
`PNP.Sch89UniversalLownessAndPHCollapseCore`, this module proves three tight sharpness contrasts
for Uwe Schöning, *"Probabilistic complexity classes and lowness"*, *Journal of Computer and System
Sciences* **39**(1):84–100, 1989 (`doi:10.1016/0022-0000(89)90020-2`; *SCT '87*, pp. 2–8, 1987,
`doi:10.1109/psct.1987.10319246`), together with four executable `decide`-verified witnesses:

1. **Section 1 — Two-Sidedness Sharpness (`AM ∩ co-AM` vs `AM`):**
   - `sch89_onesided_am_oracle_escapes_am_unless_collapse`: If `NP ⊆ Low(AM)` — or even if any
     single `NP`-hard oracle `S` lies in `Low(AM)` — then `co-NP ⊆ P^S ⊆ AM^S = AM`, forcing
     `PH = Σ_2^P = Π_2^P = AM = co-AM`. Hence `AM ∩ co-AM` cannot be weakened to one-sided `AM`
     without collapsing `PH`.
2. **Section 2 — Strict Gap Sharpness (`ε < 1/2` vs `ε = 1/2`):**
   - `sch89_half_gap_trivializes_bp`: At `ε = 1/2`, `InBPGap (1/2) (InP emptyOracle) L` holds for
     EVERY language `L : Word → Bool` via a single unbiased coin flip;
   - `sch89_zero_gap_majority_invariant`: For every `R ≥ 1` and every odd repetition count
     `2 * H + 1`, majority repetition leaves an unbiased `1/2` predicate at exact density `1/2`
     (zero error reduction);
   - `sch89_zero_gap_amplification_fails`: Packages both failure modes alongside concrete `InPP`
     strict-majority recognition of the `PP`-style majority-bit predicate `majBitsLang`.
3. **Section 3 — Lowness-Level Sharpness (`k = 2` Is Exact for `BPP`):**
   - `sch89_bpp_low_for_p_iff_p_eq_bpp`: Proves `(BPP ⊆ Low(P) ↔ BPP ⊆ P)`,
     `BPP ⊆ Low(NP) → BPP ⊆ NP`, and `BPP ⊆ Low(co-NP) → BPP ⊆ co-NP`, showing `k = 2` is the
     exact unconditional level for `BPP ⊆ Low(Σ_k^P) ∩ Low(Π_k^P)` without derandomizing `BPP`.
4. **Section 4 — Four Executable `decide`-Checked Witnesses:**
   - `sch89_witness1_maj3_amplification_decide`: Exact 3-repetition majority amplification from
     `3/4` to `54/64 = 27/32 > 3/4` (error `10/64 = 5/32 < 1/4`) over all 64 coins in `wordsOfLen 6`;
   - `sch89_witness2_sipser_lautemann_f2_3_decide`: Exact 2-shift Sipser–Lautemann covering witness
     over `𝔽_2³` (`6/8` set covered by 2 shifts; `2/8` set uncovered by every pair of shifts);
   - `sch89_witness3_shared_coin_am_coam_oracle_decide`: Exact shared-randomness 2-query
     `AM ∩ co-AM` oracle-simulation witness verifying both completeness and soundness on positive
     and negative queries simultaneously across `6/8 ≥ 3/4` shared Arthur coins;
   - `sch89_witness4_half_boundary_maj3_decide`: Exact `ε = 1/2` boundary witness where `4/8`
     accepting 3-bit coins stay at exact `256/512 = 1/2` under 3-repetition majority.
-/

set_option autoImplicit false

namespace PNP.Sch89

/-! ## Section 1: Two-Sidedness Sharpness (`AM ∩ co-AM` vs `AM`) -/

/-- Polynomial-time Turing `NP`-hardness: every language in `NP` is decided in `P^S`. -/
def IsNPHardTuring (S : Word → Bool) : Prop :=
  ∀ L : Word → Bool, InNP emptyOracle L → InP S L

/-- Every language `L` is decided in `P^L` via a single oracle query `.query .id`. -/
theorem inP_self_oracle (L : Word → Bool) : InP L L :=
  ⟨.query .id, fun _ => rfl⟩

/-- The complement `!L` is decided in `P^L` via `.not (.query .id)`. -/
theorem inP_compl_oracle (L : Word → Bool) : InP L (fun x => !L x) :=
  ⟨.not (.query .id), fun _ => rfl⟩

/-- **Sharpness Contrast 1 (`sch89_onesided_am_oracle_escapes_am_unless_collapse`):**
Two-sidedness (`AM ∩ co-AM`) in Schöning's lowness theorem cannot be weakened to one-sided `AM`
(or even `NP`) without collapsing `PH` to `Σ_2^P = Π_2^P = AM = co-AM`:
1. If `NP ⊆ Low(AM)`, then `co-NP ⊆ AM` and `PH = Σ_2^P = Π_2^P = AM = co-AM`;
2. Even for any single `NP`-hard oracle `S` (such as `SAT`), `S ∈ Low(AM)` forces
   `co-NP ⊆ P^S ⊆ AM^S = AM`, collapsing `PH = Σ_2^P = Π_2^P = AM = co-AM`. -/
theorem sch89_onesided_am_oracle_escapes_am_unless_collapse :
    ((∀ A : Word → Bool, InNP emptyOracle A → IsLowFor InAM A) →
      (∀ L : Word → Bool, InCoNP emptyOracle L → InAM emptyOracle L) ∧
      (∀ L : Word → Bool, InPH emptyOracle L ↔ InSigmaP 2 emptyOracle L) ∧
      (∀ L : Word → Bool, InSigmaP 2 emptyOracle L ↔ InPiP 2 emptyOracle L) ∧
      (∀ L : Word → Bool, InSigmaP 2 emptyOracle L ↔ InAM emptyOracle L) ∧
      (∀ L : Word → Bool, InAM emptyOracle L ↔ InCoAM emptyOracle L)) ∧
    (∀ S : Word → Bool, IsNPHardTuring S → IsLowFor InAM S →
      (∀ L : Word → Bool, InCoNP emptyOracle L → InP S L) ∧
      (∀ L : Word → Bool, InCoNP emptyOracle L → InAM emptyOracle L) ∧
      (∀ L : Word → Bool, InPH emptyOracle L ↔ InSigmaP 2 emptyOracle L) ∧
      (∀ L : Word → Bool, InSigmaP 2 emptyOracle L ↔ InPiP 2 emptyOracle L) ∧
      (∀ L : Word → Bool, InSigmaP 2 emptyOracle L ↔ InAM emptyOracle L) ∧
      (∀ L : Word → Bool, InAM emptyOracle L ↔ InCoAM emptyOracle L)) := by
  constructor
  · intro hNPlow
    have hCoNP_AM : ∀ L : Word → Bool, InCoNP emptyOracle L → InAM emptyOracle L := by
      intro L hL
      have hcompNP : InNP emptyOracle (fun x => !L x) :=
        (inPiP_iff_compl_inSigmaP 1 emptyOracle L).mp hL
      have hLinP : InP (fun x => !L x) L := by
        refine ⟨.not (.query .id), fun x => ?_⟩
        simp [evalB, evalW]
      exact hNPlow _ hcompNP L (inBPP_subset_inAM (inP_subset_inBPP hLinP))
    have hc := sch89_conp_in_am_collapses_ph hCoNP_AM
    exact ⟨hCoNP_AM, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
  · intro S hHard hSlow
    have hCoNP_PS : ∀ L : Word → Bool, InCoNP emptyOracle L → InP S L := by
      intro L hL
      have hcompP : InP S (fun x => !L x) :=
        hHard _ ((inPiP_iff_compl_inSigmaP 1 emptyOracle L).mp hL)
      have hdbl : (fun x => !!L x) = L := funext fun x => Bool.not_not (L x)
      simpa only [hdbl] using inP_compl hcompP
    have hCoNP_AM : ∀ L : Word → Bool, InCoNP emptyOracle L → InAM emptyOracle L :=
      fun L hL => hSlow L (inBPP_subset_inAM (inP_subset_inBPP (hCoNP_PS L hL)))
    have hc := sch89_conp_in_am_collapses_ph hCoNP_AM
    exact ⟨hCoNP_PS, hCoNP_AM, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩

/-! ## Section 2: Strict Gap Sharpness (`ε < 1/2` vs `ε = 1/2` and `PP`) -/

/-- Unbiased single-coin predicate reading the leading bit of `r`. -/
def firstBitPred (r : Word) : Bool := r.getD 0 false

/-- Bitwise complement of a binary word. -/
def wordNot (w : Word) : Word := w.map (!·)

/-- `wordNot` preserves word length. -/
@[simp] theorem wordNot_length (w : Word) : (wordNot w).length = w.length := by
  simp [wordNot]

/-- `wordNot` is an exact involution. -/
@[simp] theorem wordNot_wordNot (w : Word) : wordNot (wordNot w) = w := by
  induction w with
  | nil => rfl
  | cons b t ih => simp only [wordNot, List.map_cons, Bool.not_not] at ih ⊢; rw [ih]

/-- `wordNot` commutes with `sliceBlock`. -/
theorem sliceBlock_wordNot (r : Word) (R j : Nat) :
    sliceBlock (wordNot r) R j = wordNot (sliceBlock r R j) := by
  simp [sliceBlock, wordNot, List.map_drop, List.map_take]

/-- On any nonempty word, `firstBitPred (wordNot w) = !firstBitPred w`. -/
theorem firstBitPred_wordNot {w : Word} (hw : 0 < w.length) :
    firstBitPred (wordNot w) = !firstBitPred w := by
  cases w with
  | nil => simp at hw
  | cons b t => simp [firstBitPred, wordNot]

/-- On any `r` of length `S * R` with `1 ≤ R`, complementing `r` flips every `R`-bit block's
leading bit, sending `blockCount firstBitPred R S r` to `S - blockCount firstBitPred R S r`. -/
theorem blockCount_firstBitPred_wordNot {R : Nat} (hR : 1 ≤ R) (S : Nat) {r : Word}
    (hr : r.length = S * R) :
    blockCount firstBitPred R S (wordNot r) + blockCount firstBitPred R S r = S := by
  have hcompl := blockCount_add_not firstBitPred R S r
  have heq : blockCount firstBitPred R S (wordNot r) =
      blockCount (fun u => !firstBitPred u) R S r := by
    unfold blockCount
    refine List.countP_congr fun j hj => ?_
    have hj' : j < S := List.mem_range.mp hj
    have hjb : (j + 1) * R ≤ r.length := by rw [hr]; exact Nat.mul_le_mul_right R (by omega)
    have hbl : (sliceBlock r R j).length = R := sliceBlock_length_eq hjb
    rw [sliceBlock_wordNot, firstBitPred_wordNot (by omega)]
  rw [heq, Nat.add_comm]; exact hcompl

private theorem filter_length_involution_compl {m : Nat} (P : Word → Bool)
    (hinv : ∀ r : Word, r.length = m → P (wordNot r) = !P r) :
    2 * ((wordsOfLen m).filter P).length = 2 ^ m := by
  have hpart : ((wordsOfLen m).filter P).length +
      ((wordsOfLen m).filter fun r => !P r).length = (wordsOfLen m).length := by
    have hgen : ∀ l : List Word,
        (l.filter P).length + (l.filter fun r => !P r).length = l.length := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.filter_cons, List.length_cons]
        cases P a <;> simp <;> omega
    exact hgen (wordsOfLen m)
  have hbij : ((wordsOfLen m).filter fun r => !P r).length = ((wordsOfLen m).filter P).length := by
    have hnd1 : ((wordsOfLen m).filter fun r => !P r).Nodup := (wordsOfLen_nodup m).filter _
    have hnd2 : ((wordsOfLen m).filter P).Nodup := (wordsOfLen_nodup m).filter _
    have hinj : ∀ a b : Word, wordNot a = wordNot b → a = b := fun a b h => by
      have := congrArg wordNot h; simpa using this
    have hle1 : ((wordsOfLen m).filter fun r => !P r).length ≤ ((wordsOfLen m).filter P).length := by
      have hsub : (((wordsOfLen m).filter fun r => !P r).map wordNot) ⊆ (wordsOfLen m).filter P := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨r, hr, rfl⟩
        rcases List.mem_filter.mp hr with ⟨hrm, hrp⟩
        have hrl : r.length = m := (mem_wordsOfLen_iff m r).mp hrm
        refine List.mem_filter.mpr ⟨(mem_wordsOfLen_iff m _).mpr (by simp [hrl]), ?_⟩
        rw [hinv r hrl]; exact hrp
      have hnd : (((wordsOfLen m).filter fun r => !P r).map wordNot).Nodup :=
        hnd1.map fun a b h => hinj a b h
      simpa [List.length_map] using hnd.length_le_of_subset hsub
    have hle2 : ((wordsOfLen m).filter P).length ≤ ((wordsOfLen m).filter fun r => !P r).length := by
      have hsub : (((wordsOfLen m).filter P).map wordNot) ⊆ (wordsOfLen m).filter fun r => !P r := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨r, hr, rfl⟩
        rcases List.mem_filter.mp hr with ⟨hrm, hrp⟩
        have hrl : r.length = m := (mem_wordsOfLen_iff m r).mp hrm
        refine List.mem_filter.mpr ⟨(mem_wordsOfLen_iff m _).mpr (by simp [hrl]), ?_⟩
        rw [hinv r hrl, hrp]; rfl
      have hnd : (((wordsOfLen m).filter P).map wordNot).Nodup :=
        hnd2.map fun a b h => hinj a b h
      simpa [List.length_map] using hnd.length_le_of_subset hsub
    exact Nat.le_antisymm hle1 hle2
  rw [wordsOfLen_length, hbij] at hpart
  omega

/-- **Exact `ε = 1/2` Majority-Invariance (`sch89_zero_gap_majority_invariant`):**
For EVERY block length `R ≥ 1` and EVERY odd repetition count `2 * H + 1`, majority repetition of
an unbiased `1/2` predicate `firstBitPred` stays at exact density `1/2` — zero error reduction. -/
theorem sch89_zero_gap_majority_invariant {R : Nat} (hR : 1 ≤ R) (H : Nat) :
    2 * ((wordsOfLen ((2 * H + 1) * R)).filter fun r =>
      decide (H + 1 ≤ blockCount firstBitPred R (2 * H + 1) r)).length =
      2 ^ ((2 * H + 1) * R) := by
  apply filter_length_involution_compl
  intro r hr
  have hsum := blockCount_firstBitPred_wordNot hR (2 * H + 1) hr
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- **Trivialization of `BP_{1/2}` (`sch89_half_gap_trivializes_bp`):**
Relaxing the strict gap `ε < 1/2` to `ε = 1/2` makes `InBPGap (1/2) (InP emptyOracle) L` hold for
EVERY language `L : Word → Bool` (including uncomputable languages), via a single unbiased coin! -/
theorem sch89_half_gap_trivializes_bp (L : Word → Bool) :
    InBPGap (1 / 2 : ℚ) (InP emptyOracle) L := by
  let pCoin : OracleBoolProg := .bitAt (.snd .id) (.const [])
  refine ⟨fun y => firstBitPred (sndWord y), 1, 0,
    ⟨pCoin, fun y => by simp [pCoin, evalB, evalW, firstBitPred]⟩, fun x => ?_⟩
  have hcnt : errCount (fun y => firstBitPred (sndWord y)) L 1 x = 1 := by
    unfold errCount
    simp only [sndWord_pairWord, wordsOfLen, firstBitPred]
    cases L x <;> decide
  simp only [Nat.pow_zero, Nat.mul_one, errFrac, hcnt]
  norm_num

/-- Concrete clocked `PP^O` (`Probabilistic Polynomial Time`): strict `> 1/2` majority threshold
with no separation gap (`2 ^ R < 2 * |{r : p(x, r) = true}| ↔ L x = true`). -/
def InPP (O : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (p : OracleBoolProg) (c d : Nat), ∀ x : Word,
    let R := c * (x.length + 1) ^ d
    2 ^ R < 2 * ((wordsOfLen R).filter fun r => evalB O p (pairWord x r)).length ↔ L x = true

/-- Canonical majority-of-bits language: accepts `x` iff strictly more than half of `x`'s bits
are `true`. -/
def majBitsLang (x : Word) : Bool :=
  decide (x.length < 2 * x.count true)

/-- `majBitsLang` is recognized in `PP` (`InPP emptyOracle majBitsLang`) with `0` extra coins
(deterministic threshold already inside `P ⊆ PP`), and every `P^O` language lies in `PP^O`. -/
theorem inP_subset_inPP {O L : Word → Bool} (h : InP O L) : InPP O L := by
  rcases h with ⟨p, hp⟩
  refine ⟨.comp p (.fst .id), 0, 0, fun x => ?_⟩
  simp only [Nat.zero_mul, wordsOfLen, List.filter_cons, List.filter_nil,
    evalB, evalW, fstWord_pairWord, hp x]
  cases L x <;> decide

/-- **Sharpness Contrast 2 (`sch89_zero_gap_amplification_fails`):**
Strict gap `ε < 1/2` is mathematically necessary for `BP` amplification and shift-covering:
1. At `ε = 1/2`, `BP_{1/2} · P` trivializes to ALL languages `Word → Bool`;
2. Majority repetition of `firstBitPred` (`1/2` accepting) stays identically at `1/2` for all
   `R ≥ 1` and all odd `2 * H + 1`;
3. Strict majority threshold `InPP` contains all of `P` (including `majBitsLang`). -/
theorem sch89_zero_gap_amplification_fails :
    (∀ L : Word → Bool, InBPGap (1 / 2 : ℚ) (InP emptyOracle) L) ∧
    (∀ R : Nat, 1 ≤ R → ∀ H : Nat,
      2 * ((wordsOfLen ((2 * H + 1) * R)).filter fun r =>
        decide (H + 1 ≤ blockCount firstBitPred R (2 * H + 1) r)).length =
        2 ^ ((2 * H + 1) * R)) ∧
    InPP emptyOracle majBitsLang := by
  refine ⟨sch89_half_gap_trivializes_bp, fun R hR H => sch89_zero_gap_majority_invariant hR H, ?_⟩
  apply inP_subset_inPP
  -- `majBitsLang x` is computed in `P` via `.countGe (.append .id .id)`? Simpler:
  -- `2 * x.count true > x.length` ↔ `x.length + 1 ≤ (List.range (2 * x.length)).countP (fun i => x[i/2])`?
  -- Even simpler: `x.length < 2 * x.count true ↔ x.length + 1 ≤ x.count true + x.count true`,
  -- so use `countGe` over `2 * |x|` where index `j` reads `x[j]` for `j < |x|` and `x[j - |x|]`!
  -- Wait: `x ++ x` has length `2 * |x|` and `(x ++ x).count true = 2 * x.count true`!!
  let eXX : OracleWordProg := .append .id .id
  let eThr : OracleWordProg := .append .id (.const [true])
  refine ⟨.countGe eXX eThr (.bitAt (.comp eXX (.fst .id)) (.snd .id)), fun x => ?_⟩
  have hcnt : (List.range (x ++ x).length).countP (fun i => (x ++ x).getD i false) =
      2 * x.count true := by
    have hgen : ∀ l : Word, (List.range l.length).countP (fun i => l.getD i false) = l.count true := by
      intro l; induction l with
      | nil => simp
      | cons b t ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
        have htail : (List.range t.length).countP ((fun i => (b :: t).getD i false) ∘ Nat.succ) =
            (List.range t.length).countP (fun i => t.getD i false) := by
          refine List.countP_congr fun i _ => Iff.rfl
        rw [htail, ih]
        cases b <;> simp
    rw [hgen (x ++ x), List.count_append]; omega
  simp only [evalB, evalW, eXX, eThr, fstWord_pairWord, sndWord_pairWord, List.length_append,
    List.length_singleton, List.length_replicate, majBitsLang]
  rw [show x.length + x.length = (x ++ x).length by simp, hcnt]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]; omega

/-! ## Section 3: Lowness-Level Sharpness (`k = 2` Is Exact for `BPP`) -/

/-- **Sharpness Contrast 3 (`sch89_bpp_low_for_p_iff_p_eq_bpp`):**
`k = 2` is the exact unconditional lowness level for `BPP` without derandomizing `BPP`:
1. `BPP ⊆ Low(P) ↔ BPP = P` (equivalently `BPP ⊆ P`, since `P ⊆ BPP` holds unconditionally);
2. `BPP ⊆ Low(NP) → BPP ⊆ NP`;
3. `BPP ⊆ Low(co-NP) → BPP ⊆ co-NP`;
4. Unconditionally, `BPP ⊆ Low(Σ_2^P) ∩ Low(Π_2^P)`. -/
theorem sch89_bpp_low_for_p_iff_p_eq_bpp :
    ((∀ A : Word → Bool, InBPP emptyOracle A → IsLowFor InP A) ↔
      (∀ L : Word → Bool, InBPP emptyOracle L ↔ InP emptyOracle L)) ∧
    ((∀ A : Word → Bool, InBPP emptyOracle A → IsLowFor InNP A) →
      (∀ L : Word → Bool, InBPP emptyOracle L → InNP emptyOracle L)) ∧
    ((∀ A : Word → Bool, InBPP emptyOracle A → IsLowFor InCoNP A) →
      (∀ L : Word → Bool, InBPP emptyOracle L → InCoNP emptyOracle L)) ∧
    (∀ A : Word → Bool, InBPP emptyOracle A →
      IsLowFor (InSigmaP 2) A ∧ IsLowFor (InPiP 2) A) := by
  refine ⟨?_, ?_, ?_, fun A hA =>
      ⟨(sch89_bpp_low_for_bpp_am_and_sigma2 hA).2.2.2.2.1,
       (sch89_bpp_low_for_bpp_am_and_sigma2 hA).2.2.2.2.2.1⟩⟩
  · constructor
    · intro hlow L
      exact ⟨fun hL => hlow L hL L (inP_self_oracle L), inP_subset_inBPP⟩
    · intro heq A hA L ⟨p, hp⟩
      obtain ⟨pA_raw, hpA⟩ := (heq A).mp hA
      let pA := clearOracleProg pA_raw
      let pA_ctx : OracleBoolProg := .comp pA (.snd .id)
      refine ⟨.comp (substB pA_ctx p) (.pair (.const []) .id), fun x => ?_⟩
      have hsub := (eval_subst_mutual emptyOracle pA_ctx []).2 p x
      have hO : (fun q => evalB emptyOracle pA_ctx (pairWord [] q)) = A := funext fun q => by
        simp [pA_ctx, pA, evalB, evalW, evalB_clearOracleProg, hpA]
      rw [hO] at hsub
      simpa [evalB, evalW, hp x] using hsub
  · intro hlow L hL
    exact hlow L hL L (inP_subset_inNP (inP_self_oracle L))
  · intro hlow L hL
    exact hlow L hL L (inP_subset_inCoNP (inP_self_oracle L))

/-! ## Section 4: Four Executable `decide`-Checked Witnesses -/

/-- Single 2-bit block predicate accepting `3/4` of `{0,1}²` (rejecting only `[false, false]`). -/
def maj3BasePred (u : Word) : Bool := u != [false, false]

/-- **Executable Witness 1 (`sch89_witness1_maj3_amplification_decide`):**
Exact 3-repetition majority amplification from `p = 3/4` (3 of 4 in `wordsOfLen 2`) to
`54 / 64 = 27 / 32 > 3 / 4` (error `10 / 64 = 5 / 32 < 1 / 4`) over all 64 coins in `wordsOfLen 6`. -/
theorem sch89_witness1_maj3_amplification_decide :
    ((wordsOfLen 2).filter maj3BasePred).length = 3 ∧
    ((wordsOfLen 6).filter fun r => decide (2 ≤ blockCount maj3BasePred 2 3 r)).length = 54 ∧
    ((wordsOfLen 6).filter fun r => !(decide (2 ≤ blockCount maj3BasePred 2 3 r))).length = 10 ∧
    54 * 4 > 3 * 64 ∧ 10 * 4 < 64 := by
  decide

/-- Concrete `6/8` (`3/4`-density) accepting subset of `𝔽_2³` (`wordsOfLen 3`). -/
def slBigSet3 (v : Word) : Bool := v != [false, false, false] && v != [false, false, true]

/-- Complementary `2/8` (`1/4`-density) subset of `𝔽_2³` (`wordsOfLen 3`). -/
def slSmallSet3 (v : Word) : Bool := !slBigSet3 v

/-- **Executable Witness 2 (`sch89_witness2_sipser_lautemann_f2_3_decide`):**
Exact 2-shift Sipser–Lautemann covering witness over `𝔽_2³` (`wordsOfLen 3`):
1. `slBigSet3` has exact size `6 / 8` and is completely covered by the 2 shifts
   `u₁ = [false, false, false]`, `u₂ = [true, false, false]`;
2. `slSmallSet3` has exact size `2 / 8` and CANNOT be covered by any pair `(u₁, u₂)` of shifts. -/
theorem sch89_witness2_sipser_lautemann_f2_3_decide :
    ((wordsOfLen 3).filter slBigSet3).length = 6 ∧
    ((wordsOfLen 3).all fun r =>
      slBigSet3 (wordXor r [false, false, false]) || slBigSet3 (wordXor r [true, false, false])) =
      true ∧
    ((wordsOfLen 3).filter slSmallSet3).length = 2 ∧
    ((wordsOfLen 3).all fun u₁ => (wordsOfLen 3).all fun u₂ =>
      (wordsOfLen 3).any fun r => !(slSmallSet3 (wordXor r u₁) || slSmallSet3 (wordXor r u₂))) =
      true := by
  decide

/-- Toy 2-bit oracle (`0, 2 ↦ true`; `1, 3 ↦ false`) for Witness 3. -/
def toyOracle (q : Fin 4) : Bool := q.val % 2 == 0

/-- Toy `AM` verifier for `toyOracle` over `Fin 8` Arthur coins and `Fin 2` Merlin witnesses:
each query has exact `7/8` good coins (1 bad coin `r = q.val`). -/
def toyPosV (q : Fin 4) (r : Fin 8) (z : Fin 2) : Bool :=
  if toyOracle q then
    if r.val == q.val then false else z.val == 1
  else
    r.val == q.val && z.val == 1

/-- Toy `co-AM` verifier for `!toyOracle` over `Fin 8` Arthur coins and `Fin 2` Merlin witnesses:
each query has exact `7/8` good coins (1 bad coin `r = q.val`). -/
def toyNegV (q : Fin 4) (r : Fin 8) (z : Fin 2) : Bool :=
  if !toyOracle q then
    if r.val == q.val then false else z.val == 1
  else
    r.val == q.val && z.val == 1

/-- Verifies a 2-query Merlin transcript `(b₁, z₁, b₂, z₂)` on positive query `0` and negative
query `1` under a single shared Arthur coin `r : Fin 8`. -/
def toyVerify2Q (r : Fin 8) (b₁ : Bool) (z₁ : Fin 2) (b₂ : Bool) (z₂ : Fin 2) : Bool :=
  (if b₁ then toyPosV 0 r z₁ else toyNegV 0 r z₁) &&
  (if b₂ then toyPosV 1 r z₂ else toyNegV 1 r z₂)

/-- **Executable Witness 3 (`sch89_witness3_shared_coin_am_coam_oracle_decide`):**
Exact shared-randomness 2-query `AM ∩ co-AM` oracle-simulation witness over `Fin 8` Arthur coins:
1. Positive query `q₁ = 0` (`toyOracle 0 = true`) and negative query `q₂ = 1` (`toyOracle 1 = false`)
   each have `7/8` good coins;
2. Exactly `6/8 = 3/4` shared Arthur coins `r ∈ Fin 8` simultaneously satisfy BOTH completeness
   (an honest Merlin transcript `(true, 1, false, 1)` passes `toyVerify2Q`) AND soundness (EVERY
   accepted Merlin transcript `(b₁, z₁, b₂, z₂)` satisfies `b₁ = toyOracle 0 ∧ b₂ = toyOracle 1`). -/
theorem sch89_witness3_shared_coin_am_coam_oracle_decide :
    ((List.finRange 8).filter fun r =>
      ((List.finRange 2).any fun z => toyPosV 0 r z) &&
      !((List.finRange 2).any fun z => toyNegV 0 r z)).length = 7 ∧
    ((List.finRange 8).filter fun r =>
      ((List.finRange 2).any fun z => toyNegV 1 r z) &&
      !((List.finRange 2).any fun z => toyPosV 1 r z)).length = 7 ∧
    ((List.finRange 8).filter fun r =>
      toyVerify2Q r true 1 false 1 &&
      ([false, true].all fun b₁ => (List.finRange 2).all fun z₁ =>
        [false, true].all fun b₂ => (List.finRange 2).all fun z₂ =>
          !toyVerify2Q r b₁ z₁ b₂ z₂ || (b₁ == toyOracle 0 && b₂ == toyOracle 1))).length = 6 := by
  decide

/-- **Executable Witness 4 (`sch89_witness4_half_boundary_maj3_decide`):**
Exact `ε = 1/2` boundary witness where `firstBitPred` on 3-bit coins (`4/8` accepting) fails
majority amplification under 3 repetitions: across all `8³ = 512` triples in `Fin 8³`, exactly
`256 / 512 = 1/2` accept (and on `wordsOfLen 6` with 2-bit blocks, `32 / 64 = 1/2` accept — zero
error reduction). -/
theorem sch89_witness4_half_boundary_maj3_decide :
    ((wordsOfLen 3).filter firstBitPred).length = 4 ∧
    ((wordsOfLen 6).filter fun r => decide (2 ≤ blockCount firstBitPred 2 3 r)).length = 32 ∧
    ((List.finRange 8).map fun a => ((List.finRange 8).map fun b =>
      ((List.finRange 8).filter fun c =>
        decide (2 ≤ (if a.val < 4 then 1 else 0) + (if b.val < 4 then 1 else 0) +
          (if c.val < 4 then 1 else 0))).length).sum).sum = 256 ∧
    2 * 256 = 512 := by
  decide

end PNP.Sch89
