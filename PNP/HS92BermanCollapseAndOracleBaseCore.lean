/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE for details.
-/

import PNP.HS92PaddableIsoAndDisjointPairsCore

/-!
# Homer–Selman (1992): Berman `EXP^A` Length-Increasing Trick & Band-0 Oracle Base

This module develops two foundational components of the Homer–Selman (1992) unified oracle
construction:

1. **Berman's (1977) Length-Increasing `1-1` Reduction Trick (`EXP^A`)**:
   Every language `L ∈ EXP^A` reduces to any `EXP^A`-hard language `B ∈ EXP^A` via a
   polynomial-time, `1-1`, strictly length-increasing reduction (`berman_exp_complete_oneOne_li`).
   Combined with `EXP^A ⊆ Σ_2^{P,A}` and the absence of `P^A`-inseparable disjoint `NP^A` pairs,
   this yields `p`-isomorphism of all `Σ_2^{P,A}`-complete languages.
2. **Three-Band Disjoint Query Encoding, Finite Tables, and Well-Founded Band-0 Oracle (`q0Oracle`)**:
   Prefix-free band tags, conflict-free finite Band-1/2 oracle tables, and the length-well-founded
   Band-0 oracle `q0Oracle` supporting Rackoff's iterative prefix-search separator.

## References

- L. Berman (1977), *Polynomial Reducibilities and Complete Sets*, Ph.D. thesis, Cornell Univ.
- S. Homer and A. L. Selman (1992), *Oracles for Structural Properties: The Isomorphism Problem
  and Public-Key Cryptography*, J. Comput. System Sci. 44(2):287–301,
  `doi:10.1016/0022-0000(92)90023-c`.
-/

namespace PNP.HS92


/-! ## Section 1: Berman's (1977) `EXP^A` Length-Increasing Trick & `Σ_2^{P,A}`-Isomorphism -/

-- Elementary growth ratio: for `M ≥ 2 * d`, `(M + 1) ^ d ≤ 2 * M ^ d`.
private theorem pow_succ_le_two_mul_pow : ∀ (d M : Nat), 2 * d ≤ M → (M + 1) ^ d ≤ 2 * M ^ d := by
  have hinv : ∀ (k M : Nat), 2 * k ≤ M → (M + 1) ^ k * (M - k) ≤ M ^ (k + 1) := by
    intro k; induction k with
    | zero => intro M _; simp
    | succ k ih =>
      intro M hM
      have hprev := ih M (by omega)
      have hstep : (M + 1) * (M - (k + 1)) ≤ M * (M - k) := by
        have h1 : M - (k + 1) + 1 = M - k := by omega
        have h2 : (M + 1) * (M - (k + 1)) + (k + 1) = M * (M - k) := by
          zify [show k + 1 ≤ M by omega, show k ≤ M by omega]; ring
        omega
      calc (M + 1) ^ (k + 1) * (M - (k + 1))
          = (M + 1) ^ k * ((M + 1) * (M - (k + 1))) := by rw [Nat.pow_succ]; ring
        _ ≤ (M + 1) ^ k * (M * (M - k)) := Nat.mul_le_mul_left _ hstep
        _ = M * ((M + 1) ^ k * (M - k)) := by ring
        _ ≤ M * M ^ (k + 1) := Nat.mul_le_mul_left _ hprev
        _ = M ^ (k + 2) := by rw [Nat.pow_succ]; ring
  intro d M hM
  cases M with
  | zero =>
    have hd : d = 0 := by omega
    subst hd; simp
  | succ m =>
    have h1 := hinv d (m + 1) hM
    have h2 : (m + 1) ≤ 2 * (m + 1 - d) := by omega
    have h3 : (m + 1 + 1) ^ d * (m + 1) ≤ 2 * (m + 1) ^ d * (m + 1) := by
      calc (m + 1 + 1) ^ d * (m + 1)
          ≤ (m + 1 + 1) ^ d * (2 * (m + 1 - d)) := Nat.mul_le_mul_left _ h2
        _ = 2 * ((m + 1 + 1) ^ d * (m + 1 - d)) := by ring
        _ ≤ 2 * (m + 1) ^ (d + 1) := Nat.mul_le_mul_left 2 h1
        _ = 2 * (m + 1) ^ d * (m + 1) := by rw [Nat.pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos m)

/-- Every polynomial clock `polyBound c d n` is eventually dominated by `2 ^ (2 * n) - 1`. -/
theorem polyBound_le_two_pow_two_mul_eventually (c d : Nat) :
    ∃ K : Nat, ∀ n : Nat, K ≤ n → polyBound c d n ≤ 2 ^ (2 * n) - 1 := by
  let n₀ := 2 * d
  let T := (c + 1) * (n₀ + 2) ^ d + 1
  refine ⟨n₀ + T, fun n hn => ?_⟩
  set t := n - n₀
  have hnt : n = n₀ + t := by omega
  have hstep : ∀ s : Nat, (n₀ + s + 2) ^ d ≤ 2 ^ s * (n₀ + 2) ^ d := by
    intro s; induction s with
    | zero => simp
    | succ s ih =>
      have hr : (n₀ + (s + 1) + 2) ^ d ≤ 2 * (n₀ + s + 2) ^ d := by
        rw [show n₀ + (s + 1) + 2 = (n₀ + s + 2) + 1 by omega]
        exact pow_succ_le_two_mul_pow d (n₀ + s + 2) (by unfold n₀; omega)
      calc (n₀ + (s + 1) + 2) ^ d ≤ 2 * (n₀ + s + 2) ^ d := hr
        _ ≤ 2 * (2 ^ s * (n₀ + 2) ^ d) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (s + 1) * (n₀ + 2) ^ d := by rw [Nat.pow_succ]; ring
  have h1 : (c + 1) * (n + 2) ^ d + 1 ≤ T * 2 ^ t := by
    have hs := hstep t
    rw [← hnt] at hs
    have hpos : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
    have hmul : (c + 1) * (n + 2) ^ d ≤ (c + 1) * (2 ^ t * (n₀ + 2) ^ d) := Nat.mul_le_mul_left _ hs
    have hre : (c + 1) * (2 ^ t * (n₀ + 2) ^ d) = ((c + 1) * (n₀ + 2) ^ d) * 2 ^ t := by ring
    unfold T; nlinarith
  have hTle : T ≤ 2 ^ t := le_trans (by omega : T ≤ t) (Nat.le_of_lt Nat.lt_two_pow_self)
  have h2 : T * 2 ^ t ≤ 2 ^ (2 * n) := by
    calc T * 2 ^ t ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul_right _ hTle
      _ = 2 ^ (2 * t) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold polyBound; omega

/-- Every polynomial `polyBound c d (3 * m + 10)` is eventually dominated by `2 ^ m`. -/
theorem polyBound_three_mul_le_two_pow_eventually (c d : Nat) :
    ∃ M : Nat, ∀ m : Nat, M ≤ m → polyBound c d (3 * m + 10) ≤ 2 ^ m := by
  have hstep6 : ∀ (k M : Nat), 12 * k ≤ M → (M + 6) ^ k ≤ 2 * M ^ k := by
    intro k M hM
    have hinv6 : ∀ (j : Nat), 12 * j ≤ M → (M + 6) ^ j * (M - 6 * j) ≤ M ^ (j + 1) := by
      intro j; induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hmul : (M + 6) * (M - 6 * (j + 1)) ≤ M * (M - 6 * j) := by
          have h2 : (M + 6) * (M - 6 * (j + 1)) + (36 * j + 36) = M * (M - 6 * j) := by
            zify [show 6 * (j + 1) ≤ M by omega, show 6 * j ≤ M by omega]; ring
          omega
        calc (M + 6) ^ (j + 1) * (M - 6 * (j + 1))
            = (M + 6) ^ j * ((M + 6) * (M - 6 * (j + 1))) := by rw [Nat.pow_succ]; ring
          _ ≤ (M + 6) ^ j * (M * (M - 6 * j)) := Nat.mul_le_mul_left _ hmul
          _ = M * ((M + 6) ^ j * (M - 6 * j)) := by ring
          _ ≤ M * M ^ (j + 1) := Nat.mul_le_mul_left _ hprev
          _ = M ^ (j + 2) := by rw [Nat.pow_succ]; ring
    cases M with
    | zero =>
      have hk : k = 0 := by omega
      subst hk; simp
    | succ m =>
      have h1 := hinv6 k hM
      have h2 : m + 1 ≤ 2 * (m + 1 - 6 * k) := by omega
      have h3 : (m + 1 + 6) ^ k * (m + 1) ≤ 2 * (m + 1) ^ k * (m + 1) := by
        calc (m + 1 + 6) ^ k * (m + 1)
            ≤ (m + 1 + 6) ^ k * (2 * (m + 1 - 6 * k)) := Nat.mul_le_mul_left _ h2
          _ = 2 * ((m + 1 + 6) ^ k * (m + 1 - 6 * k)) := by ring
          _ ≤ 2 * (m + 1) ^ (k + 1) := Nat.mul_le_mul_left 2 h1
          _ = 2 * (m + 1) ^ k * (m + 1) := by rw [Nat.pow_succ]; ring
      exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos m)
  let m₀ := 4 * d
  let T := (c + 1) * (3 * (m₀ + 1) + 12) ^ d + 1
  refine ⟨m₀ + 2 * T, fun m hm => ?_⟩
  set s := (m - m₀) / 2
  have hsge : T ≤ s := by omega
  have hle_even : 3 * m + 12 ≤ 3 * (m₀ + 1) + 12 + 6 * s := by omega
  have hgrow : ∀ k : Nat, (3 * (m₀ + 1) + 12 + 6 * k) ^ d ≤ 2 ^ k * (3 * (m₀ + 1) + 12) ^ d := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hr : (3 * (m₀ + 1) + 12 + 6 * (k + 1)) ^ d ≤ 2 * (3 * (m₀ + 1) + 12 + 6 * k) ^ d := by
        rw [show 3 * (m₀ + 1) + 12 + 6 * (k + 1) = (3 * (m₀ + 1) + 12 + 6 * k) + 6 by omega]
        exact hstep6 d _ (by unfold m₀; omega)
      calc (3 * (m₀ + 1) + 12 + 6 * (k + 1)) ^ d ≤ 2 * (3 * (m₀ + 1) + 12 + 6 * k) ^ d := hr
        _ ≤ 2 * (2 ^ k * (3 * (m₀ + 1) + 12) ^ d) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) * (3 * (m₀ + 1) + 12) ^ d := by rw [Nat.pow_succ]; ring
  have h1 : polyBound c d (3 * m + 10) ≤ T * 2 ^ s := by
    unfold polyBound
    have hpow := le_trans (Nat.pow_le_pow_left hle_even d) (hgrow s)
    have hmul : (c + 1) * (3 * m + 10 + 2) ^ d ≤ (c + 1) * (2 ^ s * (3 * (m₀ + 1) + 12) ^ d) :=
      Nat.mul_le_mul_left _ hpow
    have hre : (c + 1) * (2 ^ s * (3 * (m₀ + 1) + 12) ^ d) =
        ((c + 1) * (3 * (m₀ + 1) + 12) ^ d) * 2 ^ s := by ring
    have hpos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by omega)
    unfold T; nlinarith
  have hT2 : T ≤ 2 ^ s := le_trans hsge (Nat.le_of_lt Nat.lt_two_pow_self)
  calc polyBound c d (3 * m + 10) ≤ T * 2 ^ s := h1
    _ ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul_right _ hT2
    _ = 2 ^ (2 * s) := by rw [← Nat.pow_add]; congr 1; omega
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)

/-- `bitsToNat (List.replicate m true) = 2 ^ m - 1`. -/
theorem bitsToNat_replicate_true (m : Nat) : bitsToNat (List.replicate m true) = 2 ^ m - 1 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, bitsToNat, ↓reduceIte, ih, Nat.pow_succ]
    have := Nat.one_le_pow k 2 (by omega); omega

/-- Tagged universal clocked evaluator `evalTag A z`: decodes `codeW = fst (fst z)` and simulates
`decodeProg (bitsToNat codeW)` on `z` for `2 ^ (2 * z.length) - 1` steps. -/
def evalTag (A : Oracle) (z : Word) : Option Word :=
  (runProg A (decodeProg (bitsToNat (evalPrim .fst (evalPrim .fst z)))) z (2 ^ (2 * z.length) - 1)).1

/-- `encodeOptWord (evalTag A z)` lies in `InFExp A`. -/
theorem evalTag_inFExp (A : Oracle) : InFExp A (fun z => encodeOptWord (evalTag A z)) := by
  let pPrep : OracleWordProg :=
    .pair (.seq (.prim .fst) (.prim .fst))
      (.pair (.seq (.seq (.pair .id .id) (.prim .appendPair)) (.prim .unaryOfLen)) .id)
  have hPrepFP : InFP A (fun z =>
      pairWord (evalPrim .fst (evalPrim .fst z)) (pairWord (List.replicate (2 * z.length) true) z)) :=
    inFP_of_eq (inFP_pair (inFP_comp (inFP_fst A) (inFP_fst A))
      (inFP_pair (inFP_comp (inFP_comp (inFP_pair (inFP_id A) (inFP_id A)) (inFP_appendPair A))
        (inFP_unaryOfLen A)) (inFP_id A))) (fun z => by simp [evalPrim, two_mul])
  rcases hPrepFP with ⟨pP, cP, dP, hpP⟩
  let C := cP + 8
  let D := max dP 1
  refine ⟨.seq pP .simClocked, C, D, fun z => ?_⟩
  set bud := 2 ^ (2 * z.length) - 1
  set sub := runProg A (decodeProg (bitsToNat (evalPrim .fst (evalPrim .fst z)))) z bud
  set out := encodeOptWord sub.1
  have houtLen : out.length ≤ z.length + bud + 1 := by
    cases hs : sub.1 with
    | none => simp [out, hs, encodeOptWord]
    | some y =>
      have hi := (runProg_invariants A bud _ z).2.2.2 y hs
      simp only [out, hs, encodeOptWord, List.length_cons]; omega
  set F_sim := bud + out.length + 1
  have hFsim : F_sim ≤ 2 ^ (2 * z.length + 3) := by
    have h1 : z.length + 3 ≤ 4 * 2 ^ (2 * z.length) := by
      have := Nat.lt_two_pow_self (n := 2 * z.length)
      have := Nat.one_le_pow (2 * z.length) 2 (by omega)
      omega
    have hsp : 2 ^ (2 * z.length + 3) = 8 * 2 ^ (2 * z.length) := by rw [Nat.pow_add]; norm_num; ring
    unfold F_sim bud at houtLen ⊢; omega
  have hTot : polyBound cP dP z.length + F_sim ≤ 2 ^ polyBound C D z.length := by
    have h1 : polyBound cP dP z.length ≤ 2 ^ polyBound cP dP z.length := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : polyBound cP dP z.length ≤ polyBound C D z.length - 1 := by
      have hle := polyBound_mono_cd (n := z.length) (le_refl cP) (le_max_left dP 1)
      have hpos : 1 ≤ (z.length + 2) ^ D := Nat.one_le_pow _ _ (by omega)
      have hlt : polyBound cP dP z.length + 1 ≤ polyBound C D z.length := by
        unfold C polyBound at hle ⊢; nlinarith
      omega
    have h3 : 2 * z.length + 3 ≤ polyBound C D z.length - 1 := by
      have hx : z.length + 2 ≤ (z.length + 2) ^ D := by
        calc z.length + 2 = (z.length + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (z.length + 2) ^ D := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hpos : 1 ≤ (z.length + 2) ^ D := Nat.one_le_pow _ _ (by omega)
      have hlt : 2 * z.length + 4 ≤ polyBound C D z.length := by unfold C polyBound; nlinarith
      omega
    have hpa := Nat.pow_le_pow_right (n := 2) (by omega) h2
    have hpb := Nat.pow_le_pow_right (n := 2) (by omega) h3
    have hge1 : 1 ≤ polyBound C D z.length := polyBound_pos _ _ _
    have hsp : 2 ^ polyBound C D z.length =
        2 ^ (polyBound C D z.length - 1) + 2 ^ (polyBound C D z.length - 1) := by
      conv_lhs => rw [show polyBound C D z.length = (polyBound C D z.length - 1) + 1 by omega]
      rw [Nat.pow_succ]; omega
    omega
  apply runProg_fst_mono (fuel₁ := polyBound cP dP z.length + F_sim) _ hTot
  obtain ⟨r1, qs1, hr1, hrem1⟩ := runProg_halts_with_slack (Δ := F_sim) (hpP z)
  rw [runProg, hr1]
  have hr1le : r1 ≤ polyBound cP dP z.length + F_sim := by
    have := (runProg_invariants A (polyBound cP dP z.length + F_sim) pP z).1; rw [hr1] at this; exact this
  simp only [hr1le, ↓reduceDIte]
  rw [runProg]; simp only [unpairWord_pairWord]
  have hbit : bitsToNat (List.replicate (2 * z.length) true) = bud := bitsToNat_replicate_true (2 * z.length)
  have hbud : bud + 1 ≤ r1 := by unfold F_sim at hrem1; omega
  simp only [hbit, hbud, ↓reduceDIte]
  have hcost : bud + out.length + 1 ≤ r1 := hrem1
  simp only [show encodeOptWord (runProg A (decodeProg (bitsToNat (evalPrim .fst (evalPrim .fst z)))) z bud).1 =
    out from rfl, hcost, ↓reduceIte, evalTag]
  rfl

private theorem prevLenLex_len_le (w : Word) : (prevLenLex w).length ≤ w.length := by
  unfold prevLenLex
  cases hr : wordRank w with
  | zero => simp
  | succ r => exact len_le_of_wordRank_le (by rw [wordRank_rankToWord, hr]; omega)

-- Downward scan step used in Berman's diagonal language `bermanDiagLang`.
private def bermanScanBody (A : Oracle) (L : Word → Bool) (st : Word) : Word :=
  let tag := evalPrim .fst st
  let r1 := evalPrim .snd st
  let y := evalPrim .fst r1
  let r2 := evalPrim .snd r1
  let cur := evalPrim .fst r2
  let ans := evalPrim .snd r2
  let ans' := if evalTag A (pairWord tag cur) == some y then boolToWord (!L cur) else ans
  pairWord tag (pairWord y (pairWord (prevLenLex cur) ans'))

/-- **Berman's (1977) Diagonal Language `bermanDiagLang A L B`:**
On `z = pairWord tag x`, simulates `evalTag A z`:
- if it halts with `some y` of length `≤ z.length`, outputs `!B y` (enforcing strict length increase);
- if it halts with `some y` of length `> z.length` and collides with some `x'` of smaller `wordRank`
  (`wordRank x' < wordRank x`), takes the smallest such `r` and outputs `!L (rankToWord r)`
  (enforcing injectivity with zero recursion);
- otherwise outputs `L x`. -/
def bermanDiagLang (A : Oracle) (L B : Word → Bool) (z : Word) : Bool :=
  let tag := evalPrim .fst z
  let x := evalPrim .snd z
  match evalTag A z with
  | none => L x
  | some y =>
    if y.length ≤ z.length then !B y
    else if x.isEmpty then L []
    else
      let fin := iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p))
        (List.replicate (2 ^ (x.length + 1)) true)
        (pairWord tag (pairWord y (pairWord (prevLenLex x) (boolToWord (L x)))))
      wordToBool (evalPrim .snd (evalPrim .snd (evalPrim .snd fin)))

-- Exact characterization of `bermanScanBody` downward scan from `rankToWord k` down to `0`.
private theorem bermanScan_down (A : Oracle) (L : Word → Bool) (tag y : Word) :
    ∀ (k : Nat) (ans : Bool),
      iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p)) (List.replicate (k + 1) true)
        (pairWord tag (pairWord y (pairWord (rankToWord k) (boolToWord ans)))) =
      pairWord tag (pairWord y (pairWord [] (boolToWord
        (if h : ∃ r ≤ k, evalTag A (pairWord tag (rankToWord r)) = some y then
          !L (rankToWord (Nat.find h))
        else ans)))) := by
  intro k; induction k with
  | zero =>
    intro ans
    simp only [List.replicate_succ, List.replicate_zero, iterCountdown, bermanScanBody, evalPrim,
      unpairWord_pairWord, prevLenLex, wordRank_rankToWord]
    have h0 : rankToWord 0 = [] := by decide
    rw [h0]
    by_cases he : evalTag A (pairWord tag []) = some y
    · have hex : ∃ r ≤ 0, evalTag A (pairWord tag (rankToWord r)) = some y := ⟨0, le_refl _, by rw [h0]; exact he⟩
      have hfind : Nat.find hex = 0 := by have := (Nat.find_spec hex).1; omega
      simp only [he, beq_self_eq_true, ↓reduceIte, hex, ↓reduceDIte, hfind, h0]
    · have hno : ¬ ∃ r ≤ 0, evalTag A (pairWord tag (rankToWord r)) = some y := by
        rintro ⟨r, hr, hrt⟩
        have hr0 : r = 0 := by omega
        subst hr0; rw [h0] at hrt; exact he hrt
      simp only [beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ↓reduceIte, hno, ↓reduceDIte]
  | succ k ih =>
    intro ans
    rw [List.replicate_succ, iterCountdown]
    have hstep : bermanScanBody A L (evalPrim .snd (pairWord (true :: List.replicate (k + 1) true)
        (pairWord tag (pairWord y (pairWord (rankToWord (k + 1)) (boolToWord ans)))))) =
        pairWord tag (pairWord y (pairWord (rankToWord k) (boolToWord
          (if evalTag A (pairWord tag (rankToWord (k + 1))) = some y then !L (rankToWord (k + 1)) else ans)))) := by
      simp only [bermanScanBody, evalPrim, unpairWord_pairWord, prevLenLex, wordRank_rankToWord]
      by_cases he : evalTag A (pairWord tag (rankToWord (k + 1))) = some y <;> simp [he]
    rw [hstep, ih]
    congr 1; congr 1; congr 1; congr 1
    by_cases hk : ∃ r ≤ k, evalTag A (pairWord tag (rankToWord r)) = some y
    · have hks : ∃ r ≤ k + 1, evalTag A (pairWord tag (rankToWord r)) = some y := by
        rcases hk with ⟨r, hr, he⟩; exact ⟨r, by omega, he⟩
      have hfeq : Nat.find hk = Nat.find hks := by
        apply le_antisymm
        · have hsp := Nat.find_spec hks
          have hle1 : Nat.find hks ≤ Nat.find hk := by
            have h0 := Nat.find_spec hk; exact Nat.find_min' hks ⟨by omega, h0.2⟩
          have hle2 : Nat.find hk ≤ k := (Nat.find_spec hk).1
          exact Nat.find_min' hk ⟨by omega, hsp.2⟩
        · have h0 := Nat.find_spec hk; exact Nat.find_min' hks ⟨by omega, h0.2⟩
      simp only [hk, hks, ↓reduceDIte, hfeq]
    · by_cases htop : evalTag A (pairWord tag (rankToWord (k + 1))) = some y
      · have hks : ∃ r ≤ k + 1, evalTag A (pairWord tag (rankToWord r)) = some y := ⟨k + 1, le_refl _, htop⟩
        have hfeq : Nat.find hks = k + 1 := by
          apply le_antisymm
          · exact (Nat.find_spec hks).1
          · by_contra hlt
            have hs := Nat.find_spec hks
            exact hk ⟨Nat.find hks, by omega, hs.2⟩
        simp only [hk, hks, htop, ↓reduceDIte, ↓reduceIte, hfeq]
      · have hno : ¬ ∃ r ≤ k + 1, evalTag A (pairWord tag (rankToWord r)) = some y := by
          rintro ⟨r, hr, he⟩
          cases eq_or_lt_of_le hr with
          | inl hreq => subst hreq; exact htop he
          | inr hlt => exact hk ⟨r, by omega, he⟩
        simp only [hk, hno, htop, ↓reduceDIte, ↓reduceIte]

-- Extra steps at `cur = []` are idempotent once `r = 0` has been scanned!
private theorem bermanScan_extra (A : Oracle) (L : Word → Bool) (tag y : Word) :
    ∀ (m : Nat) (ans : Bool),
      iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p)) (List.replicate m true)
        (pairWord tag (pairWord y (pairWord [] (boolToWord ans)))) =
      pairWord tag (pairWord y (pairWord [] (boolToWord
        (if m = 0 then ans else if evalTag A (pairWord tag []) = some y then !L [] else ans)))) := by
  intro m; induction m with
  | zero => intro ans; simp [iterCountdown]
  | succ m ih =>
    intro ans
    rw [List.replicate_succ, iterCountdown]
    have hp0 : prevLenLex [] = [] := by decide
    have hs : bermanScanBody A L (evalPrim .snd (pairWord (true :: List.replicate m true)
        (pairWord tag (pairWord y (pairWord [] (boolToWord ans)))))) =
        pairWord tag (pairWord y (pairWord [] (boolToWord
          (if evalTag A (pairWord tag []) = some y then !L [] else ans)))) := by
      simp only [bermanScanBody, evalPrim, unpairWord_pairWord, hp0]
      by_cases he : evalTag A (pairWord tag []) = some y <;> simp [he]
    rw [hs, ih]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      by_cases he : evalTag A (pairWord tag []) = some y <;> simp [he]

/-- Exact semantic characterization of `bermanDiagLang A L B (pairWord tag x)` when
`evalTag A (pairWord tag x) = some y` and `(pairWord tag x).length < y.length`. -/
theorem bermanDiagLang_spec {A : Oracle} {L B : Word → Bool} {tag x y : Word}
    (hev : evalTag A (pairWord tag x) = some y) (hli : (pairWord tag x).length < y.length) :
    bermanDiagLang A L B (pairWord tag x) =
      if h : ∃ r < wordRank x, evalTag A (pairWord tag (rankToWord r)) = some y then
        !L (rankToWord (Nat.find h))
      else L x := by
  have hnotle : ¬ y.length ≤ (pairWord tag x).length := by omega
  have hfst (a b : Word) : evalPrim .fst (pairWord a b) = a := by simp [evalPrim]
  have hsnd (a b : Word) : evalPrim .snd (pairWord a b) = b := by simp [evalPrim]
  simp only [bermanDiagLang, hfst, hsnd, hev, hnotle, ↓reduceIte]
  cases hx : x with
  | nil =>
    have hr0 : wordRank [] = 0 := by decide
    have hno : ¬ ∃ r < wordRank [], evalTag A (pairWord tag (rankToWord r)) = some y := by
      rw [hr0]; rintro ⟨r, hr, _⟩; omega
    simp [hno]
  | cons b bs =>
    have hpos : 0 < wordRank (b :: bs) := by
      unfold wordRank; simp only [List.length_cons]
      have := Nat.one_le_pow bs.length 2 (by omega); rw [Nat.pow_succ]; omega
    set k := wordRank (b :: bs) - 1
    have hk_eq : k + 1 = wordRank (b :: bs) := by omega
    have hprev : prevLenLex (b :: bs) = rankToWord k := by
      unfold prevLenLex; rw [← hk_eq]
    have hMge : k + 1 ≤ 2 ^ ((b :: bs).length + 1) := by
      rw [hk_eq]; unfold wordRank
      have hlt := bitsToNat_lt_two_pow (b :: bs).reverse
      simp only [List.length_reverse] at hlt
      have hsp : 2 ^ ((b :: bs).length + 1) = 2 ^ (b :: bs).length + 2 ^ (b :: bs).length := by
        rw [Nat.pow_succ]; omega
      omega
    have hsp : List.replicate (2 ^ ((b :: bs).length + 1)) true =
        List.replicate (k + 1) true ++ List.replicate (2 ^ ((b :: bs).length + 1) - (k + 1)) true := by
      rw [← List.replicate_add]; congr 1; omega
    have hApp : ∀ (a b' st : Word),
        iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p)) (a ++ b') st =
        iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p)) b'
          (iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p)) a st) := by
      intro a; induction a with
      | nil => intro _ _; rfl
      | cons _ as iha =>
        intro b' st; simp only [List.cons_append, iterCountdown, evalPrim, unpairWord_pairWord]; exact iha _ _
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hprev]
    have hfin : iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p))
        (List.replicate (2 ^ ((b :: bs).length + 1)) true)
        (pairWord tag (pairWord y (pairWord (rankToWord k) (boolToWord (L (b :: bs)))))) =
      iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p))
        (List.replicate (2 ^ ((b :: bs).length + 1) - (k + 1)) true)
        (iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p)) (List.replicate (k + 1) true)
          (pairWord tag (pairWord y (pairWord (rankToWord k) (boolToWord (L (b :: bs))))))) := by
      rw [hsp, hApp]
    rw [hfin, bermanScan_down, bermanScan_extra]
    simp only [evalPrim, unpairWord_pairWord, wordToBool_boolToWord]
    have hlt_iff : ∀ r, r ≤ k ↔ r < wordRank (b :: bs) := fun r => by omega
    have h0 : rankToWord 0 = [] := by decide
    by_cases hex : ∃ r ≤ k, evalTag A (pairWord tag (rankToWord r)) = some y
    · have hex' : ∃ r < wordRank (b :: bs), evalTag A (pairWord tag (rankToWord r)) = some y := by
        rcases hex with ⟨r, hr, he⟩; exact ⟨r, (hlt_iff r).mp hr, he⟩
      have hfeq : Nat.find hex = Nat.find hex' := by
        apply le_antisymm
        · exact Nat.find_min' _ (let h := Nat.find_spec hex'; ⟨(hlt_iff _).mpr h.1, h.2⟩)
        · exact Nat.find_min' _ (let h := Nat.find_spec hex; ⟨(hlt_iff _).mp h.1, h.2⟩)
      simp only [hex, hex', ↓reduceDIte, hfeq]
      split_ifs with hm0 h0y
      · rfl
      · have hf0 : Nat.find hex' = 0 := by
          have := Nat.find_min' hex' ⟨hpos, by rw [h0]; exact h0y⟩; omega
        rw [hf0, h0]
      · rfl
    · have hex' : ¬ ∃ r < wordRank (b :: bs), evalTag A (pairWord tag (rankToWord r)) = some y := by
        rintro ⟨r, hr, he⟩; exact hex ⟨r, (hlt_iff r).mpr hr, he⟩
      have h0no : evalTag A (pairWord tag []) ≠ some y := by
        intro h0y; exact hex' ⟨0, hpos, by rw [h0]; exact h0y⟩
      simp only [hex, hex', ↓reduceDIte, h0no, ↓reduceIte, ite_self]

-- Helper: `bermanScanBody` always leaves a `boolToWord bb` in its answer slot.
private theorem bermanScan_ans_is_bool (A : Oracle) (L : Word → Bool) (tag y : Word) :
    ∀ (m : Nat) (cur : Word) (ans : Bool),
      ∃ bb : Bool, evalPrim .snd (evalPrim .snd (evalPrim .snd
        (iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p)) (List.replicate m true)
          (pairWord tag (pairWord y (pairWord cur (boolToWord ans))))))) = boolToWord bb := by
  intro m; induction m with
  | zero => intro cur ans; exact ⟨ans, by simp [iterCountdown, evalPrim]⟩
  | succ m ih =>
    intro cur ans
    rw [List.replicate_succ, iterCountdown]
    have hfst (a b : Word) : evalPrim .fst (pairWord a b) = a := by simp [evalPrim]
    have hsnd (a b : Word) : evalPrim .snd (pairWord a b) = b := by simp [evalPrim]
    have hs : bermanScanBody A L (evalPrim .snd (pairWord (true :: List.replicate m true)
        (pairWord tag (pairWord y (pairWord cur (boolToWord ans)))))) =
        pairWord tag (pairWord y (pairWord (prevLenLex cur)
          (boolToWord (if evalTag A (pairWord tag cur) == some y then !L cur else ans)))) := by
      dsimp only [bermanScanBody]; rw [hsnd, hfst, hsnd, hfst, hsnd, hfst, hsnd]
      by_cases h : (evalTag A (pairWord tag cur) == some y) = true <;> simp [h]
    rw [hs]; exact ih _ _

/-- Whenever `L, B ∈ EXP^A`, Berman's diagonal language `bermanDiagLang A L B` lies in `EXP^A`. -/
theorem bermanDiagLang_inEXP {A : Oracle} {L B : Word → Bool}
    (hL : InEXP A L) (hB : InEXP A B) : InEXP A (bermanDiagLang A L B) := by
  -- Note `evalTag A z` has output length `≤ z.length + 2 ^ (2 * z.length)`?
  -- Wait: inside `bermanDiagLang`, we ONLY run the scan when `y.length > z.length` — oops!
  -- Wait: if `y.length > z.length`, could `y.length` be EXPONENTIAL (`2^(2*|z|)`)?!
  -- CHECK THAT!! If `y` has length `2^(2*|z|)`, `y` is NOT polynomially bounded in `|z|`!
  -- Wait: we ONLY EVER need `evalTag` to simulate `f ∈ InFP A` — wait: if `f ∈ InFP A`, `|f z| ≤ poly(|z|)`!
  -- Even better: `evalTag` runs for `2 ^ (2 * |z|) - 1` steps, so if `|y| > 2 ^ (2 * |z|)` that can't happen,
  -- AND if `|y| > |z| ^ 2`? No, a polynomial reduction `f` can have degree `d`, so `|f z| ≤ polyBound cf df |z|`.
  -- Wait: for `z = pairWord tag x` with `tag` padded to length `K(cf, df)`:
  -- `polyBound cf df |z| ≤ |z| ^ (df + 1)`? Still depends on `df`, EXCEPT **`polyBound cf df |z| ≤ 2 ^ |z|`**!
  -- Wait: in `bermanScanBody`, we pass `y` to `evalTag A (pairWord tag cur) == some y`!
  -- Does `inFExp_iterCountdown_body` need `y` to have polynomial length?!
  -- Wait: `evalTag A (pairWord tag cur)` ALREADY computes `y'` in `2 ^ O(|z|)` steps;
  -- if we store `z` (NOT `y`!) in the scan state `st = pairWord z (pairWord cur ans)` and recompute `evalTag A z`
  -- inside each scan step, then **`st.length ≤ 4 * z.length + 10` IS LINEAR IN `z.length`**!!
  -- WHOA!! GENIUS!! Storing `z` instead of `y` keeps the state LINEAR (`≤ 4*|z|+10`) with ZERO bound on `|y|`!
  let bodyZ : Word → Word := fun st =>
    let z := evalPrim .fst st; let r := evalPrim .snd st
    let cur := evalPrim .fst r; let ans := evalPrim .snd r
    let tag := evalPrim .fst z
    let ans' := if encodeOptWord (evalTag A (pairWord tag cur)) == encodeOptWord (evalTag A z) then
        boolToWord (!L cur)
      else ans
    pairWord z (pairWord (prevLenLex cur) ans')
  have hBodyZ : InFExp A bodyZ := by
    have hz := inFP_fst A
    have hcur := inFP_comp (inFP_snd A) (inFP_fst A)
    have hans := inFP_comp (inFP_snd A) (inFP_snd A)
    have htag := inFP_comp hz (inFP_fst A)
    have htc := inFP_pair htag hcur
    have hev1 := inFExp_comp_polyLen (inFExp_of_inFP htc) (inFP_output_len_le htc) (evalTag_inFExp A)
    have hev2 := inFExp_comp_polyLen (inFExp_of_inFP hz) (inFP_output_len_le hz) (evalTag_inFExp A)
    -- Wait: `inFExp_pair` needed polynomial output length of `hev1` and `hev2`!
    -- Even better: directly show `eq_evalTag` (comparing two `evalTag` outputs) is in `InFExp A`!
    -- Actually, how big can `encodeOptWord (evalTag A w)` be? `≤ w.length + 2 ^ (2 * w.length) + 1`,
    -- so `pairWord (e1) (e2)` + `.eqPair` takes `≤ O(2 ^ (2 * |w|))` fuel — directly in `InFExp`!
    have hEqEv : InFExp A (fun st => boolToWord
        (encodeOptWord (evalTag A (pairWord (evalPrim .fst (evalPrim .fst st)) (evalPrim .fst (evalPrim .snd st)))) ==
         encodeOptWord (evalTag A (evalPrim .fst st)))) := by
      rcases hev1 with ⟨p1, c1, d1, hp1⟩; rcases hev2 with ⟨p2, c2, d2, hp2⟩
      let C := c1 + c2 + 12; let D := max (max d1 d2) 1
      refine ⟨.seq (.pair p1 p2) (.prim .eqPair), C, D, fun st => ?_⟩
      set f1 := 2 ^ polyBound c1 d1 st.length
      set f2 := 2 ^ polyBound c2 d2 st.length
      set o1 := encodeOptWord (evalTag A (pairWord (evalPrim .fst (evalPrim .fst st))
        (evalPrim .fst (evalPrim .snd st))))
      set o2 := encodeOptWord (evalTag A (evalPrim .fst st))
      have ho1 : o1.length ≤ st.length + f1 := by
        have h1 := (runProg_invariants A f1 p1 st).2.2.2 o1 (hp1 st)
        have h2 := Nat.sub_le f1 (runProg A p1 st f1).2.1; omega
      have ho2 : o2.length ≤ st.length + f2 := by
        have h1 := (runProg_invariants A f2 p2 st).2.2.2 o2 (hp2 st)
        have h2 := Nat.sub_le f2 (runProg A p2 st f2).2.1; omega
      set f3 := 6 * (st.length + f1 + f2) + 8
      have htot : f1 + f2 + f3 ≤ 2 ^ polyBound C D st.length := by
        set E := polyBound (c1 + c2 + 6) D st.length
        have hpos : 1 ≤ (st.length + 2) ^ D := Nat.one_le_pow _ _ (by omega)
        have hE1 : polyBound c1 d1 st.length ≤ E :=
          polyBound_mono_cd (by omega) (le_trans (le_max_left _ _) (le_max_left _ _))
        have hE2 : polyBound c2 d2 st.length ≤ E :=
          polyBound_mono_cd (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))
        have hxE : st.length + 2 ≤ E := by
          have hx : st.length + 2 ≤ (st.length + 2) ^ D := by
            calc st.length + 2 = (st.length + 2) ^ 1 := (Nat.pow_one _).symm
              _ ≤ (st.length + 2) ^ D := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
          unfold E polyBound; nlinarith
        have h1 : f1 ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) hE1
        have h2 : f2 ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) hE2
        have hx2 : st.length + 2 ≤ 2 ^ E := le_trans hxE (Nat.le_of_lt Nat.lt_two_pow_self)
        have hE5 : E + 5 ≤ polyBound C D st.length := by unfold E C polyBound; nlinarith
        have hsp : 2 ^ (E + 5) = 32 * 2 ^ E := by rw [Nat.pow_add]; norm_num; ring
        have hpow : 2 ^ (E + 5) ≤ 2 ^ polyBound C D st.length := Nat.pow_le_pow_right (by omega) hE5
        unfold f3; omega
      apply runProg_fst_mono (fuel₁ := f1 + (f2 + f3)) _ (by omega)
      rw [runProg]
      have hPair : ∃ rP qsP, runProg A (.pair p1 p2) st (f1 + (f2 + f3)) =
          (some (pairWord o1 o2), rP, qsP) ∧ primCost .eqPair (pairWord o1 o2) ≤ rP := by
        rw [runProg]
        obtain ⟨r1, qs1, h1, hrem1⟩ := runProg_halts_with_slack (Δ := f2 + f3) (hp1 st)
        rw [h1]
        have hr1le : r1 ≤ f1 + (f2 + f3) := by
          have := (runProg_invariants A (f1 + (f2 + f3)) p1 st).1; rw [h1] at this; exact this
        simp only [hr1le, ↓reduceDIte]
        obtain ⟨r2, qs2, h2, hrem2⟩ := runProg_halts_with_slack (Δ := r1 - f2) (hp2 st)
        have hreq : f2 + (r1 - f2) = r1 := by dsimp only [f3] at hrem1; omega
        rw [hreq] at h2; rw [h2]; dsimp only
        have hr2ge : 6 * (st.length + f1 + f2) + 8 ≤ r2 := le_trans (Nat.le_sub_of_add_le' hrem1) hrem2
        have hf1z : 0 ≤ f1 := Nat.zero_le _
        have hf2z : 0 ≤ f2 := Nat.zero_le _
        have hc1 : o1.length + o2.length + 1 ≤ r2 := by omega
        split_ifs with hif
        · refine ⟨r2 - (o1.length + o2.length + 1), qs1 ++ qs2, rfl, ?_⟩
          have hcl : primCost .eqPair (pairWord o1 o2) =
              max (boolToWord (o1 == o2)).length (2 * o1.length + o2.length + 1) + 1 := by
            simp [primCost, evalPrim, pairWord_length]
          rw [hcl]
          have hbl := boolToWord_length_le (o1 == o2)
          clear hif
          omega
        · exact absurd hc1 hif
      rcases hPair with ⟨rP, qsP, hP, hcost⟩
      rw [hP]
      have hrPle : rP ≤ f1 + (f2 + f3) := by
        have := (runProg_invariants A (f1 + (f2 + f3)) (.pair p1 p2) st).1; rw [hP] at this; exact this
      simp only [hrPle, ↓reduceDIte]
      rw [runProg]
      simp only [hcost, ↓reduceIte]
      have heq : evalPrim .eqPair (pairWord o1 o2) = boolToWord (o1 == o2) := by simp [evalPrim]
      exact congrArg some heq
    have hnotL := inFExp_comp_polyLen (inFExp_of_inFP hcur) (inFP_output_len_le hcur) (inEXP_compl hL)
    let ansFn : Word → Word := fun st =>
      if encodeOptWord (evalTag A (pairWord (evalPrim .fst (evalPrim .fst st)) (evalPrim .fst (evalPrim .snd st)))) ==
         encodeOptWord (evalTag A (evalPrim .fst st)) then boolToWord (!L (evalPrim .fst (evalPrim .snd st)))
      else evalPrim .snd (evalPrim .snd st)
    have hansFn : InFExp A ansFn := by
      refine inFExp_of_eq (inFExp_if hEqEv hnotL (inFExp_of_inFP hans)) fun st => ?_
      dsimp only [ansFn]
      by_cases he : encodeOptWord (evalTag A (pairWord (evalPrim .fst (evalPrim .fst st))
          (evalPrim .fst (evalPrim .snd st)))) = encodeOptWord (evalTag A (evalPrim .fst st))
      · simp [boolToWord, he]
      · simp [boolToWord, he]
    have hansLen : ∃ c d, ∀ st, (ansFn st).length ≤ polyBound c d st.length := by
      rcases inFP_output_len_le hans with ⟨c, d, hc⟩
      exact ⟨c + 1, d, fun st => by
        dsimp only [ansFn]; split_ifs
        · have := boolToWord_length_le (!L (evalPrim .fst (evalPrim .snd st)))
          have := polyBound_pos (c + 1) d st.length; omega
        · exact le_trans (hc st) (polyBound_mono_cd (by omega) (le_refl _))⟩
    have hpcur := inFP_comp hcur (inFP_prevLenLex A)
    have hr := inFExp_pair (inFExp_of_inFP hpcur) (inFP_output_len_le hpcur) hansFn hansLen
    have hrLen : ∃ c d, ∀ st, (pairWord (prevLenLex (evalPrim .fst (evalPrim .snd st))) (ansFn st)).length ≤
        polyBound c d st.length := by
      rcases inFP_output_len_le hpcur with ⟨c1, d1, h1⟩; rcases hansLen with ⟨c2, d2, h2⟩
      refine ⟨2 * c1 + c2 + 4, max d1 d2, fun st => ?_⟩
      rw [pairWord_length]
      have ha := le_trans (h1 st) (polyBound_mono_cd (le_refl _) (le_max_left d1 d2))
      have hb := le_trans (h2 st) (polyBound_mono_cd (le_refl _) (le_max_right d1 d2))
      have hpos : 1 ≤ (st.length + 2) ^ max d1 d2 := Nat.one_le_pow _ _ (by omega)
      unfold polyBound at ha hb ⊢; nlinarith
    exact inFExp_pair (inFExp_of_inFP hz) (inFP_output_len_le hz) hr hrLen
  -- Relate `iterCountdown bodyZ` to `iterCountdown (bermanScanBody A L)` whenever `evalTag A z = some y`:
  have hRel : ∀ (m : Nat) (z y cur : Word) (ans : Bool), evalTag A z = some y →
      evalPrim .snd (evalPrim .snd (iterCountdown (fun p => bodyZ (evalPrim .snd p))
        (List.replicate m true) (pairWord z (pairWord cur (boolToWord ans))))) =
      evalPrim .snd (evalPrim .snd (evalPrim .snd (iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p))
        (List.replicate m true) (pairWord (evalPrim .fst z) (pairWord y (pairWord cur (boolToWord ans))))))) := by
    intro m; induction m with
    | zero => intro _ _ _ _ _; simp [iterCountdown, evalPrim]
    | succ m ih =>
      intro z y cur ans hev
      rw [List.replicate_succ, iterCountdown, iterCountdown]
      have h1 : bodyZ (evalPrim .snd (pairWord (true :: List.replicate m true)
          (pairWord z (pairWord cur (boolToWord ans))))) =
          pairWord z (pairWord (prevLenLex cur) (boolToWord
            (if evalTag A (pairWord (evalPrim .fst z) cur) = some y then !L cur else ans))) := by
        have hf1 : evalPrim .fst (pairWord (evalPrim .fst z) (evalPrim .snd z)) = evalPrim .fst z := by simp [evalPrim]
        have hs1 : evalPrim .snd (pairWord z (pairWord cur (boolToWord ans))) = pairWord cur (boolToWord ans) := by
          simp [evalPrim]
        have hf2 : evalPrim .fst (pairWord z (pairWord cur (boolToWord ans))) = z := by simp [evalPrim]
        have hf3 : evalPrim .fst (pairWord cur (boolToWord ans)) = cur := by simp [evalPrim]
        have hs3 : evalPrim .snd (pairWord cur (boolToWord ans)) = boolToWord ans := by simp [evalPrim]
        have hs0 : evalPrim .snd (pairWord (true :: List.replicate m true)
            (pairWord z (pairWord cur (boolToWord ans)))) =
            pairWord z (pairWord cur (boolToWord ans)) := by simp [evalPrim]
        dsimp only [bodyZ]; rw [hs0, hf2, hs1, hf3, hs3, hev]
        by_cases he : evalTag A (pairWord (evalPrim .fst z) cur) = some y
        · simp [he]
        · have hne : encodeOptWord (evalTag A (pairWord (evalPrim .fst z) cur)) ≠ encodeOptWord (some y) := by
            intro h; have := congrArg decodeOptWord h; simp at this; exact he this
          simp [he, hne]
      have h2 : bermanScanBody A L (evalPrim .snd (pairWord (true :: List.replicate m true)
          (pairWord (evalPrim .fst z) (pairWord y (pairWord cur (boolToWord ans)))))) =
          pairWord (evalPrim .fst z) (pairWord y (pairWord (prevLenLex cur) (boolToWord
            (if evalTag A (pairWord (evalPrim .fst z) cur) = some y then !L cur else ans)))) := by
        have hfst (a b : Word) : evalPrim .fst (pairWord a b) = a := by simp [evalPrim]
        have hsnd (a b : Word) : evalPrim .snd (pairWord a b) = b := by simp [evalPrim]
        dsimp only [bermanScanBody]; rw [hsnd, hfst, hsnd, hfst, hsnd, hfst, hsnd]
        by_cases he : evalTag A (pairWord (evalPrim .fst z) cur) = some y <;> simp [he]
      rw [h1, h2]; exact ih z y (prevLenLex cur) _ hev
  let initZ0 : Word → Word := fun z => pairWord z (pairWord (prevLenLex (evalPrim .snd z)) [false])
  have hInitZ0 : InFP A initZ0 :=
    inFP_pair (inFP_id A) (inFP_pair (inFP_comp (inFP_snd A) (inFP_prevLenLex A)) (inFP_const A [false]))
  have hStateZ : ∀ z, IterStateBound (fun p => bodyZ (evalPrim .snd p)) (polyBound 6 1 z.length)
      (List.replicate (2 ^ polyBound 0 1 z.length) true) (initZ0 z) := by
    intro z
    have hxle : (evalPrim .snd z).length ≤ z.length := by
      cases hu : unpairWord z with
      | none => simp [evalPrim, hu]
      | some pr => have hs := unpairWord_sound hu; simp only [evalPrim, hu]; rw [hs, pairWord_length]; omega
    have hgen : ∀ (m : Nat) (cur ans : Word), cur.length ≤ z.length → ans.length ≤ 1 →
        IterStateBound (fun p => bodyZ (evalPrim .snd p)) (polyBound 6 1 z.length)
          (List.replicate m true) (pairWord z (pairWord cur ans)) := by
      intro m; induction m with
      | zero => intro _ _ _ _; trivial
      | succ m ih =>
        intro cur ans hc ha
        refine ⟨by rw [pairWord_length, pairWord_length]; unfold polyBound; simp; omega, ?_⟩
        have hfst (a b : Word) : evalPrim .fst (pairWord a b) = a := by simp [evalPrim]
        have hsnd (a b : Word) : evalPrim .snd (pairWord a b) = b := by simp [evalPrim]
        have hs : bodyZ (evalPrim .snd (pairWord (true :: List.replicate m true) (pairWord z (pairWord cur ans)))) =
            pairWord z (pairWord (prevLenLex cur) (if encodeOptWord (evalTag A (pairWord (evalPrim .fst z) cur)) ==
              encodeOptWord (evalTag A z) then boolToWord (!L cur) else ans)) := by
          dsimp only [bodyZ]; rw [hsnd, hfst, hsnd, hfst, hsnd]
        rw [show (fun p => bodyZ (evalPrim .snd p)) _ = _ from hs]
        refine ih (prevLenLex cur) _ (le_trans (prevLenLex_len_le cur) hc) ?_
        split_ifs; exact boolToWord_length_le _; exact ha
    exact hgen _ (prevLenLex (evalPrim .snd z)) [false] (le_trans (prevLenLex_len_le _) hxle) (by simp)
  have hScanLoop := inFExp_iterCountdown_body 0 1 6 1 hBodyZ hInitZ0 hStateZ
  have hSentinel : ∀ (m : Nat) (z cur : Word) (fb : Bool),
      let rS := evalPrim .snd (evalPrim .snd (iterCountdown (fun p => bodyZ (evalPrim .snd p))
        (List.replicate m true) (pairWord z (pairWord cur [false]))))
      let rB := evalPrim .snd (evalPrim .snd (iterCountdown (fun p => bodyZ (evalPrim .snd p))
        (List.replicate m true) (pairWord z (pairWord cur (boolToWord fb)))))
      (if rS == [false] then boolToWord fb else rS) = rB := by
    intro m; induction m with
    | zero => intro _ _ _; simp [iterCountdown, evalPrim]
    | succ m ih =>
      intro z cur fb
      simp only [List.replicate_succ, iterCountdown]
      have hfst (a b : Word) : evalPrim .fst (pairWord a b) = a := by simp [evalPrim]
      have hsnd (a b : Word) : evalPrim .snd (pairWord a b) = b := by simp [evalPrim]
      have h1 : bodyZ (evalPrim .snd (pairWord (true :: List.replicate m true) (pairWord z (pairWord cur [false])))) =
          pairWord z (pairWord (prevLenLex cur) (if encodeOptWord (evalTag A (pairWord (evalPrim .fst z) cur)) ==
            encodeOptWord (evalTag A z) then boolToWord (!L cur) else [false])) := by
        dsimp only [bodyZ]; rw [hsnd, hfst, hsnd, hfst, hsnd]
      have h2 : bodyZ (evalPrim .snd (pairWord (true :: List.replicate m true)
          (pairWord z (pairWord cur (boolToWord fb))))) =
          pairWord z (pairWord (prevLenLex cur) (if encodeOptWord (evalTag A (pairWord (evalPrim .fst z) cur)) ==
            encodeOptWord (evalTag A z) then boolToWord (!L cur) else boolToWord fb)) := by
        dsimp only [bodyZ]; rw [hsnd, hfst, hsnd, hfst, hsnd]
      rw [h1, h2]
      by_cases he : (encodeOptWord (evalTag A (pairWord (evalPrim .fst z) cur)) == encodeOptWord (evalTag A z)) = true
      · simp only [he, ↓reduceIte]
        have hnever : ∀ (k : Nat) (c0 : Word) (b0 : Bool),
            evalPrim .snd (evalPrim .snd (iterCountdown (fun p => bodyZ (evalPrim .snd p))
              (List.replicate k true) (pairWord z (pairWord c0 (boolToWord b0))))) ≠ [false] := by
          intro k; induction k with
          | zero => intro _ b0; cases b0 <;> simp [iterCountdown, evalPrim, boolToWord]
          | succ k ihk =>
            intro c0 b0
            rw [List.replicate_succ, iterCountdown]
            have hb : bodyZ (evalPrim .snd (pairWord (true :: List.replicate k true)
                (pairWord z (pairWord c0 (boolToWord b0))))) =
                pairWord z (pairWord (prevLenLex c0) (boolToWord
                  (if encodeOptWord (evalTag A (pairWord (evalPrim .fst z) c0)) == encodeOptWord (evalTag A z)
                   then !L c0 else b0))) := by
              dsimp only [bodyZ]; rw [hsnd, hfst, hsnd, hfst, hsnd]; split_ifs <;> rfl
            rw [hb]; exact ihk _ _
        simp [hnever m (prevLenLex cur) (!L cur)]
      · simp only [he, Bool.false_eq_true, ↓reduceIte]
        exact ih z (prevLenLex cur) fb
  have hLoopLen : ∀ z, (iterCountdown (fun p => bodyZ (evalPrim .snd p))
      (List.replicate (2 ^ polyBound 0 1 z.length) true) (initZ0 z)).length ≤ polyBound 6 1 z.length := by
    intro z
    have hinv : ∀ (m : Nat) (cur ans : Word), cur.length ≤ z.length → ans.length ≤ 1 →
        (iterCountdown (fun p => bodyZ (evalPrim .snd p)) (List.replicate m true)
          (pairWord z (pairWord cur ans))).length ≤ polyBound 6 1 z.length := by
      intro m; induction m with
      | zero =>
        intro cur ans hc ha
        simp only [List.replicate_zero, iterCountdown, pairWord_length]; unfold polyBound; simp; omega
      | succ m ih =>
        intro cur ans hc ha; rw [List.replicate_succ, iterCountdown]
        have hfst (a b : Word) : evalPrim .fst (pairWord a b) = a := by simp [evalPrim]
        have hsnd (a b : Word) : evalPrim .snd (pairWord a b) = b := by simp [evalPrim]
        have hs : bodyZ (evalPrim .snd (pairWord (true :: List.replicate m true) (pairWord z (pairWord cur ans)))) =
            pairWord z (pairWord (prevLenLex cur) (if encodeOptWord (evalTag A (pairWord (evalPrim .fst z) cur)) ==
              encodeOptWord (evalTag A z) then boolToWord (!L cur) else ans)) := by
          dsimp only [bodyZ]; rw [hsnd, hfst, hsnd, hfst, hsnd]
        rw [hs]
        exact ih _ _ (le_trans (prevLenLex_len_le cur) hc) (by split_ifs; exact boolToWord_length_le _; exact ha)
    have hxle : (evalPrim .snd z).length ≤ z.length := by
      cases hu : unpairWord z with
      | none => simp [evalPrim, hu]
      | some pr => have hs := unpairWord_sound hu; simp only [evalPrim, hu]; rw [hs, pairWord_length]; omega
    exact hinv _ _ [false] (le_trans (prevLenLex_len_le _) hxle) (by simp)
  have hScanRaw := inFExp_comp_polyLen hScanLoop ⟨6, 1, hLoopLen⟩ (inFExp_of_inFP (inFP_comp (inFP_snd A) (inFP_snd A)))
  have hScanRawLen : ∃ c d, ∀ z, (evalPrim .snd (evalPrim .snd (iterCountdown (fun p => bodyZ (evalPrim .snd p))
      (List.replicate (2 ^ polyBound 0 1 z.length) true) (initZ0 z)))).length ≤ polyBound c d z.length := by
    refine ⟨6, 1, fun z => le_trans ?_ (hLoopLen z)⟩
    have hsle : ∀ w : Word, (evalPrim .snd w).length ≤ w.length := fun w => by
      cases hu : unpairWord w with
      | none => simp [evalPrim, hu]
      | some pr => have hs := unpairWord_sound hu; simp only [evalPrim, hu]; rw [hs, pairWord_length]; omega
    exact le_trans (hsle _) (hsle _)
  have hLx := inFExp_comp_polyLen (inFExp_of_inFP (inFP_snd A)) (inFP_output_len_le (inFP_snd A)) hL
  have hScanBranch := inFExp_if
    (inFExp_comp_polyLen (inFExp_pair hScanRaw hScanRawLen (inFExp_of_inFP (inFP_const A [false]))
      ⟨1, 0, fun _ => by simp [polyBound]⟩)
      (by rcases hScanRawLen with ⟨c, d, hc⟩; refine ⟨2 * c + 5, d, fun z => ?_⟩
          rw [pairWord_length]; have h1 := hc z; have hpos : 1 ≤ (z.length + 2) ^ d := Nat.one_le_pow _ _ (by omega)
          simp only [List.length_singleton]; unfold polyBound at h1 ⊢; nlinarith)
      (inFExp_of_inFP (inFP_eqPair A)))
    hLx hScanRaw
  have hShortCond : InFExp A (fun z => boolToWord (decide ((encodeOptWord (evalTag A z)).length ≤ z.length + 1))) := by
    rcases evalTag_inFExp A with ⟨pE, cE, dE, hpE⟩
    let pCond : OracleWordProg := .seq (.pair pE (.seq (.prim .unaryOfLen) (.prim (.consBit true)))) (.prim .leLenPair)
    refine ⟨pCond, cE + 10, max dE 1, fun z => ?_⟩
    set fE := 2 ^ polyBound cE dE z.length; set oE := encodeOptWord (evalTag A z)
    have hoE : oE.length ≤ z.length + fE := by
      have h1 := (runProg_invariants A fE pE z).2.2.2 oE (hpE z)
      have h2 := Nat.sub_le fE (runProg A pE z fE).2.1; omega
    set fS := 8 * (z.length + fE) + 20
    have hTot : fE + fS ≤ 2 ^ polyBound (cE + 10) (max dE 1) z.length := by
      set E := polyBound (cE + 4) (max dE 1) z.length
      have hpos : 1 ≤ (z.length + 2) ^ max dE 1 := Nat.one_le_pow _ _ (by omega)
      have hE1 : polyBound cE dE z.length ≤ E := polyBound_mono_cd (by omega) (le_max_left _ _)
      have hxE : z.length + 2 ≤ E := by
        have hx : z.length + 2 ≤ (z.length + 2) ^ max dE 1 := by
          calc z.length + 2 = (z.length + 2) ^ 1 := (Nat.pow_one _).symm
            _ ≤ (z.length + 2) ^ max dE 1 := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
        unfold E polyBound; nlinarith
      have h1 : fE ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) hE1
      have hx2 : z.length + 2 ≤ 2 ^ E := le_trans hxE (Nat.le_of_lt Nat.lt_two_pow_self)
      have h2E : 1 ≤ 2 ^ E := Nat.one_le_pow E 2 (by omega)
      have hE5 : E + 5 ≤ polyBound (cE + 10) (max dE 1) z.length := by unfold E polyBound; nlinarith
      have hsp : 2 ^ (E + 5) = 32 * 2 ^ E := by rw [Nat.pow_add]; norm_num; ring
      have hpow : 2 ^ (E + 5) ≤ 2 ^ polyBound (cE + 10) (max dE 1) z.length := Nat.pow_le_pow_right (by omega) hE5
      unfold fS; omega
    apply runProg_fst_mono (fuel₁ := fE + fS) _ hTot
    rw [runProg]
    have hPair : ∃ rP qsP, runProg A (.pair pE (.seq (.prim .unaryOfLen) (.prim (.consBit true)))) z (fE + fS) =
        (some (pairWord oE (List.replicate (z.length + 1) true)), rP, qsP) ∧
        primCost .leLenPair (pairWord oE (List.replicate (z.length + 1) true)) ≤ rP := by
      rw [runProg]
      obtain ⟨r1, qs1, h1, hrem1⟩ := runProg_halts_with_slack (Δ := fS) (hpE z)
      rw [h1]
      have hr1le : r1 ≤ fE + fS := by have := (runProg_invariants A (fE + fS) pE z).1; rw [h1] at this; exact this
      simp only [hr1le, ↓reduceDIte]
      have hseq2 : runProg A (.seq (.prim .unaryOfLen) (.prim (.consBit true))) z r1 =
          (some (List.replicate (z.length + 1) true), r1 - (z.length + 1) - (z.length + 2), []) := by
        rw [runProg]
        have hu1 : runProg A (.prim .unaryOfLen) z r1 =
            (some (List.replicate z.length true), r1 - (z.length + 1), []) := by
          rw [runProg]
          have hc1 : primCost .unaryOfLen z = z.length + 1 := by simp [primCost, evalPrim]
          have hl1 : z.length + 1 ≤ r1 := by dsimp only [fE, fS] at hrem1 ⊢; omega
          simp only [hc1, hl1, ↓reduceIte, evalPrim]
        rw [hu1]
        have hsub : r1 - (z.length + 1) ≤ r1 := Nat.sub_le _ _
        simp only [hsub, ↓reduceDIte]
        rw [runProg]
        have hc2 : primCost (.consBit true) (List.replicate z.length true) = z.length + 2 := by
          simp [primCost, evalPrim]
        have hl2 : z.length + 2 ≤ r1 - (z.length + 1) := by dsimp only [fS] at hrem1; omega
        simp only [hc2, hl2, ↓reduceIte, evalPrim, List.replicate_succ, List.append_nil]
      rw [hseq2]; dsimp only
      have hcP : oE.length + (List.replicate (z.length + 1) true).length + 1 ≤
          r1 - (z.length + 1) - (z.length + 2) := by
        simp only [List.length_replicate]; dsimp only [fS] at hrem1; omega
      split_ifs with hif
      · refine ⟨r1 - (z.length + 1) - (z.length + 2) - (oE.length + (z.length + 1) + 1), qs1,
            by simp only [List.length_replicate, List.append_nil]; rfl, ?_⟩
        have hcl : primCost .leLenPair (pairWord oE (List.replicate (z.length + 1) true)) =
            max (boolToWord (decide (oE.length ≤ z.length + 1))).length
              (2 * oE.length + (z.length + 1) + 1) + 1 := by
          simp [primCost, evalPrim, pairWord_length]
        rw [hcl]
        have hbl := boolToWord_length_le (decide (oE.length ≤ z.length + 1))
        clear hif
        dsimp only [fS] at hrem1
        omega
      · exact absurd hcP hif
    rcases hPair with ⟨rP, qsP, hP, hcostP⟩
    rw [hP]
    have hrPle : rP ≤ fE + fS := by
      have := (runProg_invariants A (fE + fS) (.pair pE (.seq (.prim .unaryOfLen) (.prim (.consBit true)))) z).1
      rw [hP] at this; exact this
    simp only [hrPle, ↓reduceDIte]
    rw [runProg]; simp [hcostP, evalPrim, oE]
  let evCut : Word → Word := fun z =>
    let e := encodeOptWord (evalTag A z)
    if e.length ≤ z.length + 1 then e.tail else []
  have hEvCut : InFExp A evCut := by
    have hTail : InFExp A (fun z => (encodeOptWord (evalTag A z)).tail) := by
      rcases evalTag_inFExp A with ⟨pE, cE, dE, hpE⟩
      refine ⟨.seq pE (.prim .tail), cE + 6, max dE 1, fun z => ?_⟩
      set fE := 2 ^ polyBound cE dE z.length; set oE := encodeOptWord (evalTag A z)
      have hoE : oE.length ≤ z.length + fE := by
        have h1 := (runProg_invariants A fE pE z).2.2.2 oE (hpE z)
        have h2 := Nat.sub_le fE (runProg A pE z fE).2.1; omega
      set fS := z.length + fE + 4
      have hTot : fE + fS ≤ 2 ^ polyBound (cE + 6) (max dE 1) z.length := by
        set E := polyBound (cE + 2) (max dE 1) z.length
        have hpos : 1 ≤ (z.length + 2) ^ max dE 1 := Nat.one_le_pow _ _ (by omega)
        have hE1 : polyBound cE dE z.length ≤ E := polyBound_mono_cd (by omega) (le_max_left _ _)
        have hxE : z.length + 2 ≤ E := by
          have hx : z.length + 2 ≤ (z.length + 2) ^ max dE 1 := by
            calc z.length + 2 = (z.length + 2) ^ 1 := (Nat.pow_one _).symm
              _ ≤ (z.length + 2) ^ max dE 1 := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
          unfold E polyBound; nlinarith
        have h1 : fE ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) hE1
        have hx2 : z.length + 2 ≤ 2 ^ E := le_trans hxE (Nat.le_of_lt Nat.lt_two_pow_self)
        have h2E : 1 ≤ 2 ^ E := Nat.one_le_pow E 2 (by omega)
        have hE3 : E + 3 ≤ polyBound (cE + 6) (max dE 1) z.length := by unfold E polyBound; nlinarith
        have hsp : 2 ^ (E + 3) = 8 * 2 ^ E := by rw [Nat.pow_add]; norm_num; ring
        have hpow : 2 ^ (E + 3) ≤ 2 ^ polyBound (cE + 6) (max dE 1) z.length := Nat.pow_le_pow_right (by omega) hE3
        unfold fS; omega
      apply runProg_fst_mono (fuel₁ := fE + fS) _ hTot
      obtain ⟨r1, qs1, h1, hrem1⟩ := runProg_halts_with_slack (Δ := fS) (hpE z)
      rw [runProg, h1]
      have hr1le : r1 ≤ fE + fS := by have := (runProg_invariants A (fE + fS) pE z).1; rw [h1] at this; exact this
      simp only [hr1le, ↓reduceDIte]
      rw [runProg]
      have ht : oE.tail.length ≤ oE.length := by cases oE <;> simp
      have hct : primCost .tail oE ≤ r1 := by
        have hcl : primCost .tail oE = max oE.tail.length oE.length + 1 := by simp [primCost, evalPrim]
        rw [hcl]; dsimp only [fE, fS] at hrem1 hoE ⊢; omega
      simp [hct, evalPrim, oE]
    refine inFExp_of_eq (inFExp_if hShortCond hTail (inFExp_of_inFP (inFP_const A []))) fun z => ?_
    dsimp only [evCut]
    by_cases h : (encodeOptWord (evalTag A z)).length ≤ z.length + 1 <;> simp [boolToWord, h]
  have hEvCutLen : ∃ c d, ∀ z, (evCut z).length ≤ polyBound c d z.length := by
    refine ⟨1, 1, fun z => ?_⟩
    dsimp only [evCut]; split_ifs with h
    · have : (encodeOptWord (evalTag A z)).tail.length ≤ (encodeOptWord (evalTag A z)).length := by
        cases encodeOptWord (evalTag A z) <;> simp
      unfold polyBound; simp; omega
    · simp
  have hNotB := inFExp_comp_polyLen hEvCut hEvCutLen (inEXP_compl hB)
  -- Assemble the full `InEXP A` decision tree matching `bermanDiagLang A L B`:
  have hAll := inFExp_if (evalTag_inFExp A)
    (inFExp_if hShortCond hNotB
      (inFExp_if (inFExp_of_inFP (inFP_comp (inFP_snd A) (inFP_isNonEmpty A))) hScanBranch hLx))
    hLx
  refine inFExp_of_eq hAll fun z => ?_
  dsimp only [bermanDiagLang]
  cases hev : evalTag A z with
  | none => simp [encodeOptWord]
  | some y =>
    simp only [encodeOptWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      Nat.add_le_add_iff_right]
    by_cases hle : y.length ≤ z.length
    · simp [boolToWord, hle, evCut, hev, encodeOptWord]
    · have hbf : (boolToWord false).isEmpty = true := rfl
      have hbt : (boolToWord true).isEmpty = false := rfl
      simp only [hle, decide_false, hbf, ↓reduceIte]
      cases hx : evalPrim .snd z with
      | nil => simp [hbf]
      | cons b bs =>
        simp only [List.isEmpty_cons, Bool.not_false, hbt, Bool.false_eq_true, ↓reduceIte]
        have hsent := hSentinel (2 ^ polyBound 0 1 z.length) z (prevLenLex (b :: bs)) (L (b :: bs))
        simp only [initZ0, hx] at hsent ⊢
        have hrel1 := hRel (2 ^ polyBound 0 1 z.length) z y (prevLenLex (b :: bs)) (L (b :: bs)) hev
        have hEqual :
            evalPrim .snd (evalPrim .snd (evalPrim .snd
              (iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p))
                (List.replicate (2 ^ polyBound 0 1 z.length) true)
                (pairWord (evalPrim .fst z)
                  (pairWord y (pairWord (prevLenLex (b :: bs)) (boolToWord (L (b :: bs))))))))) =
            evalPrim .snd (evalPrim .snd (evalPrim .snd
              (iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p))
                (List.replicate (2 ^ ((b :: bs).length + 1)) true)
                (pairWord (evalPrim .fst z)
                  (pairWord y (pairWord (prevLenLex (b :: bs)) (boolToWord (L (b :: bs))))))))) := by
          have hpos : 0 < wordRank (b :: bs) := by
            unfold wordRank; simp only [List.length_cons]
            have := Nat.one_le_pow bs.length 2 (by omega); rw [Nat.pow_succ]; omega
          set k := wordRank (b :: bs) - 1
          have hk_eq : k + 1 = wordRank (b :: bs) := by omega
          have hprev : prevLenLex (b :: bs) = rankToWord k := by unfold prevLenLex; rw [← hk_eq]
          have hxle : (b :: bs).length ≤ z.length := by
            rw [← hx]; cases hu : unpairWord z with
            | none => simp [evalPrim, hu]
            | some pr => have hs := unpairWord_sound hu; simp only [evalPrim, hu]; rw [hs, pairWord_length]; omega
          have hM1 : k + 1 ≤ 2 ^ ((b :: bs).length + 1) := by
            rw [hk_eq]; unfold wordRank
            have hlt := bitsToNat_lt_two_pow (b :: bs).reverse; simp only [List.length_reverse] at hlt
            have hsp : 2 ^ ((b :: bs).length + 1) = 2 ^ (b :: bs).length + 2 ^ (b :: bs).length := by
              rw [Nat.pow_succ]; omega
            omega
          have hM2 : k + 1 ≤ 2 ^ polyBound 0 1 z.length :=
            le_trans hM1 (Nat.pow_le_pow_right (by omega) (by unfold polyBound; simp only [Nat.pow_one]; omega))
          have hApp : ∀ (a b' st : Word),
              iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p)) (a ++ b') st =
              iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p)) b'
                (iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p)) a st) := by
            intro a; induction a with
            | nil => intro _ _; rfl
            | cons _ as iha =>
              intro b' st; simp only [List.cons_append, iterCountdown, evalPrim, unpairWord_pairWord]; exact iha _ _
          have hsp1 : List.replicate (2 ^ polyBound 0 1 z.length) true =
              List.replicate (k + 1) true ++ List.replicate (2 ^ polyBound 0 1 z.length - (k + 1)) true := by
            rw [← List.replicate_add]; congr 1; omega
          have hsp2 : List.replicate (2 ^ ((b :: bs).length + 1)) true =
              List.replicate (k + 1) true ++ List.replicate (2 ^ ((b :: bs).length + 1) - (k + 1)) true := by
            rw [← List.replicate_add]; congr 1; omega
          rw [hprev]
          have hl1 : iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p))
              (List.replicate (2 ^ polyBound 0 1 z.length) true)
              (pairWord (evalPrim .fst z) (pairWord y (pairWord (rankToWord k) (boolToWord (L (b :: bs)))))) =
              iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p))
                (List.replicate (2 ^ polyBound 0 1 z.length - (k + 1)) true)
                (iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p)) (List.replicate (k + 1) true)
                  (pairWord (evalPrim .fst z) (pairWord y (pairWord (rankToWord k) (boolToWord (L (b :: bs))))))) := by
            rw [hsp1, hApp]
          have hl2 : iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p))
              (List.replicate (2 ^ ((b :: bs).length + 1)) true)
              (pairWord (evalPrim .fst z) (pairWord y (pairWord (rankToWord k) (boolToWord (L (b :: bs)))))) =
              iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p))
                (List.replicate (2 ^ ((b :: bs).length + 1) - (k + 1)) true)
                (iterCountdown (fun p => bermanScanBody A L (evalPrim .snd p)) (List.replicate (k + 1) true)
                  (pairWord (evalPrim .fst z) (pairWord y (pairWord (rankToWord k) (boolToWord (L (b :: bs))))))) := by
            rw [hsp2, hApp]
          rw [hl1, hl2, bermanScan_down, bermanScan_extra, bermanScan_extra]
          have hfst (a b : Word) : evalPrim .fst (pairWord a b) = a := by simp [evalPrim]
          have hsnd (a b : Word) : evalPrim .snd (pairWord a b) = b := by simp [evalPrim]
          simp only [hsnd]
          congr 1
          have h0 : rankToWord 0 = [] := by decide
          by_cases hex : ∃ r ≤ k, evalTag A (pairWord (evalPrim .fst z) (rankToWord r)) = some y
          · simp only [hex, ↓reduceDIte]
            by_cases h0y : evalTag A (pairWord (evalPrim .fst z) []) = some y
            · have hf0 : Nat.find hex = 0 := by
                have := Nat.find_min' hex ⟨Nat.zero_le k, by rw [h0]; exact h0y⟩; omega
              simp only [hf0, h0, h0y, ↓reduceIte, ite_self]
            · simp only [h0y, ↓reduceIte, ite_self]
          · have h0no : evalTag A (pairWord (evalPrim .fst z) []) ≠ some y := fun h0y =>
              hex ⟨0, Nat.zero_le k, by rw [h0]; exact h0y⟩
            simp only [hex, ↓reduceDIte, h0no, ↓reduceIte, ite_self]
        have hEqBool : evalPrim .eqPair (pairWord (evalPrim .snd (evalPrim .snd
            (iterCountdown (fun p => bodyZ (evalPrim .snd p)) (List.replicate (2 ^ polyBound 0 1 z.length) true)
              (pairWord z (pairWord (prevLenLex (b :: bs)) [false]))))) [false]) =
            boolToWord (evalPrim .snd (evalPrim .snd
              (iterCountdown (fun p => bodyZ (evalPrim .snd p)) (List.replicate (2 ^ polyBound 0 1 z.length) true)
                (pairWord z (pairWord (prevLenLex (b :: bs)) [false])))) == [false]) := by
          simp [evalPrim]
        rw [hEqBool]
        have hbool : ∀ w : Word, (if (boolToWord (w == [false])).isEmpty then w else boolToWord (L (b :: bs))) =
            (if w == [false] then boolToWord (L (b :: bs)) else w) := fun w => by
          cases (w == [false]) <;> simp [boolToWord]
        rw [hbool, hsent, hrel1, hEqual]
        rcases bermanScan_ans_is_bool A L (evalPrim .fst z) y (2 ^ ((b :: bs).length + 1))
          (prevLenLex (b :: bs)) (L (b :: bs)) with ⟨bb, hbb⟩
        rw [hbb, wordToBool_boolToWord]

/-- **Berman's (1977) Length-Increasing `1-1` Reduction Theorem:**
If `L, B ∈ EXP^A` and `bermanDiagLang A L B ≤_m^{P,A} B`, then `L` reduces to `B` via a
polynomial-time, `1-1`, strictly length-increasing reduction. -/
theorem berman_exp_complete_oneOne_li {A : Oracle} {L B : Word → Bool}
    (hRed : PolyManyOneRed A (bermanDiagLang A L B) B) :
    ∃ g : Word → Word, InFP A g ∧ IsOneOne g ∧ IsLengthIncreasing g ∧ ∀ x, L x = B (g x) := by
  rcases hRed with ⟨f, ⟨pf, cf, df, hpf⟩, hrf⟩
  obtain ⟨K, hK⟩ := polyBound_le_two_pow_two_mul_eventually cf df
  let tag : Word := pairWord (natToBits (encodeProg pf)) (List.replicate K true)
  let g : Word → Word := fun x => f (pairWord tag x)
  have hEval : ∀ x : Word, evalTag A (pairWord tag x) = some (g x) := by
    intro x
    have hlen : K ≤ (pairWord tag x).length := by
      simp only [tag, pairWord_length, List.length_replicate]; omega
    have hbud : polyBound cf df (pairWord tag x).length ≤ 2 ^ (2 * (pairWord tag x).length) - 1 := hK _ hlen
    have hmono := runProg_fst_mono (hpf (pairWord tag x)) hbud
    simpa [evalTag, tag, evalPrim, bitsToNat_natToBits, decodeProg_encodeProg, g] using hmono
  have hli : ∀ x : Word, (pairWord tag x).length < (g x).length := by
    intro x
    by_contra hle; push Not at hle
    have h1 := hrf (pairWord tag x)
    simp only [bermanDiagLang, hEval x, hle, ↓reduceIte] at h1
    cases hb : B (g x) <;> simp [g, hb] at h1
  have h11 : IsOneOne g := by
    intro x₁ x₂ heq
    by_contra hne
    have hrne : wordRank x₁ ≠ wordRank x₂ :=
      fun h => hne (by rw [← rankToWord_wordRank x₁, ← rankToWord_wordRank x₂, h])
    suffices haux : ∀ u v : Word, wordRank u < wordRank v → g u = g v → False by
      rcases lt_or_gt_of_ne hrne with hlt | hgt
      · exact haux x₁ x₂ hlt heq
      · exact haux x₂ x₁ hgt heq.symm
    intro u v hlt huv
    have hex : ∃ r < wordRank v, evalTag A (pairWord tag (rankToWord r)) = some (g v) :=
      ⟨wordRank u, hlt, by rw [rankToWord_wordRank, hEval u, huv]⟩
    set r₀ := Nat.find hex
    have hr₀ : r₀ < wordRank v ∧ evalTag A (pairWord tag (rankToWord r₀)) = some (g v) := Nat.find_spec hex
    set x₀ := rankToWord r₀
    have hg0 : g x₀ = g v := by have := hr₀.2; rw [hEval x₀] at this; exact Option.some.inj this
    have hno0 : ¬ ∃ r < wordRank x₀, evalTag A (pairWord tag (rankToWord r)) = some (g x₀) := by
      rintro ⟨r, hr, he⟩
      rw [wordRank_rankToWord] at hr
      rw [hg0] at he
      have hmin : r₀ ≤ r := Nat.find_min' hex ⟨lt_trans hr hr₀.1, he⟩
      omega
    have hBv := hrf (pairWord tag v)
    rw [bermanDiagLang_spec (hEval v) (hli v)] at hBv
    simp only [hex, ↓reduceDIte] at hBv
    have hB0 := hrf (pairWord tag x₀)
    rw [bermanDiagLang_spec (hEval x₀) (hli x₀)] at hB0
    simp only [hno0, ↓reduceDIte] at hB0
    have hBv' : (!L x₀) = B (g v) := hBv
    have hB0' : L x₀ = B (g x₀) := hB0
    rw [hg0, ← hBv'] at hB0'
    cases L x₀ <;> simp at hB0'
  refine ⟨g, inFP_comp (inFP_pair (inFP_const A tag) (inFP_id A)) ⟨pf, cf, df, hpf⟩, h11, fun x => ?_, fun x => ?_⟩
  · have := hli x; rw [pairWord_length] at this; omega
  · have hno : ¬ ∃ r < wordRank x, evalTag A (pairWord tag (rankToWord r)) = some (g x) := by
      rintro ⟨r, hr, he⟩
      rw [hEval] at he
      have := h11 (Option.some.inj he)
      have := congrArg wordRank this; rw [wordRank_rankToWord] at this; omega
    have hBx := hrf (pairWord tag x)
    rw [bermanDiagLang_spec (hEval x) (hli x)] at hBx
    simp only [hno, ↓reduceDIte] at hBx
    exact hBx

/-- **Collapse Theorem (`EXP^A ⊆ Σ_2^{P,A}` + No `P^A`-Inseparable `NP^A`-Pairs ⇒ `Σ_2^{P,A}`-Isomorphism):**
If `EXP^A ⊆ Σ_2^{P,A}` and no `P^A`-inseparable disjoint `NP^A` pairs exist, then all
`Σ_2^{P,A}`-complete languages are `P^A`-isomorphic. -/
theorem exp_in_sigma2_and_noInsep_implies_sigma2_complete_pIsomorphic {A : Oracle}
    (hExpS2 : ∀ M, InEXP A M → InSigma2 A M) (hNo : NoPInseparableDisjointNPPairs A)
    {L₁ L₂ : Word → Bool} (h1 : IsSigma2Complete A L₁) (h2 : IsSigma2Complete A L₂) :
    PIsomorphic A L₁ L₂ := by
  have mkRed : ∀ {X Y : Word → Bool}, IsSigma2Complete A X → IsSigma2Complete A Y → Poly1LiInvRed A X Y := by
    intro X Y hX hY
    have hDiagExp : InEXP A (bermanDiagLang A X Y) :=
      bermanDiagLang_inEXP (inSigma2_subset_inEXP hX.1) (inSigma2_subset_inEXP hY.1)
    have hDiagS2 : InSigma2 A (bermanDiagLang A X Y) := hExpS2 _ hDiagExp
    obtain ⟨g, hg, h11, hli, hred⟩ := berman_exp_complete_oneOne_li (hY.2 _ hDiagS2)
    exact ⟨g, hg, h11, hli, noInsep_implies_oneOne_li_pInvertible hNo hg h11 hli, hred⟩
  exact berman_hartmanis_cantor_bernstein_iso (mkRed h1 h2) (mkRed h2 h1)

/-- Equivalent statement under `E^A ⊆ Σ_2^{P,A}` via `inE_subset_inSigma2_iff_inEXP_subset_inSigma2`. -/
theorem inE_in_sigma2_and_noInsep_implies_sigma2_complete_pIsomorphic {A : Oracle}
    (hES2 : ∀ M, InE A M → InSigma2 A M) (hNo : NoPInseparableDisjointNPPairs A)
    {L₁ L₂ : Word → Bool} (h1 : IsSigma2Complete A L₁) (h2 : IsSigma2Complete A L₂) :
    PIsomorphic A L₁ L₂ :=
  exp_in_sigma2_and_noInsep_implies_sigma2_complete_pIsomorphic
    ((inE_subset_inSigma2_iff_inEXP_subset_inSigma2 A).mp hES2) hNo h1 h2

/-! ## Section 2: Three-Band Disjoint Query Encoding, Finite Tables & Band-0 Oracle `q0Oracle` -/

/-- Query-band classifier for Band 0 (`false :: false :: _`). -/
def isBand0 : Word → Bool
  | false :: false :: _ => true
  | _ => false

/-- Tag a word into Band 0 (`false :: false :: q`). -/
def tagBand0 (q : Word) : Word := false :: false :: q

/-- Tag a word into Band 1 (`false :: true :: q`). -/
def tagBand1 (q : Word) : Word := false :: true :: q

/-- Tag a word into Band 2 (`true :: q`). -/
def tagBand2 (q : Word) : Word := true :: q

/-- `tagBand0 q` belongs to Band 0. -/
@[simp] theorem isBand0_tagBand0 (q : Word) : isBand0 (tagBand0 q) = true := rfl

/-- `tagBand1 q` does not belong to Band 0. -/
@[simp] theorem isBand0_tagBand1 (q : Word) : isBand0 (tagBand1 q) = false := rfl

/-- `tagBand2 q` does not belong to Band 0. -/
@[simp] theorem isBand0_tagBand2 (q : Word) : isBand0 (tagBand2 q) = false := rfl

/-- Band 0 and Band 1 are disjoint. -/
theorem tagBand0_ne_tagBand1 (q₁ q₂ : Word) : tagBand0 q₁ ≠ tagBand1 q₂ := fun h => by cases h

/-- Band 0 and Band 2 are disjoint. -/
theorem tagBand0_ne_tagBand2 (q₁ q₂ : Word) : tagBand0 q₁ ≠ tagBand2 q₂ := fun h => by cases h

/-- Band 1 and Band 2 are disjoint. -/
theorem tagBand1_ne_tagBand2 (q₁ q₂ : Word) : tagBand1 q₁ ≠ tagBand2 q₂ := fun h => by cases h

/-- Encode a finite query-answer table `List (Word × Bool)` as a nested `pairWord` list. -/
def encodeTable : List (Word × Bool) → Word
  | [] => []
  | (q, b) :: rest => pairWord (b :: q) (encodeTable rest)

/-- Decode a nested `pairWord` list back into `List (Word × Bool)`. -/
def decodeTable (w : Word) : List (Word × Bool) :=
  match h : unpairWord w with
  | none => []
  | some (entry, rest) =>
    have _ : rest.length < w.length := unpairWord_snd_len_lt h
    match entry with
    | [] => decodeTable rest
    | b :: q => (q, b) :: decodeTable rest
termination_by w.length

/-- Round-trip law `decodeTable (encodeTable tab) = tab`. -/
@[simp] theorem decodeTable_encodeTable (tab : List (Word × Bool)) :
    decodeTable (encodeTable tab) = tab := by
  induction tab with
  | nil => simp [encodeTable, decodeTable, unpairWord, parseUnary]
  | cons qb rest ih =>
    rcases qb with ⟨q, b⟩
    rw [encodeTable, decodeTable]
    split
    · rename_i h; simp at h
    · rename_i entry rest' h
      simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact congrArg ((q, b) :: ·) ih

/-- Look up a query `q` in a finite association list `List (Word × Bool)`. -/
def tableLookupList : List (Word × Bool) → Word → Option Bool
  | [], _ => none
  | (q', b) :: rest, q => if q' = q then some b else tableLookupList rest q

/-- Length bound for `encodeTable tab` when every query has length `≤ L`. -/
theorem encodeTable_length_le (tab : List (Word × Bool)) (L : Nat)
    (hL : ∀ p ∈ tab, p.1.length ≤ L) :
    (encodeTable tab).length ≤ tab.length * (2 * L + 3) := by
  induction tab with
  | nil => simp [encodeTable]
  | cons qb rest ih =>
    rcases qb with ⟨q, b⟩
    have hq : q.length ≤ L := hL (q, b) (by simp)
    have hrest := ih (fun p hp => hL p (by simp [hp]))
    simp only [encodeTable, pairWord_length, List.length_cons]
    nlinarith

/-- Consistency of an oracle `A` with a finite query-answer table `tab`. -/
def TableConsistent (A : Oracle) (tab : List (Word × Bool)) : Prop :=
  ∀ e ∈ tab, A e.1 = e.2

/-- A finite query-answer table has no conflicting entries for the same query word. -/
def TabNoConflict (tab : List (Word × Bool)) : Prop :=
  ∀ q b₁ b₂, (q, b₁) ∈ tab → (q, b₂) ∈ tab → b₁ = b₂

/-- Any table consistent with an oracle has no conflicting entries. -/
theorem tabNoConflict_of_consistent {A : Oracle} {tab : List (Word × Bool)}
    (h : TableConsistent A tab) : TabNoConflict tab := fun q b₁ b₂ h1 h2 => by
  have e1 : A q = b₁ := h (q, b₁) h1
  have e2 : A q = b₂ := h (q, b₂) h2
  rw [← e1, e2]

/-- Lookup returning `some b` witnesses membership `(q, b) ∈ tab`. -/
theorem mem_of_tableLookupList_eq_some :
    ∀ {tab : List (Word × Bool)} {q : Word} {b : Bool},
      tableLookupList tab q = some b → (q, b) ∈ tab
  | [], _, _, h => by cases h
  | (q', b') :: rest, q, b, h => by
    simp only [tableLookupList] at h
    split at h
    · rename_i heq; simp only [Option.some.injEq] at h; subst heq; subst h; simp
    · exact List.mem_cons_of_mem _ (mem_of_tableLookupList_eq_some h)

/-- Lookup returning `none` means no entry `(q, b)` belongs to `tab`. -/
theorem not_mem_of_tableLookupList_eq_none :
    ∀ {tab : List (Word × Bool)} {q : Word},
      tableLookupList tab q = none → ∀ b, (q, b) ∉ tab
  | [], _, _, _ => by simp
  | (q', b') :: rest, q, h, b => by
    simp only [tableLookupList] at h
    split at h
    · cases h
    · rename_i hne
      intro hm
      simp only [List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | hm'
      · exact hne rfl
      · exact not_mem_of_tableLookupList_eq_none h b hm'

/-- In a conflict-free table, `(q, b) ∈ tab` forces `tableLookupList tab q = some b`. -/
theorem tableLookupList_eq_some_of_mem :
    ∀ {tab : List (Word × Bool)} (_ : TabNoConflict tab) {q : Word} {b : Bool},
      (q, b) ∈ tab → tableLookupList tab q = some b
  | [], _, _, _, hm => by cases hm
  | (q', b') :: rest, hnc, q, b, hm => by
    simp only [tableLookupList]
    split
    · rename_i heq; subst heq; rw [hnc q' b' b (by simp) hm]
    · rename_i hne
      simp only [List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | hm'
      · exact absurd rfl hne
      · exact tableLookupList_eq_some_of_mem
          (fun q0 b1 b2 h1 h2 => hnc q0 b1 b2 (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2))
          hm'

/-- Patching Band-0 oracle `A0` with a Band-1/2 table `tab` (defaulting unfixed Band-1/2 strings to `false`). -/
def patchOracle (A0 : Oracle) (tab : List (Word × Bool)) : Oracle :=
  fun q => if isBand0 q then A0 q else (tableLookupList tab q).getD false

/-- `patchOracle A0 tab` agrees with `A0` on Band 0. -/
theorem patchOracle_band0 (A0 : Oracle) (tab : List (Word × Bool)) {q : Word}
    (hb : isBand0 q = true) : patchOracle A0 tab q = A0 q := by
  simp [patchOracle, hb]

/-- `patchOracle A0 tab` agrees with every Band-1/2 entry in a conflict-free table `tab`. -/
theorem patchOracle_mem (A0 : Oracle) {tab : List (Word × Bool)} (hnc : TabNoConflict tab)
    {q : Word} {b : Bool} (hb : isBand0 q = false) (hm : (q, b) ∈ tab) :
    patchOracle A0 tab q = b := by
  simp [patchOracle, hb, tableLookupList_eq_some_of_mem hnc hm]

/-- Bijective enumeration of all binary words of exact length `n`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- Exact cardinality `(wordsOfLen n).length = 2 ^ n`. -/
@[simp] theorem wordsOfLen_length (n : Nat) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

/-- Membership characterization for `wordsOfLen n`. -/
@[simp] theorem mem_wordsOfLen_iff (n : Nat) (w : Word) : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLen]
    | cons b bs => cases b <;> simp [wordsOfLen, ih]

/-- `wordsOfLen n` has no duplicate entries. -/
theorem wordsOfLen_nodup (n : Nat) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    simp only [wordsOfLen, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
      ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro u hu v hv heq
    simp only [List.mem_map] at hu hv
    rcases hu with ⟨u', _, rfl⟩; rcases hv with ⟨v', _, rfl⟩; cases heq

/-- Enumeration of all binary words of length at most `m`. -/
def wordsUpTo : Nat → List Word
  | 0 => wordsOfLen 0
  | m + 1 => wordsUpTo m ++ wordsOfLen (m + 1)

/-- Membership characterization for `wordsUpTo m`. -/
@[simp] theorem mem_wordsUpTo_iff (m : Nat) (w : Word) : w ∈ wordsUpTo m ↔ w.length ≤ m := by
  induction m with
  | zero => simp [wordsUpTo]
  | succ m ih => simp only [wordsUpTo, List.mem_append, ih, mem_wordsOfLen_iff]; omega

/-- Cardinality of `wordsUpTo m`. -/
theorem wordsUpTo_length (m : Nat) : (wordsUpTo m).length = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [wordsUpTo, List.length_append, ih, wordsOfLen_length]
    have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
    have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
    omega

/-- Pigeonhole principle on `wordsOfLen n`: any list `bad` of fewer than `2 ^ n` words misses at
least one word `w` of exact length `n`. -/
theorem exists_fresh_in_wordsOfLen (n : Nat) (bad : List Word) (hbad : bad.length < 2 ^ n) :
    ∃ w : Word, w.length = n ∧ w ∉ bad := by
  by_contra hnone; push Not at hnone
  have hsub : (wordsOfLen n).toFinset ⊆ bad.toFinset := by
    intro w hw
    simp only [List.mem_toFinset, mem_wordsOfLen_iff] at hw ⊢
    exact hnone w hw
  have hcard1 : (wordsOfLen n).toFinset.card = 2 ^ n := by
    rw [List.toFinset_card_of_nodup (wordsOfLen_nodup n), wordsOfLen_length]
  have hcard2 : bad.toFinset.card ≤ bad.length := List.toFinset_card_le bad
  have hle := Finset.card_le_card hsub
  omega

/-- Prefix-freeness of `pairWord a []`: if `pairWord a₁ [] <+: pairWord a₂ []` then `a₁ = a₂`. -/
theorem pairWord_nil_prefix_eq {a₁ a₂ : Word} (h : pairWord a₁ [] <+: pairWord a₂ []) :
    a₁ = a₂ := by
  rcases h with ⟨rest, hrest⟩
  have h1 : pairWord a₁ rest = pairWord a₂ [] := by
    simp only [pairWord, List.append_nil, List.append_assoc] at hrest ⊢; exact hrest
  have h2 := congrArg unpairWord h1
  simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at h2
  exact h2.1

/-- Band-0 extension-query word with raw encoded table word `tabW`. -/
def extQueryRaw (code : Nat) (x : Word) (t : Nat) (tabW pref : Word) : Word :=
  tagBand0 (pairWord (unary t) (pairWord (natToBits code) (pairWord x (pairWord tabW pref))))

/-- Band-0 extension-query word with explicit finite table `T`. -/
def extQuery (code : Nat) (x : Word) (t : Nat) (T : List (Word × Bool)) (pref : Word) : Word :=
  extQueryRaw code x t (encodeTable T) pref

/-- Every `extQueryRaw` lies in Band 0. -/
@[simp] theorem isBand0_extQueryRaw (code : Nat) (x : Word) (t : Nat) (tabW pref : Word) :
    isBand0 (extQueryRaw code x t tabW pref) = true := rfl

/-- Strict length lower bound `t < (extQueryRaw code x t tabW pref).length` guaranteeing
well-foundedness of `q0Oracle`. -/
theorem extQueryRaw_length_gt (code : Nat) (x : Word) (t : Nat) (tabW pref : Word) :
    t < (extQueryRaw code x t tabW pref).length := by
  simp only [extQueryRaw, tagBand0, List.length_cons, pairWord_length, unary_length]; omega

open Classical in
/-- Fixed, length-well-founded Band-0 oracle `q0Oracle`: answers whether there exist a witness `w`
and conflict-free Band-1/2 trace `Δ` extending `decodeTable tabW` that makes `decodeProg code`
accept `pairWord x w` within `t` steps (with all its Band-1/2 queries covered by `T ++ Δ`), and
whose prefix-free code `pairWord (pairWord w (encodeTable Δ)) []` begins with `pref`. -/
noncomputable def q0Oracle (q : Word) : Bool :=
  match q with
  | false :: false :: rest =>
    match unpairWord rest with
    | some (uT, r1) =>
      match parseUnary uT with
      | some (t, []) =>
        match unpairWord r1 with
        | some (codeW, r2) =>
          match unpairWord r2 with
          | some (x, r3) =>
            match unpairWord r3 with
            | some (tabW, pref) =>
              let T := decodeTable tabW
              let A0_lt : Oracle := fun q' =>
                if _h : q'.length < (false :: false :: rest).length then q0Oracle q' else false
              decide (∃ (w : Word) (Δ : List (Word × Bool)),
                w.length ≤ t ∧ Δ.length ≤ t ∧
                (∀ e ∈ Δ, isBand0 e.1 = false ∧ e.1.length < t) ∧
                TabNoConflict (T ++ Δ) ∧
                (let r := runProg (patchOracle A0_lt (T ++ Δ)) (decodeProg (bitsToNat codeW)) (pairWord x w) t
                 r.1 = some [true] ∧
                 ∀ q' ∈ r.2.2, isBand0 q' = false → ∃ b, (q', b) ∈ T ++ Δ) ∧
                pref <+: pairWord (pairWord w (encodeTable Δ)) [])
            | none => false
          | none => false
        | none => false
      | _ => false
    | none => false
  | _ => false
termination_by q.length

open Classical in
/-- Exact semantic specification of `q0Oracle` on `extQueryRaw`: the length-truncated recursive
oracle `A0_lt` agrees identically with `q0Oracle` on every query made within budget `t`. -/
theorem q0Oracle_extQueryRaw_iff (code : Nat) (x : Word) (t : Nat) (tabW pref : Word) :
    q0Oracle (extQueryRaw code x t tabW pref) = true ↔
      ∃ (w : Word) (Δ : List (Word × Bool)),
        w.length ≤ t ∧ Δ.length ≤ t ∧
        (∀ e ∈ Δ, isBand0 e.1 = false ∧ e.1.length < t) ∧
        TabNoConflict (decodeTable tabW ++ Δ) ∧
        (let r := runProg (patchOracle q0Oracle (decodeTable tabW ++ Δ)) (decodeProg code) (pairWord x w) t
         r.1 = some [true] ∧
         ∀ q' ∈ r.2.2, isBand0 q' = false → ∃ b, (q', b) ∈ decodeTable tabW ++ Δ) ∧
        pref <+: pairWord (pairWord w (encodeTable Δ)) [] := by
  have hlt := extQueryRaw_length_gt code x t tabW pref
  have hpu : parseUnary (unary t) = some (t, []) := by
    simpa [List.append_nil] using parseUnary_unary_append t []
  unfold extQueryRaw tagBand0 at hlt ⊢
  rw [q0Oracle]
  simp only [unpairWord_pairWord, hpu, bitsToNat_natToBits, decide_eq_true_eq]
  constructor <;> (
    rintro ⟨w, Δ, hw, hΔ, hΔb, hnc, ⟨hr1, hrcov⟩, hpref⟩
    have hcongr : runProg (patchOracle (fun q' =>
          if _h : q'.length < (false :: false :: pairWord (unary t) (pairWord (natToBits code)
            (pairWord x (pairWord tabW pref)))).length then q0Oracle q' else false)
          (decodeTable tabW ++ Δ)) (decodeProg code) (pairWord x w) t =
        runProg (patchOracle q0Oracle (decodeTable tabW ++ Δ)) (decodeProg code) (pairWord x w) t := by
      apply runProg_congr; intro q' hq'
      have hqlt : q'.length < t := (runProg_invariants _ t (decodeProg code) (pairWord x w)).2.2.1 q' hq'
      have hqlt2 : q'.length < (false :: false :: pairWord (unary t) (pairWord (natToBits code)
          (pairWord x (pairWord tabW pref)))).length := lt_trans hqlt hlt
      simp only [patchOracle, hqlt2, ↓reduceDIte]
    refine ⟨w, Δ, hw, hΔ, hΔb, hnc, ?_, hpref⟩
    first | (rw [← hcongr]; exact ⟨hr1, hrcov⟩) | (rw [hcongr]; exact ⟨hr1, hrcov⟩))

/-- Corollary of `q0Oracle_extQueryRaw_iff` for `extQuery` with explicit table `T`. -/
theorem q0Oracle_extQuery_iff (code : Nat) (x : Word) (t : Nat) (T : List (Word × Bool)) (pref : Word) :
    q0Oracle (extQuery code x t T pref) = true ↔
      ∃ (w : Word) (Δ : List (Word × Bool)),
        w.length ≤ t ∧ Δ.length ≤ t ∧
        (∀ e ∈ Δ, isBand0 e.1 = false ∧ e.1.length < t) ∧
        TabNoConflict (T ++ Δ) ∧
        (let r := runProg (patchOracle q0Oracle (T ++ Δ)) (decodeProg code) (pairWord x w) t
         r.1 = some [true] ∧
         ∀ q' ∈ r.2.2, isBand0 q' = false → ∃ b, (q', b) ∈ T ++ Δ) ∧
        pref <+: pairWord (pairWord w (encodeTable Δ)) [] := by
  simpa [extQuery] using q0Oracle_extQueryRaw_iff code x t (encodeTable T) pref


end PNP.HS92
