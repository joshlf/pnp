import PNP.UniformEPrMANearMaxSynth
import PNP.AlgebrizationBarrier

/-!
# Uniform Clocked `E^{prMA}`, `MA / 1`, Exponential Hierarchy, and Multilinear PRG Bounds

This module completes the uniform machine-grounded near-maximum circuit lower bound development
started in `PNP.UniformEPrMANearMaxSynth` (which unconditionally discharges
`NearMaxCircuitAndLinearBounds.KannanShamirBMRealizable` with zero compilation hypotheses and
proves unconditional clocked `InBM_MA_Advice1` and `InBM_ExpPrMA_Advice1` superpolynomial lower
bounds).

## Main Results

1. **Clocked Uniform Exponential Hierarchy (`Σ₃^E` and `Σ₂^E`) Near-Maximum Lower Bounds
   (`section ClockedExpHierarchy`):**
   - Defines clocked uniform exponential-time alternating classes `InBM_Sigma2Exp` (`Σ₂^E`) and
     `InBM_Sigma3Exp` (`Σ₃^E`) over `BinaryMachine` (`2^{O(n)}` clocks and witness lengths).
   - **Unconditional `Σ₃^E` near-maximum `OracleCircuit` lower bound (`0` hypotheses):**
     `diagonalHardLang_inBM_sigma3Exp_near_max` proves that
     `ConstructiveKarpLipton.diagonalHardLang` belongs to clocked uniform `InBM_Sigma3Exp` and
     defeats all `OracleCircuit`s of bit-size `2 ^ n / (c * n)` (`c ≥ 1, n ≥ 2`).
   - **Unconditional `Σ₃^E` near-maximum `B_2` lower bound (`0` hypotheses):**
     `b2NearMaxHardLang_inBM_sigma3Exp_near_max` proves that `b2NearMaxHardLang` (evaluating
     `NearMaxCircuitAndLinearBounds.firstHardB2Table n (2 ^ n / (8 * n))`) belongs to clocked
     uniform `InBM_Sigma3Exp` and defeats all full-basis `B_2` circuits of gate count
     `2 ^ n / (8 * n)` (`n ≥ 2`).
   - **Conditional `Σ₂^E` collapse of `diagonalHardLang`:**
     `diagonalHardLang_inBM_sigma2Exp_of_inPPoly` proves that `InPPoly tvQBF` collapses
     `diagonalHardLang` from `InBM_Sigma3Exp` into two-quantifier clocked `InBM_Sigma2Exp`, using
     the perfect completeness of `SanthanamMA1LowerBound.tvQBF_instanceCheckable`. (Unconditionally,
     checking lexicographic minimality of `firstHardTable` carries `∃ T ∀ (C, T' < T) ∃ C'`, placing
     it in `Σ₃^E`.)

2. **Concrete `ZMod p` Multilinear Truth-Table Extension and Non-Tautological `PolyExpPRG`
   Reconstruction (`section MultilinearPRG`):**
   - Instantiates `mleBoolTable p n T : (Fin n → ZMod p) → ZMod p` via `PNP.AlgebrizationBarrier`
     and proves Boolean-cube agreement (`mleBoolTable_agrees_bool`), coordinate multilinearity
     (`mleBoolTable_coordMultilinear`), uniqueness (`mleBoolTable_unique`), explicit univariate
     restriction along every affine line `a + t * b` of degree at most `n` (`mleBoolTable_line_poly`),
     and the Schwartz–Zippel zero-density ceiling `≤ n * p ^ (n - 1)` for every nonzero truth table
     over prime modulus `p` (`mleBoolTable_zeroCount_le`).
   - Replaces the tautological 1-field `AvoidBootstrapSpec` with a concrete contrapositive
     hardness-to-PRG reduction `AvoidDistinguisherReconstruction`: any explicit PRG whose failure to
     fool `b2TruthTableGen` reconstructs a small `B_2` circuit for `hardTable` yields a genuine
     `NearMaxCircuitAndLinearBounds.PolyExpPRG` whenever `¬ HasB2Size (evalTable n hardTable) n G`
     (`polyExpPRG_of_hard_table_and_reconstruction`, `near_max_b2_of_hard_table_and_reconstruction`,
     and `near_max_b2_of_firstHard_and_reconstruction`).
   - **Scope boundary:** The unconditional `ZMod p` multilinear algebra, Schwartz–Zippel zero-density
     bound, and contrapositive `AvoidDistinguisherReconstruction → PolyExpPRG` reduction are proved
     with zero extra axioms; instantiating the `reconstruct` field from `PSPACE ⊄ P/poly` alone
     (Ren–Williams Case 2) requires a full PCP / low-degree list-decoding reconstruction circuit
     compiler and is kept explicitly as the `AvoidDistinguisherReconstruction` interface.

3. **Unified Synthesis (`uniform_eprma_and_exp_hierarchy_synthesis`):**
   - Re-exports and combines the unconditional discharge of `KannanShamirBMRealizable`, the
     unconditional clocked `InBM_MA_Advice1` / `InBM_ExpPrMA_Advice1` superpolynomial lower bounds,
     the unconditional `InBM_Sigma3Exp` near-maximum `OracleCircuit` and `B_2` lower bounds, the
     `InBM_Sigma2Exp` collapse under `InPPoly tvQBF`, and the `ZMod p` multilinear / PRG reduction.
-/

namespace PNP.UniformEPrMANearMaxBounds

open PNP.UniformEPrMANearMaxVM
open PNP.UniformEPrMANearMaxCore
open PNP.UniformEPrMANearMaxShamir
open PNP.UniformEPrMANearMaxCheck
open PNP.UniformEPrMANearMaxKannan
open PNP.UniformEPrMANearMaxSynth

/-! ## Section 1: Clocked Uniform Exponential Hierarchy (`Σ₃^E`, `Σ₂^E`) Near-Max Bounds -/

section ClockedExpHierarchy

/-- Clocked uniform exponential-time `Σ₂^E` over `BinaryMachine`: two bounded `2^{O(n)}`-bit
alternating quantifiers verified in `ct * 2 ^ (kt * |x|)` steps. -/
def InBM_Sigma2Exp (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (c1 k1 c2 k2 ct kt : Nat),
    ∀ x : Word, L x = true ↔
      ∃ w1 : Word, w1.length ≤ c1 * 2 ^ (k1 * x.length) ∧
        ∀ w2 : Word, w2.length ≤ c2 * 2 ^ (k2 * x.length) →
          BinaryMachine.evaluate p
            (NearMaxCircuitAndLinearBounds.bmPairWord x
              (NearMaxCircuitAndLinearBounds.bmPairWord w1 w2))
            (ct * 2 ^ (kt * x.length)) = some true

/-- Clocked uniform exponential-time `Σ₃^E` over `BinaryMachine`: three bounded `2^{O(n)}`-bit
alternating quantifiers verified in `ct * 2 ^ (kt * |x|)` steps. -/
def InBM_Sigma3Exp (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (c1 k1 c2 k2 c3 k3 ct kt : Nat),
    ∀ x : Word, L x = true ↔
      ∃ w1 : Word, w1.length ≤ c1 * 2 ^ (k1 * x.length) ∧
        ∀ w2 : Word, w2.length ≤ c2 * 2 ^ (k2 * x.length) →
          ∃ w3 : Word, w3.length ≤ c3 * 2 ^ (k3 * x.length) ∧
            BinaryMachine.evaluate p
              (NearMaxCircuitAndLinearBounds.bmPairWord x
                (NearMaxCircuitAndLinearBounds.bmPairWord w1
                  (NearMaxCircuitAndLinearBounds.bmPairWord w2 w3)))
              (ct * 2 ^ (kt * x.length)) = some true

private theorem bmPairWord_length (a b : Word) :
    (NearMaxCircuitAndLinearBounds.bmPairWord a b).length = 2 * a.length + 1 + b.length := by
  simp [NearMaxCircuitAndLinearBounds.bmPairWord, OracleCircuit.unary_length, List.length_append]
  omega

private theorem exp_poly_clock_bound (cp kp C K n : Nat) {len : Nat}
    (hlen : len + 1 ≤ C * 2 ^ (K * n)) :
    cp * (len + 1) ^ kp ≤ (cp * C ^ kp) * 2 ^ ((K * kp) * n) := by
  calc cp * (len + 1) ^ kp
      ≤ cp * (C * 2 ^ (K * n)) ^ kp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen _)
    _ = cp * C ^ kp * (2 ^ (K * n)) ^ kp := by rw [Nat.mul_pow, ← Nat.mul_assoc]
    _ = cp * C ^ kp * 2 ^ ((K * kp) * n) := by
        rw [← Nat.pow_mul, show K * n * kp = K * kp * n by ring]

private theorem valPolyComp_to_expBM_pair2 {vVal : Val → Val} (hvp : ValPolyComp vVal)
    (c1 k1 c2 k2 : Nat) :
    ∃ (p : BinaryMachine.Program) (ct kt : Nat),
      ∀ x w1 w2 : Word,
        w1.length ≤ c1 * 2 ^ (k1 * x.length) →
        w2.length ≤ c2 * 2 ^ (k2 * x.length) →
        BinaryMachine.evaluate p
          (NearMaxCircuitAndLinearBounds.bmPairWord x
            (NearMaxCircuitAndLinearBounds.bmPairWord w1 w2))
          (ct * 2 ^ (kt * x.length)) =
          some (valNonNilBool (vVal (wordToVal (NearMaxCircuitAndLinearBounds.bmPairWord x
            (NearMaxCircuitAndLinearBounds.bmPairWord w1 w2))))) := by
  have hvp' : ValPolyComp (fun w => valNot (valNot (vVal w))) :=
    vp_comp vp_valNot (vp_comp vp_valNot hvp)
  obtain ⟨p, cp, kp, hp⟩ := valPolyComp_to_bm hvp'
    (fun w => valNot_valNot_eq_bool (vVal (wordToVal w)))
  let K := max (max k1 k2) 1
  let C := 2 + 2 * c1 + c2 + 3
  refine ⟨p, cp * C ^ kp, K * kp, fun x w1 w2 h1 h2 => ?_⟩
  let w := NearMaxCircuitAndLinearBounds.bmPairWord x
    (NearMaxCircuitAndLinearBounds.bmPairWord w1 w2)
  have hpow1 : 1 ≤ 2 ^ (K * x.length) := Nat.one_le_pow _ _ (by decide)
  have hx : x.length ≤ 2 ^ (K * x.length) :=
    le_trans (Nat.le_of_lt (lt_two_pow_self x.length))
      (Nat.pow_le_pow_right (by decide) (by
        have hK : 1 ≤ K := Nat.le_max_right _ _
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right x.length hK))
  have hw1 : w1.length ≤ c1 * 2 ^ (K * x.length) :=
    le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))))
  have hw2 : w2.length ≤ c2 * 2 ^ (K * x.length) :=
    le_trans h2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))))
  have hlen : w.length + 1 ≤ C * 2 ^ (K * x.length) := by
    have hwl : w.length = 2 * x.length + 1 + (2 * w1.length + 1 + w2.length) := by
      simp [w, bmPairWord_length]
    dsimp only [C]; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega
  exact bm_evaluate_mono p w (hp w) (exp_poly_clock_bound cp kp C K x.length hlen)

private theorem valPolyComp_to_expBM_pair3 {vVal : Val → Val} (hvp : ValPolyComp vVal)
    (c1 k1 c2 k2 c3 k3 : Nat) :
    ∃ (p : BinaryMachine.Program) (ct kt : Nat),
      ∀ x w1 w2 w3 : Word,
        w1.length ≤ c1 * 2 ^ (k1 * x.length) →
        w2.length ≤ c2 * 2 ^ (k2 * x.length) →
        w3.length ≤ c3 * 2 ^ (k3 * x.length) →
        BinaryMachine.evaluate p
          (NearMaxCircuitAndLinearBounds.bmPairWord x
            (NearMaxCircuitAndLinearBounds.bmPairWord w1
              (NearMaxCircuitAndLinearBounds.bmPairWord w2 w3)))
          (ct * 2 ^ (kt * x.length)) =
          some (valNonNilBool (vVal (wordToVal (NearMaxCircuitAndLinearBounds.bmPairWord x
            (NearMaxCircuitAndLinearBounds.bmPairWord w1
              (NearMaxCircuitAndLinearBounds.bmPairWord w2 w3)))))) := by
  have hvp' : ValPolyComp (fun w => valNot (valNot (vVal w))) :=
    vp_comp vp_valNot (vp_comp vp_valNot hvp)
  obtain ⟨p, cp, kp, hp⟩ := valPolyComp_to_bm hvp'
    (fun w => valNot_valNot_eq_bool (vVal (wordToVal w)))
  let K := max (max (max k1 k2) k3) 1
  let C := 2 + 2 * c1 + 2 * c2 + c3 + 4
  refine ⟨p, cp * C ^ kp, K * kp, fun x w1 w2 w3 h1 h2 h3 => ?_⟩
  let w := NearMaxCircuitAndLinearBounds.bmPairWord x
    (NearMaxCircuitAndLinearBounds.bmPairWord w1
      (NearMaxCircuitAndLinearBounds.bmPairWord w2 w3))
  have hpow1 : 1 ≤ 2 ^ (K * x.length) := Nat.one_le_pow _ _ (by decide)
  have hx : x.length ≤ 2 ^ (K * x.length) :=
    le_trans (Nat.le_of_lt (lt_two_pow_self x.length))
      (Nat.pow_le_pow_right (by decide) (by
        have hK : 1 ≤ K := Nat.le_max_right _ _
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right x.length hK))
  have hk1 : k1 ≤ K := le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    (Nat.le_max_left _ _)
  have hk2 : k2 ≤ K := le_trans (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    (Nat.le_max_left _ _)
  have hk3 : k3 ≤ K := le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hw1 : w1.length ≤ c1 * 2 ^ (K * x.length) :=
    le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hk1)))
  have hw2 : w2.length ≤ c2 * 2 ^ (K * x.length) :=
    le_trans h2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hk2)))
  have hw3 : w3.length ≤ c3 * 2 ^ (K * x.length) :=
    le_trans h3 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hk3)))
  have hlen : w.length + 1 ≤ C * 2 ^ (K * x.length) := by
    have hwl : w.length = 2 * x.length + 1 + (2 * w1.length + 1 + (2 * w2.length + 1 + w3.length)) := by
      simp [w, bmPairWord_length]
    dsimp only [C]
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; omega
  exact bm_evaluate_mono p w (hp w) (exp_poly_clock_bound cp kp C K x.length hlen)

/-! ### 1A. Lexicographic Order on `wordsOfLen` and `OracleCircuit` Truth-Table Matching -/

private theorem valListGetDN_word_lookup (xs : Word) (i : Nat) :
    valListGetDN (wordToVal xs) (natToVal i) .nil = boolToVal (OracleCircuit.lookup xs i) := by
  have h := valListGetDN_list boolToVal xs i false
  rw [← wordToVal_eq_listToVal] at h
  have hlk : xs.getD i false = OracleCircuit.lookup xs i := by
    simp [List.getD_eq_getElem?_getD, OracleCircuit.lookup]
  rw [hlk] at h
  exact h

private theorem wordPos_append_not_mem {pre suf : List Word} {w : Word} (hw : w ∉ pre) :
    ConstructiveKarpLipton.wordPos (pre ++ suf) w =
      pre.length + ConstructiveKarpLipton.wordPos suf w := by
  induction pre with
  | nil => simp
  | cons a tl ih =>
      have hne : w ≠ a := fun h => hw (h ▸ List.mem_cons_self)
      have htl : w ∉ tl := fun h => hw (List.mem_cons_of_mem _ h)
      simp only [List.cons_append, ConstructiveKarpLipton.wordPos, hne, ↓reduceIte,
        List.length_cons, ih htl]
      omega

private theorem eq_find_wordsOfLen_iff {L : Nat} {P : Word → Bool} {T0 : Word}
    (hfind : (ConstructiveKarpLipton.wordsOfLen L).find? P = some T0) (T : Word) :
    T = T0 ↔
      T.length = L ∧ P T = true ∧
        ∀ T' : Word, T'.length = L →
          ConstructiveKarpLipton.wordIndex L T' < ConstructiveKarpLipton.wordIndex L T →
          P T' = false := by
  obtain ⟨hPT0, pre, suf, hsplit, hpre⟩ := List.find?_eq_some_iff_append.mp hfind
  have hnodup := ConstructiveKarpLipton.wordsOfLen_nodup L
  rw [hsplit] at hnodup
  have hT0_npre : T0 ∉ pre := by
    have hnd := List.nodup_append.mp hnodup
    exact fun hm => hnd.2.2 T0 hm T0 List.mem_cons_self rfl
  have hidx_T0 : ConstructiveKarpLipton.wordIndex L T0 = pre.length := by
    dsimp only [ConstructiveKarpLipton.wordIndex]
    rw [hsplit, wordPos_append_not_mem hT0_npre]
    simp [ConstructiveKarpLipton.wordPos]
  have hT0_len : T0.length = L :=
    (ConstructiveKarpLipton.mem_wordsOfLen_iff L T0).mp (List.mem_of_find?_eq_some hfind)
  constructor
  · rintro rfl
    refine ⟨hT0_len, hPT0, fun T' hT' hlt => ?_⟩
    by_cases hm : T' ∈ pre
    · have hnt := hpre T' hm
      cases h : P T' <;> simp [h] at hnt ⊢
    · have hge : pre.length ≤ ConstructiveKarpLipton.wordIndex L T' := by
        dsimp only [ConstructiveKarpLipton.wordIndex]
        rw [hsplit, wordPos_append_not_mem hm]; omega
      omega
  · rintro ⟨hTlen, hPT, hmin⟩
    have hTmem : T ∈ pre ++ T0 :: suf := by
      rw [← hsplit]; exact (ConstructiveKarpLipton.mem_wordsOfLen_iff L T).mpr hTlen
    rcases List.mem_append.mp hTmem with hTm | hTs
    · have hnt := hpre T hTm; simp [hPT] at hnt
    · rcases List.mem_cons.mp hTs with rfl | hTtail
      · rfl
      · have hT_npre : T ∉ pre := by
          have hnd := List.nodup_append.mp hnodup
          exact fun hm => hnd.2.2 T hm T (List.mem_cons_of_mem _ hTtail) rfl
        have hT_ne : T ≠ T0 := by
          have hnd := (List.nodup_append.mp hnodup).2.1
          exact fun h => (List.nodup_cons.mp hnd).1 (h ▸ hTtail)
        have hlt : ConstructiveKarpLipton.wordIndex L T0 < ConstructiveKarpLipton.wordIndex L T := by
          dsimp only [ConstructiveKarpLipton.wordIndex]
          rw [hsplit, wordPos_append_not_mem hT_npre, wordPos_append_not_mem hT0_npre]
          simp only [ConstructiveKarpLipton.wordPos, ↓reduceIte, hT_ne]; omega
        have hP0f := hmin T0 hT0_len hlt
        rw [hPT0] at hP0f; cases hP0f

/-- Lexicographic strict ordering on equal-length words via reversed binary value comparison. -/
def valWordLexLt (u v : Val) : Val :=
  valNatLt (.cons (valWordToNat (valRev u)) (valWordToNat (valRev v)))

/-- `valWordLexLt` agrees with `wordIndex L u < wordIndex L v` on words of length `L`. -/
theorem valWordLexLt_word {L : Nat} {u v : Word} (hu : u.length = L) (hv : v.length = L) :
    valWordLexLt (wordToVal u) (wordToVal v) =
      boolToVal (decide (ConstructiveKarpLipton.wordIndex L u <
        ConstructiveKarpLipton.wordIndex L v)) := by
  dsimp only [valWordLexLt]
  rw [valRev_word, valRev_word, valWordToNat_word, valWordToNat_word, valNatLt_nat,
    wordIndex_eq_wordToNat_reverse hu, wordIndex_eq_wordToNat_reverse hv]

/-- `valWordLexLt` is `ValPolyComp`. -/
theorem vp_valWordLexLt : ValPolyComp (fun p => valWordLexLt (valFst p) (valSnd p)) :=
  vp_map2 vp_valNatLt (vp_comp vp_valWordToNat (vp_comp vp_valRev vp_fst))
    (vp_comp vp_valWordToNat (vp_comp vp_valRev vp_snd))

private def idxBitItem (p : Val) : Val :=
  let j := valFst p; let c := valSnd p
  valListGetDN (valSnd c) (valNatSub (.cons (valFst c) (valNatSucc j))) .nil

private theorem vp_idxBitItem : ValPolyComp idxBitItem := by
  have h := vp_map3 vp_valListGetDN (vp_sndOf vp_snd)
    (vp_map2 vp_valNatSub (vp_fstOf vp_snd) (vp_comp vp_valNatSucc vp_fst)) (vp_const .nil)
  exact valPolyComp_congr (fun _ => rfl) h

private theorem valRangeMap_eq_lt {α : Type} (enc : α → Val) (itemFn : Val → Val) (g : Nat → α)
    (lenU ctx : Val)
    (hitem : ∀ j : Nat, j < valSpineLen lenU → itemFn (.cons (natToVal j) ctx) = enc (g j)) :
    valRangeMap itemFn lenU ctx = listToVal enc ((List.range (valSpineLen lenU)).map g) := by
  have hgen : ∀ (u : Val) (idx : Nat) (acc : List α),
      (∀ j : Nat, idx ≤ j → j < idx + valSpineLen u → itemFn (.cons (natToVal j) ctx) = enc (g j)) →
      valSnd (valFoldAux
        (fun s =>
          .cons (.cons .nil (valFst (valFst (valSnd s))))
            (.cons (itemFn (.cons (valListLen (valFst (valFst (valSnd s)))) (valSnd (valSnd s))))
              (valSnd (valFst (valSnd s)))))
        u (.cons (unaryVal idx) (listToVal enc acc.reverse)) ctx) =
      listToVal enc (acc ++ (List.range (valSpineLen u)).map (fun k => g (idx + k))).reverse := by
    intro u; induction u with
    | nil => intro idx acc _; simp [valFoldAux, valSnd, valSpineLen]
    | cons x t _ iht =>
        intro idx acc hfn
        have hsp : valSpineLen (Val.cons x t) = 1 + valSpineLen t := rfl
        have hi0 := hfn idx (Nat.le_refl _) (by rw [hsp]; omega)
        change valSnd (valFoldAux _ t (.cons (unaryVal (idx + 1))
          (.cons (itemFn (.cons (valListLen (unaryVal idx)) ctx)) (listToVal enc acc.reverse))) ctx) = _
        rw [valListLen_eq, valSpineLen_unaryVal, hi0]
        have hcons : Val.cons (enc (g idx)) (listToVal enc acc.reverse) =
            listToVal enc (acc ++ [g idx]).reverse := by simp [List.reverse_append, listToVal]
        rw [hcons]
        have h1 := iht (idx + 1) (acc ++ [g idx]) (fun j hj1 hj2 => hfn j (by omega) (by rw [hsp]; omega))
        rw [h1]; congr 2
        rw [hsp, show 1 + valSpineLen t = valSpineLen t + 1 by omega, List.range_succ_eq_map,
          List.map_cons, List.map_map, Nat.add_zero, List.append_assoc, List.singleton_append]
        congr 2; refine List.map_congr_left fun k _ => ?_
        simp only [Function.comp_def]; congr 1; omega
  dsimp only [valRangeMap]
  have h0 := hgen lenU 0 [] (fun j _ hj => hitem j (by simpa using hj))
  have h0' := congrArg valRev h0
  rw [valRev_list, List.nil_append, List.reverse_reverse] at h0'
  simpa only [unaryVal, listToVal, List.reverse_nil, Nat.zero_add] using h0'

/-- Construct the `idx`-th word of `wordsOfLen (valSpineLen x)` in `ValPolyComp`. -/
def valIdxToWordBy (x idx : Val) : Val :=
  valRangeMap idxBitItem x (.cons (valListLen x) idx)

/-- `valIdxToWordBy (wordToVal x) (natToVal idx)` produces `(wordsOfLen |x|).getD idx []`. -/
theorem valIdxToWordBy_eq (x : Word) {idx : Nat} (hidx : idx < 2 ^ x.length) :
    valIdxToWordBy (wordToVal x) (natToVal idx) =
      wordToVal ((ConstructiveKarpLipton.wordsOfLen x.length).getD idx []) := by
  dsimp only [valIdxToWordBy]
  rw [valListLen_eq, valSpineLen_wordToVal]
  have hmap := valRangeMap_eq_lt boolToVal idxBitItem
    (fun j => OracleCircuit.lookup ((ConstructiveKarpLipton.wordsOfLen x.length).getD idx []) j)
    (wordToVal x) (.cons (natToVal x.length) (natToVal idx))
    (fun j hj => by
      rw [valSpineLen_wordToVal] at hj
      dsimp only [idxBitItem, valFst, valSnd]
      rw [valNatSucc_nat, valNatSub_nat, valListGetDN_natToVal_testBit,
        show x.length - (j + 1) = x.length - 1 - j by omega,
        wordsOfLen_getD_lookup x.length idx j hidx, decide_eq_true hj, Bool.true_and])
  rw [valSpineLen_wordToVal] at hmap
  rw [hmap, ← wordToVal_eq_listToVal]
  congr 1
  have hlen : ((ConstructiveKarpLipton.wordsOfLen x.length).getD idx []).length = x.length := by
    have hi : idx < (ConstructiveKarpLipton.wordsOfLen x.length).length := by
      rw [ConstructiveKarpLipton.wordsOfLen_length]; exact hidx
    rw [List.getD_eq_getElem _ _ hi]
    exact (ConstructiveKarpLipton.mem_wordsOfLen_iff x.length _).mp (List.getElem_mem hi)
  refine List.ext_getElem (by rw [List.length_map, List.length_range, hlen]) fun j hj1 hj2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact NearMaxCircuitAndLinearBounds.lookup_eq_getElem hj2

/-- `valIdxToWordBy` is `ValPolyComp`. -/
theorem vp_valIdxToWordBy : ValPolyComp (fun p => valIdxToWordBy (valFst p) (valSnd p)) := by
  have h := vp_valRangeMap vp_idxBitItem vp_fst (vp_pair (vp_comp vp_valListLen vp_fst) vp_snd)
  exact valPolyComp_congr (fun _ => rfl) h

private def evalTableItem (p : Val) : Val :=
  let idx := valFst p; let ctx := valSnd p
  valEvalPure (valSnd ctx) (valIdxToWordBy (valFst ctx) idx)

private theorem vp_evalTableItem : ValPolyComp evalTableItem := by
  have h := vp_map2 vp_valEvalPure (vp_sndOf vp_snd)
    (vp_map2 vp_valIdxToWordBy (vp_fstOf vp_snd) vp_fst)
  exact valPolyComp_congr (fun _ => rfl) h

/-- Check whether bitstring `code` parses to a well-formed `|x|`-input `OracleCircuit` of
encoded length `≤ 2 ^ |x| - 1` whose truth table equals `T` (`|T| = 2 ^ |x|`). -/
def valCircuitMatchesTable (x T code : Val) : Val :=
  match valNatLt (.cons (valListLen code) (valTwoPowU x)) with
  | .nil => .nil
  | .cons _ _ =>
      match valParseCircuit code with
      | .nil => .nil
      | .cons _ c =>
          let okMeta := valAnd (.cons (valCircuitWF c) (valNatEq (.cons (valFst c) (valListLen x))))
          valAnd (.cons okMeta (valWordEq (.cons (valRangeMap evalTableItem T (.cons x c)) T)))

/-- `valCircuitMatchesTable` is `ValPolyComp` on triples `.cons x (.cons T code)`. -/
theorem vp_valCircuitMatchesTable :
    ValPolyComp (fun p => valCircuitMatchesTable (valFst p) (valFst (valSnd p)) (valSnd (valSnd p))) := by
  have hx := vp_fst; have hT := vp_p2; have hcd := vp_t2
  have hlt := vp_map2 vp_valNatLt (vp_comp vp_valListLen hcd) (vp_comp vp_valTwoPowU hx)
  have hpc := vp_comp vp_valParseCircuit hcd
  have hc := vp_sndOf hpc
  have hmeta := vp_map2 vp_valAnd (vp_comp vp_valCircuitWF hc)
    (vp_map2 vp_valNatEq (vp_fstOf hc) (vp_comp vp_valListLen hx))
  have htbl := vp_valRangeMap vp_evalTableItem hT (vp_pair hx hc)
  have hbody := vp_map2 vp_valAnd hmeta (vp_map2 vp_valWordEq htbl hT)
  have hres := vp_ite hlt (vp_ite hpc hbody (vp_const .nil)) (vp_const .nil)
  exact valPolyComp_congr (fun p => by
    cases p with
    | nil => rfl
    | cons x r =>
        cases r with
        | nil => rfl
        | cons T code =>
            dsimp only [valCircuitMatchesTable, valFst, valSnd]
            cases valNatLt (.cons (valListLen code) (valTwoPowU x)) with
            | nil => rfl
            | cons _ _ => cases valParseCircuit code <;> rfl) hres

private theorem valCircuitMatchesTable_word (x T code : Word) (hT : T.length = 2 ^ x.length) :
    valCircuitMatchesTable (wordToVal x) (wordToVal T) (wordToVal code) =
      boolToVal (decide (code.length < 2 ^ x.length ∧
        ∃ C : OracleCircuit.Circuit, OracleCircuit.parse code = some C ∧
          C.WellFormed ∧ C.varCount = x.length ∧
          ConstructiveKarpLipton.circuitTable x.length C = T)) := by
  dsimp only [valCircuitMatchesTable]
  rw [valListLen_eq, valSpineLen_wordToVal, valTwoPowU_eq, valSpineLen_wordToVal, valNatLt_nat]
  by_cases hlt : code.length < 2 ^ x.length
  · simp only [hlt, decide_true, boolToVal, true_and]
    rw [valParseCircuit_word]
    cases hpc : OracleCircuit.parse code with
    | none => simp [optToVal]
    | some C =>
        dsimp only [optToVal]
        rw [valCircuitWF_circuit, show valFst (circuitToVal C) = natToVal C.varCount from rfl,
          valListLen_eq, valSpineLen_wordToVal, valNatEq_nat, valAnd_bool]
        have hrm := valRangeMap_eq_lt boolToVal evalTableItem
          (fun idx => ConstructiveKarpLipton.evalPure C
            ((ConstructiveKarpLipton.wordsOfLen x.length).getD idx []))
          (wordToVal T) (.cons (wordToVal x) (circuitToVal C))
          (fun idx hidx => by
            rw [valSpineLen_wordToVal, hT] at hidx
            dsimp only [evalTableItem, valFst, valSnd]
            rw [valIdxToWordBy_eq x hidx, valEvalPure_circuit])
        rw [valSpineLen_wordToVal, hT, ← wordToVal_eq_listToVal] at hrm
        have hct : (List.range (2 ^ x.length)).map
            (fun idx => ConstructiveKarpLipton.evalPure C
              ((ConstructiveKarpLipton.wordsOfLen x.length).getD idx [])) =
            ConstructiveKarpLipton.circuitTable x.length C := by
          refine List.ext_getElem
            (by simp [ConstructiveKarpLipton.circuitTable, ConstructiveKarpLipton.wordsOfLen_length])
            fun i hi1 hi2 => ?_
          have hiw : i < (ConstructiveKarpLipton.wordsOfLen x.length).length := by
            simpa [ConstructiveKarpLipton.wordsOfLen_length] using hi1
          simp only [List.getElem_map, List.getElem_range, ConstructiveKarpLipton.circuitTable,
            List.getD_eq_getElem _ _ hiw]
        rw [hct] at hrm
        rw [hrm, valWordEq_word, valAnd_bool]
        congr 1; apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, exists_eq_left']
        tauto
  · simp only [hlt, decide_false, boolToVal, false_and]

/-! ### 1B. Unconditional `Σ₃^E` Near-Maximum `OracleCircuit` Lower Bound (`0` Hypotheses) -/

/-- `ValPolyComp` verifier for `diagonalHardLang ∈ InBM_Sigma3Exp` on
`bmPairWord x (bmPairWord T (bmPairWord w2 w3))`. -/
def valDiagHardSigma3 (w : Val) : Val :=
  match valUnframeWord w with
  | .nil => .nil
  | .cons _ p1 =>
      let x := valFst p1; let r1 := valSnd p1
      match valUnframeWord r1 with
      | .nil => .nil
      | .cons _ p2 =>
          let T := valFst p2; let r2 := valSnd p2
          match valUnframeWord r2 with
          | .nil => .nil
          | .cons _ p3 =>
              let w2 := valFst p3; let w3 := valSnd p3
              let okT := valAnd (.cons (valNatEq (.cons (valListLen T) (valTwoPowU x)))
                (valListGetDN T (valWordToNat (valRev x)) .nil))
              let okBranch := match w2 with
                | .nil => valTrue
                | .cons tag body =>
                    match tag with
                    | .nil => valNot (valCircuitMatchesTable x T body)
                    | .cons _ _ =>
                        let isPrev := valAnd (.cons (valNatEq (.cons (valListLen body) (valTwoPowU x)))
                          (valWordLexLt body T))
                        match isPrev with
                        | .nil => valTrue
                        | .cons _ _ => valCircuitMatchesTable x body w3
              valAnd (.cons okT okBranch)

/-- `valDiagHardSigma3` is `ValPolyComp`. -/
theorem vp_valDiagHardSigma3 : ValPolyComp valDiagHardSigma3 := by
  have hu1 := vp_valUnframeWord
  have hx := vp_fstOf (vp_sndOf hu1); have hr1 := vp_sndOf (vp_sndOf hu1)
  have hu2 := vp_comp vp_valUnframeWord hr1
  have hT := vp_fstOf (vp_sndOf hu2); have hr2 := vp_sndOf (vp_sndOf hu2)
  have hu3 := vp_comp vp_valUnframeWord hr2
  have hw2 := vp_fstOf (vp_sndOf hu3); have hw3 := vp_sndOf (vp_sndOf hu3)
  have htag := vp_fstOf hw2; have hbody := vp_sndOf hw2
  have h2p := vp_comp vp_valTwoPowU hx
  have hokT := vp_map2 vp_valAnd (vp_map2 vp_valNatEq (vp_comp vp_valListLen hT) h2p)
    (vp_map3 vp_valListGetDN hT (vp_comp vp_valWordToNat (vp_comp vp_valRev hx)) (vp_const .nil))
  have hnotCov := vp_comp vp_valNot (vp_map3 vp_valCircuitMatchesTable hx hT hbody)
  have hisPrev := vp_map2 vp_valAnd (vp_map2 vp_valNatEq (vp_comp vp_valListLen hbody) h2p)
    (vp_map2 vp_valWordLexLt hbody hT)
  have hprevOk := vp_ite hisPrev (vp_map3 vp_valCircuitMatchesTable hx hbody hw3) (vp_const valTrue)
  have hbr := vp_ite hw2 (vp_ite htag hprevOk hnotCov) (vp_const valTrue)
  have hres := vp_ite hu1 (vp_ite hu2 (vp_ite hu3 (vp_map2 vp_valAnd hokT hbr)
    (vp_const .nil)) (vp_const .nil)) (vp_const .nil)
  exact valPolyComp_congr (fun w => by
    dsimp only [valDiagHardSigma3, valFst, valSnd]
    cases valUnframeWord w with
    | nil => rfl
    | cons _ p1 =>
        cases p1 with
        | nil => rfl
        | cons x r1 =>
            dsimp only [valFst, valSnd]
            cases valUnframeWord r1 with
            | nil => rfl
            | cons _ p2 =>
                cases p2 with
                | nil => rfl
                | cons T r2 =>
                    dsimp only [valFst, valSnd]
                    cases valUnframeWord r2 with
                    | nil => rfl
                    | cons _ p3 =>
                        cases p3 with
                        | nil => rfl
                        | cons w2 w3 =>
                            dsimp only [valFst, valSnd]
                            cases w2 <;> rfl) hres

/-- **Unconditional `Σ₃^E` Near-Maximum `OracleCircuit` Lower Bound (`0` hypotheses):**
`ConstructiveKarpLipton.diagonalHardLang` belongs to clocked uniform `InBM_Sigma3Exp` and
defeats all `OracleCircuit`s of bit-size `2 ^ n / (c * n)` at every `c ≥ 1, n ≥ 2`. -/
theorem diagonalHardLang_inBM_sigma3Exp_near_max :
    InBM_Sigma3Exp ConstructiveKarpLipton.diagonalHardLang ∧
      ∀ c n : Nat, 1 ≤ c → 2 ≤ n →
        NearMaxCircuitAndLinearBounds.NearMaxHardAt ConstructiveKarpLipton.diagonalHardLang c n := by
  refine ⟨?_, fun c n hc hn => NearMaxCircuitAndLinearBounds.diagonalHardLang_nearMaxHardAt hc hn⟩
  obtain ⟨p, ct, kt, hp⟩ := valPolyComp_to_expBM_pair3 vp_valDiagHardSigma3 1 1 2 1 1 1
  refine ⟨p, 1, 1, 2, 1, 1, 1, ct, kt, fun x => ?_⟩
  have hS_pos : (2 ^ x.length - 1) + 1 ≤ 2 ^ x.length := by
    have := Nat.one_le_pow x.length 2 (by decide); omega
  have hfind := ConstructiveKarpLipton.firstHardTable_find?_eq_some hS_pos
  have hchar : ∀ T : Word,
      T = ConstructiveKarpLipton.firstHardTable x.length (2 ^ x.length - 1) ↔
        T.length = 2 ^ x.length ∧
        T ∉ ConstructiveKarpLipton.coveredTables x.length (2 ^ x.length - 1) ∧
        ∀ T' : Word, T'.length = 2 ^ x.length →
          ConstructiveKarpLipton.wordIndex (2 ^ x.length) T' <
            ConstructiveKarpLipton.wordIndex (2 ^ x.length) T →
          T' ∈ ConstructiveKarpLipton.coveredTables x.length (2 ^ x.length - 1) := by
    intro T
    have h0 := eq_find_wordsOfLen_iff hfind T
    simp only [Bool.not_eq_true', Bool.not_eq_false', decide_eq_false_iff_not,
      decide_eq_true_eq] at h0
    exact h0
  have heval_bm : ∀ T w2 w3 : Word,
      T.length ≤ 1 * 2 ^ (1 * x.length) →
      w2.length ≤ 2 * 2 ^ (1 * x.length) →
      w3.length ≤ 1 * 2 ^ (1 * x.length) →
      BinaryMachine.evaluate p
        (NearMaxCircuitAndLinearBounds.bmPairWord x
          (NearMaxCircuitAndLinearBounds.bmPairWord T
            (NearMaxCircuitAndLinearBounds.bmPairWord w2 w3)))
        (ct * 2 ^ (kt * x.length)) =
        some (valNonNilBool (valDiagHardSigma3 (wordToVal
          (NearMaxCircuitAndLinearBounds.bmPairWord x
            (NearMaxCircuitAndLinearBounds.bmPairWord T
              (NearMaxCircuitAndLinearBounds.bmPairWord w2 w3)))))) :=
    fun T w2 w3 h1 h2 h3 => hp x T w2 w3 h1 h2 h3
  have hval_eq : ∀ T w2 w3 : Word,
      valDiagHardSigma3 (wordToVal (NearMaxCircuitAndLinearBounds.bmPairWord x
        (NearMaxCircuitAndLinearBounds.bmPairWord T
          (NearMaxCircuitAndLinearBounds.bmPairWord w2 w3)))) =
        let okT := decide (T.length = 2 ^ x.length) &&
          OracleCircuit.lookup T (ConstructiveKarpLipton.wordIndex x.length x)
        let okB := match w2 with
          | [] => true
          | false :: body =>
              if T.length = 2 ^ x.length then
                !(decide (body.length < 2 ^ x.length ∧
                  ∃ C, OracleCircuit.parse body = some C ∧ C.WellFormed ∧
                    C.varCount = x.length ∧ ConstructiveKarpLipton.circuitTable x.length C = T))
              else true
          | true :: body =>
              if body.length = 2 ^ x.length then
                if T.length = 2 ^ x.length then
                  if ConstructiveKarpLipton.wordIndex (2 ^ x.length) body <
                      ConstructiveKarpLipton.wordIndex (2 ^ x.length) T then
                    decide (w3.length < 2 ^ x.length ∧
                      ∃ C, OracleCircuit.parse w3 = some C ∧ C.WellFormed ∧
                        C.varCount = x.length ∧ ConstructiveKarpLipton.circuitTable x.length C = body)
                  else true
                else true
              else true
        boolToVal (okT && okB) := by
    intro T w2 w3
    dsimp only [valDiagHardSigma3]
    rw [bmPairWord_unframe]; dsimp only [valFst, valSnd]
    rw [bmPairWord_unframe]; dsimp only [valFst, valSnd]
    rw [bmPairWord_unframe]; dsimp only [valFst, valSnd]
    rw [valListLen_eq, valSpineLen_wordToVal, valTwoPowU_eq, valSpineLen_wordToVal,
      valNatEq_nat, valRev_word, valWordToNat_word, wordIndex_eq_wordToNat_reverse rfl,
      valListGetDN_word_lookup, valAnd_bool]
    by_cases hTl : T.length = 2 ^ x.length
    · simp only [hTl, decide_true, Bool.true_and, ↓reduceIte]
      cases w2 with
      | nil =>
          dsimp only [wordToVal]
          rw [show valTrue = boolToVal true from rfl, valAnd_bool]
      | cons tag body =>
          cases tag with
          | false =>
              dsimp only [wordToVal]
              rw [show boolToVal false = .nil from rfl]
              dsimp only
              rw [valCircuitMatchesTable_word x T body hTl, valNot_bool, valAnd_bool]
          | true =>
              dsimp only [wordToVal]
              rw [show boolToVal true = .cons .nil .nil from rfl]
              dsimp only
              rw [valListLen_eq, valSpineLen_wordToVal, valNatEq_nat]
              by_cases hbl : body.length = 2 ^ x.length
              · simp only [hbl, decide_true, ↓reduceIte]
                rw [valWordLexLt_word hbl hTl, valAnd_bool, Bool.true_and]
                by_cases hlt : ConstructiveKarpLipton.wordIndex (2 ^ x.length) body <
                    ConstructiveKarpLipton.wordIndex (2 ^ x.length) T
                · simp only [hlt, decide_true, ↓reduceIte]
                  rw [show boolToVal true = .cons .nil .nil from rfl]
                  dsimp only
                  rw [valCircuitMatchesTable_word x body w3 hbl, valAnd_bool]
                · simp only [hlt, decide_false, ↓reduceIte]
                  rw [show boolToVal false = .nil from rfl]
                  dsimp only
                  rw [show valTrue = boolToVal true from rfl, valAnd_bool]
              · simp only [hbl, decide_false, ↓reduceIte]
                rw [show ∀ v, valAnd (.cons (boolToVal false) v) = .nil from fun _ => rfl]
                dsimp only
                rw [show valTrue = boolToVal true from rfl, valAnd_bool]
    · simp only [hTl, decide_false, Bool.false_and]
      rfl
  constructor
  · intro hdiag
    let T := ConstructiveKarpLipton.firstHardTable x.length (2 ^ x.length - 1)
    have ⟨hTlen, hTnot, hTmin⟩ := (hchar T).mp rfl
    refine ⟨T, by simp [hTlen], fun w2 hw2 => ?_⟩
    have hlook : OracleCircuit.lookup T (ConstructiveKarpLipton.wordIndex x.length x) = true := by
      simpa [ConstructiveKarpLipton.diagonalHardLang, ConstructiveKarpLipton.hardSliceLang,
        ConstructiveKarpLipton.evalTable, T] using hdiag
    cases w2 with
    | nil =>
        refine ⟨[], by simp, ?_⟩
        rw [heval_bm T [] [] (by simp [hTlen]) hw2 (by simp), hval_eq]
        simp [hTlen, hlook, valNonNilBool, boolToVal]
    | cons tag body =>
        cases tag with
        | false =>
            refine ⟨[], by simp, ?_⟩
            rw [heval_bm T (false :: body) [] (by simp [hTlen]) hw2 (by simp), hval_eq]
            have hnot_m : ¬ (body.length < 2 ^ x.length ∧
                ∃ C, OracleCircuit.parse body = some C ∧ C.WellFormed ∧
                  C.varCount = x.length ∧ ConstructiveKarpLipton.circuitTable x.length C = T) := by
              rintro ⟨hbl, C, hpc, _, hvc, htab⟩
              exact hTnot (List.mem_filterMap.mpr ⟨body,
                (ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mpr (by omega),
                by simp [hpc, hvc, htab]⟩)
            simp [hTlen, hlook, hnot_m, valNonNilBool, boolToVal]
        | true =>
            by_cases hprev : body.length = 2 ^ x.length ∧
                ConstructiveKarpLipton.wordIndex (2 ^ x.length) body <
                  ConstructiveKarpLipton.wordIndex (2 ^ x.length) T
            · obtain ⟨C, hClen, hCwf, hCvc, hCtab⟩ :=
                (ConstructiveKarpLipton.mem_coveredTables_iff _ _ _).mp (hTmin body hprev.1 hprev.2)
              refine ⟨OracleCircuit.encode C, by simp; omega, ?_⟩
              rw [heval_bm T (true :: body) (OracleCircuit.encode C)
                (by simp [hTlen]) hw2 (by simp; omega), hval_eq]
              have hlt_c : (OracleCircuit.encode C).length < 2 ^ x.length := by
                have := Nat.one_le_pow x.length 2 (by decide); omega
              have hok : (OracleCircuit.encode C).length < 2 ^ x.length ∧
                  ∃ C', OracleCircuit.parse (OracleCircuit.encode C) = some C' ∧ C'.WellFormed ∧
                    C'.varCount = x.length ∧ ConstructiveKarpLipton.circuitTable x.length C' = body :=
                ⟨hlt_c, C, OracleCircuit.parse_encode C hCwf, hCwf, hCvc, hCtab⟩
              simp [hTlen, hlook, hprev.1, hprev.2, hok, valNonNilBool, boolToVal]
            · refine ⟨[], by simp, ?_⟩
              rw [heval_bm T (true :: body) [] (by simp [hTlen]) hw2 (by simp), hval_eq]
              by_cases hbl : body.length = 2 ^ x.length
              · have hnl : ¬ (ConstructiveKarpLipton.wordIndex (2 ^ x.length) body <
                    ConstructiveKarpLipton.wordIndex (2 ^ x.length) T) := fun h => hprev ⟨hbl, h⟩
                simp [hTlen, hlook, hbl, hnl, valNonNilBool, boolToVal]
              · simp [hTlen, hlook, hbl, valNonNilBool, boolToVal]
  · rintro ⟨T, hTbound, hall⟩
    obtain ⟨w3_0, hw3_0, hev0⟩ := hall [] (by simp)
    rw [heval_bm T [] w3_0 hTbound (by simp) hw3_0, hval_eq] at hev0
    have hokT : T.length = 2 ^ x.length ∧
        OracleCircuit.lookup T (ConstructiveKarpLipton.wordIndex x.length x) = true := by
      cases hb : decide (T.length = 2 ^ x.length) &&
          OracleCircuit.lookup T (ConstructiveKarpLipton.wordIndex x.length x) with
      | false => simp [hb, valNonNilBool, boolToVal] at hev0
      | true => simpa [Bool.and_eq_true, decide_eq_true_eq] using hb
    have hTnot : T ∉ ConstructiveKarpLipton.coveredTables x.length (2 ^ x.length - 1) := by
      intro hmem
      obtain ⟨C, hClen, hCwf, hCvc, hCtab⟩ :=
        (ConstructiveKarpLipton.mem_coveredTables_iff _ _ _).mp hmem
      have h2b : (false :: OracleCircuit.encode C).length ≤ 2 * 2 ^ (1 * x.length) := by
        have := Nat.one_le_pow x.length 2 (by decide); simp; omega
      obtain ⟨w3, hw3, hev⟩ := hall (false :: OracleCircuit.encode C) h2b
      rw [heval_bm T (false :: OracleCircuit.encode C) w3 hTbound h2b hw3, hval_eq] at hev
      have hlt_c : (OracleCircuit.encode C).length < 2 ^ x.length := by
        have := Nat.one_le_pow x.length 2 (by decide); omega
      have hmatch : (OracleCircuit.encode C).length < 2 ^ x.length ∧
          ∃ C', OracleCircuit.parse (OracleCircuit.encode C) = some C' ∧ C'.WellFormed ∧
            C'.varCount = x.length ∧ ConstructiveKarpLipton.circuitTable x.length C' = T :=
        ⟨hlt_c, C, OracleCircuit.parse_encode C hCwf, hCwf, hCvc, hCtab⟩
      simp [hokT.1, hokT.2, hmatch, valNonNilBool, boolToVal] at hev
    have hTmin : ∀ T' : Word, T'.length = 2 ^ x.length →
        ConstructiveKarpLipton.wordIndex (2 ^ x.length) T' <
          ConstructiveKarpLipton.wordIndex (2 ^ x.length) T →
        T' ∈ ConstructiveKarpLipton.coveredTables x.length (2 ^ x.length - 1) := by
      intro T' hT'l hlt
      have h2b : (true :: T').length ≤ 2 * 2 ^ (1 * x.length) := by
        have := Nat.one_le_pow x.length 2 (by decide)
        simp only [List.length_cons, hT'l, Nat.one_mul]; omega
      obtain ⟨w3, hw3, hev⟩ := hall (true :: T') h2b
      rw [heval_bm T (true :: T') w3 hTbound h2b hw3, hval_eq] at hev
      simp only [hokT.1, hokT.2, hT'l, hlt, decide_true, Bool.true_and, ↓reduceIte] at hev
      have hm : w3.length < 2 ^ x.length ∧
          ∃ C, OracleCircuit.parse w3 = some C ∧ C.WellFormed ∧
            C.varCount = x.length ∧ ConstructiveKarpLipton.circuitTable x.length C = T' := by
        by_contra hcon
        simp [hcon, valNonNilBool, boolToVal] at hev
      obtain ⟨hw3lt, C, hpc, _, hvc, htab⟩ := hm
      exact List.mem_filterMap.mpr ⟨w3,
        (ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mpr (by omega),
        by simp [hpc, hvc, htab]⟩
    have hTeq : T = ConstructiveKarpLipton.firstHardTable x.length (2 ^ x.length - 1) :=
      (hchar T).mpr ⟨hokT.1, hTnot, hTmin⟩
    simp only [ConstructiveKarpLipton.diagonalHardLang, ConstructiveKarpLipton.hardSliceLang,
      ConstructiveKarpLipton.evalTable, ↓reduceIte]
    rw [← hTeq]; exact hokT.2

/-! ### 1C. Unconditional `Σ₃^E` Near-Maximum `B_2` Circuit Lower Bound (`0` Hypotheses) -/

/-- Near-maximum full-basis `B_2` hard language: on every slice `n ≥ 2`, evaluates
`NearMaxCircuitAndLinearBounds.firstHardB2Table n (2^n / (8*n))` (`false` for `n < 2`). -/
def b2NearMaxHardLang (x : Word) : Bool :=
  if 2 ≤ x.length then
    ConstructiveKarpLipton.evalTable x.length
      (NearMaxCircuitAndLinearBounds.firstHardB2Table x.length (2 ^ x.length / (8 * x.length))) x
  else false

/-- Fixed-width binary encoding of a `B2Circuit` with `n`-bit wire indices (`n ≥ 2`):
`2 + n` header bits (`isWire`, `const/neg`, `outIdx`) followed by `4 + 2*n` bits per gate. -/
def encodeB2Circuit (n : Nat) (C : NearMaxCircuitAndLinearBounds.B2Circuit) : Word :=
  let hdr := match C.out with
    | .const b => [false, b] ++ List.replicate n false
    | .wire idx neg => [true, neg] ++ SanthanamMA1LowerBound.natToWord n idx
  hdr ++ C.gates.flatMap fun g =>
    [g.op.f00, g.op.f01, g.op.f10, g.op.f11] ++
      SanthanamMA1LowerBound.natToWord n g.lhs ++ SanthanamMA1LowerBound.natToWord n g.rhs

private def decodeB2Gates (n : Nat) : Nat → Word → List NearMaxCircuitAndLinearBounds.B2Gate
  | 0, _ => []
  | g + 1, bs =>
      match bs with
      | f00 :: f01 :: f10 :: f11 :: rest =>
          let lhs := SanthanamMA1LowerBound.wordToNat (rest.take n)
          let r1 := rest.drop n
          let rhs := SanthanamMA1LowerBound.wordToNat (r1.take n)
          ⟨⟨f00, f01, f10, f11⟩, lhs, rhs⟩ :: decodeB2Gates n g (r1.drop n)
      | _ => []

private def decodeB2Circuit (n G : Nat) (code : Word) :
    Option NearMaxCircuitAndLinearBounds.B2Circuit :=
  if code.length = 2 + n + G * (4 + 2 * n) then
    match code with
    | isW :: bn :: rest =>
        let outIdx := SanthanamMA1LowerBound.wordToNat (rest.take n)
        let gs := decodeB2Gates n G (rest.drop n)
        let out : NearMaxCircuitAndLinearBounds.B2Out :=
          if isW then .wire outIdx bn else .const bn
        if out.valid (n + G) && gs.all (fun g => decide (g.lhs < n + G) && decide (g.rhs < n + G)) then
          some ⟨n, gs, out⟩
        else none
    | _ => none
  else none

private theorem n_add_div8n_lt_two_pow {n : Nat} (hn : 2 ≤ n) :
    n + 2 ^ n / (8 * n) < 2 ^ n := by
  by_cases hn5 : n ≤ 5
  · interval_cases n <;> decide
  · have h8 : 8 * n ≤ 2 ^ n := by
      have h6 : ∀ m : Nat, 6 ≤ m → 8 * m ≤ 2 ^ m := by
        intro m; induction m with
        | zero => intro h; omega
        | succ k ih =>
            intro hk
            by_cases hk6 : k < 6
            · have : k + 1 = 6 := by omega
              rw [this]; decide
            · have := ih (by omega)
              rw [Nat.pow_succ]; omega
      exact h6 n (by omega)
    have hq : 2 ^ n / (8 * n) ≤ 2 ^ n / 2 := Nat.div_le_div_left (by omega) (by decide)
    omega

private theorem encodeB2Circuit_length (n : Nat) (C : NearMaxCircuitAndLinearBounds.B2Circuit) :
    (encodeB2Circuit n C).length = 2 + n + C.gates.length * (4 + 2 * n) := by
  dsimp only [encodeB2Circuit]
  have hhdr : (match C.out with
      | .const b => [false, b] ++ List.replicate n false
      | .wire idx neg => [true, neg] ++ SanthanamMA1LowerBound.natToWord n idx).length = 2 + n := by
    cases C.out <;> simp [SanthanamMA1LowerBound.natToWord_length] <;> omega
  have hgs : ∀ gs : List NearMaxCircuitAndLinearBounds.B2Gate,
      (gs.flatMap fun g => [g.op.f00, g.op.f01, g.op.f10, g.op.f11] ++
        SanthanamMA1LowerBound.natToWord n g.lhs ++ SanthanamMA1LowerBound.natToWord n g.rhs).length =
      gs.length * (4 + 2 * n) := by
    intro gs; induction gs with
    | nil => simp
    | cons g tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
          SanthanamMA1LowerBound.natToWord_length, ih, Nat.succ_mul]
        omega
  rw [List.length_append, hhdr, hgs]

private theorem decodeB2Gates_encode (n : Nat) (gs : List NearMaxCircuitAndLinearBounds.B2Gate)
    (hbd : ∀ g ∈ gs, g.lhs < 2 ^ n ∧ g.rhs < 2 ^ n) :
    decodeB2Gates n gs.length (gs.flatMap fun g =>
      [g.op.f00, g.op.f01, g.op.f10, g.op.f11] ++
        SanthanamMA1LowerBound.natToWord n g.lhs ++ SanthanamMA1LowerBound.natToWord n g.rhs) = gs := by
  induction gs with
  | nil => rfl
  | cons g tl ih =>
      have hg := hbd g List.mem_cons_self
      have htl : ∀ g' ∈ tl, g'.lhs < 2 ^ n ∧ g'.rhs < 2 ^ n :=
        fun g' hm => hbd g' (List.mem_cons_of_mem _ hm)
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, List.cons_append,
        List.nil_append, decodeB2Gates]
      rw [List.take_left' (SanthanamMA1LowerBound.natToWord_length n g.lhs),
        List.drop_left' (SanthanamMA1LowerBound.natToWord_length n g.lhs),
        List.take_left' (SanthanamMA1LowerBound.natToWord_length n g.rhs),
        List.drop_left' (SanthanamMA1LowerBound.natToWord_length n g.rhs),
        SanthanamMA1LowerBound.wordToNat_natToWord hg.1,
        SanthanamMA1LowerBound.wordToNat_natToWord hg.2]
      exact congrArg (g :: ·) (ih htl)

private theorem decodeB2Circuit_encode {n G : Nat} (hlim : n + G ≤ 2 ^ n)
    {C : NearMaxCircuitAndLinearBounds.B2Circuit}
    (hmem : C ∈ NearMaxCircuitAndLinearBounds.allFixedLenB2Circuits n G) :
    decodeB2Circuit n G (encodeB2Circuit n C) = some C := by
  simp only [NearMaxCircuitAndLinearBounds.allFixedLenB2Circuits, List.mem_flatMap,
    List.mem_map] at hmem
  rcases hmem with ⟨o, ho, gs, hgs, rfl⟩
  have ho_v : o.valid (n + G) = true := by
    simp only [NearMaxCircuitAndLinearBounds.allB2OutsBound, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at ho
    rcases ho with (rfl | rfl) | ⟨idx, hidx, rfl | rfl⟩
    · rfl
    · rfl
    · simp [NearMaxCircuitAndLinearBounds.B2Out.valid, hidx]
    · simp [NearMaxCircuitAndLinearBounds.B2Out.valid, hidx]
  have hgs_spec : gs.length = G ∧ ∀ g ∈ gs, g.lhs < n + G ∧ g.rhs < n + G := by
    have hgen : ∀ (k : Nat) (ls : List NearMaxCircuitAndLinearBounds.B2Gate),
        ls ∈ NearMaxCircuitAndLinearBounds.allB2GateLists (n + G) k →
        ls.length = k ∧ ∀ g ∈ ls, g.lhs < n + G ∧ g.rhs < n + G := by
      intro k; induction k with
      | zero =>
          intro ls hl
          simp only [NearMaxCircuitAndLinearBounds.allB2GateLists, List.mem_singleton] at hl
          subst hl; exact ⟨rfl, fun _ h => by cases h⟩
      | succ k ih =>
          intro ls hl
          simp only [NearMaxCircuitAndLinearBounds.allB2GateLists, List.mem_flatMap,
            List.mem_map] at hl
          rcases hl with ⟨g, hg, tl, htl, rfl⟩
          obtain ⟨htl_l, htl_b⟩ := ih tl htl
          have hgb : g.lhs < n + G ∧ g.rhs < n + G := by
            simp only [NearMaxCircuitAndLinearBounds.allB2GatesBound, List.mem_flatMap,
              List.mem_range, List.mem_map] at hg
            rcases hg with ⟨_, _, _, hl1, _, hr1, rfl⟩; exact ⟨hl1, hr1⟩
          exact ⟨by simp [htl_l], fun g' hm => by
            rcases List.mem_cons.mp hm with rfl | h'
            · exact hgb
            · exact htl_b g' h'⟩
    exact hgen G gs hgs
  have hlen := encodeB2Circuit_length n ⟨n, gs, o⟩
  dsimp only [decodeB2Circuit]
  rw [hlen, hgs_spec.1]; simp only [↓reduceIte]
  have hdec := decodeB2Gates_encode n gs (fun g hm =>
    ⟨lt_of_lt_of_le (hgs_spec.2 g hm).1 hlim, lt_of_lt_of_le (hgs_spec.2 g hm).2 hlim⟩)
  rw [hgs_spec.1] at hdec
  have hall : gs.all (fun g => decide (g.lhs < n + G) && decide (g.rhs < n + G)) = true := by
    rw [List.all_eq_true]
    intro g hm; simp [hgs_spec.2 g hm]
  cases o with
  | const b =>
      dsimp only [encodeB2Circuit]
      rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append]
      dsimp only
      rw [List.drop_left' (List.length_replicate (n := n) (a := false)), hdec]
      simp [ho_v, hall]
  | wire idx neg =>
      have hidx : idx < 2 ^ n := lt_of_lt_of_le
        (by simpa [NearMaxCircuitAndLinearBounds.B2Out.valid] using ho_v) hlim
      dsimp only [encodeB2Circuit]
      rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append]
      dsimp only
      rw [List.take_left' (SanthanamMA1LowerBound.natToWord_length n idx),
        List.drop_left' (SanthanamMA1LowerBound.natToWord_length n idx),
        SanthanamMA1LowerBound.wordToNat_natToWord hidx, hdec]
      simp [ho_v, hall]

private def b2ValidStep (p : Val) : Val :=
  let ac := valFst (valSnd p); let ctx := valSnd (valSnd p)
  let ok := valFst ac; let rem := valSnd ac
  let x := valFst ctx; let bnd := valSnd ctx
  let r4 := valSnd (valSnd (valSnd (valSnd rem)))
  let lhs := valWordToNat (valTakeBy x r4)
  let r5 := valDropBy x r4
  let rhs := valWordToNat (valTakeBy x r5)
  let nextRem := valDropBy x r5
  let stepOk := valAnd (.cons (valNatLt (.cons lhs bnd)) (valNatLt (.cons rhs bnd)))
  .cons (valAnd (.cons ok stepOk)) nextRem

private theorem vp_b2ValidStep : ValPolyComp b2ValidStep := by
  have hac := vp_p2; have hctx := vp_t2
  have hok := vp_fstOf hac; have hrem := vp_sndOf hac
  have hx := vp_fstOf hctx; have hbnd := vp_sndOf hctx
  have hr4 := vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf hrem)))
  have hlhs := vp_comp vp_valWordToNat (vp_map2 vp_valTakeBy hx hr4)
  have hr5 := vp_map2 vp_valDropBy hx hr4
  have hrhs := vp_comp vp_valWordToNat (vp_map2 vp_valTakeBy hx hr5)
  have hnext := vp_map2 vp_valDropBy hx hr5
  have hst := vp_map2 vp_valAnd (vp_map2 vp_valNatLt hlhs hbnd) (vp_map2 vp_valNatLt hrhs hbnd)
  have hres := vp_pair (vp_map2 vp_valAnd hok hst) hnext
  exact valPolyComp_congr (fun _ => rfl) hres

private theorem encSize_valSnd_le (v : Val) : encSize (valSnd v) ≤ encSize v := by
  cases v <;> dsimp only [valSnd, encSize] <;> omega

private theorem encSize_valDropBy_le (u xs : Val) : encSize (valDropBy u xs) ≤ encSize xs := by
  dsimp only [valDropBy]
  induction u generalizing xs with
  | nil => exact Nat.le_refl _
  | cons _ tl _ ih =>
      dsimp only [valFoldAux, valFst, valSnd]
      exact le_trans (ih (valSnd xs)) (encSize_valSnd_le xs)

private theorem encSize_valAnd_le (p : Val) : encSize (valAnd p) ≤ 3 := by
  dsimp only [valAnd]
  cases valFst p with
  | nil => dsimp only [encSize]; omega
  | cons _ _ =>
      cases valSnd p with
      | nil => dsimp only [encSize]; omega
      | cons _ _ => dsimp only [boolToVal, valTrue, encSize]; omega

private def b2GateStep (p : Val) : Val :=
  let ac := valFst (valSnd p); let x := valSnd (valSnd p)
  let rem := valFst ac; let vals := valSnd ac
  let f00 := valFst rem; let r1 := valSnd rem
  let f01 := valFst r1; let r2 := valSnd r1
  let f10 := valFst r2; let r3 := valSnd r2
  let f11 := valFst r3; let r4 := valSnd r3
  let lhs := valWordToNat (valTakeBy x r4)
  let r5 := valDropBy x r4
  let rhs := valWordToNat (valTakeBy x r5)
  let nextRem := valDropBy x r5
  let a := valListGetDN vals lhs .nil
  let b := valListGetDN vals rhs .nil
  let raw := match a with
    | .nil => match b with | .nil => f00 | .cons _ _ => f01
    | .cons _ _ => match b with | .nil => f10 | .cons _ _ => f11
  let v := valNot (valNot raw)
  .cons nextRem (valAppend vals (.cons v .nil))

private theorem vp_b2GateStep : ValPolyComp b2GateStep := by
  have hac := vp_p2; have hx := vp_t2
  have hrem := vp_fstOf hac; have hvals := vp_sndOf hac
  have hf00 := vp_fstOf hrem; have hr1 := vp_sndOf hrem
  have hf01 := vp_fstOf hr1; have hr2 := vp_sndOf hr1
  have hf10 := vp_fstOf hr2; have hr3 := vp_sndOf hr2
  have hf11 := vp_fstOf hr3; have hr4 := vp_sndOf hr3
  have hlhs := vp_comp vp_valWordToNat (vp_map2 vp_valTakeBy hx hr4)
  have hr5 := vp_map2 vp_valDropBy hx hr4
  have hrhs := vp_comp vp_valWordToNat (vp_map2 vp_valTakeBy hx hr5)
  have hnext := vp_map2 vp_valDropBy hx hr5
  have ha := vp_map3 vp_valListGetDN hvals hlhs (vp_const .nil)
  have hb := vp_map3 vp_valListGetDN hvals hrhs (vp_const .nil)
  have hraw := vp_ite ha (vp_ite hb hf11 hf10) (vp_ite hb hf01 hf00)
  have hv := vp_comp vp_valNot (vp_comp vp_valNot hraw)
  have hres := vp_pair hnext (vp_map2 vp_valAppend hvals (vp_pair hv (vp_const .nil)))
  exact valPolyComp_congr (fun _ => rfl) hres

private theorem encSize_valRevAppend_le (a b : Val) :
    encSize (valRevAppend a b) ≤ encSize a + encSize b := by
  dsimp only [valRevAppend]
  induction a generalizing b with
  | nil => dsimp only [valFoldAux, encSize]; omega
  | cons hd tl _ ih =>
      dsimp only [valFoldAux]
      change encSize (valFoldAux _ tl (.cons hd b) .nil) ≤ _
      have h := ih (.cons hd b)
      dsimp only [encSize] at h ⊢; omega

private theorem encSize_valAppend_le (a b : Val) :
    encSize (valAppend a b) ≤ encSize a + encSize b + 1 := by
  dsimp only [valAppend, valRev]
  have h1 := encSize_valRevAppend_le (valRevAppend a .nil) b
  have h2 := encSize_valRevAppend_le a .nil
  dsimp only [encSize] at h2; omega

private theorem encSize_valNot_le (v : Val) : encSize (valNot v) ≤ 3 := by
  cases v <;> dsimp only [valNot, boolToVal, valTrue, encSize] <;> omega

/-- Evaluate a fixed-width `B2Circuit` bitstring `code` (`gU` gates, `|x|` inputs) on `z`. -/
def valEvalB2Code (x gU code z : Val) : Val :=
  let isW := valFst code; let r1 := valSnd code
  let bn := valFst r1; let r2 := valSnd r1
  let outIdx := valWordToNat (valTakeBy x r2)
  let gateBits := valDropBy x r2
  let vals := valSnd (valFoldAux b2GateStep gU (.cons gateBits z) x)
  match isW with
  | .nil => valNot (valNot bn)
  | .cons _ _ => valXorB (.cons (valListGetDN vals outIdx .nil) bn)

/-- `valEvalB2Code` is `ValPolyComp` on 4-tuples `.cons x (.cons gU (.cons code z))`. -/
theorem vp_valEvalB2Code :
    ValPolyComp (fun p => valEvalB2Code (valFst p) (valFst (valSnd p))
      (valFst (valSnd (valSnd p))) (valSnd (valSnd (valSnd p)))) := by
  have hx := vp_fst; have hgU := vp_p2; have hcd := vp_p3; have hz := vp_t3
  have hisW := vp_fstOf hcd; have hr1 := vp_sndOf hcd
  have hbn := vp_fstOf hr1; have hr2 := vp_sndOf hr1
  have hout := vp_comp vp_valWordToNat (vp_map2 vp_valTakeBy hx hr2)
  have hgb := vp_map2 vp_valDropBy hx hr2
  have hfold := vp_fold_add vp_b2GateStep 10 0 (fun _ ac ct => by
    have hfc : ∀ a b : Val, valFst (.cons a b) = a := fun _ _ => rfl
    have hsc : ∀ a b : Val, valSnd (.cons a b) = b := fun _ _ => rfl
    dsimp only [b2GateStep, Nat.pow_zero, Nat.mul_one]
    simp only [hfc, hsc]
    have hrem : encSize (valDropBy ct (valDropBy ct (valSnd (valSnd (valSnd (valSnd (valFst ac))))))) ≤
        encSize (valFst ac) :=
      le_trans (encSize_valDropBy_le _ _) (le_trans (encSize_valDropBy_le _ _)
        (le_trans (encSize_valSnd_le _) (le_trans (encSize_valSnd_le _)
          (le_trans (encSize_valSnd_le _) (encSize_valSnd_le _)))))
    set rawV : Val := match valListGetDN (valSnd ac)
        (valWordToNat (valTakeBy ct (valSnd (valSnd (valSnd (valSnd (valFst ac))))))) .nil with
      | .nil => match valListGetDN (valSnd ac)
          (valWordToNat (valTakeBy ct (valDropBy ct (valSnd (valSnd (valSnd (valSnd (valFst ac)))))))) .nil with
        | .nil => valFst (valFst ac)
        | .cons _ _ => valFst (valSnd (valFst ac))
      | .cons _ _ => match valListGetDN (valSnd ac)
          (valWordToNat (valTakeBy ct (valDropBy ct (valSnd (valSnd (valSnd (valSnd (valFst ac)))))))) .nil with
        | .nil => valFst (valSnd (valSnd (valFst ac)))
        | .cons _ _ => valFst (valSnd (valSnd (valSnd (valFst ac))))
    have hv : encSize (valNot (valNot rawV)) ≤ 3 := encSize_valNot_le _
    have hcons : encSize (.cons (valNot (valNot rawV)) .nil) ≤ 5 := by
      dsimp only [encSize]; omega
    have happ := encSize_valAppend_le (valSnd ac) (.cons (valNot (valNot rawV)) .nil)
    have hac : encSize (valFst ac) + encSize (valSnd ac) ≤ encSize ac + 1 := by
      cases ac <;> dsimp only [valFst, valSnd, encSize] <;> omega
    dsimp only [encSize]
    omega)
    hgU (vp_pair hgb hz) hx
  have hvals := vp_sndOf hfold
  have hres := vp_ite hisW
    (vp_map2 vp_valXorB (vp_map3 vp_valListGetDN hvals hout (vp_const .nil)) hbn)
    (vp_comp vp_valNot (vp_comp vp_valNot hbn))
  exact valPolyComp_congr (fun _ => rfl) hres

private def b2EvalTableItem (p : Val) : Val :=
  let idx := valFst p; let ctx := valSnd p
  let x := valFst ctx; let gU := valFst (valSnd ctx); let code := valSnd (valSnd ctx)
  valEvalB2Code x gU code (valIdxToWordBy x idx)

private theorem vp_b2EvalTableItem : ValPolyComp b2EvalTableItem := by
  have hx := vp_fstOf vp_snd; have hgU := vp_fstOf (vp_sndOf vp_snd)
  have hcd := vp_sndOf (vp_sndOf vp_snd)
  have hres := vp_map4 vp_valEvalB2Code hx hgU hcd (vp_map2 vp_valIdxToWordBy hx vp_fst)
  exact valPolyComp_congr (fun _ => rfl) hres

/-- Check whether `code` is a valid fixed-width encoding of a circuit in `allFixedLenB2Circuits |x| G`
(`G = valSpineLen gU`) whose truth table matches `T`. -/
def valB2MatchesTable (x gU T code : Val) : Val :=
  let n := valListLen x; let g := valListLen gU
  let bnd := valNatAdd (.cons n g)
  let expLen := valNatAdd (.cons (valNatAdd (.cons (natToVal 2) n))
    (valNatMul (.cons g (valNatAdd (.cons (natToVal 4) (valNatMul (.cons (natToVal 2) n)))))))
  let okLen := valNatEq (.cons (valListLen code) expLen)
  let isW := valFst code; let r2 := valSnd (valSnd code)
  let outIdx := valWordToNat (valTakeBy x r2)
  let gateBits := valDropBy x r2
  let okOut := match isW with | .nil => valTrue | .cons _ _ => valNatLt (.cons outIdx bnd)
  let okGs := valFst (valFoldAux b2ValidStep gU (.cons valTrue gateBits) (.cons x bnd))
  let okMeta := valAnd (.cons okLen (valAnd (.cons okOut okGs)))
  valAnd (.cons okMeta (valWordEq (.cons (valRangeMap b2EvalTableItem T (.cons x (.cons gU code))) T)))

/-- `valB2MatchesTable` is `ValPolyComp` on 4-tuples `.cons x (.cons gU (.cons T code))`. -/
theorem vp_valB2MatchesTable :
    ValPolyComp (fun p => valB2MatchesTable (valFst p) (valFst (valSnd p))
      (valFst (valSnd (valSnd p))) (valSnd (valSnd (valSnd p)))) := by
  have hx := vp_fst; have hgU := vp_p2; have hT := vp_p3; have hcd := vp_t3
  have hn := vp_comp vp_valListLen hx; have hg := vp_comp vp_valListLen hgU
  have hbnd := vp_map2 vp_valNatAdd hn hg
  have hexp := vp_map2 vp_valNatAdd (vp_map2 vp_valNatAdd (vp_const (natToVal 2)) hn)
    (vp_map2 vp_valNatMul hg (vp_map2 vp_valNatAdd (vp_const (natToVal 4))
      (vp_map2 vp_valNatMul (vp_const (natToVal 2)) hn)))
  have hokLen := vp_map2 vp_valNatEq (vp_comp vp_valListLen hcd) hexp
  have hisW := vp_fstOf hcd; have hr2 := vp_sndOf (vp_sndOf hcd)
  have hout := vp_comp vp_valWordToNat (vp_map2 vp_valTakeBy hx hr2)
  have hgb := vp_map2 vp_valDropBy hx hr2
  have hokOut := vp_ite hisW (vp_map2 vp_valNatLt hout hbnd) (vp_const valTrue)
  have hfold := vp_fold_add vp_b2ValidStep 5 0 (fun _ ac ct => by
    dsimp only [b2ValidStep, valFst, valSnd, Nat.pow_zero, Nat.mul_one]
    have hrem : encSize (valDropBy (valFst ct) (valDropBy (valFst ct)
        (valSnd (valSnd (valSnd (valSnd (valSnd ac))))))) ≤ encSize (valSnd ac) :=
      le_trans (encSize_valDropBy_le _ _) (le_trans (encSize_valDropBy_le _ _)
        (le_trans (encSize_valSnd_le _) (le_trans (encSize_valSnd_le _)
          (le_trans (encSize_valSnd_le _) (encSize_valSnd_le _)))))
    have hok := encSize_valAnd_le
      (.cons (valFst ac) (valAnd (.cons (valNatLt (.cons (valWordToNat
          (valTakeBy (valFst ct) (valSnd (valSnd (valSnd (valSnd (valSnd ac))))))) (valSnd ct)))
        (valNatLt (.cons (valWordToNat
          (valTakeBy (valFst ct) (valDropBy (valFst ct)
            (valSnd (valSnd (valSnd (valSnd (valSnd ac)))))))) (valSnd ct))))))
    cases ac with
    | nil => dsimp only [valFst, valSnd, encSize] at hrem hok ⊢; omega
    | cons a b => dsimp only [valFst, valSnd, encSize] at hrem hok ⊢; omega)
    hgU (vp_pair (vp_const valTrue) hgb) (vp_pair hx hbnd)
  have hokMeta := vp_map2 vp_valAnd hokLen (vp_map2 vp_valAnd hokOut (vp_fstOf hfold))
  have htbl := vp_valRangeMap vp_b2EvalTableItem hT (vp_pair hx (vp_pair hgU hcd))
  have hres := vp_map2 vp_valAnd hokMeta (vp_map2 vp_valWordEq htbl hT)
  exact valPolyComp_congr (fun _ => rfl) hres

private theorem b2ValidFold_eq (x : Word) (bnd : Nat) :
    ∀ (G : Nat) (ok : Bool) (bs : Word), bs.length = G * (4 + 2 * x.length) →
      valFst (valFoldAux b2ValidStep (unaryVal G) (.cons (boolToVal ok) (wordToVal bs))
        (.cons (wordToVal x) (natToVal bnd))) =
        boolToVal (ok && (decodeB2Gates x.length G bs).all
          (fun g => decide (g.lhs < bnd) && decide (g.rhs < bnd))) := by
  intro G; induction G with
  | zero => intro ok bs _; simp [unaryVal, valFoldAux, decodeB2Gates, valFst]
  | succ G ih =>
      intro ok bs hbs
      rw [Nat.succ_mul] at hbs
      rcases bs with _ | ⟨f00, _ | ⟨f01, _ | ⟨f10, _ | ⟨f11, rest⟩⟩⟩⟩ <;>
        simp only [List.length_nil, List.length_cons] at hbs
      · omega
      · omega
      · omega
      · omega
      · have hrest : rest.length = 2 * x.length + G * (4 + 2 * x.length) := by omega
        have hstep : b2ValidStep (.cons .nil (.cons (.cons (boolToVal ok)
            (wordToVal (f00 :: f01 :: f10 :: f11 :: rest)))
            (.cons (wordToVal x) (natToVal bnd)))) =
            .cons (boolToVal (ok && (decide (SanthanamMA1LowerBound.wordToNat (rest.take x.length) < bnd) &&
              decide (SanthanamMA1LowerBound.wordToNat ((rest.drop x.length).take x.length) < bnd))))
              (wordToVal ((rest.drop x.length).drop x.length)) := by
          dsimp only [b2ValidStep, valFst, valSnd, wordToVal]
          rw [valTakeBy_word, valDropBy_word, valSpineLen_wordToVal, valWordToNat_word,
            valTakeBy_word, valDropBy_word, valSpineLen_wordToVal, valWordToNat_word,
            valNatLt_nat, valNatLt_nat, valAnd_bool, valAnd_bool]
        dsimp only [unaryVal, valFoldAux]
        rw [hstep, ih _ _ (by simp [hrest]; omega)]
        simp [decodeB2Gates, Bool.and_assoc]

private theorem b2GateFold_eq (x : Word) :
    ∀ (G : Nat) (bs vals : Word), bs.length = G * (4 + 2 * x.length) →
      valSnd (valFoldAux b2GateStep (unaryVal G) (.cons (wordToVal bs) (wordToVal vals)) (wordToVal x)) =
        wordToVal (NearMaxCircuitAndLinearBounds.evalB2Gates (decodeB2Gates x.length G bs) vals) := by
  intro G; induction G with
  | zero => intro bs vals _; rfl
  | succ G ih =>
      intro bs vals hbs
      rw [Nat.succ_mul] at hbs
      rcases bs with _ | ⟨f00, _ | ⟨f01, _ | ⟨f10, _ | ⟨f11, rest⟩⟩⟩⟩ <;>
        simp only [List.length_nil, List.length_cons] at hbs
      · omega
      · omega
      · omega
      · omega
      · have hrest : rest.length = 2 * x.length + G * (4 + 2 * x.length) := by omega
        have hstep : b2GateStep (.cons .nil (.cons (.cons
            (wordToVal (f00 :: f01 :: f10 :: f11 :: rest)) (wordToVal vals)) (wordToVal x))) =
            .cons (wordToVal ((rest.drop x.length).drop x.length))
              (wordToVal (vals ++ [(NearMaxCircuitAndLinearBounds.B2Op.mk f00 f01 f10 f11).eval
                (OracleCircuit.lookup vals (SanthanamMA1LowerBound.wordToNat (rest.take x.length)))
                (OracleCircuit.lookup vals
                  (SanthanamMA1LowerBound.wordToNat ((rest.drop x.length).take x.length)))])) := by
          dsimp only [b2GateStep, valFst, valSnd, wordToVal]
          rw [valTakeBy_word, valDropBy_word, valSpineLen_wordToVal, valWordToNat_word,
            valTakeBy_word, valDropBy_word, valSpineLen_wordToVal, valWordToNat_word,
            valListGetDN_word_lookup, valListGetDN_word_lookup]
          have hbit : ∀ b : Bool, Val.cons (valNot (valNot (boolToVal b))) .nil = wordToVal [b] := by
            intro b; cases b <;> rfl
          cases OracleCircuit.lookup vals (SanthanamMA1LowerBound.wordToNat (rest.take x.length)) <;>
            cases OracleCircuit.lookup vals (SanthanamMA1LowerBound.wordToNat ((rest.drop x.length).take x.length)) <;>
            (dsimp only [NearMaxCircuitAndLinearBounds.B2Op.eval];
              change Val.cons _ (valAppend (wordToVal vals) (Val.cons (valNot (valNot (boolToVal _))) .nil)) = _;
              rw [hbit, valAppend_word])
        dsimp only [unaryVal, valFoldAux]
        rw [hstep, ih _ _ (by simp [hrest]; omega)]; rfl

private theorem valB2MatchesTable_word (x T code : Word) (G : Nat) (hT : T.length = 2 ^ x.length) :
    valB2MatchesTable (wordToVal x) (unaryVal G) (wordToVal T) (wordToVal code) =
      boolToVal (match decodeB2Circuit x.length G code with
        | none => false
        | some C => decide ((ConstructiveKarpLipton.wordsOfLen x.length).map C.eval = T)) := by
  dsimp only [valB2MatchesTable, decodeB2Circuit]
  rw [valListLen_eq, valListLen_eq, valListLen_eq, valSpineLen_wordToVal, valSpineLen_unaryVal,
    valSpineLen_wordToVal, valNatAdd_nat, valNatMul_nat, valNatAdd_nat, valNatMul_nat,
    valNatAdd_nat, valNatAdd_nat, valNatEq_nat]
  by_cases hlen : code.length = 2 + x.length + G * (4 + 2 * x.length)
  · simp only [hlen, decide_true, ↓reduceIte]
    rcases code with _ | ⟨isW, _ | ⟨bn, rest⟩⟩
    · simp at hlen; omega
    · simp at hlen; omega
    · simp only [List.length_cons] at hlen
      have hrest : rest.length = x.length + G * (4 + 2 * x.length) := by omega
      dsimp only [wordToVal, valFst, valSnd]
      rw [valTakeBy_word, valDropBy_word, valSpineLen_wordToVal, valWordToNat_word]
      have hgb_len : (rest.drop x.length).length = G * (4 + 2 * x.length) := by simp [hrest]
      have hvf := b2ValidFold_eq x (x.length + G) G true _ hgb_len
      change valAnd (.cons (valAnd (.cons (boolToVal true) (valAnd (.cons _
        (valFst (valFoldAux b2ValidStep (unaryVal G)
          (.cons (boolToVal true) (wordToVal (rest.drop x.length)))
          (.cons (wordToVal x) (natToVal (x.length + G))))))))) _) = _
      rw [hvf, Bool.true_and]
      have hout_eq : (match boolToVal isW with
          | .nil => valTrue
          | .cons _ _ => valNatLt (.cons (natToVal (SanthanamMA1LowerBound.wordToNat (rest.take x.length)))
              (natToVal (x.length + G)))) =
          boolToVal ((if isW then NearMaxCircuitAndLinearBounds.B2Out.wire
            (SanthanamMA1LowerBound.wordToNat (rest.take x.length)) bn else .const bn).valid (x.length + G)) := by
        cases isW <;> simp [boolToVal, valTrue, valNatLt_nat, NearMaxCircuitAndLinearBounds.B2Out.valid]
      rw [hout_eq, valAnd_bool, valAnd_bool, Bool.true_and]
      by_cases hok : ((if isW then NearMaxCircuitAndLinearBounds.B2Out.wire
          (SanthanamMA1LowerBound.wordToNat (rest.take x.length)) bn else .const bn).valid (x.length + G) &&
          (decodeB2Gates x.length G (rest.drop x.length)).all
            (fun g => decide (g.lhs < x.length + G) && decide (g.rhs < x.length + G))) = true
      · simp only [hok, ↓reduceIte]
        let C : NearMaxCircuitAndLinearBounds.B2Circuit :=
          ⟨x.length, decodeB2Gates x.length G (rest.drop x.length),
            if isW then .wire (SanthanamMA1LowerBound.wordToNat (rest.take x.length)) bn else .const bn⟩
        have hrm := valRangeMap_eq_lt boolToVal b2EvalTableItem
          (fun idx => C.eval ((ConstructiveKarpLipton.wordsOfLen x.length).getD idx []))
          (wordToVal T) (.cons (wordToVal x) (.cons (unaryVal G) (wordToVal (isW :: bn :: rest))))
          (fun idx hidx => by
            rw [valSpineLen_wordToVal, hT] at hidx
            have hfc : ∀ a b : Val, valFst (.cons a b) = a := fun _ _ => rfl
            have hsc : ∀ a b : Val, valSnd (.cons a b) = b := fun _ _ => rfl
            dsimp only [b2EvalTableItem, valEvalB2Code, wordToVal]
            simp only [hfc, hsc]
            rw [valIdxToWordBy_eq x hidx, valTakeBy_word, valDropBy_word, valSpineLen_wordToVal,
              valWordToNat_word, b2GateFold_eq x G _ _ hgb_len]
            have hzlen : ((ConstructiveKarpLipton.wordsOfLen x.length).getD idx []).length = x.length := by
              have hi : idx < (ConstructiveKarpLipton.wordsOfLen x.length).length := by
                rw [ConstructiveKarpLipton.wordsOfLen_length]; exact hidx
              rw [List.getD_eq_getElem _ _ hi]
              exact (ConstructiveKarpLipton.mem_wordsOfLen_iff x.length _).mp (List.getElem_mem hi)
            dsimp only [NearMaxCircuitAndLinearBounds.B2Circuit.eval, C]
            rw [NearMaxCircuitAndLinearBounds.padInput_eq_self hzlen]
            cases isW with
            | false => cases bn <;> rfl
            | true =>
                have hbt : boolToVal true = .cons .nil .nil := rfl
                rw [hbt]; dsimp only
                rw [valListGetDN_word_lookup, valXorB_bool]
                simp only [↓reduceIte, NearMaxCircuitAndLinearBounds.B2Out.eval])
        rw [valSpineLen_wordToVal, hT, ← wordToVal_eq_listToVal] at hrm
        have hct : (List.range (2 ^ x.length)).map
            (fun idx => C.eval ((ConstructiveKarpLipton.wordsOfLen x.length).getD idx [])) =
            (ConstructiveKarpLipton.wordsOfLen x.length).map C.eval := by
          refine List.ext_getElem (by simp [ConstructiveKarpLipton.wordsOfLen_length]) fun i hi1 hi2 => ?_
          have hiw : i < (ConstructiveKarpLipton.wordsOfLen x.length).length := by
            simpa [ConstructiveKarpLipton.wordsOfLen_length] using hi1
          simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hiw]
        rw [hct] at hrm
        dsimp only [wordToVal] at hrm
        rw [hrm, valWordEq_word, valAnd_bool, Bool.true_and]
      · have hokf : ((if isW then NearMaxCircuitAndLinearBounds.B2Out.wire
            (SanthanamMA1LowerBound.wordToNat (rest.take x.length)) bn else .const bn).valid (x.length + G) &&
            (decodeB2Gates x.length G (rest.drop x.length)).all
              (fun g => decide (g.lhs < x.length + G) && decide (g.rhs < x.length + G))) = false :=
          Bool.eq_false_iff.mpr hok
        simp only [hokf, Bool.false_eq_true, ↓reduceIte]
        rfl
  · simp only [hlen, decide_false, ↓reduceIte]
    rfl

/-- `ValPolyComp` verifier for `b2NearMaxHardLang ∈ InBM_Sigma3Exp` on
`bmPairWord x (bmPairWord (bmPairWord gU T) (bmPairWord w2 w3))`. -/
def valB2HardSigma3 (w : Val) : Val :=
  match valUnframeWord w with
  | .nil => .nil
  | .cons _ p1 =>
      let x := valFst p1; let r1 := valSnd p1
      match valUnframeWord r1 with
      | .nil => .nil
      | .cons _ p2 =>
          let w1 := valFst p2; let r2 := valSnd p2
          match valUnframeWord w1 with
          | .nil => .nil
          | .cons _ p12 =>
              let gW := valFst p12; let T := valSnd p12
              match valUnframeWord r2 with
              | .nil => .nil
              | .cons _ p3 =>
                  let w2 := valFst p3; let w3 := valSnd p3
                  let n := valListLen x; let twoP := valTwoPowU x
                  let gU := valReplicateBy gW .nil
                  let g := valListLen gU; let eightN := valNatMul (.cons (natToVal 8) n)
                  let okG := valAnd (.cons (valNatLe (.cons (natToVal 2) n))
                    (valAnd (.cons (valNatLe (.cons (valNatMul (.cons g eightN)) twoP))
                      (valNatLt (.cons twoP (valNatMul (.cons (valNatSucc g) eightN)))))))
                  let okT := valAnd (.cons okG (valAnd (.cons (valNatEq (.cons (valListLen T) twoP))
                    (valListGetDN T (valWordToNat (valRev x)) .nil))))
                  let okBr := match w2 with
                    | .nil => valTrue
                    | .cons tag body =>
                        match tag with
                        | .nil => valNot (valB2MatchesTable x gU T body)
                        | .cons _ _ =>
                            let isPrev := valAnd (.cons (valNatEq (.cons (valListLen body) twoP))
                              (valWordLexLt body T))
                            match isPrev with
                            | .nil => valTrue
                            | .cons _ _ => valB2MatchesTable x gU body w3
                  valAnd (.cons okT okBr)

/-- `valB2HardSigma3` is `ValPolyComp`. -/
theorem vp_valB2HardSigma3 : ValPolyComp valB2HardSigma3 := by
  have hu1 := vp_valUnframeWord
  have hx := vp_fstOf (vp_sndOf hu1); have hr1 := vp_sndOf (vp_sndOf hu1)
  have hu2 := vp_comp vp_valUnframeWord hr1
  have hw1 := vp_fstOf (vp_sndOf hu2); have hr2 := vp_sndOf (vp_sndOf hu2)
  have hu12 := vp_comp vp_valUnframeWord hw1
  have hgW := vp_fstOf (vp_sndOf hu12); have hT := vp_sndOf (vp_sndOf hu12)
  have hu3 := vp_comp vp_valUnframeWord hr2
  have hw2 := vp_fstOf (vp_sndOf hu3); have hw3 := vp_sndOf (vp_sndOf hu3)
  have htag := vp_fstOf hw2; have hbody := vp_sndOf hw2
  have hn := vp_comp vp_valListLen hx; have h2p := vp_comp vp_valTwoPowU hx
  have hgU := vp_map2 vp_valReplicateBy hgW (vp_const .nil)
  have hg := vp_comp vp_valListLen hgU
  have h8n := vp_map2 vp_valNatMul (vp_const (natToVal 8)) hn
  have hokG := vp_map2 vp_valAnd (vp_map2 vp_valNatLe (vp_const (natToVal 2)) hn)
    (vp_map2 vp_valAnd (vp_map2 vp_valNatLe (vp_map2 vp_valNatMul hg h8n) h2p)
      (vp_map2 vp_valNatLt h2p (vp_map2 vp_valNatMul (vp_comp vp_valNatSucc hg) h8n)))
  have hokT := vp_map2 vp_valAnd hokG (vp_map2 vp_valAnd
    (vp_map2 vp_valNatEq (vp_comp vp_valListLen hT) h2p)
    (vp_map3 vp_valListGetDN hT (vp_comp vp_valWordToNat (vp_comp vp_valRev hx)) (vp_const .nil)))
  have hnotCov := vp_comp vp_valNot (vp_map4 vp_valB2MatchesTable hx hgU hT hbody)
  have hisPrev := vp_map2 vp_valAnd (vp_map2 vp_valNatEq (vp_comp vp_valListLen hbody) h2p)
    (vp_map2 vp_valWordLexLt hbody hT)
  have hprevOk := vp_ite hisPrev (vp_map4 vp_valB2MatchesTable hx hgU hbody hw3) (vp_const valTrue)
  have hbr := vp_ite hw2 (vp_ite htag hprevOk hnotCov) (vp_const valTrue)
  have hres := vp_ite hu1 (vp_ite hu2 (vp_ite hu12 (vp_ite hu3 (vp_map2 vp_valAnd hokT hbr)
    (vp_const .nil)) (vp_const .nil)) (vp_const .nil)) (vp_const .nil)
  exact valPolyComp_congr (fun w => by
    have hfc : ∀ a b : Val, valFst (.cons a b) = a := fun _ _ => rfl
    have hsc : ∀ a b : Val, valSnd (.cons a b) = b := fun _ _ => rfl
    dsimp only [valB2HardSigma3]
    cases valUnframeWord w with
    | nil => rfl
    | cons _ p1 =>
        simp only [hfc, hsc]
        cases valUnframeWord (valSnd p1) with
        | nil => rfl
        | cons _ p2 =>
            simp only [hsc]
            cases valUnframeWord (valFst p2) with
            | nil => rfl
            | cons _ p12 =>
                simp only [hsc]
                cases valUnframeWord (valSnd p2) with
                | nil => rfl
                | cons _ p3 =>
                    simp only [hsc]
                    cases valFst p3 with
                    | nil => rfl
                    | cons tag body =>
                        simp only [hfc, hsc]
                        cases tag <;> rfl) hres

private theorem b2_code_len_le {n : Nat} (hn : 2 ≤ n) :
    2 + n + (2 ^ n / (8 * n)) * (4 + 2 * n) ≤ 4 * 2 ^ n := by
  have h1 : (2 ^ n / (8 * n)) * (8 * n) ≤ 2 ^ n := Nat.div_mul_le_self _ _
  have h3 : (2 ^ n / (8 * n)) * (4 + 2 * n) ≤ 2 ^ n :=
    le_trans (Nat.mul_le_mul_left _ (by omega : 4 + 2 * n ≤ 8 * n)) h1
  have h4 : n < 2 ^ n := lt_two_pow_self n
  have h5 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  omega

private theorem valB2HardSigma3_eval (x w1 w2 w3 : Word) :
    valB2HardSigma3 (wordToVal (NearMaxCircuitAndLinearBounds.bmPairWord x
      (NearMaxCircuitAndLinearBounds.bmPairWord w1
        (NearMaxCircuitAndLinearBounds.bmPairWord w2 w3)))) =
      match SanthanamMA1LowerBound.unframeWord w1 with
      | none => .nil
      | some (gW, T) =>
          let G := gW.length
          let okT := decide (2 ≤ x.length) &&
            (decide (G * (8 * x.length) ≤ 2 ^ x.length) &&
              decide (2 ^ x.length < (G + 1) * (8 * x.length))) &&
            (decide (T.length = 2 ^ x.length) &&
              OracleCircuit.lookup T (ConstructiveKarpLipton.wordIndex x.length x))
          let okBr := match w2 with
            | [] => true
            | false :: body =>
                if T.length = 2 ^ x.length then
                  !(match decodeB2Circuit x.length G body with
                    | none => false
                    | some C => decide ((ConstructiveKarpLipton.wordsOfLen x.length).map C.eval = T))
                else true
            | true :: body =>
                if body.length = 2 ^ x.length then
                  if T.length = 2 ^ x.length then
                    if ConstructiveKarpLipton.wordIndex (2 ^ x.length) body <
                        ConstructiveKarpLipton.wordIndex (2 ^ x.length) T then
                      match decodeB2Circuit x.length G w3 with
                      | none => false
                      | some C => decide ((ConstructiveKarpLipton.wordsOfLen x.length).map C.eval = body)
                    else true
                  else true
                else true
          boolToVal (okT && okBr) := by
  dsimp only [valB2HardSigma3]
  rw [bmPairWord_unframe]; dsimp only [valFst, valSnd]
  rw [bmPairWord_unframe]; dsimp only [valFst, valSnd]
  rw [valUnframeWord_word]
  cases hu12 : SanthanamMA1LowerBound.unframeWord w1 with
  | none => rfl
  | some p12 =>
      rcases p12 with ⟨gW, T⟩
      dsimp only [optToVal, valFst, valSnd]
      rw [bmPairWord_unframe]; dsimp only [valFst, valSnd]
      rw [valListLen_eq, valSpineLen_wordToVal, valTwoPowU_eq, valSpineLen_wordToVal,
        valReplicateBy_nil, valSpineLen_wordToVal, valListLen_eq, valSpineLen_unaryVal,
        valNatMul_nat, valNatLe_nat, valNatMul_nat, valNatLe_nat, valNatSucc_nat,
        valNatMul_nat, valNatLt_nat, valAnd_bool, valAnd_bool,
        valListLen_eq, valSpineLen_wordToVal, valNatEq_nat, valRev_word, valWordToNat_word,
        wordIndex_eq_wordToNat_reverse rfl, valListGetDN_word_lookup, valAnd_bool, valAnd_bool]
      by_cases hTl : T.length = 2 ^ x.length
      · simp only [hTl, decide_true, Bool.true_and, ↓reduceIte]
        cases w2 with
        | nil =>
            dsimp only [wordToVal]
            rw [show valTrue = boolToVal true from rfl, valAnd_bool]
        | cons tag body =>
            cases tag with
            | false =>
                dsimp only [wordToVal]
                rw [show boolToVal false = .nil from rfl]
                dsimp only
                rw [valB2MatchesTable_word x T body gW.length hTl, valNot_bool, valAnd_bool]
            | true =>
                dsimp only [wordToVal]
                rw [show boolToVal true = .cons .nil .nil from rfl]
                dsimp only
                rw [valListLen_eq, valSpineLen_wordToVal, valNatEq_nat]
                by_cases hbl : body.length = 2 ^ x.length
                · simp only [hbl, decide_true, ↓reduceIte]
                  rw [valWordLexLt_word hbl hTl, valAnd_bool, Bool.true_and]
                  by_cases hlt : ConstructiveKarpLipton.wordIndex (2 ^ x.length) body <
                      ConstructiveKarpLipton.wordIndex (2 ^ x.length) T
                  · simp only [hlt, decide_true, ↓reduceIte]
                    rw [show boolToVal true = .cons .nil .nil from rfl]
                    dsimp only
                    rw [valB2MatchesTable_word x body w3 gW.length hbl, valAnd_bool]
                  · simp only [hlt, decide_false, ↓reduceIte]
                    rw [show boolToVal false = .nil from rfl]
                    dsimp only
                    rw [show valTrue = boolToVal true from rfl, valAnd_bool]
                · simp only [hbl, decide_false, ↓reduceIte]
                  rw [show ∀ v, valAnd (.cons (boolToVal false) v) = .nil from fun _ => rfl]
                  dsimp only
                  rw [show valTrue = boolToVal true from rfl, valAnd_bool]
      · simp only [hTl, decide_false, Bool.false_and, Bool.and_false]
        change valAnd (.cons (boolToVal false) _) = boolToVal false
        rfl

/-- **Unconditional `Σ₃^E` Near-Maximum `B_2` Lower Bound (`0` hypotheses):**
`b2NearMaxHardLang` belongs to clocked uniform `InBM_Sigma3Exp` and defeats all full-basis `B_2`
circuits of gate count `2 ^ n / (8 * n)` at every slice `n ≥ 2`. -/
theorem b2NearMaxHardLang_inBM_sigma3Exp_near_max :
    InBM_Sigma3Exp b2NearMaxHardLang ∧
      ∀ n : Nat, 2 ≤ n → NearMaxCircuitAndLinearBounds.NearMaxB2HardAt b2NearMaxHardLang 8 n := by
  constructor
  · obtain ⟨p, ct, kt, hp⟩ := valPolyComp_to_expBM_pair3 vp_valB2HardSigma3 4 1 5 1 4 1
    refine ⟨p, 4, 1, 5, 1, 4, 1, ct, kt, fun x => ?_⟩
    by_cases hn2 : 2 ≤ x.length
    · let G := 2 ^ x.length / (8 * x.length)
      obtain ⟨T0, hfind⟩ := NearMaxCircuitAndLinearBounds.firstHardB2Table_find?_eq_some hn2 (Nat.le_refl G)
      have hT0_eq : NearMaxCircuitAndLinearBounds.firstHardB2Table x.length G = T0 := by
        dsimp only [NearMaxCircuitAndLinearBounds.firstHardB2Table]; rw [hfind]; rfl
      have hchar : ∀ T : Word,
          T = NearMaxCircuitAndLinearBounds.firstHardB2Table x.length G ↔
            T.length = 2 ^ x.length ∧
            T ∉ NearMaxCircuitAndLinearBounds.coveredB2Tables x.length G ∧
            ∀ T' : Word, T'.length = 2 ^ x.length →
              ConstructiveKarpLipton.wordIndex (2 ^ x.length) T' <
                ConstructiveKarpLipton.wordIndex (2 ^ x.length) T →
              T' ∈ NearMaxCircuitAndLinearBounds.coveredB2Tables x.length G := by
        intro T; rw [hT0_eq]
        have h0 := eq_find_wordsOfLen_iff hfind T
        simp only [Bool.not_eq_true', Bool.not_eq_false', List.contains_eq_mem,
          decide_eq_false_iff_not, decide_eq_true_eq] at h0
        exact h0
      have hcov_iff : ∀ T' : Word, T' ∈ NearMaxCircuitAndLinearBounds.coveredB2Tables x.length G ↔
          ∃ code : Word, code.length ≤ 4 * 2 ^ x.length ∧
            ∃ C, decodeB2Circuit x.length G code = some C ∧
              (ConstructiveKarpLipton.wordsOfLen x.length).map C.eval = T' := by
        intro T'; constructor
        · intro hm
          obtain ⟨C, hCmem, hCtab⟩ := List.mem_map.mp hm
          have hCgs : C.gates.length = G := by
            simp only [NearMaxCircuitAndLinearBounds.allFixedLenB2Circuits, List.mem_flatMap,
              List.mem_map] at hCmem
            rcases hCmem with ⟨_, _, gs, hgs, rfl⟩
            have hgen : ∀ k ls, ls ∈ NearMaxCircuitAndLinearBounds.allB2GateLists (x.length + G) k →
                ls.length = k := by
              intro k; induction k with
              | zero => intro ls h; simp [NearMaxCircuitAndLinearBounds.allB2GateLists] at h; subst h; rfl
              | succ k ih =>
                  intro ls h
                  simp only [NearMaxCircuitAndLinearBounds.allB2GateLists, List.mem_flatMap,
                    List.mem_map] at h
                  rcases h with ⟨_, _, tl, htl, rfl⟩; simp [ih tl htl]
            exact hgen G gs hgs
          refine ⟨encodeB2Circuit x.length C, ?_, C,
            decodeB2Circuit_encode (Nat.le_of_lt (n_add_div8n_lt_two_pow hn2)) hCmem, hCtab⟩
          rw [encodeB2Circuit_length, hCgs]; exact b2_code_len_le hn2
        · rintro ⟨code, _, C, hdec, htab⟩
          dsimp only [decodeB2Circuit] at hdec
          by_cases hcl : code.length = 2 + x.length + G * (4 + 2 * x.length)
          · simp only [hcl, ↓reduceIte] at hdec
            rcases code with _ | ⟨isW, _ | ⟨bn, rest⟩⟩
            · simp at hdec
            · simp at hdec
            · dsimp only at hdec
              by_cases hok : ((if isW then NearMaxCircuitAndLinearBounds.B2Out.wire
                    (SanthanamMA1LowerBound.wordToNat (rest.take x.length)) bn else .const bn).valid (x.length + G) &&
                  (decodeB2Gates x.length G (rest.drop x.length)).all
                    (fun g => decide (g.lhs < x.length + G) && decide (g.rhs < x.length + G))) = true
              · simp only [hok, ↓reduceIte, Option.some.injEq] at hdec
                subst hdec
                simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
                have hgs_len : (decodeB2Gates x.length G (rest.drop x.length)).length = G := by
                  have hrest_l : (rest.drop x.length).length = G * (4 + 2 * x.length) := by
                    simp only [List.length_cons] at hcl; simp [List.length_drop]; omega
                  have hgen : ∀ k bs, bs.length = k * (4 + 2 * x.length) →
                      (decodeB2Gates x.length k bs).length = k := by
                    intro k; induction k with
                    | zero => intro _ _; rfl
                    | succ k ih =>
                        intro bs hbs
                        rw [Nat.succ_mul] at hbs
                        rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩⟩ <;>
                          simp only [List.length_nil, List.length_cons] at hbs
                        · omega
                        · omega
                        · omega
                        · omega
                        · simp only [decodeB2Gates, List.length_cons,
                            ih ((r.drop x.length).drop x.length)
                              (by rw [List.length_drop, List.length_drop]; omega)]
                  exact hgen G _ hrest_l
                have hCmem : NearMaxCircuitAndLinearBounds.B2Circuit.mk x.length
                    (decodeB2Gates x.length G (rest.drop x.length))
                    (if isW then .wire (SanthanamMA1LowerBound.wordToNat (rest.take x.length)) bn
                      else .const bn) ∈ NearMaxCircuitAndLinearBounds.allFixedLenB2Circuits x.length G := by
                  simp only [NearMaxCircuitAndLinearBounds.allFixedLenB2Circuits, List.mem_flatMap,
                    List.mem_map]
                  exact ⟨_, NearMaxCircuitAndLinearBounds.mem_allB2OutsBound hok.1, _,
                    NearMaxCircuitAndLinearBounds.mem_allB2GateLists hgs_len hok.2, rfl⟩
                exact List.mem_map.mpr ⟨_, hCmem, htab⟩
              · simp only [hok, ↓reduceIte, reduceCtorEq] at hdec
          · simp only [hcl, ↓reduceIte, reduceCtorEq] at hdec
      have hdiv_uniq : ∀ g : Nat,
          (g * (8 * x.length) ≤ 2 ^ x.length ∧ 2 ^ x.length < (g + 1) * (8 * x.length)) ↔ g = G := by
        intro g; constructor
        · rintro ⟨hlo, hhi⟩
          have hpos : 0 < 8 * x.length := by omega
          have h1 : g ≤ 2 ^ x.length / (8 * x.length) := (Nat.le_div_iff_mul_le hpos).mpr hlo
          have h2 : 2 ^ x.length / (8 * x.length) < g + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr hhi
          omega
        · rintro rfl
          have hpos : 0 < 8 * x.length := by omega
          exact ⟨Nat.div_mul_le_self _ _, by
            have := Nat.lt_div_mul_add (a := 2 ^ x.length) hpos
            rw [Nat.add_mul, Nat.one_mul]; omega⟩
      have hunf_bm : ∀ a b : Word,
          SanthanamMA1LowerBound.unframeWord (NearMaxCircuitAndLinearBounds.bmPairWord a b) =
            some (a, b) := fun a b => by
        have heq : NearMaxCircuitAndLinearBounds.bmPairWord a b =
            SanthanamMA1LowerBound.frameWord a ++ b := by
          simp [NearMaxCircuitAndLinearBounds.bmPairWord, SanthanamMA1LowerBound.frameWord,
            OracleCircuit.unary, SATCertificate.unary, List.append_assoc]
        rw [heq, SanthanamMA1LowerBound.unframeWord_frameWord]
      constructor
      · intro hlang
        let T := NearMaxCircuitAndLinearBounds.firstHardB2Table x.length G
        have ⟨hTlen, hTnot, hTmin⟩ := (hchar T).mp rfl
        have hlook : OracleCircuit.lookup T (ConstructiveKarpLipton.wordIndex x.length x) = true := by
          simpa [b2NearMaxHardLang, hn2, ConstructiveKarpLipton.evalTable, T, G] using hlang
        let gW := List.replicate G false
        let w1 := NearMaxCircuitAndLinearBounds.bmPairWord gW T
        have hw1b : w1.length ≤ 4 * 2 ^ (1 * x.length) := by
          have hG2 : G ≤ 2 ^ x.length := Nat.div_le_self _ _
          have h1 : 1 ≤ 2 ^ x.length := Nat.one_le_pow _ _ (by decide)
          simp [w1, bmPairWord_length, gW, hTlen]; omega
        have hdg := (hdiv_uniq G).mpr rfl
        refine ⟨w1, hw1b, fun w2 hw2 => ?_⟩
        cases w2 with
        | nil =>
            refine ⟨[], by simp, ?_⟩
            rw [hp x w1 [] [] hw1b hw2 (by simp), valB2HardSigma3_eval, hunf_bm]
            simp [gW, hn2, hdg.1, hdg.2, hTlen, hlook, valNonNilBool, boolToVal]
        | cons tag body =>
            cases tag with
            | false =>
                refine ⟨[], by simp, ?_⟩
                rw [hp x w1 (false :: body) [] hw1b hw2 (by simp), valB2HardSigma3_eval, hunf_bm]
                have hnf : (match decodeB2Circuit x.length G body with
                    | none => false
                    | some C => decide ((ConstructiveKarpLipton.wordsOfLen x.length).map C.eval = T)) = false := by
                  cases hd : decodeB2Circuit x.length G body with
                  | none => rfl
                  | some C =>
                      simp only [decide_eq_false_iff_not]
                      intro htab
                      exact hTnot ((hcov_iff T).mpr ⟨body, by
                        have hlen_b : body.length = 2 + x.length + G * (4 + 2 * x.length) := by
                          dsimp only [decodeB2Circuit] at hd
                          by_cases h : body.length = 2 + x.length + G * (4 + 2 * x.length)
                          · exact h
                          · simp only [h, ↓reduceIte, reduceCtorEq] at hd
                        rw [hlen_b]; exact b2_code_len_le hn2, C, hd, htab⟩)
                simp [gW, hn2, hdg.1, hdg.2, hTlen, hlook, hnf, valNonNilBool, boolToVal]
            | true =>
                by_cases hprev : body.length = 2 ^ x.length ∧
                    ConstructiveKarpLipton.wordIndex (2 ^ x.length) body <
                      ConstructiveKarpLipton.wordIndex (2 ^ x.length) T
                · obtain ⟨code, hclen, C, hdec, htab⟩ := (hcov_iff body).mp (hTmin body hprev.1 hprev.2)
                  refine ⟨code, by simpa only [Nat.one_mul] using hclen, ?_⟩
                  rw [hp x w1 (true :: body) code hw1b hw2 (by simpa only [Nat.one_mul] using hclen),
                    valB2HardSigma3_eval, hunf_bm]
                  simp [gW, hn2, hdg.1, hdg.2, hTlen, hlook, hprev.1, hprev.2, hdec, htab,
                    valNonNilBool, boolToVal]
                · refine ⟨[], by simp, ?_⟩
                  rw [hp x w1 (true :: body) [] hw1b hw2 (by simp), valB2HardSigma3_eval, hunf_bm]
                  by_cases hbl : body.length = 2 ^ x.length
                  · have hnl : ¬ (ConstructiveKarpLipton.wordIndex (2 ^ x.length) body <
                        ConstructiveKarpLipton.wordIndex (2 ^ x.length) T) := fun h => hprev ⟨hbl, h⟩
                    simp [gW, hn2, hdg.1, hdg.2, hTlen, hlook, hbl, hnl, valNonNilBool, boolToVal]
                  · simp [gW, hn2, hdg.1, hdg.2, hTlen, hlook, hbl, valNonNilBool, boolToVal]
      · rintro ⟨w1, hw1, hall⟩
        obtain ⟨w3_0, hw3_0, hev0⟩ := hall [] (by simp)
        rw [hp x w1 [] w3_0 hw1 (by simp) hw3_0, valB2HardSigma3_eval] at hev0
        cases hu12 : SanthanamMA1LowerBound.unframeWord w1 with
        | none => rw [hu12] at hev0; simp [valNonNilBool] at hev0
        | some p12 =>
            rcases p12 with ⟨gW, T⟩
            rw [hu12] at hev0
            have hok0 : gW.length = G ∧ T.length = 2 ^ x.length ∧
                OracleCircuit.lookup T (ConstructiveKarpLipton.wordIndex x.length x) = true := by
              cases hb : (decide (2 ≤ x.length) &&
                  (decide (gW.length * (8 * x.length) ≤ 2 ^ x.length) &&
                    decide (2 ^ x.length < (gW.length + 1) * (8 * x.length))) &&
                  (decide (T.length = 2 ^ x.length) &&
                    OracleCircuit.lookup T (ConstructiveKarpLipton.wordIndex x.length x))) with
              | false => simp [hb, valNonNilBool, boolToVal] at hev0
              | true =>
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
                  exact ⟨(hdiv_uniq gW.length).mp ⟨hb.1.2.1, hb.1.2.2⟩, hb.2.1, hb.2.2⟩
            have hTnot : T ∉ NearMaxCircuitAndLinearBounds.coveredB2Tables x.length G := by
              intro hcov
              obtain ⟨code, hclen, C, hdec, htab⟩ := (hcov_iff T).mp hcov
              have h2b : (false :: code).length ≤ 5 * 2 ^ (1 * x.length) := by
                have := Nat.one_le_pow x.length 2 (by decide); simp; omega
              obtain ⟨w3, hw3, hev⟩ := hall (false :: code) h2b
              rw [hp x w1 (false :: code) w3 hw1 h2b hw3, valB2HardSigma3_eval, hu12] at hev
              simp [hok0.1, hok0.2.1, hdec, htab, valNonNilBool, boolToVal] at hev
            have hTmin : ∀ T' : Word, T'.length = 2 ^ x.length →
                ConstructiveKarpLipton.wordIndex (2 ^ x.length) T' <
                  ConstructiveKarpLipton.wordIndex (2 ^ x.length) T →
                T' ∈ NearMaxCircuitAndLinearBounds.coveredB2Tables x.length G := by
              intro T' hT'l hlt
              have h2b : (true :: T').length ≤ 5 * 2 ^ (1 * x.length) := by
                have := Nat.one_le_pow x.length 2 (by decide)
                simp only [List.length_cons, hT'l, Nat.one_mul]; omega
              obtain ⟨w3, hw3, hev⟩ := hall (true :: T') h2b
              rw [hp x w1 (true :: T') w3 hw1 h2b hw3, valB2HardSigma3_eval, hu12] at hev
              simp only [hok0.1, hok0.2.1, hT'l, hlt, ↓reduceIte] at hev
              cases hd : decodeB2Circuit x.length G w3 with
              | none => simp [hd, valNonNilBool, boolToVal] at hev
              | some C =>
                  rw [hd] at hev
                  have htab : (ConstructiveKarpLipton.wordsOfLen x.length).map C.eval = T' := by
                    by_contra hne; simp [hne, valNonNilBool, boolToVal] at hev
                  exact (hcov_iff T').mpr ⟨w3, by simpa only [Nat.one_mul] using hw3, C, hd, htab⟩
            have hTeq : T = NearMaxCircuitAndLinearBounds.firstHardB2Table x.length G :=
              (hchar T).mpr ⟨hok0.2.1, hTnot, hTmin⟩
            simp only [b2NearMaxHardLang, hn2, ↓reduceIte, ConstructiveKarpLipton.evalTable]
            rw [← hTeq]; exact hok0.2.2
    · constructor
      · intro h; simp [b2NearMaxHardLang, hn2] at h
      · rintro ⟨w1, hw1, hall⟩
        obtain ⟨w3, hw3, hev⟩ := hall [] (by simp)
        rw [hp x w1 [] w3 hw1 (by simp) hw3, valB2HardSigma3_eval] at hev
        cases hu12 : SanthanamMA1LowerBound.unframeWord w1 with
        | none => rw [hu12] at hev; simp [valNonNilBool] at hev
        | some p12 =>
            rcases p12 with ⟨gW, T⟩
            rw [hu12] at hev
            simp [hn2, valNonNilBool, boolToVal] at hev
  · intro n hn
    dsimp only [NearMaxCircuitAndLinearBounds.NearMaxB2HardAt]
    have hsh := NearMaxCircuitAndLinearBounds.b2_shannon_near_max_slice hn (Nat.le_refl _)
    rintro ⟨C, hsz, hwf, hvc, hev⟩
    exact hsh ⟨C, hsz, hwf, hvc, fun z hz => by
      rw [hev z hz]; simp [b2NearMaxHardLang, hz, hn]⟩

/-! ### 1D. Two-Quantifier `Σ₂^E` Collapse of `diagonalHardLang` Under `InPPoly tvQBF` -/

/-- `ValPolyComp` verifier for `diagonalHardLang ∈ InBM_Sigma2Exp` under `InPPoly tvQBF` on
`bmPairWord x (bmPairWord (bmPairWord sU u) r)`. -/
def valDiagHardSigma2 (w : Val) : Val :=
  match valUnframeWord w with
  | .nil => .nil
  | .cons _ p1 =>
      let x := valFst p1; let r1 := valSnd p1
      match valUnframeWord r1 with
      | .nil => .nil
      | .cons _ p2 =>
          let w1 := valFst p2; let r := valSnd p2
          match valUnframeWord w1 with
          | .nil => .nil
          | .cons _ p12 =>
              let sW := valFst p12; let u := valSnd p12
              let sU := valReplicateBy sW .nil
              let okS := valNatEq (.cons (valListLen sU) (valNatPred (valTwoPowU x)))
              match okS with
              | .nil => .nil
              | .cons _ _ =>
                  let q := valKannanRootQuery (.cons sU x)
                  let mr := valNatMul (.cons (natToVal 20) (valNatPowConst 3 (valNatSucc (valListLen q))))
                  match valNatEq (.cons (valListLen r) mr) with
                  | .nil => valTrue
                  | .cons _ _ =>
                      match valParseCircuit u with
                      | .nil => .nil
                      | .cons _ c => valAnd (.cons (valEvalPure c q) (valShamirSelfCheck q c r))

/-- `valDiagHardSigma2` is `ValPolyComp`. -/
theorem vp_valDiagHardSigma2 : ValPolyComp valDiagHardSigma2 := by
  have hu1 := vp_valUnframeWord
  have hx := vp_fstOf (vp_sndOf hu1); have hr1 := vp_sndOf (vp_sndOf hu1)
  have hu2 := vp_comp vp_valUnframeWord hr1
  have hw1 := vp_fstOf (vp_sndOf hu2); have hr := vp_sndOf (vp_sndOf hu2)
  have hu12 := vp_comp vp_valUnframeWord hw1
  have hsW := vp_fstOf (vp_sndOf hu12); have hu := vp_sndOf (vp_sndOf hu12)
  have hsU := vp_map2 vp_valReplicateBy hsW (vp_const .nil)
  have hokS := vp_map2 vp_valNatEq (vp_comp vp_valListLen hsU)
    (vp_comp vp_valNatPred (vp_comp vp_valTwoPowU hx))
  have hq := vp_comp vp_valKannanRootQuery (vp_pair hsU hx)
  have hmr := vp_map2 vp_valNatMul (vp_const (natToVal 20))
    (vp_comp (vp_valNatPowConst 3) (vp_comp vp_valNatSucc (vp_comp vp_valListLen hq)))
  have hpc := vp_comp vp_valParseCircuit hu
  have hc := vp_sndOf hpc
  have hchk := vp_ite hpc (vp_map2 vp_valAnd (vp_map2 vp_valEvalPure hc hq)
    (vp_map3 vp_valShamirSelfCheck hq hc hr)) (vp_const .nil)
  have hbody := vp_ite (vp_map2 vp_valNatEq (vp_comp vp_valListLen hr) hmr) hchk (vp_const valTrue)
  have hres := vp_ite hu1 (vp_ite hu2 (vp_ite hu12 (vp_ite hokS hbody (vp_const .nil))
    (vp_const .nil)) (vp_const .nil)) (vp_const .nil)
  exact valPolyComp_congr (fun w => by
    dsimp only [valDiagHardSigma2, valFst, valSnd]
    cases valUnframeWord w with
    | nil => rfl
    | cons _ p1 =>
        cases p1 with
        | nil => rfl
        | cons x r1 =>
            dsimp only [valFst, valSnd]
            cases valUnframeWord r1 with
            | nil => rfl
            | cons _ p2 =>
                cases p2 with
                | nil => rfl
                | cons w1 r =>
                    dsimp only [valFst, valSnd]
                    cases valUnframeWord w1 with
                    | nil => rfl
                    | cons _ p12 =>
                        cases p12 with
                        | nil => rfl
                        | cons sW u =>
                            dsimp only [valFst, valSnd]
                            cases valNatEq (.cons (valListLen (valReplicateBy sW .nil))
                                (valNatPred (valTwoPowU x))) with
                            | nil => rfl
                            | cons _ _ =>
                                cases valNatEq (.cons (valListLen r) _) with
                                | nil => rfl
                                | cons _ _ => cases valParseCircuit u <;> rfl) hres

/-- **Conditional `Σ₂^E` Membership of `diagonalHardLang` under `InPPoly tvQBF`:**
Because `SanthanamMA1LowerBound.tvQBF_instanceCheckable` has perfect completeness (`100%` of
random coins accept on YES instances) and `< 1/3` soundness on NO instances, `InPPoly tvQBF`
collapses `diagonalHardLang` from `InBM_Sigma3Exp` into two-quantifier clocked `InBM_Sigma2Exp`. -/
theorem diagonalHardLang_inBM_sigma2Exp_of_inPPoly
    (hp : ConstructiveKarpLipton.InPPoly SanthanamMA1LowerBound.tvQBF) :
    InBM_Sigma2Exp ConstructiveKarpLipton.diagonalHardLang := by
  obtain ⟨c_t, k_t, hC⟩ := hp
  let Cq := 12 * 10 ^ 17 + 1
  let c1 := 2 + 2 + c_t * Cq ^ k_t
  let k1 := max (10 * k_t) 1
  let c2 := 20 * Cq ^ 3
  let k2 := 30
  obtain ⟨p, ct, kt, hbm⟩ := valPolyComp_to_expBM_pair2 vp_valDiagHardSigma2 c1 k1 c2 k2
  refine ⟨p, c1, k1, c2, k2, ct, kt, fun x => ?_⟩
  let S := 2 ^ x.length - 1
  let q := NearMaxCircuitAndLinearBounds.kannanNearMaxQuery x
  have hq_len : q.length + 1 ≤ Cq * 2 ^ (10 * x.length) := by
    have hql := NearMaxCircuitAndLinearBounds.kannanNearMaxQuery_length_le x
    have h1 : 1 ≤ 2 ^ (10 * x.length) := Nat.one_le_pow _ _ (by decide)
    calc q.length + 1
        ≤ 12 * 10 ^ 17 * 2 ^ (10 * x.length) + 1 := Nat.add_le_add_right hql 1
      _ ≤ 12 * 10 ^ 17 * 2 ^ (10 * x.length) + 1 * 2 ^ (10 * x.length) := by omega
      _ = Cq * 2 ^ (10 * x.length) := by rw [← Nat.add_mul]
  have hmr_bound : 20 * (q.length + 1) ^ 3 ≤ c2 * 2 ^ (k2 * x.length) := by
    calc 20 * (q.length + 1) ^ 3
        ≤ 20 * (Cq * 2 ^ (10 * x.length)) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq_len 3)
      _ = 20 * Cq ^ 3 * (2 ^ (10 * x.length)) ^ 3 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
      _ = c2 * 2 ^ (k2 * x.length) := by rw [← Nat.pow_mul, show 10 * x.length * 3 = k2 * x.length by omega]
  have hkr_eq : valKannanRootQuery (.cons (unaryVal S) (wordToVal x)) = wordToVal q :=
    valKannanRootQuery_eq S x
  rw [← NearMaxCircuitAndLinearBounds.tvQBF_kannanNearMaxQuery_eq x]
  constructor
  · intro htv
    obtain ⟨C, hClen, hCwf, hCvc, hCev⟩ := hC q.length
    let sW := List.replicate S false
    let u := OracleCircuit.encode C
    let w1 := NearMaxCircuitAndLinearBounds.bmPairWord sW u
    have hu_len : u.length ≤ c_t * Cq ^ k_t * 2 ^ (k1 * x.length) := by
      calc u.length ≤ c_t * (q.length + 1) ^ k_t := hClen
        _ ≤ c_t * (Cq * 2 ^ (10 * x.length)) ^ k_t :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq_len _)
        _ = c_t * Cq ^ k_t * 2 ^ (10 * k_t * x.length) := by
            rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc,
              show 10 * x.length * k_t = 10 * k_t * x.length by ring]
        _ ≤ c_t * Cq ^ k_t * 2 ^ (k1 * x.length) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
              (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)))
    have hw1_len : w1.length ≤ c1 * 2 ^ (k1 * x.length) := by
      have h1 : 1 ≤ 2 ^ (k1 * x.length) := Nat.one_le_pow _ _ (by decide)
      have hS_le : S ≤ 2 ^ (k1 * x.length) :=
        le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) (by
          have : 1 ≤ k1 := Nat.le_max_right _ _
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right x.length this))
      simp only [w1, bmPairWord_length, sW, List.length_replicate]
      dsimp only [c1]; rw [Nat.add_mul, Nat.add_mul]; omega
    refine ⟨w1, hw1_len, fun r hr => ?_⟩
    rw [hbm x w1 r hw1_len hr]
    dsimp only [valDiagHardSigma2, w1]
    rw [bmPairWord_unframe]; dsimp only [valFst, valSnd]
    rw [bmPairWord_unframe]; dsimp only [valFst, valSnd]
    rw [bmPairWord_unframe]; dsimp only [valFst, valSnd]
    rw [valReplicateBy_nil, valSpineLen_wordToVal, List.length_replicate,
      valListLen_eq, valSpineLen_unaryVal, valTwoPowU_eq, valSpineLen_wordToVal,
      valNatPred_nat, valNatEq_nat]
    simp only [show S = 2 ^ x.length - 1 from rfl, decide_true, boolToVal]
    rw [show valKannanRootQuery (.cons (unaryVal (2 ^ x.length - 1)) (wordToVal x)) = wordToVal q from hkr_eq,
      valListLen_eq, valSpineLen_wordToVal, valListLen_eq, valSpineLen_wordToVal,
      valNatSucc_nat, valNatPowConst_nat, valNatMul_nat, valNatEq_nat]
    by_cases hrl : r.length = 20 * (q.length + 1) ^ 3
    · simp only [hrl, decide_true, boolToVal]
      rw [valParseCircuit_word, OracleCircuit.parse_encode C hCwf]
      dsimp only [optToVal]
      rw [valEvalPure_circuit, valShamirSelfCheck_eq, valAnd_bool]
      have hcomp := (SanthanamMA1LowerBound.tvQBF_instanceCheckable q).1 htv C hCwf hCvc hCev r
        ((ConstructiveKarpLipton.mem_wordsOfLen_iff _ r).mpr hrl)
      have hpe : ConstructiveKarpLipton.evalPure C q = true := (hCev q rfl).trans htv
      simp [hpe, hcomp, valNonNilBool, boolToVal]
    · simp [hrl, valTrue, valNonNilBool, boolToVal]
  · rintro ⟨w1, hw1, hall⟩
    by_contra htv_ne
    have htv_f : SanthanamMA1LowerBound.tvQBF q = false := Bool.eq_false_iff.mpr htv_ne
    cases hu12 : SanthanamMA1LowerBound.unframeWord w1 with
    | none =>
        have hev := hall [] (by simp)
        rw [hbm x w1 [] hw1 (by simp)] at hev
        dsimp only [valDiagHardSigma2] at hev
        rw [bmPairWord_unframe] at hev; dsimp only [valFst, valSnd] at hev
        rw [bmPairWord_unframe] at hev; dsimp only [valFst, valSnd] at hev
        rw [valUnframeWord_word, hu12] at hev; simp [optToVal, valNonNilBool] at hev
    | some p12 =>
        rcases p12 with ⟨sW, u⟩
        have hw1_eq : valUnframeWord (wordToVal w1) = .cons .nil (.cons (wordToVal sW) (wordToVal u)) := by
          rw [valUnframeWord_word, hu12]; rfl
        have hsW_eq : sW.length = S := by
          have hev := hall [] (by simp)
          rw [hbm x w1 [] hw1 (by simp)] at hev
          dsimp only [valDiagHardSigma2] at hev
          rw [bmPairWord_unframe] at hev; dsimp only [valFst, valSnd] at hev
          rw [bmPairWord_unframe] at hev; dsimp only [valFst, valSnd] at hev
          rw [hw1_eq] at hev; dsimp only [valFst, valSnd] at hev
          rw [valReplicateBy_nil, valSpineLen_wordToVal, valListLen_eq, valSpineLen_unaryVal,
            valTwoPowU_eq, valSpineLen_wordToVal, valNatPred_nat, valNatEq_nat] at hev
          by_contra hne; simp [S, hne, boolToVal, valNonNilBool] at hev
        cases hpu : OracleCircuit.parse u with
        | none =>
            let r0 := List.replicate (20 * (q.length + 1) ^ 3) false
            have hr0b : r0.length ≤ c2 * 2 ^ (k2 * x.length) := by simpa [r0] using hmr_bound
            have hev := hall r0 hr0b
            rw [hbm x w1 r0 hw1 hr0b] at hev
            dsimp only [valDiagHardSigma2] at hev
            rw [bmPairWord_unframe] at hev; dsimp only [valFst, valSnd] at hev
            rw [bmPairWord_unframe] at hev; dsimp only [valFst, valSnd] at hev
            rw [hw1_eq] at hev; dsimp only [valFst, valSnd] at hev
            rw [valReplicateBy_nil, valSpineLen_wordToVal, hsW_eq, valListLen_eq,
              valSpineLen_unaryVal, valTwoPowU_eq, valSpineLen_wordToVal, valNatPred_nat,
              valNatEq_nat] at hev
            simp only [show S = 2 ^ x.length - 1 from rfl, decide_true, boolToVal] at hev
            rw [show valKannanRootQuery (.cons (unaryVal (2 ^ x.length - 1)) (wordToVal x)) = wordToVal q from hkr_eq,
              valListLen_eq, valSpineLen_wordToVal, valListLen_eq,
              valSpineLen_wordToVal, valNatSucc_nat, valNatPowConst_nat, valNatMul_nat,
              valNatEq_nat] at hev
            simp only [r0, List.length_replicate, decide_true, boolToVal] at hev
            rw [valParseCircuit_word, hpu] at hev; simp [optToVal, valNonNilBool] at hev
        | some C =>
            have hsound := (SanthanamMA1LowerBound.tvQBF_instanceCheckable q).2 htv_f C
            have hex_bad : ∃ r ∈ ConstructiveKarpLipton.wordsOfLen (20 * (q.length + 1) ^ 3),
                SanthanamMA1LowerBound.shamirSelfCheck q C r = false := by
              by_contra hno
              have hall_ok : ∀ r ∈ ConstructiveKarpLipton.wordsOfLen (20 * (q.length + 1) ^ 3),
                  SanthanamMA1LowerBound.shamirSelfCheck q C r = true := fun r hr => by
                cases h : SanthanamMA1LowerBound.shamirSelfCheck q C r with
                | true => rfl
                | false => exact absurd ⟨r, hr, h⟩ hno
              rw [List.filter_eq_self.mpr hall_ok, ConstructiveKarpLipton.wordsOfLen_length] at hsound
              have hpos : 0 < 2 ^ (20 * (q.length + 1) ^ 3) := Nat.pow_pos (by decide)
              omega
            obtain ⟨r, hr_mem, hr_bad⟩ := hex_bad
            have hrl : r.length = 20 * (q.length + 1) ^ 3 :=
              (ConstructiveKarpLipton.mem_wordsOfLen_iff _ r).mp hr_mem
            have hrb : r.length ≤ c2 * 2 ^ (k2 * x.length) := by rw [hrl]; exact hmr_bound
            have hev := hall r hrb
            rw [hbm x w1 r hw1 hrb] at hev
            dsimp only [valDiagHardSigma2] at hev
            rw [bmPairWord_unframe] at hev; dsimp only [valFst, valSnd] at hev
            rw [bmPairWord_unframe] at hev; dsimp only [valFst, valSnd] at hev
            rw [hw1_eq] at hev; dsimp only [valFst, valSnd] at hev
            rw [valReplicateBy_nil, valSpineLen_wordToVal, hsW_eq, valListLen_eq,
              valSpineLen_unaryVal, valTwoPowU_eq, valSpineLen_wordToVal, valNatPred_nat,
              valNatEq_nat] at hev
            simp only [show S = 2 ^ x.length - 1 from rfl, decide_true, boolToVal] at hev
            rw [show valKannanRootQuery (.cons (unaryVal (2 ^ x.length - 1)) (wordToVal x)) = wordToVal q from hkr_eq,
              valListLen_eq, valSpineLen_wordToVal, valListLen_eq,
              valSpineLen_wordToVal, valNatSucc_nat, valNatPowConst_nat, valNatMul_nat,
              valNatEq_nat] at hev
            simp only [hrl, decide_true, boolToVal] at hev
            rw [valParseCircuit_word, hpu] at hev
            dsimp only [optToVal] at hev
            rw [valEvalPure_circuit, valShamirSelfCheck_eq, valAnd_bool] at hev
            simp [hr_bad, valNonNilBool, boolToVal] at hev

end ClockedExpHierarchy

/-! ## Section 2: Concrete `ZMod p` Multilinear Extension & Non-Tautological `PolyExpPRG` Reconstruction -/

section MultilinearPRG

/-- View a `2 ^ n`-bit truth table `T : Word` as a Boolean function `(Fin n → Bool) → Bool`. -/
def tableAsBoolFun (n : Nat) (T : Word) : (Fin n → Bool) → Bool :=
  fun b => ConstructiveKarpLipton.evalTable n T (List.ofFn b)

/-- Concrete multilinear extension of truth table `T` over `ZMod p` (`(Fin n → ZMod p) → ZMod p`). -/
def mleBoolTable (p n : Nat) (T : Word) : (Fin n → ZMod p) → ZMod p :=
  AlgebrizationBarrier.mleExt p (tableAsBoolFun n T)

/-- On every Boolean vector `b : Fin n → Bool`, `mleBoolTable p n T` agrees with `evalTable n T`. -/
theorem mleBoolTable_agrees_bool (p n : Nat) (T : Word) (b : Fin n → Bool) :
    mleBoolTable p n T (AlgebrizationBarrier.boolVec p b) =
      AlgebrizationBarrier.boolToZMod p (ConstructiveKarpLipton.evalTable n T (List.ofFn b)) :=
  AlgebrizationBarrier.mleExt_agrees_bool p (tableAsBoolFun n T) b

/-- `mleBoolTable p n T` is coordinate-wise multilinear over `ZMod p`. -/
theorem mleBoolTable_coordMultilinear (p n : Nat) (T : Word) :
    AlgebrizationBarrier.IsCoordMultilinear p (mleBoolTable p n T) :=
  (AlgebrizationBarrier.mleExt_multilinear p (tableAsBoolFun n T)).1

/-- Uniqueness of the multilinear truth-table extension over `ZMod p` (`2 ≤ p`): any coordinate-wise
multilinear function agreeing with `evalTable n T` on `{0, 1}^n` equals `mleBoolTable p n T`. -/
theorem mleBoolTable_unique {p : Nat} (hp : 2 ≤ p) (n : Nat) (T : Word)
    (f : (Fin n → ZMod p) → ZMod p)
    (hf : AlgebrizationBarrier.IsCoordMultilinear p f)
    (hbool : ∀ b : Fin n → Bool,
      f (AlgebrizationBarrier.boolVec p b) =
        AlgebrizationBarrier.boolToZMod p (ConstructiveKarpLipton.evalTable n T (List.ofFn b))) :
    ∀ x : Fin n → ZMod p, f x = mleBoolTable p n T x :=
  AlgebrizationBarrier.mleExt_unique hp (tableAsBoolFun n T) f hf hbool

/-- Multiply a univariate polynomial `P : UPoly p` by the affine factor `c₀ + c₁ * t`. -/
def uPolyMulAffine (p : Nat) (c₀ c₁ : ZMod p) (P : AlgebrizationBarrier.UPoly p) :
    AlgebrizationBarrier.UPoly p :=
  AlgebrizationBarrier.uPolyAdd p (P.map (fun a => c₀ * a)) (0 :: P.map (fun a => c₁ * a))

private theorem evalUPoly_map_mul (p : Nat) (c : ZMod p) :
    ∀ (P : AlgebrizationBarrier.UPoly p) (t : ZMod p),
      AlgebrizationBarrier.evalUPoly p (P.map (fun a => c * a)) t =
        c * AlgebrizationBarrier.evalUPoly p P t
  | [], _ => by simp [AlgebrizationBarrier.evalUPoly]
  | a :: as, t => by
      simp only [List.map_cons, AlgebrizationBarrier.evalUPoly, evalUPoly_map_mul p c as t]
      ring

private theorem evalUPoly_mulAffine (p : Nat) (c₀ c₁ : ZMod p)
    (P : AlgebrizationBarrier.UPoly p) (t : ZMod p) :
    AlgebrizationBarrier.evalUPoly p (uPolyMulAffine p c₀ c₁ P) t =
      (c₀ + c₁ * t) * AlgebrizationBarrier.evalUPoly p P t := by
  dsimp only [uPolyMulAffine]
  rw [AlgebrizationBarrier.evalUPoly_add]
  simp only [AlgebrizationBarrier.evalUPoly, evalUPoly_map_mul]
  ring

private theorem uPolyAdd_length_le_max (p : Nat) :
    ∀ (P Q : AlgebrizationBarrier.UPoly p),
      (AlgebrizationBarrier.uPolyAdd p P Q).length ≤ max P.length Q.length
  | [], Q => by simp [AlgebrizationBarrier.uPolyAdd]
  | a :: as, [] => by simp [AlgebrizationBarrier.uPolyAdd]
  | a :: as, b :: bs => by
      simp only [AlgebrizationBarrier.uPolyAdd, List.length_cons]
      have ih := uPolyAdd_length_le_max p as bs
      omega

private theorem uPolyMulAffine_length_le (p : Nat) (c₀ c₁ : ZMod p)
    (P : AlgebrizationBarrier.UPoly p) :
    (uPolyMulAffine p c₀ c₁ P).length ≤ P.length + 1 := by
  dsimp only [uPolyMulAffine]
  have h := uPolyAdd_length_le_max p (P.map (fun a => c₀ * a)) (0 :: P.map (fun a => c₁ * a))
  simp only [List.length_cons, List.length_map] at h
  omega

/-- Explicit univariate restriction of `AlgebrizationBarrier.mleExt p A` along the affine line
`t ↦ (fun i => a i + t * b i)`. -/
def mleLinePoly (p : Nat) :
    {n : Nat} → ((Fin n → Bool) → Bool) → (Fin n → ZMod p) → (Fin n → ZMod p) →
      AlgebrizationBarrier.UPoly p
  | 0, A, _, _ => [AlgebrizationBarrier.boolToZMod p (A Fin.elim0)]
  | _ + 1, A, a, b =>
      let P₀ := mleLinePoly p (fun b' => A (AlgebrizationBarrier.consVec false b'))
        (Fin.tail a) (Fin.tail b)
      let P₁ := mleLinePoly p (fun b' => A (AlgebrizationBarrier.consVec true b'))
        (Fin.tail a) (Fin.tail b)
      AlgebrizationBarrier.uPolyAdd p
        (uPolyMulAffine p (1 - a 0) (-b 0) P₀) (uPolyMulAffine p (a 0) (b 0) P₁)

private theorem mleLinePoly_eval (p : Nat) :
    ∀ {n : Nat} (A : (Fin n → Bool) → Bool) (a b : Fin n → ZMod p) (t : ZMod p),
      AlgebrizationBarrier.evalUPoly p (mleLinePoly p A a b) t =
        AlgebrizationBarrier.mleExt p A (fun i => a i + t * b i)
  | 0, A, a, b, t => by
      have h0 : (fun i : Fin 0 => a i + t * b i) = Fin.elim0 := funext fun i => Fin.elim0 i
      simp [mleLinePoly, AlgebrizationBarrier.evalUPoly, AlgebrizationBarrier.mleExt,
        AlgebrizationBarrier.allBoolVecs, AlgebrizationBarrier.lagrangeBasis,
        AlgebrizationBarrier.prodFin]
  | n + 1, A, a, b, t => by
      dsimp only [mleLinePoly]
      rw [AlgebrizationBarrier.evalUPoly_add, evalUPoly_mulAffine, evalUPoly_mulAffine,
        mleLinePoly_eval p _ (Fin.tail a) (Fin.tail b) t,
        mleLinePoly_eval p _ (Fin.tail a) (Fin.tail b) t,
        AlgebrizationBarrier.mleExt_split]
      have htail : Fin.tail (fun i : Fin (n + 1) => a i + t * b i) =
          (fun j : Fin n => Fin.tail a j + t * Fin.tail b j) := rfl
      rw [htail]; ring

private theorem mleLinePoly_length_le (p : Nat) :
    ∀ {n : Nat} (A : (Fin n → Bool) → Bool) (a b : Fin n → ZMod p),
      (mleLinePoly p A a b).length ≤ n + 1
  | 0, _, _, _ => by simp [mleLinePoly]
  | n + 1, A, a, b => by
      dsimp only [mleLinePoly]
      have h1 := uPolyAdd_length_le_max p
        (uPolyMulAffine p (1 - a 0) (-b 0)
          (mleLinePoly p (fun b' => A (AlgebrizationBarrier.consVec false b')) (Fin.tail a) (Fin.tail b)))
        (uPolyMulAffine p (a 0) (b 0)
          (mleLinePoly p (fun b' => A (AlgebrizationBarrier.consVec true b')) (Fin.tail a) (Fin.tail b)))
      have h2 := uPolyMulAffine_length_le p (1 - a 0) (-b 0)
        (mleLinePoly p (fun b' => A (AlgebrizationBarrier.consVec false b')) (Fin.tail a) (Fin.tail b))
      have h3 := uPolyMulAffine_length_le p (a 0) (b 0)
        (mleLinePoly p (fun b' => A (AlgebrizationBarrier.consVec true b')) (Fin.tail a) (Fin.tail b))
      have ih0 := mleLinePoly_length_le p
        (fun b' => A (AlgebrizationBarrier.consVec false b')) (Fin.tail a) (Fin.tail b)
      have ih1 := mleLinePoly_length_le p
        (fun b' => A (AlgebrizationBarrier.consVec true b')) (Fin.tail a) (Fin.tail b)
      omega

/-- Explicit univariate restriction of `mleBoolTable p n T` along any affine line `a + t * b`
over `ZMod p`, proving exact agreement and degree bound `uPolyDeg ≤ n`. -/
theorem mleBoolTable_line_poly (p n : Nat) (T : Word) (a b : Fin n → ZMod p) :
    let P := mleLinePoly p (tableAsBoolFun n T) a b
    AlgebrizationBarrier.uPolyDeg p P ≤ n ∧
      ∀ t : ZMod p,
        AlgebrizationBarrier.evalUPoly p P t = mleBoolTable p n T (fun i => a i + t * b i) := by
  refine ⟨?_, fun t => mleLinePoly_eval p (tableAsBoolFun n T) a b t⟩
  dsimp only [AlgebrizationBarrier.uPolyDeg]
  have htrim := AlgebrizationBarrier.uPolyTrim_length_le p (mleLinePoly p (tableAsBoolFun n T) a b)
  have hlen := mleLinePoly_length_le p (tableAsBoolFun n T) a b
  omega

private theorem polyTower_totalDeg_of_isZero {p : Nat} :
    ∀ {n : Nat} (P : AlgebrizationBarrier.PolyTower p n), P.isZero = true → P.totalDeg = 0
  | 0, _, _ => rfl
  | m + 1, Ps, hPs => by
      have hsub : ∀ (k : Nat) (L : List (AlgebrizationBarrier.PolyTower p m)),
          L.all AlgebrizationBarrier.PolyTower.isZero = true →
          AlgebrizationBarrier.PolyTower.listTotalDeg AlgebrizationBarrier.PolyTower.totalDeg k L = 0 := by
        intro k L; induction L generalizing k with
        | nil => intro _; rfl
        | cons X Xs ihL =>
            intro hall; simp only [List.all_cons, Bool.and_eq_true] at hall
            simp [AlgebrizationBarrier.PolyTower.listTotalDeg, hall.1, ihL _ hall.2]
      exact hsub 0 Ps hPs

private theorem polyTower_isZero_add {p : Nat} :
    ∀ {n : Nat} (X Y : AlgebrizationBarrier.PolyTower p n),
      X.isZero = true → Y.isZero = true →
      (AlgebrizationBarrier.PolyTower.add X Y).isZero = true
  | 0, X, Y, hX, hY => by
      simp only [AlgebrizationBarrier.PolyTower.isZero, decide_eq_true_eq] at hX hY ⊢
      change X + Y = 0; rw [hX, hY, add_zero]
  | m + 1, X, Y, hX, hY => by
      simp only [AlgebrizationBarrier.PolyTower.isZero, List.all_eq_true] at hX hY ⊢
      have hls : ∀ (L1 L2 : List (AlgebrizationBarrier.PolyTower p m)),
          (∀ u ∈ L1, u.isZero = true) → (∀ v ∈ L2, v.isZero = true) →
          ∀ w ∈ AlgebrizationBarrier.PolyTower.addList AlgebrizationBarrier.PolyTower.add L1 L2,
            w.isZero = true := by
        intro L1; induction L1 with
        | nil => intro L2 _ h2 w hw; exact h2 w hw
        | cons u L1 ih1 =>
            intro L2 h1 h2 w hw; cases L2 with
            | nil => exact h1 w hw
            | cons v L2 =>
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact polyTower_isZero_add u v (h1 u List.mem_cons_self) (h2 v List.mem_cons_self)
                · exact ih1 L2 (fun a ha => h1 a (List.mem_cons_of_mem _ ha))
                    (fun b hb => h2 b (List.mem_cons_of_mem _ hb)) w hw'
      exact hls X Y hX hY

private theorem polyTower_totalDeg_add_le {p : Nat} :
    ∀ {n : Nat} (P Q : AlgebrizationBarrier.PolyTower p n),
      (AlgebrizationBarrier.PolyTower.add P Q).totalDeg ≤ max P.totalDeg Q.totalDeg
  | 0, _, _ => by simp [AlgebrizationBarrier.PolyTower.totalDeg]
  | n + 1, Ps, Qs => by
      have hlist : ∀ (j : Nat) (As Bs : List (AlgebrizationBarrier.PolyTower p n)),
          AlgebrizationBarrier.PolyTower.listTotalDeg AlgebrizationBarrier.PolyTower.totalDeg j
              (AlgebrizationBarrier.PolyTower.addList AlgebrizationBarrier.PolyTower.add As Bs) ≤
            max (AlgebrizationBarrier.PolyTower.listTotalDeg AlgebrizationBarrier.PolyTower.totalDeg j As)
              (AlgebrizationBarrier.PolyTower.listTotalDeg AlgebrizationBarrier.PolyTower.totalDeg j Bs) := by
        intro j As; induction As generalizing j with
        | nil => intro Bs; simp [AlgebrizationBarrier.PolyTower.addList, AlgebrizationBarrier.PolyTower.listTotalDeg]
        | cons A As ih =>
            intro Bs; cases Bs with
            | nil => simp [AlgebrizationBarrier.PolyTower.addList, AlgebrizationBarrier.PolyTower.listTotalDeg]
            | cons B Bs =>
                simp only [AlgebrizationBarrier.PolyTower.addList,
                  AlgebrizationBarrier.PolyTower.listTotalDeg]
                have hrec := ih (j + 1) Bs
                have hhd := polyTower_totalDeg_add_le A B
                cases hab : (AlgebrizationBarrier.PolyTower.add A B).isZero <;>
                  cases ha : A.isZero <;>
                  cases hb : B.isZero <;>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                · omega
                · have hB0 := polyTower_totalDeg_of_isZero B hb; omega
                · have hA0 := polyTower_totalDeg_of_isZero A ha; omega
                · exact absurd (polyTower_isZero_add A B ha hb) (by simp [hab])
                · omega
                · omega
                · omega
                · omega
      exact hlist 0 Ps Qs

private theorem polyTower_totalDeg_neg {p : Nat} :
    ∀ {n : Nat} (P : AlgebrizationBarrier.PolyTower p n),
      (AlgebrizationBarrier.PolyTower.neg P).totalDeg = P.totalDeg
  | 0, _ => rfl
  | n + 1, Ps => by
      have hisz : ∀ {k : Nat} (X : AlgebrizationBarrier.PolyTower p k),
          (AlgebrizationBarrier.PolyTower.neg X).isZero = X.isZero := by
        intro k; induction k with
        | zero =>
            intro X
            simp only [AlgebrizationBarrier.PolyTower.neg, AlgebrizationBarrier.PolyTower.isZero]
            apply Bool.eq_iff_iff.mpr; simp
        | succ m ihm =>
            intro X
            simp only [AlgebrizationBarrier.PolyTower.neg, AlgebrizationBarrier.PolyTower.isZero]
            induction (X : List (AlgebrizationBarrier.PolyTower p m)) with
            | nil => rfl
            | cons a tl ihl => simp [ihm a, ihl]
      have hlist : ∀ (j : Nat) (As : List (AlgebrizationBarrier.PolyTower p n)),
          AlgebrizationBarrier.PolyTower.listTotalDeg AlgebrizationBarrier.PolyTower.totalDeg j
              (As.map AlgebrizationBarrier.PolyTower.neg) =
            AlgebrizationBarrier.PolyTower.listTotalDeg AlgebrizationBarrier.PolyTower.totalDeg j As := by
        intro j As; induction As generalizing j with
        | nil => rfl
        | cons A As ih =>
            simp only [List.map_cons, AlgebrizationBarrier.PolyTower.listTotalDeg,
              hisz A, polyTower_totalDeg_neg A, ih (j + 1)]
      exact hlist 0 Ps

private theorem mlePoly_totalDeg_le (p : Nat) :
    ∀ {n : Nat} (A : (Fin n → Bool) → Bool),
      (AlgebrizationBarrier.mlePoly p A).totalDeg ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, A => by
      dsimp only [AlgebrizationBarrier.mlePoly, AlgebrizationBarrier.PolyTower.totalDeg,
        AlgebrizationBarrier.PolyTower.listTotalDeg]
      have h0 := mlePoly_totalDeg_le p (fun b' => A (AlgebrizationBarrier.consVec false b'))
      have h1 := mlePoly_totalDeg_le p (fun b' => A (AlgebrizationBarrier.consVec true b'))
      have hsub : (AlgebrizationBarrier.PolyTower.sub
          (AlgebrizationBarrier.mlePoly p (fun b' => A (AlgebrizationBarrier.consVec true b')))
          (AlgebrizationBarrier.mlePoly p (fun b' => A (AlgebrizationBarrier.consVec false b')))).totalDeg ≤ n := by
        dsimp only [AlgebrizationBarrier.PolyTower.sub]
        have := polyTower_totalDeg_add_le
          (AlgebrizationBarrier.mlePoly p (fun b' => A (AlgebrizationBarrier.consVec true b')))
          (AlgebrizationBarrier.PolyTower.neg
            (AlgebrizationBarrier.mlePoly p (fun b' => A (AlgebrizationBarrier.consVec false b'))))
        rw [polyTower_totalDeg_neg] at this; omega
      split_ifs <;> omega

/-- **Schwartz–Zippel Zero-Density Bound for `mleBoolTable` over Prime Modulus `p`:**
If `T` is a nonzero `2 ^ n`-bit truth table (`∃ i < T.length, T[i] = true`) and `p` is prime,
then `mleBoolTable p n T` vanishes on at most `n * p ^ (n - 1)` points of `(ZMod p) ^ n`. -/
theorem mleBoolTable_zeroCount_le {p n : Nat} (hp : AlgebrizationBarrier.IsPrimeModulus p)
    {T : Word} (hTlen : T.length = 2 ^ n) (hTnz : ∃ i : Nat, ∃ hi : i < T.length, T[i]'hi = true) :
    AlgebrizationBarrier.fieldZeroCount p n (mleBoolTable p n T) ≤ n * p ^ (n - 1) := by
  obtain ⟨i, hi, hTi⟩ := hTnz
  let ws := ConstructiveKarpLipton.wordsOfLen n
  have hiw : i < ws.length := by
    rw [ConstructiveKarpLipton.wordsOfLen_length, ← hTlen]; exact hi
  let z := ws[i]'hiw
  have hzlen : z.length = n := (ConstructiveKarpLipton.mem_wordsOfLen_iff n z).mp (List.getElem_mem hiw)
  let b : Fin n → Bool := fun j => z[j.val]'(by omega)
  have hof : List.ofFn b = z := by
    refine List.ext_getElem (by simp [hzlen]) fun j hj1 hj2 => ?_
    simp [b]
  have hev_z : ConstructiveKarpLipton.evalTable n T z = true := by
    have hmap := ConstructiveKarpLipton.map_evalTable_eq_of_length hTlen
    let ms := ws.map (ConstructiveKarpLipton.evalTable n T)
    have hget : ms[i]'(by simpa [ms, ws, ConstructiveKarpLipton.wordsOfLen_length, ← hTlen] using hi) = T[i]'hi := by
      simp [ms, ws, hmap]
    rw [List.getElem_map] at hget
    exact hget.trans hTi
  have hne0 : (AlgebrizationBarrier.mlePoly p (tableAsBoolFun n T)).isZero = false := by
    cases hiz : (AlgebrizationBarrier.mlePoly p (tableAsBoolFun n T)).isZero with
    | false => rfl
    | true =>
        have hz0 := AlgebrizationBarrier.PolyTower.eval_eq_zero_of_isZero
          hiz (AlgebrizationBarrier.boolVec p b)
        rw [AlgebrizationBarrier.mlePoly_eval, AlgebrizationBarrier.mleExt_agrees_bool] at hz0
        dsimp only [tableAsBoolFun] at hz0
        rw [hof, hev_z] at hz0
        exact absurd hz0 (AlgebrizationBarrier.zmod_one_ne_zero hp.1)
  have hsz := AlgebrizationBarrier.schwartzZippel_count_le hp
    (AlgebrizationBarrier.mlePoly p (tableAsBoolFun n T)) hne0
  have heq_f : (AlgebrizationBarrier.mlePoly p (tableAsBoolFun n T)).eval = mleBoolTable p n T :=
    funext fun x => AlgebrizationBarrier.mlePoly_eval p (tableAsBoolFun n T) x
  rw [heq_f] at hsz
  exact le_trans hsz (Nat.mul_le_mul_right _ (mlePoly_totalDeg_le p (tableAsBoolFun n T)))

/-- **Non-Tautological PRG Reconstruction Interface:**
Packages an explicit truth table `hardTable` (`|hardTable| = 2 ^ n`), an explicit candidate
generator `prg : {0,1}^{seedLen} → {0,1}^{2^n}`, and a reconstruction reduction showing that if
every PRG output is covered by `NearMaxCircuitAndLinearBounds.b2TruthTableGen n G` (i.e., the
generator fails to solve `AVOID`), then `evalTable n hardTable` admits a `B_2` circuit of gate
count at most `G`.

Unlike the 1-field `AvoidBootstrapSpec` assumption, this structure separates the hard-table
witness from the reconstruction reduction; the hardness-to-PRG contrapositive
(`polyExpPRG_of_hard_table_and_reconstruction`) is proved unconditionally below. -/
structure AvoidDistinguisherReconstruction (n G : Nat) where
  hardTable : Word
  hardTable_len : hardTable.length = 2 ^ n
  seedLen : Nat
  prg : Word → Word
  prg_len : ∀ r : Word, r.length = seedLen → (prg r).length = 2 ^ n
  reconstruct :
    (∀ r : Word, r.length = seedLen →
      ∃ s : Word, s.length = 2 ^ n - 1 ∧
        NearMaxCircuitAndLinearBounds.b2TruthTableGen n G s = prg r) →
    NearMaxCircuitAndLinearBounds.HasB2Size (ConstructiveKarpLipton.evalTable n hardTable) n G

/-- **Contrapositive Hardness-to-PRG Theorem (`0` extra hypotheses):**
Given any `R : AvoidDistinguisherReconstruction n G` whose underlying truth table `R.hardTable`
defeats all `B_2` circuits of gate count `G`, `R.prg` is a genuine
`NearMaxCircuitAndLinearBounds.PolyExpPRG n G` fooling `b2TruthTableGen n G`. -/
noncomputable def polyExpPRG_of_hard_table_and_reconstruction {n G : Nat}
    (R : AvoidDistinguisherReconstruction n G)
    (hHard : ¬ NearMaxCircuitAndLinearBounds.HasB2Size
      (ConstructiveKarpLipton.evalTable n R.hardTable) n G) :
    NearMaxCircuitAndLinearBounds.PolyExpPRG n G where
  seedLen := R.seedLen
  prg := R.prg
  prg_len := R.prg_len
  fools_avoid := fun _ => by
    by_contra hno
    apply hHard
    apply R.reconstruct
    intro r hr
    by_contra hnone
    exact hno ⟨r, hr, fun s hs hgen => hnone ⟨s, hs, hgen⟩⟩

/-- **Composition with `prg_derandomizes_avoid_to_expPrMA`:**
Whenever `R : AvoidDistinguisherReconstruction n G` (`n ≥ 2`, `G ≤ 2^n / (8*n)`) is backed by a
`B_2`-hard truth table `R.hardTable`, there exists an explicit PRG seed `r` of length `R.seedLen`
whose output `R.prg r` computes a `B_2`-hard truth table defeating all `G`-gate circuits. -/
theorem near_max_b2_of_hard_table_and_reconstruction {n G : Nat}
    (hn : 2 ≤ n) (hG : G ≤ 2 ^ n / (8 * n))
    (R : AvoidDistinguisherReconstruction n G)
    (hHard : ¬ NearMaxCircuitAndLinearBounds.HasB2Size
      (ConstructiveKarpLipton.evalTable n R.hardTable) n G) :
    ∃ r : Word, r.length = R.seedLen ∧
      ¬ NearMaxCircuitAndLinearBounds.HasB2Size (ConstructiveKarpLipton.evalTable n (R.prg r)) n G :=
  NearMaxCircuitAndLinearBounds.prg_derandomizes_avoid_to_expPrMA hn hG
    (polyExpPRG_of_hard_table_and_reconstruction R hHard)

/-- **Instantiation on `firstHardB2Table n G`:**
Discharges `hHard` unconditionally via `NearMaxCircuitAndLinearBounds.b2_shannon_near_max_slice`
whenever `R.hardTable = firstHardB2Table n G`. -/
theorem near_max_b2_of_firstHard_and_reconstruction {n G : Nat}
    (hn : 2 ≤ n) (hG : G ≤ 2 ^ n / (8 * n))
    (R : AvoidDistinguisherReconstruction n G)
    (hTbl : R.hardTable = NearMaxCircuitAndLinearBounds.firstHardB2Table n G) :
    ∃ r : Word, r.length = R.seedLen ∧
      ¬ NearMaxCircuitAndLinearBounds.HasB2Size (ConstructiveKarpLipton.evalTable n (R.prg r)) n G :=
  near_max_b2_of_hard_table_and_reconstruction hn hG R
    (hTbl ▸ NearMaxCircuitAndLinearBounds.b2_shannon_near_max_slice hn hG)

end MultilinearPRG

/-! ## Section 3: Unified Synthesis -/

/-- **Unified Synthesis of Uniform `E^{prMA}`, `MA / 1`, `Σ₃^E`, `Σ₂^E`, and Multilinear PRG Bounds:**
Combines all major machine-grounded lower bounds across `UniformEPrMANearMaxSynth` and
`UniformEPrMANearMaxBounds` with zero unproved compilation hypotheses:
1. Unconditional discharge of `NearMaxCircuitAndLinearBounds.KannanShamirBMRealizable`.
2. Unconditional easy-PSPACE `InBM_ExpPrMA` near-maximum `2^n / (c * n)` lower bound.
3. Unconditional clocked `InBM_MA_Advice1` and `InBM_ExpPrMA_Advice1` superpolynomial lower bounds.
4. Unconditional clocked `InBM_Sigma3Exp` near-maximum `OracleCircuit` (`2^n / (c * n)`) and
   full-basis `B_2` (`2^n / (8 * n)`) lower bounds.
5. Conditional `InBM_Sigma2Exp` collapse of `diagonalHardLang` under `InPPoly tvQBF`. -/
theorem uniform_eprma_and_exp_hierarchy_synthesis :
    NearMaxCircuitAndLinearBounds.KannanShamirBMRealizable ∧
    (ConstructiveKarpLipton.InPPoly SanthanamMA1LowerBound.tvQBF →
      NearMaxCircuitAndLinearBounds.InBM_ExpPrMA ConstructiveKarpLipton.diagonalHardLang ∧
      InBM_Sigma2Exp ConstructiveKarpLipton.diagonalHardLang ∧
      ∀ c n : Nat, 1 ≤ c → 2 ≤ n →
        NearMaxCircuitAndLinearBounds.NearMaxHardAt ConstructiveKarpLipton.diagonalHardLang c n) ∧
    (∀ k : Nat, ∃ L : Word → Bool,
      NearMaxCircuitAndLinearBounds.InBM_MA_Advice1 L ∧
      NearMaxCircuitAndLinearBounds.InBM_ExpPrMA_Advice1 L ∧
      ¬ SanthanamMA1LowerBound.InFixedPolySize L k) ∧
    (InBM_Sigma3Exp ConstructiveKarpLipton.diagonalHardLang ∧
      ∀ c n : Nat, 1 ≤ c → 2 ≤ n →
        NearMaxCircuitAndLinearBounds.NearMaxHardAt ConstructiveKarpLipton.diagonalHardLang c n) ∧
    (InBM_Sigma3Exp b2NearMaxHardLang ∧
      ∀ n : Nat, 2 ≤ n → NearMaxCircuitAndLinearBounds.NearMaxB2HardAt b2NearMaxHardLang 8 n) := by
  refine ⟨kannanShamirBMRealizable_holds, fun hp => ?_, fun k => ?_,
    diagonalHardLang_inBM_sigma3Exp_near_max, b2NearMaxHardLang_inBM_sigma3Exp_near_max⟩
  · obtain ⟨hExp, hHard⟩ := easy_pspace_e_prma_near_max_lower_bound_unconditional hp
    exact ⟨hExp, diagonalHardLang_inBM_sigma2Exp_of_inPPoly hp, hHard⟩
  · obtain ⟨L, hMA, hHard⟩ := santhanam_inBM_ma_advice1_lower_bound k
    exact ⟨L, hMA, NearMaxCircuitAndLinearBounds.inBM_MA_Advice1_implies_inBM_ExpPrMA_Advice1 hMA, hHard⟩

end PNP.UniformEPrMANearMaxBounds
