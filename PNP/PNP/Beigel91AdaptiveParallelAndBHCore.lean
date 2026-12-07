/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Beigel91QueryTreeAndCensusCore

/-!
# Beigel (1991): Exact Adaptive–Parallel Bounded-Query Equivalence, Mind Changes, and BH Collapse

This module proves the central structural theorems of Richard Beigel, *"Bounded Queries to SAT
and the Boolean Hierarchy"*, *Theoretical Computer Science* **84**(2):199–223 (1991),
`doi:10.1016/0304-3975(91)90160-4`, building on the clocked oracle model and Boolean-cube
chain-alternation theory of `PNP.Beigel91QueryTreeAndCensusCore`.

## Main Results

1. **`NP^A` Membership of the Chain-Alternation Oracle (`altQueryLang_inNP`, Section 1).**
   For any `ParallelQueryMachine` `M` and `O ∈ NP^A`, the monotone threshold predicate
   `altQueryLang M O (x, r) := (r ≤ maxChainAlt (evalOnVec M x) (trueVecOf M O x))` belongs
   to `NP^A`, verified by an explicit polynomial-time `OracleProg` checking a strictly
   increasing `r`-flip chain `0^m = u_0 < u_1 < … < u_r` together with `NP^A` witnesses for
   all `true` coordinates of `u_r`.
2. **Parallel-to-Adaptive Reduction via `k`-Step Binary Search (Section 2).**
   Using `maxChainAlt_parity_eq_eval` and `msbSearch_recovers_exact`, any parallel query
   machine making `< 2 ^ k(|x|)` queries to `NP^A` is simulated by `k(|x|)` adaptive queries
   to `altQueryLang M O`, establishing both
   `beigel91_parallel_2pow_sub1_subset_adaptive_k` (`P^{NP^A_{||}[2^k - 1]} ⊆ P^{NP^A[k]}`)
   and `beigel91_poly_parallel_subset_log_adaptive` (`P^{NP^A_{||}} ⊆ P^{NP^A[O(log n)]}`).
3. **Adaptive-to-Parallel Reduction via Binary Query-Tree Expansion (Section 3).**
   Expanding a depth-`k(|x|)` adaptive query tree along heap-indexed prefixes `heapPrefix idx`
   (`idx < 2 ^ k(|x|) - 1`) establishes `beigel91_adaptive_k_subset_parallel_2pow_sub1`
   (`P^{NP^A[k]} ⊆ P^{NP^A_{||}[2^k - 1]}`) and `beigel91_log_adaptive_subset_poly_parallel`
   (`P^{NP^A[O(log n)]} ⊆ P^{NP^A_{||}}`), yielding the exact bijections
   `beigel91_adaptive_iff_parallel_all_k` and `beigel91_log_adaptive_iff_poly_parallel`.
4. **Mind-Change Characterization and Boolean Hierarchy Interleaving (Section 4).**
   Proves `beigel91_parallel_iff_mind_change` (`P^{NP^A_{||}[m]} = MindChange_m(NP^A)`),
   `beigel91_bh_iff_decreasing_chain` (`BH_m(NP^A)` via monotone decreasing chains), and
   exact interleaving `beigel91_bh_interleaving`:
   `BH_{2^k - 1}(NP^A) ⊆ P^{NP^A[k]} ⊆ BH_{2^k}(NP^A) ∩ co-BH_{2^k}(NP^A)`.
5. **Upward Collapse Theorems (Section 5).**
   Proves `beigel91_bh_upward_collapse_of_compl` (`BH_m = co-BH_m ⇒ BH` collapses to `BH_m`)
   and `beigel91_query_collapse_implies_bh_collapse` (`P^{NP^A[k]} = P^{NP^A[k + 1]}` for
   `k ≥ 1` collapses the entire Boolean hierarchy to `BH_{2^k}(NP^A)` and the entire
   constant-query hierarchy to `P^{NP^A[k]}`).
-/

set_option autoImplicit false

namespace PNP.Beigel91

/-! ## Section 1: The Monotone Chain-Alternation `NP^A` Oracle `altQueryLang` -/

/-- Truth-table function induced by `M : ParallelQueryMachine` on fixed input `x`, acting on
binary vectors of length `(M.queries x).length`. -/
def evalOnVec (M : ParallelQueryMachine) (x : Word) : BinVec (M.queries x).length → Bool :=
  fun v => M.evalProg.evalBool emptyOracle (pairWord x (binVecToWord v))

/-- True oracle-answer vector of `M : ParallelQueryMachine` against `O` on input `x`. -/
def trueVecOf (M : ParallelQueryMachine) (O : Oracle) (x : Word) : BinVec (M.queries x).length :=
  fun i => O ((M.queries x)[i.val])

/-- Evaluating `evalOnVec M x` at `trueVecOf M O x` equals `M.eval O x`. -/
theorem evalOnVec_trueVecOf (M : ParallelQueryMachine) (O : Oracle) (x : Word) :
    evalOnVec M x (trueVecOf M O x) = M.eval O x := by
  unfold evalOnVec trueVecOf ParallelQueryMachine.eval ParallelQueryMachine.answerVec binVecToWord
  congr 2
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- Evaluating `evalOnVec M x` at `zeroVec` equals evaluating `M.evalProg` on all-false answers. -/
theorem evalOnVec_zeroVec (M : ParallelQueryMachine) (x : Word) :
    evalOnVec M x (zeroVec (M.queries x).length) =
      M.evalProg.evalBool emptyOracle (pairWord x (List.replicate (M.queries x).length false)) := by
  unfold evalOnVec zeroVec binVecToWord
  congr 2
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- Monotone chain-alternation threshold language `AltQuery(M, O)`: on input
`pairWord x (natToBits r)`, accepts iff `r ≤ maxChainAlt (evalOnVec M x) (trueVecOf M O x)`. -/
def altQueryLang (M : ParallelQueryMachine) (O : Oracle) (z : Word) : Bool :=
  decide (natOfBits (sndWord z) ≤
    maxChainAlt (evalOnVec M (fstWord z)) (trueVecOf M O (fstWord z)))

/-- **Key `NP^A` Closure Lemma (`altQueryLang_inNP`):**
For every `ParallelQueryMachine` `M` and oracle `O ∈ NP^A`, `altQueryLang M O ∈ NP^A`. -/
theorem altQueryLang_inNP {A : Oracle} (M : ParallelQueryMachine) {O : Lang} (hO : InNP A O) :
    InNP A (altQueryLang M O) := by
  rcases hO with ⟨V, wb, hV⟩
  let qB : PolyBound := M.queryGen.polyBound
  let wbQ : PolyBound := wb.comp qB
  let chainB : PolyBound := (qB.add (PolyBound.ofConst 1)).mul ((qB.add qB).add (PolyBound.ofConst 2))
  let witsB : PolyBound := qB.mul ((wbQ.add wbQ).add (PolyBound.ofConst 2))
  let totalWB : PolyBound := ((chainB.add chainB).add witsB).add (PolyBound.ofConst 1)
  -- Verifier on `pairWord z (pairWord chainEnc witsEnc)` where `z = pairWord x rBits`:
  let inpP : OracleProg := .unOp .fst .input
  let xP : OracleProg := .unOp .fst inpP
  let rP : OracleProg := .unOp .snd inpP
  let witP : OracleProg := .unOp .snd .input
  let chainP : OracleProg := .unOp .fst witP
  let qsP : OracleProg := .comp M.queryGen.stripOracle xP
  let mP : OracleProg := .unOp .listLen qsP
  let rLeM : OracleProg := .binOp .leNat rP mP
  let chainLenOk : OracleProg := .binOp .eqWord (.unOp .listLen chainP) (.unOp .incNat rP)
  let chainZeroOk : OracleProg :=
    .binOp .eqWord (.binOp .listNth chainP (progConstNat 0)) (.repFalse qB mP)
  -- Step loop over `j ∈ 0 ..< r` checking `chain[j] < chain[j+1]` and `E(x, chain[j]) ≠ E(x, chain[j+1])`:
  let lzP : OracleProg := .unOp .fst .input
  let ljP : OracleProg := .unOp .snd .input
  let lxP : OracleProg := .unOp .fst (.unOp .fst lzP)
  let lChainP : OracleProg := .unOp .fst (.unOp .snd lzP)
  let ujP : OracleProg := .binOp .listNth lChainP ljP
  let uj1P : OracleProg := .binOp .listNth lChainP (.unOp .incNat ljP)
  let ltOk : OracleProg := .binOp .bitVecLt ujP uj1P
  let eJ : OracleProg := .comp M.evalProg.stripOracle (.binOp .pair lxP ujP)
  let eJ1 : OracleProg := .comp M.evalProg.stripOracle (.binOp .pair lxP uj1P)
  let altOk : OracleProg := progXor eJ eJ1
  let chainLoop : OracleProg := .allRange qB rP (progAnd ltOk altOk)
  -- Witness loop over `i ∈ 0 ..< m` checking `chain[r][i] = true → V^A(qs[i], wits[i])`:
  let lrP : OracleProg := .unOp .snd (.unOp .fst lzP)
  let lWitsP : OracleProg := .unOp .snd (.unOp .snd lzP)
  let urP : OracleProg := .binOp .listNth lChainP lrP
  let bitI : OracleProg := .binOp .getBit urP ljP
  let qiP : OracleProg := .binOp .listNth (.comp M.queryGen.stripOracle lxP) ljP
  let wiP : OracleProg := .binOp .listNth lWitsP ljP
  let wiLenOk : OracleProg := .binOp .leNat (.unOp .wordLen wiP) (.comp (.polyEval wb) qiP)
  let witItem : OracleProg :=
    .ite bitI (progAnd wiLenOk (.comp V (.binOp .pair qiP wiP))) (progConstBool true)
  let witLoop : OracleProg := .allRange qB mP witItem
  let Valt : OracleProg :=
    progAnd (progAnd (progAnd rLeM chainLenOk) chainZeroOk) (progAnd chainLoop witLoop)
  refine ⟨Valt, totalWB, fun z => ?_⟩
  let x := fstWord z
  let r := natOfBits (sndWord z)
  let qs := M.queries x
  have hqs_len : qs.length ≤ qB.eval x.length := M.queries_length_le_poly x
  have hqB_z : qs.length ≤ qB.eval z.length :=
    le_trans hqs_len (qB.eval_mono (fstWord_length_le z))
  simp only [altQueryLang, decide_eq_true_eq]
  rw [le_maxChainAlt_iff_hasAltChain]
  constructor
  · intro hhas
    have hr_le_m : r ≤ qs.length := le_trans (hasAltChain_le_weight hhas) (vecWeight_le _)
    rcases hhas with ⟨c, hc0, hclast, hcstep⟩
    have hex : ∀ i : Fin qs.length,
        ∃ wi : Word, wi.length ≤ wbQ.eval z.length ∧
          (c (Fin.last r) i = true → wi.length ≤ wb.eval (qs[i.val]).length ∧
            V.evalBool A (pairWord (qs[i.val]) wi) = true) := by
      intro i
      by_cases hci : c (Fin.last r) i = true
      · have hOi : O (qs[i.val]) = true := hclast i hci
        obtain ⟨wi, hwi_len, hwi_acc⟩ := (hV (qs[i.val])).mp hOi
        have hqi_len : (qs[i.val]).length ≤ qB.eval z.length := by
          have h1 := decodeWordList_mem_length_le (List.getElem_mem i.isLt)
          have h2 := M.queryGen.eval_length_le emptyOracle x
          have h3 := qB.eval_mono (fstWord_length_le z)
          exact le_trans h1 (le_trans h2 h3)
        have hwi_wbQ : wi.length ≤ wbQ.eval z.length :=
          le_trans hwi_len (le_trans (wb.eval_mono hqi_len) (PolyBound.comp_eval_ge wb qB z.length))
        exact ⟨wi, hwi_wbQ, fun _ => ⟨hwi_len, hwi_acc⟩⟩
      · exact ⟨[], Nat.zero_le _, fun h => absurd h hci⟩
    choose wFn hwFn using hex
    let chain : List Word := List.ofFn fun j : Fin (r + 1) => binVecToWord (c j)
    let wits : List Word := List.ofFn wFn
    refine ⟨pairWord (encodeWordList chain) (encodeWordList wits), ?_, ?_⟩
    · have hchain_len : (encodeWordList chain).length ≤ chainB.eval z.length := by
        have h1 := encodeWordList_length_le chain (qB.eval z.length) (by
          intro u hu
          simp only [chain, List.mem_ofFn] at hu
          rcases hu with ⟨j, rfl⟩
          simp only [binVecToWord_length]; exact hqB_z)
        simp only [chain, List.length_ofFn] at h1
        have hmul := PolyBound.mul_eval_ge (qB.add (PolyBound.ofConst 1))
          ((qB.add qB).add (PolyBound.ofConst 2)) z.length
        have ha1 := PolyBound.add_eval_ge qB (PolyBound.ofConst 1) z.length
        have ha2 := PolyBound.add_eval_ge (qB.add qB) (PolyBound.ofConst 2) z.length
        have ha3 := PolyBound.add_eval_ge qB qB z.length
        simp only [PolyBound.eval_ofConst] at ha1 ha2
        have hprod : (r + 1) * (2 * qB.eval z.length + 2) ≤
            (qB.add (PolyBound.ofConst 1)).eval z.length *
              ((qB.add qB).add (PolyBound.ofConst 2)).eval z.length :=
          Nat.mul_le_mul (by omega) (by omega)
        exact le_trans h1 (le_trans hprod hmul)
      have hwits_len : (encodeWordList wits).length ≤ witsB.eval z.length := by
        have h1 := encodeWordList_length_le wits (wbQ.eval z.length) (by
          intro u hu
          simp only [wits, List.mem_ofFn] at hu
          rcases hu with ⟨i, rfl⟩
          exact (hwFn i).1)
        simp only [wits, List.length_ofFn] at h1
        have hmul := PolyBound.mul_eval_ge qB ((wbQ.add wbQ).add (PolyBound.ofConst 2)) z.length
        have ha1 := PolyBound.add_eval_ge (wbQ.add wbQ) (PolyBound.ofConst 2) z.length
        have ha2 := PolyBound.add_eval_ge wbQ wbQ z.length
        simp only [PolyBound.eval_ofConst] at ha1
        have hprod : qs.length * (2 * wbQ.eval z.length + 2) ≤
            qB.eval z.length * ((wbQ.add wbQ).add (PolyBound.ofConst 2)).eval z.length :=
          Nat.mul_le_mul hqB_z (by omega)
        exact le_trans h1 (le_trans hprod hmul)
      have hb1 := PolyBound.add_eval_ge ((chainB.add chainB).add witsB) (PolyBound.ofConst 1) z.length
      have hb2 := PolyBound.add_eval_ge (chainB.add chainB) witsB z.length
      have hb3 := PolyBound.add_eval_ge chainB chainB z.length
      simp only [PolyBound.eval_ofConst] at hb1
      simp only [pairWord_length]; dsimp only [totalWB]; omega
    · let w := pairWord (encodeWordList chain) (encodeWordList wits)
      have hmin_m : min qs.length (qB.eval (pairWord z w).length) = qs.length :=
        Nat.min_eq_left (le_trans hqB_z (qB.eval_mono (by simp [pairWord_length]; omega)))
      have hmin_r : min r (qB.eval (pairWord z w).length) = r :=
        Nat.min_eq_left (le_trans hr_le_m (le_trans hqB_z (qB.eval_mono (by simp [pairWord_length]; omega))))
      have hmin_m0 : min qs.length (qB.eval (pairWord z w).length) = qs.length := hmin_m
      have hchain0 : chain.getD 0 [] = List.replicate qs.length false := by
        simp only [chain, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Nat.zero_lt_succ,
          ↓reduceDIte, Option.getD_some]
        have h0 : (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) = 0 := rfl
        rw [h0, hc0]
        apply List.ext_getElem
        · simp [binVecToWord]; rfl
        · intro i h1 h2
          simp [binVecToWord, zeroVec]
      have hxor_iff : ∀ a b : Bool, xor a b = true ↔ a ≠ b := by decide
      simp only [Valt, rLeM, chainLenOk, chainZeroOk, chainLoop, witLoop, inpP, xP, rP, witP,
        chainP, qsP, mP, progAnd, progConstNat, OracleProg.evalBool, OracleProg.eval, UnaryOp.eval,
        BinaryOp.eval, OracleProg.eval_stripOracle, fstWord_pairWord, sndWord_pairWord,
        natOfBits_natToBits, decodeWordList_encodeWordList, headBool, List.headD_cons,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      change (((r ≤ qs.length ∧ natToBits chain.length = natToBits (r + 1)) ∧
          chain.getD 0 [] = List.replicate (min qs.length (qB.eval (pairWord z w).length)) false) ∧
          ((List.range (min r (qB.eval (pairWord z w).length))).all _ = true ∧
          (List.range (min qs.length (qB.eval (pairWord z w).length))).all _ = true))
      rw [hmin_m0, hmin_r]
      refine ⟨⟨⟨hr_le_m, by simp [chain]⟩, hchain0⟩, ?_, ?_⟩
      · rw [List.all_eq_true]
        intro j hj
        rw [List.mem_range] at hj
        simp only [ltOk, altOk, eJ, eJ1, ujP, uj1P, lzP, ljP, lxP, lChainP, progXor,
          OracleProg.eval, UnaryOp.eval, BinaryOp.eval, OracleProg.eval_stripOracle,
          fstWord_pairWord, sndWord_pairWord, natOfBits_natToBits, decodeWordList_encodeWordList,
          headBool, List.headD_cons, Bool.and_eq_true]
        have hcj : chain.getD j [] = binVecToWord (c ⟨j, by omega⟩) := by
          simp only [chain, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
            show j < r + 1 by omega, ↓reduceDIte, Option.getD_some]
        have hcj1 : chain.getD (j + 1) [] = binVecToWord (c ⟨j + 1, by omega⟩) := by
          simp only [chain, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
            show j + 1 < r + 1 by omega, ↓reduceDIte, Option.getD_some]
        rw [hcj, hcj1]
        have hst := hcstep ⟨j, hj⟩
        refine ⟨(bitVecLtBool_binVecToWord _ _).mpr hst.1, ?_⟩
        have hne : evalOnVec M x (c ⟨j, by omega⟩) ≠ evalOnVec M x (c ⟨j + 1, by omega⟩) := hst.2
        unfold evalOnVec OracleProg.evalBool at hne
        exact (hxor_iff _ _).mpr hne
      · rw [List.all_eq_true]
        intro i hi
        rw [List.mem_range] at hi
        simp only [witItem, bitI, wiLenOk, qiP, wiP, urP, lzP, ljP, lxP, lrP, lChainP, lWitsP,
          progAnd, OracleProg.eval, UnaryOp.eval, BinaryOp.eval, OracleProg.eval_stripOracle,
          fstWord_pairWord, sndWord_pairWord, natOfBits_natToBits, decodeWordList_encodeWordList]
        have hcr : chain.getD r [] = binVecToWord (c (Fin.last r)) := by
          simp only [chain, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
            Nat.lt_succ_self, ↓reduceDIte, Option.getD_some, Fin.last]
        have hbit : (chain.getD r []).getD i false = c (Fin.last r) ⟨i, hi⟩ := by
          rw [hcr, binVecToWord_getD _ i hi]
        have hqi : (decodeWordList (M.queryGen.eval emptyOracle (fstWord z))).getD i [] = qs[i] := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simpa [qs, x, ParallelQueryMachine.queries] using hi)]
          rfl
        have hwi : wits.getD i [] = wFn ⟨i, hi⟩ := by
          simp only [wits, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte,
            Option.getD_some]
        rw [hbit]
        by_cases hci : c (Fin.last r) ⟨i, hi⟩ = true
        · simp only [hci, headBool, List.headD_cons, ↓reduceIte, hqi, hwi,
            Bool.and_eq_true, decide_eq_true_eq]
          exact (hwFn ⟨i, hi⟩).2 hci
        · simp [hci, headBool, progConstBool, OracleProg.eval]
  · rintro ⟨w, _, hacc⟩
    have hxor_iff : ∀ a b : Bool, xor a b = true ↔ a ≠ b := by decide
    have hmin_m : min qs.length (qB.eval (pairWord z w).length) = qs.length :=
      Nat.min_eq_left (le_trans hqB_z (qB.eval_mono (by simp [pairWord_length]; omega)))
    simp only [Valt, rLeM, chainLenOk, chainZeroOk, chainLoop, witLoop, inpP, xP, rP, witP,
      chainP, qsP, mP, progAnd, progConstNat, OracleProg.evalBool, OracleProg.eval, UnaryOp.eval,
      BinaryOp.eval, OracleProg.eval_stripOracle, fstWord_pairWord, sndWord_pairWord,
      natOfBits_natToBits, headBool, List.headD_cons, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hacc
    rcases hacc with ⟨⟨⟨hr_le_m, hclen_bits⟩, hzero_eq⟩, hstep_all, hwit_all⟩
    have hmin_r : min r (qB.eval (pairWord z w).length) = r :=
      Nat.min_eq_left (le_trans hr_le_m (le_trans hqB_z (qB.eval_mono (by simp [pairWord_length]; omega))))
    change (decodeWordList (fstWord w)).getD 0 [] =
      List.replicate (min qs.length (qB.eval (pairWord z w).length)) false at hzero_eq
    rw [hmin_m] at hzero_eq
    change (List.range (min r (qB.eval (pairWord z w).length))).all _ = true at hstep_all
    change (List.range (min qs.length (qB.eval (pairWord z w).length))).all _ = true at hwit_all
    rw [hmin_r, List.all_eq_true] at hstep_all
    rw [hmin_m, List.all_eq_true] at hwit_all
    let ch := decodeWordList (fstWord w)
    let ws := decodeWordList (sndWord w)
    have hstep_j : ∀ j < r,
        bitVecLtBool (ch.getD j []) (ch.getD (j + 1) []) = true ∧
        M.evalProg.evalBool emptyOracle (pairWord x (ch.getD j [])) ≠
          M.evalProg.evalBool emptyOracle (pairWord x (ch.getD (j + 1) [])) := by
      intro j hj
      have h := hstep_all j (List.mem_range.mpr hj)
      simp only [ltOk, altOk, eJ, eJ1, ujP, uj1P, lzP, ljP, lxP, lChainP, progXor,
        OracleProg.eval, UnaryOp.eval, BinaryOp.eval, OracleProg.eval_stripOracle,
        fstWord_pairWord, sndWord_pairWord, natOfBits_natToBits, headBool, List.headD_cons,
        Bool.and_eq_true] at h
      exact ⟨h.1, (hxor_iff _ _).mp h.2⟩
    have hch_len : ∀ j ≤ r, (ch.getD j []).length = qs.length := by
      intro j
      induction j with
      | zero => intro _; dsimp only [ch]; rw [hzero_eq]; simp
      | succ t ih =>
        intro ht
        have hlt := ((bitVecLtBool_iff _ _).mp (hstep_j t ht).1).1
        rw [← hlt]
        exact ih (Nat.le_of_lt ht)
    let c : Fin (r + 1) → BinVec qs.length := fun j => wordToBinVec qs.length (ch.getD j.val [])
    have hc_word : ∀ j : Fin (r + 1), binVecToWord (c j) = ch.getD j.val [] := fun j =>
      binVecToWord_wordToBinVec (hch_len j.val (Nat.le_of_lt_succ j.isLt))
    refine ⟨c, ?_, ?_, ?_⟩
    · funext i
      simp only [c, Fin.val_zero, wordToBinVec, zeroVec]
      dsimp only [ch]
      rw [hzero_eq]
      simp [List.getD_eq_getElem?_getD, i.isLt]
    · intro i hi
      have hitem := hwit_all i.val (List.mem_range.mpr i.isLt)
      have hbit : (ch.getD r []).getD i.val false = true := hi
      simp only [witItem, bitI, wiLenOk, qiP, wiP, urP, lzP, ljP, lxP, lrP, lChainP, lWitsP,
        progAnd, OracleProg.eval, UnaryOp.eval, BinaryOp.eval, OracleProg.eval_stripOracle,
        fstWord_pairWord, sndWord_pairWord, natOfBits_natToBits] at hitem
      change headBool (if headBool [(ch.getD r []).getD i.val false] then _ else _) = true at hitem
      rw [hbit] at hitem
      simp only [headBool, List.headD_cons, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hitem
      have hqi : (decodeWordList (M.queryGen.eval emptyOracle (fstWord z))).getD i.val [] = qs[i.val] := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simpa [qs, x, ParallelQueryMachine.queries] using i.isLt)]
        rfl
      rw [hqi] at hitem
      exact (hV qs[i.val]).mpr ⟨ws.getD i.val [], hitem.1, hitem.2⟩
    · intro j
      have hs := hstep_j j.val j.isLt
      have h1 : ch.getD j.val [] = binVecToWord (c j.castSucc) := (hc_word j.castSucc).symm
      have h2 : ch.getD (j.val + 1) [] = binVecToWord (c j.succ) := (hc_word j.succ).symm
      rw [h1, h2] at hs
      exact ⟨(bitVecLtBool_binVecToWord _ _).mp hs.1, hs.2⟩

/-! ## Section 2: Parallel-to-Adaptive Reduction via MSB Binary Search on `alt(v)` -/

/-- Unified parallel-to-adaptive reduction: if `M : ParallelQueryMachine` makes strictly fewer
than `2 ^ kFn x.length` queries to `O ∈ NP^A`, where `kFn x.length` is computed by `kP` with
upper bound `kB`, then `L` is decided in `kFn x.length` adaptive queries to `altQueryLang M O`. -/
theorem beigel91_parallel_to_adaptive_of_bound {A : Oracle} {L : Lang}
    (O : Lang) (hO : InNP A O) (M : ParallelQueryMachine) (kB : PolyBound) (kP : OracleProg)
    (hk_bound : ∀ x, natOfBits (kP.eval emptyOracle x) ≤ kB.eval x.length)
    (hq_lt : ∀ x, (M.queries x).length < 2 ^ natOfBits (kP.eval emptyOracle x))
    (hL : ∀ x, M.eval O x = L x) :
    ∃ (O' : Lang) (M' : AdaptiveQueryMachine),
      InNP A O' ∧ ∀ x, M'.eval O' x (natOfBits (kP.eval emptyOracle x)) = L x := by
  let qB : PolyBound := M.queryGen.polyBound
  let xP : OracleProg := .unOp .fst .input
  let hP : OracleProg := .unOp .snd .input
  let kxP : OracleProg := .comp kP.stripOracle xP
  let remP : OracleProg := .binOp .subNat (.unOp .decNat kxP) (.unOp .wordLen hP)
  let candWord : OracleProg :=
    .binOp .append (.binOp .append hP (.constWord [true]))
      (.repFalse kB remP)
  let qProg : OracleProg := .binOp .pair xP (.unOp .bitsMSBToNat candWord)
  let mP : OracleProg := .unOp .listLen (.comp M.queryGen.stripOracle xP)
  let eZeroP : OracleProg := .comp M.evalProg.stripOracle (.binOp .pair xP (.repFalse qB mP))
  let outProg : OracleProg := progXor eZeroP (.unOp .lastBool hP)
  refine ⟨altQueryLang M O, ⟨qProg, outProg⟩, altQueryLang_inNP M hO, fun x => ?_⟩
  let k := natOfBits (kP.eval emptyOracle x)
  let r := maxChainAlt (evalOnVec M x) (trueVecOf M O x)
  have hr_lt : r < 2 ^ k := lt_of_le_of_lt (maxChainAlt_le _ _) (hq_lt x)
  have hhist : ∀ j ≤ k,
      (AdaptiveQueryMachine.mk qProg outProg).runHist (altQueryLang M O) x j =
        msbSearchHist k (fun t => decide (t ≤ r)) j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hprev := ih (Nat.le_of_succ_le ht)
      simp only [AdaptiveQueryMachine.runHist, msbSearchHist, hprev]
      congr 1
      have hlen_t : (msbSearchHist k (fun t => decide (t ≤ r)) t).length = t :=
        msbSearchHist_length k _ t
      have hk_le : k ≤ kB.eval (pairWord x (msbSearchHist k (fun t => decide (t ≤ r)) t)).length :=
        le_trans (hk_bound x) (kB.eval_mono (by simp [pairWord_length]; omega))
      have hmin : min (k - 1 - t) (kB.eval (pairWord x (msbSearchHist k (fun t => decide (t ≤ r)) t)).length) =
          k - 1 - t := Nat.min_eq_left (by omega)
      have hq_eval : qProg.eval emptyOracle (pairWord x (msbSearchHist k (fun t => decide (t ≤ r)) t)) =
          pairWord x (natToBits (bitsMSBToNat
            (msbSearchHist k (fun t => decide (t ≤ r)) t ++ [true] ++
              List.replicate (k - 1 - t) false))) := by
        simp only [qProg, candWord, remP, kxP, xP, hP, OracleProg.eval, UnaryOp.eval, BinaryOp.eval,
          OracleProg.eval_stripOracle, fstWord_pairWord, sndWord_pairWord, hlen_t,
          natOfBits_natToBits]
        change pairWord x (natToBits (bitsMSBToNat
          (msbSearchHist k (fun t => decide (t ≤ r)) t ++ [true] ++
            List.replicate (min (k - 1 - t)
              (kB.eval (pairWord x (msbSearchHist k (fun t => decide (t ≤ r)) t)).length)) false))) = _
        rw [hmin]
      rw [hq_eval]
      have halt_eq : ∀ n : Nat, altQueryLang M O (pairWord x (natToBits n)) = decide (n ≤ r) := by
        intro n
        unfold altQueryLang
        have hfst : fstWord (pairWord x (natToBits n)) = x := fstWord_pairWord _ _
        simp only [sndWord_pairWord, natOfBits_natToBits]
        rw [hfst]
      rw [halt_eq]
  have hgetLastD_app : ∀ (u : Word) (b : Bool), (u ++ [b]).getLastD false = b := by
    intro u b
    induction u with
    | nil => rfl
    | cons a as ih =>
      cases as with
      | nil => rfl
      | cons a' as' => simpa using ih
  have hpar_aux : ∀ (k0 : Nat), r < 2 ^ k0 →
      (msbSearchHist k0 (fun t => decide (t ≤ r)) k0).getLastD false = (r % 2 == 1) := by
    intro k0 hk0
    cases k0 with
    | zero =>
      have hr0 : r = 0 := by simpa using hk0
      simp [msbSearchHist, hr0]
    | succ k' =>
      have hrec := msbSearch_recovers_exact (k' + 1) r hk0
      simp only [msbSearchHist] at hrec ⊢
      rw [hgetLastD_app]
      have hmod := congrArg (· % 2) hrec
      rw [bitsMSBToNat_mod_two] at hmod
      rw [← hmod]
      cases decide (bitsMSBToNat (msbSearchHist (k' + 1) (fun t => decide (t ≤ r)) k' ++
          [true] ++ List.replicate (k' + 1 - 1 - k') false) ≤ r) <;> rfl
  have hpar := hpar_aux k hr_lt
  have hmin_m : min (M.queries x).length
      (qB.eval (pairWord x (msbSearchHist k (fun t => decide (t ≤ r)) k)).length) =
      (M.queries x).length :=
    Nat.min_eq_left (le_trans (M.queries_length_le_poly x) (qB.eval_mono (by simp [pairWord_length]; omega)))
  unfold AdaptiveQueryMachine.eval
  rw [hhist k (le_refl k)]
  simp only [outProg, eZeroP, mP, xP, hP, progXor, OracleProg.evalBool, OracleProg.eval,
    UnaryOp.eval, BinaryOp.eval, OracleProg.eval_stripOracle, fstWord_pairWord, sndWord_pairWord,
    natOfBits_natToBits, headBool, List.headD_cons, hpar]
  change xor (M.evalProg.evalBool emptyOracle
      (pairWord x (List.replicate (min (M.queries x).length
        (qB.eval (pairWord x (msbSearchHist k (fun t => decide (t ≤ r)) k)).length)) false)))
      (r % 2 == 1) = L x
  rw [hmin_m, ← evalOnVec_zeroVec M x, ← maxChainAlt_parity_eq_eval, evalOnVec_trueVecOf, hL]

/-- **Beigel (1991) Theorem 2.1 (`⊆` direction):**
For every oracle `A` and every `k : Nat`, `P^{NP^A_{||}[2^k - 1]} ⊆ P^{NP^A[k]}`. -/
theorem beigel91_parallel_2pow_sub1_subset_adaptive_k {A : Oracle} {k : Nat} {L : Lang}
    (h : InPParallelNP A (2 ^ k - 1) L) : InPAdaptiveNP A k L := by
  rcases h with ⟨O, M, hO, hlen, hM⟩
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  obtain ⟨O', M', hO', hM'⟩ := beigel91_parallel_to_adaptive_of_bound O hO M
    (PolyBound.ofConst k) (progConstNat k)
    (fun _ => by simp [progConstNat, OracleProg.eval])
    (fun x => by
      simp only [progConstNat, OracleProg.eval, natOfBits_natToBits]
      have := hlen x; omega)
    hM
  exact ⟨O', M', hO', fun x => by simpa [progConstNat, OracleProg.eval] using hM' x⟩

/-- Arithmetic helper: every polynomial `p.eval n` is strictly bounded by
`2 ^ (p.deg * Nat.log 2 (n + 1) + (p.coeff + p.const + p.deg + 2))`. -/
theorem polyBound_lt_two_pow_log (p : PolyBound) (n : Nat) :
    p.eval n < 2 ^ (p.deg * Nat.log 2 (n + 1) + (p.coeff + p.const + p.deg + 2)) := by
  have hlog : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1)
  have hpow : (n + 1) ^ p.deg ≤ 2 ^ (p.deg * Nat.log 2 (n + 1) + p.deg) := by
    calc
      (n + 1) ^ p.deg ≤ (2 ^ (Nat.log 2 (n + 1) + 1)) ^ p.deg :=
        Nat.pow_le_pow_left (Nat.le_of_lt hlog) p.deg
      _ = 2 ^ ((Nat.log 2 (n + 1) + 1) * p.deg) := (Nat.pow_mul 2 _ _).symm
      _ = 2 ^ (p.deg * Nat.log 2 (n + 1) + p.deg) := by congr 1; ring
  have hcc : p.coeff + p.const + 1 ≤ 2 ^ (p.coeff + p.const + 2) := by
    have h1 := Nat.lt_two_pow_self (n := p.coeff + p.const + 2)
    omega
  have h1 : 1 ≤ (n + 1) ^ p.deg := Nat.one_le_pow p.deg (n + 1) (Nat.succ_pos n)
  have hev : p.eval n < (p.coeff + p.const + 1) * (n + 1) ^ p.deg := by
    unfold PolyBound.eval
    have := Nat.mul_le_mul_left p.const h1
    nlinarith
  calc
    p.eval n < (p.coeff + p.const + 1) * (n + 1) ^ p.deg := hev
    _ ≤ 2 ^ (p.coeff + p.const + 2) * 2 ^ (p.deg * Nat.log 2 (n + 1) + p.deg) :=
      Nat.mul_le_mul hcc hpow
    _ = 2 ^ (p.deg * Nat.log 2 (n + 1) + (p.coeff + p.const + p.deg + 2)) := by
      rw [← Nat.pow_add]; congr 1; omega

/-- **Beigel (1991) `P^{NP^A_{||}} ⊆ P^{NP^A[O(log n)]}`:**
Every language decided with polynomially many parallel queries to `NP^A` is decided with
`O(log n)` adaptive queries to `NP^A`. -/
theorem beigel91_poly_parallel_subset_log_adaptive {A : Oracle} {L : Lang}
    (h : InPParallelPolyNP A L) : InPAdaptiveLogNP A L := by
  rcases h with ⟨O, M, hO, hM⟩
  let p := M.queryGen.polyBound
  let c := p.deg
  let d := p.coeff + p.const + p.deg + 2
  let kP : OracleProg :=
    .binOp .addNat (.binOp .mulNat (progConstNat c) (.unOp .log2Len .input)) (progConstNat d)
  let kB : PolyBound := PolyBound.linear (c + 1) d
  have hk_eval : ∀ x, natOfBits (kP.eval emptyOracle x) = c * Nat.log 2 (x.length + 1) + d := by
    intro x
    simp [kP, progConstNat, OracleProg.eval, UnaryOp.eval, BinaryOp.eval]
  obtain ⟨O', M', hO', hM'⟩ := beigel91_parallel_to_adaptive_of_bound O hO M kB kP
    (fun x => by
      rw [hk_eval x]
      have hlog : Nat.log 2 (x.length + 1) ≤ x.length + 1 := Nat.log_le_self 2 (x.length + 1)
      simp only [kB, PolyBound.eval_linear]
      nlinarith)
    (fun x => by
      rw [hk_eval x]
      exact lt_of_le_of_lt (M.queries_length_le_poly x) (polyBound_lt_two_pow_log p x.length))
    hM
  exact ⟨c, d, O', M', hO', fun x => by rw [← hk_eval x]; exact hM' x⟩

/-! ## Section 3: Adaptive-to-Parallel Reduction via Binary Query-Tree Expansion -/

/-- Unified adaptive-to-parallel reduction: any adaptive machine making `kFn x.length` queries
(computed by `kP` with `2 ^ kFn x.length - 1 ≤ treeB.eval x.length`) expands into a parallel
query machine issuing `2 ^ kFn x.length - 1` heap-indexed tree queries. -/
theorem beigel91_adaptive_to_parallel_of_bound {A : Oracle} {L : Lang}
    (O : Lang) (_hO : InNP A O) (M : AdaptiveQueryMachine)
    (kB treeB : PolyBound) (kP : OracleProg)
    (hk_bound : ∀ x, natOfBits (kP.eval emptyOracle x) ≤ kB.eval x.length)
    (htree_bound : ∀ x, 2 ^ natOfBits (kP.eval emptyOracle x) - 1 ≤ treeB.eval x.length)
    (hL : ∀ x, M.eval O x (natOfBits (kP.eval emptyOracle x)) = L x) :
    ∃ M' : ParallelQueryMachine,
      (∀ x, (M'.queries x).length = 2 ^ natOfBits (kP.eval emptyOracle x) - 1) ∧
      ∀ x, M'.eval O x = L x := by
  let countP : OracleProg := .pow2Sub1 treeB kP.stripOracle
  let elemP : OracleProg :=
    .comp M.queryProg.stripOracle
      (.binOp .pair (.unOp .fst .input) (.unOp .heapPrefix (.unOp .snd .input)))
  let queryGen : OracleProg := .mkList treeB countP elemP
  -- Parallel evaluator on `pairWord x ansVec`: iterate `k` steps tracking `pairWord (natToBits node) hist`
  let xP : OracleProg := .unOp .fst .input
  let ansP : OracleProg := .unOp .snd .input
  let stepsP : OracleProg := .comp kP.stripOracle xP
  let initP : OracleProg := .binOp .pair (progConstNat 0) (.constWord [])
  -- Inside `iter` step body, input is `pairWord (pairWord x ansVec) (pairWord (natToBits i) state)`
  let outerP : OracleProg := .unOp .fst .input
  let outerAnsP : OracleProg := .unOp .snd outerP
  let stateP : OracleProg := .unOp .snd (.unOp .snd .input)
  let nodeP : OracleProg := .unOp .fst stateP
  let histP : OracleProg := .unOp .snd stateP
  let bitP : OracleProg := .binOp .getBit outerAnsP nodeP
  let twoNode : OracleProg := .binOp .addNat nodeP nodeP
  let nextNode : OracleProg :=
    .ite bitP (.binOp .addNat twoNode (progConstNat 2)) (.unOp .incNat twoNode)
  let nextHist : OracleProg := .binOp .append histP bitP
  let stepBody : OracleProg := .binOp .pair nextNode nextHist
  let stateLenB : PolyBound := (kB.add (kB.add kB)).add (PolyBound.ofConst 4)
  let finalState : OracleProg := .iter kB stateLenB stepsP initP stepBody
  let evalProg : OracleProg := .comp M.outProg.stripOracle (.binOp .pair xP (.unOp .snd finalState))
  refine ⟨⟨queryGen, evalProg⟩, ?_, ?_⟩
  · intro x
    have hmin_pow : min (2 ^ natOfBits (kP.eval emptyOracle x) - 1) (treeB.eval x.length) =
        2 ^ natOfBits (kP.eval emptyOracle x) - 1 := Nat.min_eq_left (htree_bound x)
    simp only [ParallelQueryMachine.queries, queryGen, countP, OracleProg.eval,
      OracleProg.eval_stripOracle, decodeWordList_encodeWordList, List.length_map,
      List.length_range, natOfBits_natToBits, hmin_pow]
  · intro x
    let k := natOfBits (kP.eval emptyOracle x)
    let ansVec := (ParallelQueryMachine.mk queryGen evalProg).answerVec O x
    have hmin_pow : min (2 ^ k - 1) (treeB.eval x.length) = 2 ^ k - 1 :=
      Nat.min_eq_left (htree_bound x)
    have hans_get : ∀ idx < 2 ^ k - 1,
        ansVec.getD idx false = O (M.queryProg.eval emptyOracle (pairWord x (heapPrefix idx))) := by
      intro idx hidx
      simp only [ansVec, ParallelQueryMachine.answerVec, ParallelQueryMachine.queries,
        queryGen, countP, elemP, OracleProg.eval, OracleProg.eval_stripOracle,
        UnaryOp.eval, BinaryOp.eval, fstWord_pairWord, sndWord_pairWord,
        decodeWordList_encodeWordList, natOfBits_natToBits, List.map_map, Function.comp_def]
      change (((List.range (min (min (2 ^ k - 1) (treeB.eval x.length)) (treeB.eval x.length))).map
          (fun i => O (M.queryProg.eval emptyOracle (pairWord x (heapPrefix i))))).getD idx false) = _
      rw [hmin_pow, hmin_pow]
      simp [List.getD_eq_getElem?_getD, hidx]
    let w := pairWord x ansVec
    have hk_le_kB : k ≤ kB.eval w.length :=
      le_trans (hk_bound x) (kB.eval_mono (by simp [w, pairWord_length]; omega))
    let stepFn : Nat → Word → Word := fun i s => stepBody.eval emptyOracle (pairWord w (pairWord (natToBits i) s))
    have hloop : ∀ j ≤ k,
        ∃ node : Nat,
          node < 2 ^ (j + 1) - 1 ∧
          heapPrefix node = M.runHist O x j ∧
          iterAux stepFn (stateLenB.eval w.length) j (pairWord (natToBits 0) []) =
            pairWord (natToBits node) (M.runHist O x j) := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨0, by decide, by simp [AdaptiveQueryMachine.runHist], ?_⟩
        simp only [iterAux]
        have hlen0 : (pairWord (natToBits 0) []).length ≤ stateLenB.eval w.length := by
          have h1 := PolyBound.add_eval_ge (kB.add (kB.add kB)) (PolyBound.ofConst 4) w.length
          simp only [PolyBound.eval_ofConst] at h1
          simp only [pairWord_length, natToBits, List.length_nil]
          dsimp only [stateLenB]; omega
        rw [List.take_of_length_le hlen0]
        rfl
      | succ t ih =>
        intro ht
        rcases ih (Nat.le_of_succ_le ht) with ⟨node, hnode_lt, hpref, hst⟩
        have hnode_in : node < 2 ^ k - 1 := by
          have hpow : 2 ^ (t + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) ht
          omega
        let b := O (M.queryProg.eval emptyOracle (pairWord x (M.runHist O x t)))
        let node' := if b then 2 * node + 2 else 2 * node + 1
        have hbit_eq : ansVec.getD node false = b := by
          rw [hans_get node hnode_in, hpref]
        have hnode'_lt : node' < 2 ^ (t + 2) - 1 := by
          have hpow : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [Nat.pow_succ]; ring
          have h1 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ 2 (by decide)
          cases hb : b
          · simp only [node', hb, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [node', hb, ↓reduceIte]; omega
        have hnode'_bits : (natToBits node').length ≤ t + 2 := by
          apply natToBits_length_le_of_lt_two_pow
          have h1 : 1 ≤ 2 ^ (t + 2) := Nat.one_le_pow _ 2 (by decide)
          omega
        have hpref' : heapPrefix node' = M.runHist O x (t + 1) := by
          simp only [AdaptiveQueryMachine.runHist]
          change heapPrefix node' = M.runHist O x t ++ [b]
          rw [← hpref]
          cases hb : b
          · simp only [node', hb, Bool.false_eq_true, ↓reduceIte]
            exact heapPrefix_left node
          · simp only [node', hb, ↓reduceIte]
            exact heapPrefix_right node
        refine ⟨node', hnode'_lt, hpref', ?_⟩
        simp only [iterAux, hst]
        have hstep_eq : stepFn t (pairWord (natToBits node) (M.runHist O x t)) =
            pairWord (natToBits node') (M.runHist O x (t + 1)) := by
          simp only [stepFn, stepBody, nextNode, nextHist, twoNode, bitP, nodeP, histP,
            stateP, outerAnsP, outerP, w, progConstNat, OracleProg.eval, UnaryOp.eval,
            BinaryOp.eval, fstWord_pairWord, sndWord_pairWord, natOfBits_natToBits, hbit_eq,
            headBool, List.headD_cons]
          change pairWord (if b = true then natToBits (node + node + 2) else natToBits (node + node + 1))
              (M.runHist O x t ++ [b]) = pairWord (natToBits node') (M.runHist O x t ++ [b])
          cases hb : b <;> simp [node', hb, Nat.two_mul]
        rw [hstep_eq]
        have hlen_st : (pairWord (natToBits node') (M.runHist O x (t + 1))).length ≤
            stateLenB.eval w.length := by
          have h1 := PolyBound.add_eval_ge (kB.add (kB.add kB)) (PolyBound.ofConst 4) w.length
          have h2 := PolyBound.add_eval_ge kB (kB.add kB) w.length
          have h3 := PolyBound.add_eval_ge kB kB w.length
          simp only [PolyBound.eval_ofConst] at h1
          simp only [pairWord_length, M.runHist_length]
          dsimp only [stateLenB]
          omega
        rw [List.take_of_length_le hlen_st]
    rcases hloop k (le_refl k) with ⟨node, _, _, hfinal⟩
    have hmin_k : min k (kB.eval w.length) = k := Nat.min_eq_left hk_le_kB
    simp only [ParallelQueryMachine.eval, evalProg, finalState, stepsP, initP, xP,
      OracleProg.evalBool, OracleProg.eval, UnaryOp.eval, BinaryOp.eval,
      OracleProg.eval_stripOracle, fstWord_pairWord, progConstNat]
    change headBool (M.outProg.eval emptyOracle (pairWord x
      (sndWord (iterAux stepFn (stateLenB.eval w.length) (min k (kB.eval w.length))
        (pairWord (natToBits 0) []))))) = L x
    rw [hmin_k, hfinal, sndWord_pairWord]
    exact hL x

/-- **Beigel (1991) Theorem 2.1 (`⊇` direction):**
For every oracle `A` and every `k : Nat`, `P^{NP^A[k]} ⊆ P^{NP^A_{||}[2^k - 1]}`. -/
theorem beigel91_adaptive_k_subset_parallel_2pow_sub1 {A : Oracle} {k : Nat} {L : Lang}
    (h : InPAdaptiveNP A k L) : InPParallelNP A (2 ^ k - 1) L := by
  rcases h with ⟨O, M, hO, hM⟩
  obtain ⟨M', hlen, hM'⟩ := beigel91_adaptive_to_parallel_of_bound O hO M
    (PolyBound.ofConst k) (PolyBound.ofConst (2 ^ k - 1)) (progConstNat k)
    (fun _ => by simp [progConstNat, OracleProg.eval])
    (fun _ => by simp [progConstNat, OracleProg.eval])
    (fun x => by simpa [progConstNat, OracleProg.eval] using hM x)
  exact ⟨O, M', hO, fun x => by
    have := hlen x
    simp only [progConstNat, OracleProg.eval, natOfBits_natToBits] at this
    omega, hM'⟩

/-- **Beigel (1991) Flagship Theorem 2.1 (`beigel91_adaptive_iff_parallel_all_k`):**
For EVERY oracle `A`, EVERY `k : Nat`, and EVERY language `L`,
`L ∈ P^{NP^A[k]} ↔ L ∈ P^{NP^A_{||}[2^k - 1]}`. -/
theorem beigel91_adaptive_iff_parallel_all_k (A : Oracle) (k : Nat) (L : Lang) :
    InPAdaptiveNP A k L ↔ InPParallelNP A (2 ^ k - 1) L :=
  ⟨beigel91_adaptive_k_subset_parallel_2pow_sub1,
   beigel91_parallel_2pow_sub1_subset_adaptive_k⟩

/-- **Beigel (1991) `P^{NP^A[O(log n)]} ⊆ P^{NP^A_{||}}`:**
Every language decided with `O(log n)` adaptive queries to `NP^A` is decided with
polynomially many parallel queries to `NP^A`. -/
theorem beigel91_log_adaptive_subset_poly_parallel {A : Oracle} {L : Lang}
    (h : InPAdaptiveLogNP A L) : InPParallelPolyNP A L := by
  rcases h with ⟨c, d, O, M, hO, hM⟩
  let kP : OracleProg :=
    .binOp .addNat (.binOp .mulNat (progConstNat c) (.unOp .log2Len .input)) (progConstNat d)
  let kB : PolyBound := PolyBound.linear (c + 1) d
  let treeB : PolyBound := ⟨2 ^ d, c, 0⟩
  have hk_eval : ∀ x, natOfBits (kP.eval emptyOracle x) = c * Nat.log 2 (x.length + 1) + d := by
    intro x
    simp [kP, progConstNat, OracleProg.eval, UnaryOp.eval, BinaryOp.eval]
  obtain ⟨M', _, hM'⟩ := beigel91_adaptive_to_parallel_of_bound (L := L) O hO M kB treeB kP
    (fun x => by
      rw [hk_eval x]
      have hlog : Nat.log 2 (x.length + 1) ≤ x.length + 1 := Nat.log_le_self 2 (x.length + 1)
      simp only [kB, PolyBound.eval_linear]
      nlinarith)
    (fun x => by
      rw [hk_eval x]
      have hlog : 2 ^ Nat.log 2 (x.length + 1) ≤ x.length + 1 :=
        Nat.pow_log_le_self 2 (Nat.succ_ne_zero x.length)
      have hpow : 2 ^ (c * Nat.log 2 (x.length + 1) + d) ≤ 2 ^ d * (x.length + 1) ^ c := by
        rw [Nat.pow_add, mul_comm (2 ^ (c * Nat.log 2 (x.length + 1))) (2 ^ d),
          mul_comm c (Nat.log 2 (x.length + 1)), Nat.pow_mul]
        exact Nat.mul_le_mul_left (2 ^ d) (Nat.pow_le_pow_left hlog c)
      simp only [treeB, PolyBound.eval, Nat.add_zero]
      omega)
    (fun x => by rw [hk_eval x]; exact hM x)
  exact ⟨O, M', hO, hM'⟩

/-- **Beigel (1991) Flagship Logarithmic–Parallel Equivalence (`beigel91_log_adaptive_iff_poly_parallel`):**
For EVERY oracle `A` and EVERY language `L`, `L ∈ P^{NP^A[O(log n)]} ↔ L ∈ P^{NP^A_{||}}`. -/
theorem beigel91_log_adaptive_iff_poly_parallel (A : Oracle) (L : Lang) :
    InPAdaptiveLogNP A L ↔ InPParallelPolyNP A L :=
  ⟨beigel91_log_adaptive_subset_poly_parallel,
   beigel91_poly_parallel_subset_log_adaptive⟩

/-! ## Section 4: Mind-Change Characterization and Boolean Hierarchy Interleaving -/

/-- Relativized `m`-mind-change class `MindChange_m(NP^A)`: languages decided by a base
polynomial-time initial guess `g₀` followed by `m` nested monotone `NP^A` mind-change
triggers `M₀ ⊇ M₁ ⊇ … ⊇ M_{m-1}`, flipping the answer once per trigger that fires. -/
def InMindChangeNP (A : Oracle) (m : Nat) (L : Lang) : Prop :=
  ∃ (g0 : Lang) (Ms : Fin m → Lang),
    InPBase g0 ∧ (∀ i, InNP A (Ms i)) ∧
    (∀ i j : Fin m, i ≤ j → ∀ x, Ms j x = true → Ms i x = true) ∧
    ∀ x, L x = xor (g0 x) ((List.ofFn fun i => Ms i x).count true % 2 == 1)

/-- Helper: counting `true` entries in a prefix-monotone indicator `j ↦ decide (j + 1 ≤ r)`
over `Fin m` yields `min r m`. -/
theorem count_true_ofFn_le (m r : Nat) :
    (List.ofFn fun i : Fin m => decide (i.val + 1 ≤ r)).count true = min r m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.count_append]
    simp only [Fin.val_castSucc, Fin.val_last, List.count_singleton]
    rw [ih]
    by_cases hk : k + 1 ≤ r
    · simp only [hk, decide_true, beq_self_eq_true, ↓reduceIte]; omega
    · simp only [hk, decide_false, Bool.false_eq_true, beq_iff_eq, ↓reduceIte]; omega

/-- **Mind-Change Characterization (`beigel91_parallel_iff_mind_change`):**
For every oracle `A`, every `m : Nat`, and every language `L`,
`L ∈ P^{NP^A_{||}[m]} ↔ L ∈ MindChange_m(NP^A)`. -/
theorem beigel91_parallel_iff_mind_change (A : Oracle) (m : Nat) (L : Lang) :
    InPParallelNP A m L ↔ InMindChangeNP A m L := by
  constructor
  · rintro ⟨O, M, hO, hlen, hM⟩
    let qB : PolyBound := M.queryGen.polyBound
    let mP : OracleProg := .unOp .listLen M.queryGen
    let g0Prog : OracleProg := .comp M.evalProg (.binOp .pair .input (.repFalse qB mP))
    let g0 : Lang := fun x => g0Prog.evalBool emptyOracle x
    have hg0 : InPBase g0 := ⟨g0Prog, fun _ => rfl⟩
    have hg0_eq : ∀ x, g0 x = evalOnVec M x (zeroVec (M.queries x).length) := by
      intro x
      have hmin : min (M.queries x).length (qB.eval x.length) = (M.queries x).length :=
        Nat.min_eq_left (M.queries_length_le_poly x)
      rw [evalOnVec_zeroVec]
      simp only [g0, g0Prog, mP, OracleProg.evalBool, OracleProg.eval, UnaryOp.eval, BinaryOp.eval,
        natOfBits_natToBits]
      change M.evalProg.evalBool emptyOracle
        (pairWord x (List.replicate (min (M.queries x).length (qB.eval x.length)) false)) = _
      rw [hmin]
      rfl
    let Ms : Fin m → Lang := fun i x => altQueryLang M O (pairWord x (natToBits (i.val + 1)))
    have hMs_eq : ∀ (i : Fin m) (x : Word),
        Ms i x = decide (i.val + 1 ≤ maxChainAlt (evalOnVec M x) (trueVecOf M O x)) := by
      intro i x
      unfold Ms altQueryLang
      have hfst : fstWord (pairWord x (natToBits (i.val + 1))) = x := fstWord_pairWord _ _
      simp only [sndWord_pairWord, natOfBits_natToBits]
      rw [hfst]
    have hMs_inNP : ∀ i : Fin m, InNP A (Ms i) := by
      intro i
      exact inNP_of_manyOne (altQueryLang_inNP M hO)
        (.binOp .pair .input (progConstNat (i.val + 1)))
        (fun x => by simp [Ms, progConstNat, OracleProg.eval, BinaryOp.eval])
    have hMs_mono : ∀ i j : Fin m, i ≤ j → ∀ x, Ms j x = true → Ms i x = true := by
      intro i j hij x hj
      rw [hMs_eq] at hj ⊢
      simp only [decide_eq_true_eq] at hj ⊢
      exact le_trans (Nat.succ_le_succ hij) hj
    refine ⟨g0, Ms, hg0, hMs_inNP, hMs_mono, fun x => ?_⟩
    have hcnt : (List.ofFn fun i : Fin m => Ms i x).count true =
        maxChainAlt (evalOnVec M x) (trueVecOf M O x) := by
      have hfn : (fun i : Fin m => Ms i x) =
          (fun i : Fin m => decide (i.val + 1 ≤ maxChainAlt (evalOnVec M x) (trueVecOf M O x))) := by
        funext i
        exact hMs_eq i x
      rw [hfn, count_true_ofFn_le]
      exact Nat.min_eq_left (le_trans (maxChainAlt_le _ _) (hlen x))
    rw [hcnt, hg0_eq x, ← maxChainAlt_parity_eq_eval, evalOnVec_trueVecOf, hM x]
  · rintro ⟨g0, Ms, ⟨gP, hgP⟩, hMs, _, hL⟩
    let O := taggedUnion Ms
    have hO : InNP A O := inNP_taggedUnion Ms hMs
    let queryGen : OracleProg :=
      .mkList (PolyBound.ofConst m) (progConstNat m)
        (.binOp .pair (.unOp .snd .input) (.unOp .fst .input))
    let xP : OracleProg := .unOp .fst .input
    let ansP : OracleProg := .unOp .snd .input
    -- Parity of `ansP.count true`: LSB of `natToBits (ansP.count true)` is `headBool (popcount ansP)`!
    let parityP : OracleProg := .unOp .popcount ansP
    let evalProg : OracleProg := progXor (.comp gP xP) parityP
    refine ⟨O, ⟨queryGen, evalProg⟩, hO, ?_, fun x => ?_⟩
    · simp [ParallelQueryMachine.queries, queryGen, progConstNat, OracleProg.eval,
        decodeWordList_encodeWordList]
    · have hqs : (ParallelQueryMachine.mk queryGen evalProg).queries x =
          (List.range m).map fun i => pairWord (natToBits i) x := by
        simp [ParallelQueryMachine.queries, queryGen, progConstNat, OracleProg.eval,
          UnaryOp.eval, BinaryOp.eval, decodeWordList_encodeWordList]
      have hans : (ParallelQueryMachine.mk queryGen evalProg).answerVec O x =
          List.ofFn fun i : Fin m => Ms i x := by
        unfold ParallelQueryMachine.answerVec
        rw [hqs]
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.length_map, List.length_range] at h1
          simp [O, taggedUnion, h1]
      have hhead_par : ∀ n : Nat, headBool (natToBits n) = (n % 2 == 1) := by
        intro n
        cases n with
        | zero => simp [natToBits, headBool]
        | succ k => simp [natToBits, headBool]
      unfold ParallelQueryMachine.eval
      rw [hans]
      simp only [evalProg, parityP, xP, ansP, progXor, OracleProg.evalBool, OracleProg.eval,
        UnaryOp.eval, BinaryOp.eval, fstWord_pairWord, sndWord_pairWord, headBool, List.headD_cons]
      change xor (gP.evalBool emptyOracle x)
          (headBool (natToBits ((List.ofFn fun i : Fin m => Ms i x).count true))) = L x
      rw [hgP x, hhead_par, ← hL x]

/-- For any Boolean list `bs`, replacing each `bs[i]` by the prefix conjunction
`bs[0] ∧ … ∧ bs[i]` preserves `bhEval`. -/
theorem bhEval_prefix_and : ∀ (bs : List Bool),
    bhEval bs = bhEval (List.ofFn fun i : Fin bs.length => (bs.take (i.val + 1)).all id)
  | [] => rfl
  | b :: rest => by
    cases b with
    | false =>
      simp only [bhEval, Bool.false_and, List.length_cons, List.ofFn_succ]
      simp
    | true =>
      have ih := bhEval_prefix_and rest
      simp only [bhEval, Bool.true_and, List.length_cons, List.ofFn_succ]
      simp only [Fin.val_zero, Nat.zero_add, List.take_succ_cons, List.take_zero,
        List.all_cons, List.all_nil, id_eq, Bool.and_true, Bool.true_and]
      exact congrArg (!·) ih

/-- On a monotone non-increasing Boolean list (no `false` precedes a `true`), `bhEval bs`
equals the parity of the number of `true` entries. -/
theorem bhEval_eq_count_mod_two_of_antitone : ∀ (bs : List Bool),
    (∀ i j, (hi : i < bs.length) → (hj : j < bs.length) → i ≤ j → bs[j] = true → bs[i] = true) →
    bhEval bs = (bs.count true % 2 == 1)
  | [], _ => rfl
  | false :: rest, hmono => by
    have hall : ∀ x ∈ rest, x = false := by
      intro x hx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
      cases hval : rest[idx] with
      | false => rfl
      | true =>
        have h0 := hmono 0 (idx + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hidx) (Nat.zero_le _)
          (by simpa using hval)
        simp at h0
    have hcnt : rest.count true = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      exact Bool.noConfusion (hall true hmem)
    simp [bhEval, hcnt]
  | true :: rest, hmono => by
    have ih := bhEval_eq_count_mod_two_of_antitone rest (fun i j hi hj hij h =>
      hmono (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_le_succ hij) h)
    simp only [bhEval, Bool.true_and, ih, List.count_cons, beq_self_eq_true, ↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one (rest.count true) with h0 | h1
    · simp [Nat.add_mod, h0]
    · simp [Nat.add_mod, h1]

/-- Finite conjunction of the first `k + 1` languages in `Ls : Fin m → Lang` stays in `NP^A`. -/
private theorem inNP_prefix_and {A : Oracle} {m : Nat} (Ls : Fin m → Lang) (hLs : ∀ i, InNP A (Ls i)) :
    ∀ (k : Nat), k < m →
      InNP A (fun x => ((List.ofFn fun i : Fin m => Ls i x).take (k + 1)).all id)
  | 0, hk => by
    have heq : (fun x => ((List.ofFn fun i : Fin m => Ls i x).take 1).all id) = Ls ⟨0, hk⟩ := by
      funext x
      have hlen : 0 < (List.ofFn fun i : Fin m => Ls i x).length := by simpa using hk
      rw [List.take_one, List.head?_eq_getElem?]
      simp [List.getElem?_eq_getElem hlen]
    rw [heq]
    exact hLs ⟨0, hk⟩
  | k + 1, hk => by
    have ih := inNP_prefix_and Ls hLs k (Nat.lt_of_succ_lt hk)
    have hcur := hLs ⟨k + 1, hk⟩
    have heq : (fun x => ((List.ofFn fun i : Fin m => Ls i x).take (k + 2)).all id) =
        (fun x => ((List.ofFn fun i : Fin m => Ls i x).take (k + 1)).all id && Ls ⟨k + 1, hk⟩ x) := by
      funext x
      have hlt : k + 1 < (List.ofFn fun i : Fin m => Ls i x).length := by simpa using hk
      rw [List.take_succ_eq_append_getElem hlt, List.all_append]
      simp
    rw [heq]
    exact inNP_and ih hcur

/-- **Monotone-Chain Characterization of `BH_m(NP^A)` (`beigel91_bh_iff_decreasing_chain`):**
`L ∈ BH_m(NP^A)` iff `L` is the parity of `m` nested decreasing `NP^A` languages
`D₀ ⊇ D₁ ⊇ … ⊇ D_{m-1}` (equivalently, `0`-start `m`-mind-change `NP^A` languages). -/
theorem beigel91_bh_iff_decreasing_chain (A : Oracle) (m : Nat) (L : Lang) :
    InBH A m L ↔
      ∃ Ds : Fin m → Lang, (∀ i, InNP A (Ds i)) ∧
        (∀ i j : Fin m, i ≤ j → ∀ x, Ds j x = true → Ds i x = true) ∧
        ∀ x, L x = ((List.ofFn fun i => Ds i x).count true % 2 == 1) := by
  constructor
  · rintro ⟨Ls, hLs, hL⟩
    let Ds : Fin m → Lang := fun i x =>
      ((List.ofFn fun j : Fin m => Ls j x).take (i.val + 1)).all id
    refine ⟨Ds, fun i => inNP_prefix_and Ls hLs i.val i.isLt, ?_, fun x => ?_⟩
    · intro i j hij x hj
      simp only [Ds, List.all_eq_true, id_eq] at hj ⊢
      intro b hb
      apply hj b
      have htake : (List.ofFn fun t : Fin m => Ls t x).take (i.val + 1) =
          ((List.ofFn fun t : Fin m => Ls t x).take (j.val + 1)).take (i.val + 1) := by
        rw [List.take_take, Nat.min_eq_left (Nat.succ_le_succ hij)]
      rw [htake] at hb
      exact List.mem_of_mem_take hb
    · rw [hL x, bhEval_prefix_and]
      have heq_list : (List.ofFn fun i : Fin (List.ofFn fun j : Fin m => Ls j x).length =>
          ((List.ofFn fun j : Fin m => Ls j x).take (i.val + 1)).all id) =
          List.ofFn fun i : Fin m => Ds i x := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp [Ds]
      rw [heq_list]
      apply bhEval_eq_count_mod_two_of_antitone
      intro i j hi hj hij hval
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn] at hval ⊢
      simp only [Ds, List.all_eq_true, id_eq] at hval ⊢
      intro b hb
      apply hval b
      have htake : (List.ofFn fun t : Fin m => Ls t x).take (i + 1) =
          ((List.ofFn fun t : Fin m => Ls t x).take (j + 1)).take (i + 1) := by
        rw [List.take_take, Nat.min_eq_left (Nat.succ_le_succ hij)]
      rw [htake] at hb
      exact List.mem_of_mem_take hb
  · rintro ⟨Ds, hDs, hmono, hL⟩
    refine ⟨Ds, hDs, fun x => ?_⟩
    rw [hL x]
    symm
    apply bhEval_eq_count_mod_two_of_antitone
    intro i j hi hj hij hval
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn] at hval ⊢
    exact hmono ⟨i, hi⟩ ⟨j, hj⟩ hij x hval

/-- Monotonicity of `BH_m(NP^A)` in `m`. -/
theorem inBH_mono {A : Oracle} {m₁ m₂ : Nat} (hm : m₁ ≤ m₂) {L : Lang}
    (h : InBH A m₁ L) : InBH A m₂ L := by
  rw [beigel91_bh_iff_decreasing_chain] at h ⊢
  rcases h with ⟨Ds, hDs, hmono, hL⟩
  let Ds' : Fin m₂ → Lang := fun i x => if hi : i.val < m₁ then Ds ⟨i.val, hi⟩ x else false
  refine ⟨Ds', ?_, ?_, fun x => ?_⟩
  · intro i
    by_cases hi : i.val < m₁
    · have heq : Ds' i = Ds ⟨i.val, hi⟩ := by funext x; simp [Ds', hi]
      rw [heq]; exact hDs ⟨i.val, hi⟩
    · have heq : Ds' i = fun _ => false := by funext x; simp [Ds', hi]
      rw [heq]; exact inP_subset_inNP A ⟨progConstBool false, fun _ => rfl⟩
  · intro i j hij x hj
    by_cases hj1 : j.val < m₁
    · have hi1 : i.val < m₁ := lt_of_le_of_lt hij hj1
      simp only [Ds', hi1, hj1, ↓reduceDIte] at hj ⊢
      exact hmono ⟨i.val, hi1⟩ ⟨j.val, hj1⟩ hij x hj
    · simp [Ds', hj1] at hj
  · rw [hL x]
    congr 2
    have hsplit : (List.ofFn fun i : Fin m₂ => Ds' i x) =
        (List.ofFn fun i : Fin m₁ => Ds i x) ++ List.replicate (m₂ - m₁) false := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp only [List.length_ofFn] at h1
        by_cases hi : i < m₁
        · have hlt_len : i < (List.ofFn fun j : Fin m₁ => Ds j x).length := by simpa using hi
          simp [Ds', hi, List.getElem_append_left hlt_len]
        · have hge : (List.ofFn fun j : Fin m₁ => Ds j x).length ≤ i := by simp; omega
          rw [List.getElem_append_right hge]
          simp [Ds', hi]
    rw [hsplit, List.count_append, List.count_replicate]
    simp

/-- **`BH_m(NP^A) ⊆ P^{NP^A_{||}[m]}`:** Every `BH_m(NP^A)` language is decided by `m`
parallel queries to `NP^A`. -/
theorem beigel91_bh_subset_parallel {A : Oracle} {m : Nat} {L : Lang}
    (h : InBH A m L) : InPParallelNP A m L := by
  rw [beigel91_bh_iff_decreasing_chain] at h
  rcases h with ⟨Ds, hDs, hmono, hL⟩
  rw [beigel91_parallel_iff_mind_change]
  exact ⟨fun _ => false, Ds, ⟨progConstBool false, fun _ => rfl⟩, hDs, hmono, fun x => by
    simp [hL x]⟩

/-- **`co-BH_m(NP^A) ⊆ P^{NP^A_{||}[m]}`.** -/
theorem beigel91_cobh_subset_parallel {A : Oracle} {m : Nat} {L : Lang}
    (h : InCoBH A m L) : InPParallelNP A m L := by
  have hc := inPParallelNP_compl (beigel91_bh_subset_parallel h)
  simpa using hc

/-- **`P^{NP^A_{||}[m]} ⊆ BH_{m + 1}(NP^A)`:**
Using `MindChange_m(NP^A)`, shifting the monotone chain by `1` whenever `g₀(x) = true`
represents any `m`-parallel-query language as a `(m + 1)`-level decreasing `NP^A` chain. -/
theorem beigel91_parallel_subset_bh_succ {A : Oracle} {m : Nat} {L : Lang}
    (h : InPParallelNP A m L) : InBH A (m + 1) L := by
  rw [beigel91_parallel_iff_mind_change] at h
  rcases h with ⟨g0, Ms, ⟨gP, hgP⟩, hMs, hmono, hL⟩
  rw [beigel91_bh_iff_decreasing_chain]
  -- Define `Ds j x`: if `g0 x = true`, check `j = 0 ∨ Ms (j - 1) x`; if `g0 x = false`, check `j < m ∧ Ms j x`!
  let Ds : Fin (m + 1) → Lang := fun j x =>
    if g0 x then
      if hj : j.val = 0 then true else Ms ⟨j.val - 1, by omega⟩ x
    else
      if hj : j.val < m then Ms ⟨j.val, hj⟩ x else false
  have hDs_inNP : ∀ j : Fin (m + 1), InNP A (Ds j) := by
    intro j
    have hg0_np : InNP A g0 := inP_subset_inNP A (inPBase_subset_inP A ⟨gP, hgP⟩)
    have hng0_np : InNP A (fun x => !g0 x) :=
      inP_subset_inNP A (inPBase_subset_inP A ⟨progNot gP, fun x => by simp [hgP]⟩)
    let Ltrue : Lang := fun x =>
      g0 x && (if hj : j.val = 0 then true else Ms ⟨j.val - 1, by omega⟩ x)
    let Lfalse : Lang := fun x =>
      (!g0 x) && (if hj : j.val < m then Ms ⟨j.val, hj⟩ x else false)
    have hLt : InNP A Ltrue := by
      by_cases hj0 : j.val = 0
      · have heq : Ltrue = g0 := by funext x; simp [Ltrue, hj0]
        rw [heq]; exact hg0_np
      · have heq : Ltrue = fun x => g0 x && Ms ⟨j.val - 1, by omega⟩ x := by
          funext x; simp [Ltrue, hj0]
        rw [heq]; exact inNP_and hg0_np (hMs _)
    have hLf : InNP A Lfalse := by
      by_cases hjm : j.val < m
      · have heq : Lfalse = fun x => (!g0 x) && Ms ⟨j.val, hjm⟩ x := by
          funext x; simp [Lfalse, hjm]
        rw [heq]; exact inNP_and hng0_np (hMs _)
      · have heq : Lfalse = fun _ => false := by funext x; simp [Lfalse, hjm]
        rw [heq]; exact inP_subset_inNP A ⟨progConstBool false, fun _ => rfl⟩
    have hDs_eq : Ds j = fun x => Ltrue x || Lfalse x := by
      funext x
      cases hgx : g0 x <;> simp [Ds, Ltrue, Lfalse, hgx]
    rw [hDs_eq]
    exact inNP_or hLt hLf
  have hDs_mono : ∀ i j : Fin (m + 1), i ≤ j → ∀ x, Ds j x = true → Ds i x = true := by
    intro i j hij x hj
    cases hgx : g0 x
    · simp only [Ds, hgx, Bool.false_eq_true, ↓reduceIte] at hj ⊢
      split_ifs at hj with hjm
      have him : i.val < m := lt_of_le_of_lt hij hjm
      simp only [him, ↓reduceDIte]
      exact hmono ⟨i.val, him⟩ ⟨j.val, hjm⟩ hij x hj
    · simp only [Ds, hgx, ↓reduceIte] at hj ⊢
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · have hj0 : j.val ≠ 0 := by omega
        simp only [hj0, ↓reduceDIte] at hj
        simp only [hi0, ↓reduceDIte]
        exact hmono ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by simp [Fin.le_def]; omega) x hj
  refine ⟨Ds, hDs_inNP, hDs_mono, fun x => ?_⟩
  rw [hL x]
  cases hgx : g0 x
  · have hlist : (List.ofFn fun j : Fin (m + 1) => Ds j x) =
        (List.ofFn fun i : Fin m => Ms i x) ++ [false] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      congr 1
      · apply List.ext_getElem
        · simp
        · intro i h1 _
          simp only [List.length_ofFn] at h1
          simp [Ds, hgx]
      · simp [Ds, hgx]
    rw [hlist, List.count_append]
    simp
  · have hlist : (List.ofFn fun j : Fin (m + 1) => Ds j x) =
        true :: (List.ofFn fun i : Fin m => Ms i x) := by
      rw [List.ofFn_succ]
      congr 1
      · simp [Ds, hgx]
      · apply List.ext_getElem
        · simp
        · intro i h1 _
          simp only [List.length_ofFn] at h1
          simp [Ds, hgx]
    rw [hlist, List.count_cons]
    simp only [beq_self_eq_true, ↓reduceIte, Bool.true_xor]
    rcases Nat.mod_two_eq_zero_or_one ((List.ofFn fun i : Fin m => Ms i x).count true) with h0 | h1
    · simp [Nat.add_mod, h0]
    · simp [Nat.add_mod, h1]

/-- **`P^{NP^A_{||}[m]} ⊆ co-BH_{m + 1}(NP^A)`.** -/
theorem beigel91_parallel_subset_cobh_succ {A : Oracle} {m : Nat} {L : Lang}
    (h : InPParallelNP A m L) : InCoBH A (m + 1) L :=
  beigel91_parallel_subset_bh_succ (inPParallelNP_compl h)

/-- **Beigel (1991) Exact Query–Boolean Hierarchy Interleaving (`beigel91_bh_interleaving`):**
For every oracle `A`, every `k : Nat`, and every language `L`:
1. `BH_{2^k - 1}(NP^A) ⊆ P^{NP^A[k]}` (and `co-BH_{2^k - 1}(NP^A) ⊆ P^{NP^A[k]}`), and
2. `P^{NP^A[k]} ⊆ BH_{2^k}(NP^A) ∩ co-BH_{2^k}(NP^A)`. -/
theorem beigel91_bh_interleaving (A : Oracle) (k : Nat) (L : Lang) :
    (InBH A (2 ^ k - 1) L → InPAdaptiveNP A k L) ∧
    (InCoBH A (2 ^ k - 1) L → InPAdaptiveNP A k L) ∧
    (InPAdaptiveNP A k L → InBH A (2 ^ k) L ∧ InCoBH A (2 ^ k) L) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hsub : (2 ^ k - 1) + 1 = 2 ^ k := Nat.sub_add_cancel h1
  refine ⟨fun h => (beigel91_adaptive_iff_parallel_all_k A k L).mpr (beigel91_bh_subset_parallel h),
    fun h => (beigel91_adaptive_iff_parallel_all_k A k L).mpr (beigel91_cobh_subset_parallel h),
    fun h => ?_⟩
  have hp := (beigel91_adaptive_iff_parallel_all_k A k L).mp h
  rw [← hsub]
  exact ⟨beigel91_parallel_subset_bh_succ hp, beigel91_parallel_subset_cobh_succ hp⟩

/-! ## Section 5: Upward Collapse of the Boolean Hierarchy and Bounded-Query Hierarchy -/

/-- One-step upward collapse of `BH`: if `BH_m(NP^A) ⊆ co-BH_m(NP^A)` (`m ≥ 1`), then
`BH_{m + 1}(NP^A) ⊆ BH_m(NP^A)`. -/
theorem beigel91_bh_collapse_step {A : Oracle} {m : Nat} (hm : 1 ≤ m)
    (hcoll : ∀ L, InBH A m L → InCoBH A m L) {L : Lang} (hL : InBH A (m + 1) L) :
    InBH A m L := by
  rcases hL with ⟨Ls, hLs, hLeq⟩
  let R : Lang := fun x => bhEval (List.ofFn fun i : Fin m => Ls i.succ x)
  have hR_bh : InBH A m R := ⟨fun i => Ls i.succ, fun i => hLs i.succ, fun _ => rfl⟩
  have hnR_bh : InBH A m (fun x => !R x) := hcoll R hR_bh
  rcases hnR_bh with ⟨Ms, hMs, hnReq⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  let Ks : Fin (m' + 1) → Lang := fun i =>
    if hi : i.val = 0 then (fun x => Ls 0 x && Ms 0 x) else Ms i
  have hKs_inNP : ∀ i : Fin (m' + 1), InNP A (Ks i) := by
    intro i
    by_cases hi : i.val = 0
    · have heq : Ks i = fun x => Ls 0 x && Ms 0 x := by funext x; simp only [Ks, hi, ↓reduceDIte]
      rw [heq]; exact inNP_and (hLs 0) (hMs 0)
    · have heq : Ks i = Ms i := by funext x; simp only [Ks, hi, ↓reduceDIte]
      rw [heq]; exact hMs i
  refine ⟨Ks, hKs_inNP, fun x => ?_⟩
  have h1 : L x = (Ls 0 x && (!R x)) := by
    rw [hLeq x, List.ofFn_succ, bhEval]
  have h2 : (!R x) = (Ms 0 x && !(bhEval (List.ofFn fun i : Fin m' => Ms i.succ x))) := by
    have hx := hnReq x
    dsimp only at hx
    rw [hx, List.ofFn_succ, bhEval]
  rw [h1, h2, List.ofFn_succ, bhEval]
  have hks0 : Ks 0 x = (Ls 0 x && Ms 0 x) := by simp [Ks]
  have hks_tail : (List.ofFn fun i : Fin m' => Ks i.succ x) =
      (List.ofFn fun i : Fin m' => Ms i.succ x) := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp [Ks]
  rw [hks0, hks_tail, Bool.and_assoc]

/-- **Upward Collapse Theorem for the Boolean Hierarchy (`beigel91_bh_upward_collapse_of_compl`):**
If `BH_m(NP^A) ⊆ co-BH_m(NP^A)` for some `m ≥ 1`, then for EVERY `r ≥ m`,
`BH_r(NP^A) ⊆ BH_m(NP^A)` and `co-BH_r(NP^A) ⊆ BH_m(NP^A)`. -/
theorem beigel91_bh_upward_collapse_of_compl {A : Oracle} {m : Nat} (hm : 1 ≤ m)
    (hcoll : ∀ L, InBH A m L → InCoBH A m L) :
    ∀ r ≥ m, ∀ L, (InBH A r L → InBH A m L) ∧ (InCoBH A r L → InBH A m L) := by
  have hbh : ∀ r ≥ m, ∀ L, InBH A r L → InBH A m L := by
    intro r hr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    induction d with
    | zero => intro L hL; simpa using hL
    | succ t ih =>
      intro L hL
      have hprev : InBH A (m + t) L := by
        -- Apply step collapse using `BH_{m+t} ⊆ BH_m ⊆ coBH_m ⊆ coBH_{m+t}`
        have hcoll_t : ∀ L', InBH A (m + t) L' → InCoBH A (m + t) L' := by
          intro L' hL'
          exact inBH_mono (Nat.le_add_right m t) (hcoll L' (ih (Nat.le_add_right m t) L' hL'))
        exact beigel91_bh_collapse_step (by omega) hcoll_t hL
      exact ih (Nat.le_add_right m t) L hprev
  intro r hr L
  refine ⟨hbh r hr L, fun hco => ?_⟩
  have hcompl_m : InBH A m (fun x => !L x) := hbh r hr (fun x => !L x) hco
  have hco_m : InCoBH A m (fun x => !L x) := hcoll (fun x => !L x) hcompl_m
  simpa [InCoBH] using hco_m

/-- **Beigel (1991) Bounded-Query Collapse Theorem (`beigel91_query_collapse_implies_bh_collapse`):**
If `P^{NP^A[k + 1]} ⊆ P^{NP^A[k]}` for some `k ≥ 1`, then:
1. `BH_{2^k}(NP^A) ⊆ co-BH_{2^k}(NP^A)`,
2. the entire Boolean hierarchy collapses to `BH_{2^k}(NP^A)` (`∀ r ≥ 2^k, BH_r(NP^A) ⊆ BH_{2^k}(NP^A)`), and
3. the entire constant-query hierarchy collapses to `P^{NP^A[k]}` (`∀ j, P^{NP^A[j]} ⊆ P^{NP^A[k]}`). -/
theorem beigel91_query_collapse_implies_bh_collapse {A : Oracle} {k : Nat} (hk : 1 ≤ k)
    (hcoll : ∀ L, InPAdaptiveNP A (k + 1) L → InPAdaptiveNP A k L) :
    (∀ L, InBH A (2 ^ k) L → InCoBH A (2 ^ k) L) ∧
    (∀ r ≥ 2 ^ k, ∀ L, InBH A r L → InBH A (2 ^ k) L) ∧
    (∀ j : Nat, ∀ L, InPAdaptiveNP A j L → InPAdaptiveNP A k L) := by
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have h2k_le : 2 ^ k ≤ 2 ^ (k + 1) - 1 := by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  have hbh_co : ∀ L, InBH A (2 ^ k) L → InCoBH A (2 ^ k) L := by
    intro L hL
    have h1 : InBH A (2 ^ (k + 1) - 1) L := inBH_mono h2k_le hL
    have h2 : InPAdaptiveNP A (k + 1) L := (beigel91_bh_interleaving A (k + 1) L).1 h1
    have h3 : InPAdaptiveNP A k L := hcoll L h2
    exact ((beigel91_bh_interleaving A k L).2.2 h3).2
  have hup := beigel91_bh_upward_collapse_of_compl h2k_pos hbh_co
  refine ⟨hbh_co, fun r hr L hL => (hup r hr L).1 hL, fun j L hj => ?_⟩
  by_cases hjk : j ≤ k
  · exact inPAdaptiveNP_mono hjk hj
  · have h2le : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : InBH A (2 ^ j) L := ((beigel91_bh_interleaving A j L).2.2 hj).1
    have h2 : InBH A (2 ^ k) L := (hup (2 ^ j) h2le L).1 h1
    have h3 : InBH A (2 ^ (k + 1) - 1) L := inBH_mono h2k_le h2
    exact hcoll L ((beigel91_bh_interleaving A (k + 1) L).1 h3)

end PNP.Beigel91
