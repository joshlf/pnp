/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MVW99HalfExponentialFunctionsCore

/-!
# Exponential-Hierarchy Circuit Lower Bounds and MVW99 Win-Win Theorems

This module develops the Shannon counting, scaled Kannan diagonalization, downward self-reduction,
scaled Karp–Lipton collapse, and half-exponential win-win circuit lower bounds for
Peter Bro Miltersen, N. V. Vinodchandran, and Osamu Watanabe,
*"Super-Polynomial Versus Half-Exponential Circuit Size in the Exponential Hierarchy"*,
in *5th Annual International Conference on Computing and Combinatorics (COCOON '99)*,
LNCS 1627, pp. 210–220, Springer, 1999 (`doi:10.1007/3-540-48686-0_21`; technical report
BRICS RS-99-46, `doi:10.7146/brics.v6i46.20116`).

## Main Components

1. **Constructive Shannon Counting and Lexicographically First Hard Truth Tables (`Section 1`):**
   Enumerates all `m`-input fan-in-2 Boolean circuits of size `≤ s` via `encodeCircuit`/`decodeCircuit`,
   proves `(coveredTables m s).length ≤ 2 ^ (circuitEncLen m s)`, and constructs `lexFirstHardTT m s`
   without `Classical.choice`, proving exact hardness, lexicographic minimality, and uniqueness
   (`lexFirstHardTT_spec`, `lexFirstHardTT_unique_char`) whenever `circuitEncLen m s < 2 ^ m`.
2. **Unconditional Full-Exponential Lower Bound in `Δ_3^E = E^{Σ_2^P}` (`Section 2`):**
   Defines the concrete `Σ_2^P` prefix-extension oracle `hardPrefixOracle` (`hardPrefixOracle_inSigma2P`)
   and builds an explicit clocked `OracleProg` computing the lexicographically first
   `SIZE(2 ^ n / (32 * (n + 1)))`-hard truth table bit-by-bit in `2 ^ {O(n)}` time, proving
   unconditionally `mvw99_delta3E_full_exponential_lb`:
   `∃ L, InDelta3E L ∧ ∀ n ≥ 10, ¬ HasCircuitSize L n (2 ^ n / (32 * (n + 1)))`.
3. **Scaled Karp–Lipton Collapse via `CNF-SAT` and `CircuitMatchPrefix` (`Section 3`):**
   - Concrete `CNF-SAT` formulas (`CNFFormula`, `evalCNF`, `substCNF`, `cnfSatLang`) and explicit
     downward self-reduction `cnfSelfReduce` with unconditional soundness (`cnfSelfReduce_sound`),
     completeness (`cnfSelfReduce_complete`), and scaled `Π_2`-CNF collapse
     (`scaled_karp_lipton_pi2_cnf_collapse`) under `InSize cnfSatLang f`.
   - Concrete prefix-extension circuit-synthesis language `circuitMatchPrefixLang ∈ NP ∩ E`
     (`circuitMatchPrefixLang_inNP`, `circuitMatchPrefixLang_inE`) with downward self-reduction
     `circuitSelfReduce`, unconditional soundness (`circuitSelfReduce_sound`), and completeness
     (`circuitSelfReduce_complete`).
4. **Flagship MVW99 Win-Win Lower Bounds (`Section 4`):**
   - **Unconditional Parametric Win-Win (`mvw99_parametric_s2E_win_win`):**
     For any `E`-time constructible sub-exponential `g` and any `f` whose evaluation at
     `diagQueryWidth` fits in `2 ^ {O(n)}`, either `circuitMatchPrefixLang ∈ NP ∩ E` fails
     `SIZE(f)` or `lexDiagLang g ∈ S_2^E ⊆ Σ_2^E ∩ Π_2^E` fails `i.o.-SIZE(g)`.
   - **Unconditional `E`-Scale Half-Exponential Lower Bound (`mvw99_s2E_sigma2E_halfExpE_lb`):**
     `∃ L, InS2E L ∧ InSigma2E L ∧ InPi2E L ∧ ¬ InSize L halfExpE` (super-polynomial,
     super-quasipolynomial, sub-exponential).
   - **Unconditional `EXP`-Scale Exact `halfExp` Lower Bound (`mvw99_s2EXP_sigma2EXP_halfExp_lb`):**
     `∃ L, InS2EXP L ∧ InSigma2EXP L ∧ InPi2EXP L ∧ ¬ InSize L halfExp` (with exact functional
     square root `halfExp (halfExp n) = 2 ^ n`).
   - **Parameterized `Δ_2^E = E^{NP}` and `MA_E` Win-Wins (`mvw99_delta2E_and_maE_win_win`):**
     States explicit collapse hypotheses (`Delta2ECollapseHyp`, `MAECollapseHyp`) reflecting the
     learning / interactive-proof collapses for `E^{NP}` and `MA_E`, proves both win-wins, and
     documents honestly that unconditional `E^{NP} ⊄ P/poly` remains open in complexity theory.
-/

set_option autoImplicit false

namespace PNP.MVW99

/-! ## Section 1: Constructive Shannon Counting and Lexicographically First Hard Truth Tables -/

/-- List of all `2 ^ m`-bit truth tables realized by well-formed `m`-input circuits of size `≤ s`. -/
def coveredTables (m s : ℕ) : List Word :=
  (wordsOfLen (circuitEncLen m s)).filterMap fun w =>
    (decodeCircuit m s w).map BoolCircuit.truthTable

/-- Upper bound `(coveredTables m s).length ≤ 2 ^ (circuitEncLen m s)`. -/
theorem coveredTables_length_le (m s : ℕ) :
    (coveredTables m s).length ≤ 2 ^ circuitEncLen m s := by
  unfold coveredTables
  calc ((wordsOfLen (circuitEncLen m s)).filterMap _).length
      ≤ (wordsOfLen (circuitEncLen m s)).length := List.length_filterMap_le _ _
    _ = 2 ^ circuitEncLen m s := wordsOfLen_length _

/-- Membership in `coveredTables m s` is exact computability by a well-formed `m`-input circuit
of size `≤ s`. -/
theorem mem_coveredTables_iff (m s : ℕ) (T : Word) :
    T ∈ coveredTables m s ↔
      ∃ C : BoolCircuit, C.WellFormed ∧ C.numInputs = m ∧ C.size ≤ s ∧ C.truthTable = T := by
  unfold coveredTables
  simp only [List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨w, _, C, hdec, rfl⟩
    obtain ⟨hwf, hnum, hsz⟩ := decodeCircuit_spec hdec
    exact ⟨C, hwf, hnum, hsz, rfl⟩
  · rintro ⟨C, hwf, hnum, hsz, rfl⟩
    refine ⟨encodeCircuit m s C, (mem_wordsOfLen_iff _ _).mpr (encodeCircuit_length m s C),
      C, decodeCircuit_encodeCircuit hwf hnum hsz, rfl⟩

/-- Choice-free finite pigeonhole principle: if `xs` has no duplicates and `ys.length < xs.length`,
then some element of `xs` does not belong to `ys`. -/
theorem exists_not_mem_of_nodup_length_lt {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → ys.length < xs.length → ∃ x ∈ xs, x ∉ ys
  | [], _, _, hlt => by simp at hlt
  | x :: xs, ys, hnd, hlt => by
      by_cases hx : x ∈ ys
      · have hsub : (ys.erase x).length < xs.length := by
          have hlen := List.length_erase_of_mem hx
          have hypos : 1 ≤ ys.length := List.length_pos_of_mem hx
          simp only [List.length_cons] at hlt
          omega
        obtain ⟨z, hz_mem, hz_not⟩ :=
          exists_not_mem_of_nodup_length_lt (List.nodup_cons.mp hnd).2 hsub
        have hzx : z ≠ x := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hz_mem)
        refine ⟨z, List.mem_cons_of_mem x hz_mem, fun hzy => hz_not ?_⟩
        exact (List.mem_erase_of_ne hzx).mpr hzy
      · exact ⟨x, List.mem_cons_self .., hx⟩

/-- Every `find?` on a list containing a matching element succeeds (`isSome = true`). -/
theorem find?_isSome_of_exists {α : Type} {xs : List α} {p : α → Bool}
    (hex : ∃ x ∈ xs, p x = true) : (xs.find? p).isSome = true := by
  induction xs with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons a rest ih =>
      simp only [List.find?_cons]
      cases hpa : p a with
      | true => rfl
      | false =>
          rcases hex with ⟨x, hx, hpx⟩
          rcases List.mem_cons.mp hx with rfl | hmem
          · rw [hpa] at hpx; cases hpx
          · exact ih ⟨x, hmem, hpx⟩

/-- Constructive (choice-free) lexicographically first `2 ^ m`-bit truth table not computable by
any well-formed `m`-input circuit of size `≤ s`. -/
def lexFirstHardTT (m s : ℕ) : Word :=
  ((wordsOfLen (2 ^ m)).find? fun T => !(coveredTables m s).contains T).getD
    (List.replicate (2 ^ m) false)

/-- Strict counting condition `circuitEncLen m s < 2 ^ m` guarantees `find?` succeeds. -/
theorem lexFirstHardTT_find?_isSome {m s : ℕ} (hcnt : circuitEncLen m s < 2 ^ m) :
    ((wordsOfLen (2 ^ m)).find? fun T => !(coveredTables m s).contains T).isSome = true := by
  have hlt : (coveredTables m s).length < (wordsOfLen (2 ^ m)).length := by
    rw [wordsOfLen_length]
    exact lt_of_le_of_lt (coveredTables_length_le m s)
      (Nat.pow_lt_pow_right (by decide : 1 < 2) hcnt)
  obtain ⟨T, hT_mem, hT_not⟩ := exists_not_mem_of_nodup_length_lt (wordsOfLen_nodup (2 ^ m)) hlt
  refine find?_isSome_of_exists ⟨T, hT_mem, ?_⟩
  cases hct : (coveredTables m s).contains T with
  | false => rfl
  | true => exact absurd (List.contains_iff_mem.mp hct) hT_not

/-- On a duplicate-free list `xs`, every element strictly preceding the `find?` hit fails `p`. -/
theorem find?_eq_some_preceding_nodup {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {a : α}, xs.Nodup → xs.find? p = some a →
      ∀ (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length),
        i < j → xs[j] = a → p xs[i] = false
  | [], _, _, h => by simp at h
  | x :: rest, a, hnd, h => by
      simp only [List.find?_cons] at h
      cases hpx : p x with
      | true =>
          rw [hpx] at h
          cases h
          intro i j hi hj hij hxj
          cases j with
          | zero => omega
          | succ j' =>
              have hj' : j' < rest.length := by simp at hj; omega
              have hmem : x ∈ rest := by
                have hget : (x :: rest)[j' + 1] = rest[j'] := rfl
                rw [hget] at hxj
                rw [← hxj]
                exact List.getElem_mem hj'
              exact absurd hmem (List.nodup_cons.mp hnd).1
      | false =>
          rw [hpx] at h
          intro i j hi hj hij hxj
          cases j with
          | zero => omega
          | succ j' =>
              cases i with
              | zero => simpa using hpx
              | succ i' =>
                  exact find?_eq_some_preceding_nodup (List.nodup_cons.mp hnd).2 h i' j'
                    (by simp at hi; omega) (by simp at hj; omega) (by omega) (by simpa using hxj)

/-- **Constructive Shannon Specification (`lexFirstHardTT_spec`):**
Whenever `circuitEncLen m s < 2 ^ m`, `T := lexFirstHardTT m s` satisfies:
1. `T.length = 2 ^ m`,
2. No well-formed `m`-input circuit of size `≤ s` has truth table `T`, and
3. Every `2 ^ m`-bit truth table `T'` lexicographically smaller than `T` IS computed by some
   well-formed `m`-input circuit of size `≤ s`. -/
theorem lexFirstHardTT_spec {m s : ℕ} (hcnt : circuitEncLen m s < 2 ^ m) :
    (lexFirstHardTT m s).length = 2 ^ m ∧
    (∀ C : BoolCircuit, C.WellFormed → C.numInputs = m → C.size ≤ s →
      C.truthTable ≠ lexFirstHardTT m s) ∧
    (∀ T' : Word, T'.length = 2 ^ m → wordLexLt T' (lexFirstHardTT m s) = true →
      ∃ C : BoolCircuit, C.WellFormed ∧ C.numInputs = m ∧ C.size ≤ s ∧ C.truthTable = T') := by
  have his := lexFirstHardTT_find?_isSome hcnt
  obtain ⟨T, hfind⟩ := Option.isSome_iff_exists.mp his
  have hTeq : lexFirstHardTT m s = T := by
    unfold lexFirstHardTT; rw [hfind]; rfl
  rw [hTeq]
  have hT_mem : T ∈ wordsOfLen (2 ^ m) := List.mem_of_find?_eq_some hfind
  have hT_len : T.length = 2 ^ m := (mem_wordsOfLen_iff (2 ^ m) T).mp hT_mem
  have hT_pred : (!(coveredTables m s).contains T) = true :=
    List.find?_some (p := fun T => !(coveredTables m s).contains T) hfind
  have hT_not : T ∉ coveredTables m s := by
    intro hmem
    have hct : (coveredTables m s).contains T = true := List.contains_iff_mem.mpr hmem
    rw [hct] at hT_pred; cases hT_pred
  refine ⟨hT_len, fun C hwf hnum hsz heq => hT_not ((mem_coveredTables_iff m s T).mpr
    ⟨C, hwf, hnum, hsz, heq⟩), fun T' hT'_len hlex => ?_⟩
  have hidx_lt : wordIndex T' < wordIndex T :=
    (wordLexLt_iff_wordIndex_lt (hT'_len.trans hT_len.symm)).mp hlex
  have hi : wordIndex T' < (wordsOfLen (2 ^ m)).length := by
    rw [wordsOfLen_length, ← hT'_len]; exact wordIndex_lt T'
  have hj : wordIndex T < (wordsOfLen (2 ^ m)).length := by
    rw [wordsOfLen_length, ← hT_len]; exact wordIndex_lt T
  have hprec := find?_eq_some_preceding_nodup (wordsOfLen_nodup (2 ^ m)) hfind
    (wordIndex T') (wordIndex T) hi hj hidx_lt (wordsOfLen_getElem_wordIndex (2 ^ m) T hT_len)
  rw [wordsOfLen_getElem_wordIndex (2 ^ m) T' hT'_len] at hprec
  have hct' : (coveredTables m s).contains T' = true := by
    cases hc : (coveredTables m s).contains T' with
    | true => rfl
    | false => rw [hc] at hprec; cases hprec
  exact (mem_coveredTables_iff m s T').mp (List.contains_iff_mem.mp hct')

/-- **Uniqueness Characterization of `lexFirstHardTT`:**
Under `circuitEncLen m s < 2 ^ m`, a word `T` equals `lexFirstHardTT m s` iff `|T| = 2 ^ m`,
`T` is not computed by any size-`≤ s` circuit, and every `T' <_{lex} T` of length `2 ^ m` is. -/
theorem lexFirstHardTT_unique_char {m s : ℕ} (hcnt : circuitEncLen m s < 2 ^ m) (T : Word) :
    T = lexFirstHardTT m s ↔
      T.length = 2 ^ m ∧
      (∀ C : BoolCircuit, C.WellFormed → C.numInputs = m → C.size ≤ s → C.truthTable ≠ T) ∧
      (∀ T' : Word, T'.length = 2 ^ m → wordLexLt T' T = true →
        ∃ C : BoolCircuit, C.WellFormed ∧ C.numInputs = m ∧ C.size ≤ s ∧ C.truthTable = T') := by
  obtain ⟨hL_len, hL_hard, hL_min⟩ := lexFirstHardTT_spec hcnt
  constructor
  · rintro rfl; exact ⟨hL_len, hL_hard, hL_min⟩
  · rintro ⟨hT_len, hT_hard, hT_min⟩
    by_contra hne
    rcases wordLexLt_trichotomy (hT_len.trans hL_len.symm) hne with hlt | hgt
    · obtain ⟨C, hwf, hnum, hsz, hct⟩ := hL_min T hT_len hlt
      exact hT_hard C hwf hnum hsz hct
    · obtain ⟨C, hwf, hnum, hsz, hct⟩ := hT_min (lexFirstHardTT m s) hL_len hgt
      exact hL_hard C hwf hnum hsz hct

/-- Evaluating a `2 ^ m`-bit truth table `T` on all `m`-bit inputs recovers `T`. -/
theorem map_evalTable_eq {m : ℕ} {T : Word} (hT : T.length = 2 ^ m) :
    (wordsOfLen m).map (evalTable m T) = T := by
  apply List.ext_getElem
  · simp [hT]
  · intro i h1 h2
    simp only [List.getElem_map, evalTable]
    have hlen_w : ((wordsOfLen m)[i]'(by simpa using h1)).length = m :=
      (mem_wordsOfLen_iff m _).mp (List.getElem_mem _)
    rw [List.take_of_length_le (le_of_eq hlen_w), wordIndex_wordsOfLen_getElem m i (by simpa using h1)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- Direct circuit lower bound on `n`-bit inputs from embedding `lexFirstHardTT m (s + 1)` on the
`m`-bit prefix (`m ≤ n`). -/
theorem not_hasCircuitSize_of_lexFirstHardTT {L : Lang} {n m s : ℕ}
    (hm : m ≤ n) (hcnt : circuitEncLen m (s + 1) < 2 ^ m)
    (hagree : ∀ x : Word, x.length = n → L x = evalTable m (lexFirstHardTT m (s + 1)) x) :
    ¬ HasCircuitSize L n s := by
  rintro ⟨C, hsz, hwf, hnum, hev⟩
  let D := projectPrefixCircuit m C
  have hD_wf : D.WellFormed := projectPrefixCircuit_wellFormed (hnum ▸ hm) hwf
  have hD_sz : D.size ≤ s + 1 := by simp [D]; omega
  have hD_tt : D.truthTable = lexFirstHardTT m (s + 1) := by
    have hlenT := (lexFirstHardTT_spec hcnt).1
    rw [← map_evalTable_eq hlenT]
    unfold BoolCircuit.truthTable
    simp only [D, projectPrefixCircuit]
    apply List.map_congr_left
    intro z hz
    have hz_len : z.length = m := (mem_wordsOfLen_iff m z).mp hz
    have heval := projectPrefixCircuit_eval (hnum ▸ hm) hwf z hz_len
    dsimp only [projectPrefixCircuit] at heval
    rw [heval]
    have hx_len : (z ++ List.replicate (C.numInputs - m) false).length = n := by
      simp [hz_len, hnum]; omega
    rw [hev _ hx_len, hagree _ hx_len]
    unfold evalTable
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (le_of_eq hz_len)]
  exact (lexFirstHardTT_spec hcnt).2.1 D hD_wf rfl hD_sz hD_tt

/-- Exact `n = m` variant (saves the `+ 1` projection gate when diagonalizing on all `n` bits). -/
theorem not_hasCircuitSize_of_lexFirstHardTT_eq {L : Lang} {n s : ℕ}
    (hcnt : circuitEncLen n s < 2 ^ n)
    (hagree : ∀ x : Word, x.length = n → L x = evalTable n (lexFirstHardTT n s) x) :
    ¬ HasCircuitSize L n s := by
  rintro ⟨C, hsz, hwf, hnum, hev⟩
  have hC_tt : C.truthTable = lexFirstHardTT n s := by
    have hlenT := (lexFirstHardTT_spec hcnt).1
    rw [← map_evalTable_eq hlenT]
    unfold BoolCircuit.truthTable
    rw [hnum]
    apply List.map_congr_left
    intro z hz
    have hz_len : z.length = n := (mem_wordsOfLen_iff n z).mp hz
    rw [hev z hz_len, hagree z hz_len]
  exact (lexFirstHardTT_spec hcnt).2.1 C hwf hnum hsz hC_tt

/-- Quantitative counting bound for `diagPrefixBits s`:
`circuitEncLen (diagPrefixBits s) (s + 1) < 2 ^ (diagPrefixBits s)` for every `s : ℕ`. -/
theorem circuitEncLen_lt_two_pow_diagPrefixBits (s : ℕ) :
    circuitEncLen (diagPrefixBits s) (s + 1) < 2 ^ diagPrefixBits s := by
  set m := diagPrefixBits s
  set K := 32 * (s + 2) * (Nat.log2 (s + 2) + 4)
  have hK_pos : 1 ≤ K := by
    have h1 : 1 ≤ 32 * (s + 2) := by omega
    have h2 : 1 ≤ Nat.log2 (s + 2) + 4 := by omega
    calc 1 = 1 * 1 := rfl
      _ ≤ (32 * (s + 2)) * (Nat.log2 (s + 2) + 4) := Nat.mul_le_mul h1 h2
  have hm_ge : K < 2 ^ (Nat.log2 K + 1) := lt_two_pow_log2_succ hK_pos
  have h2m_ge : 2 * K < 2 ^ m := by
    have hm_eq : m = (Nat.log2 K + 1) + 1 := rfl
    have hpow : 2 ^ ((Nat.log2 K + 1) + 1) = 2 * 2 ^ (Nat.log2 K + 1) := by rw [Nat.pow_succ]; ring
    rw [hm_eq, hpow]
    exact Nat.mul_lt_mul_of_pos_left hm_ge (by decide)
  have hm_le_s : m ≤ 2 * (Nat.log2 (s + 2) + 10) := by
    have hK_le : K ≤ 128 * (s + 2) ^ 2 := by
      have hlog : Nat.log2 (s + 2) + 4 ≤ 4 * (s + 2) := by
        have h1 : 2 ^ Nat.log2 (s + 2) ≤ s + 2 := two_pow_log2_le (by omega)
        have h2 : Nat.log2 (s + 2) < 2 ^ Nat.log2 (s + 2) := Nat.lt_two_pow_self
        omega
      dsimp only [K]
      have hsq : (s + 2) ^ 2 = (s + 2) * (s + 2) := by ring
      rw [hsq]
      calc 32 * (s + 2) * (Nat.log2 (s + 2) + 4)
          ≤ 32 * (s + 2) * (4 * (s + 2)) := Nat.mul_le_mul_left _ hlog
        _ = 128 * ((s + 2) * (s + 2)) := by ring
    have hlt_pow : 128 * (s + 2) ^ 2 < 2 ^ (2 * Nat.log2 (s + 2) + 10) := by
      have h1 : s + 2 < 2 ^ (Nat.log2 (s + 2) + 1) := lt_two_pow_log2_succ (by omega)
      have h2 : (s + 2) ^ 2 ≤ (2 ^ (Nat.log2 (s + 2) + 1)) ^ 2 :=
        Nat.pow_le_pow_left (Nat.le_of_lt h1) 2
      have h3 : (2 ^ (Nat.log2 (s + 2) + 1)) ^ 2 = 2 ^ (2 * Nat.log2 (s + 2) + 2) := by
        rw [← Nat.pow_mul]; congr 1; ring
      have h4 : 128 = 2 ^ 7 := by decide
      have h5 : 128 * 2 ^ (2 * Nat.log2 (s + 2) + 2) = 2 ^ (2 * Nat.log2 (s + 2) + 9) := by
        rw [h4, ← Nat.pow_add]; congr 1; omega
      have h6 : 2 ^ (2 * Nat.log2 (s + 2) + 9) < 2 ^ (2 * Nat.log2 (s + 2) + 10) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      have h7 : 128 * (s + 2) ^ 2 ≤ 128 * 2 ^ (2 * Nat.log2 (s + 2) + 2) :=
        Nat.mul_le_mul_left 128 (h3 ▸ h2)
      omega
    have hlogK : Nat.log2 K < 2 * Nat.log2 (s + 2) + 10 := by
      by_contra h
      have hge : 2 * Nat.log2 (s + 2) + 10 ≤ Nat.log2 K := by omega
      have hpow := (Nat.le_log2 (by omega)).mp hge
      omega
    have hm_eq2 : m = Nat.log2 K + 2 := rfl
    omega
  have hms_le : m + (s + 1) + 1 ≤ 32 * (s + 2) := by
    have hlog : Nat.log2 (s + 2) ≤ s + 2 := by
      have h1 : 2 ^ Nat.log2 (s + 2) ≤ s + 2 := two_pow_log2_le (by omega)
      have h2 : Nat.log2 (s + 2) < 2 ^ Nat.log2 (s + 2) := Nat.lt_two_pow_self
      omega
    omega
  have hlog_ms : Nat.log2 (m + (s + 1) + 1) ≤ Nat.log2 (s + 2) + 5 := by
    have h1 := log2_mono hms_le
    have hlt : 32 * (s + 2) < 2 ^ (Nat.log2 (s + 2) + 6) := by
      have hlt2 := lt_two_pow_log2_succ (r := s + 2) (by omega)
      have h32 : 32 = 2 ^ 5 := by decide
      have hpow : 32 * 2 ^ (Nat.log2 (s + 2) + 1) = 2 ^ (Nat.log2 (s + 2) + 6) := by
        rw [h32, ← Nat.pow_add]; congr 1; omega
      calc 32 * (s + 2) < 32 * 2 ^ (Nat.log2 (s + 2) + 1) :=
            Nat.mul_lt_mul_of_pos_left hlt2 (by decide)
        _ = 2 ^ (Nat.log2 (s + 2) + 6) := hpow
    have hlog32 : Nat.log2 (32 * (s + 2)) < Nat.log2 (s + 2) + 6 := by
      by_contra h
      have hge : Nat.log2 (s + 2) + 6 ≤ Nat.log2 (32 * (s + 2)) := by omega
      have hpow := (Nat.le_log2 (by omega)).mp hge
      omega
    omega
  have hce := circuitEncLen_le m (s + 1)
  have hbound : 4 * (s + 1 + 1) * (Nat.log2 (m + (s + 1) + 1) + 3) ≤ 2 * K := by
    have h1 : Nat.log2 (m + (s + 1) + 1) + 3 ≤ 2 * (Nat.log2 (s + 2) + 4) := by omega
    calc 4 * (s + 1 + 1) * (Nat.log2 (m + (s + 1) + 1) + 3)
        ≤ 4 * (s + 2) * (2 * (Nat.log2 (s + 2) + 4)) := Nat.mul_le_mul_left _ h1
      _ = 8 * ((s + 2) * (Nat.log2 (s + 2) + 4)) := by ring
      _ ≤ 64 * ((s + 2) * (Nat.log2 (s + 2) + 4)) := Nat.mul_le_mul_right _ (by decide)
      _ = 2 * K := by dsimp only [K]; ring
  omega

/-- Monotonicity of `circuitEncLen m s` in `s`. -/
theorem circuitEncLen_mono_size {m s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    circuitEncLen m s₁ ≤ circuitEncLen m s₂ := by
  unfold circuitEncLen wireBits
  dsimp only
  have hlog : Nat.log2 (m + s₁ + 1) ≤ Nat.log2 (m + s₂ + 1) := log2_mono (by omega)
  have hmul : s₁ * (2 * (Nat.log2 (m + s₁ + 1) + 1) + 4) ≤
      s₂ * (2 * (Nat.log2 (m + s₂ + 1) + 1) + 4) :=
    Nat.mul_le_mul h (by omega)
  omega

/-- Counting bound at size `s`: `circuitEncLen (diagPrefixBits s) s < 2 ^ diagPrefixBits s`. -/
theorem circuitEncLen_lt_two_pow_diagPrefixBits_self (s : ℕ) :
    circuitEncLen (diagPrefixBits s) s < 2 ^ diagPrefixBits s :=
  lt_of_le_of_lt (circuitEncLen_mono_size (Nat.le_succ s))
    (circuitEncLen_lt_two_pow_diagPrefixBits s)

/-- Upper bound on `diagQueryWidth (diagPrefixBits s) s`: linear in `(s + 2) * (log₂(s + 2) + 4)`. -/
theorem diagQueryWidth_diagPrefixBits_le (s : ℕ) :
    diagQueryWidth (diagPrefixBits s) s ≤ 2000 * (s + 2) * (Nat.log2 (s + 2) + 4) + 64 := by
  set m := diagPrefixBits s
  set K := 32 * (s + 2) * (Nat.log2 (s + 2) + 4)
  have hK_pos : 1 ≤ K := by
    calc 1 = 1 * 1 := rfl
      _ ≤ (32 * (s + 2)) * (Nat.log2 (s + 2) + 4) := Nat.mul_le_mul (by omega) (by omega)
  have h2m_le : 2 ^ m ≤ 4 * K := by
    have h1 : 2 ^ Nat.log2 K ≤ K := two_pow_log2_le hK_pos
    have hm_eq : m = Nat.log2 K + 2 := rfl
    have hpow : 2 ^ (Nat.log2 K + 2) = 4 * 2 ^ Nat.log2 K := by
      rw [Nat.pow_succ, Nat.pow_succ]; ring
    rw [hm_eq, hpow]; omega
  have hm_le_2m : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
  have hs_le_K : s ≤ K := by
    have h1 : s + 2 ≤ (s + 2) * (Nat.log2 (s + 2) + 4) := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (s + 2) * (Nat.log2 (s + 2) + 4) ≤ 32 * ((s + 2) * (Nat.log2 (s + 2) + 4)) :=
      Nat.le_mul_of_pos_left _ (by decide)
    have hKeq : K = 32 * ((s + 2) * (Nat.log2 (s + 2) + 4)) := by dsimp only [K]; ring
    omega
  have hce_lt : circuitEncLen m s < 2 ^ m := circuitEncLen_lt_two_pow_diagPrefixBits_self s
  unfold diagQueryWidth
  have hle1920 : 1920 * (s + 2) * (Nat.log2 (s + 2) + 4) = 60 * K := by dsimp only [K]; ring
  have hle2000 : 60 * K ≤ 2000 * (s + 2) * (Nat.log2 (s + 2) + 4) := by
    have h1 : 1920 * ((s + 2) * (Nat.log2 (s + 2) + 4)) ≤
        2000 * ((s + 2) * (Nat.log2 (s + 2) + 4)) := Nat.mul_le_mul_right _ (by decide)
    calc 60 * K = 1920 * ((s + 2) * (Nat.log2 (s + 2) + 4)) := by dsimp only [K]; ring
      _ ≤ 2000 * ((s + 2) * (Nat.log2 (s + 2) + 4)) := h1
      _ = 2000 * (s + 2) * (Nat.log2 (s + 2) + 4) := by ring
  have h60K : 4 * m + 4 * s + 6 * circuitEncLen m s + 4 * 2 ^ m + 16 ≤ 60 * K + 64 := by
    omega
  exact le_trans h60K (Nat.add_le_add_right hle2000 64)

/-- For any strictly sub-exponential `g`, `diagPrefixBits (g n + 1) ≤ n` holds eventually. -/
theorem diagPrefixBits_le_of_isSubExp {g : ℕ → ℕ} (hg : IsSubExp g) :
    ∃ N : ℕ, ∀ n ≥ N, diagPrefixBits (g n + 1) ≤ n := by
  obtain ⟨N₀, hN₀⟩ := hg 4 (by decide)
  refine ⟨max N₀ 64, fun n hn => ?_⟩
  have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn64 : 64 ≤ n := le_trans (le_max_right _ _) hn
  have hgn : g n < 2 ^ (n / 4) := hN₀ n hnN
  set s := g n + 1
  have hs_le : s + 2 ≤ 2 ^ (n / 4 + 2) := by
    have h1 : 4 ≤ 2 ^ (n / 4) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (n / 4) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow : 2 ^ (n / 4 + 2) = 4 * 2 ^ (n / 4) := by rw [Nat.pow_succ, Nat.pow_succ]; ring
    omega
  have hlog_le : Nat.log2 (s + 2) ≤ n / 4 + 2 := by
    have h1 := log2_mono hs_le
    rw [log2_two_pow] at h1; exact h1
  have hlog4_le : Nat.log2 (s + 2) + 4 ≤ 2 ^ (n / 4) := by
    have h1 : n / 4 + 6 ≤ 2 ^ (n / 4) := by
      have hsq := sq_le_two_pow (t := n / 4) (by omega)
      have hge16 : 16 ≤ n / 4 := by omega
      have h16 : 16 * (n / 4) ≤ (n / 4) * (n / 4) := Nat.mul_le_mul_right _ hge16
      have hsqeq : (n / 4) ^ 2 = (n / 4) * (n / 4) := by ring
      omega
    omega
  have hK_lt : 32 * (s + 2) * (Nat.log2 (s + 2) + 4) < 2 ^ (n - 2) := by
    have h1 : 32 * (s + 2) * (Nat.log2 (s + 2) + 4) ≤
        2 ^ 5 * 2 ^ (n / 4 + 2) * 2 ^ (n / 4) := by
      have h32 : 32 = 2 ^ 5 := by decide
      rw [h32]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hs_le) hlog4_le
    have h2 : 2 ^ 5 * 2 ^ (n / 4 + 2) * 2 ^ (n / 4) = 2 ^ (2 * (n / 4) + 7) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have h3 : 2 * (n / 4) + 7 < n - 2 := by omega
    have h4 : 2 ^ (2 * (n / 4) + 7) < 2 ^ (n - 2) := Nat.pow_lt_pow_right (by decide) h3
    omega
  have hlogK : Nat.log2 (32 * (s + 2) * (Nat.log2 (s + 2) + 4)) < n - 2 := by
    by_contra h
    have hge : n - 2 ≤ Nat.log2 (32 * (s + 2) * (Nat.log2 (s + 2) + 4)) := by omega
    have hpos : 32 * (s + 2) * (Nat.log2 (s + 2) + 4) ≠ 0 := by
      have h1 : 1 ≤ 32 * (s + 2) := by omega
      have h2 : 1 ≤ Nat.log2 (s + 2) + 4 := by omega
      have h3 : 1 ≤ 32 * (s + 2) * (Nat.log2 (s + 2) + 4) := by
        calc 1 = 1 * 1 := rfl
          _ ≤ (32 * (s + 2)) * (Nat.log2 (s + 2) + 4) := Nat.mul_le_mul h1 h2
      omega
    have hpow := (Nat.le_log2 hpos).mp hge
    omega
  unfold diagPrefixBits
  omega

/-- Full-exponential counting bound at `m = n`: for every `n ≥ 10`,
`circuitEncLen n (2 ^ n / (32 * (n + 1))) < 2 ^ n`. -/
theorem circuitEncLen_lt_two_pow_expBudget {n : ℕ} (hn : 10 ≤ n) :
    circuitEncLen n (2 ^ n / (32 * (n + 1))) < 2 ^ n := by
  set s := 2 ^ n / (32 * (n + 1))
  have hs_mul : 32 * (n + 1) * s ≤ 2 ^ n := Nat.mul_div_le _ _
  have hs_le : s ≤ 2 ^ n := Nat.div_le_self _ _
  have hns_lt : n + s + 1 < 2 ^ (n + 1) := by
    have hn_lt : n + 1 < 2 ^ n := by
      have hgen : ∀ k : ℕ, 4 ≤ k → k + 1 < 2 ^ k := by
        intro k hk
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction r with
        | zero => decide
        | succ r ihr =>
            have : 2 ^ ((4 + r) + 1) = 2 * 2 ^ (4 + r) := by rw [Nat.pow_succ]; ring
            rw [show 4 + (r + 1) = (4 + r) + 1 by omega, this]; omega
      exact hgen n (by omega)
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; ring
    omega
  have hlog_le : Nat.log2 (n + s + 1) ≤ n := by
    by_contra h
    have hge : n + 1 ≤ Nat.log2 (n + s + 1) := by omega
    have hpow := (Nat.le_log2 (Nat.succ_ne_zero (n + s))).mp hge
    omega
  have hce := circuitEncLen_le n s
  have h2n_ge : 1024 ≤ 2 ^ n := by
    calc 1024 = 2 ^ 10 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have h1 : 4 * (s + 1) * (Nat.log2 (n + s + 1) + 3) ≤ 4 * (s + 1) * (n + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : 4 * (s + 1) * (n + 3) = 4 * s * (n + 3) + 4 * (n + 3) := by ring
  have h3 : 4 * s * (n + 3) ≤ 16 * (n + 1) * s := by
    have hlin : 4 * (n + 3) ≤ 16 * (n + 1) := by omega
    calc 4 * s * (n + 3) = s * (4 * (n + 3)) := by ring
      _ ≤ s * (16 * (n + 1)) := Nat.mul_le_mul_left s hlin
      _ = 16 * (n + 1) * s := by ring
  have h4 : 8 * (n + 3) < 2 ^ n := by
    have hsq := sq_le_two_pow (t := n) (by omega)
    have h10 : 10 * n ≤ n * n := Nat.mul_le_mul_right n hn
    have hsqeq : n ^ 2 = n * n := by ring
    omega
  have hhalf : 16 * (n + 1) * s + 16 * (n + 1) * s = 32 * (n + 1) * s := by ring
  omega

/-! ## Section 2: Unconditional Full-Exponential Lower Bound in `Δ_3^E = E^{Σ_2^P}` -/

/-- Target circuit-size budget `2 ^ n / (32 * (n + 1))` for full-exponential `Δ_3^E` diagonalization. -/
def expDiagBudget (n : ℕ) : ℕ :=
  2 ^ n / (32 * (n + 1))

/-- Concrete `Σ_2^P` prefix-extension oracle `hardPrefixOracle`:
given `pairWord (unary L) (pairWord (unary m) (pairWord (unary s) pref))`, decides whether
`L = 2 ^ m`, `pref.length ≤ L`, and there exists a completion `suf` of length `L - pref.length`
such that NO `circuitEncLen m s`-bit circuit encoding computes `pref ++ suf`. -/
def hardPrefixOracle (q : Word) : Bool :=
  let L := (fstWord q).length
  let r1 := sndWord q
  let m := (fstWord r1).length
  let r2 := sndWord r1
  let s := (fstWord r2).length
  let pref := sndWord r2
  if L = 2 ^ m ∧ pref.length ≤ L then
    (wordsOfLen (L - pref.length)).any fun suf =>
      !(coveredTables m s).contains (pref ++ suf)
  else false

/-- Semantic characterization of `hardPrefixOracle` as an explicit `∃ suf ∀ code` predicate. -/
theorem hardPrefixOracle_iff (q : Word) :
    hardPrefixOracle q = true ↔
      let L := (fstWord q).length
      let r1 := sndWord q
      let m := (fstWord r1).length
      let r2 := sndWord r1
      let s := (fstWord r2).length
      let pref := sndWord r2
      L = 2 ^ m ∧ pref.length ≤ L ∧
      ∃ suf : Word, suf.length = L - pref.length ∧
        ∀ code : Word, code.length ≤ circuitEncLen m s →
          checkCircuitMatchesTable m s (pref ++ suf) code = false := by
  unfold hardPrefixOracle
  dsimp only
  split_ifs with hcond
  · have hple : (sndWord (sndWord (sndWord q))).length ≤ 2 ^ (fstWord (sndWord q)).length :=
      hcond.1 ▸ hcond.2
    simp only [List.any_eq_true, mem_wordsOfLen_iff, Bool.not_eq_true', hcond.1, hple, true_and]
    refine exists_congr fun suf => and_congr_right fun _ => ?_
    constructor
    · intro hnot code _
      cases hchk : checkCircuitMatchesTable (fstWord (sndWord q)).length
          (fstWord (sndWord (sndWord q))).length (sndWord (sndWord (sndWord q)) ++ suf) code with
      | false => rfl
      | true =>
          obtain ⟨C, hdec, hct⟩ := (checkCircuitMatchesTable_iff _ _ _ _).mp hchk
          obtain ⟨hwf, hnum, hsz⟩ := decodeCircuit_spec hdec
          have hct_true : (coveredTables (fstWord (sndWord q)).length
              (fstWord (sndWord (sndWord q))).length).contains
                (sndWord (sndWord (sndWord q)) ++ suf) = true :=
            List.contains_iff_mem.mpr ((mem_coveredTables_iff _ _ _).mpr ⟨C, hwf, hnum, hsz, hct⟩)
          rw [hct_true] at hnot; cases hnot
    · intro hall
      cases hct : (coveredTables (fstWord (sndWord q)).length
          (fstWord (sndWord (sndWord q))).length).contains
            (sndWord (sndWord (sndWord q)) ++ suf) with
      | false => rfl
      | true =>
          obtain ⟨C, hwf, hnum, hsz, hchk0⟩ :=
            (mem_coveredTables_iff _ _ _).mp (List.contains_iff_mem.mp hct)
          have hchk := hall (encodeCircuit _ _ C) (le_of_eq (encodeCircuit_length _ _ C))
          have htrue : checkCircuitMatchesTable _ _ _ (encodeCircuit _ _ C) = true :=
            (checkCircuitMatchesTable_iff _ _ _ _).mpr ⟨C, decodeCircuit_encodeCircuit hwf hnum hsz, hchk0⟩
          rw [htrue] at hchk; cases hchk
  · constructor
    · intro h; cases h
    · rintro ⟨h1, h2, _⟩; exact absurd ⟨h1, h2⟩ hcond

/-- `hardPrefixOracle ∈ Σ_2^P` via an explicit pure clocked `WordProg` verifier. -/
theorem hardPrefixOracle_inSigma2P : InSigma2P hardPrefixOracle := by
  let pQ : OracleProg := .prim .fst
  let pSuf : OracleProg := .comp (.prim .fst) (.prim .snd)
  let pCode : OracleProg := .comp (.prim .snd) (.prim .snd)
  let pL : OracleProg := .comp (.prim .fst) pQ
  let pR1 : OracleProg := .comp (.prim .snd) pQ
  let pM : OracleProg := .comp (.prim .fst) pR1
  let pR2 : OracleProg := .comp (.prim .snd) pR1
  let pS : OracleProg := .comp (.prim .fst) pR2
  let pPref : OracleProg := .comp (.prim .snd) pR2
  let pL1 : OracleProg := .comp (.prim (.cons true)) pL
  let pPowCap : OracleProg := .comp (.prim .twoPowCap) (.pair pM pL1)
  let pEqL : OracleProg :=
    .comp (.prim .and)
      (.pair (.comp (.prim .lenLe) (.pair pPowCap pL))
             (.comp (.prim .lenLe) (.pair pL pPowCap)))
  let pTab : OracleProg := .comp (.prim .app) (.pair pPref pSuf)
  let pLenOk : OracleProg :=
    .comp (.prim .and)
      (.pair (.comp (.prim .lenLe) (.pair pTab pL))
             (.comp (.prim .lenLe) (.pair pL pTab)))
  let pHeaderOk : OracleProg := .comp (.prim .and) (.pair pEqL pLenOk)
  let pNotMatch : OracleProg :=
    .comp (.prim .not) (.comp (.prim .checkCircTable)
      (.pair pM (.pair pS (.pair pTab pCode))))
  let ver : OracleProg := .comp (.prim .and) (.pair pHeaderOk pNotMatch)
  have hver : ver.IsPure := by
    dsimp only [ver, pHeaderOk, pEqL, pPowCap, pM, pL1, pL, pR1, pQ, pLenOk,
      pTab, pPref, pR2, pSuf, pNotMatch, pS, pCode, OracleProg.IsPure]
    trivial
  refine ⟨⟨ver, hver⟩, PolyBound.lin, ⟨16, 2⟩, fun q => ?_⟩
  rw [hardPrefixOracle_iff q]
  set L := (fstWord q).length
  set m := (fstWord (sndWord q)).length
  set s := (fstWord (sndWord (sndWord q))).length
  set pref := sndWord (sndWord (sndWord q))
  have hL_le_q : L ≤ q.length := fstWord_length_le q
  have hce_le : circuitEncLen m s ≤ 16 * (q.length + 1) ^ 2 := by
    have hm_le : m ≤ q.length := le_trans (fstWord_length_le _) (sndWord_length_le q)
    have hs_le : s ≤ q.length :=
      le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le q))
    have hce := circuitEncLen_le m s
    have hlog : Nat.log2 (m + s + 1) + 3 ≤ 4 * (q.length + 1) := by
      have hle2 : m + s + 1 ≤ 2 * q.length + 1 := by omega
      have hlm := log2_mono hle2
      have h2q : Nat.log2 (2 * q.length + 1) ≤ q.length + 1 := by
        have hlt3 : 2 * q.length + 1 < 2 ^ (q.length + 2) := by
          have hgen : ∀ k : ℕ, 2 * k + 1 < 2 ^ (k + 2) := by
            intro k; induction k with
            | zero => decide
            | succ k ihk =>
                have : 2 ^ ((k + 1) + 2) = 2 * 2 ^ (k + 2) := by rw [Nat.pow_succ]; ring
                omega
          exact hgen q.length
        by_contra h
        have hge : q.length + 2 ≤ Nat.log2 (2 * q.length + 1) := by omega
        have hpow := (Nat.le_log2 (by omega)).mp hge
        omega
      omega
    calc circuitEncLen m s
        ≤ 4 * (s + 1) * (Nat.log2 (m + s + 1) + 3) := hce
      _ ≤ 4 * (q.length + 1) * (4 * (q.length + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) hlog
      _ = 16 * (q.length + 1) ^ 2 := by ring
  have heval : ∀ suf code : Word,
      wordToBool (runWord ⟨ver, hver⟩ (tripleWord q suf code)) =
        ((decide (min (2 ^ m) (L + 1) ≤ L) && decide (L ≤ min (2 ^ m) (L + 1))) &&
          (decide ((pref ++ suf).length ≤ L) && decide (L ≤ (pref ++ suf).length)) &&
          !checkCircuitMatchesTable m s (pref ++ suf) code) := by
    intro suf code
    have hwtb : ∀ b : Bool, wordToBool [b] = b := fun b => by cases b <;> rfl
    simp only [ver, pHeaderOk, pEqL, pPowCap, pM, pL1, pL, pR1, pQ, pLenOk,
      pTab, pPref, pR2, pSuf, pNotMatch, pS, pCode, runWord, runProg, PrimOp.eval,
      tripleWord, fstWord_pairWord, sndWord_pairWord, unary_length, List.length_cons,
      hwtb, L, m, s, pref]
  constructor
  · rintro ⟨hL2m, hple, suf, hsuf_len, hall⟩
    have hL2m' : L = 2 ^ m := hL2m
    have hple' : pref.length ≤ L := hple
    have hsuf_len' : suf.length = L - pref.length := hsuf_len
    refine ⟨suf, by simp [PolyBound.eval_lin]; omega, fun code _ => ?_⟩
    rw [heval suf code]
    have hmin : min (2 ^ m) (L + 1) = L := by omega
    have hlen : (pref ++ suf).length = L := by simp only [List.length_append]; omega
    have hfalse : checkCircuitMatchesTable m s (pref ++ suf) code = false := by
      by_cases hcl : code.length ≤ circuitEncLen m s
      · exact hall code hcl
      · unfold checkCircuitMatchesTable decodeCircuit
        have hne : code.length ≠ circuitEncLen m s := by omega
        simp [hne]
    rw [hmin, hlen, hfalse]
    simp
  · rintro ⟨suf, _, hall⟩
    have h0 := hall [] (Nat.zero_le _)
    rw [heval suf []] at h0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
    have hmin_eq : min (2 ^ m) (L + 1) = L := by omega
    have hL2m : L = 2 ^ m := by omega
    have hlen_eq : (pref ++ suf).length = L := by omega
    simp only [List.length_append] at hlen_eq
    dsimp only [pref, L] at hlen_eq hL2m
    refine ⟨hL2m, by omega, suf, by omega,
      fun code hcode => ?_⟩
    have hc := hall code (le_trans hcode hce_le)
    rw [heval suf code] at hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact hc.2

/-- Prefix-extension characterization of `lexFirstHardTT`: at bit position `j < 2 ^ m`, extending
`T.take j` with `false` has an uncovered completion iff `T[j] = false`. -/
theorem hardPrefixOracle_lexFirst_bit {m s j : ℕ} (hcnt : circuitEncLen m s < 2 ^ m)
    (hj : j < 2 ^ m) (x : Word) (hx : x.length = m) :
    let T := lexFirstHardTT m s
    hardPrefixOracle
      (pairWord (unary (2 ^ m)) (pairWord x (pairWord (unary s) (T.take j ++ [false])))) =
        !(T[j]'(by rw [(lexFirstHardTT_spec hcnt).1]; exact hj)) := by
  intro T
  obtain ⟨hT_len, hT_hard, hT_min⟩ := lexFirstHardTT_spec hcnt
  have hTj_bound : j < T.length := by rw [hT_len]; exact hj
  have htake_len : (T.take j).length = j := by rw [List.length_take, hT_len]; omega
  rw [Bool.eq_iff_iff]
  rw [hardPrefixOracle_iff]
  simp only [fstWord_pairWord, sndWord_pairWord, unary_length, hx, List.length_append,
    htake_len, List.length_cons, List.length_nil]
  constructor
  · rintro ⟨_, _, suf, hsuf_len, hall⟩
    by_contra hnot
    have hTj_true : T[j]'hTj_bound = true := by
      cases h : T[j]'hTj_bound
      · simp [h] at hnot
      · rfl
    let T' := (T.take j ++ [false]) ++ suf
    have hT'_len : T'.length = 2 ^ m := by
      simp [T', htake_len, hsuf_len]; omega
    have hlex : wordLexLt T' T = true := by
      have hdecomp : T = T.take j ++ T[j]'hTj_bound :: T.drop (j + 1) := by
        have h1 := List.take_append_drop j T
        have h2 : T.drop j = T[j]'hTj_bound :: T.drop (j + 1) := List.drop_eq_getElem_cons hTj_bound
        rw [← h2]; exact h1.symm
      have hlex_prefix : ∀ (p u v : Word), wordLexLt (p ++ false :: u) (p ++ true :: v) = true := by
        intro p u v
        induction p with
        | nil => rfl
        | cons b ps ih => cases b <;> simpa [wordLexLt] using ih
      have hT'_eq : T' = T.take j ++ false :: suf := by simp [T', List.append_assoc]
      rw [hT'_eq]
      have hdecomp_true : T = T.take j ++ true :: T.drop (j + 1) := by
        rw [← hTj_true]; exact hdecomp
      calc wordLexLt (T.take j ++ false :: suf) T
          = wordLexLt (T.take j ++ false :: suf) (T.take j ++ true :: T.drop (j + 1)) := by
              rw [← hdecomp_true]
        _ = true := hlex_prefix (T.take j) suf (T.drop (j + 1))
    obtain ⟨C, hwf, hnum, hsz, hct⟩ := hT_min T' hT'_len hlex
    have hchk := hall (encodeCircuit m s C) (le_of_eq (encodeCircuit_length m s C))
    have htrue : checkCircuitMatchesTable m s T' (encodeCircuit m s C) = true :=
      (checkCircuitMatchesTable_iff m s T' _).mpr ⟨C, decodeCircuit_encodeCircuit hwf hnum hsz, hct⟩
    rw [htrue] at hchk; cases hchk
  · intro hbit
    have hTj_false : T[j]'hTj_bound = false := by
      cases h : T[j]'hTj_bound
      · rfl
      · simp [h] at hbit
    refine ⟨trivial, by omega, T.drop (j + 1), by rw [List.length_drop, hT_len],
      fun code _ => ?_⟩
    have hrejoin : (T.take j ++ [false]) ++ T.drop (j + 1) = T := by
      have h1 := List.take_append_drop j T
      have h2 : T.drop j = T[j]'hTj_bound :: T.drop (j + 1) := List.drop_eq_getElem_cons hTj_bound
      rw [h2, hTj_false] at h1
      simpa [List.append_assoc] using h1
    rw [hrejoin]
    cases hchk : checkCircuitMatchesTable m s T code with
    | false => rfl
    | true =>
        obtain ⟨C, hdec, hct⟩ := (checkCircuitMatchesTable_iff m s T code).mp hchk
        obtain ⟨hwf, hnum, hsz⟩ := decodeCircuit_spec hdec
        exact absurd hct (hT_hard C hwf hnum hsz)

/-- Full-exponential diagonal language: on `n ≥ 10`, evaluates `lexFirstHardTT n (expDiagBudget n)`;
on `n < 10`, returns `false`. -/
def expHardLang (x : Word) : Bool :=
  if 10 ≤ x.length then evalTable x.length (lexFirstHardTT x.length (expDiagBudget x.length)) x
  else false

/-- Single-round fold body for `delta3EExpHardProg`: queries `hardPrefixOracle` to determine the
next bit of `lexFirstHardTT n (expDiagBudget n)` and appends it until length `2 ^ n` is reached. -/
def delta3EExpHardStep : OracleProg :=
  let pIn : OracleProg := .prim .fst
  let pAcc : OracleProg := .prim .snd
  let pX : OracleProg := .comp (.prim .fst) pIn
  let pPad : OracleProg := .comp (.prim .snd) pIn
  let pK : OracleProg := .comp (.prim .twoPowCap) (.pair pX pPad)
  let pS : OracleProg := .comp (.prim (.divBudget 32)) (.pair pK pX)
  let pDone : OracleProg := .comp (.prim .lenLe) (.pair pK pAcc)
  let pCand0 : OracleProg := .comp (.prim (.snoc false)) pAcc
  let pCand1 : OracleProg := .comp (.prim (.snoc true)) pAcc
  let pQuery : OracleProg := .pair pK (.pair pX (.pair pS pCand0))
  let pAns : OracleProg := .comp .query pQuery
  let pNext : OracleProg := .comp (.prim .sel) (.pair pAns (.pair pCand0 pCand1))
  .comp (.prim .sel) (.pair pDone (.pair pAcc pNext))

/-- Concrete clocked `OracleProg` computing `expHardLang` with oracle `hardPrefixOracle` by
recovering `lexFirstHardTT n (expDiagBudget n)` bit-by-bit in `2 ^ n` rounds of `fold`. -/
def delta3EExpHardProg : OracleProg :=
  let pTable : OracleProg := .fold delta3EExpHardStep
  let pBit : OracleProg := .comp (.prim .tableBit) (.pair (.prim .fst) pTable)
  let pGe10 : OracleProg := .comp (.prim .lenLe) (.pair (.prim (.const (unary 10))) (.prim .fst))
  .comp (.prim .and) (.pair pGe10 pBit)

/-- **Unconditional Full-Exponential Lower Bound in `Δ_3^E = E^{Σ_2^P}` (MVW 1999):**
There exists a concrete language `expHardLang ∈ Δ_3^E = E^{Σ_2^P}` having NO fan-in-2 Boolean
circuit of size `≤ 2 ^ n / (32 * (n + 1))` for every `n ≥ 10` (hence `expHardLang ∉ i.o.-SIZE(2^n/(32(n+1)))`). -/
theorem mvw99_delta3E_full_exponential_lb :
    InDelta3E expHardLang ∧
    (∀ n ≥ 10, ¬ HasCircuitSize expHardLang n (expDiagBudget n)) ∧
    ¬ InIOSize expHardLang expDiagBudget := by
  have hInDelta3 : InDelta3E expHardLang := by
    refine ⟨hardPrefixOracle, hardPrefixOracle_inSigma2P, delta3EExpHardProg, 1, fun x B hB => ?_⟩
    set n := x.length
    set inp := pairWord x (unary B)
    have h2n_le_B : 2 ^ n ≤ B := by
      have h1 : 2 ^ n ≤ 2 ^ (1 * n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact le_trans h1 hB
    have hinp_len : inp.length = 2 * n + B + 1 := by simp [inp, n]
    by_cases hn10 : 10 ≤ n
    · have hcnt : circuitEncLen n (expDiagBudget n) < 2 ^ n :=
        circuitEncLen_lt_two_pow_expBudget hn10
      set T := lexFirstHardTT n (expDiagBudget n)
      have hT_len : T.length = 2 ^ n := (lexFirstHardTT_spec hcnt).1
      have hstep_lt : ∀ j : ℕ, j < 2 ^ n →
          ((runProg hardPrefixOracle delta3EExpHardStep (pairWord inp (T.take j))).val.take (inp.length + 1)) =
            T.take (j + 1) := by
        intro j hj
        have htake_len : (T.take j).length = j := by rw [List.length_take, hT_len]; omega
        have hnot_done : ¬ 2 ^ n ≤ j := by omega
        have horacle := hardPrefixOracle_lexFirst_bit hcnt hj x rfl
        dsimp only at horacle
        have hval : (runProg hardPrefixOracle delta3EExpHardStep (pairWord inp (T.take j))).val =
            if !(T[j]'(by rw [hT_len]; exact hj)) then T.take j ++ [false] else T.take j ++ [true] := by
          simp only [delta3EExpHardStep, runProg, PrimOp.eval, fstWord_pairWord, sndWord_pairWord,
            inp, unary_length, Nat.min_eq_left h2n_le_B, n, htake_len, hnot_done, decide_false,
            wordToBool, Bool.false_eq_true, ↓reduceIte]
          change (if wordToBool [hardPrefixOracle
              (pairWord (unary (2 ^ x.length))
                (pairWord x (pairWord (unary (expDiagBudget x.length)) (T.take j ++ [false]))))]
            then T.take j ++ [false] else T.take j ++ [true]) = _
          rw [horacle]
          cases hbit : T[j]'(by rw [hT_len]; exact hj) <;> rfl
        rw [hval]
        have hbit_eq : (if !(T[j]'(by rw [hT_len]; exact hj)) then T.take j ++ [false]
            else T.take j ++ [true]) = T.take (j + 1) := by
          rw [List.take_succ_eq_append_getElem (by rw [hT_len]; exact hj)]
          cases hbit : T[j]'(by rw [hT_len]; exact hj) <;> rfl
        rw [hbit_eq]
        exact List.take_of_length_le (by rw [List.length_take, hT_len]; omega)
      have hstep_done :
          ((runProg hardPrefixOracle delta3EExpHardStep (pairWord inp T)).val.take (inp.length + 1)) = T := by
        have hval : (runProg hardPrefixOracle delta3EExpHardStep (pairWord inp T)).val = T := by
          simp only [delta3EExpHardStep, runProg, PrimOp.eval, fstWord_pairWord, sndWord_pairWord,
            inp, unary_length, Nat.min_eq_left h2n_le_B, n, hT_len, le_refl, decide_true,
            wordToBool, ↓reduceIte]
        rw [hval]
        exact List.take_of_length_le (by omega)
      have hfold_inv : ∀ (r j : ℕ), j ≤ 2 ^ n →
          (runFold (runProg hardPrefixOracle delta3EExpHardStep) inp r (T.take j)).val =
            T.take (min (j + r) (2 ^ n)) := by
        intro r
        induction r with
        | zero =>
            intro j hj
            simp only [runFold, Nat.add_zero, Nat.min_eq_left hj]
        | succ r ihr =>
            intro j hj
            simp only [runFold]
            by_cases hlt : j < 2 ^ n
            · have hstep := hstep_lt j hlt
              rw [hstep, ihr (j + 1) (by omega), show j + 1 + r = j + (r + 1) by omega]
            · have hjeq : j = 2 ^ n := by omega
              subst hjeq
              have htake_all : T.take (2 ^ n) = T := List.take_of_length_le (le_of_eq hT_len)
              rw [htake_all, hstep_done, ← htake_all, ihr (2 ^ n) (le_refl _),
                Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), htake_all]
              exact htake_all.symm
      have hfold_fin : (runFold (runProg hardPrefixOracle delta3EExpHardStep) inp inp.length []).val = T := by
        have h0 := hfold_inv inp.length 0 (Nat.zero_le _)
        simp only [List.take_zero, Nat.zero_add, Nat.min_eq_right (by omega : 2 ^ n ≤ inp.length)] at h0
        rw [h0]
        exact List.take_of_length_le (le_of_eq hT_len)
      have hge10 : (10 : ℕ) ≤ x.length := hn10
      have hres : wordToBool (runProg hardPrefixOracle delta3EExpHardProg inp).val =
          evalTable n T x := by
        have h1 : (runProg hardPrefixOracle delta3EExpHardProg inp).val =
            [decide (10 ≤ x.length) && T.getD (wordIndex x) false] := by
          have hwtb : ∀ b : Bool, wordToBool [b] = b := fun b => by cases b <;> rfl
          simp only [delta3EExpHardProg, runProg, PrimOp.eval, fstWord_pairWord, sndWord_pairWord,
            unary_length, inp, hfold_fin, hwtb]
        rw [h1]
        simp only [hge10, decide_true, Bool.true_and, evalTable, List.take_length, n]
        cases T.getD (wordIndex x) false <;> rfl
      rw [hres]
      simp [expHardLang, hn10, T, n]
    · have hnot10 : ¬ 10 ≤ x.length := hn10
      have hwtb : ∀ b : Bool, wordToBool [b] = b := fun b => by cases b <;> rfl
      simp only [delta3EExpHardProg, runProg, PrimOp.eval, fstWord_pairWord, sndWord_pairWord,
        unary_length, inp, hnot10, decide_false, hwtb, Bool.false_and, expHardLang, ↓reduceIte]
  have hLB : ∀ n ≥ 10, ¬ HasCircuitSize expHardLang n (expDiagBudget n) := by
    intro n hn
    exact not_hasCircuitSize_of_lexFirstHardTT_eq (circuitEncLen_lt_two_pow_expBudget hn)
      fun x hx => by simp [expHardLang, hx, hn]
  refine ⟨hInDelta3, hLB, fun hio => ?_⟩
  obtain ⟨n, hn, hsz⟩ := hio 10
  exact hLB n hn hsz

/-! ## Section 3: Scaled Karp–Lipton Collapse (`CNF-SAT` and `CircuitMatchPrefix`) -/

/-- Propositional literal: `(variable index, positive polarity)`. -/
abbrev Literal := ℕ × Bool

/-- Disjunctive clause of literals. -/
abbrev Clause := List Literal

/-- Conjunctive Normal Form formula as a list of clauses. -/
abbrev CNFFormula := List Clause

/-- Evaluate a single literal under truth assignment `α`. -/
def evalLit (α : ℕ → Bool) (l : Literal) : Bool :=
  if l.2 then α l.1 else !(α l.1)

/-- Evaluate a clause (disjunction of literals) under `α`. -/
def evalClause (α : ℕ → Bool) (c : Clause) : Bool :=
  c.any (evalLit α)

/-- Evaluate a CNF formula (conjunction of clauses) under `α`. -/
def evalCNF (α : ℕ → Bool) (φ : CNFFormula) : Bool :=
  φ.all (evalClause α)

/-- Satisfiability of a CNF formula over `v` Boolean variables `0 .. v - 1`. -/
def IsSatCNF (v : ℕ) (φ : CNFFormula) : Prop :=
  ∃ w : Word, w.length = v ∧ evalCNF (fun i => w.getD i false) φ = true

/-- Substitute `x_idx := b` into a single clause: returns `none` if satisfied, otherwise removes
falsified literals `(idx, !b)`. -/
def substClause (idx : ℕ) (b : Bool) (c : Clause) : Option Clause :=
  if c.any (fun l => decide (l.1 = idx ∧ l.2 = b)) then none
  else some (c.filter fun l => decide (l.1 ≠ idx))

/-- Substitute `x_idx := b` into a CNF formula. -/
def substCNF (φ : CNFFormula) (idx : ℕ) (b : Bool) : CNFFormula :=
  φ.filterMap (substClause idx b)

/-- Substitute a word `u` sequentially into variables `start, start + 1, ..., start + |u| - 1`. -/
def substPrefixCNF (φ : CNFFormula) : ℕ → Word → CNFFormula
  | _, [] => φ
  | start, b :: bs => substPrefixCNF (substCNF φ start b) (start + 1) bs

/-- Exact semantics of `substClause`. -/
theorem evalClause_substClause (α : ℕ → Bool) (idx : ℕ) (b : Bool) (c : Clause) :
    (match substClause idx b c with
     | none => true
     | some c' => evalClause α c') =
      evalClause (fun i => if i = idx then b else α i) c := by
  unfold substClause evalClause
  split_ifs with hsat
  · symm
    rw [List.any_eq_true] at hsat ⊢
    obtain ⟨l, hl_mem, hl_eq⟩ := hsat
    simp only [decide_eq_true_eq] at hl_eq
    refine ⟨l, hl_mem, ?_⟩
    unfold evalLit
    rw [hl_eq.1, hl_eq.2]
    cases b <;> simp
  · rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨l, ⟨hl_mem, hl_ne⟩, hl_val⟩
      refine ⟨l, hl_mem, ?_⟩
      unfold evalLit at hl_val ⊢
      simp [hl_ne, hl_val]
    · rintro ⟨l, hl_mem, hl_val⟩
      by_cases heq : l.1 = idx
      · exfalso
        have hpol : l.2 = b := by
          unfold evalLit at hl_val
          rw [heq] at hl_val
          simp only [↓reduceIte] at hl_val
          cases hl2 : l.2 <;> cases b <;> simp [hl2] at hl_val ⊢
        exact hsat (List.any_eq_true.mpr ⟨l, hl_mem, by simp [heq, hpol]⟩)
      · refine ⟨l, ⟨hl_mem, heq⟩, ?_⟩
        unfold evalLit at hl_val ⊢
        dsimp only at hl_val
        simp only [heq, ↓reduceIte] at hl_val
        exact hl_val

/-- Exact semantics of `substCNF`. -/
theorem evalCNF_substCNF (α : ℕ → Bool) (φ : CNFFormula) (idx : ℕ) (b : Bool) :
    evalCNF α (substCNF φ idx b) = evalCNF (fun i => if i = idx then b else α i) φ := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
      simp only [substCNF, List.filterMap_cons, evalCNF, List.all_cons]
      have hc := evalClause_substClause α idx b c
      cases hsc : substClause idx b c with
      | none =>
          rw [hsc] at hc
          simp only [← hc, Bool.true_and]
          exact ih
      | some c' =>
          rw [hsc] at hc
          simp only [List.all_cons, ← hc]
          exact congrArg (evalClause α c' && ·) ih

/-- Exact semantics of `substPrefixCNF`. -/
theorem evalCNF_substPrefixCNF (α : ℕ → Bool) :
    ∀ (φ : CNFFormula) (start : ℕ) (u : Word),
      evalCNF α (substPrefixCNF φ start u) =
        evalCNF (fun i => if start ≤ i ∧ i < start + u.length then u.getD (i - start) false else α i) φ
  | φ, start, [] => by
      simp only [substPrefixCNF, List.length_nil, Nat.add_zero]
      congr 1; funext i
      have : ¬ (start ≤ i ∧ i < start) := by omega
      simp [this]
  | φ, start, b :: bs => by
      simp only [substPrefixCNF, evalCNF_substPrefixCNF, evalCNF_substCNF, List.length_cons]
      congr 1; funext i
      by_cases hi : i = start
      · subst hi
        simp
      · by_cases hr : start ≤ i ∧ i < start + (bs.length + 1)
        · have hr' : start + 1 ≤ i ∧ i < start + 1 + bs.length := by omega
          have hsub : i - start = (i - (start + 1)) + 1 := by omega
          simp [hi, hr, hr', hsub]
        · have hr' : ¬ (start + 1 ≤ i ∧ i < start + 1 + bs.length) := by omega
          simp [hi, hr, hr']

/-- Downward self-reduction witness finder for `CNF-SAT` starting at variable `start` for `k` bits. -/
def cnfSelfReduce (decideSat : CNFFormula → Bool) : ℕ → ℕ → CNFFormula → Word
  | _, 0, _ => []
  | start, k + 1, φ =>
      let bit := if decideSat (substCNF φ start false) then false else true
      bit :: cnfSelfReduce decideSat (start + 1) k (substCNF φ start bit)

/-- Length of `cnfSelfReduce decideSat start k φ` is exactly `k`. -/
@[simp] theorem cnfSelfReduce_length (decideSat : CNFFormula → Bool) (start k : ℕ) (φ : CNFFormula) :
    (cnfSelfReduce decideSat start k φ).length = k := by
  induction k generalizing start φ with
  | zero => rfl
  | succ k ih => simp [cnfSelfReduce, ih]

/-- **Unconditional Soundness of `cnfSelfReduce`:**
for ANY (possibly adversarial) Boolean decider `decideSat`, if the output of `cnfSelfReduce`
satisfies `φ`, then `IsSatCNF v φ` holds. -/
theorem cnfSelfReduce_sound (decideSat : CNFFormula → Bool) (v : ℕ) (φ : CNFFormula)
    (heval : evalCNF (fun i => (cnfSelfReduce decideSat 0 v φ).getD i false) φ = true) :
    IsSatCNF v φ :=
  ⟨cnfSelfReduce decideSat 0 v φ, cnfSelfReduce_length decideSat 0 v φ, heval⟩

/-- General completeness of `cnfSelfReduce` over a variable window `[start, start + k)`:
whenever `decideSat` correctly decides satisfiability on all restrictions of `φ`, `cnfSelfReduce`
recovers a genuine satisfying suffix whenever one exists. -/
theorem cnfSelfReduce_complete_aux (decideSat : CNFFormula → Bool) :
    ∀ (k start : ℕ) (φ : CNFFormula),
      (∀ (j : ℕ) (u : Word), j ≤ k → u.length = j →
        (decideSat (substPrefixCNF φ start u) = true ↔
          ∃ w : Word, w.length = k - j ∧
            evalCNF (fun i =>
              if start + j ≤ i ∧ i < start + k then w.getD (i - (start + j)) false else false)
              (substPrefixCNF φ start u) = true)) →
      (∃ w : Word, w.length = k ∧
        evalCNF (fun i =>
          if start ≤ i ∧ i < start + k then w.getD (i - start) false else false) φ = true) →
      evalCNF (fun i =>
        if start ≤ i ∧ i < start + k then (cnfSelfReduce decideSat start k φ).getD (i - start) false
        else false) φ = true
  | 0, start, φ, _, ⟨w, _, hw⟩ => by
      convert hw using 2
      funext i
      simp
  | k + 1, start, φ, hdec, ⟨w, hw_len, hw_sat⟩ => by
      cases w with
      | nil => simp at hw_len
      | cons b0 ws =>
          have hws_len : ws.length = k := by simp at hw_len; omega
          have hdec0 := hdec 1 [false] (by omega) rfl
          simp only [substPrefixCNF, Nat.add_sub_cancel] at hdec0
          unfold cnfSelfReduce
          by_cases h0 : decideSat (substCNF φ start false) = true
          · simp only [h0, ↓reduceIte]
            have hex0 : ∃ w' : Word, w'.length = k ∧
                evalCNF (fun i =>
                  if start + 1 ≤ i ∧ i < start + 1 + k then w'.getD (i - (start + 1)) false
                  else false) (substCNF φ start false) = true := by
              have := hdec0.mp h0
              simpa only [show start + 1 + k = start + (k + 1) by omega] using this
            have hsub_dec : ∀ (j : ℕ) (u : Word), j ≤ k → u.length = j →
                (decideSat (substPrefixCNF (substCNF φ start false) (start + 1) u) = true ↔
                  ∃ w' : Word, w'.length = k - j ∧
                    evalCNF (fun i =>
                      if start + 1 + j ≤ i ∧ i < start + 1 + k then
                        w'.getD (i - (start + 1 + j)) false
                      else false)
                      (substPrefixCNF (substCNF φ start false) (start + 1) u) = true) := by
              intro j u hj hu
              have h := hdec (j + 1) (false :: u) (by omega) (by simp [hu])
              simpa only [substPrefixCNF, show start + (j + 1) = start + 1 + j by omega,
                show start + (k + 1) = start + 1 + k by omega,
                show k + 1 - (j + 1) = k - j by omega] using h
            have hrec := cnfSelfReduce_complete_aux decideSat k (start + 1)
              (substCNF φ start false) hsub_dec hex0
            rw [evalCNF_substCNF] at hrec
            convert hrec using 2
            funext i
            by_cases hi : i = start
            · subst hi; simp
            · by_cases hr : start ≤ i ∧ i < start + (k + 1)
              · have hr' : start + 1 ≤ i ∧ i < start + 1 + k := by omega
                have hsub : i - start = (i - (start + 1)) + 1 := by omega
                simp [hi, hr, hr', hsub]
              · have hr' : ¬ (start + 1 ≤ i ∧ i < start + 1 + k) := by omega
                simp [hi, hr, hr']
          · simp only [h0]
            have hb0_true : b0 = true := by
              cases hb0 : b0 with
              | true => rfl
              | false =>
                  exfalso
                  apply h0
                  apply hdec0.mpr
                  refine ⟨ws, hws_len, ?_⟩
                  rw [evalCNF_substCNF]
                  convert hw_sat using 2
                  funext i
                  by_cases hi : i = start
                  · subst hi; simp [hb0]
                  · by_cases hr : start ≤ i ∧ i < start + (k + 1)
                    · have hr' : start + 1 ≤ i ∧ i < start + (k + 1) := by omega
                      have hsub : i - start = (i - (start + 1)) + 1 := by omega
                      simp [hi, hr, hr', hsub]
                    · have hr' : ¬ (start + 1 ≤ i ∧ i < start + (k + 1)) := by omega
                      simp [hi, hr, hr']
            have hex1 : ∃ w' : Word, w'.length = k ∧
                evalCNF (fun i =>
                  if start + 1 ≤ i ∧ i < start + 1 + k then w'.getD (i - (start + 1)) false
                  else false) (substCNF φ start true) = true := by
              refine ⟨ws, hws_len, ?_⟩
              rw [evalCNF_substCNF]
              convert hw_sat using 2
              funext i
              by_cases hi : i = start
              · subst hi; simp [hb0_true]
              · by_cases hr : start ≤ i ∧ i < start + (k + 1)
                · have hr' : start + 1 ≤ i ∧ i < start + 1 + k := by omega
                  have hsub : i - start = (i - (start + 1)) + 1 := by omega
                  simp [hi, hr, hr', hsub]
                · have hr' : ¬ (start + 1 ≤ i ∧ i < start + 1 + k) := by omega
                  simp [hi, hr, hr']
            have hsub_dec : ∀ (j : ℕ) (u : Word), j ≤ k → u.length = j →
                (decideSat (substPrefixCNF (substCNF φ start true) (start + 1) u) = true ↔
                  ∃ w' : Word, w'.length = k - j ∧
                    evalCNF (fun i =>
                      if start + 1 + j ≤ i ∧ i < start + 1 + k then
                        w'.getD (i - (start + 1 + j)) false
                      else false)
                      (substPrefixCNF (substCNF φ start true) (start + 1) u) = true) := by
              intro j u hj hu
              have h := hdec (j + 1) (true :: u) (by omega) (by simp [hu])
              simpa only [substPrefixCNF, show start + (j + 1) = start + 1 + j by omega,
                show start + (k + 1) = start + 1 + k by omega,
                show k + 1 - (j + 1) = k - j by omega] using h
            have hrec := cnfSelfReduce_complete_aux decideSat k (start + 1)
              (substCNF φ start true) hsub_dec hex1
            rw [evalCNF_substCNF] at hrec
            convert hrec using 2
            funext i
            by_cases hi : i = start
            · subst hi; simp
            · by_cases hr : start ≤ i ∧ i < start + (k + 1)
              · have hr' : start + 1 ≤ i ∧ i < start + 1 + k := by omega
                have hsub : i - start = (i - (start + 1)) + 1 := by omega
                simp [hi, hr, hr', hsub]
              · have hr' : ¬ (start + 1 ≤ i ∧ i < start + 1 + k) := by omega
                simp [hi, hr, hr']

/-- **Completeness of `cnfSelfReduce` (`cnfSelfReduce_complete`):**
if `decideSat` correctly decides `IsSatCNF v` on all restrictions of `φ` (up to `v` variables),
then `IsSatCNF v φ` implies `cnfSelfReduce decideSat 0 v φ` satisfies `φ`. -/
theorem cnfSelfReduce_complete (decideSat : CNFFormula → Bool) (v : ℕ) (φ : CNFFormula)
    (hdec : ∀ (j : ℕ) (u : Word), j ≤ v → u.length = j →
      (decideSat (substPrefixCNF φ 0 u) = true ↔
        ∃ w : Word, w.length = v - j ∧
          evalCNF (fun i =>
            if j ≤ i ∧ i < v then w.getD (i - j) false else false)
            (substPrefixCNF φ 0 u) = true))
    (hsat : IsSatCNF v φ) :
    evalCNF (fun i => (cnfSelfReduce decideSat 0 v φ).getD i false) φ = true := by
  have haux := cnfSelfReduce_complete_aux decideSat v 0 φ (by simpa using hdec) (by
    obtain ⟨w, hwl, hws⟩ := hsat
    refine ⟨w, hwl, ?_⟩
    convert hws using 2
    funext i
    by_cases hi : i < v
    · simp [hi]
    · have hnot : ¬ (0 ≤ i ∧ i < 0 + v) := by omega
      simp only [hnot, ↓reduceIte, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by omega)]; rfl)
  convert haux using 2
  funext i
  by_cases hi : i < v
  · simp [hi]
  · have hnot : ¬ (0 ≤ i ∧ i < 0 + v) := by omega
    simp only [hnot, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- Monotone binary encoding of a `CNFFormula` (with explicit variable count `v`).
Restrictions `substCNF` only delete clauses or literals, so encoded bit length never increases. -/
def encodeLiteral (l : Literal) : Word :=
  pairWord (unary l.1) [l.2]

/-- Binary encoding of a clause as a length-prefixed list of encoded literals. -/
def encodeClause : Clause → Word
  | [] => [false]
  | l :: ls => true :: pairWord (encodeLiteral l) (encodeClause ls)

/-- Binary encoding of a CNF formula as a length-prefixed list of encoded clauses. -/
def encodeCNF : CNFFormula → Word
  | [] => [false]
  | c :: cs => true :: pairWord (encodeClause c) (encodeCNF cs)

/-- Filtering a clause never increases `encodeClause` length. -/
theorem encodeClause_filter_length_le (p : Literal → Bool) (c : Clause) :
    (encodeClause (c.filter p)).length ≤ (encodeClause c).length := by
  induction c with
  | nil => simp [encodeClause]
  | cons l ls ih =>
      simp only [List.filter_cons]
      split_ifs
      · simp only [encodeClause, List.length_cons, pairWord_length]; omega
      · simp only [encodeClause, List.length_cons, pairWord_length]; omega

/-- Substituting a variable into a CNF formula never increases `encodeCNF` length. -/
theorem encodeCNF_substCNF_length_le (φ : CNFFormula) (idx : ℕ) (b : Bool) :
    (encodeCNF (substCNF φ idx b)).length ≤ (encodeCNF φ).length := by
  induction φ with
  | nil => simp [substCNF, encodeCNF]
  | cons c cs ih =>
      simp only [substCNF, List.filterMap_cons, encodeCNF, List.length_cons, pairWord_length]
      cases hsc : substClause idx b c with
      | none =>
          dsimp only
          simp only [substCNF] at ih
          omega
      | some c' =>
          have hcl : (encodeClause c').length ≤ (encodeClause c).length := by
            unfold substClause at hsc
            split_ifs at hsc
            cases hsc
            exact encodeClause_filter_length_le _ c
          dsimp only
          simp only [encodeCNF, List.length_cons, pairWord_length]
          simp only [substCNF] at ih
          omega

/-- Prefix substitution never increases `encodeCNF` length. -/
theorem encodeCNF_substPrefixCNF_length_le :
    ∀ (φ : CNFFormula) (start : ℕ) (u : Word),
      (encodeCNF (substPrefixCNF φ start u)).length ≤ (encodeCNF φ).length
  | _, _, [] => le_refl _
  | φ, start, b :: bs =>
      le_trans (encodeCNF_substPrefixCNF_length_le (substCNF φ start b) (start + 1) bs)
        (encodeCNF_substCNF_length_le φ start b)

/-- Fixed-width padded `CNF-SAT` query word of exact length `M` whenever
`2 * (2 * v + 2 * |encodeCNF φ| + 1) + 1 ≤ M`. -/
def padCNFQuery (M v : ℕ) (φ : CNFFormula) : Word :=
  let inner := pairWord (unary v) (encodeCNF φ)
  pairWord inner (List.replicate (M - (2 * inner.length + 1)) false)

/-- Length of `padCNFQuery M v φ` is `M` whenever `2 * (2 * v + (encodeCNF φ).length + 1) + 1 ≤ M`. -/
theorem padCNFQuery_length {M v : ℕ} {φ : CNFFormula}
    (hfit : 2 * (2 * v + (encodeCNF φ).length + 1) + 1 ≤ M) :
    (padCNFQuery M v φ).length = M := by
  simp only [padCNFQuery, pairWord_length, unary_length, List.length_replicate]
  omega

/-- After substituting variable `idx`, `evalCNF` is insensitive to the assignment at `idx`. -/
theorem evalCNF_substCNF_indep (α β : ℕ → Bool) (φ : CNFFormula) (idx : ℕ) (b : Bool)
    (hagree : ∀ i, i ≠ idx → α i = β i) :
    evalCNF α (substCNF φ idx b) = evalCNF β (substCNF φ idx b) := by
  rw [evalCNF_substCNF, evalCNF_substCNF]
  congr 1; funext i
  by_cases hi : i = idx
  · simp [hi]
  · simp [hi, hagree i hi]

/-- After substituting variables `0 .. u.length - 1`, `evalCNF` depends only on indices `≥ u.length`. -/
theorem evalCNF_substPrefixCNF_indep (α β : ℕ → Bool) :
    ∀ (φ : CNFFormula) (start : ℕ) (u : Word),
      (∀ i, ¬ (start ≤ i ∧ i < start + u.length) → α i = β i) →
      evalCNF α (substPrefixCNF φ start u) = evalCNF β (substPrefixCNF φ start u)
  | φ, start, u, hagree => by
      rw [evalCNF_substPrefixCNF, evalCNF_substPrefixCNF]
      congr 1; funext i
      by_cases hr : start ≤ i ∧ i < start + u.length
      · simp [hr]
      · simp [hr, hagree i hr]

/-- **Scaled Karp–Lipton `Π_2`-CNF Collapse (`scaled_karp_lipton_pi2_cnf_collapse`):**
If `SAT` on `M`-bit padded formulas of variable count `n₁ + n₂` has a `BoolCircuit` `D` of size
`≤ f M` (for ANY size function `f`), then any `Π_2`-quantified CNF predicate
(`∀ u ∈ {0,1}^{n₁} ∃ w ∈ {0,1}^{n₂}, evalCNF (u ++ w) φ = true`) collapses to guessing ONE
`BoolCircuit` `D` of size `≤ f M` and verifying universally over `u` via `cnfSelfReduce`
(a single `coNP` / `NP`-oracle verification of cost `poly(f M)`). -/
theorem scaled_karp_lipton_pi2_cnf_collapse
    {f : ℕ → ℕ} {n₁ n₂ M : ℕ} (φ : CNFFormula)
    (hSatCirc : ∃ D : BoolCircuit, D.WellFormed ∧ D.numInputs = M ∧ D.size ≤ f M ∧
      ∀ ψ : CNFFormula, (encodeCNF ψ).length ≤ (encodeCNF φ).length →
        (D.eval (padCNFQuery M (n₁ + n₂) ψ) = true ↔ IsSatCNF (n₁ + n₂) ψ)) :
    (∀ u : Word, u.length = n₁ →
        ∃ w : Word, w.length = n₂ ∧
          evalCNF (fun i => (u ++ w).getD i false) φ = true) ↔
      ∃ D : BoolCircuit, D.WellFormed ∧ D.numInputs = M ∧ D.size ≤ f M ∧
        ∀ u : Word, u.length = n₁ →
          evalCNF (fun i =>
            (u ++ cnfSelfReduce (fun χ => D.eval (padCNFQuery M (n₁ + n₂) χ)) n₁ n₂
              (substPrefixCNF φ 0 u)).getD i false) φ = true := by
  constructor
  · intro hpi2
    obtain ⟨D, hwf, hnum, hsz, hDec⟩ := hSatCirc
    refine ⟨D, hwf, hnum, hsz, fun u hu => ?_⟩
    obtain ⟨w₀, hw₀_len, hw₀_sat⟩ := hpi2 u hu
    let ψ := substPrefixCNF φ 0 u
    have hψ_len : (encodeCNF ψ).length ≤ (encodeCNF φ).length :=
      encodeCNF_substPrefixCNF_length_le φ 0 u
    have hdec_sub : ∀ (j : ℕ) (p : Word), j ≤ n₂ → p.length = j →
        (D.eval (padCNFQuery M (n₁ + n₂) (substPrefixCNF ψ n₁ p)) = true ↔
          ∃ w : Word, w.length = n₂ - j ∧
            evalCNF (fun i =>
              if n₁ + j ≤ i ∧ i < n₁ + n₂ then w.getD (i - (n₁ + j)) false else false)
              (substPrefixCNF ψ n₁ p) = true) := by
      intro j p hj hp
      have hsub_len : (encodeCNF (substPrefixCNF ψ n₁ p)).length ≤ (encodeCNF φ).length :=
        le_trans (encodeCNF_substPrefixCNF_length_le ψ n₁ p) hψ_len
      rw [hDec _ hsub_len]
      constructor
      · rintro ⟨v, hv_len, hv_sat⟩
        refine ⟨v.drop (n₁ + j), by simp [hv_len]; omega, ?_⟩
        rw [evalCNF_substPrefixCNF] at hv_sat ⊢
        rw [evalCNF_substPrefixCNF] at hv_sat ⊢
        convert hv_sat using 2
        funext i
        split_ifs with h1 h2 h3
        · rfl
        · rfl
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
          congr 2; omega
        · have hi_ge : n₁ + n₂ ≤ i := by omega
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_none (by omega)]; rfl
      · rintro ⟨w, hw_len, hw_sat⟩
        refine ⟨List.replicate (n₁ + j) false ++ w, by simp [hw_len]; omega, ?_⟩
        rw [evalCNF_substPrefixCNF] at hw_sat ⊢
        rw [evalCNF_substPrefixCNF] at hw_sat ⊢
        convert hw_sat using 2
        funext i
        split_ifs with h1 h2 h3
        · rfl
        · rfl
        · simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by simp; omega)]
          simp
        · have hi_ge : n₁ + n₂ ≤ i := by omega
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_none (by simp [hw_len]; omega)]; rfl
    have hex : ∃ w : Word, w.length = n₂ ∧
        evalCNF (fun i =>
          if n₁ ≤ i ∧ i < n₁ + n₂ then w.getD (i - n₁) false else false) ψ = true := by
      refine ⟨w₀, hw₀_len, ?_⟩
      dsimp only [ψ]
      rw [evalCNF_substPrefixCNF]
      convert hw₀_sat using 2
      funext i
      split_ifs with h1 h2
      · simp only [Nat.sub_zero, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega)]
      · simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega), hu]
      · have hi_ge : n₁ + n₂ ≤ i := by omega
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by simp [hu, hw₀_len]; omega)]; rfl
    have hcomp := cnfSelfReduce_complete_aux
      (fun χ => D.eval (padCNFQuery M (n₁ + n₂) χ)) n₂ n₁ ψ hdec_sub hex
    dsimp only [ψ] at hcomp
    rw [evalCNF_substPrefixCNF] at hcomp
    convert hcomp using 2
    funext i
    split_ifs with h1 h2
    · simp only [Nat.sub_zero, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    · simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hu]
    · have hi_ge : n₁ + n₂ ≤ i := by omega
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp [hu]; omega)]; rfl
  · rintro ⟨D, _, _, _, hall⟩ u hu
    exact ⟨cnfSelfReduce (fun χ => D.eval (padCNFQuery M (n₁ + n₂) χ)) n₁ n₂
        (substPrefixCNF φ 0 u),
      cnfSelfReduce_length _ n₁ n₂ _, hall u hu⟩

/-! ### Concrete `CircuitMatchPrefix` (`NP ∩ E`) and Exact Downward Self-Reduction -/

/-- Exact search specification for `searchCircuitCompAux`: given `budget ≥ 2 ^ rem` starting at `0`,
finds a completion `suf` of length `rem = circuitEncLen m s - pref.length` iff one exists. -/
theorem searchCircuitCompAux_iff (m s : ℕ) (T pref : Word) :
    ∀ (budget idx : ℕ), 2 ^ (circuitEncLen m s - pref.length) ≤ idx + budget →
      (searchCircuitCompAux m s T pref budget idx [] = true ↔
        ∃ k : ℕ, idx ≤ k ∧ k < 2 ^ (circuitEncLen m s - pref.length) ∧
          checkCircuitMatchesTable m s T
            (pref ++ fixedBits (circuitEncLen m s - pref.length) k) = true) := by
  intro budget
  induction budget with
  | zero =>
      intro idx hbd
      simp only [searchCircuitCompAux]
      constructor
      · intro h; cases h
      · rintro ⟨k, hk1, hk2, _⟩; omega
  | succ budget ih =>
      intro idx hbd
      simp only [searchCircuitCompAux]
      split_ifs with hge hhit
      · constructor
        · intro h; cases h
        · rintro ⟨k, hk1, hk2, _⟩; omega
      · constructor
        · intro _; exact ⟨idx, le_refl _, by omega, hhit⟩
        · intro _; rfl
      · rw [ih (idx + 1) (by omega)]
        constructor
        · rintro ⟨k, hk1, hk2, hchk⟩; exact ⟨k, by omega, hk2, hchk⟩
        · rintro ⟨k, hk1, hk2, hchk⟩
          by_cases heq : k = idx
          · subst heq; exact absurd hchk hhit
          · exact ⟨k, by omega, hk2, hchk⟩

/-- `ofFixedBits w < 2 ^ w.length` for every word `w`. -/
theorem ofFixedBits_lt (w : Word) : ofFixedBits w < 2 ^ w.length := by
  induction w with
  | nil => simp [ofFixedBits]
  | cons b bs ih =>
      simp only [ofFixedBits, List.length_cons]
      have hpow : 2 ^ (bs.length + 1) = 2 * 2 ^ bs.length := by rw [Nat.pow_succ]; ring
      cases b <;> simp <;> omega

/-- `fixedBits w.length (ofFixedBits w) = w` for every word `w`. -/
theorem fixedBits_ofFixedBits (w : Word) : fixedBits w.length (ofFixedBits w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [ofFixedBits, List.length_cons, fixedBits]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hmod : (2 * ofFixedBits bs) % 2 = 0 := by omega
        have hdiv : (2 * ofFixedBits bs) / 2 = ofFixedBits bs := by omega
        simp [hmod, hdiv, ih]
      · simp only [↓reduceIte]
        have hmod : (1 + 2 * ofFixedBits bs) % 2 = 1 := by omega
        have hdiv : (1 + 2 * ofFixedBits bs) / 2 = ofFixedBits bs := by omega
        simp [hmod, hdiv, ih]

/-- Concrete prefix-extension circuit-synthesis language `circuitMatchPrefixLang`:
decides whether `fstWord q` decodes to `(m, s, circuitEncLen m s, T, pref)` with `|pref| ≤ circuitEncLen m s`
such that `pref` extends to a `circuitEncLen m s`-bit encoding of a well-formed `m`-input circuit
of size `≤ s` computing truth table `T`. -/
def circuitMatchPrefixLang (q : Word) : Bool :=
  let inner := fstWord q
  let m := (fstWord inner).length
  let r1 := sndWord inner
  let s := (fstWord r1).length
  let r2 := sndWord r1
  let cLen := (fstWord r2).length
  let r3 := sndWord r2
  let T := fstWord r3
  let pref := sndWord r3
  if cLen = circuitEncLen m s ∧ pref.length ≤ circuitEncLen m s then
    searchCircuitCompAux m s T pref (2 ^ (circuitEncLen m s - pref.length)) 0 []
  else false

/-- Semantic characterization of `circuitMatchPrefixLang`. -/
theorem circuitMatchPrefixLang_iff (q : Word) :
    circuitMatchPrefixLang q = true ↔
      let inner := fstWord q
      let m := (fstWord inner).length
      let r1 := sndWord inner
      let s := (fstWord r1).length
      let r2 := sndWord r1
      let cLen := (fstWord r2).length
      let r3 := sndWord r2
      let T := fstWord r3
      let pref := sndWord r3
      cLen = circuitEncLen m s ∧ pref.length ≤ circuitEncLen m s ∧
      ∃ suf : Word, suf.length = circuitEncLen m s - pref.length ∧
        checkCircuitMatchesTable m s T (pref ++ suf) = true := by
  unfold circuitMatchPrefixLang
  dsimp only
  set inner := fstWord q
  set m := (fstWord inner).length
  set s := (fstWord (sndWord inner)).length
  set cLen := (fstWord (sndWord (sndWord inner))).length
  set T := fstWord (sndWord (sndWord (sndWord inner)))
  set pref := sndWord (sndWord (sndWord (sndWord inner)))
  split_ifs with hcond
  · rw [searchCircuitCompAux_iff m s T pref _ 0 (by omega)]
    simp only [hcond, true_and, Nat.zero_le]
    constructor
    · rintro ⟨k, _, hchk⟩
      exact ⟨fixedBits (circuitEncLen m s - pref.length) k, fixedBits_length _ _, hchk⟩
    · rintro ⟨suf, hsuf_len, hchk⟩
      refine ⟨ofFixedBits suf, hsuf_len ▸ ofFixedBits_lt suf, ?_⟩
      have hfb : fixedBits (circuitEncLen m s - pref.length) (ofFixedBits suf) = suf := by
        rw [← hsuf_len]; exact fixedBits_ofFixedBits suf
      rw [hfb]; exact hchk
  · constructor
    · intro h; cases h
    · rintro ⟨h1, h2, _⟩; exact absurd ⟨h1, h2⟩ hcond

/-- `circuitMatchPrefixLang ∈ NP` via the pure clocked verifier `.prim .checkCircPref`. -/
theorem circuitMatchPrefixLang_inNP : InNP circuitMatchPrefixLang := by
  refine ⟨⟨.prim .checkCircPref, trivial⟩, PolyBound.lin, fun q => ?_⟩
  rw [circuitMatchPrefixLang_iff q]
  set inner := fstWord q
  set m := (fstWord inner).length
  set s := (fstWord (sndWord inner)).length
  set cLen := (fstWord (sndWord (sndWord inner))).length
  set T := fstWord (sndWord (sndWord (sndWord inner)))
  set pref := sndWord (sndWord (sndWord (sndWord inner)))
  have hcLen_le : cLen ≤ q.length :=
    le_trans (fstWord_length_le _)
      (le_trans (sndWord_length_le _)
        (le_trans (sndWord_length_le _) (fstWord_length_le q)))
  have hev : ∀ suf : Word,
      wordToBool (runWord ⟨.prim .checkCircPref, trivial⟩ (pairWord q suf)) =
        (decide (cLen = circuitEncLen m s) &&
          decide (pref.length ≤ circuitEncLen m s) &&
          decide (suf.length = circuitEncLen m s - pref.length) &&
          checkCircuitMatchesTable m s T (pref ++ suf)) := by
    intro suf
    have hwtb : ∀ b : Bool, wordToBool [b] = b := fun b => by cases b <;> rfl
    simp only [runWord, runProg, PrimOp.eval, fstWord_pairWord, sndWord_pairWord,
      hwtb, inner, m, s, cLen, T, pref]
  constructor
  · rintro ⟨hcLen_eq, hpref_le, suf, hsuf_len, hchk⟩
    have hcLen_eq' : cLen = circuitEncLen m s := hcLen_eq
    have hpref_le' : pref.length ≤ circuitEncLen m s := hpref_le
    have hsuf_len' : suf.length = circuitEncLen m s - pref.length := hsuf_len
    have hchk' : checkCircuitMatchesTable m s T (pref ++ suf) = true := hchk
    refine ⟨suf, by simp [PolyBound.eval_lin]; omega, ?_⟩
    rw [hev suf]
    simp [hcLen_eq', hpref_le', hsuf_len', hchk']
  · rintro ⟨suf, _, htrue⟩
    rw [hev suf] at htrue
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue
    exact ⟨htrue.1.1.1, htrue.1.1.2, suf, htrue.1.2, htrue.2⟩

/-- `circuitMatchPrefixLang ∈ E` (deterministic `2^{O(n)}` time via `.prim .circuitMatchSearch`). -/
theorem circuitMatchPrefixLang_inE : InE circuitMatchPrefixLang := by
  refine ⟨⟨.prim .circuitMatchSearch, trivial⟩, 1, fun q B hB => ?_⟩
  set inner := fstWord q
  set m := (fstWord inner).length
  set s := (fstWord (sndWord inner)).length
  set cLen := (fstWord (sndWord (sndWord inner))).length
  set T := fstWord (sndWord (sndWord (sndWord inner)))
  set pref := sndWord (sndWord (sndWord (sndWord inner)))
  have hcLen_le : cLen ≤ q.length :=
    le_trans (fstWord_length_le _)
      (le_trans (sndWord_length_le _)
        (le_trans (sndWord_length_le _) (fstWord_length_le q)))
  simp only [runWord, runProg, PrimOp.eval, fstWord_pairWord, sndWord_pairWord, unary_length,
    circuitMatchPrefixLang]
  change wordToBool (if cLen = circuitEncLen m s ∧ pref.length ≤ circuitEncLen m s then
      [searchCircuitCompAux m s T pref B 0 []] else [false]) =
    if cLen = circuitEncLen m s ∧ pref.length ≤ circuitEncLen m s then
      searchCircuitCompAux m s T pref (2 ^ (circuitEncLen m s - pref.length)) 0 []
    else false
  split_ifs with hcond
  · have hrem_le : circuitEncLen m s - pref.length ≤ 1 * q.length + 1 := by omega
    have hpow_le : 2 ^ (circuitEncLen m s - pref.length) ≤ B :=
      le_trans (Nat.pow_le_pow_right (by decide) hrem_le) hB
    have h1 := searchCircuitCompAux_iff m s T pref B 0 (by omega)
    have h2 := searchCircuitCompAux_iff m s T pref
      (2 ^ (circuitEncLen m s - pref.length)) 0 (by omega)
    have heq : searchCircuitCompAux m s T pref B 0 [] =
        searchCircuitCompAux m s T pref (2 ^ (circuitEncLen m s - pref.length)) 0 [] :=
      Bool.eq_iff_iff.mpr (h1.trans h2.symm)
    rw [heq]
    cases searchCircuitCompAux m s T pref (2 ^ (circuitEncLen m s - pref.length)) 0 [] <;> rfl
  · rfl

/-- **Unconditional Soundness of `circuitSelfReduce`:**
for any circuit `D`, if `checkCircuitMatchesTable m s T (circuitSelfReduce D m s T) = true`,
then `T ∈ coveredTables m s`. -/
theorem circuitSelfReduce_sound (D : BoolCircuit) (m s : ℕ) (T : Word)
    (hchk : checkCircuitMatchesTable m s T (circuitSelfReduce D m s T) = true) :
    T ∈ coveredTables m s := by
  obtain ⟨C, hdec, hct⟩ := (checkCircuitMatchesTable_iff m s T _).mp hchk
  obtain ⟨hwf, hnum, hsz⟩ := decodeCircuit_spec hdec
  exact (mem_coveredTables_iff m s T).mpr ⟨C, hwf, hnum, hsz, hct⟩

/-- **Completeness of `circuitSelfReduce`:**
if `D` decides `circuitMatchPrefixLang` on slice `dIn = diagQueryWidth m s`, then for every
`2 ^ m`-bit truth table `T ∈ coveredTables m s`, `circuitSelfReduce D m s T` produces a valid
circuit encoding matching `T`. -/
theorem circuitSelfReduce_complete {D : BoolCircuit} {m s : ℕ} {T : Word}
    (hT_len : T.length = 2 ^ m)
    (hD_comp : ComputesSlice D circuitMatchPrefixLang (diagQueryWidth m s))
    (hcov : T ∈ coveredTables m s) :
    checkCircuitMatchesTable m s T (circuitSelfReduce D m s T) = true := by
  obtain ⟨_, hD_num, hD_ev⟩ := hD_comp
  have hloop : ∀ (rem : ℕ) (pref : Word),
      pref.length + rem = circuitEncLen m s →
      (∃ suf : Word, suf.length = rem ∧ checkCircuitMatchesTable m s T (pref ++ suf) = true) →
      checkCircuitMatchesTable m s T (circuitSelfReduceLoop D m s T rem pref) = true := by
    intro rem
    induction rem with
    | zero =>
        intro pref _ ⟨suf, hsuf0, hchk⟩
        have hs : suf = [] := List.eq_nil_of_length_eq_zero hsuf0
        subst hs; simpa [circuitSelfReduceLoop] using hchk
    | succ rem ih =>
        intro pref hlen ⟨suf, hsuf_len, hchk⟩
        cases suf with
        | nil => simp at hsuf_len
        | cons b0 rest =>
            have hrest_len : rest.length = rem := by simp at hsuf_len; omega
            simp only [circuitSelfReduceLoop]
            set qPad := circuitMatchQueryWord m s T (pref ++ [false]) D.numInputs
            have hfit : 2 * (circuitMatchInner m s T (pref ++ [false])).length + 1 ≤
                diagQueryWidth m s :=
              circuitMatchInner_fits_diagQueryWidth hT_len (by simp; omega)
            have hq_len : qPad.length = diagQueryWidth m s := by
              dsimp only [qPad]; rw [hD_num]
              exact circuitMatchQueryWord_length hfit
            have hq_ev : D.eval qPad = circuitMatchPrefixLang qPad := hD_ev qPad hq_len
            have hq_iff : circuitMatchPrefixLang qPad = true ↔
                ∃ u : Word, u.length = rem ∧
                  checkCircuitMatchesTable m s T ((pref ++ [false]) ++ u) = true := by
              rw [circuitMatchPrefixLang_iff]
              simp only [qPad, fstWord_circuitMatchQueryWord, circuitMatchInner,
                fstWord_pairWord, sndWord_pairWord, unary_length, List.length_append,
                List.length_cons, List.length_nil]
              have hle : pref.length + 1 ≤ circuitEncLen m s := by omega
              have hsub : circuitEncLen m s - (pref.length + 1) = rem := by omega
              simp [hle, hsub]
            by_cases h0 : D.eval qPad = true
            · simp only [h0, ↓reduceIte]
              have h0' : circuitMatchPrefixLang qPad = true := hq_ev ▸ h0
              obtain ⟨u, hu_len, hu_chk⟩ := hq_iff.mp h0'
              exact ih (pref ++ [false]) (by simp; omega) ⟨u, hu_len, hu_chk⟩
            · simp only [h0]
              have hb0_true : b0 = true := by
                cases hb0 : b0 with
                | true => rfl
                | false =>
                    exfalso
                    apply h0
                    rw [hq_ev]
                    apply hq_iff.mpr
                    refine ⟨rest, hrest_len, ?_⟩
                    simpa [List.append_assoc, hb0] using hchk
              exact ih (pref ++ [true]) (by simp; omega)
                ⟨rest, hrest_len, by simpa [List.append_assoc, hb0_true] using hchk⟩
  obtain ⟨C, hwf, hnum, hsz, hct⟩ := (mem_coveredTables_iff m s T).mp hcov
  refine hloop (circuitEncLen m s) [] (by simp)
    ⟨encodeCircuit m s C, encodeCircuit_length m s C, ?_⟩
  simp only [List.nil_append]
  exact (checkCircuitMatchesTable_iff m s T _).mpr ⟨C, decodeCircuit_encodeCircuit hwf hnum hsz, hct⟩

/-! ## Section 4: Flagship MVW99 Win-Win Lower Bounds -/

/-- Canonical lex-first prefix diagonal language against circuit-size bound `g`:
on length `n`, uses `m = diagPrefixBits (g n + 1)` prefix bits and target size `g n + 1`. -/
def lexDiagLang (g : ℕ → ℕ) (x : Word) : Bool :=
  let n := x.length
  let s := g n + 1
  let m := diagPrefixBits s
  if m ≤ n then evalTable m (lexFirstHardTT m s) x else false

/-- Whenever `diagPrefixBits (g n + 1) ≤ n`, `lexDiagLang g` has NO circuit of size `≤ g n`. -/
theorem lexDiagLang_not_hasCircuitSize {g : ℕ → ℕ} {n : ℕ}
    (hm : diagPrefixBits (g n + 1) ≤ n) :
    ¬ HasCircuitSize (lexDiagLang g) n (g n) := by
  exact not_hasCircuitSize_of_lexFirstHardTT hm
    (circuitEncLen_lt_two_pow_diagPrefixBits_self (g n + 1))
    fun x hx => by simp [lexDiagLang, hx, hm]

/-- For every strictly sub-exponential `g`, `lexDiagLang g ∉ i.o.-SIZE(g)` (almost everywhere hard). -/
theorem lexDiagLang_not_inIOSize {g : ℕ → ℕ} (hg : IsSubExp g) :
    ¬ InIOSize (lexDiagLang g) g := by
  obtain ⟨N, hN⟩ := diagPrefixBits_le_of_isSubExp hg
  intro hio
  obtain ⟨n, hn, hsz⟩ := hio N
  exact lexDiagLang_not_hasCircuitSize (hN n hn) hsz

/-- **Symmetric Tournament Core (`s2RefereeEval_correct`):**
Given ANY well-formed circuit `D*` of size `≤ dSz` deciding `circuitMatchPrefixLang` on slice
`dIn = diagQueryWidth m s` where `circuitEncLen m s < 2 ^ m`, the honest witness
`wit* = pairWord (lexFirstHardTT m s) (pairWord (unary dSz) (encodeCircuit dIn dSz D*))`
irrefutably wins the `s2RefereeEval` tournament against ALL opponent words. -/
theorem s2RefereeEval_correct {m s dSz : ℕ} {Dstar : BoolCircuit}
    (hcnt : circuitEncLen m s < 2 ^ m)
    (hD_comp : ComputesSlice Dstar circuitMatchPrefixLang (diagQueryWidth m s))
    (hD_sz : Dstar.size ≤ dSz) (x : Word) :
    let dIn := diagQueryWidth m s
    let Tstar := lexFirstHardTT m s
    let wit := pairWord Tstar (pairWord (unary dSz) (encodeCircuit dIn dSz Dstar))
    (evalTable m Tstar x = true → ∀ w : Word, s2RefereeEval m s dIn x wit w = true) ∧
    (evalTable m Tstar x = false → ∀ u : Word, s2RefereeEval m s dIn x u wit = false) := by
  intro dIn Tstar wit
  obtain ⟨hT_len, hT_hard, hT_min⟩ := lexFirstHardTT_spec hcnt
  have hTstar_len : Tstar.length = 2 ^ m := hT_len
  have hdecD : decodeCircuit dIn dSz (encodeCircuit dIn dSz Dstar) = some Dstar :=
    decodeCircuit_encodeCircuit hD_comp.1 hD_comp.2.1 hD_sz
  constructor
  · intro hTx w
    unfold s2RefereeEval
    simp only [wit, fstWord_pairWord, sndWord_pairWord, unary_length, hTstar_len, ne_eq,
      not_true_eq_false, ↓reduceIte, hTx, Bool.true_eq_false]
    set t2 := fstWord w
    set r2 := sndWord w
    set dSz2 := (fstWord r2).length
    set d2 := sndWord r2
    by_cases ht2_len : t2.length = 2 ^ m
    · simp only [ht2_len, not_true_eq_false, ↓reduceIte]
      cases ht2x : evalTable m t2 x with
      | true => simp
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hne : Tstar ≠ t2 := by
            intro heq; rw [← heq, hTx] at ht2x; cases ht2x
          cases hlt : wordLexLt Tstar t2 with
          | true =>
              simp only [↓reduceIte]
              cases hdec2 : decodeCircuit dIn dSz2 d2 with
              | none => rfl
              | some D2 =>
                  dsimp only
                  cases hchk : checkCircuitMatchesTable m s Tstar (circuitSelfReduce D2 m s Tstar) with
                  | false => rfl
                  | true =>
                      have hcov := circuitSelfReduce_sound D2 m s Tstar hchk
                      obtain ⟨C, hwf, hnum, hsz, hct⟩ := (mem_coveredTables_iff m s Tstar).mp hcov
                      exact absurd hct (hT_hard C hwf hnum hsz)
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, hdecD]
              have hgt : wordLexLt t2 Tstar = true := by
                rcases wordLexLt_trichotomy (hTstar_len.trans ht2_len.symm) hne with h1 | h2
                · rw [h1] at hlt; cases hlt
                · exact h2
              obtain ⟨C, hwf, hnum, hsz, hct⟩ := hT_min t2 ht2_len hgt
              have hcov : t2 ∈ coveredTables m s :=
                (mem_coveredTables_iff m s t2).mpr ⟨C, hwf, hnum, hsz, hct⟩
              exact circuitSelfReduce_complete ht2_len hD_comp hcov
    · simp [ht2_len]
  · intro hTx u
    unfold s2RefereeEval
    simp only [wit, fstWord_pairWord, sndWord_pairWord, unary_length, hTstar_len, ne_eq,
      not_true_eq_false, ↓reduceIte, hTx, Bool.false_eq_true]
    set t1 := fstWord u
    set r1 := sndWord u
    set dSz1 := (fstWord r1).length
    set d1 := sndWord r1
    by_cases ht1_len : t1.length = 2 ^ m
    · simp only [ht1_len, not_true_eq_false, ↓reduceIte]
      cases ht1x : evalTable m t1 x with
      | false => simp
      | true =>
          simp only [Bool.true_eq_false, ↓reduceIte]
          have hne : t1 ≠ Tstar := by
            intro heq; rw [heq, hTx] at ht1x; cases ht1x
          cases hlt : wordLexLt t1 Tstar with
          | true =>
              simp only [↓reduceIte, hdecD, Bool.not_eq_false']
              obtain ⟨C, hwf, hnum, hsz, hct⟩ := hT_min t1 ht1_len hlt
              have hcov : t1 ∈ coveredTables m s :=
                (mem_coveredTables_iff m s t1).mpr ⟨C, hwf, hnum, hsz, hct⟩
              exact circuitSelfReduce_complete ht1_len hD_comp hcov
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases hdec1 : decodeCircuit dIn dSz1 d1 with
              | none => rfl
              | some D1 =>
                  dsimp only
                  cases hchk : checkCircuitMatchesTable m s Tstar (circuitSelfReduce D1 m s Tstar) with
                  | false => rfl
                  | true =>
                      have hcov := circuitSelfReduce_sound D1 m s Tstar hchk
                      obtain ⟨C, hwf, hnum, hsz, hct⟩ := (mem_coveredTables_iff m s Tstar).mp hcov
                      exact absurd hct (hT_hard C hwf hnum hsz)
    · simp [ht1_len]

/-- Construct the concrete pure `WordProg` referee for `lexDiagLang g` from any pure `WordProg`
`pG` computing `unary (g |x|)` on `pairWord x (unary B)`. -/
def makeS2LexRefereeProg (pG : WordProg) : WordProg :=
  let pTriple : OracleProg := .prim .fst
  let pB : OracleProg := .prim .snd
  let pX : OracleProg := .comp (.prim .fst) pTriple
  let pUW : OracleProg := .comp (.prim .snd) pTriple
  let pS0 : OracleProg := .comp pG.1 (.pair pX pB)
  let pS : OracleProg := .comp (.prim (.cons true)) pS0
  let pParams : OracleProg := .comp (.prim .diagParams) (.pair pS pB)
  let pM : OracleProg := .comp (.prim .fst) pParams
  let pDIn : OracleProg := .comp (.prim .snd) pParams
  let pInBounds : OracleProg := .comp (.prim .lenLe) (.pair pM pX)
  let pRef : OracleProg :=
    .comp (.prim .s2LexReferee) (.pair pM (.pair pS (.pair pDIn (.pair pX pUW))))
  let prog : OracleProg := .comp (.prim .and) (.pair pInBounds pRef)
  ⟨prog, by
    dsimp only [prog, pInBounds, pRef, pM, pS, pDIn, pX, pUW, pParams, pS0, pTriple, pB,
      OracleProg.IsPure]
    exact ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨pG.2, ⟨⟨trivial, trivial⟩,
      trivial⟩⟩⟩, trivial⟩⟩⟩, ⟨trivial, trivial⟩⟩⟩, ⟨trivial, ⟨⟨trivial, ⟨trivial,
      ⟨⟨trivial, ⟨pG.2, ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩, ⟨⟨trivial, ⟨pG.2,
      ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨pG.2, ⟨⟨trivial, trivial⟩,
      trivial⟩⟩⟩, trivial⟩⟩⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **Case-2 `E`-Scale Simulation (`lexDiagLang_inS2E_of_circuitMatchPrefix`):**
If `g` is `E`-time constructible, `circuitMatchPrefixLang ∈ SIZE(f)`, and the circuit size `f(dIn)`
at `dIn = diagQueryWidth (diagPrefixBits (g n + 1)) (g n + 1)` satisfies `dIn + f(dIn) ≤ 2^{c n + c}`,
then `lexDiagLang g ∈ S_2^E` (and hence `lexDiagLang g ∈ Σ_2^E ∩ Π_2^E`). -/
theorem lexDiagLang_inS2E_of_circuitMatchPrefix
    {f g : ℕ → ℕ}
    (hg_cons : IsETimeConstructible g)
    (hbudget : ∃ c : ℕ, ∀ n : ℕ,
      let s := g n + 1
      let m := diagPrefixBits s
      let dIn := diagQueryWidth m s
      dIn + f dIn ≤ 2 ^ (c * n + c))
    (hNP_small : InSize circuitMatchPrefixLang f) :
    InS2E (lexDiagLang g) := by
  obtain ⟨pG, cG, hpG⟩ := hg_cons
  obtain ⟨cB, hBnd⟩ := hbudget
  let cTot := max cG (2 * cB + 8)
  refine ⟨makeS2LexRefereeProg pG, cTot, fun x B hB => ?_⟩
  set n := x.length
  set s := g n + 1
  set m := diagPrefixBits s
  set dIn := diagQueryWidth m s
  have hBG : 2 ^ (cG * n + cG) ≤ B :=
    le_trans (Nat.pow_le_pow_right (by decide) (by
      have hc : cG ≤ cTot := le_max_left _ _
      have hm : cG * n ≤ cTot * n := Nat.mul_le_mul_right n hc
      omega)) hB
  have hBB : 2 ^ (cB * n + cB) ≤ B :=
    le_trans (Nat.pow_le_pow_right (by decide) (by
      have hc : cB ≤ cTot := by have := le_max_right cG (2 * cB + 8); omega
      have hm : cB * n ≤ cTot * n := Nat.mul_le_mul_right n hc
      omega)) hB
  have hdIn_le : dIn ≤ B := le_trans (le_trans (Nat.le_add_right _ _) (hBnd n)) hBB
  have hm_le_dIn : m ≤ dIn := by unfold dIn diagQueryWidth; omega
  have hm_le_B : m ≤ B := le_trans hm_le_dIn hdIn_le
  have hpG_eq : runWord pG (pairWord x (unary B)) = unary (g n) := hpG x B hBG
  have hrun_eq : ∀ u w : Word,
      wordToBool (runWord (makeS2LexRefereeProg pG) (pairWord (tripleWord x u w) (unary B))) =
        (decide (m ≤ n) && s2RefereeEval m s dIn x u w) := by
    intro u w
    have hwtb : ∀ b : Bool, wordToBool [b] = b := fun b => by cases b <;> rfl
    have hG : (runProg emptyOracle pG.1 (pairWord x (unary B))).val = unary (g n) := hpG_eq
    have hm_min : min (diagPrefixBits (g x.length + 1)) B = diagPrefixBits (g x.length + 1) :=
      Nat.min_eq_left hm_le_B
    have hd_min : min (diagQueryWidth (diagPrefixBits (g x.length + 1)) (g x.length + 1)) B =
        diagQueryWidth (diagPrefixBits (g x.length + 1)) (g x.length + 1) :=
      Nat.min_eq_left hdIn_le
    simp only [makeS2LexRefereeProg, runWord, runProg, PrimOp.eval, fstWord_pairWord,
      sndWord_pairWord, tripleWord, hG, List.length_cons, unary_length, hwtb, hm_min, hd_min,
      s, m, dIn, n]
  obtain ⟨Dstar, hD_sz, hD_comp⟩ := hNP_small dIn
  have hcnt : circuitEncLen m s < 2 ^ m := circuitEncLen_lt_two_pow_diagPrefixBits_self s
  set Tstar := lexFirstHardTT m s
  set dSz := f dIn
  set wit := pairWord Tstar (pairWord (unary dSz) (encodeCircuit dIn dSz Dstar))
  have hwit_le : wit.length ≤ B := by
    have hT_len : Tstar.length = 2 ^ m := (lexFirstHardTT_spec hcnt).1
    have h2m_le_dIn : 2 ^ m ≤ dIn := by unfold dIn diagQueryWidth; omega
    have hD_le : dIn + dSz ≤ 2 ^ (cB * n + cB) := hBnd n
    have hce := circuitEncLen_le dIn dSz
    have hlog : Nat.log2 (dIn + dSz + 1) + 3 ≤ 2 ^ (cB * n + cB + 2) := by
      have h1 : dIn + dSz + 1 ≤ 2 ^ (cB * n + cB + 1) := by
        have hpos : 1 ≤ 2 ^ (cB * n + cB) := Nat.one_le_pow _ 2 (by decide)
        have hpow : 2 ^ (cB * n + cB + 1) = 2 * 2 ^ (cB * n + cB) := by rw [Nat.pow_succ]; ring
        omega
      have h2 := log2_mono h1
      rw [log2_two_pow] at h2
      have h3 : cB * n + cB + 1 + 3 ≤ 2 ^ (cB * n + cB + 2) := by
        have hgen : ∀ k : ℕ, k + 4 ≤ 2 ^ (k + 2) := by
          intro k; induction k with
          | zero => decide
          | succ k ihk =>
              have : 2 ^ ((k + 1) + 2) = 2 * 2 ^ (k + 2) := by rw [Nat.pow_succ]; ring
              omega
        exact hgen (cB * n + cB)
      omega
    have hce_bound : circuitEncLen dIn dSz ≤ 2 ^ (2 * (cB * n + cB) + 5) := by
      have h1 : dSz + 1 ≤ 2 ^ (cB * n + cB + 1) := by
        have hpos : 1 ≤ 2 ^ (cB * n + cB) := Nat.one_le_pow _ 2 (by decide)
        have hpow : 2 ^ (cB * n + cB + 1) = 2 * 2 ^ (cB * n + cB) := by rw [Nat.pow_succ]; ring
        omega
      calc circuitEncLen dIn dSz
          ≤ 4 * (dSz + 1) * (Nat.log2 (dIn + dSz + 1) + 3) := hce
        _ ≤ 2 ^ 2 * 2 ^ (cB * n + cB + 1) * 2 ^ (cB * n + cB + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) hlog
        _ = 2 ^ (2 * (cB * n + cB) + 5) := by
            rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hwlen : wit.length = 2 * 2 ^ m + 2 * dSz + circuitEncLen dIn dSz + 2 := by
      simp [wit, hT_len]; omega
    have hle_tot : 2 * 2 ^ m + 2 * dSz + circuitEncLen dIn dSz + 2 ≤ 2 ^ (cTot * n + cTot) := by
      have h1 : 2 ^ (cB * n + cB) ≤ 2 ^ (2 * (cB * n + cB) + 5) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 * 2 ^ m + 2 * dSz + circuitEncLen dIn dSz + 2 ≤
          8 * 2 ^ (2 * (cB * n + cB) + 5) := by
        have hpos : 1 ≤ 2 ^ (2 * (cB * n + cB) + 5) := Nat.one_le_pow _ 2 (by decide)
        omega
      have h3 : 8 * 2 ^ (2 * (cB * n + cB) + 5) = 2 ^ (2 * (cB * n + cB) + 8) := by
        have h8 : 8 = 2 ^ 3 := by decide
        rw [h8, ← Nat.pow_add]; congr 1; omega
      have h4 : 2 * (cB * n + cB) + 8 ≤ cTot * n + cTot := by
        have hc : 2 * cB + 8 ≤ cTot := le_max_right _ _
        have hmul : (2 * cB + 8) * n ≤ cTot * n := Nat.mul_le_mul_right n hc
        have hlin : 2 * (cB * n) ≤ (2 * cB + 8) * n := by
          calc 2 * (cB * n) = (2 * cB) * n := by ring
            _ ≤ (2 * cB + 8) * n := Nat.mul_le_mul_right n (by omega)
        omega
      exact le_trans h2 (h3 ▸ Nat.pow_le_pow_right (by decide) h4)
    omega
  obtain ⟨hWinT, hWinF⟩ := s2RefereeEval_correct hcnt hD_comp hD_sz x
  constructor
  · intro hLx
    unfold lexDiagLang at hLx
    dsimp only at hLx
    split_ifs at hLx with hmn
    refine ⟨wit, hwit_le, fun w _ => ?_⟩
    rw [hrun_eq wit w]
    have hmn' : m ≤ n := hmn
    have hw' : s2RefereeEval m s dIn x wit w = true := hWinT hLx w
    simp only [hmn', decide_true, Bool.true_and, hw']
  · intro hLx
    unfold lexDiagLang at hLx
    dsimp only at hLx
    by_cases hmn : m ≤ n
    · have hmn0 : diagPrefixBits (g x.length + 1) ≤ x.length := hmn
      simp only [hmn0, ↓reduceIte] at hLx
      refine ⟨wit, hwit_le, fun u _ => ?_⟩
      rw [hrun_eq u wit]
      have hu' : s2RefereeEval m s dIn x u wit = false := hWinF hLx u
      simp only [hmn, decide_true, Bool.true_and, hu']
    · refine ⟨[], Nat.zero_le _, fun u _ => ?_⟩
      rw [hrun_eq u []]
      simp only [hmn, decide_false, Bool.false_and]

/-- **Case-2 `EXP`-Scale Simulation (`lexDiagLang_inS2EXP_of_circuitMatchPrefix`):**
Same concrete `S_2` tournament at `EXP`-scale (`2 ^ (c * (n + 1) ^ d)`), accommodating full
polynomial blowups `halfExp (c * (halfExp n + 1) ^ d) ≤ 2 ^ (n ^ K)`. -/
theorem lexDiagLang_inS2EXP_of_circuitMatchPrefix
    {f g : ℕ → ℕ}
    (hg_cons : IsEXPTimeConstructible g)
    (hbudget : ∃ c d : ℕ, ∀ n : ℕ,
      let s := g n + 1
      let m := diagPrefixBits s
      let dIn := diagQueryWidth m s
      dIn + f dIn ≤ 2 ^ (c * (n + 1) ^ d))
    (hNP_small : InSize circuitMatchPrefixLang f) :
    InS2EXP (lexDiagLang g) := by
  obtain ⟨pG, cG, dG, hpG⟩ := hg_cons
  obtain ⟨cB, dB, hBnd⟩ := hbudget
  let dTot := max dG dB
  let cTot := max cG (2 * cB + 8)
  refine ⟨makeS2LexRefereeProg pG, cTot, dTot, fun x B hB => ?_⟩
  set n := x.length
  set s := g n + 1
  set m := diagPrefixBits s
  set dIn := diagQueryWidth m s
  have h1pow : 1 ≤ (n + 1) ^ dTot := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hBG : 2 ^ (cG * (n + 1) ^ dG) ≤ B := by
    have h1 : (n + 1) ^ dG ≤ (n + 1) ^ dTot :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
    have h2 : cG * (n + 1) ^ dG ≤ cTot * (n + 1) ^ dTot :=
      Nat.mul_le_mul (le_max_left _ _) h1
    exact le_trans (Nat.pow_le_pow_right (by decide) h2) hB
  have hBB : 2 ^ (cB * (n + 1) ^ dB) ≤ B := by
    have h1 : (n + 1) ^ dB ≤ (n + 1) ^ dTot :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
    have h2 : cB * (n + 1) ^ dB ≤ cTot * (n + 1) ^ dTot :=
      Nat.mul_le_mul (by have := le_max_right cG (2 * cB + 8); omega) h1
    exact le_trans (Nat.pow_le_pow_right (by decide) h2) hB
  have hdIn_le : dIn ≤ B := le_trans (le_trans (Nat.le_add_right _ _) (hBnd n)) hBB
  have hm_le_dIn : m ≤ dIn := by unfold dIn diagQueryWidth; omega
  have hm_le_B : m ≤ B := le_trans hm_le_dIn hdIn_le
  have hpG_eq : runWord pG (pairWord x (unary B)) = unary (g n) := hpG x B hBG
  have hrun_eq : ∀ u w : Word,
      wordToBool (runWord (makeS2LexRefereeProg pG) (pairWord (tripleWord x u w) (unary B))) =
        (decide (m ≤ n) && s2RefereeEval m s dIn x u w) := by
    intro u w
    have hwtb : ∀ b : Bool, wordToBool [b] = b := fun b => by cases b <;> rfl
    have hG : (runProg emptyOracle pG.1 (pairWord x (unary B))).val = unary (g n) := hpG_eq
    have hm_min : min (diagPrefixBits (g x.length + 1)) B = diagPrefixBits (g x.length + 1) :=
      Nat.min_eq_left hm_le_B
    have hd_min : min (diagQueryWidth (diagPrefixBits (g x.length + 1)) (g x.length + 1)) B =
        diagQueryWidth (diagPrefixBits (g x.length + 1)) (g x.length + 1) :=
      Nat.min_eq_left hdIn_le
    simp only [makeS2LexRefereeProg, runWord, runProg, PrimOp.eval, fstWord_pairWord,
      sndWord_pairWord, tripleWord, hG, List.length_cons, unary_length, hwtb, hm_min, hd_min,
      s, m, dIn, n]
  obtain ⟨Dstar, hD_sz, hD_comp⟩ := hNP_small dIn
  have hcnt : circuitEncLen m s < 2 ^ m := circuitEncLen_lt_two_pow_diagPrefixBits_self s
  set Tstar := lexFirstHardTT m s
  set dSz := f dIn
  set wit := pairWord Tstar (pairWord (unary dSz) (encodeCircuit dIn dSz Dstar))
  have hwit_le : wit.length ≤ B := by
    have hT_len : Tstar.length = 2 ^ m := (lexFirstHardTT_spec hcnt).1
    have h2m_le_dIn : 2 ^ m ≤ dIn := by unfold dIn diagQueryWidth; omega
    set E := cB * (n + 1) ^ dB
    have hD_le : dIn + dSz ≤ 2 ^ E := hBnd n
    have hce := circuitEncLen_le dIn dSz
    have hlog : Nat.log2 (dIn + dSz + 1) + 3 ≤ 2 ^ (E + 2) := by
      have h1 : dIn + dSz + 1 ≤ 2 ^ (E + 1) := by
        have hpos : 1 ≤ 2 ^ E := Nat.one_le_pow _ 2 (by decide)
        have hpow : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [Nat.pow_succ]; ring
        omega
      have h2 := log2_mono h1
      rw [log2_two_pow] at h2
      have h3 : E + 4 ≤ 2 ^ (E + 2) := by
        have hgen : ∀ k : ℕ, k + 4 ≤ 2 ^ (k + 2) := by
          intro k; induction k with
          | zero => decide
          | succ k ihk =>
              have : 2 ^ ((k + 1) + 2) = 2 * 2 ^ (k + 2) := by rw [Nat.pow_succ]; ring
              omega
        exact hgen E
      omega
    have hce_bound : circuitEncLen dIn dSz ≤ 2 ^ (2 * E + 5) := by
      have h1 : dSz + 1 ≤ 2 ^ (E + 1) := by
        have hpos : 1 ≤ 2 ^ E := Nat.one_le_pow _ 2 (by decide)
        have hpow : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [Nat.pow_succ]; ring
        omega
      calc circuitEncLen dIn dSz
          ≤ 4 * (dSz + 1) * (Nat.log2 (dIn + dSz + 1) + 3) := hce
        _ ≤ 2 ^ 2 * 2 ^ (E + 1) * 2 ^ (E + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) hlog
        _ = 2 ^ (2 * E + 5) := by
            rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hwlen : wit.length = 2 * 2 ^ m + 2 * dSz + circuitEncLen dIn dSz + 2 := by
      simp [wit, hT_len]; omega
    have hle_tot : 2 * 2 ^ m + 2 * dSz + circuitEncLen dIn dSz + 2 ≤
        2 ^ (cTot * (n + 1) ^ dTot) := by
      have h1 : 2 ^ E ≤ 2 ^ (2 * E + 5) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 * 2 ^ m + 2 * dSz + circuitEncLen dIn dSz + 2 ≤ 8 * 2 ^ (2 * E + 5) := by
        have hpos : 1 ≤ 2 ^ (2 * E + 5) := Nat.one_le_pow _ 2 (by decide)
        omega
      have h3 : 8 * 2 ^ (2 * E + 5) = 2 ^ (2 * E + 8) := by
        have h8 : 8 = 2 ^ 3 := by decide
        rw [h8, ← Nat.pow_add]; congr 1; omega
      have h4 : 2 * E + 8 ≤ cTot * (n + 1) ^ dTot := by
        have hd : (n + 1) ^ dB ≤ (n + 1) ^ dTot :=
          Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
        have hc : 2 * cB + 8 ≤ cTot := le_max_right _ _
        have hE : 2 * E ≤ 2 * cB * (n + 1) ^ dTot := by
          calc 2 * E = 2 * cB * (n + 1) ^ dB := by dsimp only [E]; ring
            _ ≤ 2 * cB * (n + 1) ^ dTot := Nat.mul_le_mul_left _ hd
        have h8 : 8 ≤ 8 * (n + 1) ^ dTot := Nat.le_mul_of_pos_right 8 (by omega)
        have hsum : (2 * cB + 8) * (n + 1) ^ dTot =
            2 * cB * (n + 1) ^ dTot + 8 * (n + 1) ^ dTot := by ring
        have hct : (2 * cB + 8) * (n + 1) ^ dTot ≤ cTot * (n + 1) ^ dTot :=
          Nat.mul_le_mul_right _ hc
        omega
      exact le_trans h2 (h3 ▸ Nat.pow_le_pow_right (by decide) h4)
    omega
  obtain ⟨hWinT, hWinF⟩ := s2RefereeEval_correct hcnt hD_comp hD_sz x
  constructor
  · intro hLx
    unfold lexDiagLang at hLx
    dsimp only at hLx
    split_ifs at hLx with hmn
    refine ⟨wit, hwit_le, fun w _ => ?_⟩
    rw [hrun_eq wit w]
    have hmn' : m ≤ n := hmn
    have hw' : s2RefereeEval m s dIn x wit w = true := hWinT hLx w
    simp only [hmn', decide_true, Bool.true_and, hw']
  · intro hLx
    unfold lexDiagLang at hLx
    dsimp only at hLx
    by_cases hmn : m ≤ n
    · have hmn0 : diagPrefixBits (g x.length + 1) ≤ x.length := hmn
      simp only [hmn0, ↓reduceIte] at hLx
      refine ⟨wit, hwit_le, fun u _ => ?_⟩
      rw [hrun_eq u wit]
      have hu' : s2RefereeEval m s dIn x u wit = false := hWinF hLx u
      simp only [hmn, decide_true, Bool.true_and, hu']
    · refine ⟨[], Nat.zero_le _, fun u _ => ?_⟩
      rw [hrun_eq u []]
      simp only [hmn, decide_false, Bool.false_and]

/-- **Flagship Parametric MVW99 Win-Win Trade-Off (`E`-scale):**
For ANY `E`-time constructible strictly sub-exponential `g` and ANY `f` whose evaluation at
`dIn = diagQueryWidth (diagPrefixBits (g n + 1)) (g n + 1)` stays inside `2 ^ {O(n)}`:
- Either `circuitMatchPrefixLang ∈ NP ∩ E` fails `SIZE(f)` (hence `E`, `Δ_2^E`, `MA_E`, `S_2^E`,
  and `Σ_2^E ∩ Π_2^E` all fail `SIZE(f)`), OR
- `lexDiagLang g ∈ S_2^E ⊆ Σ_2^E ∩ Π_2^E` fails `i.o.-SIZE(g)` (almost everywhere hard!). -/
theorem mvw99_parametric_s2E_win_win {f g : ℕ → ℕ}
    (hg_cons : IsETimeConstructible g)
    (hg_sub : IsSubExp g)
    (hbudget : ∃ c : ℕ, ∀ n : ℕ,
      let s := g n + 1
      let m := diagPrefixBits s
      let dIn := diagQueryWidth m s
      dIn + f dIn ≤ 2 ^ (c * n + c)) :
    (InNP circuitMatchPrefixLang ∧ InE circuitMatchPrefixLang ∧
        ¬ InSize circuitMatchPrefixLang f) ∨
      (InS2E (lexDiagLang g) ∧ InSigma2E (lexDiagLang g) ∧ InPi2E (lexDiagLang g) ∧
        ¬ InIOSize (lexDiagLang g) g) := by
  by_cases hsmall : InSize circuitMatchPrefixLang f
  · right
    have hs2 := lexDiagLang_inS2E_of_circuitMatchPrefix hg_cons hbudget hsmall
    obtain ⟨hsig, hpi⟩ := inS2E_subset_inSigma2E_cap_Pi2E hs2
    exact ⟨hs2, hsig, hpi, lexDiagLang_not_inIOSize hg_sub⟩
  · left
    exact ⟨circuitMatchPrefixLang_inNP, circuitMatchPrefixLang_inE, hsmall⟩

/-- **Flagship Parametric MVW99 Win-Win Trade-Off (`EXP`-scale):**
For ANY `EXP`-time constructible strictly sub-exponential `g` and ANY `f` whose evaluation at
`dIn = diagQueryWidth (diagPrefixBits (g n + 1)) (g n + 1)` stays inside `2 ^ (c * (n + 1) ^ d)`:
either `circuitMatchPrefixLang ∈ NP ∩ E` fails `SIZE(f)` or
`lexDiagLang g ∈ S_2^{EXP} ⊆ Σ_2^{EXP} ∩ Π_2^{EXP}` fails `i.o.-SIZE(g)`. -/
theorem mvw99_parametric_s2EXP_win_win {f g : ℕ → ℕ}
    (hg_cons : IsEXPTimeConstructible g)
    (hg_sub : IsSubExp g)
    (hbudget : ∃ c d : ℕ, ∀ n : ℕ,
      let s := g n + 1
      let m := diagPrefixBits s
      let dIn := diagQueryWidth m s
      dIn + f dIn ≤ 2 ^ (c * (n + 1) ^ d)) :
    (InNP circuitMatchPrefixLang ∧ InE circuitMatchPrefixLang ∧
        ¬ InSize circuitMatchPrefixLang f) ∨
      (InS2EXP (lexDiagLang g) ∧ InSigma2EXP (lexDiagLang g) ∧ InPi2EXP (lexDiagLang g) ∧
        ¬ InIOSize (lexDiagLang g) g) := by
  by_cases hsmall : InSize circuitMatchPrefixLang f
  · right
    have hs2 := lexDiagLang_inS2EXP_of_circuitMatchPrefix hg_cons hbudget hsmall
    obtain ⟨hsig, hpi⟩ := inS2EXP_subset_inSigma2EXP_cap_Pi2EXP hs2
    exact ⟨hs2, hsig, hpi, lexDiagLang_not_inIOSize hg_sub⟩
  · left
    exact ⟨circuitMatchPrefixLang_inNP, circuitMatchPrefixLang_inE, hsmall⟩

/-- **Unconditional `E`-Scale Half-Exponential Lower Bound (`S_2^E` and `Σ_2^E ∩ Π_2^E`):**
Unconditionally exhibits a concrete language `L ∈ S_2^E ⊆ Σ_2^E ∩ Π_2^E` failing `SIZE(halfExpE)`,
where `halfExpE` is super-polynomial, super-quasipolynomial, and strictly sub-exponential. -/
theorem mvw99_s2E_sigma2E_halfExpE_lb :
    ∃ L : Lang, InS2E L ∧ InSigma2E L ∧ InPi2E L ∧ ¬ InSize L halfExpE := by
  have hbudget : ∃ c : ℕ, ∀ n : ℕ,
      let s := halfExpE n + 1
      let m := diagPrefixBits s
      let dIn := diagQueryWidth m s
      dIn + halfExp dIn ≤ 2 ^ (c * n + c) := by
    obtain ⟨C, hC1, hC⟩ := halfExp_comp_halfExpE_log_upper 24000 64
    let d0 := diagQueryWidth (diagPrefixBits (halfExpE 0 + 1)) (halfExpE 0 + 1)
    let d1 := diagQueryWidth (diagPrefixBits (halfExpE 1 + 1)) (halfExpE 1 + 1)
    let B0 := max (d0 + halfExp d0) (d1 + halfExp d1)
    refine ⟨max (C + 2) (B0 + 2), fun n => ?_⟩
    set s := halfExpE n + 1
    set m := diagPrefixBits s
    set dIn := diagQueryWidth m s
    by_cases hn2 : 2 ≤ n
    · have hdIn_le : dIn ≤ 2000 * (s + 2) * (Nat.log2 (s + 2) + 4) + 64 :=
        diagQueryWidth_diagPrefixBits_le s
      have harg_le : 2000 * (s + 2) * (Nat.log2 (s + 2) + 4) + 64 ≤
          24000 * (halfExpE n + 1) * (Nat.log2 (halfExpE n + 2) + 2) + 64 := by
        have hs2 : s + 2 ≤ 3 * (halfExpE n + 1) := by dsimp only [s]; omega
        have hlog : Nat.log2 (s + 2) + 4 ≤ 4 * (Nat.log2 (halfExpE n + 2) + 2) := by
          have h1 : s + 2 ≤ 2 * (halfExpE n + 2) := by dsimp only [s]; omega
          have h2 := log2_mono h1
          have h2y : Nat.log2 (2 * (halfExpE n + 2)) ≤ Nat.log2 (halfExpE n + 2) + 1 := by
            have hlt := lt_two_pow_log2_succ (r := halfExpE n + 2) (by omega)
            have hlt2 : 2 * (halfExpE n + 2) < 2 ^ (Nat.log2 (halfExpE n + 2) + 2) := by
              have : 2 ^ (Nat.log2 (halfExpE n + 2) + 2) =
                  2 * 2 ^ (Nat.log2 (halfExpE n + 2) + 1) := by rw [Nat.pow_succ]; ring
              omega
            by_contra h
            have hge : Nat.log2 (halfExpE n + 2) + 2 ≤ Nat.log2 (2 * (halfExpE n + 2)) := by omega
            have hpow := (Nat.le_log2 (by omega)).mp hge
            omega
          omega
        calc 2000 * (s + 2) * (Nat.log2 (s + 2) + 4) + 64
            ≤ 2000 * (3 * (halfExpE n + 1)) * (4 * (Nat.log2 (halfExpE n + 2) + 2)) + 64 :=
                Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 2000 hs2) hlog) 64
          _ = 24000 * (halfExpE n + 1) * (Nat.log2 (halfExpE n + 2) + 2) + 64 := by ring
      have hh_le : halfExp dIn ≤ 2 ^ (C * n) :=
        le_trans (halfExp_mono (le_trans hdIn_le harg_le)) (hC n hn2)
      have hdIn_lt_h : dIn < halfExp dIn := le_halfExp_succ dIn
      have hsum : dIn + halfExp dIn ≤ 2 ^ (C * n + 1) := by
        have hpow : 2 ^ (C * n + 1) = 2 * 2 ^ (C * n) := by rw [Nat.pow_succ]; ring
        omega
      have hexp : C * n + 1 ≤ max (C + 2) (B0 + 2) * n + max (C + 2) (B0 + 2) := by
        have hc : C + 2 ≤ max (C + 2) (B0 + 2) := le_max_left _ _
        have hmul : (C + 2) * n ≤ max (C + 2) (B0 + 2) * n := Nat.mul_le_mul_right n hc
        have hlin : C * n ≤ (C + 2) * n := Nat.mul_le_mul_right n (by omega)
        omega
      exact le_trans hsum (Nat.pow_le_pow_right (by decide) hexp)
    · have h01 : n = 0 ∨ n = 1 := by omega
      have hleB0 : dIn + halfExp dIn ≤ B0 := by
        rcases h01 with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      have hB0_pow : B0 ≤ 2 ^ (max (C + 2) (B0 + 2) * n + max (C + 2) (B0 + 2)) := by
        have h1 : B0 < 2 ^ B0 := Nat.lt_two_pow_self
        have h2 : B0 ≤ max (C + 2) (B0 + 2) * n + max (C + 2) (B0 + 2) := by
          have := le_max_right (C + 2) (B0 + 2); omega
        exact le_trans (Nat.le_of_lt h1) (Nat.pow_le_pow_right (by decide) h2)
      exact le_trans hleB0 hB0_pow
  rcases mvw99_parametric_s2E_win_win halfExpE_isETimeConstructible halfExpE_isSubExp hbudget with
    ⟨_, hE, hnot⟩ | ⟨hs2, hsig, hpi, hnotIO⟩
  · have hs2 := inE_subset_inS2E hE
    obtain ⟨hsig, hpi⟩ := inS2E_subset_inSigma2E_cap_Pi2E hs2
    refine ⟨circuitMatchPrefixLang, hs2, hsig, hpi, fun hsz => hnot ?_⟩
    exact hsz.mono halfExpE_le_halfExp
  · refine ⟨lexDiagLang halfExpE, hs2, hsig, hpi, fun hsz => hnotIO fun N => ⟨N, le_refl _, hsz N⟩⟩

/-- **Unconditional `EXP`-Scale Exact `halfExp` Lower Bound (`S_2^{EXP}` and `Σ_2^{EXP} ∩ Π_2^{EXP}`):**
Unconditionally exhibits a concrete language `L ∈ S_2^{EXP} ⊆ Σ_2^{EXP} ∩ Π_2^{EXP}` failing
`SIZE(halfExp)` for the exact functional square root `halfExp` (`halfExp (halfExp n) = 2 ^ n`). -/
theorem mvw99_s2EXP_sigma2EXP_halfExp_lb :
    ∃ L : Lang, InS2EXP L ∧ InSigma2EXP L ∧ InPi2EXP L ∧ ¬ InSize L halfExp := by
  have hbudget : ∃ c d : ℕ, ∀ n : ℕ,
      let s := halfExp n + 1
      let m := diagPrefixBits s
      let dIn := diagQueryWidth m s
      dIn + halfExp dIn ≤ 2 ^ (c * (n + 1) ^ d) := by
    obtain ⟨K, N, hK1, hK⟩ := halfExp_poly_comp_upper 80000 2
    -- For `n < N`, bound finite prefix by a constant `B0`:
    let fVal (k : ℕ) : ℕ :=
      let s := halfExp k + 1
      let dIn := diagQueryWidth (diagPrefixBits s) s
      dIn + halfExp dIn
    let B0 := ((List.range N).map fVal).foldl max 0
    refine ⟨B0 + 2, K, fun n => ?_⟩
    set s := halfExp n + 1
    set m := diagPrefixBits s
    set dIn := diagQueryWidth m s
    by_cases hnN : N ≤ n
    · have hdIn_le : dIn ≤ 2000 * (s + 2) * (Nat.log2 (s + 2) + 4) + 64 :=
        diagQueryWidth_diagPrefixBits_le s
      have harg_le : dIn ≤ 80000 * (halfExp n + 1) ^ 2 := by
        have hs2 : s + 2 ≤ 3 * (halfExp n + 1) := by dsimp only [s]; omega
        have hlog : Nat.log2 (s + 2) + 4 ≤ 6 * (halfExp n + 1) := by
          have h1 : 2 ^ Nat.log2 (s + 2) ≤ s + 2 := two_pow_log2_le (by omega)
          have h2 : Nat.log2 (s + 2) < 2 ^ Nat.log2 (s + 2) := Nat.lt_two_pow_self
          have h3 : Nat.log2 (s + 2) ≤ s + 2 := le_trans (Nat.le_of_lt h2) h1
          omega
        have hpos : 1 ≤ (halfExp n + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
        have h64 : 64 ≤ 64 * (halfExp n + 1) ^ 2 := Nat.le_mul_of_pos_right 64 hpos
        calc dIn ≤ 2000 * (s + 2) * (Nat.log2 (s + 2) + 4) + 64 := hdIn_le
          _ ≤ 2000 * (3 * (halfExp n + 1)) * (6 * (halfExp n + 1)) + 64 * (halfExp n + 1) ^ 2 :=
              Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2000 hs2) hlog) h64
          _ = 36064 * (halfExp n + 1) ^ 2 := by ring
          _ ≤ 80000 * (halfExp n + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
      have hh_le : halfExp dIn ≤ 2 ^ (n ^ K) :=
        le_trans (halfExp_mono harg_le) (hK n hnN)
      have hdIn_lt_h : dIn < halfExp dIn := le_halfExp_succ dIn
      have hsum : dIn + halfExp dIn ≤ 2 ^ (n ^ K + 1) := by
        have hpow : 2 ^ (n ^ K + 1) = 2 * 2 ^ (n ^ K) := by rw [Nat.pow_succ]; ring
        omega
      have hexp : n ^ K + 1 ≤ (B0 + 2) * (n + 1) ^ K := by
        have h1 : n ^ K ≤ (n + 1) ^ K := Nat.pow_le_pow_left (Nat.le_succ n) K
        have h2 : 1 ≤ (n + 1) ^ K := Nat.one_le_pow K _ (Nat.succ_pos n)
        have h3 : 2 * (n + 1) ^ K ≤ (B0 + 2) * (n + 1) ^ K := Nat.mul_le_mul_right _ (by omega)
        omega
      exact le_trans hsum (Nat.pow_le_pow_right (by decide) hexp)
    · have hn_lt : n < N := by omega
      have hle_fold : ∀ (xs : List ℕ) (init a : ℕ), a ∈ xs → a ≤ xs.foldl max init := by
        intro xs
        induction xs with
        | nil => intro _ _ h; cases h
        | cons x rest ih =>
            intro init a ha
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp ha with rfl | hmem
            · have hmono : ∀ (ys : List ℕ) (b : ℕ), b ≤ ys.foldl max b := by
                intro ys; induction ys with
                | nil => intro b; exact le_refl b
                | cons y ys ihy =>
                    intro b; simp only [List.foldl_cons]
                    exact le_trans (le_max_left b y) (ihy _)
              exact le_trans (le_max_right init a) (hmono rest _)
            · exact ih (max init x) a hmem
      have hmem : fVal n ∈ (List.range N).map fVal :=
        List.mem_map.mpr ⟨n, List.mem_range.mpr hn_lt, rfl⟩
      have hleB0 : dIn + halfExp dIn ≤ B0 := hle_fold _ 0 (fVal n) hmem
      have hB0_pow : B0 ≤ 2 ^ ((B0 + 2) * (n + 1) ^ K) := by
        have h1 : B0 < 2 ^ B0 := Nat.lt_two_pow_self
        have h2 : 1 ≤ (n + 1) ^ K := Nat.one_le_pow K _ (Nat.succ_pos n)
        have h3 : B0 ≤ (B0 + 2) * (n + 1) ^ K :=
          le_trans (by omega : B0 ≤ B0 + 2) (Nat.le_mul_of_pos_right _ h2)
        exact le_trans (Nat.le_of_lt h1) (Nat.pow_le_pow_right (by decide) h3)
      exact le_trans hleB0 hB0_pow
  rcases mvw99_parametric_s2EXP_win_win halfExp_isETimeConstructible.toEXP halfExp_isSubExp hbudget with
    ⟨_, hE, hnot⟩ | ⟨hs2, hsig, hpi, hnotIO⟩
  · have hs2 := inS2E_subset_inS2EXP (inE_subset_inS2E hE)
    obtain ⟨hsig, hpi⟩ := inS2EXP_subset_inSigma2EXP_cap_Pi2EXP hs2
    exact ⟨circuitMatchPrefixLang, hs2, hsig, hpi, hnot⟩
  · exact ⟨lexDiagLang halfExp, hs2, hsig, hpi, fun hsz => hnotIO fun N => ⟨N, le_refl _, hsz N⟩⟩

/-! ### Parameterized `Δ_2^E = E^{NP}` and `MA_E` MVW99 Win-Win Dichotomies -/

/-- Explicit learning/collapse hypothesis transferring `InSize circuitMatchPrefixLang f` into
`InDelta2E (lexDiagLang g)` (capturing the `E^{NP}` half-exponential win-win route; note that
unconditional `E^{NP} ⊄ P/poly` remains an open problem in complexity theory). -/
def Delta2ECollapseHyp (f g : ℕ → ℕ) : Prop :=
  InSize circuitMatchPrefixLang f → InDelta2E (lexDiagLang g)

/-- Explicit interactive-proof / derandomization collapse hypothesis transferring
`InSize circuitMatchPrefixLang f` into `InMAE (lexDiagLang g)` (capturing the `MA_E` half-exponential
win-win route via Buhrman–Fortnow–Thierauf / MVW99). -/
def MAECollapseHyp (f g : ℕ → ℕ) : Prop :=
  InSize circuitMatchPrefixLang f → InMAE (lexDiagLang g)

/-- **Parameterized MVW99 Win-Win for `Δ_2^E = E^{NP}` and `MA_E`:**
Under `Delta2ECollapseHyp f g` (resp. `MAECollapseHyp f g`) with `g ≤ f` and `IsSubExp g`,
both `Δ_2^E = E^{NP}` and `MA_E` unconditionally escape `SIZE(g)`. -/
theorem mvw99_delta2E_and_maE_win_win {f g : ℕ → ℕ}
    (hg_sub : IsSubExp g) (hle : ∀ n, g n ≤ f n)
    (hD2 : Delta2ECollapseHyp f g) (hMA : MAECollapseHyp f g) :
    (∃ L : Lang, InDelta2E L ∧ ¬ InSize L g) ∧
    (∃ L : Lang, InMAE L ∧ ¬ InSize L g) := by
  by_cases hsmall : InSize circuitMatchPrefixLang f
  · have hnot : ¬ InSize (lexDiagLang g) g :=
      fun hsz => lexDiagLang_not_inIOSize hg_sub fun N => ⟨N, le_refl _, hsz N⟩
    exact ⟨⟨lexDiagLang g, hD2 hsmall, hnot⟩, ⟨lexDiagLang g, hMA hsmall, hnot⟩⟩
  · have hnot : ¬ InSize circuitMatchPrefixLang g := fun hsz => hsmall (hsz.mono hle)
    exact ⟨⟨circuitMatchPrefixLang, inE_subset_inDelta2E circuitMatchPrefixLang_inE, hnot⟩,
           ⟨circuitMatchPrefixLang, inE_subset_inMAE circuitMatchPrefixLang_inE, hnot⟩⟩

/-- **Unconditional `Δ_2^E = E^{NP}` vs. `S_2^E` Dichotomy (`mvw99_delta2E_or_s2E_halfExpE`):**
Without ANY collapse hypothesis, either `circuitMatchPrefixLang ∈ NP ∩ E ⊆ Δ_2^E ∩ MA_E` already
breaks `SIZE(halfExp)`, or `lexDiagLang halfExpE ∈ S_2^E ⊆ Σ_2^E ∩ Π_2^E` breaks `i.o.-SIZE(halfExpE)`. -/
theorem mvw99_delta2E_or_s2E_halfExpE :
    (InDelta2E circuitMatchPrefixLang ∧ InMAE circuitMatchPrefixLang ∧
        ¬ InSize circuitMatchPrefixLang halfExp) ∨
      (InS2E (lexDiagLang halfExpE) ∧ InSigma2E (lexDiagLang halfExpE) ∧
        InPi2E (lexDiagLang halfExpE) ∧ ¬ InIOSize (lexDiagLang halfExpE) halfExpE) := by
  by_cases hsmall : InSize circuitMatchPrefixLang halfExp
  · right
    have hbudget : ∃ c : ℕ, ∀ n : ℕ,
        let s := halfExpE n + 1
        let m := diagPrefixBits s
        let dIn := diagQueryWidth m s
        dIn + halfExp dIn ≤ 2 ^ (c * n + c) := by
      obtain ⟨C, _, hC⟩ := halfExp_comp_halfExpE_log_upper 24000 64
      let d0 := diagQueryWidth (diagPrefixBits (halfExpE 0 + 1)) (halfExpE 0 + 1)
      let d1 := diagQueryWidth (diagPrefixBits (halfExpE 1 + 1)) (halfExpE 1 + 1)
      let B0 := max (d0 + halfExp d0) (d1 + halfExp d1)
      refine ⟨max (C + 2) (B0 + 2), fun n => ?_⟩
      set s := halfExpE n + 1
      set m := diagPrefixBits s
      set dIn := diagQueryWidth m s
      by_cases hn2 : 2 ≤ n
      · have hdIn_le := diagQueryWidth_diagPrefixBits_le s
        have harg_le : 2000 * (s + 2) * (Nat.log2 (s + 2) + 4) + 64 ≤
            24000 * (halfExpE n + 1) * (Nat.log2 (halfExpE n + 2) + 2) + 64 := by
          have hs2 : s + 2 ≤ 3 * (halfExpE n + 1) := by dsimp only [s]; omega
          have hlog : Nat.log2 (s + 2) + 4 ≤ 4 * (Nat.log2 (halfExpE n + 2) + 2) := by
            have h1 : s + 2 ≤ 2 * (halfExpE n + 2) := by dsimp only [s]; omega
            have h2 := log2_mono h1
            have h2y : Nat.log2 (2 * (halfExpE n + 2)) ≤ Nat.log2 (halfExpE n + 2) + 1 := by
              have hlt := lt_two_pow_log2_succ (r := halfExpE n + 2) (by omega)
              have hlt2 : 2 * (halfExpE n + 2) < 2 ^ (Nat.log2 (halfExpE n + 2) + 2) := by
                have : 2 ^ (Nat.log2 (halfExpE n + 2) + 2) =
                    2 * 2 ^ (Nat.log2 (halfExpE n + 2) + 1) := by rw [Nat.pow_succ]; ring
                omega
              by_contra h
              have hge : Nat.log2 (halfExpE n + 2) + 2 ≤ Nat.log2 (2 * (halfExpE n + 2)) := by omega
              have hpow := (Nat.le_log2 (by omega)).mp hge
              omega
            omega
          calc 2000 * (s + 2) * (Nat.log2 (s + 2) + 4) + 64
              ≤ 2000 * (3 * (halfExpE n + 1)) * (4 * (Nat.log2 (halfExpE n + 2) + 2)) + 64 :=
                  Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 2000 hs2) hlog) 64
            _ = 24000 * (halfExpE n + 1) * (Nat.log2 (halfExpE n + 2) + 2) + 64 := by ring
        have hh_le : halfExp dIn ≤ 2 ^ (C * n) :=
          le_trans (halfExp_mono (le_trans hdIn_le harg_le)) (hC n hn2)
        have hdIn_lt_h : dIn < halfExp dIn := le_halfExp_succ dIn
        have hsum : dIn + halfExp dIn ≤ 2 ^ (C * n + 1) := by
          have hpow : 2 ^ (C * n + 1) = 2 * 2 ^ (C * n) := by rw [Nat.pow_succ]; ring
          omega
        have hexp : C * n + 1 ≤ max (C + 2) (B0 + 2) * n + max (C + 2) (B0 + 2) := by
          have hc : C + 2 ≤ max (C + 2) (B0 + 2) := le_max_left _ _
          have hmul : (C + 2) * n ≤ max (C + 2) (B0 + 2) * n := Nat.mul_le_mul_right n hc
          have hlin : C * n ≤ (C + 2) * n := Nat.mul_le_mul_right n (by omega)
          omega
        exact le_trans hsum (Nat.pow_le_pow_right (by decide) hexp)
      · have h01 : n = 0 ∨ n = 1 := by omega
        have hleB0 : dIn + halfExp dIn ≤ B0 := by
          rcases h01 with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
        have hB0_pow : B0 ≤ 2 ^ (max (C + 2) (B0 + 2) * n + max (C + 2) (B0 + 2)) := by
          have h1 : B0 < 2 ^ B0 := Nat.lt_two_pow_self
          have h2 : B0 ≤ max (C + 2) (B0 + 2) * n + max (C + 2) (B0 + 2) := by
            have := le_max_right (C + 2) (B0 + 2); omega
          exact le_trans (Nat.le_of_lt h1) (Nat.pow_le_pow_right (by decide) h2)
        exact le_trans hleB0 hB0_pow
    have hs2 := lexDiagLang_inS2E_of_circuitMatchPrefix halfExpE_isETimeConstructible hbudget hsmall
    obtain ⟨hsig, hpi⟩ := inS2E_subset_inSigma2E_cap_Pi2E hs2
    exact ⟨hs2, hsig, hpi, lexDiagLang_not_inIOSize halfExpE_isSubExp⟩
  · left
    exact ⟨inE_subset_inDelta2E circuitMatchPrefixLang_inE,
           inE_subset_inMAE circuitMatchPrefixLang_inE, hsmall⟩

end PNP.MVW99
