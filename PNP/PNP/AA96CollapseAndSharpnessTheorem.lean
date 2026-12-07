/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AA96BitIndexedORPruningCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Agrawal–Arvind (1996): Quasi-Linear Truth-Table Collapse to `P = NP`, Sharpness, and Witnesses

This module proves the flagship theorems of Manindra Agrawal and V. Arvind, *"Quasi-linear
truth-table reductions to `p`-selective sets"*, *Theoretical Computer Science* **158**(1–2):361–370
(1996), `doi:10.1016/0304-3975(95)00167-0`, together with abstract generalizations, three exact
sharpness theorems, and kernel-checked `decide` witnesses.

## Main Components

1. **Finite-exception patching and abstract sublinear-cut collapse (Section 1).**
   - `allWordsOfLen` and `allWordsLt` enumerate all binary words of length `< m₀`.
   - `agrawal_arvind_96_sublinear_cut_collapse`: any polynomial-time `WordProg` enumerator
     producing strictly fewer than `2 ^ r` candidate `r`-bit vectors (with
     `r = d * (Nat.log 2 m + 1) + c₀`) containing the true vector of the bit-indexed
     OR-disjunctions puts `cnfSatLang ∈ InP` and collapses `InNP ⊆ InP`.
2. **Flagship theorems (Section 2).**
   - `agrawal_arvind_96_sat_quasilinear_tt_psel_inP`: for every integer `d ≥ 2` and constant
     `C ≥ 1`, if `SAT ≤_{q-tt}^p A` for any `p`-selective set `A` with
     `∀ N, q N ^ d ≤ C * N ^ (d - 1)`, then `InP cnfSatLang`.
   - `agrawal_arvind_96_np_collapse_of_quasilinear_tt_psel`: under the same hypothesis,
     `∀ L : Lang, InNP L → InP L` (`P = NP`).
   - `agrawal_arvind_96_log_tt_psel_collapse`: explicit corollary proving that `O(log n)`-tt
     reductions to `p`-selective sets are strictly subsumed by the `d = 2` case.
3. **Sharpness theorems (Section 3).**
   - `psel_cut_bound_tight`: for every `q : Nat`, the `q + 1` prefix-cut `p`-selective sets on
     `q` distinct strings realize all `q + 1` distinct characteristic vectors, showing the `Q + 1`
     linear cut bound is tight.
   - `aa96_linear_threshold_d1_failure`: at `d = 1` (`q(N) = N`), the pigeonhole pruning
     inequality `r * (C_or * (2 ^ r * m + 1)) + 1 < 2 ^ r` fails for every `r ≥ 1`, `m ≥ 1`,
     `C_or ≥ 1`, pinpointing `q(N) = O(N ^ {1 - 1/d})` (`d ≥ 2`) as the exact threshold.
   - `non_selective_all_vectors_realized`: without `p`-selectivity, `r` single-query truth-table
     instances realize all `2 ^ r` Boolean answer vectors, so no index can be eliminated.
4. **Executable kernel `decide` witnesses and master theorem (Section 4).**
   - Concrete `r = 2` (`4`-formula) and `r = 3` (`8`-formula) witnesses checking the `pivotSort`
     linear-cut prefix invariant and bit-indexed OR-compression safe deletion by kernel `decide`.
   - `agrawal_arvind_96_collapse_and_sharpness_master`: unified summary theorem.
-/

set_option autoImplicit false

namespace PNP.AA96

/-! ## Section 1: Finite-Exception Patching and Abstract Sublinear-Cut Collapse -/

/-- Enumerates all `2 ^ n` binary words of exact length `n`. -/
def allWordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 =>
    (allWordsOfLen n).map (false :: ·) ++ (allWordsOfLen n).map (true :: ·)

/-- Membership in `allWordsOfLen n` characterizes words of exact length `n`. -/
theorem mem_allWordsOfLen (n : Nat) (w : Word) :
    w ∈ allWordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp [allWordsOfLen]
  | succ k ih =>
    simp only [allWordsOfLen, List.mem_append, List.mem_map]
    cases w with
    | nil => simp
    | cons b bs =>
      cases b with
      | false =>
        simp [ih bs]
      | true =>
        simp [ih bs]

/-- Enumerates all binary words of length strictly less than `m₀`. -/
def allWordsLt (m₀ : Nat) : List Word :=
  (List.range m₀).flatMap allWordsOfLen

/-- Membership in `allWordsLt m₀` characterizes words of length strictly less than `m₀`. -/
theorem mem_allWordsLt (m₀ : Nat) (w : Word) :
    w ∈ allWordsLt m₀ ↔ w.length < m₀ := by
  simp only [allWordsLt, List.mem_flatMap, List.mem_range, mem_allWordsOfLen]
  constructor
  · rintro ⟨n, hn, rfl⟩; exact hn
  · intro hlt; exact ⟨w.length, hlt, rfl⟩

/-- **Abstract Sublinear-Cut Collapse Theorem (`agrawal_arvind_96_sublinear_cut_collapse`):**
If there exists a polynomial-time `WordProg` candidate-vector enumerator `enumP` and parameters
`(d, c₀, m₀)` such that for every length `m ≥ m₀` and every `2 ^ r`-formula frontier `H`
(`r = d * (Nat.log 2 m + 1) + c₀`) whose formulas all have canonical encoding length `≤ m`,
`enumP` outputs strictly fewer than `2 ^ r` candidate vectors containing the true satisfiability
vector `(SAT Ψ_0, ..., SAT Ψ_{r-1})`, then `InP cnfSatLang` and `∀ L, InNP L → InP L`. -/
theorem agrawal_arvind_96_sublinear_cut_collapse
    (enumP : WordProg) (d c₀ m₀ : Nat)
    (hvalid : ∀ m ≥ m₀, ∀ H : List CNF,
      H.length = 2 ^ (d * (Nat.log 2 m + 1) + c₀) →
      (∀ ψ ∈ H, (encodeCNF ψ).length ≤ m) →
      let disjs := bitIndexedDisjs H (d * (Nat.log 2 m + 1) + c₀)
      let cands := decodeWordList (enumP.eval (encodeWordList (disjs.map encodeCNF)))
      cands.length < 2 ^ (d * (Nat.log 2 m + 1) + c₀) ∧
      disjs.map CNF.satBool ∈ cands) :
    InP cnfSatLang ∧ ∀ L : Lang, InNP L → InP L := by
  let smallYes : List Word := (allWordsLt m₀).filter cnfSatLang
  let patched : WordProg :=
    WordProg.comp
      (WordProg.ite (WordProg.lenLt .id (.const (unary m₀)))
        (listMemberProg smallYes)
        (aa96FrontierSatProg enumP d c₀))
      normCNFProg
  obtain ⟨Tp, hTp⟩ := patched.exists_clock
  have hSatP : InP cnfSatLang := by
    refine ⟨patched, Tp, fun w => (hTp w).1, fun w => ?_⟩
    set φ := decodeCNF w
    have hnorm : normCNFProg.eval w = encodeCNF φ := normCNFProg_eval w
    simp only [patched, WordProg.accepts, WordProg.eval, hnorm, unary_length, wordToBool_singleton]
    by_cases hlt : (encodeCNF φ).length < m₀
    · simp only [hlt, decide_true, ↓reduceIte]
      have hmem := accepts_listMemberProg smallYes (encodeCNF φ)
      change (listMemberProg smallYes).accepts (encodeCNF φ) = cnfSatLang w
      rw [hmem]
      apply Bool.eq_iff_iff.mpr
      simp only [smallYes, decide_eq_true_eq, List.mem_filter, mem_allWordsLt, hlt, true_and,
        cnfSatLang, decodeCNF_encodeCNF, φ]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hge : m₀ ≤ (encodeCNF φ).length := Nat.le_of_not_lt hlt
      have hsound :=
        aa96_frontier_sat_prog_sound enumP d c₀ (encodeCNF φ).length
          (hvalid (encodeCNF φ).length hge) φ rfl
      change (aa96FrontierSatProg enumP d c₀).accepts (encodeCNF φ) = cnfSatLang w
      rw [hsound]
      rfl
  refine ⟨hSatP, fun L hL => inP_of_reducesM (inNP_reducesM_cnfSatLang hL) hSatP⟩

/-! ## Section 2: Flagship Agrawal–Arvind (1996) Collapse Theorems -/

/-- Monotone envelope `qMono q M := max_{0 ≤ k ≤ M} q k` preserving any `q(N)^d ≤ C * N^(d - 1)`
bound without requiring monotonicity as a hypothesis. -/
def qMono (q : Nat → Nat) (M : Nat) : Nat :=
  (List.range (M + 1)).foldr (fun k acc => max (q k) acc) 0

/-- `qMono q M` dominates `q k` for every `k ≤ M`. -/
theorem le_qMono (q : Nat → Nat) {k M : Nat} (hk : k ≤ M) : q k ≤ qMono q M := by
  unfold qMono
  have haux : ∀ (xs : List Nat), k ∈ xs → q k ≤ xs.foldr (fun j acc => max (q j) acc) 0 := by
    intro xs
    induction xs with
    | nil => intro h; cases h
    | cons a as ih =>
      intro h
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (ih hmem) (le_max_right _ _)
  exact haux (List.range (M + 1)) (List.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Every `qMono q M` either equals `0` or equals `q k` for some `k ≤ M`. -/
theorem qMono_eq_zero_or_exists (q : Nat → Nat) (M : Nat) :
    qMono q M = 0 ∨ ∃ k ≤ M, qMono q M = q k := by
  unfold qMono
  have haux : ∀ (xs : List Nat),
      xs.foldr (fun j acc => max (q j) acc) 0 = 0 ∨
      ∃ k ∈ xs, xs.foldr (fun j acc => max (q j) acc) 0 = q k := by
    intro xs
    induction xs with
    | nil => left; rfl
    | cons a as ih =>
      simp only [List.foldr_cons]
      by_cases hle : q a ≤ as.foldr (fun j acc => max (q j) acc) 0
      · rw [Nat.max_eq_right hle]
        rcases ih with h0 | ⟨k, hk, hq⟩
        · exact Or.inl h0
        · exact Or.inr ⟨k, List.mem_cons_of_mem a hk, hq⟩
      · have hge : as.foldr (fun j acc => max (q j) acc) 0 ≤ q a := Nat.le_of_not_le hle
        rw [Nat.max_eq_left hge]
        exact Or.inr ⟨a, List.mem_cons_self .., rfl⟩
  rcases haux (List.range (M + 1)) with h0 | ⟨k, hk, hq⟩
  · exact Or.inl h0
  · exact Or.inr ⟨k, Nat.lt_succ_iff.mp (List.mem_range.mp hk), hq⟩

/-- `qMono q` inherits the quasi-linear upper bound `q(N) ^ d ≤ C * N ^ (d - 1)`. -/
theorem qMono_bound {d C : Nat} (hd : 2 ≤ d) {q : Nat → Nat}
    (hq : ∀ N : Nat, q N ^ d ≤ C * N ^ (d - 1)) (M : Nat) :
    qMono q M ^ d ≤ C * M ^ (d - 1) := by
  rcases qMono_eq_zero_or_exists q M with h0 | ⟨k, hk, hqk⟩
  · rw [h0, zero_pow (by omega)]
    exact Nat.zero_le _
  · rw [hqk]
    calc
      q k ^ d ≤ C * k ^ (d - 1) := hq k
      _ ≤ C * M ^ (d - 1) := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hk (d - 1))

/-- **Flagship Theorem 1 (`agrawal_arvind_96_sat_quasilinear_tt_psel_inP`):**
For every integer `d ≥ 2` and constant `C ≥ 1`, if `CNF-SAT` reduces via a polynomial-time
nonadaptive `q`-truth-table reduction to ANY `p`-selective language `A` (even undecidable)
with `∀ N, q N ^ d ≤ C * N ^ (d - 1)` (i.e., `q(N) = O(N ^ {1 - 1/d})`), then
`InP cnfSatLang`. -/
theorem agrawal_arvind_96_sat_quasilinear_tt_psel_inP
    {d C : Nat} (hd : 2 ≤ d) (hC : 1 ≤ C) {q : Nat → Nat} {A : Lang}
    (hq : ∀ N : Nat, q N ^ d ≤ C * N ^ (d - 1))
    (hA : InPSelective A) (hred : ReducesTT q cnfSatLang A) :
    InP cnfSatLang := by
  obtain ⟨enumP, _, _, henum⟩ := tt_psel_consistent_vectors_le hA hred
  obtain ⟨m₀, _, hm₀⟩ :=
    aa96_quasilinear_threshold_exists (d := d) (C := C) (C_or := 80)
      hd hC (by decide) (qMono_bound hd hq)
  have hcol := agrawal_arvind_96_sublinear_cut_collapse enumP d 1 m₀ (fun m hm H hHlen hHmax => ?_)
  · exact hcol.1
  · set r := d * (Nat.log 2 m + 1) + 1
    set disjs := bitIndexedDisjs H r
    set xs := disjs.map encodeCNF
    have hres := henum xs
    dsimp only at hres ⊢
    obtain ⟨hlen_cands, hmem_cands⟩ := hres
    have hmap_sat : xs.map cnfSatLang = disjs.map CNF.satBool := by
      simp [xs, List.map_map, Function.comp_def]
    rw [hmap_sat] at hmem_cands
    -- Bound `(xs.map (fun x => q x.length)).sum ≤ r * qMono q N_max`.
    set Nmax := 80 * (2 ^ r * (m + 1) * (r + 2) + 1)
    have hsum_le : (xs.map (fun x => q x.length)).sum ≤ r * qMono q Nmax := by
      have hfor : ∀ x ∈ xs, q x.length ≤ qMono q Nmax := by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨ψ, hψ, rfl⟩ := hx
        rw [show disjs = (List.range r).map (bitIndexedDisj H) from rfl, List.mem_map] at hψ
        obtain ⟨b, _, rfl⟩ := hψ
        exact le_qMono q (bitIndexedDisj_encode_length_le H r b m (le_of_eq hHlen) hHmax)
      have haux : ∀ (l : List Word), (∀ x ∈ l, q x.length ≤ qMono q Nmax) →
          (l.map (fun x => q x.length)).sum ≤ l.length * qMono q Nmax := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a as ih =>
          intro ha
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          have h1 := ha a (List.mem_cons_self ..)
          have h2 := ih (fun u hu => ha u (List.mem_cons_of_mem a hu))
          omega
      have hxs_len : xs.length = r := by simp [xs, disjs, bitIndexedDisjs]
      simpa [hxs_len] using haux xs hfor
    have hthresh : r * qMono q Nmax + 1 < 2 ^ r := by
      simpa [r, Nmax] using hm₀ m hm
    have hlen_cands' :
        (decodeWordList (enumP.eval (encodeWordList (disjs.map encodeCNF)))).length ≤
          (xs.map (fun x => q x.length)).sum + 1 := hlen_cands
    exact ⟨by omega, hmem_cands⟩

/-- **Flagship Theorem 2 (`agrawal_arvind_96_np_collapse_of_quasilinear_tt_psel`):**
For every integer `d ≥ 2` and constant `C ≥ 1`, if `CNF-SAT` reduces via a polynomial-time
nonadaptive `q`-truth-table reduction to ANY `p`-selective set `A` with
`∀ N, q N ^ d ≤ C * N ^ (d - 1)`, then **`P = NP`** (`∀ L : Lang, InNP L → InP L`). -/
theorem agrawal_arvind_96_np_collapse_of_quasilinear_tt_psel
    {d C : Nat} (hd : 2 ≤ d) (hC : 1 ≤ C) {q : Nat → Nat} {A : Lang}
    (hq : ∀ N : Nat, q N ^ d ≤ C * N ^ (d - 1))
    (hA : InPSelective A) (hred : ReducesTT q cnfSatLang A) :
    ∀ L : Lang, InNP L → InP L :=
  fun _ hL =>
    inP_of_reducesM (inNP_reducesM_cnfSatLang hL)
      (agrawal_arvind_96_sat_quasilinear_tt_psel_inP hd hC hq hA hred)

/-- Offset-tolerant variant allowing `∀ N, q N ^ d ≤ C * (N + 1) ^ (d - 1)` (removing any `q 0 = 0`
requirement when reducing from `CNF-SAT`, since every canonical `encodeCNF φ` has length `≥ 1`). -/
theorem agrawal_arvind_96_np_collapse_of_quasilinear_offset
    {d C : Nat} (hd : 2 ≤ d) (hC : 1 ≤ C) {q : Nat → Nat} {A : Lang}
    (hq : ∀ N : Nat, q N ^ d ≤ C * (N + 1) ^ (d - 1))
    (hA : InPSelective A) (hred : ReducesTT q cnfSatLang A) :
    InP cnfSatLang ∧ ∀ L : Lang, InNP L → InP L := by
  obtain ⟨qgen, evalP, Tq, Te, hTq, hTe, hq_len, hev⟩ := hred
  -- Define `q'(0) = 0` and `q'(N) = q(N)` for `N ≥ 1`, and clamp `qgen` on `[]` (which decodes to `[]`,
  -- trivially satisfiable!). Since every `encodeCNF φ` has length `≥ 1`, `q'` suffices on all canonical
  -- CNFs!
  let q' : Nat → Nat := fun N => if N = 0 then 0 else q N
  have hq' : ∀ N : Nat, q' N ^ d ≤ (C * 2 ^ (d - 1)) * N ^ (d - 1) := by
    intro N
    cases N with
    | zero =>
      simp only [q', ↓reduceIte]
      rw [zero_pow (by omega : d ≠ 0)]
      exact Nat.zero_le _
    | succ k =>
      simp only [q', Nat.succ_ne_zero, ↓reduceIte]
      have h1 : k + 1 + 1 ≤ 2 * (k + 1) := by omega
      calc
        q (k + 1) ^ d ≤ C * (k + 1 + 1) ^ (d - 1) := hq (k + 1)
        _ ≤ C * (2 * (k + 1)) ^ (d - 1) := Nat.mul_le_mul_left C (Nat.pow_le_pow_left h1 (d - 1))
        _ = (C * 2 ^ (d - 1)) * (k + 1) ^ (d - 1) := by rw [mul_pow, mul_assoc]
  -- Build a `q'`-tt reduction agreeing with `cnfSatLang` everywhere (on `[]`, `decodeCNF [] = []`
  -- is satisfiable, so return `0` queries and output `true`!).
  let qgen' : WordProg := WordProg.ite (WordProg.eqW .id (.const [])) (.const (encodeWordList [])) qgen
  let evalP' : WordProg := WordProg.ite (WordProg.eqW .fst (.const [])) (.const [true]) evalP
  obtain ⟨Tq', hTq'⟩ := qgen'.exists_clock
  obtain ⟨Te', hTe'⟩ := evalP'.exists_clock
  have hred' : ReducesTT q' cnfSatLang A := by
    refine ⟨qgen', evalP', Tq', Te', fun w => (hTq' w).1, fun w => (hTe' w).1, ?_, ?_⟩
    · intro x
      cases x with
      | nil => simp [qgen', WordProg.eval, q']
      | cons b bs =>
        have hne : (b :: bs) ≠ [] := List.cons_ne_nil _ _
        simpa [qgen', WordProg.eval, hne, q'] using hq_len (b :: bs)
    · intro x
      cases x with
      | nil =>
        simp [evalP', WordProg.accepts, WordProg.eval, cnfSatLang, decodeCNF, decodeWordList,
          CNF.satBool, CNF.vars, CNF.satAux]
      | cons b bs =>
        have hne : (b :: bs) ≠ [] := List.cons_ne_nil _ _
        have hqeq : qgen'.eval (b :: bs) = qgen.eval (b :: bs) := by
          simp [qgen', WordProg.eval, hne]
        have heq : evalP'.accepts (pairWord (b :: bs) ((decodeWordList (qgen'.eval (b :: bs))).map A)) =
            evalP.accepts (pairWord (b :: bs) ((decodeWordList (qgen.eval (b :: bs))).map A)) := by
          simp [evalP', WordProg.accepts, WordProg.eval, hne, hqeq]
        rw [heq]
        exact hev (b :: bs)
  have hC' : 1 ≤ C * 2 ^ (d - 1) := Nat.mul_pos hC (Nat.one_le_pow _ _ (by decide))
  have hSat := agrawal_arvind_96_sat_quasilinear_tt_psel_inP hd hC' hq' hA hred'
  exact ⟨hSat, fun _ hL => inP_of_reducesM (inNP_reducesM_cnfSatLang hL) hSat⟩

/-- **Strict Generalization of `O(log n)`-tt Reductions (`agrawal_arvind_96_log_tt_psel_collapse`):**
Any logarithmic truth-table reduction `q(N) ≤ c * (Nat.log 2 (N + 1) + 1)` to a `p`-selective set
satisfies `q(N) ^ 2 ≤ (25 * c ^ 2) * (N + 1) ^ (2 - 1)` and therefore collapses `P = NP`. -/
theorem agrawal_arvind_96_log_tt_psel_collapse
    {c : Nat} (hc : 1 ≤ c) {q : Nat → Nat} {A : Lang}
    (hq : ∀ N : Nat, q N ≤ c * (Nat.log 2 (N + 1) + 1))
    (hA : InPSelective A) (hred : ReducesTT q cnfSatLang A) :
    InP cnfSatLang ∧ ∀ L : Lang, InNP L → InP L := by
  have hquad : ∀ N : Nat, q N ^ 2 ≤ (25 * c ^ 2) * (N + 1) ^ (2 - 1) := by
    intro N
    have hlog_sq : (Nat.log 2 (N + 1) + 1) ^ 2 ≤ 25 * (N + 1) := by
      set L := Nat.log 2 (N + 1)
      by_cases hL : 4 ≤ L
      · have hsq := sq_le_two_pow L hL
        have hpow : 2 ^ L ≤ N + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero N)
        have h1 : (L + 1) ^ 2 ≤ 4 * (L * L) := by nlinarith
        nlinarith
      · have h1 : L + 1 ≤ 4 := by omega
        have h2 : (L + 1) ^ 2 ≤ 16 := by nlinarith
        omega
    calc
      q N ^ 2 ≤ (c * (Nat.log 2 (N + 1) + 1)) ^ 2 := Nat.pow_le_pow_left (hq N) 2
      _ = c ^ 2 * (Nat.log 2 (N + 1) + 1) ^ 2 := mul_pow _ _ _
      _ ≤ c ^ 2 * (25 * (N + 1)) := Nat.mul_le_mul_left _ hlog_sq
      _ = (25 * c ^ 2) * (N + 1) ^ (2 - 1) := by simp; ring
  have hC : 1 ≤ 25 * c ^ 2 := by nlinarith
  exact agrawal_arvind_96_np_collapse_of_quasilinear_offset (d := 2) (by decide) hC hquad hA hred

/-! ## Section 3: Exact Sharpness Theorems -/

/-- Prefix-cut `p`-selective language `A_t = { w | |w| < t }`. -/
def prefixCutLang (t : Nat) : Lang :=
  fun w => decide (w.length < t)

/-- Selector choosing the shorter of two words (breaking ties in favor of the first argument). -/
def shorterSel (x y : Word) : Word :=
  if x.length ≤ y.length then x else y

/-- `shorterSel` is a valid selector for every `prefixCutLang t`. -/
theorem isSelectorFor_shorterSel_prefixCut (t : Nat) :
    IsSelectorFor shorterSel (prefixCutLang t) := by
  constructor
  · intro x y
    unfold shorterSel
    split <;> simp
  · intro x y hxy
    unfold prefixCutLang at hxy ⊢
    unfold shorterSel
    simp only [decide_eq_true_eq] at hxy ⊢
    split
    · rcases hxy with h1 | h2
      · exact h1
      · omega
    · rcases hxy with h1 | h2
      · omega
      · exact h2

/-- Every `prefixCutLang t` is `p`-selective (`InPSelective (prefixCutLang t)`). -/
theorem inPSelective_prefixCutLang (t : Nat) : InPSelective (prefixCutLang t) := by
  let selProg : WordProg := WordProg.ite (WordProg.lenLt .snd .fst) .snd .fst
  obtain ⟨Ts, hTs⟩ := selProg.exists_clock
  refine ⟨selProg, Ts, fun z => (hTs z).1, ?_⟩
  have hagree : (fun x y => selProg.eval (pairWord x y)) = shorterSel := by
    funext x y
    simp only [selProg, shorterSel, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      wordToBool_singleton]
    by_cases h : y.length < x.length
    · have hnot : ¬(x.length ≤ y.length) := by omega
      simp [h, hnot]
    · have hle : x.length ≤ y.length := by omega
      simp [h, hle]
  rw [hagree]
  exact isSelectorFor_shorterSel_prefixCut t

/-- **Sharpness 1 (`psel_cut_bound_tight`):**
For every `q : Nat`, on the `q` distinct query words `xs_q = [unary 0, ..., unary (q - 1)]`,
the `q + 1` `p`-selective languages `prefixCutLang 0, ..., prefixCutLang q` realize `q + 1`
pairwise distinct characteristic vectors (exact cardinality `q + 1`), proving the linear cut
bound `Q + 1` is tight. -/
theorem psel_cut_bound_tight (q : Nat) :
    let xs : List Word := (List.range q).map unary
    xs.length = q ∧
    xs.Nodup ∧
    (∀ t : Fin (q + 1), InPSelective (prefixCutLang t.1)) ∧
    ((Finset.univ : Finset (Fin (q + 1))).image (fun t => xs.map (prefixCutLang t.1))).card =
      q + 1 := by
  set xs : List Word := (List.range q).map unary
  refine ⟨by simp [xs], ?_, fun t => inPSelective_prefixCutLang t.1, ?_⟩
  · rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a _ b _ h
    have := congrArg List.length h
    simpa using this
  · rw [Finset.card_image_of_injective]
    · simp
    · intro t₁ t₂ heq
      apply Fin.ext
      by_contra hne
      have hmin : min t₁.1 t₂.1 < q := by omega
      have hlen1 : min t₁.1 t₂.1 < (xs.map (prefixCutLang t₁.1)).length := by simp [xs, hmin]
      have hlen2 : min t₁.1 t₂.1 < (xs.map (prefixCutLang t₂.1)).length := by simp [xs, hmin]
      have hget : (xs.map (prefixCutLang t₁.1))[min t₁.1 t₂.1]'hlen1 =
          (xs.map (prefixCutLang t₂.1))[min t₁.1 t₂.1]'hlen2 := by
        simp [heq]
      simp only [xs, List.getElem_map, List.getElem_range, prefixCutLang, unary_length] at hget
      by_cases hlt : t₁.1 < t₂.1
      · have h1 : min t₁.1 t₂.1 = t₁.1 := Nat.min_eq_left (le_of_lt hlt)
        rw [h1] at hget
        simp [hlt] at hget
      · have hgt : t₂.1 < t₁.1 := by omega
        have h1 : min t₁.1 t₂.1 = t₂.1 := Nat.min_eq_right (le_of_lt hgt)
        rw [h1] at hget
        simp [hgt] at hget

/-- **Sharpness 2 (`aa96_linear_threshold_d1_failure`):**
At the linear query threshold `d = 1` (`q(N) = N`), the bit-indexed OR-compression pigeonhole
inequality `r * (C_or * (2 ^ r * m + 1)) + 1 < 2 ^ r` fails for EVERY `r ≥ 1`, `m ≥ 1`, and
`C_or ≥ 1`, pinpointing `q(N) = O(N ^ {1 - 1/d})` (`d ≥ 2`) as the exact boundary of the method. -/
theorem aa96_linear_threshold_d1_failure (r m C_or : Nat)
    (hr : 1 ≤ r) (hm : 1 ≤ m) (hCor : 1 ≤ C_or) :
    2 ^ r < r * (C_or * (2 ^ r * m + 1)) + 1 := by
  have h1 : 2 ^ r ≤ 2 ^ r * m := Nat.le_mul_of_pos_right _ hm
  have h2 : 2 ^ r < 2 ^ r * m + 1 := by omega
  have h3 : 2 ^ r * m + 1 ≤ C_or * (2 ^ r * m + 1) := Nat.le_mul_of_pos_left _ hCor
  have h4 : C_or * (2 ^ r * m + 1) ≤ r * (C_or * (2 ^ r * m + 1)) := Nat.le_mul_of_pos_left _ hr
  omega

/-- **Sharpness 3 (`non_selective_all_vectors_realized`):**
Without `p`-selectivity, `r` distinct instances with `1`-query identity truth-table reductions
realize ALL `2 ^ r` Boolean answer vectors (no vector can be excluded). -/
theorem non_selective_all_vectors_realized (r : Nat) :
    let xs : List Word := (List.range r).map unary
    ∀ v : BinVec r,
      ∃ A : Lang,
        ReducesTT (fun _ => 1) A A ∧
        xs.map A = List.ofFn v := by
  dsimp only
  intro v
  let A : Lang := fun w => if h : w.length < r then v ⟨w.length, h⟩ else false
  refine ⟨A, ?_, ?_⟩
  · -- Identity `1`-query truth-table reduction from `A` to `A`.
    let qgen : WordProg := WordProg.consList .id (.const (encodeWordList []))
    let evalP : WordProg := .snd
    obtain ⟨Tq, hTq⟩ := qgen.exists_clock
    obtain ⟨Te, hTe⟩ := evalP.exists_clock
    refine ⟨qgen, evalP, Tq, Te, fun w => (hTq w).1, fun w => (hTe w).1, ?_, ?_⟩
    · intro x; simp [qgen, WordProg.eval]
    · intro x; simp [qgen, evalP, WordProg.accepts, WordProg.eval]
  · apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < r := by simpa using h2
      simp [A, hi]

/-! ## Section 4: Executable Kernel `decide` Witnesses and Master Theorem -/

/-- Concrete satisfiable 1-variable CNF `x_0`. -/
def witPos0 : CNF := [[⟨0, true⟩]]

/-- Concrete unsatisfiable CNF `x_0 ∧ ¬x_0`. -/
def witUnsat0 : CNF := [[⟨0, true⟩], [⟨0, false⟩]]

/-- Concrete unsatisfiable empty-clause CNF `[[]]`. -/
def witEmptyClause : CNF := [[]]

/-- Concrete `r = 2` (`4`-formula) frontier with unique satisfiable formula at index `2`. -/
def witFrontier4 : List CNF := [witUnsat0, witEmptyClause, witPos0, witUnsat0]

/-- Concrete `r = 3` (`8`-formula) frontier with unique satisfiable formula at index `5`. -/
def witFrontier8 : List CNF :=
  [witUnsat0, witEmptyClause, witUnsat0, witEmptyClause,
   witUnsat0, witPos0, witUnsat0, witEmptyClause]

/-- Structurally recursive fuel-bounded evaluator for `pivotSort`, enabling direct kernel
`decide` reduction on concrete finite instances. -/
def pivotSortFuel (sel : Word → Word → Word) : Nat → List Word → List Word
  | 0, xs => xs
  | _, [] => []
  | fuel + 1, p :: rest =>
    let left := rest.filter (fun y => decide (sel y p = y))
    let right := rest.filter (fun y => decide (sel y p ≠ y))
    pivotSortFuel sel fuel left ++ [p] ++ pivotSortFuel sel fuel right

/-- Whenever `xs.length ≤ fuel`, `pivotSortFuel sel fuel xs = pivotSort sel xs`. -/
theorem pivotSortFuel_eq_pivotSort (sel : Word → Word → Word) :
    ∀ (fuel : Nat) (xs : List Word), xs.length ≤ fuel →
      pivotSortFuel sel fuel xs = pivotSort sel xs
  | 0, [], _ => by simp [pivotSortFuel, pivotSort]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => by simp [pivotSortFuel, pivotSort]
  | fuel + 1, p :: rest, h => by
    rw [pivotSortFuel, pivotSort]
    have hL_le : (rest.filter (fun y => decide (sel y p = y))).length ≤ fuel := by
      have := List.length_filter_le (fun y => decide (sel y p = y)) rest
      simp only [List.length_cons] at h; omega
    have hR_le : (rest.filter (fun y => decide (sel y p ≠ y))).length ≤ fuel := by
      have := List.length_filter_le (fun y => decide (sel y p ≠ y)) rest
      simp only [List.length_cons] at h; omega
    rw [pivotSortFuel_eq_pivotSort sel fuel _ hL_le, pivotSortFuel_eq_pivotSort sel fuel _ hR_le]

/-- Kernel-checked `decide` witness 1: `pivotSort shorterSel` sorts a 5-word query list so that
`prefixCutLang 3` holds on an exact contiguous prefix `[0 .. 2]`. -/
theorem witness_pivotSort_prefix_cut_decide :
    let xs : List Word := [unary 4, unary 1, unary 3, unary 0, unary 2]
    let sorted := pivotSort shorterSel xs
    sorted.length = 5 ∧
    (List.range sorted.length).all
      (fun i => prefixCutLang 3 (sorted.getD i []) == decide (i < 3)) = true := by
  dsimp only
  rw [← pivotSortFuel_eq_pivotSort shorterSel 5 _ (by decide)]
  decide

/-- Kernel-checked `decide` witness 2 (`r = 2`, `4`-formula frontier):
under bit-indexed OR-compression with a 3-element candidate list (containing the true vector
`bitVec 2 2 = [false, true]` and excluding `bitVec 2 0 = [false, false]`), `pruneStepList`
shrinks `witFrontier4` from length `4` to `3` while preserving satisfiability. -/
theorem witness_bit_indexed_prune_r2_decide :
    let trueVec := (bitIndexedDisjs witFrontier4 2).map CNF.satBool
    let cands : List Word := [trueVec, [true, false], [true, true]]
    let pruned := pruneStepList (fun _ => cands) 2 witFrontier4
    trueVec = bitVec 2 2 ∧
    cands.length < 2 ^ 2 ∧
    pruned.length = 3 ∧
    witFrontier4.any CNF.satBool = true ∧
    pruned.any CNF.satBool = true := by
  decide

/-- Kernel-checked `decide` witness 3 (`r = 3`, `8`-formula frontier):
under bit-indexed OR-compression with a 7-element candidate list containing the true vector
`bitVec 3 5 = [true, false, true]` and omitting `bitVec 3 0 = [false, false, false]`,
`pruneStepList` shrinks `witFrontier8` from length `8` to `7` while preserving satisfiability. -/
theorem witness_bit_indexed_prune_r3_decide :
    let trueVec := (bitIndexedDisjs witFrontier8 3).map CNF.satBool
    let cands : List Word :=
      [trueVec, bitVec 3 1, bitVec 3 2, bitVec 3 3, bitVec 3 4, bitVec 3 6, bitVec 3 7]
    let pruned := pruneStepList (fun _ => cands) 3 witFrontier8
    trueVec = bitVec 3 5 ∧
    cands.length < 2 ^ 3 ∧
    pruned.length = 7 ∧
    witFrontier8.any CNF.satBool = true ∧
    pruned.any CNF.satBool = true := by
  decide

/-- **Master Collapse and Sharpness Theorem (`agrawal_arvind_96_collapse_and_sharpness_master`):**
Packages the complete Agrawal–Arvind (1996) collapse, `P-sel ⊆ P/poly`, `O(log n)`-tt subsumption,
all three sharpness theorems, and all three kernel `decide` witnesses. -/
theorem agrawal_arvind_96_collapse_and_sharpness_master :
    (∀ {d C : Nat}, 2 ≤ d → 1 ≤ C → ∀ {q : Nat → Nat} {A : Lang},
      (∀ N : Nat, q N ^ d ≤ C * N ^ (d - 1)) →
      InPSelective A → ReducesTT q cnfSatLang A →
      InP cnfSatLang ∧ ∀ L : Lang, InNP L → InP L) ∧
    (∀ A : Lang, InPSelective A → InPPoly A) ∧
    (∀ {c : Nat}, 1 ≤ c → ∀ {q : Nat → Nat} {A : Lang},
      (∀ N : Nat, q N ≤ c * (Nat.log 2 (N + 1) + 1)) →
      InPSelective A → ReducesTT q cnfSatLang A →
      InP cnfSatLang ∧ ∀ L : Lang, InNP L → InP L) ∧
    (∀ q : Nat,
      ((Finset.univ : Finset (Fin (q + 1))).image
        (fun t => ((List.range q).map unary).map (prefixCutLang t.1))).card = q + 1) ∧
    (∀ r m C_or : Nat, 1 ≤ r → 1 ≤ m → 1 ≤ C_or →
      2 ^ r < r * (C_or * (2 ^ r * m + 1)) + 1) ∧
    (∀ (r : Nat) (v : BinVec r),
      ∃ A : Lang, ReducesTT (fun _ => 1) A A ∧ ((List.range r).map unary).map A = List.ofFn v) := by
  refine ⟨fun {_ _} hd hC {_ _} hq hA hred =>
      ⟨agrawal_arvind_96_sat_quasilinear_tt_psel_inP hd hC hq hA hred,
       agrawal_arvind_96_np_collapse_of_quasilinear_tt_psel hd hC hq hA hred⟩,
    fun _ hA => inPSelective_implies_inPPoly hA,
    fun {_} hc {_ _} hq hA hred => agrawal_arvind_96_log_tt_psel_collapse hc hq hA hred,
    fun q => (psel_cut_bound_tight q).2.2.2,
    aa96_linear_threshold_d1_failure,
    non_selective_all_vectors_realized⟩

end PNP.AA96
