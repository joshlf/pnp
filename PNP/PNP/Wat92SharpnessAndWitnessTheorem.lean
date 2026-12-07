/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Wat92CollapseAndExpSeparationCore

/-!
# Watanabe (1992) Sharpness Contrasts and Executable `decide` Witnesses

This module establishes the tightness of every hypothesis in Osamu Watanabe's theorem
(*"On polynomial time one-truth-table reducibility to a sparse set"*, *J. Comput. System Sci.*
**44**(3):500–516, 1992, `doi:10.1016/0022-0000(92)90015-b`) together with five executable
`decide`-checked witnesses:

1. **Sharpness Contrast 1 (`wat92_co_sparse_1tt_not_m_to_sparse`):**
   - For ANY sparse set `S`, its dense complement `complLang S` satisfies
     `Poly1TTRed (complLang S) S` (via `op = neg`), retains exponentially many accepted strings
     at every length `n` (`2 ^ n - cs * (n + 1) ^ ks`), and has NO injective polynomial-time
     many-one reduction to ANY sparse set `T` (by pigeonhole against `SparseCensus T`).
   - Even without injectivity, the concrete non-trivial tally (hence sparse) language
     `wat92DiagTally` satisfies `Poly1TTRed (complLang wat92DiagTally) wat92DiagTally` yet
     `¬ PolyManyOneRed (complLang wat92DiagTally) wat92DiagTally`.
2. **Sharpness Contrast 2 (`wat92_naive_pos_only_fails_on_neg_queries`):**
   - Exhibits an explicit strictly ordered interval chain with `neg`-only `BoundaryAligned`
     records under the empty sparse oracle `S := fun _ => false` (census `0`) where naive
     positive-only right-pruning (`Is.take (i + 1)`) discards the true maximum witness `kMax`,
     whereas Watanabe's exact sign-aware `wat92PruneStep` drops the left prefix and preserves
     `kMax`.
3. **Sharpness Contrast 3 (`wat92_dense_oracle_allows_trivial_1tt`):**
   - Every `L ∈ InNP` reduces via `≤_m^p ⊆ ≤_{1-tt}^p` to `satLang`, while `¬ IsSparse satLang`
     (proved unconditionally via `2 ^ k` distinct satisfiable 1-variable formulas of linear
     bit-length `≤ 11 * k + 7`), showing that the polynomial sparsity bound is indispensable.
4. **Executable `decide` Witnesses (5 `decide`-checked theorems):**
   - Dual `pos`-overflow and `neg`-overflow pruning on a sorted `8`-interval chain (`s = 2`);
   - Same-sign excision and opposite-sign middle-slice query-collision pruning on `8` intervals;
   - `Left(SAT)` downward-closure verification on concrete `3`-variable formulas;
   - `Sᶜ ≤_{1-tt}^p S` negation vs dense-to-sparse pigeonhole collision on `{0, 1}³`;
   - Constant `const0`/`const1` boundary pruning and full `wat92PruneLoop` convergence.
-/

set_option autoImplicit false

namespace PNP.Wat92SharpnessAndWitnessTheorem

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word InP InNP
open PNP.HeytingRefutationLattice (pairWord)
open PNP.ConstructiveKarpLipton
  (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff wordsOfLen_nodup wordsUpTo mem_wordsUpTo_iff)
open PNP.OgiwaraWatanabeLeftSetCore (natToWordLsb wordToNat_natToWordLsb)
open PNP.OgiwaraWatanabeTreePruningCore (Interval StrictlyOrdered InIntervals)
open PNP.Wat92OneTTSparseAndLeftSetCore
open PNP.Wat92CollapseAndExpSeparationCore

/-! ## Section 1: Sharpness Contrast 1 — `1-tt` Strictly Exceeds `≤_m^p` on Sparse Sets -/

/-- Exact census lower bound for the complement of a sparse set at length `n`:
`2 ^ n - cs * (n + 1) ^ ks ≤ ((wordsOfLen n).filter (complLang S)).length`. -/
theorem co_sparse_len_census_ge {S : Lang} {cs ks : Nat} (hS : SparseCensus S cs ks) (n : Nat) :
    2 ^ n - cs * (n + 1) ^ ks ≤ ((wordsOfLen n).filter (complLang S)).length := by
  have hpart : ∀ (xs : List Word),
      (xs.filter S).length + (xs.filter (complLang S)).length = xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons w ws ih =>
        cases hSw : S w with
        | true => simp [complLang, hSw]; omega
        | false => simp [complLang, hSw]; omega
  have hS_le : ((wordsOfLen n).filter S).length ≤ cs * (n + 1) ^ ks := by
    refine sparseCensus_nodup_le hS ((wordsOfLen_nodup n).filter S) fun q hq => ?_
    obtain ⟨hmem, hSq⟩ := List.mem_filter.mp hq
    exact ⟨Nat.le_of_eq ((mem_wordsOfLen_iff n q).mp hmem), hSq⟩
  have hsum := hpart (wordsOfLen n)
  rw [wordsOfLen_length] at hsum
  omega

/-- No injective polynomial-time many-one reduction can map a co-sparse language `complLang S`
into any sparse language `T`. -/
theorem no_inj_manyOne_coSparse_to_sparse {S T : Lang}
    (hS : IsSparse S) (hT : IsSparse T) (w : PolyManyOneWitness (complLang S) T) :
    ¬ Function.Injective w.f := by
  intro hinj
  rcases hS with ⟨cs, ks, hSc⟩
  rcases hT with ⟨ct, kt, hTc⟩
  obtain ⟨Cf, Df, hf_len⟩ := w.f_poly.len_bound
  let D : Nat := max ks (Df * kt)
  let A : Nat := cs + ct * (Cf + 1) ^ kt + 2
  obtain ⟨n, hn⟩ := exists_two_pow_ge_poly D A
  have hdom : A * (n + 1) ^ D ≤ 2 ^ n := hn n (Nat.le_refl n)
  let dom : List Word := (wordsOfLen n).filter (complLang S)
  let imgs : List Word := dom.map w.f
  have hdom_nodup : dom.Nodup := (wordsOfLen_nodup n).filter _
  have himgs_nodup : imgs.Nodup := hdom_nodup.map hinj
  let maxLen : Nat := Cf * (n + 1) ^ Df
  have himgs_mem : ∀ q ∈ imgs, q.length ≤ maxLen ∧ T q = true := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩
    obtain ⟨hxlen, hxS⟩ := List.mem_filter.mp hx
    have hx_eq : x.length = n := (mem_wordsOfLen_iff n x).mp hxlen
    refine ⟨by simpa [maxLen, hx_eq] using hf_len x, ?_⟩
    rw [← w.spec x]
    exact hxS
  have hT_card : dom.length ≤ ct * (maxLen + 1) ^ kt := by
    have h1 := sparseCensus_nodup_le hTc himgs_nodup himgs_mem
    simpa [imgs] using h1
  have hS_lower : 2 ^ n - cs * (n + 1) ^ ks ≤ dom.length := co_sparse_len_census_ge hSc n
  have h1D : 1 ≤ (n + 1) ^ D := Nat.pow_pos (Nat.succ_pos n)
  have hcs_le : cs * (n + 1) ^ ks ≤ cs * (n + 1) ^ D :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _))
  have hct_le : ct * (maxLen + 1) ^ kt ≤ ct * (Cf + 1) ^ kt * (n + 1) ^ D := by
    have h1 : 1 ≤ (n + 1) ^ Df := Nat.pow_pos (Nat.succ_pos n)
    have hm1 : maxLen + 1 ≤ (Cf + 1) * (n + 1) ^ Df := by
      dsimp only [maxLen]; rw [Nat.add_mul, Nat.one_mul]; omega
    have hpow := Nat.pow_le_pow_left hm1 kt
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hD : (n + 1) ^ (Df * kt) ≤ (n + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
    calc ct * (maxLen + 1) ^ kt
        ≤ ct * ((Cf + 1) ^ kt * (n + 1) ^ (Df * kt)) := Nat.mul_le_mul_left _ hpow
      _ ≤ ct * ((Cf + 1) ^ kt * (n + 1) ^ D) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hD)
      _ = ct * (Cf + 1) ^ kt * (n + 1) ^ D := by ring
  have hsum_lt : cs * (n + 1) ^ ks + ct * (maxLen + 1) ^ kt < 2 ^ n := by
    have h1 : cs * (n + 1) ^ D + ct * (Cf + 1) ^ kt * (n + 1) ^ D =
        (cs + ct * (Cf + 1) ^ kt) * (n + 1) ^ D := by ring
    have h2 : (cs + ct * (Cf + 1) ^ kt) * (n + 1) ^ D < A * (n + 1) ^ D := by
      have : cs + ct * (Cf + 1) ^ kt < A := by dsimp only [A]; omega
      exact Nat.mul_lt_mul_of_pos_right this h1D
    omega
  omega

/-- **Sharpness Contrast 1 (`wat92_co_sparse_1tt_not_m_to_sparse`):**
`≤_{1-tt}^p` strictly exceeds `≤_m^p` on sparse targets in two complementary ways:
1. For EVERY sparse set `S`, `complLang S ≤_{1-tt}^p S` via `op = neg`, yet NO injective
   `≤_m^p` reduction maps `complLang S` into ANY sparse set `T`;
2. Without any injectivity restriction, there exists a concrete non-trivial tally (hence sparse)
   language `T` (`wat92DiagTally`) with `Poly1TTRed (complLang T) T` yet
   `¬ PolyManyOneRed (complLang T) T`. -/
theorem wat92_co_sparse_1tt_not_m_to_sparse :
    (∀ S : Lang, IsSparse S →
      Poly1TTRed (complLang S) S ∧
      ∀ T : Lang, IsSparse T → ∀ w : PolyManyOneWitness (complLang S) T,
        ¬ Function.Injective w.f) ∧
    (∃ T : Lang, IsTally T ∧ IsSparse T ∧
      Poly1TTRed (complLang T) T ∧ ¬ PolyManyOneRed (complLang T) T) := by
  refine ⟨fun S hS => ⟨complLang_poly1TTRed_self S,
    fun T hT w => no_inj_manyOne_coSparse_to_sparse hS hT w⟩, ?_⟩
  have h := wat92_tally_compl_1tt_not_m
  exact ⟨wat92DiagTally, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ## Section 2: Sharpness Contrast 2 — Necessity of Sign-Awareness (`pos` vs `neg`) -/

/-- Concrete `4`-interval chain `[(0, 1), (2, 3), (4, 5), (6, 7)]` demonstrating failure of naive
positive-only pruning under `neg` queries. -/
def negContrastIntervals : List Interval := [(0, 1), (2, 3), (4, 5), (6, 7)]

/-- Concrete `neg`-only boundary records aligned with `negContrastIntervals` for `kMax = 7` under
the empty sparse oracle `fun _ => false`. -/
def negContrastRecs : List OneTTRec :=
  [⟨[false], .neg⟩, ⟨[true], .neg⟩, ⟨[false, false], .neg⟩]

/-- **Sharpness Contrast 2 (`wat92_naive_pos_only_fails_on_neg_queries`):**
On `negContrastIntervals` with `kMax = 7` under the empty sparse oracle `S = ∅` (census `0`):
1. `negContrastIntervals` is `StrictlyOrdered`, contains `kMax = 7`, and `negContrastRecs` is
   `BoundaryAligned` with `negContrastIntervals` under `S = ∅`;
2. Every naive positive-only right-pruning rule `negContrastIntervals.take (i + 1)` (`i < 3`)
   **falsely eliminates `kMax = 7`** (`¬ InIntervals 7 (negContrastIntervals.take (i + 1))`);
3. Watanabe's exact sign-aware `wat92PruneStep 0 negContrastIntervals negContrastRecs` drops the
   left interval (`[(2, 3), (4, 5), (6, 7)]`), strictly shrinks the frontier (`3 < 4`), and
   **preserves `InIntervals 7`**! -/
theorem wat92_naive_pos_only_fails_on_neg_queries :
    StrictlyOrdered negContrastIntervals ∧
    InIntervals 7 negContrastIntervals ∧
    BoundaryAligned negContrastIntervals negContrastRecs (fun _ => false) 7 2 ∧
    (∀ i < negContrastRecs.length, ¬ InIntervals 7 (negContrastIntervals.take (i + 1))) ∧
    (wat92PruneStep 0 negContrastIntervals negContrastRecs = [(2, 3), (4, 5), (6, 7)] ∧
      (wat92PruneStep 0 negContrastIntervals negContrastRecs).length < negContrastIntervals.length ∧
      InIntervals 7 (wat92PruneStep 0 negContrastIntervals negContrastRecs)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro iv hiv
      simp only [negContrastIntervals, List.mem_cons, List.not_mem_nil, or_false] at hiv
      rcases hiv with rfl | rfl | rfl | rfl <;> decide
    · simp [negContrastIntervals]
  · exact ⟨(6, 7), by simp [negContrastIntervals], by decide, by decide⟩
  · refine ⟨rfl, fun i hi => ?_⟩
    have hi3 : i < 3 := hi
    interval_cases i <;>
      simp [negContrastRecs, negContrastIntervals, OneTTRec.eval, OneTTType.eval]
  · intro i hi ⟨iv, hiv, _, hhi⟩
    have hi3 : i < 3 := hi
    interval_cases i <;>
      (simp only [negContrastIntervals, List.take, List.mem_cons, List.not_mem_nil,
        or_false] at hiv;
       rcases hiv with rfl | rfl | rfl <;> omega)
  · decide
  · decide
  · exact ⟨(6, 7), by decide, by decide, by decide⟩

/-! ## Section 3: Sharpness Contrast 3 — Why the Polynomial Sparsity Bound Is Essential -/

/-- Family of `2 ^ k` syntactically distinct satisfiable `1`-variable formulas indexed by `bs : Word`:
every `denseSatFormula bs` is satisfied by `fun _ => true` and has linear encoded length. -/
def denseSatFormula : Word → Formula 1
  | [] => .var ⟨0, by decide⟩
  | false :: bs => .conj (.var ⟨0, by decide⟩) (denseSatFormula bs)
  | true :: bs => .conj (.neg (.neg (.var ⟨0, by decide⟩))) (denseSatFormula bs)

/-- Every `denseSatFormula bs` evaluates to `true` under the all-`true` assignment. -/
theorem denseSatFormula_eval_true : ∀ bs : Word, (denseSatFormula bs).eval (fun _ => true) = true
  | [] => rfl
  | false :: bs => by simp [denseSatFormula, Formula.eval, denseSatFormula_eval_true bs]
  | true :: bs => by simp [denseSatFormula, Formula.eval, denseSatFormula_eval_true bs]

/-- Every `encodeFormula (denseSatFormula bs)` belongs to `satLang`. -/
theorem encodeFormula_denseSatFormula_mem_satLang (bs : Word) :
    satLang (encodeFormula (denseSatFormula bs)) = true :=
  (SATCertificate.satWord_encodeFormula_iff _).mpr ⟨fun _ => true, denseSatFormula_eval_true bs⟩

/-- `denseSatFormula` is injective on `Word`. -/
theorem denseSatFormula_inj : Function.Injective denseSatFormula := by
  intro bs₁
  induction bs₁ with
  | nil =>
      intro bs₂ h
      cases bs₂ with
      | nil => rfl
      | cons b _ => cases b <;> simp [denseSatFormula] at h
  | cons b₁ t₁ ih =>
      intro bs₂ h
      cases bs₂ with
      | nil => cases b₁ <;> simp [denseSatFormula] at h
      | cons b₂ t₂ =>
          cases b₁ <;> cases b₂ <;> simp only [denseSatFormula, Formula.conj.injEq] at h
          · exact congrArg (List.cons false) (ih h.2)
          · cases h.1
          · cases h.1
          · exact congrArg (List.cons true) (ih h.2)

/-- Linear bit-length bound for `encodeFormula (denseSatFormula bs)`: `≤ 10 * bs.length + 6`. -/
theorem encodeFormula_denseSatFormula_length_le (bs : Word) :
    (encodeFormula (denseSatFormula bs)).length ≤ 10 * bs.length + 6 := by
  have hbody : ∀ ws : Word, (encodeBody (denseSatFormula ws)).length ≤ 10 * ws.length + 4 := by
    intro ws
    induction ws with
    | nil => decide
    | cons b rest ih =>
        cases b <;> simp only [denseSatFormula, encodeBody, List.length_append, List.length_cons,
          List.length_nil, unary_length] at ih ⊢ <;> omega
  have h1 := hbody bs
  simp only [encodeFormula, List.length_append, unary_length]
  omega

/-- `satLang` is NOT sparse (`¬ IsSparse satLang`). -/
theorem satLang_not_isSparse : ¬ IsSparse satLang := by
  rintro ⟨cs, ks, hSc⟩
  obtain ⟨k, hk⟩ := exists_two_pow_ge_poly ks (cs * 16 ^ ks + 2)
  have hdom : (cs * 16 ^ ks + 2) * (k + 1) ^ ks ≤ 2 ^ k := hk k (Nat.le_refl k)
  let enc : Word → Word := fun bs => encodeFormula (denseSatFormula bs)
  have henc_inj : Function.Injective enc := by
    intro bs₁ bs₂ h
    have hdec := congrArg decodeFormula h
    rw [SATCertificate.decodeFormula_encodeFormula,
      SATCertificate.decodeFormula_encodeFormula] at hdec
    have hsigma : (⟨1, denseSatFormula bs₁⟩ : Σ n, Formula n) = ⟨1, denseSatFormula bs₂⟩ :=
      Option.some.inj hdec
    exact denseSatFormula_inj (eq_of_heq (Sigma.mk.inj_iff.mp hsigma).2)
  let qs : List Word := (wordsOfLen k).map enc
  have hqs_nodup : qs.Nodup := (wordsOfLen_nodup k).map henc_inj
  have hqs_mem : ∀ q ∈ qs, q.length ≤ 10 * k + 6 ∧ satLang q = true := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨bs, hbs, rfl⟩
    have hlen : bs.length = k := (mem_wordsOfLen_iff k bs).mp hbs
    exact ⟨hlen ▸ encodeFormula_denseSatFormula_length_le bs,
      encodeFormula_denseSatFormula_mem_satLang bs⟩
  have hcard : 2 ^ k ≤ cs * (10 * k + 6 + 1) ^ ks := by
    have h1 := sparseCensus_nodup_le hSc hqs_nodup hqs_mem
    simpa [qs, wordsOfLen_length] using h1
  have hle16 : 10 * k + 6 + 1 ≤ 16 * (k + 1) := by omega
  have hpow := Nat.pow_le_pow_left hle16 ks
  rw [Nat.mul_pow] at hpow
  have h1k : 1 ≤ (k + 1) ^ ks := Nat.pow_pos (Nat.succ_pos k)
  have hlt : cs * (10 * k + 6 + 1) ^ ks < 2 ^ k := by
    calc cs * (10 * k + 6 + 1) ^ ks
        ≤ cs * (16 ^ ks * (k + 1) ^ ks) := Nat.mul_le_mul_left _ hpow
      _ = cs * 16 ^ ks * (k + 1) ^ ks := by ring
      _ < (cs * 16 ^ ks + 2) * (k + 1) ^ ks := Nat.mul_lt_mul_of_pos_right (by omega) h1k
      _ ≤ 2 ^ k := hdom
  omega

/-- **Sharpness Contrast 3 (`wat92_dense_oracle_allows_trivial_1tt`):**
Every `L ∈ InNP` reduces via `PolyManyOneRed` (and hence via `Poly1TTRed`) to `satLang`, while
`¬ IsSparse satLang` — proving that dropping the sparsity hypothesis makes `NP ≤_{1-tt}^p S`
unconditionally true without collapsing `P` and `NP`. -/
theorem wat92_dense_oracle_allows_trivial_1tt :
    (∀ L : Lang, InNP L → PolyManyOneRed L satLang ∧ Poly1TTRed L satLang) ∧
    ¬ IsSparse satLang :=
  ⟨fun _ hL => ⟨satLang_np_complete hL, polyManyOneRed_implies_poly1TTRed (satLang_np_complete hL)⟩,
   satLang_not_isSparse⟩

/-! ## Section 4: Executable `decide` Witnesses (`≥ 4` `decide`-Checked Theorems) -/

/-- Canonical sorted `8`-interval chain over `0..7` (`[(0,0), (1,1), ..., (7,7)]`). -/
def chain8 : List Interval :=
  [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7)]

/-- Concrete `7`-boundary `pos`-overflow record list (`4` `pos` > `s = 2`, `3` `neg`, pairwise
distinct queries) aligned with `kMax = 2` under the sparse oracle `q ∈ {[false], [true]}`. -/
def posOverflowRecs7 : List OneTTRec :=
  [⟨[false], .pos⟩, ⟨[true], .pos⟩, ⟨[false, false], .neg⟩, ⟨[false, true], .pos⟩,
   ⟨[true, false], .neg⟩, ⟨[true, true], .pos⟩, ⟨[false, false, false], .neg⟩]

/-- Concrete `7`-boundary `neg`-overflow record list (`2` `pos` ≤ `s = 2`, `5` `neg` > `s = 2`,
pairwise distinct queries) aligned with `kMax = 6` under a sparse oracle of census `s = 2`. -/
def negOverflowRecs7 : List OneTTRec :=
  [⟨[false], .neg⟩, ⟨[true], .neg⟩, ⟨[false, false], .pos⟩, ⟨[false, true], .neg⟩,
   ⟨[true, false], .pos⟩, ⟨[true, true], .neg⟩, ⟨[false, false, false], .neg⟩]

/-- Executable membership check `k ∈ Is` for `decide` witnesses. -/
def inIntervalsBool (k : Nat) (Is : List Interval) : Bool :=
  Is.any fun iv => decide (iv.1 ≤ k ∧ k ≤ iv.2)

/-- **Executable `decide` Witness 1 (`wat92_witness_dual_pos_neg_pruning`):**
On the sorted `8`-interval chain `chain8` with sparsity cap `s = 2`:
- `pos`-overflow (`4 > 2` `pos` boundaries) prunes via the rightmost `pos` boundary `iMax = 5`,
  yielding `6 < 8` intervals while preserving `kMax = 2`;
- `neg`-overflow (`5 > 2` `neg` boundaries, `2 ≤ 2` `pos` boundaries) prunes via the leftmost `neg`
  boundary `iMin = 0`, yielding `7 < 8` intervals while preserving `kMax = 6`. -/
theorem wat92_witness_dual_pos_neg_pruning :
    let outPos := wat92PruneStep 2 chain8 posOverflowRecs7
    let outNeg := wat92PruneStep 2 chain8 negOverflowRecs7
    (posIndices posOverflowRecs7).length = 4 ∧
    outPos = chain8.take 6 ∧ outPos.length = 6 ∧ inIntervalsBool 2 outPos = true ∧
    (posIndices negOverflowRecs7).length = 2 ∧ (negIndices negOverflowRecs7).length = 5 ∧
    outNeg = chain8.drop 1 ∧ outNeg.length = 7 ∧ inIntervalsBool 6 outNeg = true := by
  decide

/-- Concrete `7`-boundary record list with a **same-sign** query collision (`i = 1`, `j = 4`,
both `pos` querying `[true, true]`). -/
def sameSignCollisionRecs7 : List OneTTRec :=
  [⟨[false], .pos⟩, ⟨[true, true], .pos⟩, ⟨[false, false], .neg⟩, ⟨[false, true], .pos⟩,
   ⟨[true, true], .pos⟩, ⟨[true, false], .neg⟩, ⟨[false, false, false], .pos⟩]

/-- Concrete `7`-boundary record list with an **opposite-sign** query collision (`i = 1` `pos`,
`j = 4` `neg`, both querying `[true, true]`). -/
def oppSignCollisionRecs7 : List OneTTRec :=
  [⟨[false], .pos⟩, ⟨[true, true], .pos⟩, ⟨[false, false], .neg⟩, ⟨[false, true], .pos⟩,
   ⟨[true, true], .neg⟩, ⟨[true, false], .neg⟩, ⟨[false, false, false], .pos⟩]

/-- **Executable `decide` Witness 2 (`wat92_witness_query_collision_same_and_opp_sign`):**
On `chain8` (`Fin 8` domain):
- Same-sign collision at `(i = 1, j = 4)` excises indices `2, 3, 4`, returning
  `[(0,0), (1,1), (5,5), (6,6), (7,7)]` (length `5 < 8`), preserving `kMax = 1` and `kMax = 6`;
- Opposite-sign collision at `(i = 1, j = 4)` isolates the strict middle slice
  `[(2,2), (3,3), (4,4)]` (length `3 < 8`), preserving `kMax = 3`. -/
theorem wat92_witness_query_collision_same_and_opp_sign :
    let outSame := wat92PruneStep 2 chain8 sameSignCollisionRecs7
    let outOpp := wat92PruneStep 2 chain8 oppSignCollisionRecs7
    outSame = [(0, 0), (1, 1), (5, 5), (6, 6), (7, 7)] ∧
    outSame.length = 5 ∧ inIntervalsBool 1 outSame = true ∧ inIntervalsBool 6 outSame = true ∧
    outOpp = [(2, 2), (3, 3), (4, 4)] ∧
    outOpp.length = 3 ∧ inIntervalsBool 3 outOpp = true := by
  decide

/-- Direct executable left-set evaluator on a concrete `m`-variable formula `φ` and assignment
index `k < 2 ^ m`. -/
def leftSatDirect {m : Nat} (φ : Formula m) (k : Nat) : Bool :=
  (List.range (2 ^ m)).any fun k' => decide (k ≤ k') && φ.eval (fun i => k'.testBit i.val)

/-- Exact correspondence between `leftSatDirect φ k` and `leftSatLang` on `natToWordLsb m k`. -/
theorem leftSatLang_eq_leftSatDirect {m : Nat} (φ : Formula m) {k : Nat} (hk : k < 2 ^ m) :
    leftSatLang (pairWord (encodeFormula φ) (natToWordLsb m k)) = leftSatDirect φ k := by
  apply Bool.eq_iff_iff.mpr
  rw [OgiwaraWatanabeLeftSetCore.leftSatWord_encodeFormula_iff]
  simp only [OgiwaraWatanabeLeftSetCore.natToWordLsb_length, true_and,
    wordToNat_natToWordLsb m k hk, leftSatDirect, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨w', hw'len, hle, hev⟩
    exact ⟨PNP.YapThirdLevelCollapseCore.wordToNat w',
      hw'len ▸ OgiwaraWatanabeLeftSetCore.wordToNat_lt_two_pow w', hle, hev⟩
  · rintro ⟨k', hk'lt, hle, hev⟩
    refine ⟨natToWordLsb m k', OgiwaraWatanabeLeftSetCore.natToWordLsb_length m k', ?_, ?_⟩
    · rw [wordToNat_natToWordLsb m k' hk'lt]; exact hle
    · rw [wordToNat_natToWordLsb m k' hk'lt]; exact hev

/-- Concrete satisfiable `3`-variable formula `x₀ ∧ ¬x₁ ∧ x₂` (unique satisfying assignment `5`,
i.e. `[true, false, true]` in LSB-first order). -/
def satFormula3 : Formula 3 :=
  .conj (.var ⟨0, by decide⟩) (.conj (.neg (.var ⟨1, by decide⟩)) (.var ⟨2, by decide⟩))

/-- Concrete unsatisfiable `3`-variable formula `x₀ ∧ ¬x₀`. -/
def unsatFormula3 : Formula 3 :=
  .conj (.var ⟨0, by decide⟩) (.neg (.var ⟨0, by decide⟩))

/-- **Executable `decide` Witness 3 (`wat92_witness_leftSat_downward_closure`):**
Evaluates `leftSatDirect` across all `8` 3-bit assignments `k ∈ 0..7` for both `satFormula3`
(yielding exact downward-closed prefix `[true, true, true, true, true, true, false, false]`,
matching `k ≤ 5`) and `unsatFormula3` (yielding all `false`). -/
theorem wat92_witness_leftSat_downward_closure :
    (List.range 8).map (leftSatDirect satFormula3) =
      [true, true, true, true, true, true, false, false] ∧
    (List.range 8).map (leftSatDirect unsatFormula3) =
      [false, false, false, false, false, false, false, false] := by
  decide

/-- Lifted corollary transferring `wat92_witness_leftSat_downward_closure` directly to
`leftSatLang (pairWord (encodeFormula _) (natToWordLsb 3 k))`. -/
theorem wat92_witness_leftSatLang_downward_closure :
    (List.range 8).map (fun k =>
      leftSatLang (pairWord (encodeFormula satFormula3) (natToWordLsb 3 k))) =
      [true, true, true, true, true, true, false, false] ∧
    (List.range 8).map (fun k =>
      leftSatLang (pairWord (encodeFormula unsatFormula3) (natToWordLsb 3 k))) =
      [false, false, false, false, false, false, false, false] := by
  have h1 : (List.range 8).map (fun k =>
      leftSatLang (pairWord (encodeFormula satFormula3) (natToWordLsb 3 k))) =
      (List.range 8).map (leftSatDirect satFormula3) :=
    List.map_congr_left fun k hk => leftSatLang_eq_leftSatDirect satFormula3 (List.mem_range.mp hk)
  have h2 : (List.range 8).map (fun k =>
      leftSatLang (pairWord (encodeFormula unsatFormula3) (natToWordLsb 3 k))) =
      (List.range 8).map (leftSatDirect unsatFormula3) :=
    List.map_congr_left fun k hk => leftSatLang_eq_leftSatDirect unsatFormula3 (List.mem_range.mp hk)
  rw [h1, h2]
  exact wat92_witness_leftSat_downward_closure

/-- Concrete sparse language on `{0, 1}³` accepting only `[false, false, false]` and
`[true, true, true]` (`2` of `8` strings). -/
def sparseSet3 (w : Word) : Bool :=
  (w == [false, false, false]) || (w == [true, true, true])

/-- **Executable `decide` Witness 4 (`wat92_witness_cosparse_1tt_vs_pigeonhole`):**
On `{0, 1}³`:
1. `complLang sparseSet3` agrees pointwise with `OneTTType.neg.eval ∘ sparseSet3` across all `8`
   words of `wordsOfLen 3`;
2. `sparseSet3` accepts `2` words of length `3`, whereas `complLang sparseSet3` accepts `6` words
   of length `3` — strictly exceeding the sparse target capacity (`2 < 6`), so any map from the
   `6` accepted words of `complLang sparseSet3` into the `2` accepted words of `sparseSet3`
   necessarily collides by pigeonhole! -/
theorem wat92_witness_cosparse_1tt_vs_pigeonhole :
    (wordsOfLen 3).all (fun w => complLang sparseSet3 w == OneTTType.neg.eval (sparseSet3 w)) = true ∧
    ((wordsOfLen 3).filter sparseSet3).length = 2 ∧
    ((wordsOfLen 3).filter (complLang sparseSet3)).length = 6 ∧
    ((wordsOfLen 3).filter sparseSet3).length < ((wordsOfLen 3).filter (complLang sparseSet3)).length := by
  decide

/-- Concrete `7`-boundary record list with a `const0` boundary at `i = 3` and another with `const1`
at `i = 2`, plus a deterministic `mkRec` driving `wat92PruneLoop` from `8` intervals to `≤ 5`. -/
def const0Recs7 : List OneTTRec :=
  [⟨[false], .pos⟩, ⟨[true], .neg⟩, ⟨[false, false], .pos⟩, ⟨[], .const0⟩,
   ⟨[true, false], .neg⟩, ⟨[true, true], .pos⟩, ⟨[false, false, false], .neg⟩]

/-- Concrete `7`-boundary record list with a `const1` boundary at `i = 2`. -/
def const1Recs7 : List OneTTRec :=
  [⟨[false], .pos⟩, ⟨[true], .neg⟩, ⟨[], .const1⟩, ⟨[false, true], .pos⟩,
   ⟨[true, false], .neg⟩, ⟨[true, true], .pos⟩, ⟨[false, false, false], .neg⟩]

/-- **Executable `decide` Witness 5 (`wat92_witness_const_and_loop_pruning`):**
Verifies exact constant-boundary pruning (`const0` takes prefix `4`, `const1` drops prefix `3`)
and full `wat92PruneLoop` convergence from `8` intervals down to `≤ 5` (`2 * 2 + 1`) preserving
`kMax = 2`. -/
theorem wat92_witness_const_and_loop_pruning :
    wat92PruneStep 2 chain8 const0Recs7 = [(0, 0), (1, 1), (2, 2), (3, 3)] ∧
    wat92PruneStep 2 chain8 const1Recs7 = [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7)] ∧
    let loopOut := wat92PruneLoop 2
      (fun v => ⟨natToWordLsb 3 v, if v % 2 == 0 then .pos else .neg⟩) 8 chain8
    loopOut.length ≤ 5 ∧ inIntervalsBool 2 loopOut = true := by
  decide

end PNP.Wat92SharpnessAndWitnessTheorem
