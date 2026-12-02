/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ProofSystemsWithAdviceCore

/-!
# Ogiwara–Watanabe (1991) Left Sets, Sparse Sets, and Bounded Truth-Table Reductions

This module establishes the complexity-theoretic and polynomial-time computational
foundations for Ogiwara and Watanabe's theorem (*SIAM J. Comput.* **20**(3):471–483,
1991; *STOC* 1990, pp. 457–467) proving that if `SAT` is `k`-bounded truth-table
reducible (`≤^p_{btt}`) to any sparse set, then `P = NP`:

1. **Sparse and Tally Languages (`SparseWitness`, `IsSparse`, `IsTally`):**
   Formalizes polynomially bounded census sets over `Word := List Bool` via
   `wordsUpTo n`, proves the choice-free duplicate-free list census characterization
   `sparseWitness_nodup_length_le`, and proves every tally language is sparse.
2. **Bounded Truth-Table Reductions (`ManyOneReduces`, `BTTReduces`, `BoundedTTReduces`):**
   Formalizes polynomial-time many-one (`≤^p_m`), fixed-arity `k`-truth-table
   (`≤^p_{k-tt}`), bounded truth-table (`≤^p_{btt}`), bounded disjunctive (`k-dtt`),
   and bounded conjunctive (`k-ctt`) reductions directly over `CorePolyTimeFn` /
   clocked `BinaryMachine`s, together with `vecTT` / `evalTT` truth-table encoding,
   composition laws, uniform polynomial query-length bounds, and `CorePolyTimeFn`
   evaluators.
3. **LSB-First Bit-Vector Arithmetic (`bvLe`, `bvMid`, `bvSucc`, `leadingTrues`):**
   Provides choice-free, `CorePolyTimeFn`-computable bit-vector operations over
   `m`-bit assignments matching `YapThirdLevelCollapseCore.wordToNat` for interval
   bisection and lexicographic ordering.
4. **Ogiwara–Watanabe Left Set (`leftSatWord`):**
   Defines the lexicographic left-set language `leftSatWord` for propositional SAT,
   proves downward closure (prefix-interval monotonicity), proves `leftSatWord ∈ InBM_NP`,
   derives the Cook–Levin many-one reduction `leftSatWord ≤^p_m satWord`, and transfers
   any `satWord ≤^p_{k-tt} S` reduction to `leftSatWord ≤^p_{k-tt} S`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.OgiwaraWatanabeLeftSetCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.OptimalProofSystems
open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le encodeWordList length_le_encodeWordList)
open PNP.HeytingFPBinaryBridge
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff wordsOfLen_nodup
  wordsUpTo mem_wordsUpTo_iff exists_not_mem_of_nodup_length_lt)
open PNP.SecondOrderPHHierarchy
open PNP.ProofSystemsWithAdvice
open PNP.PolyTimeTransducerBridge hiding Word
open PNP.YapThirdLevelCollapseCore (wordToNat wordToNat_testBit evalFormulaWord
  core_evalFormulaWord evalFormulaWord_encodeFormula evalFormulaWord_of_satWord_false
  core_headD_false core_isPairWord)
open PNP.ImpagliazzoFiveWorldsCore (InP InNP)

/-- Binary word (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: Sparse and Tally Languages -/

/-- A concrete polynomial census witness `(cs, ks)` for `S`: at every length bound `n`,
at most `cs * (n + 1) ^ ks` words of length `≤ n` belong to `S`. -/
def SparseWitness (S : Word → Bool) (cs ks : Nat) : Prop :=
  ∀ n : Nat, ((wordsUpTo n).filter S).length ≤ cs * (n + 1) ^ ks

/-- A binary language `S` is sparse (`IsSparse S`) iff its census up to length `n` is
bounded by some polynomial `cs * (n + 1) ^ ks`. -/
def IsSparse (S : Word → Bool) : Prop :=
  ∃ cs ks : Nat, SparseWitness S cs ks

/-- A binary language `T` is tally (`IsTally T`) iff every accepted word consists solely
of `true` (`1`) bits. -/
def IsTally (T : Word → Bool) : Prop :=
  ∀ w : Word, T w = true → ∀ b ∈ w, b = true

private theorem wordsUpTo_nodup : ∀ n : Nat, (wordsUpTo n).Nodup
  | 0 => by simp [wordsUpTo]
  | n + 1 => by
      simp only [wordsUpTo, List.nodup_append]
      refine ⟨wordsUpTo_nodup n, wordsOfLen_nodup (n + 1), ?_⟩
      intro u hu v hv heq
      subst heq
      have h1 := (mem_wordsUpTo_iff n u).mp hu
      have h2 := (mem_wordsOfLen_iff (n + 1) u).mp hv
      omega

/-- Choice-free finite-set census bound: under `SparseWitness S cs ks`, any
duplicate-free list `qs` of accepted words of length `≤ n` has length `≤ cs * (n + 1) ^ ks`. -/
theorem sparseWitness_nodup_length_le {S : Word → Bool} {cs ks n : Nat}
    (hS : SparseWitness S cs ks) {qs : List Word} (hnodup : qs.Nodup)
    (hmem : ∀ q ∈ qs, q.length ≤ n ∧ S q = true) :
    qs.length ≤ cs * (n + 1) ^ ks := by
  have hle_filt : qs.length ≤ ((wordsUpTo n).filter S).length := by
    by_contra hlt
    have hgt : ((wordsUpTo n).filter S).length < qs.length := Nat.lt_of_not_le hlt
    obtain ⟨q, hq_qs, hq_not⟩ := exists_not_mem_of_nodup_length_lt hnodup hgt
    obtain ⟨hq_len, hq_S⟩ := hmem q hq_qs
    exact hq_not (List.mem_filter.mpr ⟨(mem_wordsUpTo_iff n q).mpr hq_len, hq_S⟩)
  exact Nat.le_trans hle_filt (hS n)

/-- Converse census characterization: bounding every duplicate-free list of accepted words
of length `≤ n` by `cs * (n + 1) ^ ks` implies `SparseWitness S cs ks`. -/
theorem sparseWitness_of_nodup_bound {S : Word → Bool} {cs ks : Nat}
    (h : ∀ (n : Nat) (qs : List Word), qs.Nodup → (∀ q ∈ qs, q.length ≤ n ∧ S q = true) →
      qs.length ≤ cs * (n + 1) ^ ks) :
    SparseWitness S cs ks := by
  intro n
  refine h n ((wordsUpTo n).filter S) ((wordsUpTo_nodup n).filter S) fun q hq => ?_
  rw [List.mem_filter] at hq
  exact ⟨(mem_wordsUpTo_iff n q).mp hq.1, hq.2⟩

/-- Every tally language is sparse with linear census bound `n + 1`. -/
theorem isTally_implies_isSparse {T : Word → Bool} (hT : IsTally T) : IsSparse T := by
  refine ⟨1, 1, sparseWitness_of_nodup_bound fun n qs hnodup hmem => ?_⟩
  let allT : List Word := (List.range (n + 1)).map (fun k => List.replicate k true)
  have hle : qs.length ≤ allT.length := by
    by_contra hlt
    have hgt : allT.length < qs.length := Nat.lt_of_not_le hlt
    obtain ⟨q, hq_qs, hq_not⟩ := exists_not_mem_of_nodup_length_lt hnodup hgt
    obtain ⟨hq_len, hq_T⟩ := hmem q hq_qs
    have hrep : q = List.replicate q.length true :=
      List.eq_replicate_iff.mpr ⟨rfl, hT q hq_T⟩
    apply hq_not
    refine List.mem_map.mpr ⟨q.length, List.mem_range.mpr (by omega), hrep.symm⟩
  simpa [allT] using hle

/-- Monotonicity of `SparseWitness` under larger length bounds and polynomial envelopes. -/
theorem sparseWitness_mono {S : Word → Bool} {cs ks cs' ks' : Nat}
    (hS : SparseWitness S cs ks) (hcs : cs ≤ cs') (hks : ks ≤ ks') :
    SparseWitness S cs' ks' := by
  intro n
  exact Nat.le_trans (hS n)
    (Nat.mul_le_mul hcs (Nat.pow_le_pow_right (Nat.succ_pos n) hks))

/-! ## Section 2: Many-One and Bounded Truth-Table Reductions -/

/-- Polynomial-time many-one reduction witness from `L₁` to `L₂` over `CorePolyTimeFn`. -/
structure ManyOneWitness (L₁ L₂ : Word → Bool) where
  -- Polynomial-time reduction map.
  map : Word → Word
  -- Proof that `map` is computable in polynomial time.
  map_poly : CorePolyTimeFn map
  -- Correctness of the many-one reduction.
  correct : ∀ x : Word, L₁ x = L₂ (map x)

/-- Polynomial-time many-one reducibility `L₁ ≤^p_m L₂`. -/
def ManyOneReduces (L₁ L₂ : Word → Bool) : Prop :=
  Nonempty (ManyOneWitness L₁ L₂)

/-- Reflexivity of `ManyOneReduces`. -/
theorem manyOneReduces_refl (L : Word → Bool) : ManyOneReduces L L :=
  ⟨⟨fun x => x, core_id, fun _ => rfl⟩⟩

/-- Transitivity of `ManyOneReduces`. -/
theorem manyOneReduces_trans {L₁ L₂ L₃ : Word → Bool}
    (h₁₂ : ManyOneReduces L₁ L₂) (h₂₃ : ManyOneReduces L₂ L₃) :
    ManyOneReduces L₁ L₃ := by
  rcases h₁₂ with ⟨w₁₂⟩
  rcases h₂₃ with ⟨w₂₃⟩
  exact ⟨⟨fun x => w₂₃.map (w₁₂.map x), core_comp w₂₃.map_poly w₁₂.map_poly,
    fun x => (w₁₂.correct x).trans (w₂₃.correct (w₁₂.map x))⟩⟩

/-- `InBM_P` is closed downward under `ManyOneReduces`. -/
theorem manyOneReduces_inBM_P {L₁ L₂ : Word → Bool}
    (hred : ManyOneReduces L₁ L₂) (h₂ : ClockedAlternationCore.InBM_P L₂) :
    ClockedAlternationCore.InBM_P L₁ := by
  rcases hred with ⟨w⟩
  rw [← inBM_P_iff_clockedInBM_P] at h₂ ⊢
  rw [inBM_P_iff_corePolyTimeFn_singleton] at h₂ ⊢
  exact (core_comp h₂ w.map_poly).of_eq fun x => by simp [w.correct x]

/-- Polynomial-time `k`-bounded truth-table reduction witness from `L` to `S`: computes `k`
non-adaptive queries `query 0 x, ..., query (k - 1) x` and a `k`-ary Boolean evaluator
`eval x : (Fin k → Bool) → Bool` in polynomial time. -/
structure KTTWitness (k : Nat) (L S : Word → Bool) where
  -- Non-adaptive query functions `q_0(x), ..., q_{k-1}(x)`.
  query : Fin k → Word → Word
  -- Each query function is computable in `CorePolyTimeFn`.
  query_poly : ∀ i : Fin k, CorePolyTimeFn (query i)
  -- Truth-table evaluator mapping `x` and oracle answers to a Boolean decision.
  eval : Word → (Fin k → Bool) → Bool
  -- For each fixed answer vector `b`, `x ↦ eval x b` is computable in `CorePolyTimeFn`.
  eval_poly : ∀ b : Fin k → Bool, CorePolyTimeFn (fun x => [eval x b])
  -- Exact reduction correctness relative to oracle `S`.
  correct : ∀ x : Word, L x = eval x (fun i => S (query i x))

/-- Polynomial-time `k`-truth-table reducibility `L ≤^p_{k-tt} S`. -/
def BTTReduces (k : Nat) (L S : Word → Bool) : Prop :=
  Nonempty (KTTWitness k L S)

/-- Polynomial-time bounded truth-table reducibility `L ≤^p_{btt} S`: `BTTReduces k L S`
for some constant query count `k : Nat`. -/
def BoundedTTReduces (L S : Word → Bool) : Prop :=
  ∃ k : Nat, BTTReduces k L S

/-- Polynomial-time `k`-disjunctive truth-table reducibility `L ≤^p_{k-dtt} S`. -/
def DisjunctiveBTTReduces (k : Nat) (L S : Word → Bool) : Prop :=
  ∃ (query : Fin k → Word → Word),
    (∀ i : Fin k, CorePolyTimeFn (query i)) ∧
    ∀ x : Word, L x = (List.ofFn fun i : Fin k => S (query i x)).any id

/-- Polynomial-time `k`-conjunctive truth-table reducibility `L ≤^p_{k-ctt} S`. -/
def ConjunctiveBTTReduces (k : Nat) (L S : Word → Bool) : Prop :=
  ∃ (query : Fin k → Word → Word),
    (∀ i : Fin k, CorePolyTimeFn (query i)) ∧
    ∀ x : Word, L x = (List.ofFn fun i : Fin k => S (query i x)).all id

/-- Flatten a `k`-ary Boolean function `f : (Fin k → Bool) → Bool` into a `2 ^ k`-bit
binary tree list ordered recursively by coordinate `0` (`false` branch then `true` branch). -/
def vecTT : (k : Nat) → ((Fin k → Bool) → Bool) → List Bool
  | 0, f => [f Fin.elim0]
  | k + 1, f =>
      vecTT k (fun g => f (Fin.cases false g)) ++
      vecTT k (fun g => f (Fin.cases true g))

/-- `vecTT k f` has exact bit length `2 ^ k`. -/
@[simp] theorem vecTT_length : ∀ (k : Nat) (f : (Fin k → Bool) → Bool),
    (vecTT k f).length = 2 ^ k
  | 0, _ => rfl
  | k + 1, f => by
      simp only [vecTT, List.length_append, vecTT_length k, Nat.pow_succ]
      omega

/-- Evaluate a binary truth-table tree `tt` (length `2 ^ qs.length`) against query list
`qs` and oracle `S`. -/
def evalTT : List Word → List Bool → (Word → Bool) → Bool
  | [], tt, _ => tt.headD false
  | q :: qs, tt, S =>
      let half := 2 ^ qs.length
      if S q then evalTT qs (tt.drop half) S
      else evalTT qs (tt.take half) S

/-- Evaluating `evalTT` at the all-`false` oracle returns the first bit `tt.headD false`
whenever `tt.length = 2 ^ qs.length`. -/
theorem evalTT_all_false : ∀ (qs : List Word) (tt : List Bool),
    tt.length = 2 ^ qs.length →
    evalTT qs tt (fun _ => false) = tt.headD false
  | [], tt, _ => rfl
  | q :: qs, tt, hlen => by
      have hpos : 0 < 2 ^ qs.length := Nat.pow_pos (by decide)
      have hhalf : 2 ^ qs.length ≤ tt.length := by
        rw [hlen, List.length_cons, Nat.pow_succ]; omega
      have htake_len : 0 < (tt.take (2 ^ qs.length)).length := by
        rw [List.length_take, Nat.min_eq_left hhalf]; exact hpos
      have hih := evalTT_all_false qs (tt.take (2 ^ qs.length))
        (by rw [List.length_take, Nat.min_eq_left hhalf])
      have hhead : (tt.take (2 ^ qs.length)).headD false = tt.headD false := by
        cases tt with
        | nil => simp at htake_len
        | cons b bs =>
            cases hw : 2 ^ qs.length with
            | zero => omega
            | succ m => rfl
      simpa only [evalTT, Bool.false_eq_true, ↓reduceIte, hhead] using hih

/-- `evalTT` on `(List.ofFn q, vecTT k f)` agrees identically with `f (fun i => S (q i))`. -/
theorem evalTT_vecTT : ∀ (k : Nat) (q : Fin k → Word) (f : (Fin k → Bool) → Bool)
    (S : Word → Bool),
    evalTT (List.ofFn q) (vecTT k f) S = f (fun i => S (q i))
  | 0, q, f, S => by
      have hfun : (fun i : Fin 0 => S (q i)) = Fin.elim0 := funext fun i => Fin.elim0 i
      simp [List.ofFn_zero, evalTT, vecTT, hfun]
  | k + 1, q, f, S => by
      rw [List.ofFn_succ]
      simp only [evalTT, vecTT, List.length_ofFn]
      have hlen : (vecTT k (fun g => f (Fin.cases false g))).length = 2 ^ k := vecTT_length k _
      cases hq0 : S (q 0) with
      | false =>
          rw [← hlen, List.take_left]
          have hih := evalTT_vecTT k (fun i => q i.succ) (fun g => f (Fin.cases false g)) S
          simpa [show (fun i : Fin (k + 1) => S (q i)) =
              Fin.cases false (fun i => S (q i.succ)) from
              funext (Fin.cases hq0 fun _ => rfl)] using hih
      | true =>
          rw [← hlen, List.drop_left]
          have hih := evalTT_vecTT k (fun i => q i.succ) (fun g => f (Fin.cases true g)) S
          simpa [show (fun i : Fin (k + 1) => S (q i)) =
              Fin.cases true (fun i => S (q i.succ)) from
              funext (Fin.cases hq0 fun _ => rfl)] using hih

/-- Uniform polynomial length bound across all `k` queries of `W : KTTWitness k L S`. -/
theorem kttWitness_query_poly_bound {k : Nat} {L S : Word → Bool} (W : KTTWitness k L S) :
    ∃ Cq Dq : Nat, ∀ (i : Fin k) (x : Word),
      (W.query i x).length ≤ Cq * (x.length + 1) ^ Dq := by
  have haux : ∀ (m : Nat) (f : Fin m → Word → Word),
      (∀ i : Fin m, CorePolyTimeFn (f i)) →
      ∃ C D : Nat, ∀ (i : Fin m) (x : Word), (f i x).length ≤ C * (x.length + 1) ^ D := by
    intro m f hf
    induction m with
    | zero => exact ⟨0, 0, fun i => Fin.elim0 i⟩
    | succ m ih =>
        obtain ⟨C₀, D₀, h₀⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
        obtain ⟨w₀⟩ := hf 0
        let C := w₀.coeff + C₀
        let D := max w₀.deg D₀
        refine ⟨C, D, fun i x => ?_⟩
        have h1 : 1 ≤ x.length + 1 := Nat.succ_pos _
        refine Fin.cases ?_ (fun j => ?_) i
        · have hw := w₀.toPolyWitness.len_le x
          have hp := Nat.pow_le_pow_right h1 (le_max_left w₀.deg D₀)
          have hm := Nat.mul_le_mul (Nat.le_add_right w₀.coeff C₀) hp
          exact Nat.le_trans hw hm
        · have hj := h₀ j x
          have hp := Nat.pow_le_pow_right h1 (le_max_right w₀.deg D₀)
          have hm := Nat.mul_le_mul (Nat.le_add_left C₀ w₀.coeff) hp
          exact Nat.le_trans hj hm
  exact haux k W.query W.query_poly

/-- Every `vecTT k (W.eval x)` truth table is computable in `CorePolyTimeFn` for fixed `k`. -/
theorem kttWitness_vecTT_corePoly {k : Nat} {L S : Word → Bool} (W : KTTWitness k L S) :
    CorePolyTimeFn (fun x => vecTT k (W.eval x)) := by
  have haux : ∀ (m : Nat) (e : Word → (Fin m → Bool) → Bool),
      (∀ b : Fin m → Bool, CorePolyTimeFn (fun x => [e x b])) →
      CorePolyTimeFn (fun x => vecTT m (e x)) := by
    intro m e he
    induction m with
    | zero =>
        simpa [vecTT] using he Fin.elim0
    | succ m ih =>
        have h0 := ih (fun x g => e x (Fin.cases false g))
          (fun g => he (Fin.cases false g))
        have h1 := ih (fun x g => e x (Fin.cases true g))
          (fun g => he (Fin.cases true g))
        exact core_append h0 h1
  exact haux k W.eval W.eval_poly

/-- The `encodeWordList`-packed query list of `W : KTTWitness k L S` is computable in
`CorePolyTimeFn`. -/
theorem kttWitness_queries_corePoly {k : Nat} {L S : Word → Bool} (W : KTTWitness k L S) :
    CorePolyTimeFn (fun x => encodeWordList (List.ofFn fun i : Fin k => W.query i x)) := by
  have haux : ∀ (m : Nat) (q : Fin m → Word → Word),
      (∀ i : Fin m, CorePolyTimeFn (q i)) →
      CorePolyTimeFn (fun x => encodeWordList (List.ofFn fun i : Fin m => q i x)) := by
    intro m q hq
    induction m with
    | zero =>
        simpa [List.ofFn_zero, encodeWordList] using core_const []
    | succ m ih =>
        have hhead := hq 0
        have htail := ih (fun i => q i.succ) (fun i => hq i.succ)
        exact (core_pair hhead htail).of_eq fun x => by
          rw [List.ofFn_succ, encodeWordList]
  exact haux k W.query W.query_poly

/-- Precomposing a `KTTWitness k L₂ S` with a `ManyOneReduces L₁ L₂` reduction yields
`BTTReduces k L₁ S`. -/
theorem manyOne_comp_ktt {k : Nat} {L₁ L₂ S : Word → Bool}
    (h₁₂ : ManyOneReduces L₁ L₂) (h₂S : BTTReduces k L₂ S) : BTTReduces k L₁ S := by
  rcases h₁₂ with ⟨m⟩
  rcases h₂S with ⟨w⟩
  refine ⟨⟨fun i x => w.query i (m.map x), fun i => core_comp (w.query_poly i) m.map_poly,
    fun x b => w.eval (m.map x) b, fun b => core_comp (w.eval_poly b) m.map_poly,
    fun x => (m.correct x).trans (w.correct (m.map x))⟩⟩

/-- Any many-one reduction `L ≤^p_m S` is a `1`-truth-table reduction `BTTReduces 1 L S`. -/
theorem manyOne_implies_oneTT {L S : Word → Bool} (h : ManyOneReduces L S) :
    BTTReduces 1 L S := by
  rcases h with ⟨w⟩
  refine ⟨⟨fun _ => w.map, fun _ => w.map_poly, fun _ b => b 0,
    fun b => core_const [b 0], fun x => w.correct x⟩⟩

/-- Fortune-style complement many-one reduction `!L ≤^p_m S` yields `BTTReduces 1 L S`. -/
theorem coManyOne_implies_oneTT {L S : Word → Bool}
    (h : ManyOneReduces (fun x => !L x) S) : BTTReduces 1 L S := by
  rcases h with ⟨w⟩
  refine ⟨⟨fun _ => w.map, fun _ => w.map_poly, fun _ b => !b 0,
    fun b => core_const [!b 0], fun x => ?_⟩⟩
  have hc := w.correct x
  cases hLx : L x <;> cases hSx : S (w.map x) <;> simp_all

/-- Bounded disjunctive `k`-dtt reducibility embeds into `BTTReduces k`. -/
theorem disjunctiveBTT_implies_btt {k : Nat} {L S : Word → Bool}
    (h : DisjunctiveBTTReduces k L S) : BTTReduces k L S := by
  rcases h with ⟨q, hq, hspec⟩
  refine ⟨⟨q, hq, fun _ b => (List.ofFn b).any id,
    fun b => core_const [(List.ofFn b).any id], fun x => by
      simpa [List.ofFn_eq_map] using hspec x⟩⟩

/-- Bounded conjunctive `k`-ctt reducibility embeds into `BTTReduces k`. -/
theorem conjunctiveBTT_implies_btt {k : Nat} {L S : Word → Bool}
    (h : ConjunctiveBTTReduces k L S) : BTTReduces k L S := by
  rcases h with ⟨q, hq, hspec⟩
  refine ⟨⟨q, hq, fun _ b => (List.ofFn b).all id,
    fun b => core_const [(List.ofFn b).all id], fun x => by
      simpa [List.ofFn_eq_map] using hspec x⟩⟩

/-! ## Section 3: LSB-First Bit-Vector Arithmetic and Formula Arity -/

/-- Encode a natural number `v` into `m` LSB-first Boolean bits (`v % 2` at index `0`). -/
def natToWordLsb : Nat → Nat → Word
  | 0, _ => []
  | m + 1, v => decide (v % 2 = 1) :: natToWordLsb m (v / 2)

/-- `natToWordLsb m v` always has exact length `m`. -/
@[simp] theorem natToWordLsb_length (m v : Nat) : (natToWordLsb m v).length = m := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih => simp [natToWordLsb, ih]

/-- For `v < 2 ^ m`, `wordToNat (natToWordLsb m v) = v`. -/
theorem wordToNat_natToWordLsb (m v : Nat) (hv : v < 2 ^ m) :
    wordToNat (natToWordLsb m v) = v := by
  induction m generalizing v with
  | zero =>
      simp only [Nat.pow_zero] at hv
      obtain rfl : v = 0 := by omega
      rfl
  | succ m ih =>
      rw [Nat.pow_succ] at hv
      have hih := ih (v / 2) (by omega)
      simp only [natToWordLsb, wordToNat, hih]
      by_cases hmod : v % 2 = 1
      · simp [hmod]; omega
      · have h0 : v % 2 = 0 := by omega
        simp [hmod]; omega

/-- `wordToNat w < 2 ^ w.length` for every word `w`. -/
theorem wordToNat_lt_two_pow (w : Word) : wordToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [wordToNat]
  | cons b bs ih =>
      simp only [wordToNat, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Left inverse on fixed-length words: `natToWordLsb w.length (wordToNat w) = w`. -/
theorem natToWordLsb_wordToNat (w : Word) : natToWordLsb w.length (wordToNat w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | false =>
          have hm : (0 + 2 * wordToNat bs) % 2 = 0 := by omega
          have hd : (0 + 2 * wordToNat bs) / 2 = wordToNat bs := by omega
          simp [natToWordLsb, wordToNat, hm, hd, ih]
      | true =>
          have hm : (1 + 2 * wordToNat bs) % 2 = 1 := by omega
          have hd : (1 + 2 * wordToNat bs) / 2 = wordToNat bs := by omega
          simp [natToWordLsb, wordToNat, hm, hd, ih]

/-- LSB-first less-than-or-equal comparison step on bit pairs `(a_i, b_i)`. -/
def bvLeStep (acc : Bool) (ab : Bool × Bool) : Bool :=
  if ab.1 == ab.2 then acc else ab.2

/-- LSB-first unsigned less-than-or-equal comparison on words `a, b`. -/
def bvLe (a b : Word) : Bool :=
  (a.zip b).foldl bvLeStep true

private theorem foldl_bvLeStep_init (a b : Word) (hlen : a.length = b.length) (init : Bool) :
    (a.zip b).foldl bvLeStep init =
      decide (wordToNat a < wordToNat b ∨ (wordToNat a = wordToNat b ∧ init = true)) := by
  induction a generalizing b init with
  | nil =>
      cases b with
      | nil => cases init <;> rfl
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases b with
      | nil => simp at hlen
      | cons y ys =>
          have hlen' : xs.length = ys.length := Nat.succ.inj hlen
          simp only [List.zip_cons_cons, List.foldl_cons, ih ys hlen']
          have hstep : wordToNat (x :: xs) = (if x then 1 else 0) + 2 * wordToNat xs ∧
              wordToNat (y :: ys) = (if y then 1 else 0) + 2 * wordToNat ys := ⟨rfl, rfl⟩
          congr 1
          apply propext
          cases x <;> cases y <;> cases init <;> simp [bvLeStep, hstep] <;> omega

/-- Exact arithmetic specification of `bvLe`: on equal-length LSB-first words,
`bvLe a b = true ↔ wordToNat a ≤ wordToNat b`. -/
theorem bvLe_iff {a b : Word} (hlen : a.length = b.length) :
    bvLe a b = true ↔ wordToNat a ≤ wordToNat b := by
  unfold bvLe
  rw [foldl_bvLeStep_init a b hlen true]
  simp only [decide_eq_true_eq, and_true]
  omega

/-- LSB-first ripple-carry addition emitting `(sumBitsReversed, carryOut)` where
`sumBitsReversed.reverse ++ [carryOut]` equals `wordToNat a + wordToNat b`. -/
def bvAddRev : List (Bool × Bool) → Bool × Word → Bool × Word
  | [], st => st
  | (x, y) :: rest, (c, out) =>
      let s := Bool.xor (Bool.xor x y) c
      let c' := (x && y) || (c && (x || y))
      bvAddRev rest (c', s :: out)

/-- Midpoint `⌊(a + b) / 2⌋` on equal-length LSB-first `m`-bit words, preserving length `m`. -/
def bvMid (a b : Word) : Word :=
  let res := bvAddRev (a.zip b) (false, [])
  (res.2.reverse ++ [res.1]).tail

private theorem wordToNat_append_singleton (w : Word) (d : Bool) :
    wordToNat (w ++ [d]) = wordToNat w + 2 ^ w.length * (if d then 1 else 0) := by
  induction w with
  | nil => cases d <;> simp [wordToNat]
  | cons z zs ihz =>
      simp only [List.cons_append, wordToNat, ihz, List.length_cons, Nat.pow_succ]
      ring

private theorem bvAddRev_spec (a b : Word) (hlen : a.length = b.length) (c : Bool) (out : Word) :
    (bvAddRev (a.zip b) (c, out)).2.length = out.length + a.length ∧
    wordToNat ((bvAddRev (a.zip b) (c, out)).2.reverse ++ [(bvAddRev (a.zip b) (c, out)).1]) =
      wordToNat out.reverse + 2 ^ out.length * (wordToNat a + wordToNat b + if c then 1 else 0) := by
  induction a generalizing b c out with
  | nil =>
      cases b with
      | nil =>
          simp only [List.zip_nil_left, bvAddRev, List.length_nil, Nat.add_zero]
          refine ⟨trivial, ?_⟩
          rw [wordToNat_append_singleton, List.length_reverse]
          simp [wordToNat]
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases b with
      | nil => simp at hlen
      | cons y ys =>
          have hlen' : xs.length = ys.length := Nat.succ.inj hlen
          simp only [List.zip_cons_cons, bvAddRev]
          let s := Bool.xor (Bool.xor x y) c
          let c' := (x && y) || (c && (x || y))
          have hih := ih ys hlen' c' (s :: out)
          refine ⟨?_, ?_⟩
          · have h1 : (bvAddRev (xs.zip ys) (c', s :: out)).2.length = (s :: out).length + xs.length :=
              hih.1
            change (bvAddRev (xs.zip ys) (c', s :: out)).2.length = out.length + (xs.length + 1)
            rw [h1, List.length_cons]
            omega
          · have h2 : wordToNat ((bvAddRev (xs.zip ys) (c', s :: out)).2.reverse ++
                [(bvAddRev (xs.zip ys) (c', s :: out)).1]) =
                wordToNat (s :: out).reverse +
                  2 ^ (s :: out).length * (wordToNat xs + wordToNat ys + if c' then 1 else 0) :=
              hih.2
            have heq_rev : wordToNat (out.reverse ++ [s]) =
                wordToNat out.reverse + 2 ^ out.length * (if s then 1 else 0) := by
              simpa [List.length_reverse] using wordToNat_append_singleton out.reverse s
            have hbit : (if s then 1 else 0) + 2 * (if c' then 1 else 0) =
                (if x then 1 else 0) + (if y then 1 else 0) + (if c then 1 else 0) := by
              cases x <;> cases y <;> cases c <;> rfl
            change wordToNat ((bvAddRev (xs.zip ys) (c', s :: out)).2.reverse ++
                [(bvAddRev (xs.zip ys) (c', s :: out)).1]) = _
            rw [h2]
            simp only [List.reverse_cons, List.length_cons, heq_rev, Nat.pow_succ, wordToNat]
            have hmul1 : 2 ^ out.length * 2 * (wordToNat xs + wordToNat ys + if c' then 1 else 0) =
                2 ^ out.length * (2 * wordToNat xs + 2 * wordToNat ys + 2 * if c' then 1 else 0) := by
              ring
            have hmul2 : 2 ^ out.length * (if s then 1 else 0) +
                2 ^ out.length * (2 * wordToNat xs + 2 * wordToNat ys + 2 * if c' then 1 else 0) =
                2 ^ out.length * ((if s then 1 else 0) + 2 * (if c' then 1 else 0) +
                  2 * wordToNat xs + 2 * wordToNat ys) := by
              ring
            rw [Nat.add_assoc, hmul1, hmul2, hbit]
            ring

/-- `bvMid a b` preserves length `a.length` whenever `a.length = b.length`. -/
theorem bvMid_length {a b : Word} (hlen : a.length = b.length) :
    (bvMid a b).length = a.length := by
  have h := (bvAddRev_spec a b hlen false []).1
  simp only [List.length_nil, Nat.zero_add] at h
  simp [bvMid, List.length_tail, h]

/-- `bvMid a b` computes `⌊(wordToNat a + wordToNat b) / 2⌋` on equal-length LSB-first words. -/
theorem wordToNat_bvMid {a b : Word} (hlen : a.length = b.length) :
    wordToNat (bvMid a b) = (wordToNat a + wordToNat b) / 2 := by
  have h := (bvAddRev_spec a b hlen false []).2
  simp only [List.length_nil, List.reverse_nil, wordToNat, Nat.pow_zero, Nat.one_mul,
    Nat.zero_add, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
  dsimp only [bvMid]
  cases hw : (bvAddRev (a.zip b) (false, [])).2.reverse ++ [(bvAddRev (a.zip b) (false, [])).1] with
  | nil => simp at hw
  | cons b0 tl =>
      rw [hw] at h
      simp only [List.tail_cons]
      cases b0 <;> simp [wordToNat] at h <;> omega

/-- LSB-first successor of a word `a` (modulo `2 ^ a.length`). -/
def bvSucc : Word → Word
  | [] => []
  | false :: bs => true :: bs
  | true :: bs => false :: bvSucc bs

/-- `bvSucc a` preserves bit-length `a.length`. -/
@[simp] theorem bvSucc_length (a : Word) : (bvSucc a).length = a.length := by
  induction a with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [bvSucc, ih]

/-- When `wordToNat a + 1 < 2 ^ a.length`, `bvSucc a` computes `wordToNat a + 1` exactly. -/
theorem wordToNat_bvSucc {a : Word} (hlt : wordToNat a + 1 < 2 ^ a.length) :
    wordToNat (bvSucc a) = wordToNat a + 1 := by
  induction a with
  | nil => simp [wordToNat] at hlt
  | cons b bs ih =>
      simp only [List.length_cons, Nat.pow_succ] at hlt
      cases b with
      | false => simp [bvSucc, wordToNat]; omega
      | true =>
          have hlt' : wordToNat bs + 1 < 2 ^ bs.length := by
            simp only [wordToNat, ↓reduceIte] at hlt; omega
          simp [bvSucc, wordToNat, ih hlt']; omega

/-- Extract the maximal leading prefix of `true` bits before the first `false` bit.
On `encodeFormula f = unary n ++ encodeBody f`, this yields `List.replicate n true`. -/
def leadingTrues : Word → Word
  | [] => []
  | false :: _ => []
  | true :: xs => true :: leadingTrues xs

private theorem leadingTrues_unary_append (n : Nat) (rest : Word) :
    leadingTrues (unary n ++ rest) = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [unary, List.replicate_succ, List.cons_append, leadingTrues]
      exact congrArg (true :: ·) ih

/-- `leadingTrues (encodeFormula f) = List.replicate n true`. -/
@[simp] theorem leadingTrues_encodeFormula {n : Nat} (f : Formula n) :
    leadingTrues (encodeFormula f) = List.replicate n true :=
  leadingTrues_unary_append n (encodeBody f)

private def leadingTruesStep (b : Bool) (acc _u : Word) : Word :=
  let rem := fstWord acc
  let seen := fstWord (sndWord acc)
  let out := sndWord (sndWord acc)
  if rem.isEmpty then acc
  else if seen == [true] then pairWord rem.tail (pairWord [true] out)
  else if b then pairWord rem.tail (pairWord [false] (true :: out))
  else pairWord rem.tail (pairWord [true] out)

private theorem leadingTrues_cons_true (xs out : Word) :
    leadingTrues xs ++ true :: out = true :: (leadingTrues xs ++ out) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      cases b
      · rfl
      · simp [leadingTrues, ih]

private theorem foldl_leadingTruesStep (xs rem out : Word) (seen : Bool)
    (hlen : xs.length ≤ rem.length) (u : Word) :
    xs.foldl (fun a b => leadingTruesStep b a u) (pairWord rem (pairWord [seen] out)) =
      pairWord (rem.drop xs.length)
        (pairWord [seen || xs.any (fun b => !b)]
          (if seen then out else leadingTrues xs ++ out)) := by
  induction xs generalizing rem out seen with
  | nil =>
      cases seen <;> simp [leadingTrues]
  | cons b xs ih =>
      cases rem with
      | nil => simp at hlen
      | cons r rem' =>
          have hlen' : xs.length ≤ rem'.length := by simp at hlen; omega
          cases seen with
          | true =>
              have hstep : leadingTruesStep b (pairWord (r :: rem') (pairWord [true] out)) u =
                  pairWord rem' (pairWord [true] out) := by simp [leadingTruesStep]
              rw [List.foldl_cons, hstep, ih rem' out true hlen']
              simp [List.drop_succ_cons]
          | false =>
              cases b with
              | false =>
                  have hstep : leadingTruesStep false (pairWord (r :: rem') (pairWord [false] out)) u =
                      pairWord rem' (pairWord [true] out) := by simp [leadingTruesStep]
                  rw [List.foldl_cons, hstep, ih rem' out true hlen']
                  simp [leadingTrues, List.drop_succ_cons]
              | true =>
                  have hstep : leadingTruesStep true (pairWord (r :: rem') (pairWord [false] out)) u =
                      pairWord rem' (pairWord [false] (true :: out)) := by simp [leadingTruesStep]
                  rw [List.foldl_cons, hstep, ih rem' (true :: out) false hlen']
                  simp [leadingTrues, List.drop_succ_cons, leadingTrues_cons_true]

/-- `leadingTrues` is computable in `CorePolyTimeFn`. -/
theorem core_leadingTrues {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => leadingTrues (f x)) := by
  have hbase : CorePolyTimeFn leadingTrues := by
    have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
    have hrem := core_fst_of hacc
    have hst := core_snd_of hacc
    have hseen := core_fst_of hst
    have hout := core_snd_of hst
    have hb := core_headD_false core_fst
    have hstep : CorePolyTimeFn (fun p =>
        leadingTruesStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
      (core_iteBool (core_isNil_of hrem) hacc
        (core_iteBool (core_eq hseen (core_const [true]))
          (core_pair (core_tailW_of hrem) (core_pair (core_const [true]) hout))
          (core_iteBool (core_eq hb (core_const [true]))
            (core_pair (core_tailW_of hrem) (core_pair (core_const [false]) (core_consBit_of hout true)))
            (core_pair (core_tailW_of hrem) (core_pair (core_const [true]) hout))))).of_eq fun p => by
        dsimp only [leadingTruesStep]
        cases fstWord (fstWord (sndWord p)) with
        | nil => rfl
        | cons _ _ =>
            cases (fstWord (sndWord (fstWord (sndWord p))) == [true]) <;>
              cases (fstWord p).headD false <;> rfl
    have hloop := core_loopBits_bounded core_id
      (core_pair core_id (core_pair (core_const [false]) (core_const []))) hstep
      (fun u acc => ∃ rem seen out, acc = pairWord rem (pairWord [seen] out) ∧
        rem.length + out.length ≤ u.length)
      5 1
      (fun u => ⟨u, false, [], rfl, Nat.le_refl _⟩)
      (fun u _b acc ⟨rem, seen, out, hacc_eq, hle⟩ => by
        subst hacc_eq
        refine ⟨by rw [pairWord_length, pairWord_length, List.length_singleton, Nat.pow_one]; omega, ?_⟩
        cases rem with
        | nil => exact ⟨[], seen, out, by simp [leadingTruesStep], hle⟩
        | cons _ rs =>
            cases seen <;> cases _b
            · exact ⟨rs, true, out, by simp [leadingTruesStep], by simp only [List.length_cons] at hle ⊢; omega⟩
            · exact ⟨rs, false, true :: out, by simp [leadingTruesStep],
                by simp only [List.length_cons] at hle ⊢; omega⟩
            · exact ⟨rs, true, out, by simp [leadingTruesStep], by simp only [List.length_cons] at hle ⊢; omega⟩
            · exact ⟨rs, true, out, by simp [leadingTruesStep], by simp only [List.length_cons] at hle ⊢; omega⟩)
    exact (core_snd_of (core_snd_of hloop)).of_eq fun u => by
      simpa [sndWord_pairWord] using
        congrArg (fun z => sndWord (sndWord z)) (foldl_leadingTruesStep u u [] false (Nat.le_refl _) u)
  exact core_comp hbase hf

private def bvLeStepW (_b : Bool) (acc _u : Word) : Word :=
  let remA := fstWord acc
  let remB := fstWord (sndWord acc)
  let ok := (sndWord (sndWord acc)).headD false
  if remA.isEmpty || remB.isEmpty then acc
  else
    let a0 := remA.headD false
    let b0 := remB.headD false
    pairWord remA.tail (pairWord remB.tail [if a0 == b0 then ok else b0])

private theorem foldl_bvLeStepW (ks remA remB : Word) (ok : Bool) (u : Word)
    (hlenA : remA.length ≤ ks.length) (hlenEq : remA.length = remB.length) :
    sndWord (sndWord (ks.foldl (fun a b => bvLeStepW b a u)
      (pairWord remA (pairWord remB [ok])))) =
      [(remA.zip remB).foldl bvLeStep ok] := by
  induction ks generalizing remA remB ok with
  | nil =>
      obtain rfl : remA = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlenA)
      obtain rfl : remB = [] := List.eq_nil_of_length_eq_zero (by simpa using hlenEq.symm)
      rfl
  | cons k ks ih =>
      cases remA with
      | nil =>
          obtain rfl : remB = [] := List.eq_nil_of_length_eq_zero (by simpa using hlenEq.symm)
          have hno : bvLeStepW k (pairWord [] (pairWord [] [ok])) u =
              pairWord [] (pairWord [] [ok]) := rfl
          rw [List.foldl_cons, hno]
          exact ih [] [] ok (Nat.zero_le _) rfl
      | cons a remA' =>
          cases remB with
          | nil => simp at hlenEq
          | cons b remB' =>
              have hstep : bvLeStepW k (pairWord (a :: remA') (pairWord (b :: remB') [ok])) u =
                  pairWord remA' (pairWord remB' [bvLeStep ok (a, b)]) := by
                cases a <;> cases b <;> cases ok <;>
                  simp [bvLeStepW, bvLeStep]
              rw [List.foldl_cons, hstep, List.zip_cons_cons, List.foldl_cons]
              exact ih remA' remB' (bvLeStep ok (a, b))
                (by simp only [List.length_cons] at hlenA; omega) (Nat.succ.inj hlenEq)

/-- `bvLe` on equal-length `CorePolyTimeFn` words is computable in `CorePolyTimeFn`
(with unrestricted output when lengths differ, matching `bvLe`). -/
theorem core_bvLe {aFn bFn : Word → Word} (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn)
    (heqLen : ∀ u, (aFn u).length = (bFn u).length) :
    CorePolyTimeFn (fun u => [bvLe (aFn u) (bFn u)]) := by
  rcases ha with ⟨wa⟩
  rcases hb with ⟨wb⟩
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hremA := core_fst_of hacc
  have hremB := core_fst_of (core_snd_of hacc)
  have hok := core_headD_false (core_snd_of (core_snd_of hacc))
  have ha0 := core_headD_false hremA
  have hb0 := core_headD_false hremB
  have hstop := core_orBool (core_isNil_of hremA) (core_isNil_of hremB)
  have hstep : CorePolyTimeFn (fun p =>
      bvLeStepW ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hstop hacc
      (core_pair (core_tailW_of hremA)
        (core_pair (core_tailW_of hremB)
          (core_iteBool (core_eq ha0 hb0) hok hb0)))).of_eq fun p => by
      dsimp only [bvLeStepW]
      cases hremA : fstWord (fstWord (sndWord p)) with
      | nil => simp [hremA]
      | cons a _ =>
          cases hremB : fstWord (sndWord (fstWord (sndWord p))) with
          | nil => simp [hremA, hremB]
          | cons b _ =>
              cases a <;> cases b <;>
                cases (sndWord (sndWord (fstWord (sndWord p)))).headD false <;>
                simp [hremA, hremB]
  let D := max wa.deg wb.deg
  let C := 3 * wa.coeff + 3 * wb.coeff + 6
  have hloop := core_loopBits_bounded ⟨wa⟩
    (core_pair ⟨wa⟩ (core_pair ⟨wb⟩ (core_const [true]))) hstep
    (fun u acc => ∃ remA remB ok, acc = pairWord remA (pairWord remB [ok]) ∧
      remA.length ≤ (aFn u).length ∧ remB.length ≤ (bFn u).length)
    C D
    (fun u => ⟨aFn u, bFn u, true, rfl, Nat.le_refl _, Nat.le_refl _⟩)
    (fun u _ acc ⟨remA, remB, ok, hacc_eq, hleA, hleB⟩ => by
      subst hacc_eq
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have ha_le : (aFn u).length ≤ wa.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (wa.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
      have hb_le : (bFn u).length ≤ wb.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (wb.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn
      refine ⟨by
        rw [pairWord_length, pairWord_length, List.length_singleton]
        dsimp only [C]; rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; omega, ?_⟩
      cases remA with
      | nil => exact ⟨[], remB, ok, by simp [bvLeStepW], hleA, hleB⟩
      | cons a rsA =>
          cases remB with
          | nil => exact ⟨a :: rsA, [], ok, by simp [bvLeStepW], hleA, hleB⟩
          | cons b rsB =>
              exact ⟨rsA, rsB, if a == b then ok else b, by simp [bvLeStepW],
                by simp only [List.length_cons] at hleA; omega,
                by simp only [List.length_cons] at hleB; omega⟩)
  exact (core_snd_of (core_snd_of hloop)).of_eq fun u => by
    simpa [bvLe] using foldl_bvLeStepW (aFn u) (aFn u) (bFn u) true u (Nat.le_refl _) (heqLen u)

private def bvMidStepW (_b : Bool) (acc _u : Word) : Word :=
  let remA := fstWord acc
  let remB := fstWord (sndWord acc)
  let c := (fstWord (sndWord (sndWord acc))).headD false
  let out := sndWord (sndWord (sndWord acc))
  if remA.isEmpty || remB.isEmpty then acc
  else
    let x := remA.headD false
    let y := remB.headD false
    let s := Bool.xor (Bool.xor x y) c
    let c' := (x && y) || (c && (x || y))
    pairWord remA.tail (pairWord remB.tail (pairWord [c'] (s :: out)))

private theorem foldl_bvMidStepW (ks remA remB out : Word) (c : Bool) (u : Word)
    (hlenA : remA.length ≤ ks.length) (hlenEq : remA.length = remB.length) :
    let fin := ks.foldl (fun a b => bvMidStepW b a u)
      (pairWord remA (pairWord remB (pairWord [c] out)))
    sndWord (sndWord fin) =
      pairWord [(bvAddRev (remA.zip remB) (c, out)).1] (bvAddRev (remA.zip remB) (c, out)).2 := by
  induction ks generalizing remA remB out c with
  | nil =>
      obtain rfl : remA = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlenA)
      obtain rfl : remB = [] := List.eq_nil_of_length_eq_zero (by simpa using hlenEq.symm)
      simp [bvAddRev]
  | cons k ks ih =>
      cases remA with
      | nil =>
          obtain rfl : remB = [] := List.eq_nil_of_length_eq_zero (by simpa using hlenEq.symm)
          have hno : bvMidStepW k (pairWord [] (pairWord [] (pairWord [c] out))) u =
              pairWord [] (pairWord [] (pairWord [c] out)) := rfl
          rw [List.foldl_cons, hno]
          exact ih [] [] out c (Nat.zero_le _) rfl
      | cons x xs =>
          cases remB with
          | nil => simp at hlenEq
          | cons y ys =>
              have hstep : bvMidStepW k (pairWord (x :: xs) (pairWord (y :: ys) (pairWord [c] out))) u =
                  pairWord xs (pairWord ys (pairWord [(x && y) || (c && (x || y))]
                    (Bool.xor (Bool.xor x y) c :: out))) := by
                cases x <;> cases y <;> cases c <;> simp [bvMidStepW]
              rw [List.foldl_cons, hstep, List.zip_cons_cons, bvAddRev]
              exact ih xs ys _ _ (by simp only [List.length_cons] at hlenA; omega) (Nat.succ.inj hlenEq)

/-- `bvMid` on equal-length `CorePolyTimeFn` words is computable in `CorePolyTimeFn`. -/
theorem core_bvMid {aFn bFn : Word → Word} (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn)
    (heqLen : ∀ u, (aFn u).length = (bFn u).length) :
    CorePolyTimeFn (fun u => bvMid (aFn u) (bFn u)) := by
  rcases ha with ⟨wa⟩
  rcases hb with ⟨wb⟩
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hremA := core_fst_of hacc
  have hremB := core_fst_of (core_snd_of hacc)
  have hcarry := core_headD_false (core_fst_of (core_snd_of (core_snd_of hacc)))
  have hout := core_snd_of (core_snd_of (core_snd_of hacc))
  have hx := core_headD_false hremA
  have hy := core_headD_false hremB
  have hstop := core_orBool (core_isNil_of hremA) (core_isNil_of hremB)
  have hxor1 : CorePolyTimeFn (fun p =>
      [Bool.xor ((fstWord (fstWord (sndWord p))).headD false)
        ((fstWord (sndWord (fstWord (sndWord p)))).headD false)]) :=
    (core_iteBool hx (core_notBool hy) hy).of_eq fun p => by
      cases (fstWord (fstWord (sndWord p))).headD false <;>
        cases (fstWord (sndWord (fstWord (sndWord p)))).headD false <;> rfl
  have hs : CorePolyTimeFn (fun p =>
      [Bool.xor (Bool.xor ((fstWord (fstWord (sndWord p))).headD false)
          ((fstWord (sndWord (fstWord (sndWord p)))).headD false))
        ((fstWord (sndWord (sndWord (fstWord (sndWord p))))).headD false)]) :=
    (core_iteBool hxor1 (core_notBool hcarry) hcarry).of_eq fun p => by
      cases (fstWord (fstWord (sndWord p))).headD false <;>
        cases (fstWord (sndWord (fstWord (sndWord p)))).headD false <;>
        cases (fstWord (sndWord (sndWord (fstWord (sndWord p))))).headD false <;> rfl
  have hc' := core_orBool (core_andBool hx hy) (core_andBool hcarry (core_orBool hx hy))
  have hstep : CorePolyTimeFn (fun p =>
      bvMidStepW ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hstop hacc
      (core_pair (core_tailW_of hremA)
        (core_pair (core_tailW_of hremB)
          (core_pair hc'
            (core_iteBool hs (core_consBit_of hout true) (core_consBit_of hout false)))))).of_eq
      fun p => by
        dsimp only [bvMidStepW]
        cases hremA : fstWord (fstWord (sndWord p)) with
        | nil => simp [hremA]
        | cons x _ =>
            cases hremB : fstWord (sndWord (fstWord (sndWord p))) with
            | nil => simp [hremA, hremB]
            | cons y _ =>
                cases (fstWord (sndWord (sndWord (fstWord (sndWord p))))).headD false <;>
                  cases x <;> cases y <;> simp [hremA, hremB]
  let D := max wa.deg wb.deg
  let C := 3 * wa.coeff + 3 * wb.coeff + 10
  have hloop := core_loopBits_bounded ⟨wa⟩
    (core_pair ⟨wa⟩ (core_pair ⟨wb⟩ (core_pair (core_const [false]) (core_const [])))) hstep
    (fun u acc => ∃ remA remB c out, acc = pairWord remA (pairWord remB (pairWord [c] out)) ∧
      remA.length + out.length ≤ (aFn u).length ∧ remB.length ≤ (bFn u).length)
    C D
    (fun u => ⟨aFn u, bFn u, false, [], rfl, Nat.le_refl _, Nat.le_refl _⟩)
    (fun u _ acc ⟨remA, remB, c, out, hacc_eq, hleA, hleB⟩ => by
      subst hacc_eq
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have ha_le : (aFn u).length ≤ wa.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (wa.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
      have hb_le : (bFn u).length ≤ wb.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (wb.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn
      refine ⟨by
        rw [pairWord_length, pairWord_length, pairWord_length, List.length_singleton]
        dsimp only [C]; rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; omega, ?_⟩
      cases remA with
      | nil => exact ⟨[], remB, c, out, by simp [bvMidStepW], hleA, hleB⟩
      | cons x xs =>
          cases remB with
          | nil => exact ⟨x :: xs, [], c, out, by simp [bvMidStepW], hleA, hleB⟩
          | cons y ys =>
              refine ⟨xs, ys, (x && y) || (c && (x || y)), Bool.xor (Bool.xor x y) c :: out,
                ?_, by simp only [List.length_cons] at hleA ⊢; omega,
                by simp only [List.length_cons] at hleB; omega⟩
              cases x <;> cases y <;> cases c <;> simp [bvMidStepW])
  have hfin := core_snd_of (core_snd_of hloop)
  have hrev := core_comp PNP.SecondOrderBoundedArith.core_rev (core_snd_of hfin)
  have hcar := core_fst_of hfin
  exact (core_tailW_of (core_append hrev hcar)).of_eq fun u => by
    have hf := foldl_bvMidStepW (aFn u) (aFn u) (bFn u) [] false u (Nat.le_refl _) (heqLen u)
    dsimp only at hf
    simp only [bvMid]
    rw [hf, fstWord_pairWord, sndWord_pairWord]

private def bvSuccStepW (_b : Bool) (acc _u : Word) : Word :=
  let rem := fstWord acc
  let c := (fstWord (sndWord acc)).headD false
  let out := sndWord (sndWord acc)
  if rem.isEmpty then acc
  else
    let x := rem.headD false
    pairWord rem.tail (pairWord [c && x] (Bool.xor x c :: out))

private theorem foldl_bvSuccStepW (ks rem out : Word) (c : Bool) (u : Word)
    (hlen : rem.length ≤ ks.length) :
    sndWord (sndWord (ks.foldl (fun a b => bvSuccStepW b a u)
      (pairWord rem (pairWord [c] out)))) =
      (if c then bvSucc rem else rem).reverse ++ out := by
  induction ks generalizing rem out c with
  | nil =>
      obtain rfl : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      cases c <;> simp [bvSucc]
  | cons k ks ih =>
      cases rem with
      | nil =>
          have hno : bvSuccStepW k (pairWord [] (pairWord [c] out)) u =
              pairWord [] (pairWord [c] out) := rfl
          rw [List.foldl_cons, hno]
          exact ih [] out c (Nat.zero_le _)
      | cons x xs =>
          have hstep : bvSuccStepW k (pairWord (x :: xs) (pairWord [c] out)) u =
              pairWord xs (pairWord [c && x] (Bool.xor x c :: out)) := by
            cases x <;> cases c <;> simp [bvSuccStepW]
          rw [List.foldl_cons, hstep, ih xs (Bool.xor x c :: out) (c && x)
            (by simp only [List.length_cons] at hlen; omega)]
          cases c <;> cases x <;> simp [bvSucc, List.append_assoc]

/-- `bvSucc` on a `CorePolyTimeFn` word is computable in `CorePolyTimeFn`. -/
theorem core_bvSucc {aFn : Word → Word} (ha : CorePolyTimeFn aFn) :
    CorePolyTimeFn (fun u => bvSucc (aFn u)) := by
  rcases ha with ⟨wa⟩
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hc := core_headD_false (core_fst_of (core_snd_of hacc))
  have hout := core_snd_of (core_snd_of hacc)
  have hx := core_headD_false hrem
  have hs : CorePolyTimeFn (fun p =>
      [Bool.xor ((fstWord (fstWord (sndWord p))).headD false)
        ((fstWord (sndWord (fstWord (sndWord p)))).headD false)]) :=
    (core_iteBool hx (core_notBool hc) hc).of_eq fun p => by
      cases (fstWord (fstWord (sndWord p))).headD false <;>
        cases (fstWord (sndWord (fstWord (sndWord p)))).headD false <;> rfl
  have hc' := core_andBool hc hx
  have hstep : CorePolyTimeFn (fun p =>
      bvSuccStepW ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_pair hc'
          (core_iteBool hs (core_consBit_of hout true) (core_consBit_of hout false))))).of_eq
      fun p => by
        dsimp only [bvSuccStepW]
        cases hrem : fstWord (fstWord (sndWord p)) with
        | nil => simp [hrem]
        | cons x _ =>
            cases (fstWord (sndWord (fstWord (sndWord p)))).headD false <;>
              cases x <;> simp [hrem]
  have hloop := core_loopBits_bounded ⟨wa⟩
    (core_pair ⟨wa⟩ (core_pair (core_const [true]) (core_const []))) hstep
    (fun u acc => ∃ rem c out, acc = pairWord rem (pairWord [c] out) ∧
      rem.length + out.length ≤ (aFn u).length)
    (3 * wa.coeff + 5) wa.deg
    (fun u => ⟨aFn u, true, [], rfl, Nat.le_refl _⟩)
    (fun u _ acc ⟨rem, c, out, hacc_eq, hle⟩ => by
      subst hacc_eq
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have ha_le := wa.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wa.deg := Nat.pow_pos hn
      refine ⟨by
        rw [pairWord_length, pairWord_length, List.length_singleton]
        rw [Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], c, out, by simp [bvSuccStepW], hle⟩
      | cons x rs =>
          refine ⟨rs, c && x, Bool.xor x c :: out, ?_,
            by simp only [List.length_cons] at hle ⊢; omega⟩
          cases x <;> cases c <;> simp [bvSuccStepW])
  exact (core_comp PNP.SecondOrderBoundedArith.core_rev (core_snd_of (core_snd_of hloop))).of_eq
    fun u => by
      have hf := foldl_bvSuccStepW (aFn u) (aFn u) [] true u (Nat.le_refl _)
      rw [hf]
      simp [bvSucc]

/-! ## Section 4: Ogiwara–Watanabe Left Set (`leftSatWord`) and Its Properties -/

/-- Decidable Left-Set relation on `(x, w)`: holds iff `x` decodes to a formula of arity `m`,
`w` has exact length `m`, and there exists an assignment `w'` of length `m` with
`wordToNat w ≤ wordToNat w'` on which `evalFormulaWord x w' = [true]`. -/
def leftSatWord (z : Word) : Bool :=
  if isPairWord z then
    let x := fstWord z
    let w := sndWord z
    let m := (leadingTrues x).length
    (decodeFormula x).isSome && (w.length == m) &&
      (wordsOfLen m).any fun w' => bvLe w w' && (evalFormulaWord x w' == [true])
  else false

/-- Exact characterization of `leftSatWord` on valid formula pairs `pairWord (encodeFormula f) w`. -/
theorem leftSatWord_encodeFormula_iff {m : Nat} (f : Formula m) (w : Word) :
    leftSatWord (pairWord (encodeFormula f) w) = true ↔
      w.length = m ∧ ∃ w' : Word, w'.length = m ∧ wordToNat w ≤ wordToNat w' ∧
        f.eval (fun i => (wordToNat w').testBit i.val) = true := by
  simp only [leftSatWord, isPairWord_pairWord, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
    leadingTrues_encodeFormula, List.length_replicate, SATCertificate.decodeFormula_encodeFormula,
    Option.isSome_some, Bool.true_and, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
    mem_wordsOfLen_iff]
  constructor
  · rintro ⟨hwlen, w', hw'len, hle, hev⟩
    refine ⟨hwlen, w', hw'len, (bvLe_iff (hwlen.trans hw'len.symm)).mp hle, ?_⟩
    rw [evalFormulaWord_encodeFormula f w' (fun i => (wordToNat w').testBit i.val)
      (fun i => (wordToNat_testBit w' i.val).symm)] at hev
    exact (List.cons.inj hev).1
  · rintro ⟨hwlen, w', hw'len, hle, hev⟩
    refine ⟨hwlen, w', hw'len, (bvLe_iff (hwlen.trans hw'len.symm)).mpr hle, ?_⟩
    rw [evalFormulaWord_encodeFormula f w' (fun i => (wordToNat w').testBit i.val)
      (fun i => (wordToNat_testBit w' i.val).symm), hev]

/-- On malformed pairs or wrong-length assignments, `leftSatWord` returns `false`. -/
theorem leftSatWord_malformed_formula {x w : Word} (h : decodeFormula x = none) :
    leftSatWord (pairWord x w) = false := by
  simp [leftSatWord, isPairWord_pairWord, h]

/-- **Downward Closure (Prefix-Interval Monotonicity):** for fixed `x` and equal-length
assignments `u, v`, `wordToNat u ≤ wordToNat v` and `(x, v) ∈ Left(SAT)` imply `(x, u) ∈ Left(SAT)`. -/
theorem leftSatWord_antitone (x : Word) {u v : Word} (hlen : u.length = v.length)
    (hle : wordToNat u ≤ wordToNat v) (hv : leftSatWord (pairWord x v) = true) :
    leftSatWord (pairWord x u) = true := by
  simp only [leftSatWord, isPairWord_pairWord, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
    Bool.and_eq_true, beq_iff_eq, List.any_eq_true, mem_wordsOfLen_iff] at hv ⊢
  rcases hv with ⟨⟨hdec, hvlen⟩, w', hw'len, hv_le, hev⟩
  have hle_u : bvLe u w' = true :=
    (bvLe_iff (by omega)).mpr (Nat.le_trans hle ((bvLe_iff (by omega)).mp hv_le))
  exact ⟨⟨hdec, by omega⟩, w', hw'len, hle_u, hev⟩

private theorem wordToNat_replicate_false (m : Nat) :
    wordToNat (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, wordToNat, ih]

/-- Evaluating `leftSatWord` at the minimum assignment `0^m` decides `satWord` on every
well-formed encoded formula `encodeFormula f`. -/
theorem leftSatWord_zero_iff_satWord {m : Nat} (f : Formula m) :
    leftSatWord (pairWord (encodeFormula f) (List.replicate m false)) = satWord (encodeFormula f) := by
  apply Bool.eq_iff_iff.mpr
  rw [leftSatWord_encodeFormula_iff, SATCertificate.satWord_encodeFormula_iff]
  simp only [List.length_replicate, true_and]
  constructor
  · rintro ⟨w', _, _, hev⟩
    exact ⟨_, hev⟩
  · rintro ⟨α, hα⟩
    let w' : Word := (List.range m).map fun j => if hj : j < m then α ⟨j, hj⟩ else false
    have hw'_len : w'.length = m := by simp [w']
    have hα' : (fun i : Fin m => (wordToNat w').testBit i.val) = α := by
      funext ⟨i, hi⟩
      rw [wordToNat_testBit]
      simp [w', List.getD_eq_getElem?_getD, hi]
    exact ⟨w', hw'_len, by rw [wordToNat_replicate_false]; exact Nat.zero_le _, by simpa only [hα'] using hα⟩

/-- **Left-Set `NP` Membership (`leftSatWord ∈ InBM_NP`):** verifying an assignment `w'`
witnessing `(x, w) ∈ Left(SAT)` runs in deterministic clocked polynomial time. -/
theorem inBM_NP_leftSatWord : UniversalMachineNKt.InBM_NP leftSatWord := by
  let V : Word → Bool := fun pkt =>
    let z := fstWord pkt
    let w' := sndWord pkt
    let x := fstWord z
    let w := sndWord z
    isPairWord z &&
      (decodeFormula x).isSome &&
      (w.length == (leadingTrues x).length) &&
      (w'.length == w.length) &&
      (if w'.length == w.length then bvLe w w' else false) &&
      (evalFormulaWord x w' == [true])
  have hV_core : CorePolyTimeFn (fun pkt => [V pkt]) := by
    have hz : CorePolyTimeFn (fun pkt : Word => fstWord pkt) := core_fst
    have hw' : CorePolyTimeFn (fun pkt : Word => sndWord pkt) := core_snd
    have hx := core_fst_of hz
    have hw := core_snd_of hz
    have hp1 := core_comp (core_isPairWord core_id) hz
    have hp2 := core_comp ((inBM_P_iff_corePolyTimeFn _).mp inBM_P_decodeFormula_isSome) hx
    have hp3 := core_lenEq hw (core_leadingTrues hx)
    have hp4 := core_lenEq hw' hw
    let wPadFn : Word → Word := fun pkt =>
      if (sndWord pkt).length == (sndWord (fstWord pkt)).length then sndWord pkt else sndWord (fstWord pkt)
    have hwPad : CorePolyTimeFn wPadFn := core_iteBool hp4 hw' hw
    have hp5 := core_bvLe hw hwPad fun pkt => by
      dsimp only [wPadFn]
      by_cases heq : (sndWord pkt).length = (sndWord (fstWord pkt)).length
      · simp [heq]
      · simp [heq]
    have hp6 := core_eq (core_evalFormulaWord hx hw') (core_const [true])
    exact (core_andBool (core_andBool (core_andBool (core_andBool (core_andBool hp1 hp2) hp3) hp4) hp5) hp6).of_eq
      fun pkt => by
        dsimp only [V, wPadFn]
        have hbeq : ∀ a b : Nat, (a == b) = decide (a = b) := fun a b => by
          by_cases h : a = b <;> simp [h]
        simp only [hbeq]
        by_cases heq : (sndWord pkt).length = (sndWord (fstWord pkt)).length
        · simp [heq, Bool.and_assoc]
        · simp [heq, Bool.and_assoc]
  have hV : SecondOrderBoundedArith.InBM_P V := (inBM_P_iff_corePolyTimeFn V).mpr hV_core
  have hSig : InBM_SigmaP 1 leftSatWord := by
    refine ⟨fun _ => 1, V, hV, fun z => ?_⟩
    constructor
    · intro hz
      cases hp : isPairWord z with
      | false => simp [leftSatWord, hp] at hz
      | true =>
          simp only [leftSatWord, hp, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
            List.any_eq_true, mem_wordsOfLen_iff] at hz
          rcases hz with ⟨⟨hdec, hwlen⟩, w', hw'len, hle, hev⟩
          have hw'_bd : w'.length ≤ (z.length + 2) ^ 1 := by
            have := sndWord_length_le z
            simp only [Nat.pow_one]
            omega
          refine ⟨w', hw'_bd, ?_⟩
          change V (pairWord z w') = true
          simp [V, hp, hdec, hwlen, hw'len, hle, hev]
    · rintro ⟨w', _, hVw'⟩
      change V (pairWord z w') = true at hVw'
      simp only [V, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, beq_iff_eq] at hVw'
      rcases hVw' with ⟨⟨⟨⟨⟨hp, hdec⟩, hwlen⟩, hw'len⟩, hle⟩, hev⟩
      simp only [hw'len, ↓reduceIte] at hle
      simp only [leftSatWord, hp, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
        List.any_eq_true, mem_wordsOfLen_iff]
      exact ⟨⟨hdec, hwlen⟩, w', by omega, hle, hev⟩
  exact (UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP leftSatWord).mpr
    ((inBM_SigmaP1_iff_inNP leftSatWord).mp hSig)

/-- Cook–Levin many-one reduction from `leftSatWord` to `SATCertificate.satWord`. -/
theorem leftSatWord_manyOneReduces_satWord :
    ManyOneReduces leftSatWord SATCertificate.satWord := by
  obtain ⟨f, hf, hspec⟩ := inBM_NP_cookLevin_reduction inBM_NP_leftSatWord
  exact ⟨⟨f, hf, hspec⟩⟩

/-- **Left-Set Reduction Transfer:** if `satWord ≤^p_{k-tt} S`, then `leftSatWord ≤^p_{k-tt} S`. -/
theorem leftSatWord_bttReduces_of_satWord {k : Nat} {S : Word → Bool}
    (hred : BTTReduces k SATCertificate.satWord S) :
    BTTReduces k leftSatWord S :=
  manyOne_comp_ktt leftSatWord_manyOneReduces_satWord hred

end PNP.OgiwaraWatanabeLeftSetCore
