/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Fortune (1979) Sparse `coNP`-Hardness: Sparsity, `SAT` Self-Reduction Trees, and Label Pruning

This module establishes the combinatorial and semantic core for Steven Fortune's theorem,
*"A Note on Sparse Complete Sets"*, *SIAM Journal on Computing* **8**(3):431–433 (1979),
`doi:10.1137/0208034`:

1. **Polynomial Bounds, Sparse, Co-Sparse, and Tally Languages:**
   Defines binary words (`Word := List Bool`), monotone polynomial bounds (`PolyBound`),
   enumerations `wordsOfLen` / `wordsUpTo`, language complements (`langCompl`),
   census functions (`census`), `IsSparse`, `IsPolySparse`, `IsCoSparse`, `IsPolyCoSparse`,
   and `IsTally`, together with choice-free list-pigeonhole census bounds (`census_nodup_le`,
   `sparse_pigeonhole_exists_false`) and the linear sparsity of tally languages
   (`isTally_isSparse`, `isTally_isPolySparse`).
2. **Boolean CNF Formulas, Restriction, and Canonical Self-Delimiting Encoding:**
   Formalizes `Literal`, `Clause`, `CNFFormula`, `WellFormedCNF`, `evalCNF`, `IsSat`, `IsUnsat`,
   variable-0 restriction `restrictVar0` (preserving `WellFormedCNF` and never increasing
   encoding length), path restriction `restrictPath`, decidable satisfiability `isSatDec`,
   and prefix-free encoding/decoding `encCNF` / `decCNF` inducing `satWordCNF` and
   `unsatWordCNF`.
3. **Downward Self-Reducibility Tree of `SAT` (`SATTree`, `satTree`):**
   Constructs the depth-`n` binary self-reduction tree of partial variable assignments,
   proving `sat_or_split`, `unsat_and_split`, `satTree_frontierAt_eq`,
   `satTree_sat_iff_exists_frontier_sat`, and `satTree_unsat_iff_all_frontier_unsat`.
4. **Polynomial-Time Many-One Reductions (`PolyManyOneRed`, `UnsatManyOneRed`, `SatManyOneRed`):**
   Proves reflexivity, transitivity, complement duality (`UNSAT ≤_m^p S ↔ SAT ≤_m^p Sᶜ`),
   and lifting from word-level reductions of `unsatWordCNF` to formula-level reductions.
5. **Collision-Labeled Frontier Tracking & Duplicate-Label Pruning (`fortune79_duplicate_label_pruning`):**
   Defines oracle-free label deduplication `dedupByLabel` and proves that collapsing two
   active subformulas with identical reduction image `f(ψ₁) = f(ψ₂)` preserves frontier
   satisfiability *exactly* without ever querying membership in `S`.
-/

set_option autoImplicit false

namespace PNP.Fortune79

/-! ## Section 1: Binary Words, Polynomial Bounds, and Finite Enumerations -/

/-- A binary string over `{0, 1}`, represented as `List Bool`. -/
abbrev Word := List Bool

/-- A concrete polynomial upper bound `n ↦ coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  -- Leading multiplicative constant.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluates a `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg

/-- `PolyBound.eval` is monotone in its argument `n`. -/
theorem PolyBound.eval_mono (p : PolyBound) {m n : Nat} (h : m ≤ n) :
    p.eval m ≤ p.eval n := by
  unfold PolyBound.eval
  exact Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) p.deg)

/-- A constant polynomial bound `n ↦ c`. -/
def PolyBound.const (c : Nat) : PolyBound :=
  ⟨c, 0⟩

/-- Evaluating a constant polynomial bound yields `c`. -/
theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.const, PolyBound.eval]

/-- The linear polynomial bound `n ↦ n + 1`. -/
def PolyBound.linear : PolyBound :=
  ⟨1, 1⟩

/-- Evaluating `PolyBound.linear` at `n` yields `n + 1`. -/
theorem PolyBound.eval_linear (n : Nat) : PolyBound.linear.eval n = n + 1 := by
  simp [PolyBound.linear, PolyBound.eval]

/-- Sum bound dominating `p.eval n + q.eval n`. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- `PolyBound.add` dominates the pointwise sum of two polynomial bounds. -/
theorem PolyBound.eval_add_ge (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.add PolyBound.eval
  have h1 : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left p.deg q.deg)
  have h2 : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right p.deg q.deg)
  calc
    p.coeff * (n + 1) ^ p.deg + q.coeff * (n + 1) ^ q.deg
        ≤ p.coeff * (n + 1) ^ max p.deg q.deg + q.coeff * (n + 1) ^ max p.deg q.deg :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (p.coeff + q.coeff) * (n + 1) ^ max p.deg q.deg := by
          rw [Nat.add_mul]

/-- Product bound matching `p.eval n * q.eval n`. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * q.coeff, p.deg + q.deg⟩

/-- `PolyBound.mul` equals the pointwise product of two polynomial bounds. -/
theorem PolyBound.eval_mul (p q : PolyBound) (n : Nat) :
    (p.mul q).eval n = p.eval n * q.eval n := by
  unfold PolyBound.mul PolyBound.eval
  dsimp only
  rw [Nat.pow_add]
  ac_rfl

/-- Composition bound dominating `p.eval (q.eval n)`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, p.deg * q.deg⟩

/-- `PolyBound.comp` dominates `p.eval (q.eval n)` for every `n`. -/
theorem PolyBound.eval_comp_ge (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.comp PolyBound.eval
  have hbase : q.coeff * (n + 1) ^ q.deg + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    have hpow : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow q.deg (n + 1) (Nat.succ_pos n)
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left hpow _
  have hpow : (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg ≤
      ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
    Nat.pow_le_pow_left hbase p.deg
  calc
    p.coeff * (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg
        ≤ p.coeff * ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
          Nat.mul_le_mul_left p.coeff hpow
    _ = p.coeff * ((q.coeff + 1) ^ p.deg * ((n + 1) ^ q.deg) ^ p.deg) := by
          rw [Nat.mul_pow]
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (p.deg * q.deg) := by
          rw [← Nat.pow_mul, Nat.mul_comm q.deg p.deg, Nat.mul_assoc]

/-- Enumerates all binary words of exact length `k`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | k + 1 =>
      (wordsOfLen k).map (false :: ·) ++ (wordsOfLen k).map (true :: ·)

/-- Membership in `wordsOfLen k` holds iff the word has exact length `k`. -/
theorem mem_wordsOfLen_iff : ∀ (k : Nat) (w : Word), w ∈ wordsOfLen k ↔ w.length = k
  | 0, [] => by simp [wordsOfLen]
  | 0, _ :: _ => by simp [wordsOfLen]
  | k + 1, [] => by simp [wordsOfLen]
  | k + 1, b :: ws => by
      cases b <;> simp [wordsOfLen, mem_wordsOfLen_iff k]

/-- `wordsOfLen k` has length `2 ^ k`. -/
theorem wordsOfLen_length : ∀ k : Nat, (wordsOfLen k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
      simp [wordsOfLen, wordsOfLen_length k, Nat.pow_succ, Nat.mul_two]

/-- `wordsOfLen k` contains no duplicate words. -/
theorem wordsOfLen_nodup : ∀ k : Nat, (wordsOfLen k).Nodup
  | 0 => by simp [wordsOfLen]
  | k + 1 => by
      have ih := wordsOfLen_nodup k
      simp only [wordsOfLen, List.nodup_append]
      refine ⟨ih.map (false :: ·) (fun _ _ h heq => h (List.cons.inj heq).2),
        ih.map (true :: ·) (fun _ _ h heq => h (List.cons.inj heq).2), ?_⟩
      intro u hu v hv heq
      rw [List.mem_map] at hu hv
      rcases hu with ⟨u', _, rfl⟩
      rcases hv with ⟨v', _, rfl⟩
      cases heq

/-- Enumerates all binary words of length at most `n`. -/
def wordsUpTo : Nat → List Word
  | 0 => wordsOfLen 0
  | n + 1 => wordsUpTo n ++ wordsOfLen (n + 1)

/-- Membership in `wordsUpTo n` holds iff the word has length at most `n`. -/
theorem mem_wordsUpTo_iff : ∀ (n : Nat) (w : Word), w ∈ wordsUpTo n ↔ w.length ≤ n
  | 0, w => by
      simp [wordsUpTo, mem_wordsOfLen_iff]
  | n + 1, w => by
      simp only [wordsUpTo, List.mem_append, mem_wordsUpTo_iff n, mem_wordsOfLen_iff (n + 1)]
      omega

/-- `wordsUpTo n` contains no duplicate words. -/
theorem wordsUpTo_nodup : ∀ n : Nat, (wordsUpTo n).Nodup
  | 0 => wordsOfLen_nodup 0
  | n + 1 => by
      simp only [wordsUpTo, List.nodup_append]
      refine ⟨wordsUpTo_nodup n, wordsOfLen_nodup (n + 1), ?_⟩
      intro u hu v hv heq
      subst heq
      have h1 := (mem_wordsUpTo_iff n u).mp hu
      have h2 := (mem_wordsOfLen_iff (n + 1) u).mp hv
      omega

/-- Choice-free list pigeonhole: if `xs` has no duplicates and `ys.length < xs.length`,
then some element of `xs` does not appear in `ys`. -/
theorem exists_not_mem_of_nodup_length_lt {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → ys.length < xs.length → ∃ x ∈ xs, x ∉ ys
  | [], _, _, hlt => by simp at hlt
  | x :: xs, ys, hnodup, hlt => by
      rw [List.nodup_cons] at hnodup
      by_cases hx : x ∈ ys
      · have hfilt_lt : (ys.filter (· != x)).length < xs.length := by
          have hmem_len : (ys.filter (· != x)).length + 1 ≤ ys.length := by
            clear hnodup hlt
            induction ys with
            | nil => cases hx
            | cons y ys ih =>
                simp only [List.filter_cons, List.length_cons]
                by_cases hyx : y = x
                · subst hyx
                  simp only [bne_self_eq_false]
                  exact Nat.succ_le_succ (List.length_filter_le _ _)
                · have hne : (y != x) = true := bne_iff_ne.mpr hyx
                  simp only [hne]
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact absurd rfl hyx
                  · exact Nat.succ_le_succ (ih hx')
          simp only [List.length_cons] at hlt
          omega
        obtain ⟨z, hz_xs, hz_not⟩ :=
          exists_not_mem_of_nodup_length_lt hnodup.2 hfilt_lt
        refine ⟨z, List.mem_cons_of_mem x hz_xs, ?_⟩
        intro hz_ys
        have hzx : z ≠ x := fun h => hnodup.1 (h ▸ hz_xs)
        exact hz_not (List.mem_filter.mpr ⟨hz_ys, bne_iff_ne.mpr hzx⟩)
      · exact ⟨x, List.mem_cons_self, hx⟩

/-- Choice-free subset cardinality bound for duplicate-free lists. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (hnodup : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  refine Nat.le_of_not_lt fun hgt => ?_
  obtain ⟨x, hx_xs, hx_not⟩ := exists_not_mem_of_nodup_length_lt hnodup hgt
  exact hx_not (hsub x hx_xs)

/-! ## Section 2: Sparse, Co-Sparse, and Tally Languages -/

/-- Pointwise Boolean complement of a binary language `L`. -/
def langCompl (L : Word → Bool) : Word → Bool :=
  fun w => !L w

/-- Complement is involutive. -/
theorem langCompl_involutive (L : Word → Bool) : langCompl (langCompl L) = L := by
  funext w
  simp [langCompl]

/-- Exact census of language `L` up to length `n`: `|{x ∈ L | |x| ≤ n}|`. -/
def census (L : Word → Bool) (n : Nat) : Nat :=
  ((wordsUpTo n).filter L).length

/-- A language `L` is `p`-sparse if its census up to length `n` is bounded by `p n`. -/
def IsSparse (L : Word → Bool) (p : Nat → Nat) : Prop :=
  ∀ n : Nat, census L n ≤ p n

/-- A language `L` is polynomially sparse if it is `p.eval`-sparse for some `PolyBound` `p`. -/
def IsPolySparse (L : Word → Bool) : Prop :=
  ∃ p : PolyBound, IsSparse L p.eval

/-- A language `L` is `p`-co-sparse if its complement `langCompl L` is `p`-sparse. -/
def IsCoSparse (L : Word → Bool) (p : Nat → Nat) : Prop :=
  IsSparse (langCompl L) p

/-- A language `L` is polynomially co-sparse if its complement is polynomially sparse. -/
def IsPolyCoSparse (L : Word → Bool) : Prop :=
  IsPolySparse (langCompl L)

/-- Characterization `IsCoSparse L p ↔ IsSparse (langCompl L) p`. -/
theorem isCoSparse_iff (L : Word → Bool) (p : Nat → Nat) :
    IsCoSparse L p ↔ IsSparse (langCompl L) p :=
  Iff.rfl

/-- Dual characterization `IsSparse L p ↔ IsCoSparse (langCompl L) p`. -/
theorem isSparse_iff_isCoSparse_compl (L : Word → Bool) (p : Nat → Nat) :
    IsSparse L p ↔ IsCoSparse (langCompl L) p := by
  unfold IsCoSparse
  rw [langCompl_involutive]

/-- A language `T` is tally (`T ⊆ 1*`) if every accepted word consists exclusively of `true`. -/
def IsTally (T : Word → Bool) : Prop :=
  ∀ w : Word, T w = true → ∀ b ∈ w, b = true

/-- Sparsity is monotone in the density bound `p`. -/
theorem isSparse_mono {L : Word → Bool} {p q : Nat → Nat}
    (hS : IsSparse L p) (hle : ∀ n, p n ≤ q n) : IsSparse L q :=
  fun n => Nat.le_trans (hS n) (hle n)

/-- Any duplicate-free list of words in a `p`-sparse language `L` of length at most `n`
has length at most `p n`. -/
theorem census_nodup_le {L : Word → Bool} {p : Nat → Nat} {n : Nat}
    (hS : IsSparse L p) {qs : List Word} (hnodup : qs.Nodup)
    (hmem : ∀ q ∈ qs, q.length ≤ n ∧ L q = true) :
    qs.length ≤ p n := by
  have hle : qs.length ≤ census L n :=
    nodup_length_le_of_subset hnodup fun q hq => by
      obtain ⟨hlen, hL⟩ := hmem q hq
      exact List.mem_filter.mpr ⟨(mem_wordsUpTo_iff n q).mpr hlen, hL⟩
  exact Nat.le_trans hle (hS n)

/-- Converse characterization: bounding every duplicate-free list of accepted words of
length `≤ n` by `p n` implies `IsSparse L p`. -/
theorem isSparse_of_nodup_bound {L : Word → Bool} {p : Nat → Nat}
    (h : ∀ (n : Nat) (qs : List Word), qs.Nodup →
      (∀ q ∈ qs, q.length ≤ n ∧ L q = true) → qs.length ≤ p n) :
    IsSparse L p := by
  intro n
  refine h n ((wordsUpTo n).filter L) ((wordsUpTo_nodup n).filter L) fun q hq => ?_
  rw [List.mem_filter] at hq
  exact ⟨(mem_wordsUpTo_iff n q).mp hq.1, hq.2⟩

/-- **Sparse Pigeonhole Escape Lemma:** If `S` is `p`-sparse and `qs` is a duplicate-free
list of strictly more than `p n` words of length at most `n`, then at least one word
in `qs` lies *outside* `S`. -/
theorem sparse_pigeonhole_exists_false {S : Word → Bool} {p : Nat → Nat} {n : Nat}
    (hS : IsSparse S p) {qs : List Word} (hnodup : qs.Nodup)
    (hlen : ∀ q ∈ qs, q.length ≤ n) (hcard : p n < qs.length) :
    ∃ q ∈ qs, S q = false := by
  cases hall : qs.all S with
  | true =>
      have htrue : ∀ q ∈ qs, q.length ≤ n ∧ S q = true := fun q hq =>
        ⟨hlen q hq, List.all_eq_true.mp hall q hq⟩
      have hle := census_nodup_le hS hnodup htrue
      omega
  | false =>
      have hne := List.all_eq_false.mp hall
      rcases hne with ⟨q, hq_mem, hq_ne⟩
      cases hSq : S q with
      | false => exact ⟨q, hq_mem, hSq⟩
      | true => exact absurd hSq hq_ne

/-- Every word whose bits are all `true` equals `List.replicate w.length true`. -/
private theorem eq_replicate_true_of_all_true :
    ∀ {w : Word}, (∀ b ∈ w, b = true) → w = List.replicate w.length true
  | [], _ => rfl
  | b :: bs, h => by
      have hb : b = true := h b List.mem_cons_self
      have hbs : ∀ c ∈ bs, c = true := fun c hc => h c (List.mem_cons_of_mem b hc)
      subst hb
      simp only [List.length_cons, List.replicate_succ]
      exact congrArg (true :: ·) (eq_replicate_true_of_all_true hbs)

/-- Every tally language `T ⊆ 1*` is `(n + 1)`-sparse. -/
theorem isTally_isSparse {T : Word → Bool} (hT : IsTally T) :
    IsSparse T (fun n => n + 1) := by
  refine isSparse_of_nodup_bound fun n qs hnodup hmem => ?_
  let allTally : List Word := (List.range (n + 1)).map (fun k => List.replicate k true)
  have hsub : ∀ q ∈ qs, q ∈ allTally := by
    intro q hq
    obtain ⟨hq_len, hq_T⟩ := hmem q hq
    have hrep : q = List.replicate q.length true :=
      eq_replicate_true_of_all_true (hT q hq_T)
    rw [hrep]
    exact List.mem_map.mpr ⟨q.length, List.mem_range.mpr (Nat.lt_succ_of_le hq_len), rfl⟩
  have hle := nodup_length_le_of_subset hnodup hsub
  simpa [allTally] using hle

/-- Every tally language is polynomially sparse (witnessed by `PolyBound.linear`). -/
theorem isTally_isPolySparse {T : Word → Bool} (hT : IsTally T) : IsPolySparse T :=
  ⟨PolyBound.linear, fun n => by
    simpa [PolyBound.eval_linear] using isTally_isSparse hT n⟩

/-! ## Section 3: Boolean CNF Formulas, Restriction, and Self-Delimiting Encoding -/

/-- A propositional literal on variable index `var` with polarity `pos`
(`pos = true` denotes `x_var`, `pos = false` denotes `¬x_var`). -/
structure Literal where
  -- Zero-based variable index.
  var : Nat
  -- Polarity (`true` for positive, `false` for negated).
  pos : Bool
  deriving DecidableEq, Repr

/-- A disjunctive clause of literals. -/
abbrev Clause := List Literal

/-- A Boolean formula in conjunctive normal form (CNF) over `numVars` variables. -/
structure CNFFormula where
  -- Declared number of Boolean variables `0, ..., numVars - 1`.
  numVars : Nat
  -- Conjunction of disjunctive clauses.
  clauses : List Clause
  deriving DecidableEq, Repr

/-- Every literal variable index in `φ` is strictly below `φ.numVars`. -/
def WellFormedCNF (φ : CNFFormula) : Prop :=
  ∀ c ∈ φ.clauses, ∀ ℓ ∈ c, ℓ.var < φ.numVars

/-- Computable Boolean check for `WellFormedCNF`. -/
def isWellFormedCNF (φ : CNFFormula) : Bool :=
  φ.clauses.all (fun c => c.all (fun ℓ => decide (ℓ.var < φ.numVars)))

/-- `isWellFormedCNF φ = true` iff `WellFormedCNF φ`. -/
theorem isWellFormedCNF_iff (φ : CNFFormula) :
    isWellFormedCNF φ = true ↔ WellFormedCNF φ := by
  simp [isWellFormedCNF, WellFormedCNF, List.all_eq_true]

/-- Evaluates a literal under assignment `σ : Nat → Bool`. -/
def evalLiteral (σ : Nat → Bool) (ℓ : Literal) : Bool :=
  if ℓ.pos then σ ℓ.var else !(σ ℓ.var)

/-- Evaluates a disjunctive clause under assignment `σ`. -/
def evalClause (σ : Nat → Bool) (c : Clause) : Bool :=
  c.any (evalLiteral σ)

/-- Evaluates a CNF formula under assignment `σ`. -/
def evalCNF (σ : Nat → Bool) (φ : CNFFormula) : Bool :=
  φ.clauses.all (evalClause σ)

/-- Propositional satisfiability (`SAT`) of a CNF formula. -/
def IsSat (φ : CNFFormula) : Prop :=
  ∃ σ : Nat → Bool, evalCNF σ φ = true

/-- Propositional unsatisfiability (`UNSAT`) of a CNF formula. -/
def IsUnsat (φ : CNFFormula) : Prop :=
  ∀ σ : Nat → Bool, evalCNF σ φ = false

/-- `IsUnsat φ` is equivalent to `¬IsSat φ`. -/
theorem isUnsat_iff_not_isSat (φ : CNFFormula) : IsUnsat φ ↔ ¬IsSat φ := by
  constructor
  · intro hu ⟨σ, hσ⟩
    have := hu σ
    rw [hσ] at this
    cases this
  · intro hns σ
    cases h : evalCNF σ φ with
    | false => rfl
    | true => exact absurd ⟨σ, h⟩ hns

/-- Prepends a single Boolean value `b` for variable `0` onto an assignment `σ`. -/
def consAssign (b : Bool) (σ : Nat → Bool) : Nat → Bool
  | 0 => b
  | n + 1 => σ n

/-- Prepends a finite prefix of Boolean values `bs` onto an assignment `σ`. -/
def prependAssign : List Bool → (Nat → Bool) → (Nat → Bool)
  | [], σ => σ
  | b :: bs, σ => consAssign b (prependAssign bs σ)

/-- Checks whether clause `c` is satisfied by fixing variable `0` to `b`. -/
def clauseSatByVar0 (b : Bool) (c : Clause) : Bool :=
  c.any (fun ℓ => decide (ℓ.var = 0) && (ℓ.pos == b))

/-- Drops literals on variable `0` and decrements all remaining variable indices by `1`. -/
def shiftClause : Clause → Clause
  | [] => []
  | ⟨0, _⟩ :: ls => shiftClause ls
  | ⟨k + 1, pos⟩ :: ls => ⟨k, pos⟩ :: shiftClause ls

/-- Restricts variable `0` of CNF formula `φ` to `b`, dropping satisfied clauses,
removing falsified variable-`0` literals, and shifting remaining variables down by `1`. -/
def restrictVar0 (φ : CNFFormula) (b : Bool) : CNFFormula where
  numVars := φ.numVars - 1
  clauses := φ.clauses.filterMap fun c =>
    if clauseSatByVar0 b c then none else some (shiftClause c)

/-- Evaluates a shifted clause identically when variable `0` did not satisfy it. -/
private theorem evalClause_shiftClause (b : Bool) (σ : Nat → Bool) (c : Clause)
    (hnot : clauseSatByVar0 b c = false) :
    evalClause σ (shiftClause c) = evalClause (consAssign b σ) c := by
  induction c with
  | nil => rfl
  | cons ℓ ls ih =>
      simp only [clauseSatByVar0, List.any_cons, Bool.or_eq_false_iff] at hnot
      obtain ⟨hℓ, hls⟩ := hnot
      rcases ℓ with ⟨v, pos⟩
      cases v with
      | zero =>
          have hpos : pos ≠ b := by
            intro heq
            subst heq
            simp at hℓ
          have heval0 : evalLiteral (consAssign b σ) ⟨0, pos⟩ = false := by
            unfold evalLiteral
            rw [consAssign]
            cases hb : b <;> cases hp : pos <;> simp_all
          simp only [shiftClause, evalClause, List.any_cons, heval0, Bool.false_or]
          exact ih hls
      | succ k =>
          have hevalk : evalLiteral σ ⟨k, pos⟩ = evalLiteral (consAssign b σ) ⟨k + 1, pos⟩ := rfl
          simp only [shiftClause, evalClause, List.any_cons, hevalk]
          exact congrArg (evalLiteral (consAssign b σ) ⟨k + 1, pos⟩ || ·) (ih hls)

/-- If `clauseSatByVar0 b c = true`, then `c` evaluates to `true` under `consAssign b σ`. -/
private theorem evalClause_of_clauseSatByVar0 (b : Bool) (σ : Nat → Bool) (c : Clause)
    (hsat : clauseSatByVar0 b c = true) :
    evalClause (consAssign b σ) c = true := by
  simp only [clauseSatByVar0, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hsat
  rcases hsat with ⟨ℓ, hℓ_mem, hvar, hpos⟩
  simp only [evalClause, List.any_eq_true]
  refine ⟨ℓ, hℓ_mem, ?_⟩
  unfold evalLiteral
  rw [hvar, consAssign, hpos]
  cases b <;> rfl

/-- Exact semantic correctness of `restrictVar0`: evaluating `restrictVar0 φ b` at `σ`
equals evaluating `φ` at `consAssign b σ`. -/
theorem evalCNF_restrictVar0 (φ : CNFFormula) (b : Bool) (σ : Nat → Bool) :
    evalCNF σ (restrictVar0 φ b) = evalCNF (consAssign b σ) φ := by
  unfold evalCNF restrictVar0
  dsimp only
  induction φ.clauses with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.filterMap_cons, List.all_cons]
      cases hsat : clauseSatByVar0 b c with
      | true =>
          simp only [↓reduceIte, evalClause_of_clauseSatByVar0 b σ c hsat, Bool.true_and]
          exact ih
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.all_cons,
            evalClause_shiftClause b σ c hsat]
          rw [ih]

/-- Every literal in `shiftClause c` originates from a literal with variable index `+ 1` in `c`. -/
private theorem mem_shiftClause_origin :
    ∀ {c : Clause} {ℓ' : Literal}, ℓ' ∈ shiftClause c → ⟨ℓ'.var + 1, ℓ'.pos⟩ ∈ c
  | [], _, h => by cases h
  | ⟨0, _⟩ :: _, _, h => List.mem_cons_of_mem _ (mem_shiftClause_origin h)
  | ⟨k + 1, pos⟩ :: _, ℓ', h => by
      simp only [shiftClause] at h
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_shiftClause_origin h')

/-- `restrictVar0` preserves well-formedness of CNF formulas. -/
theorem wellFormedCNF_restrictVar0 {φ : CNFFormula} (hWF : WellFormedCNF φ) (b : Bool) :
    WellFormedCNF (restrictVar0 φ b) := by
  intro c' hc' ℓ' hℓ'
  simp only [restrictVar0, List.mem_filterMap] at hc'
  rcases hc' with ⟨c, hc_mem, hc_eq⟩
  split at hc_eq
  · cases hc_eq
  · cases hc_eq
    have horig := mem_shiftClause_origin hℓ'
    have hlt : ℓ'.var + 1 < φ.numVars := hWF c hc_mem ⟨ℓ'.var + 1, ℓ'.pos⟩ horig
    dsimp only [restrictVar0]
    omega

/-- **Disjunctive Self-Reducibility of `SAT`:** `φ` is satisfiable iff at least one of its
two variable-`0` restrictions is satisfiable. -/
theorem sat_or_split (φ : CNFFormula) :
    IsSat φ ↔ IsSat (restrictVar0 φ false) ∨ IsSat (restrictVar0 φ true) := by
  constructor
  · rintro ⟨σ, hσ⟩
    let σ' : Nat → Bool := fun n => σ (n + 1)
    cases hb : σ 0 with
    | false =>
        left
        refine ⟨σ', ?_⟩
        have hcons : consAssign false σ' = σ := by
          funext n
          cases n with
          | zero => exact hb.symm
          | succ m => rfl
        rw [evalCNF_restrictVar0, hcons, hσ]
    | true =>
        right
        refine ⟨σ', ?_⟩
        have hcons : consAssign true σ' = σ := by
          funext n
          cases n with
          | zero => exact hb.symm
          | succ m => rfl
        rw [evalCNF_restrictVar0, hcons, hσ]
  · rintro (⟨σ, hσ⟩ | ⟨σ, hσ⟩)
    · exact ⟨consAssign false σ, by rw [← evalCNF_restrictVar0]; exact hσ⟩
    · exact ⟨consAssign true σ, by rw [← evalCNF_restrictVar0]; exact hσ⟩

/-- **Conjunctive Self-Reducibility of `UNSAT`:** `φ` is unsatisfiable iff *both* of its
variable-`0` restrictions are unsatisfiable. -/
theorem unsat_and_split (φ : CNFFormula) :
    IsUnsat φ ↔ IsUnsat (restrictVar0 φ false) ∧ IsUnsat (restrictVar0 φ true) := by
  rw [isUnsat_iff_not_isSat, isUnsat_iff_not_isSat, isUnsat_iff_not_isSat, sat_or_split]
  exact ⟨fun h => ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩,
         fun ⟨h1, h2⟩ h => h.elim h1 h2⟩

/-- Any list of empty clauses evaluates identically under all assignments. -/
private theorem all_evalClause_empty (σ τ : Nat → Bool) :
    ∀ cs : List Clause, (∀ c ∈ cs, c = []) →
      cs.all (evalClause σ) = cs.all (evalClause τ)
  | [], _ => rfl
  | c :: cs, hempty => by
      have hc0 : c = [] := hempty c List.mem_cons_self
      subst hc0
      simp only [List.all_cons, evalClause, List.any_nil, Bool.false_and]

/-- On a well-formed 0-variable formula, every assignment produces the same truth value. -/
theorem evalCNF_numVars_zero {φ : CNFFormula} (hWF : WellFormedCNF φ)
    (h0 : φ.numVars = 0) (σ τ : Nat → Bool) :
    evalCNF σ φ = evalCNF τ φ := by
  refine all_evalClause_empty σ τ φ.clauses fun c hc => ?_
  cases c with
  | nil => rfl
  | cons ℓ ls =>
      have hlt := hWF (ℓ :: ls) hc ℓ List.mem_cons_self
      omega

/-- On a well-formed 0-variable formula, satisfiability reduces to evaluating at `fun _ => false`. -/
theorem isSat_iff_eval_zero {φ : CNFFormula} (hWF : WellFormedCNF φ) (h0 : φ.numVars = 0) :
    IsSat φ ↔ evalCNF (fun _ => false) φ = true := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [evalCNF_numVars_zero hWF h0 (fun _ => false) σ, hσ]
  · intro h
    exact ⟨fun _ => false, h⟩

/-- Iterated restriction of a CNF formula along a partial variable assignment prefix `bs`. -/
def restrictPath (φ : CNFFormula) : List Bool → CNFFormula
  | [] => φ
  | b :: bs => restrictPath (restrictVar0 φ b) bs

/-- Exact semantics of `restrictPath`. -/
theorem evalCNF_restrictPath (φ : CNFFormula) :
    ∀ (bs : List Bool) (σ : Nat → Bool),
      evalCNF σ (restrictPath φ bs) = evalCNF (prependAssign bs σ) φ
  | [], _ => rfl
  | b :: bs, σ => by
      simp only [restrictPath, prependAssign]
      rw [evalCNF_restrictPath (restrictVar0 φ b) bs σ, evalCNF_restrictVar0]

/-- `restrictPath` decreases `numVars` by `bs.length`. -/
theorem numVars_restrictPath (φ : CNFFormula) :
    ∀ bs : List Bool, (restrictPath φ bs).numVars = φ.numVars - bs.length
  | [] => by simp [restrictPath]
  | b :: bs => by
      simp only [restrictPath, List.length_cons]
      rw [numVars_restrictPath (restrictVar0 φ b) bs]
      simp only [restrictVar0]
      omega

/-- `restrictPath` preserves well-formedness. -/
theorem wellFormedCNF_restrictPath {φ : CNFFormula} (hWF : WellFormedCNF φ) :
    ∀ bs : List Bool, WellFormedCNF (restrictPath φ bs)
  | [] => hWF
  | b :: bs => wellFormedCNF_restrictPath (wellFormedCNF_restrictVar0 hWF b) bs

/-- Decidable satisfiability recursion over `d` remaining variables. -/
def isSatFuel : Nat → CNFFormula → Bool
  | 0, φ => evalCNF (fun _ => false) φ
  | d + 1, φ => isSatFuel d (restrictVar0 φ false) || isSatFuel d (restrictVar0 φ true)

/-- Computable Boolean satisfiability decision procedure on CNF formulas. -/
def isSatDec (φ : CNFFormula) : Bool :=
  isSatFuel φ.numVars φ

/-- Correctness of `isSatFuel` on well-formed formulas with `φ.numVars = d`. -/
theorem isSatFuel_iff :
    ∀ (d : Nat) (φ : CNFFormula),
      WellFormedCNF φ → φ.numVars = d → (isSatFuel d φ = true ↔ IsSat φ)
  | 0, φ, hWF, h0 => (isSat_iff_eval_zero hWF h0).symm
  | d + 1, φ, hWF, hd => by
      simp only [isSatFuel, Bool.or_eq_true]
      have hWF0 := wellFormedCNF_restrictVar0 hWF false
      have hWF1 := wellFormedCNF_restrictVar0 hWF true
      have hd0 : (restrictVar0 φ false).numVars = d := by simp [restrictVar0, hd]
      have hd1 : (restrictVar0 φ true).numVars = d := by simp [restrictVar0, hd]
      rw [isSatFuel_iff d _ hWF0 hd0, isSatFuel_iff d _ hWF1 hd1, ← sat_or_split]

/-- Exact soundness and completeness of `isSatDec` on well-formed CNF formulas. -/
theorem isSatDec_iff {φ : CNFFormula} (hWF : WellFormedCNF φ) :
    isSatDec φ = true ↔ IsSat φ :=
  isSatFuel_iff φ.numVars φ hWF rfl

/-! ### Prefix-Free Encoding of CNF Formulas into Binary Words -/

/-- Self-delimiting unary encoding of a natural number: `n` `true` bits followed by `false`. -/
def encNat (n : Nat) : Word :=
  List.replicate n true ++ [false]

/-- Decodes a prefix-free unary natural number and returns `(value, rest)`. -/
def decNat : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
      match decNat rest with
      | some (n, rest') => some (n + 1, rest')
      | none => none

/-- Round-trip property for `encNat` / `decNat` with arbitrary trailing suffix. -/
theorem decNat_encNat_append : ∀ (n : Nat) (rest : Word),
    decNat (encNat n ++ rest) = some (n, rest)
  | 0, rest => rfl
  | n + 1, rest => by
      change (match decNat (encNat n ++ rest) with
        | some (m, rest') => some (m + 1, rest')
        | none => none) = some (n + 1, rest)
      rw [decNat_encNat_append n rest]

/-- Length of `encNat n` is `n + 1`. -/
theorem encNat_length (n : Nat) : (encNat n).length = n + 1 := by
  simp [encNat]

/-- Prefix-free encoding of a `Literal`. -/
def encLiteral (ℓ : Literal) : Word :=
  ℓ.pos :: encNat ℓ.var

/-- Prefix-free decoder for a `Literal`. -/
def decLiteral : Word → Option (Literal × Word)
  | [] => none
  | pos :: rest =>
      match decNat rest with
      | some (v, rest') => some (⟨v, pos⟩, rest')
      | none => none

/-- Round-trip property for `encLiteral` / `decLiteral`. -/
theorem decLiteral_encLiteral_append (ℓ : Literal) (rest : Word) :
    decLiteral (encLiteral ℓ ++ rest) = some (ℓ, rest) := by
  simp [encLiteral, decLiteral, decNat_encNat_append]

/-- Prefix-free encoding of a list given an item encoder. -/
def encList {α : Type} (enc : α → Word) (xs : List α) : Word :=
  encNat xs.length ++ xs.flatMap enc

/-- Decodes `k` prefix-free items using `dec`. -/
def decListN {α : Type} (dec : Word → Option (α × Word)) :
    Nat → Word → Option (List α × Word)
  | 0, rest => some ([], rest)
  | k + 1, w =>
      match dec w with
      | some (x, rest₁) =>
          match decListN dec k rest₁ with
          | some (xs, rest₂) => some (x :: xs, rest₂)
          | none => none
      | none => none

/-- Prefix-free decoder for a list encoded by `encList`. -/
def decList {α : Type} (dec : Word → Option (α × Word)) (w : Word) :
    Option (List α × Word) :=
  match decNat w with
  | some (len, rest) => decListN dec len rest
  | none => none

/-- Round-trip lemma for `decListN`. -/
private theorem decListN_flatMap_append {α : Type} (enc : α → Word)
    (dec : Word → Option (α × Word))
    (hdec : ∀ x r, dec (enc x ++ r) = some (x, r)) :
    ∀ (xs : List α) (rest : Word),
      decListN dec xs.length (xs.flatMap enc ++ rest) = some (xs, rest)
  | [], rest => rfl
  | x :: xs, rest => by
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decListN]
      rw [hdec x (xs.flatMap enc ++ rest)]
      dsimp only
      rw [decListN_flatMap_append enc dec hdec xs rest]

/-- Round-trip lemma for `encList` / `decList`. -/
theorem decList_encList_append {α : Type} (enc : α → Word)
    (dec : Word → Option (α × Word))
    (hdec : ∀ x r, dec (enc x ++ r) = some (x, r))
    (xs : List α) (rest : Word) :
    decList dec (encList enc xs ++ rest) = some (xs, rest) := by
  simp only [encList, List.append_assoc, decList]
  rw [decNat_encNat_append]
  exact decListN_flatMap_append enc dec hdec xs rest

/-- Canonical prefix-free binary encoding of a CNF formula. -/
def encCNF (φ : CNFFormula) : Word :=
  encNat φ.numVars ++ encList (encList encLiteral) φ.clauses

/-- Canonical binary decoder for a CNF formula (succeeding only when all bits are consumed). -/
def decCNF (w : Word) : Option CNFFormula :=
  match decNat w with
  | some (nv, rest₁) =>
      match decList (decList decLiteral) rest₁ with
      | some (cs, []) => some ⟨nv, cs⟩
      | _ => none
  | none => none

/-- Exact round-trip decoding of `encCNF`. -/
theorem decCNF_encCNF (φ : CNFFormula) : decCNF (encCNF φ) = some φ := by
  unfold decCNF encCNF
  rw [decNat_encNat_append]
  dsimp only
  have h1 := decList_encList_append (encList encLiteral) (decList decLiteral)
    (decList_encList_append encLiteral decLiteral decLiteral_encLiteral_append)
    φ.clauses []
  simp only [List.append_nil] at h1
  rw [h1]

/-- `encCNF` is injective on `CNFFormula`. -/
theorem encCNF_injective {φ₁ φ₂ : CNFFormula} (h : encCNF φ₁ = encCNF φ₂) : φ₁ = φ₂ := by
  have hdec := congrArg decCNF h
  rw [decCNF_encCNF, decCNF_encCNF] at hdec
  exact Option.some.inj hdec

/-- Structural bit-length size of a CNF formula (defined as `(encCNF φ).length`). -/
def cnfSize (φ : CNFFormula) : Nat :=
  (encCNF φ).length

/-- `cnfSize φ` always bounds `φ.numVars + 1`. -/
theorem numVars_lt_cnfSize (φ : CNFFormula) : φ.numVars < cnfSize φ := by
  unfold cnfSize encCNF
  rw [List.length_append, encNat_length]
  omega

/-- Shifting a clause never increases its length. -/
private theorem shiftClause_length_le : ∀ c : Clause, (shiftClause c).length ≤ c.length
  | [] => Nat.le_refl 0
  | ⟨0, _⟩ :: ls => by
      have ih := shiftClause_length_le ls
      simp only [shiftClause, List.length_cons]
      omega
  | ⟨k + 1, pos⟩ :: ls => by
      have ih := shiftClause_length_le ls
      simp only [shiftClause, List.length_cons]
      omega

/-- Shifting a clause never increases the flat-mapped literal encoding length. -/
private theorem shiftClause_flatMap_length_le :
    ∀ c : Clause, ((shiftClause c).flatMap encLiteral).length ≤ (c.flatMap encLiteral).length
  | [] => Nat.le_refl 0
  | ⟨0, pos⟩ :: ls => by
      have ih := shiftClause_flatMap_length_le ls
      simp only [shiftClause, List.flatMap_cons, List.length_append]
      omega
  | ⟨k + 1, pos⟩ :: ls => by
      have ih := shiftClause_flatMap_length_le ls
      simp only [shiftClause, List.flatMap_cons, List.length_append, encLiteral,
        List.length_cons, encNat_length]
      omega

/-- Shifting a clause never increases its encoded length. -/
private theorem encList_shiftClause_length_le (c : Clause) :
    (encList encLiteral (shiftClause c)).length ≤ (encList encLiteral c).length := by
  unfold encList
  rw [List.length_append, List.length_append, encNat_length, encNat_length]
  have h1 := shiftClause_length_le c
  have h2 := shiftClause_flatMap_length_le c
  omega

/-- Filtering and shifting clauses under `restrictVar0` never increases clause count. -/
private theorem restrictClauses_length_le (b : Bool) :
    ∀ cs : List Clause,
      (cs.filterMap fun c => if clauseSatByVar0 b c then none else some (shiftClause c)).length ≤
      cs.length
  | [] => Nat.le_refl 0
  | c :: cs => by
      have ih := restrictClauses_length_le b cs
      simp only [List.filterMap_cons, List.length_cons]
      cases clauseSatByVar0 b c with
      | true =>
          simp only [↓reduceIte]
          omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega

/-- Filtering and shifting clauses under `restrictVar0` never increases flat-mapped length. -/
private theorem restrictClauses_flatMap_length_le (b : Bool) :
    ∀ cs : List Clause,
      ((cs.filterMap fun c => if clauseSatByVar0 b c then none else some (shiftClause c)).flatMap
        (encList encLiteral)).length ≤
      (cs.flatMap (encList encLiteral)).length
  | [] => Nat.le_refl 0
  | c :: cs => by
      have ih := restrictClauses_flatMap_length_le b cs
      simp only [List.filterMap_cons, List.flatMap_cons, List.length_append]
      cases clauseSatByVar0 b c with
      | true =>
          simp only [↓reduceIte]
          omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.length_append]
          have hc := encList_shiftClause_length_le c
          omega

/-- Variable-`0` restriction never increases CNF encoding length `cnfSize`. -/
theorem cnfSize_restrictVar0_le (φ : CNFFormula) (b : Bool) :
    cnfSize (restrictVar0 φ b) ≤ cnfSize φ := by
  unfold cnfSize encCNF restrictVar0
  dsimp only
  rw [List.length_append, List.length_append, encNat_length, encNat_length]
  have hnv : φ.numVars - 1 + 1 ≤ φ.numVars + 1 := by omega
  have hclauses :
      (encList (encList encLiteral)
        (φ.clauses.filterMap fun c =>
          if clauseSatByVar0 b c then none else some (shiftClause c))).length ≤
      (encList (encList encLiteral) φ.clauses).length := by
    have h1 := restrictClauses_length_le b φ.clauses
    have h2 := restrictClauses_flatMap_length_le b φ.clauses
    change (encNat _ ++ _).length ≤ (encNat _ ++ _).length
    rw [List.length_append, List.length_append, encNat_length, encNat_length]
    omega
  exact Nat.add_le_add hnv hclauses

/-- Path restriction never increases `cnfSize`. -/
theorem cnfSize_restrictPath_le (φ : CNFFormula) :
    ∀ bs : List Bool, cnfSize (restrictPath φ bs) ≤ cnfSize φ
  | [] => Nat.le_refl _
  | b :: bs =>
      Nat.le_trans (cnfSize_restrictPath_le (restrictVar0 φ b) bs)
        (cnfSize_restrictVar0_le φ b)

/-- Word-level CNF satisfiability language (`SAT` over `Word`). -/
def satWordCNF (w : Word) : Bool :=
  match decCNF w with
  | some φ => isWellFormedCNF φ && isSatDec φ
  | none => false

/-- Word-level CNF unsatisfiability language (`UNSAT` over `Word`), complement of `satWordCNF`. -/
def unsatWordCNF (w : Word) : Bool :=
  langCompl satWordCNF w

/-- On well-formed encoded CNF formulas, `satWordCNF` decides `IsSat`. -/
theorem satWordCNF_encCNF_iff {φ : CNFFormula} (hWF : WellFormedCNF φ) :
    satWordCNF (encCNF φ) = true ↔ IsSat φ := by
  unfold satWordCNF
  rw [decCNF_encCNF]
  dsimp only
  rw [(isWellFormedCNF_iff φ).mpr hWF, Bool.true_and, isSatDec_iff hWF]

/-- On well-formed encoded CNF formulas, `unsatWordCNF` decides `IsUnsat`. -/
theorem unsatWordCNF_encCNF_iff {φ : CNFFormula} (hWF : WellFormedCNF φ) :
    unsatWordCNF (encCNF φ) = true ↔ IsUnsat φ := by
  unfold unsatWordCNF langCompl
  rw [isUnsat_iff_not_isSat, ← satWordCNF_encCNF_iff hWF]
  cases satWordCNF (encCNF φ) <;> simp

/-! ## Section 4: Downward Self-Reducibility Tree of `SAT` (`SATTree`) -/

/-- Explicit binary downward self-reducibility tree of CNF subformulas. -/
inductive SATTree where
  -- Leaf node holding a residual formula.
  | leaf (φ : CNFFormula) : SATTree
  -- Interior node branching on `x_0 = false` (left) and `x_0 = true` (right).
  | branch (φ : CNFFormula) (left right : SATTree) : SATTree
  deriving DecidableEq, Repr

/-- Builds the complete binary self-reduction tree of depth `d` rooted at `φ`. -/
def satTreeFuel : Nat → CNFFormula → SATTree
  | 0, φ => .leaf φ
  | d + 1, φ =>
      .branch φ (satTreeFuel d (restrictVar0 φ false)) (satTreeFuel d (restrictVar0 φ true))

/-- The full downward self-reducibility tree of `φ` of depth `φ.numVars`. -/
def satTree (φ : CNFFormula) : SATTree :=
  satTreeFuel φ.numVars φ

/-- Root formula stored at the top of a `SATTree`. -/
def SATTree.root : SATTree → CNFFormula
  | .leaf φ => φ
  | .branch φ _ _ => φ

/-- Depth of a `SATTree`. -/
def SATTree.depth : SATTree → Nat
  | .leaf _ => 0
  | .branch _ l r => max l.depth r.depth + 1

/-- List of active subformulas at depth `ℓ` of a `SATTree`. -/
def SATTree.frontierAt : Nat → SATTree → List CNFFormula
  | 0, t => [t.root]
  | _ + 1, .leaf _ => []
  | ℓ + 1, .branch _ l r => l.frontierAt ℓ ++ r.frontierAt ℓ

/-- List of all leaf subformulas in a `SATTree`. -/
def SATTree.leaves : SATTree → List CNFFormula
  | .leaf φ => [φ]
  | .branch _ l r => l.leaves ++ r.leaves

/-- `satTreeFuel d φ` has exact depth `d`. -/
theorem satTreeFuel_depth : ∀ (d : Nat) (φ : CNFFormula), (satTreeFuel d φ).depth = d
  | 0, _ => rfl
  | d + 1, φ => by
      simp [satTreeFuel, SATTree.depth, satTreeFuel_depth d]

/-- `satTree φ` has depth `φ.numVars`. -/
theorem satTree_depth (φ : CNFFormula) : (satTree φ).depth = φ.numVars :=
  satTreeFuel_depth φ.numVars φ

/-- At any depth `ℓ ≤ d`, the frontier of `satTreeFuel d φ` equals all depth-`ℓ`
partial-assignment restrictions of `φ`. -/
theorem satTreeFuel_frontierAt_eq :
    ∀ (d ℓ : Nat) (φ : CNFFormula), ℓ ≤ d →
      (satTreeFuel d φ).frontierAt ℓ = (wordsOfLen ℓ).map (restrictPath φ)
  | _, 0, φ, _ => by
      cases ‹Nat› <;> rfl
  | 0, _ + 1, _, hle => by omega
  | d + 1, ℓ + 1, φ, hle => by
      have hle' : ℓ ≤ d := Nat.le_of_succ_le_succ hle
      simp only [satTreeFuel, SATTree.frontierAt, wordsOfLen, List.map_append, List.map_map]
      rw [satTreeFuel_frontierAt_eq d ℓ (restrictVar0 φ false) hle',
          satTreeFuel_frontierAt_eq d ℓ (restrictVar0 φ true) hle']
      rfl

/-- At any depth `ℓ ≤ φ.numVars`, the depth-`ℓ` frontier of `satTree φ` is the image of
`wordsOfLen ℓ` under `restrictPath φ`. -/
theorem satTree_frontierAt_eq {ℓ : Nat} {φ : CNFFormula} (hle : ℓ ≤ φ.numVars) :
    (satTree φ).frontierAt ℓ = (wordsOfLen ℓ).map (restrictPath φ) :=
  satTreeFuel_frontierAt_eq φ.numVars ℓ φ hle

/-- The depth-`ℓ` frontier of `satTree φ` has length `2 ^ ℓ` for `ℓ ≤ φ.numVars`. -/
theorem satTree_frontierAt_length {ℓ : Nat} {φ : CNFFormula} (hle : ℓ ≤ φ.numVars) :
    ((satTree φ).frontierAt ℓ).length = 2 ^ ℓ := by
  rw [satTree_frontierAt_eq hle, List.length_map, wordsOfLen_length]

/-- Every subformula on the depth-`ℓ` frontier of `satTree φ` has size `≤ cnfSize φ`. -/
theorem satTree_frontierAt_size_le {ℓ : Nat} {φ : CNFFormula} (hle : ℓ ≤ φ.numVars)
    {ψ : CNFFormula} (hψ : ψ ∈ (satTree φ).frontierAt ℓ) :
    cnfSize ψ ≤ cnfSize φ := by
  rw [satTree_frontierAt_eq hle, List.mem_map] at hψ
  rcases hψ with ⟨bs, _, rfl⟩
  exact cnfSize_restrictPath_le φ bs

/-- `φ` is satisfiable iff some subformula on the depth-`ℓ` frontier of `satTree φ` is satisfiable. -/
theorem satTree_sat_iff_exists_frontier_sat :
    ∀ (d ℓ : Nat) (φ : CNFFormula), ℓ ≤ d →
      (IsSat φ ↔ ∃ ψ ∈ (satTreeFuel d φ).frontierAt ℓ, IsSat ψ)
  | 0, 0, φ, _ => by simp [satTreeFuel, SATTree.frontierAt, SATTree.root]
  | _ + 1, 0, φ, _ => by simp [satTreeFuel, SATTree.frontierAt, SATTree.root]
  | 0, _ + 1, _, hle => by omega
  | d + 1, ℓ + 1, φ, hle => by
      have hle' : ℓ ≤ d := Nat.le_of_succ_le_succ hle
      simp only [satTreeFuel, SATTree.frontierAt, List.mem_append]
      rw [sat_or_split φ,
          satTree_sat_iff_exists_frontier_sat d ℓ (restrictVar0 φ false) hle',
          satTree_sat_iff_exists_frontier_sat d ℓ (restrictVar0 φ true) hle']
      constructor
      · rintro (⟨ψ, hmem, hsat⟩ | ⟨ψ, hmem, hsat⟩)
        · exact ⟨ψ, Or.inl hmem, hsat⟩
        · exact ⟨ψ, Or.inr hmem, hsat⟩
      · rintro ⟨ψ, hmem | hmem, hsat⟩
        · exact Or.inl ⟨ψ, hmem, hsat⟩
        · exact Or.inr ⟨ψ, hmem, hsat⟩

/-- `φ` is unsatisfiable iff *every* subformula on the depth-`ℓ` frontier of `satTree φ`
is unsatisfiable. -/
theorem satTree_unsat_iff_all_frontier_unsat {ℓ : Nat} {φ : CNFFormula} (hle : ℓ ≤ φ.numVars) :
    IsUnsat φ ↔ ∀ ψ ∈ (satTree φ).frontierAt ℓ, IsUnsat ψ := by
  rw [isUnsat_iff_not_isSat, satTree_sat_iff_exists_frontier_sat φ.numVars ℓ φ hle]
  constructor
  · intro h ψ hmem
    exact (isUnsat_iff_not_isSat ψ).mpr fun hsat => h ⟨ψ, hmem, hsat⟩
  · intro hall ⟨ψ, hmem, hsat⟩
    exact (isUnsat_iff_not_isSat ψ).mp (hall ψ hmem) hsat

/-! ## Section 5: Polynomial-Time Many-One Reductions (`≤_m^p`) -/

/-- A polynomial-time many-one reduction `L₁ ≤_m^p L₂` between binary languages, carrying
explicit polynomial output-length and runtime bounds. -/
structure PolyManyOneRed (L₁ L₂ : Word → Bool) where
  -- Reduction transformation `f : {0,1}* → {0,1}*`.
  map : Word → Word
  -- Polynomial bound on output word length `|f(x)| ≤ lenBound(|x|)`.
  lenBound : PolyBound
  -- Polynomial bound on computation time.
  timeBound : PolyBound
  -- Output-length bound witness.
  map_len_le : ∀ x : Word, (map x).length ≤ lenBound.eval x.length
  -- Correctness: `x ∈ L₁ ↔ f(x) ∈ L₂`.
  correct : ∀ x : Word, L₁ x = L₂ (map x)

/-- Reflexivity of `≤_m^p`. -/
def PolyManyOneRed.refl (L : Word → Bool) : PolyManyOneRed L L where
  map := id
  lenBound := PolyBound.linear
  timeBound := PolyBound.linear
  map_len_le := fun x => by simp [PolyBound.eval_linear]
  correct := fun _ => rfl

/-- Transitivity of `≤_m^p`. -/
def PolyManyOneRed.trans {L₁ L₂ L₃ : Word → Bool}
    (R₁ : PolyManyOneRed L₁ L₂) (R₂ : PolyManyOneRed L₂ L₃) :
    PolyManyOneRed L₁ L₃ where
  map := fun x => R₂.map (R₁.map x)
  lenBound := R₂.lenBound.comp R₁.lenBound
  timeBound := R₁.timeBound.add (R₂.timeBound.comp R₁.lenBound)
  map_len_le := fun x =>
    Nat.le_trans (R₂.map_len_le (R₁.map x))
      (Nat.le_trans (R₂.lenBound.eval_mono (R₁.map_len_le x))
        (PolyBound.eval_comp_ge R₂.lenBound R₁.lenBound x.length))
  correct := fun x => by rw [R₁.correct x, R₂.correct (R₁.map x)]

/-- Complement duality of `≤_m^p`: `L₁ ≤_m^p L₂` yields `L₁ᶜ ≤_m^p L₂ᶜ`. -/
def PolyManyOneRed.compl {L₁ L₂ : Word → Bool} (R : PolyManyOneRed L₁ L₂) :
    PolyManyOneRed (langCompl L₁) (langCompl L₂) where
  map := R.map
  lenBound := R.lenBound
  timeBound := R.timeBound
  map_len_le := R.map_len_le
  correct := fun x => by simp [langCompl, R.correct x]

/-- A polynomial-time many-one reduction from CNF unsatisfiability (`UNSAT`) to a binary
language `S` (`UNSAT ≤_m^p S`). -/
structure UnsatManyOneRed (S : Word → Bool) where
  -- Reduction map from CNF formulas to target strings.
  reduce : CNFFormula → Word
  -- Polynomial output-length bound `|f(ψ)| ≤ lenBound(cnfSize ψ)`.
  lenBound : PolyBound
  -- Polynomial runtime bound.
  timeBound : PolyBound
  -- Output-length bound witness.
  len_le : ∀ φ : CNFFormula, (reduce φ).length ≤ lenBound.eval (cnfSize φ)
  -- Exact reduction correctness on all well-formed CNF formulas.
  correct : ∀ φ : CNFFormula, WellFormedCNF φ → (IsUnsat φ ↔ S (reduce φ) = true)

/-- A polynomial-time many-one reduction from CNF satisfiability (`SAT`) to a binary
language `C` (`SAT ≤_m^p C`). -/
structure SatManyOneRed (C : Word → Bool) where
  -- Reduction map from CNF formulas to target strings.
  reduce : CNFFormula → Word
  -- Polynomial output-length bound `|f(ψ)| ≤ lenBound(cnfSize ψ)`.
  lenBound : PolyBound
  -- Polynomial runtime bound.
  timeBound : PolyBound
  -- Output-length bound witness.
  len_le : ∀ φ : CNFFormula, (reduce φ).length ≤ lenBound.eval (cnfSize φ)
  -- Exact reduction correctness on all well-formed CNF formulas.
  correct : ∀ φ : CNFFormula, WellFormedCNF φ → (IsSat φ ↔ C (reduce φ) = true)

/-- Converts a reduction `SAT ≤_m^p C` into `UNSAT ≤_m^p Cᶜ`. -/
def SatManyOneRed.toUnsatCompl {C : Word → Bool} (R : SatManyOneRed C) :
    UnsatManyOneRed (langCompl C) where
  reduce := R.reduce
  lenBound := R.lenBound
  timeBound := R.timeBound
  len_le := R.len_le
  correct := fun φ hWF => by
    rw [isUnsat_iff_not_isSat, R.correct φ hWF]
    unfold langCompl
    cases C (R.reduce φ) <;> simp

/-- Converts a reduction `UNSAT ≤_m^p S` into `SAT ≤_m^p Sᶜ`. -/
def UnsatManyOneRed.toSatCompl {S : Word → Bool} (R : UnsatManyOneRed S) :
    SatManyOneRed (langCompl S) where
  reduce := R.reduce
  lenBound := R.lenBound
  timeBound := R.timeBound
  len_le := R.len_le
  correct := fun φ hWF => by
    have h := R.correct φ hWF
    rw [isUnsat_iff_not_isSat] at h
    unfold langCompl
    cases hS : S (R.reduce φ) with
    | true =>
        simp only [Bool.not_true, Bool.false_eq_true, iff_false]
        exact h.mpr hS
    | false =>
        simp only [Bool.not_false, iff_true]
        rw [← isSatDec_iff hWF]
        cases hdec : isSatDec φ with
        | true => rfl
        | false =>
            have hns : ¬IsSat φ := fun hsat => by
              have ht := (isSatDec_iff hWF).mpr hsat
              rw [hdec] at ht
              cases ht
            have := h.mp hns
            rw [hS] at this
            cases this

/-- Lifts any word-level reduction `unsatWordCNF ≤_m^p S` to a formula-level
`UnsatManyOneRed S` by composing with `encCNF`. -/
def UnsatManyOneRed.ofWordRed {S : Word → Bool}
    (R : PolyManyOneRed unsatWordCNF S) : UnsatManyOneRed S where
  reduce := fun φ => R.map (encCNF φ)
  lenBound := R.lenBound
  timeBound := R.timeBound
  len_le := fun φ => R.map_len_le (encCNF φ)
  correct := fun φ hWF => by
    rw [← unsatWordCNF_encCNF_iff hWF, R.correct (encCNF φ)]

/-- Lifts any word-level reduction `satWordCNF ≤_m^p C` to a formula-level
`SatManyOneRed C` by composing with `encCNF`. -/
def SatManyOneRed.ofWordRed {C : Word → Bool}
    (R : PolyManyOneRed satWordCNF C) : SatManyOneRed C where
  reduce := fun φ => R.map (encCNF φ)
  lenBound := R.lenBound
  timeBound := R.timeBound
  len_le := fun φ => R.map_len_le (encCNF φ)
  correct := fun φ hWF => by
    rw [← satWordCNF_encCNF_iff hWF, R.correct (encCNF φ)]

/-! ## Section 6: Collision-Labeled Frontier Tracking & Duplicate-Label Pruning -/

/-- Auxiliary accumulator loop for oracle-free deduplication by label image `f`:
keeps the first element with each distinct label not already in `seen`. -/
def dedupByLabelAux {α β : Type} [DecidableEq β] (f : α → β) :
    List β → List α → List α
  | _, [] => []
  | seen, x :: xs =>
      let lbl := f x
      if lbl ∈ seen then
        dedupByLabelAux f seen xs
      else
        x :: dedupByLabelAux f (lbl :: seen) xs

/-- Deduplicates a frontier list `xs` by keeping the first representative of each
distinct label `f x`, without querying any oracle language `S`. -/
def dedupByLabel {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) : List α :=
  dedupByLabelAux f [] xs

/-- Every element of `dedupByLabelAux f seen xs` already belongs to `xs`. -/
private theorem mem_of_mem_dedupByLabelAux {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ (seen : List β) (xs : List α) {y : α}, y ∈ dedupByLabelAux f seen xs → y ∈ xs
  | _, [], _, hy => by cases hy
  | seen, x :: xs, y, hy => by
      simp only [dedupByLabelAux] at hy
      split at hy
      · exact List.mem_cons_of_mem x (mem_of_mem_dedupByLabelAux f seen xs hy)
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (mem_of_mem_dedupByLabelAux f (f x :: seen) xs hy')

/-- Every retained frontier element belongs to the original frontier `xs`. -/
theorem mem_of_mem_dedupByLabel {α β : Type} [DecidableEq β] (f : α → β)
    {xs : List α} {y : α} (hy : y ∈ dedupByLabel f xs) : y ∈ xs :=
  mem_of_mem_dedupByLabelAux f [] xs hy

/-- No element retained by `dedupByLabelAux f seen xs` has a label in `seen`. -/
private theorem label_not_mem_seen_of_mem_dedupByLabelAux {α β : Type} [DecidableEq β]
    (f : α → β) :
    ∀ (seen : List β) (xs : List α) {y : α},
      y ∈ dedupByLabelAux f seen xs → f y ∉ seen
  | _, [], _, hy => by cases hy
  | seen, x :: xs, y, hy => by
      simp only [dedupByLabelAux] at hy
      split at hy
      · exact label_not_mem_seen_of_mem_dedupByLabelAux f seen xs hy
      · rename_i hnot
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hnot
        · have hne := label_not_mem_seen_of_mem_dedupByLabelAux f (f x :: seen) xs hy'
          exact fun hmem => hne (List.mem_cons_of_mem (f x) hmem)

/-- The label images of `dedupByLabelAux f seen xs` are pairwise distinct. -/
private theorem dedupByLabelAux_map_nodup {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ (seen : List β) (xs : List α), ((dedupByLabelAux f seen xs).map f).Nodup
  | _, [] => by simp [dedupByLabelAux]
  | seen, x :: xs => by
      simp only [dedupByLabelAux]
      split
      · exact dedupByLabelAux_map_nodup f seen xs
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, dedupByLabelAux_map_nodup f (f x :: seen) xs⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨y, hy_mem, hy_eq⟩
        have hnot := label_not_mem_seen_of_mem_dedupByLabelAux f (f x :: seen) xs hy_mem
        rw [hy_eq] at hnot
        exact hnot List.mem_cons_self

/-- The label images of `dedupByLabel f xs` contain no duplicates. -/
theorem dedupByLabel_map_nodup {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) :
    ((dedupByLabel f xs).map f).Nodup :=
  dedupByLabelAux_map_nodup f [] xs

/-- Every element of `xs` either already had its label in `seen` or has a surviving
representative with the same label in `dedupByLabelAux f seen xs`. -/
private theorem dedupByLabelAux_covers {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ (seen : List β) (xs : List α) {x : α},
      x ∈ xs → f x ∈ seen ∨ ∃ y ∈ dedupByLabelAux f seen xs, f y = f x
  | _, [], _, hx => by cases hx
  | seen, a :: xs, x, hx => by
      simp only [dedupByLabelAux]
      split
      · rename_i hseen
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl hseen
        · exact dedupByLabelAux_covers f seen xs hx'
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inr ⟨x, List.mem_cons_self, rfl⟩
        · rcases dedupByLabelAux_covers f (f a :: seen) xs hx' with hmem | ⟨y, hy, heq⟩
          · rcases List.mem_cons.mp hmem with hfa | hseen
            · exact Or.inr ⟨a, List.mem_cons_self, hfa.symm⟩
            · exact Or.inl hseen
          · exact Or.inr ⟨y, List.mem_cons_of_mem a hy, heq⟩

/-- Every element `x ∈ xs` has a retained representative `y ∈ dedupByLabel f xs` with
the exact same label `f y = f x`. -/
theorem dedupByLabel_covers_images {α β : Type} [DecidableEq β] (f : α → β)
    {xs : List α} {x : α} (hx : x ∈ xs) :
    ∃ y ∈ dedupByLabel f xs, f y = f x := by
  rcases dedupByLabelAux_covers f [] xs hx with hmem | hrep
  · cases hmem
  · exact hrep

/-- Deduplication never increases list length. -/
private theorem dedupByLabelAux_length_le {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ (seen : List β) (xs : List α), (dedupByLabelAux f seen xs).length ≤ xs.length
  | _, [] => Nat.le_refl 0
  | seen, x :: xs => by
      simp only [dedupByLabelAux, List.length_cons]
      split
      · exact Nat.le_succ_of_le (dedupByLabelAux_length_le f seen xs)
      · exact Nat.succ_le_succ (dedupByLabelAux_length_le f (f x :: seen) xs)

/-- `dedupByLabel` never increases frontier length. -/
theorem dedupByLabel_length_le {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) :
    (dedupByLabel f xs).length ≤ xs.length :=
  dedupByLabelAux_length_le f [] xs

/-- **Two-Case Collision Soundness Lemma:** Under a reduction `UNSAT ≤_m^p S`, whenever two
well-formed subformulas `ψ₁, ψ₂` share the same label `f ψ₁ = f ψ₂`, they have identical
satisfiability status:
- if `S (f ψ₁) = true`, both are `UNSAT` (discarding `ψ₂` loses zero solutions);
- if `S (f ψ₁) = false`, `ψ₁` itself is `SAT` (keeping `ψ₁` preserves satisfiability). -/
theorem collision_preserves_sat_iff {S : Word → Bool} {f : CNFFormula → Word}
    (hred : ∀ ψ : CNFFormula, WellFormedCNF ψ → (IsUnsat ψ ↔ S (f ψ) = true))
    {ψ₁ ψ₂ : CNFFormula} (hWF₁ : WellFormedCNF ψ₁) (hWF₂ : WellFormedCNF ψ₂)
    (heq : f ψ₁ = f ψ₂) :
    (IsUnsat ψ₁ ↔ IsUnsat ψ₂) ∧ (IsSat ψ₁ ↔ IsSat ψ₂) := by
  have hu : IsUnsat ψ₁ ↔ IsUnsat ψ₂ := by
    rw [hred ψ₁ hWF₁, hred ψ₂ hWF₂, heq]
  refine ⟨hu, ?_⟩
  rw [← isSatDec_iff hWF₁, ← isSatDec_iff hWF₂]
  cases hd₁ : isSatDec ψ₁ <;> cases hd₂ : isSatDec ψ₂
  · simp
  · exfalso
    have hu₁ : IsUnsat ψ₁ := (isUnsat_iff_not_isSat ψ₁).mpr fun hs => by
      have ht := (isSatDec_iff hWF₁).mpr hs
      rw [hd₁] at ht
      cases ht
    exact (isUnsat_iff_not_isSat ψ₂).mp (hu.mp hu₁) ((isSatDec_iff hWF₂).mp hd₂)
  · exfalso
    have hu₂ : IsUnsat ψ₂ := (isUnsat_iff_not_isSat ψ₂).mpr fun hs => by
      have ht := (isSatDec_iff hWF₂).mpr hs
      rw [hd₂] at ht
      cases ht
    exact (isUnsat_iff_not_isSat ψ₁).mp (hu.mpr hu₂) ((isSatDec_iff hWF₁).mp hd₁)
  · simp

/-- **Fortune (1979) Duplicate-Label Pruning Soundness Lemma:**
Deduplicating any frontier `F` of well-formed CNF formulas by their `f`-image preserves
frontier satisfiability *exactly*, without ever querying membership in `S`. -/
theorem fortune79_duplicate_label_pruning
    {S : Word → Bool} {f : CNFFormula → Word}
    (hred : ∀ ψ : CNFFormula, WellFormedCNF ψ → (IsUnsat ψ ↔ S (f ψ) = true))
    (F : List CNFFormula) (hWF : ∀ ψ ∈ F, WellFormedCNF ψ) :
    (∃ ψ ∈ dedupByLabel f F, IsSat ψ) ↔ (∃ ψ ∈ F, IsSat ψ) := by
  constructor
  · rintro ⟨ψ, hmem, hsat⟩
    exact ⟨ψ, mem_of_mem_dedupByLabel f hmem, hsat⟩
  · rintro ⟨ψ, hmem, hsat⟩
    obtain ⟨ψ', hmem', heq⟩ := dedupByLabel_covers_images f hmem
    have hWF' : WellFormedCNF ψ' := hWF ψ' (mem_of_mem_dedupByLabel f hmem')
    have hsat' : IsSat ψ' :=
      ((collision_preserves_sat_iff hred hWF' (hWF ψ hmem) heq).2).mpr hsat
    exact ⟨ψ', hmem', hsat'⟩

/-- **Tree-Level Duplicate-Label Pruning:** At every depth `ℓ ≤ φ.numVars` of `satTree φ`,
deduplicating the level-`ℓ` frontier by `f`-image preserves satisfiability of `φ` exactly. -/
theorem fortune79_tree_frontier_pruning
    {S : Word → Bool} {f : CNFFormula → Word}
    (hred : ∀ ψ : CNFFormula, WellFormedCNF ψ → (IsUnsat ψ ↔ S (f ψ) = true))
    {φ : CNFFormula} (hWF : WellFormedCNF φ) {ℓ : Nat} (hle : ℓ ≤ φ.numVars) :
    (∃ ψ ∈ dedupByLabel f ((satTree φ).frontierAt ℓ), IsSat ψ) ↔ IsSat φ := by
  have hWF_front : ∀ ψ ∈ (satTree φ).frontierAt ℓ, WellFormedCNF ψ := by
    intro ψ hψ
    rw [satTree_frontierAt_eq hle, List.mem_map] at hψ
    rcases hψ with ⟨bs, _, rfl⟩
    exact wellFormedCNF_restrictPath hWF bs
  rw [fortune79_duplicate_label_pruning hred ((satTree φ).frontierAt ℓ) hWF_front]
  unfold satTree
  exact (satTree_sat_iff_exists_frontier_sat φ.numVars ℓ φ hle).symm

end PNP.Fortune79
