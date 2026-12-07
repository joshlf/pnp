/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Descriptive Logics (`FO`, `FO(DTC)`, `FO(TC)`, `FO(LFP)`, `FO(PFP)`) & Multi-Tape TMs

This module lays the logical and machine-theoretic foundations for formalizing Neil Immerman
(1987), *"Languages That Capture Complexity Classes"*, *SIAM Journal on Computing*
**16**(4):760–778 (`doi:10.1137/0216051`):

1. **Ordered Finite Binary Word Structures (`WordStruct n`):**
   - Represents a binary string `w : List Bool` of length `n` as the finite ordered structure on
     `Fin n` equipped with linear order `<`, endpoints `wordMin`/`wordMax`, successor `WordSucc`,
     and the unary input-bit predicate `InputBit`.
   - Provides De Bruijn level environments (`snocEnv`, `appendEnv`), computable quantification
     (`finAny`, `finAll`, `tupleAny`, `tupleAll`), lexicographic tuple coding (`lexIdx`/`ofLexIdx`),
     and relation bitmask coding (`relCode`) for elementary finite pigeonhole arguments.
2. **Reachability and Fixed-Point Semantics (`DTC`, `TC`, `LFP`, `PFP`):**
   - Defines exact deterministic transitive closure (`dtcReach`, following unique outgoing edges)
     and general transitive closure (`tcReach`) on `(Fin n)^k`, proving equivalence with
     reflexive-transitive closure (`Reach`).
   - Proves the finite Knaster–Tarski fixed-point theorem (`lfpFixpoint_isFixpoint`,
     `lfpFixpoint_least`) showing monotone operators converge in at most `n^k` stages, and the
     partial fixed-point convergence theorem (`pfpFixpoint_eq_of_fixpoint`,
     `pfpFixpoint_eq_empty_of_no_fixpoint`, `pfpFixpoint_eq_lfpFixpoint`) bounded by `2^(n^k)`.
3. **Descriptive Logic Syntax, Semantics, and Inclusion Hierarchy:**
   - Formalizes `FOForm`, `FODTCForm`, `FOTCForm`, and `FPForm` (with syntactic positivity
     `IsPosLFP` for `FO(LFP)` and unrestricted fixed points for `FO(PFP)`), proves monotonicity and
     antitonicity (`evalLFP_mono_anti`) and semantic coincidence (`evalLFP_eq_evalPFP`), and
     establishes the full hierarchy `FO ⊆ FO(DTC) ⊆ FO(TC) ⊆ FO(LFP) ⊆ FO(PFP)`
     (`imm87_descriptive_logic_hierarchy`).
   - Provides reusable `FO` finite-threshold and exact-word formulas (`sizeAtLeastForm`,
     `exactWordForm`, `smallWordsForm`).
4. **Concrete Multi-Tape Turing Machine Model (`DTM`, `NTM`, `InL`, `InNL`, `InP`, `InPSPACE`):**
   - Defines deterministic (`DTM`) and nondeterministic (`NTM`) multi-work-tape Turing machines
     with a read-only input tape, finite state witnesses (`FinStates`), exact step-by-step
     space/time execution (`DTM.Exec`, `NTM.Exec`), and the classes `InL`, `InNL`, `InP`,
     and `InPSPACE` over binary words `List Bool → Bool`.
-/

namespace PNP.Imm87FixedPointAndTCLogicCore

/-! ## Section 1: Ordered Finite Binary Word Structures & Tuple Utilities -/

/-- A binary decision language over finite bitstrings. -/
abbrev Lang := List Bool → Bool

/-- Ordered finite binary word structure on universe `Fin n` with built-in `<` and `bit`. -/
structure WordStruct (n : Nat) where
  -- Unary input-bit predicate `InputBit(i)` at position `i : Fin n`.
  bit : Fin n → Bool

/-- Converts a bitstring `w : List Bool` into its ordered finite word structure on `Fin w.length`. -/
def WordStruct.ofList (w : List Bool) : WordStruct w.length where
  bit i := w[i.val]'i.isLt

/-- Extracts the underlying bitstring of a word structure `S : WordStruct n`. -/
def WordStruct.toList {n : Nat} (S : WordStruct n) : List Bool :=
  List.ofFn S.bit

/-- Round-trip identity: converting `w` to a `WordStruct` and back recovers `w`. -/
@[simp] theorem WordStruct.toList_ofList (w : List Bool) :
    (WordStruct.ofList w).toList = w := by
  apply List.ext_getElem
  · simp [WordStruct.toList]
  · intro i h1 h2
    simp [WordStruct.toList, WordStruct.ofList]

/-- Round-trip identity: `WordStruct.ofList S.toList` has the same length and bits as `S`. -/
theorem WordStruct.bit_ofList_toList {n : Nat} (S : WordStruct n) (i : Fin n) :
    (WordStruct.ofList S.toList).bit ⟨i.val, by simp [WordStruct.toList, i.isLt]⟩ = S.bit i := by
  simp [WordStruct.ofList, WordStruct.toList]

/-- Minimum element `0` of a nonempty ordered universe `Fin n`. -/
def wordMin {n : Nat} (hn : 0 < n) : Fin n := ⟨0, hn⟩

/-- Maximum element `n - 1` of a nonempty ordered universe `Fin n`. -/
def wordMax {n : Nat} (hn : 0 < n) : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

/-- Immediate successor relation `y = x + 1` on the built-in linear order of `Fin n`. -/
def WordSucc {n : Nat} (x y : Fin n) : Prop := x.val + 1 = y.val

/-- Input-bit predicate on `WordStruct n`. -/
def InputBit {n : Nat} (S : WordStruct n) (i : Fin n) : Bool := S.bit i

/-- Empty variable assignment on `Fin n`. -/
def emptyEnv (n : Nat) : Fin 0 → Fin n := Fin.elim0

/-- Extends an `m`-variable assignment with a fresh variable at level `m`. -/
def snocEnv {n m : Nat} (env : Fin m → Fin n) (v : Fin n) : Fin (m + 1) → Fin n :=
  fun i => if h : i.val < m then env ⟨i.val, h⟩ else v

/-- Extends an `m`-variable assignment with a `k`-tuple of fresh variables at levels `m .. m+k-1`. -/
def appendEnv {n m k : Nat} (env : Fin m → Fin n) (u : Fin k → Fin n) : Fin (m + k) → Fin n :=
  fun i => if h : i.val < m then env ⟨i.val, h⟩ else u ⟨i.val - m, by omega⟩

/-- Lookup at an outer variable `< m` in `snocEnv env v`. -/
@[simp] theorem snocEnv_castSucc {n m : Nat} (env : Fin m → Fin n) (v : Fin n) (i : Fin m) :
    snocEnv env v i.castSucc = env i := by
  unfold snocEnv; simp [i.isLt]

/-- Lookup at the top level `Fin.last m` in `snocEnv env v`. -/
@[simp] theorem snocEnv_last {n m : Nat} (env : Fin m → Fin n) (v : Fin n) :
    snocEnv env v (Fin.last m) = v := by
  unfold snocEnv; simp

/-- Lookup at an outer index `< m` in `appendEnv env u`. -/
@[simp] theorem appendEnv_castAdd {n m k : Nat} (env : Fin m → Fin n) (u : Fin k → Fin n)
    (i : Fin m) : appendEnv env u (Fin.castAdd k i) = env i := by
  unfold appendEnv; simp [i.isLt]

/-- Lookup at a fresh suffix index `Fin.natAdd m j` in `appendEnv env u`. -/
@[simp] theorem appendEnv_natAdd {n m k : Nat} (env : Fin m → Fin n) (u : Fin k → Fin n)
    (j : Fin k) : appendEnv env u (Fin.natAdd m j) = u j := by
  unfold appendEnv
  have hnot : ¬ (m + j.val < m) := by omega
  simp only [Fin.natAdd, hnot, ↓reduceDIte]
  congr 1; exact Fin.ext (by simp)

/-- Extends a `k`-tuple at the front with head `v : Fin n`. -/
def consTuple {n k : Nat} (v : Fin n) (u : Fin k → Fin n) : Fin (k + 1) → Fin n :=
  Fin.cases v u

/-- Lookup at `0` in `consTuple v u` returns `v`. -/
@[simp] theorem consTuple_zero {n k : Nat} (v : Fin n) (u : Fin k → Fin n) :
    consTuple v u ⟨0, Nat.zero_lt_succ k⟩ = v := rfl

/-- Lookup at `i.succ` in `consTuple v u` returns `u i`. -/
@[simp] theorem consTuple_succ {n k : Nat} (v : Fin n) (u : Fin k → Fin n) (i : Fin k) :
    consTuple v u i.succ = u i := rfl

/-- Every `(k + 1)`-tuple decomposes as `consTuple` of its head and tail. -/
theorem consTuple_head_tail {n k : Nat} (u : Fin (k + 1) → Fin n) :
    consTuple (u ⟨0, Nat.zero_lt_succ k⟩) (fun i => u i.succ) = u := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

/-- Computable existential quantifier over `Fin n`. -/
def finAny : ∀ {n : Nat}, (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p ⟨0, Nat.zero_lt_succ n⟩ || finAny (fun i => p i.succ)

/-- Computable universal quantifier over `Fin n`. -/
def finAll : ∀ {n : Nat}, (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p ⟨0, Nat.zero_lt_succ n⟩ && finAll (fun i => p i.succ)

/-- `finAny p = true` iff some `i : Fin n` satisfies `p i = true`. -/
theorem finAny_eq_true : ∀ {n : Nat} (p : Fin n → Bool),
    finAny p = true ↔ ∃ i : Fin n, p i = true
  | 0, _ => ⟨by simp [finAny], fun ⟨i, _⟩ => i.elim0⟩
  | n + 1, p => by
    simp only [finAny, Bool.or_eq_true, finAny_eq_true]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact ⟨⟨0, Nat.zero_lt_succ n⟩, h⟩
      · exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      refine Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j, h⟩) i hi

/-- `finAll p = true` iff every `i : Fin n` satisfies `p i = true`. -/
theorem finAll_eq_true : ∀ {n : Nat} (p : Fin n → Bool),
    finAll p = true ↔ ∀ i : Fin n, p i = true
  | 0, _ => ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | n + 1, p => by
    simp only [finAll, Bool.and_eq_true, finAll_eq_true]
    constructor
    · rintro ⟨h0, hs⟩ i
      exact Fin.cases h0 hs i
    · intro h
      exact ⟨h ⟨0, Nat.zero_lt_succ n⟩, fun i => h i.succ⟩

/-- `finAny p = false` iff every `i : Fin n` satisfies `p i = false`. -/
theorem finAny_eq_false {n : Nat} (p : Fin n → Bool) :
    finAny p = false ↔ ∀ i : Fin n, p i = false := by
  constructor
  · intro h i
    cases hp : p i with
    | false => rfl
    | true =>
      have := (finAny_eq_true p).mpr ⟨i, hp⟩
      rw [h] at this; cases this
  · intro h
    cases ha : finAny p with
    | false => rfl
    | true =>
      obtain ⟨i, hi⟩ := (finAny_eq_true p).mp ha
      rw [h i] at hi; cases hi

/-- `finAll p = false` iff some `i : Fin n` satisfies `p i = false`. -/
theorem finAll_eq_false {n : Nat} (p : Fin n → Bool) :
    finAll p = false ↔ ∃ i : Fin n, p i = false := by
  constructor
  · intro h
    apply Classical.byContradiction; intro hnone
    have hall : ∀ i, p i = true := fun i => by
      cases hp : p i with
      | true => rfl
      | false => exact absurd ⟨i, hp⟩ hnone
    have := (finAll_eq_true p).mpr hall
    rw [h] at this; cases this
  · rintro ⟨i, hi⟩
    cases ha : finAll p with
    | false => rfl
    | true =>
      have := (finAll_eq_true p).mp ha i
      rw [hi] at this; cases this

/-- A `k`-tuple over `Fin n`. -/
abbrev Tuple (n k : Nat) := Fin k → Fin n

/-- A `k`-ary Boolean relation on `Fin n`. -/
abbrev Rel (n k : Nat) := Tuple n k → Bool

/-- Pointwise inclusion order `R₁ ⊆ R₂` on `k`-ary relations over `Fin n`. -/
def RelLe {n k : Nat} (R₁ R₂ : Rel n k) : Prop :=
  ∀ u, R₁ u = true → R₂ u = true

/-- Monotonicity of an operator `F : Rel n k → Rel n k` with respect to `RelLe`. -/
def MonoOp {n k : Nat} (F : Rel n k → Rel n k) : Prop :=
  ∀ R₁ R₂, RelLe R₁ R₂ → RelLe (F R₁) (F R₂)

/-- Computable equality test on `k`-tuples over `Fin n`. -/
def tupleEq {n k : Nat} (u v : Tuple n k) : Bool :=
  finAll (fun i => decide (u i = v i))

/-- `tupleEq u v = true` iff `u = v`. -/
@[simp] theorem tupleEq_eq_true {n k : Nat} (u v : Tuple n k) :
    tupleEq u v = true ↔ u = v := by
  simp only [tupleEq, finAll_eq_true, decide_eq_true_eq]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

/-- Computable existential quantifier over all `k`-tuples in `(Fin n)^k`. -/
def tupleAny (n : Nat) : ∀ (k : Nat), (Tuple n k → Bool) → Bool
  | 0, p => p Fin.elim0
  | k + 1, p => finAny (fun v => tupleAny n k (fun u => p (consTuple v u)))

/-- Computable universal quantifier over all `k`-tuples in `(Fin n)^k`. -/
def tupleAll (n : Nat) : ∀ (k : Nat), (Tuple n k → Bool) → Bool
  | 0, p => p Fin.elim0
  | k + 1, p => finAll (fun v => tupleAll n k (fun u => p (consTuple v u)))

/-- `tupleAny n k p = true` iff some `u : Tuple n k` satisfies `p u = true`. -/
theorem tupleAny_eq_true (n : Nat) : ∀ (k : Nat) (p : Tuple n k → Bool),
    tupleAny n k p = true ↔ ∃ u : Tuple n k, p u = true
  | 0, p => by
    constructor
    · intro h; exact ⟨Fin.elim0, h⟩
    · rintro ⟨u, hu⟩
      have hu' : u = Fin.elim0 := funext (fun i => i.elim0)
      rwa [hu'] at hu
  | k + 1, p => by
    simp only [tupleAny, finAny_eq_true, tupleAny_eq_true]
    constructor
    · rintro ⟨v, u, h⟩; exact ⟨consTuple v u, h⟩
    · rintro ⟨u, h⟩
      refine ⟨u ⟨0, Nat.zero_lt_succ k⟩, fun i => u i.succ, ?_⟩
      rwa [consTuple_head_tail]

/-- `tupleAll n k p = true` iff every `u : Tuple n k` satisfies `p u = true`. -/
theorem tupleAll_eq_true (n : Nat) : ∀ (k : Nat) (p : Tuple n k → Bool),
    tupleAll n k p = true ↔ ∀ u : Tuple n k, p u = true
  | 0, p => by
    constructor
    · intro h u
      have hu : u = Fin.elim0 := funext (fun i => i.elim0)
      rwa [hu]
    · intro h; exact h Fin.elim0
  | k + 1, p => by
    simp only [tupleAll, finAll_eq_true, tupleAll_eq_true]
    constructor
    · intro h u
      rw [← consTuple_head_tail u]
      exact h _ _
    · intro h v u; exact h (consTuple v u)

/-- Computable extensional equality test on `k`-ary relations over `Fin n`. -/
def relEq {n k : Nat} (R₁ R₂ : Rel n k) : Bool :=
  tupleAll n k (fun u => R₁ u == R₂ u)

/-- `relEq R₁ R₂ = true` iff `R₁ = R₂`. -/
@[simp] theorem relEq_eq_true {n k : Nat} (R₁ R₂ : Rel n k) :
    relEq R₁ R₂ = true ↔ R₁ = R₂ := by
  simp only [relEq, tupleAll_eq_true, beq_iff_eq]
  exact ⟨fun h => funext h, fun h u => congrFun h u⟩

/-- Counts elements of `Fin n` satisfying `p`. -/
def finCount : ∀ {n : Nat}, (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p => (if p ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + finCount (fun i => p i.succ)

private def sumFinNat : ∀ {m : Nat}, (Fin m → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => f ⟨0, Nat.zero_lt_succ m⟩ + sumFinNat (fun i => f i.succ)

private theorem sumFinNat_le_mul : ∀ {m B : Nat} (f : Fin m → Nat),
    (∀ i, f i ≤ B) → sumFinNat f ≤ m * B
  | 0, _, _, _ => by simp [sumFinNat]
  | m + 1, B, f, hf => by
    simp only [sumFinNat, Nat.succ_mul]
    have h0 := hf ⟨0, Nat.zero_lt_succ m⟩
    have hr := sumFinNat_le_mul (fun i => f i.succ) (fun i => hf i.succ)
    omega

private theorem sumFinNat_le_sumFinNat : ∀ {m : Nat} (f g : Fin m → Nat),
    (∀ i, f i ≤ g i) → sumFinNat f ≤ sumFinNat g
  | 0, _, _, _ => Nat.le_refl 0
  | m + 1, f, g, h =>
    Nat.add_le_add (h ⟨0, Nat.zero_lt_succ m⟩)
      (sumFinNat_le_sumFinNat (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ))

private theorem sumFinNat_lt_of_exists_lt : ∀ {m : Nat} (f g : Fin m → Nat),
    (∀ i, f i ≤ g i) → (∃ i, f i < g i) → sumFinNat f < sumFinNat g
  | 0, _, _, _, ⟨i, _⟩ => i.elim0
  | m + 1, f, g, hle, ⟨i, hlt⟩ => by
    refine Fin.cases ?_ ?_ i hlt
    · intro h0
      have hr := sumFinNat_le_sumFinNat (fun j => f j.succ) (fun j => g j.succ) (fun j => hle j.succ)
      change f 0 + sumFinNat (fun j => f j.succ) < g 0 + sumFinNat (fun j => g j.succ)
      omega
    · intro j hj
      have h0 := hle ⟨0, Nat.zero_lt_succ m⟩
      have hr := sumFinNat_lt_of_exists_lt (fun k => f k.succ) (fun k => g k.succ)
        (fun k => hle k.succ) ⟨j, hj⟩
      simp only [sumFinNat]; omega

/-- Computable cardinality of a `k`-ary relation `R : Rel n k` (via `sumFinNat`). -/
def relSize (n : Nat) : ∀ {k : Nat}, Rel n k → Nat
  | 0, R => if R Fin.elim0 then 1 else 0
  | _ + 1, R => sumFinNat (fun v => relSize n (fun u => R (consTuple v u)))

/-- Any `k`-ary relation on `Fin n` has cardinality at most `n ^ k`. -/
theorem relSize_le_pow (n : Nat) : ∀ {k : Nat} (R : Rel n k), relSize n R ≤ n ^ k
  | 0, R => by
    simp only [relSize, Nat.pow_zero]
    cases R Fin.elim0 <;> decide
  | k + 1, R => by
    simp only [relSize, Nat.pow_succ, Nat.mul_comm (n ^ k) n]
    exact sumFinNat_le_mul _ (fun v => relSize_le_pow n _)

/-- Pointwise inclusion `R₁ ⊆ R₂` implies `relSize n R₁ ≤ relSize n R₂`. -/
theorem relSize_mono (n : Nat) : ∀ {k : Nat} {R₁ R₂ : Rel n k},
    RelLe R₁ R₂ → relSize n R₁ ≤ relSize n R₂
  | 0, R₁, R₂, h => by
    simp only [relSize]
    cases h1 : R₁ Fin.elim0 with
    | false => simp
    | true => rw [h Fin.elim0 h1]; simp
  | k + 1, R₁, R₂, h =>
    sumFinNat_le_sumFinNat _ _ (fun v => relSize_mono n (fun u hu => h (consTuple v u) hu))

/-- Strict inclusion `R₁ ⊊ R₂` strictly increases `relSize`. -/
theorem relSize_lt_of_strict (n : Nat) : ∀ {k : Nat} {R₁ R₂ : Rel n k},
    RelLe R₁ R₂ → (∃ u, R₁ u = false ∧ R₂ u = true) → relSize n R₁ < relSize n R₂
  | 0, R₁, R₂, _, ⟨u, h1, h2⟩ => by
    have hu : u = Fin.elim0 := funext (fun i => i.elim0)
    rw [hu] at h1 h2
    simp [relSize, h1, h2]
  | k + 1, R₁, R₂, hle, ⟨u, h1, h2⟩ => by
    refine sumFinNat_lt_of_exists_lt _ _
      (fun v => relSize_mono n (fun w hw => hle (consTuple v w) hw)) ?_
    refine ⟨u ⟨0, Nat.zero_lt_succ k⟩, relSize_lt_of_strict n
      (fun w hw => hle (consTuple _ w) hw) ⟨fun i => u i.succ, ?_, ?_⟩⟩
    · rwa [consTuple_head_tail]
    · rwa [consTuple_head_tail]

/-- Little-endian base-`n` lexicographic index of a `k`-tuple `u : Tuple n k`. -/
def lexIdx {n : Nat} : ∀ {k : Nat}, Tuple n k → Nat
  | 0, _ => 0
  | k + 1, u => (u ⟨0, Nat.zero_lt_succ k⟩).val + n * lexIdx (fun i => u i.succ)

/-- `lexIdx u < n ^ k` whenever `n > 0` or `k = 0`. -/
theorem lexIdx_lt {n : Nat} : ∀ {k : Nat} (u : Tuple n k), lexIdx u < n ^ k
  | 0, _ => by simp [lexIdx]
  | k + 1, u => by
    have h0 : (u ⟨0, Nat.zero_lt_succ k⟩).val < n := (u ⟨0, Nat.zero_lt_succ k⟩).isLt
    have hr : lexIdx (fun i => u i.succ) < n ^ k := lexIdx_lt (fun i => u i.succ)
    simp only [lexIdx, Nat.pow_succ, Nat.mul_comm (n ^ k) n]
    have h1 : lexIdx (fun i => u i.succ) + 1 ≤ n ^ k := hr
    have h2 : n * (lexIdx (fun i => u i.succ) + 1) ≤ n * n ^ k := Nat.mul_le_mul_left n h1
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega

/-- Decodes a natural number `idx` back into a `k`-tuple over `Fin n` (for `0 < n`). -/
def ofLexIdx (n : Nat) (hn : 0 < n) : ∀ (k : Nat), Nat → Tuple n k
  | 0, _ => Fin.elim0
  | k + 1, idx => consTuple ⟨idx % n, Nat.mod_lt idx hn⟩ (ofLexIdx n hn k (idx / n))

/-- Left inverse: `ofLexIdx n hn k (lexIdx u) = u`. -/
theorem ofLexIdx_lexIdx {n : Nat} (hn : 0 < n) : ∀ {k : Nat} (u : Tuple n k),
    ofLexIdx n hn k (lexIdx u) = u
  | 0, u => funext (fun i => i.elim0)
  | k + 1, u => by
    simp only [lexIdx, ofLexIdx]
    have h0 : (u ⟨0, Nat.zero_lt_succ k⟩).val < n := (u ⟨0, Nat.zero_lt_succ k⟩).isLt
    have hmod : ((u ⟨0, Nat.zero_lt_succ k⟩).val + n * lexIdx (fun i => u i.succ)) % n =
        (u ⟨0, Nat.zero_lt_succ k⟩).val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have hdiv : ((u ⟨0, Nat.zero_lt_succ k⟩).val + n * lexIdx (fun i => u i.succ)) / n =
        lexIdx (fun i => u i.succ) := by
      rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h0, Nat.zero_add]
    rw [hdiv]
    have hfst : (⟨((u ⟨0, Nat.zero_lt_succ k⟩).val + n * lexIdx (fun i => u i.succ)) % n,
        Nat.mod_lt _ hn⟩ : Fin n) = u ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hmod
    rw [hfst, ofLexIdx_lexIdx hn (fun i => u i.succ), consTuple_head_tail]

/-- Right inverse: `lexIdx (ofLexIdx n hn k idx) = idx` for `idx < n ^ k`. -/
theorem lexIdx_ofLexIdx {n : Nat} (hn : 0 < n) : ∀ {k : Nat} {idx : Nat},
    idx < n ^ k → lexIdx (ofLexIdx n hn k idx) = idx
  | 0, idx, h => by simp only [Nat.pow_zero] at h; simp [lexIdx]; omega
  | k + 1, idx, h => by
    simp only [ofLexIdx, lexIdx, consTuple_zero, consTuple_succ]
    have hdiv_lt : idx / n < n ^ k := by
      rw [Nat.div_lt_iff_lt_mul hn]
      simpa [Nat.pow_succ] using h
    rw [lexIdx_ofLexIdx hn hdiv_lt]
    have hdm := Nat.div_add_mod idx n
    omega

/-- Injectivity of `lexIdx` on `Tuple n k`. -/
theorem lexIdx_injective {n k : Nat} {u v : Tuple n k} (h : lexIdx u = lexIdx v) : u = v := by
  cases k with
  | zero => exact funext (fun i => i.elim0)
  | succ k' =>
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (u ⟨0, Nat.zero_lt_succ k'⟩).isLt
    have h' := congrArg (ofLexIdx n hn (k' + 1)) h
    rwa [ofLexIdx_lexIdx hn u, ofLexIdx_lexIdx hn v] at h'

private def bitsCode : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | m + 1, f => (if f m then 2 ^ m else 0) + bitsCode m f

private theorem bitsCode_lt : ∀ (m : Nat) (f : Nat → Bool), bitsCode m f < 2 ^ m
  | 0, _ => by simp [bitsCode]
  | m + 1, f => by
    have ih := bitsCode_lt m f
    simp only [bitsCode, Nat.pow_succ]
    cases f m <;> simp <;> omega

private theorem bitsCode_eq_iff : ∀ (m : Nat) (f g : Nat → Bool),
    bitsCode m f = bitsCode m g ↔ ∀ i < m, f i = g i
  | 0, _, _ => ⟨fun _ _ hi => absurd hi (Nat.not_lt_zero _), fun _ => rfl⟩
  | m + 1, f, g => by
    have hf := bitsCode_lt m f
    have hg := bitsCode_lt m g
    constructor
    · intro h i hi
      simp only [bitsCode] at h
      have hm : f m = g m := by
        cases hfm : f m <;> cases hgm : g m <;> simp [hfm, hgm] at h <;> try rfl
        all_goals omega
      rw [hm] at h
      have hrest : bitsCode m f = bitsCode m g := by omega
      by_cases hil : i < m
      · exact (bitsCode_eq_iff m f g).mp hrest i hil
      · have : i = m := by omega
        subst this; exact hm
    · intro h
      simp only [bitsCode, h m (Nat.lt_succ_self m)]
      rw [(bitsCode_eq_iff m f g).mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))]

/-- Canonical bitmask encoding of a `k`-ary relation `R : Rel n k` into `Nat < 2 ^ (n ^ k)`. -/
def relCode {n k : Nat} (R : Rel n k) : Nat :=
  if h : 0 < n then
    bitsCode (n ^ k) (fun i => R (ofLexIdx n h k i))
  else
    match k with
    | 0 => if R Fin.elim0 then 1 else 0
    | _ + 1 => 0

/-- Every `k`-ary relation on `Fin n` has bitmask code strictly below `2 ^ (n ^ k)`. -/
theorem relCode_lt {n k : Nat} (R : Rel n k) : relCode R < 2 ^ (n ^ k) := by
  unfold relCode
  split
  · exact bitsCode_lt _ _
  · next h0 =>
    cases k with
    | zero =>
      simp only [Nat.pow_zero]
      cases R Fin.elim0 <;> decide
    | succ k' =>
      have hn : n = 0 := by omega
      subst hn; simp

/-- `relCode` is injective on `Rel n k`. -/
theorem relCode_injective {n k : Nat} {R₁ R₂ : Rel n k} (h : relCode R₁ = relCode R₂) :
    R₁ = R₂ := by
  unfold relCode at h
  split at h
  · next hn =>
    have hall := (bitsCode_eq_iff (n ^ k) _ _).mp h
    funext u
    have hi := hall (lexIdx u) (lexIdx_lt u)
    rwa [ofLexIdx_lexIdx hn u] at hi
  · next h0 =>
    cases k with
    | zero =>
      funext u
      have hu : u = Fin.elim0 := funext (fun i => i.elim0)
      subst hu
      cases h1 : R₁ Fin.elim0 <;> cases h2 : R₂ Fin.elim0 <;> simp [h1, h2] at h ⊢
    | succ k' =>
      funext u
      have hn : n = 0 := by omega
      subst hn
      exact (u ⟨0, Nat.zero_lt_succ k'⟩).elim0

/-- Elementary pigeonhole principle on `Nat`: any map from `{0..N-1}` into `{0..M-1}` with `M < N`
has a collision `i < j < N` with `f i = f j`. -/
theorem nat_pigeonhole : ∀ {M N : Nat} (f : Nat → Nat),
    (∀ i < N, f i < M) → M < N → ∃ i j, i < j ∧ j < N ∧ f i = f j
  | 0, N, f, hf, hMN => absurd (hf 0 hMN) (Nat.not_lt_zero _)
  | M + 1, N, f, hf, hMN => by
    by_cases hhit : ∃ a < N, f a = M
    · obtain ⟨a, haN, hfa⟩ := hhit
      by_cases hhit2 : ∃ b < N, b ≠ a ∧ f b = M
      · obtain ⟨b, hbN, hne, hfb⟩ := hhit2
        by_cases hlt : a < b
        · exact ⟨a, b, hlt, hbN, hfa.trans hfb.symm⟩
        · exact ⟨b, a, by omega, haN, hfb.trans hfa.symm⟩
      · let g : Nat → Nat := fun i => if i < a then f i else f (i + 1)
        have hg : ∀ i < N - 1, g i < M := fun i hi => by
          dsimp only [g]
          by_cases hia : i < a
          · simp only [hia, ↓reduceIte]
            have hlt := hf i (by omega)
            have hne : f i ≠ M := fun heq => hhit2 ⟨i, by omega, by omega, heq⟩
            omega
          · simp only [hia, ↓reduceIte]
            have hlt := hf (i + 1) (by omega)
            have hne : f (i + 1) ≠ M := fun heq => hhit2 ⟨i + 1, by omega, by omega, heq⟩
            omega
        obtain ⟨i, j, hij, hj, heq⟩ := nat_pigeonhole (M := M) (N := N - 1) g hg (by omega)
        dsimp only [g] at heq
        by_cases hia : i < a <;> by_cases hja : j < a
        · simp only [hia, hja, ↓reduceIte] at heq; exact ⟨i, j, hij, by omega, heq⟩
        · simp only [hia, hja, ↓reduceIte] at heq; exact ⟨i, j + 1, by omega, by omega, heq⟩
        · omega
        · simp only [hia, hja, ↓reduceIte] at heq; exact ⟨i + 1, j + 1, by omega, by omega, heq⟩
    · exact nat_pigeonhole (M := M) (N := N) f
        (fun i hi => by
          have hlt := hf i hi
          have hne : f i ≠ M := fun heq => hhit ⟨i, hi, heq⟩
          omega) (by omega)

/-! ## Section 2: Reachability (`DTC`, `TC`) and Fixed-Point Operators (`LFP`, `PFP`) -/

/-- Reflexive-transitive closure of a binary relation `E`. -/
inductive Reach {α : Type} (E : α → α → Prop) : α → α → Prop where
  | refl (x : α) : Reach E x x
  | step {x y z : α} : E x y → Reach E y z → Reach E x z

/-- Transitivity of `Reach`. -/
theorem Reach.trans {α : Type} {E : α → α → Prop} {x y z : α}
    (h1 : Reach E x y) (h2 : Reach E y z) : Reach E x z := by
  induction h1 with
  | refl _ => exact h2
  | step he _ ih => exact Reach.step he (ih h2)

/-- Right-append step for `Reach`. -/
theorem Reach.snoc {α : Type} {E : α → α → Prop} {x y z : α}
    (h1 : Reach E x y) (h2 : E y z) : Reach E x z :=
  h1.trans (Reach.step h2 (Reach.refl z))

/-- Bounded-length reachability: `x` reaches `y` in at most `d` `E`-steps. -/
def ReachLe {α : Type} (E : α → α → Prop) : Nat → α → α → Prop
  | 0, x, y => x = y
  | d + 1, x, y => ReachLe E d x y ∨ ∃ z, ReachLe E d x z ∧ E z y

/-- Bounded-length reachability implies `Reach`. -/
theorem reach_of_reachLe {α : Type} {E : α → α → Prop} : ∀ {d : Nat} {x y : α},
    ReachLe E d x y → Reach E x y
  | 0, _, _, h => h ▸ Reach.refl _
  | _ + 1, _, _, Or.inl h => reach_of_reachLe h
  | _ + 1, _, _, Or.inr ⟨_, hz, he⟩ => (reach_of_reachLe hz).snoc he

/-- Monotonicity of `ReachLe` in the step bound `d`. -/
theorem reachLe_mono {α : Type} {E : α → α → Prop} {d₁ d₂ : Nat} (hle : d₁ ≤ d₂)
    {x y : α} (h : ReachLe E d₁ x y) : ReachLe E d₂ x y := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

/-- Exact-length path `x = v_0 → v_1 → ⋯ → v_d = y`. -/
def ExactPath {α : Type} (E : α → α → Prop) : Nat → α → α → Prop
  | 0, x, y => x = y
  | d + 1, x, y => ∃ z, E x z ∧ ExactPath E d z y

private theorem exactPath_of_reach {α : Type} {E : α → α → Prop} {x y : α}
    (h : Reach E x y) : ∃ d, ExactPath E d x y := by
  induction h with
  | refl _ => exact ⟨0, rfl⟩
  | step he _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, _, he, hd⟩

private theorem reachLe_of_exactPath {α : Type} {E : α → α → Prop} : ∀ {d : Nat} {x y : α},
    ExactPath E d x y → ReachLe E d x y
  | 0, _, _, h => h
  | d + 1, x, y, h => by
    -- Split off the last edge
    have hsplit : ∀ {k : Nat} {a b : α}, ExactPath E (k + 1) a b →
        ∃ c, ExactPath E k a c ∧ E c b := by
      intro k
      induction k with
      | zero =>
        intro a b ⟨c, hac, hcb⟩
        exact ⟨a, rfl, hcb ▸ hac⟩
      | succ k' ih =>
        intro a b ⟨w, haw, hwb⟩
        obtain ⟨c, hwc, hcb⟩ := ih hwb
        exact ⟨c, ⟨w, haw, hwc⟩, hcb⟩
    obtain ⟨c, hac, hcb⟩ := hsplit h
    exact Or.inr ⟨c, reachLe_of_exactPath hac, hcb⟩

private theorem exactPath_vertices {α : Type} {E : α → α → Prop} : ∀ {d : Nat} {x y : α},
    ExactPath E d x y → ∃ f : Nat → α, f 0 = x ∧ f d = y ∧ ∀ i < d, E (f i) (f (i + 1))
  | 0, x, _, h => ⟨fun _ => x, rfl, h, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | d + 1, x, _, ⟨z, hxz, hzy⟩ => by
    obtain ⟨f, hf0, hfd, hstep⟩ := exactPath_vertices hzy
    refine ⟨fun i => match i with | 0 => x | i + 1 => f i, rfl, hfd, fun i hi => ?_⟩
    cases i with
    | zero => simpa [hf0] using hxz
    | succ i' => exact hstep i' (by omega)

private theorem exactPath_of_vertices {α : Type} {E : α → α → Prop} (f : Nat → α) :
    ∀ {a b : Nat}, a ≤ b → (∀ i, a ≤ i → i < b → E (f i) (f (i + 1))) →
      ExactPath E (b - a) (f a) (f b)
  | a, b, hle, hstep => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_sub_cancel_left]
    clear hle
    induction d generalizing a with
    | zero => rfl
    | succ d' ih =>
      have h1 : E (f a) (f (a + 1)) := hstep a (Nat.le_refl a) (by omega)
      have h2 := ih (a + 1) (fun i hi1 hi2 => hstep i (by omega) (by omega))
      rw [show a + 1 + d' = a + (d' + 1) by omega] at h2
      exact ⟨f (a + 1), h1, h2⟩

private theorem exactPath_trans {α : Type} {E : α → α → Prop} : ∀ {d₁ d₂ : Nat} {x y z : α},
    ExactPath E d₁ x y → ExactPath E d₂ y z → ExactPath E (d₁ + d₂) x z
  | 0, d₂, _, _, _, h1, h2 => by rw [Nat.zero_add]; exact h1 ▸ h2
  | d₁ + 1, d₂, _, _, _, ⟨w, hxw, hwy⟩, hyz => by
    rw [Nat.succ_add]; exact ⟨w, hxw, exactPath_trans hwy hyz⟩

/-- On `(Fin n)^k`, any reachable pair is connected by a path of length at most `n ^ k`. -/
theorem reach_iff_reachLe_pow {n k : Nat} (E : Tuple n k → Tuple n k → Prop)
    (s t : Tuple n k) : Reach E s t ↔ ReachLe E (n ^ k) s t := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := exactPath_of_reach h
    suffices hshort : ∀ d, ExactPath E d s t → ∃ d' ≤ n ^ k, ExactPath E d' s t by
      obtain ⟨d', hd', hp⟩ := hshort d hd
      exact reachLe_mono hd' (reachLe_of_exactPath hp)
    intro d0
    induction d0 using Nat.strongRecOn with
    | ind d0 ih =>
      intro hp
      by_cases hle : d0 ≤ n ^ k
      · exact ⟨d0, hle, hp⟩
      · obtain ⟨f, hf0, hfd, hstep⟩ := exactPath_vertices hp
        obtain ⟨i, j, hij, hj, heq⟩ := nat_pigeonhole (M := n ^ k) (N := d0 + 1)
          (fun m => lexIdx (f m)) (fun m _ => lexIdx_lt (f m)) (by omega)
        have hfij : f i = f j := lexIdx_injective heq
        have hp1 : ExactPath E (i - 0) (f 0) (f i) :=
          exactPath_of_vertices f (Nat.zero_le i) (fun m _ hm => hstep m (by omega))
        have hp2 : ExactPath E (d0 - j) (f j) (f d0) :=
          exactPath_of_vertices f (by omega) (fun m _ hm => hstep m hm)
        rw [hf0, Nat.sub_zero] at hp1
        rw [← hfij, hfd] at hp2
        exact ih (i + (d0 - j)) (by omega) (exactPath_trans hp1 hp2)
  · exact reach_of_reachLe

/-- Deterministic sub-relation `E_det(u, v) ↔ E(u, v) ∧ ∀ w, E(u, w) → w = v`. -/
def detEdge {n k : Nat} (E : Tuple n k → Tuple n k → Bool) (u v : Tuple n k) : Bool :=
  E u v && tupleAll n k (fun w => !E u w || tupleEq w v)

/-- Specification of `detEdge`. -/
theorem detEdge_eq_true {n k : Nat} (E : Tuple n k → Tuple n k → Bool) (u v : Tuple n k) :
    detEdge E u v = true ↔ E u v = true ∧ ∀ w, E u w = true → w = v := by
  simp only [detEdge, Bool.and_eq_true, tupleAll_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', tupleEq_eq_true]
  constructor
  · rintro ⟨huv, hall⟩
    refine ⟨huv, fun w hw => ?_⟩
    rcases hall w with hfalse | heq
    · rw [hw] at hfalse; cases hfalse
    · exact heq
  · rintro ⟨huv, hall⟩
    refine ⟨huv, fun w => ?_⟩
    cases h : E u w with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hall w h)

/-- Single BFS/closure step for `tcReach`: adds all `E`-successors of current reachable set `R`. -/
def tcStep {n k : Nat} (E : Tuple n k → Tuple n k → Bool) (R : Rel n k) : Rel n k :=
  fun u => R u || tupleAny n k (fun v => R v && E v u)

/-- Iterates an operator `F : Rel n k → Rel n k` starting from `R₀` for `t` steps. -/
def iterFrom {α : Type} (F : α → α) : Nat → α → α
  | 0, x => x
  | t + 1, x => F (iterFrom F t x)

/-- `iterFrom (tcStep E) d (tupleEq s) u = true` iff `s` reaches `u` in at most `d` `E`-steps. -/
theorem tcStep_iter_iff {n k : Nat} (E : Tuple n k → Tuple n k → Bool) (s : Tuple n k) :
    ∀ (d : Nat) (u : Tuple n k),
      iterFrom (tcStep E) d (fun x => tupleEq s x) u = true ↔
        ReachLe (fun a b => E a b = true) d s u
  | 0, u => by simp [iterFrom, ReachLe]
  | d + 1, u => by
    simp only [iterFrom, tcStep, Bool.or_eq_true, tupleAny_eq_true, Bool.and_eq_true,
      tcStep_iter_iff E s d, ReachLe]

/-- Computable transitive closure `TC(E)(s, t)` on `(Fin n)^k`. -/
def tcReach {n k : Nat} (E : Tuple n k → Tuple n k → Bool) (s t : Tuple n k) : Bool :=
  iterFrom (tcStep E) (n ^ k) (fun x => tupleEq s x) t

/-- `tcReach E s t = true` iff `t` is reachable from `s` along `E`. -/
theorem tcReach_eq_true {n k : Nat} (E : Tuple n k → Tuple n k → Bool) (s t : Tuple n k) :
    tcReach E s t = true ↔ Reach (fun a b => E a b = true) s t := by
  rw [tcReach, tcStep_iter_iff, ← reach_iff_reachLe_pow]

/-- Computable deterministic transitive closure `DTC(E)(s, t)` on `(Fin n)^k`. -/
def dtcReach {n k : Nat} (E : Tuple n k → Tuple n k → Bool) (s t : Tuple n k) : Bool :=
  tcReach (detEdge E) s t

/-- `dtcReach E s t = true` iff `t` is reachable from `s` along the deterministic sub-relation
`detEdge E`. -/
theorem dtcReach_eq_true {n k : Nat} (E : Tuple n k → Tuple n k → Bool) (s t : Tuple n k) :
    dtcReach E s t = true ↔ Reach (fun a b => detEdge E a b = true) s t :=
  tcReach_eq_true (detEdge E) s t

/-- Stage `t` of fixed-point iteration starting from the empty relation `fun _ => false`. -/
def iterOp {n k : Nat} (F : Rel n k → Rel n k) (t : Nat) : Rel n k :=
  iterFrom F t (fun _ => false)

/-- Once `iterOp F t` hits a fixed point, all later stages remain equal to it. -/
theorem iterOp_stable {n k : Nat} {F : Rel n k → Rel n k} {t : Nat}
    (hfix : F (iterOp F t) = iterOp F t) : ∀ r, iterOp F (t + r) = iterOp F t
  | 0 => rfl
  | r + 1 => by
    show F (iterOp F (t + r)) = iterOp F t
    rw [iterOp_stable hfix r, hfix]

/-- For a monotone operator `F`, stages form an ascending chain `iterOp F t ⊆ iterOp F (t + 1)`. -/
theorem iterOp_chain {n k : Nat} {F : Rel n k → Rel n k} (hMono : MonoOp F) :
    ∀ t, RelLe (iterOp F t) (iterOp F (t + 1))
  | 0 => fun _ h => by simp [iterOp, iterFrom] at h
  | t + 1 => hMono _ _ (iterOp_chain hMono t)

/-- Monotone stagewise inclusion: `iterOp F t ⊆ X` whenever `F X ⊆ X`. -/
theorem iterOp_le_prefixed {n k : Nat} {F : Rel n k → Rel n k} (hMono : MonoOp F)
    {X : Rel n k} (hX : RelLe (F X) X) : ∀ t, RelLe (iterOp F t) X
  | 0 => fun _ h => by simp [iterOp, iterFrom] at h
  | t + 1 => fun u hu => hX u (hMono _ _ (iterOp_le_prefixed hMono hX t) u hu)

/-- Least fixed point `lfpFixpoint F := iterOp F (n ^ k)` of an operator on `Rel n k`. -/
def lfpFixpoint {n k : Nat} (F : Rel n k → Rel n k) : Rel n k :=
  iterOp F (n ^ k)

private theorem relLe_and_ne_implies_strict {n k : Nat} {R₁ R₂ : Rel n k}
    (hle : RelLe R₁ R₂) (hne : R₁ ≠ R₂) : ∃ u, R₁ u = false ∧ R₂ u = true := by
  apply Classical.byContradiction; intro hnone
  apply hne; funext u
  cases h1 : R₁ u with
  | true => exact (hle u h1).symm
  | false =>
    cases h2 : R₂ u with
    | false => rfl
    | true => exact absurd ⟨u, h1, h2⟩ hnone

/-- **Finite Knaster–Tarski Convergence (`≤ n^k` stages):** every monotone operator `F` on
`(Fin n)^k` stabilizes by stage `n^k`, so `lfpFixpoint F` is a fixed point. -/
theorem lfpFixpoint_isFixpoint {n k : Nat} {F : Rel n k → Rel n k} (hMono : MonoOp F) :
    F (lfpFixpoint F) = lfpFixpoint F := by
  suffices hEx : ∃ t ≤ n ^ k, F (iterOp F t) = iterOp F t by
    obtain ⟨t, ht, hfix⟩ := hEx
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ht
    unfold lfpFixpoint
    rw [hr, iterOp_stable hfix r, hfix]
  apply Classical.byContradiction; intro hno
  have hstrict : ∀ t ≤ n ^ k, relSize n (iterOp F t) < relSize n (iterOp F (t + 1)) := fun t ht => by
    have hne : iterOp F t ≠ iterOp F (t + 1) := fun heq => hno ⟨t, ht, heq.symm⟩
    exact relSize_lt_of_strict n (iterOp_chain hMono t)
      (relLe_and_ne_implies_strict (iterOp_chain hMono t) hne)
  have hge : ∀ t ≤ n ^ k + 1, t ≤ relSize n (iterOp F t) := by
    intro t
    induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := hstrict t (by omega)
      omega
  have hbig := hge (n ^ k + 1) (Nat.le_refl _)
  have hcap := relSize_le_pow n (iterOp F (n ^ k + 1))
  omega

/-- **Knaster–Tarski Leastness:** `lfpFixpoint F ⊆ X` for every pre-fixed point `F X ⊆ X`. -/
theorem lfpFixpoint_least {n k : Nat} {F : Rel n k → Rel n k} (hMono : MonoOp F)
    {X : Rel n k} (hX : RelLe (F X) X) : RelLe (lfpFixpoint F) X :=
  iterOp_le_prefixed hMono hX (n ^ k)

/-- All stages `t ≥ n ^ k` of a monotone operator equal `lfpFixpoint F`. -/
theorem iterOp_eq_lfp_of_ge {n k : Nat} {F : Rel n k → Rel n k} (hMono : MonoOp F)
    {t : Nat} (ht : n ^ k ≤ t) : iterOp F t = lfpFixpoint F := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact iterOp_stable (lfpFixpoint_isFixpoint hMono) r

/-- Partial fixed point `pfpFixpoint F`: converges within `2^(n^k)` stages if a fixed point is
ever reached, and returns the empty relation `fun _ => false` if the iteration diverges. -/
def pfpFixpoint {n k : Nat} (F : Rel n k → Rel n k) : Rel n k :=
  let R := iterOp F (2 ^ (n ^ k))
  if relEq (F R) R then R else fun _ => false

private theorem iterOp_add_period {n k : Nat} (F : Rel n k → Rel n k) {i p : Nat}
    (hper : iterOp F (i + p) = iterOp F i) : ∀ r, iterOp F (i + r * p) = iterOp F i
  | 0 => by simp
  | r + 1 => by
    have hshift : ∀ m, iterOp F (i + p + m) = iterOp F (i + m) := fun m => by
      induction m with
      | zero => exact hper
      | succ m ih =>
        show F (iterOp F (i + p + m)) = F (iterOp F (i + m))
        rw [ih]
    calc iterOp F (i + (r + 1) * p)
        = iterOp F (i + p + r * p) := by congr 1; rw [Nat.succ_mul]; omega
      _ = iterOp F (i + r * p) := hshift (r * p)
      _ = iterOp F i := iterOp_add_period F hper r

/-- **Partial Fixed-Point Convergence (`≤ 2^(n^k)` stages):** if `iterOp F` EVER reaches a fixed
point at any stage `t : Nat`, then `pfpFixpoint F = iterOp F t`. -/
theorem pfpFixpoint_eq_of_fixpoint {n k : Nat} {F : Rel n k → Rel n k} {t : Nat}
    (hfix : F (iterOp F t) = iterOp F t) : pfpFixpoint F = iterOp F t := by
  -- Find the least stage `t₀` reaching a fixed point via strong induction on `t`.
  have hmin : ∀ m, F (iterOp F m) = iterOp F m →
      ∃ t₀ ≤ m, F (iterOp F t₀) = iterOp F t₀ ∧ ∀ s < t₀, F (iterOp F s) ≠ iterOp F s := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases hlt : ∃ s < m, F (iterOp F s) = iterOp F s
      · obtain ⟨s, hsm, hs⟩ := hlt
        obtain ⟨t₀, ht₀, hfix₀, hmin₀⟩ := ih s hsm hs
        exact ⟨t₀, Nat.le_trans ht₀ (Nat.le_of_lt hsm), hfix₀, hmin₀⟩
      · refine ⟨m, Nat.le_refl m, hm, fun s hsm hs => hlt ⟨s, hsm, hs⟩⟩
  obtain ⟨t₀, ht₀_le, hfix₀, hmin₀⟩ := hmin t hfix
  have ht₀_lt : t₀ < 2 ^ (n ^ k) := by
    apply Classical.byContradiction; intro hge
    have hgt : 2 ^ (n ^ k) < t₀ + 1 := by omega
    obtain ⟨i, j, hij, hj, hcode⟩ := nat_pigeonhole (M := 2 ^ (n ^ k)) (N := t₀ + 1)
      (fun m => relCode (iterOp F m)) (fun m _ => relCode_lt _) hgt
    have heq : iterOp F i = iterOp F j := relCode_injective hcode
    let p := j - i
    have hp_pos : 0 < p := by omega
    have hper : iterOp F (i + p) = iterOp F i := by
      have : i + p = j := by omega
      rw [this]; exact heq.symm
    have hmul := iterOp_add_period F hper (t₀ + 1)
    have hge_t0 : t₀ ≤ i + (t₀ + 1) * p := by
      have : t₀ + 1 ≤ (t₀ + 1) * p := Nat.le_mul_of_pos_right _ hp_pos
      omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hge_t0
    have hst : iterOp F (i + (t₀ + 1) * p) = iterOp F t₀ := by
      rw [hr]; exact iterOp_stable hfix₀ r
    have hit0 : iterOp F i = iterOp F t₀ := hmul.symm.trans hst
    have hfixi : F (iterOp F i) = iterOp F i := by rw [hit0, hfix₀]
    exact hmin₀ i (by omega) hfixi
  have hM : iterOp F (2 ^ (n ^ k)) = iterOp F t₀ := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt ht₀_lt)
    rw [hr]; exact iterOp_stable hfix₀ r
  have ht_eq : iterOp F t = iterOp F t₀ := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ht₀_le
    rw [hr]; exact iterOp_stable hfix₀ r
  unfold pfpFixpoint
  dsimp only
  rw [hM, hfix₀, ht_eq]
  simp

/-- If `iterOp F` never reaches a fixed point, then `pfpFixpoint F` equals the empty relation. -/
theorem pfpFixpoint_eq_empty_of_no_fixpoint {n k : Nat} {F : Rel n k → Rel n k}
    (hno : ∀ t, F (iterOp F t) ≠ iterOp F t) :
    pfpFixpoint F = fun _ => false := by
  unfold pfpFixpoint
  have hne : relEq (F (iterOp F (2 ^ (n ^ k)))) (iterOp F (2 ^ (n ^ k))) = false := by
    cases h : relEq (F (iterOp F (2 ^ (n ^ k)))) (iterOp F (2 ^ (n ^ k))) with
    | false => rfl
    | true => exact absurd ((relEq_eq_true _ _).mp h) (hno _)
  simp [hne]

/-- On every monotone operator `F`, `pfpFixpoint F` coincides identically with `lfpFixpoint F`. -/
theorem pfpFixpoint_eq_lfpFixpoint {n k : Nat} {F : Rel n k → Rel n k} (hMono : MonoOp F) :
    pfpFixpoint F = lfpFixpoint F :=
  pfpFixpoint_eq_of_fixpoint (lfpFixpoint_isFixpoint hMono)

/-! ## Section 3: Descriptive Logics `FO`, `FO(DTC)`, `FO(TC)`, `FO(LFP)`, `FO(PFP)` -/

/-- First-order logic `FO(<, InputBit)` formulas with `m` free De Bruijn level variables. -/
inductive FOForm : Nat → Type where
  | tt {m : Nat} : FOForm m
  | ff {m : Nat} : FOForm m
  | input {m : Nat} (x : Fin m) : FOForm m
  | eq {m : Nat} (x y : Fin m) : FOForm m
  | lt {m : Nat} (x y : Fin m) : FOForm m
  | not {m : Nat} (φ : FOForm m) : FOForm m
  | and {m : Nat} (φ ψ : FOForm m) : FOForm m
  | or {m : Nat} (φ ψ : FOForm m) : FOForm m
  | ex {m : Nat} (φ : FOForm (m + 1)) : FOForm m
  | all {m : Nat} (φ : FOForm (m + 1)) : FOForm m

/-- Evaluates an `FOForm m` over an ordered word structure `S : WordStruct n`. -/
def evalFO {n : Nat} (S : WordStruct n) : ∀ {m : Nat}, (Fin m → Fin n) → FOForm m → Bool
  | _, _, .tt => true
  | _, _, .ff => false
  | _, env, .input x => S.bit (env x)
  | _, env, .eq x y => decide (env x = env y)
  | _, env, .lt x y => decide ((env x).val < (env y).val)
  | _, env, .not φ => !evalFO S env φ
  | _, env, .and φ ψ => evalFO S env φ && evalFO S env ψ
  | _, env, .or φ ψ => evalFO S env φ || evalFO S env ψ
  | _, env, .ex φ => finAny (fun v => evalFO S (snocEnv env v) φ)
  | _, env, .all φ => finAll (fun v => evalFO S (snocEnv env v) φ)

/-- A binary language `L` belongs to `FO` iff some `FOForm 0` sentence defines `L`. -/
def InFO (L : Lang) : Prop :=
  ∃ φ : FOForm 0, ∀ w : List Bool, evalFO (WordStruct.ofList w) Fin.elim0 φ = L w

/-- First-order logic with deterministic transitive closure `FO(DTC)`. -/
inductive FODTCForm : Nat → Type where
  | tt {m : Nat} : FODTCForm m
  | ff {m : Nat} : FODTCForm m
  | input {m : Nat} (x : Fin m) : FODTCForm m
  | eq {m : Nat} (x y : Fin m) : FODTCForm m
  | lt {m : Nat} (x y : Fin m) : FODTCForm m
  | not {m : Nat} (φ : FODTCForm m) : FODTCForm m
  | and {m : Nat} (φ ψ : FODTCForm m) : FODTCForm m
  | or {m : Nat} (φ ψ : FODTCForm m) : FODTCForm m
  | ex {m : Nat} (φ : FODTCForm (m + 1)) : FODTCForm m
  | all {m : Nat} (φ : FODTCForm (m + 1)) : FODTCForm m
  | dtc {m : Nat} (k : Nat) (φ : FODTCForm (m + k + k)) (s t : Fin k → Fin m) : FODTCForm m

/-- Evaluates an `FODTCForm m` over an ordered word structure `S : WordStruct n`. -/
def evalFODTC {n : Nat} (S : WordStruct n) : ∀ {m : Nat}, (Fin m → Fin n) → FODTCForm m → Bool
  | _, _, .tt => true
  | _, _, .ff => false
  | _, env, .input x => S.bit (env x)
  | _, env, .eq x y => decide (env x = env y)
  | _, env, .lt x y => decide ((env x).val < (env y).val)
  | _, env, .not φ => !evalFODTC S env φ
  | _, env, .and φ ψ => evalFODTC S env φ && evalFODTC S env ψ
  | _, env, .or φ ψ => evalFODTC S env φ || evalFODTC S env ψ
  | _, env, .ex φ => finAny (fun v => evalFODTC S (snocEnv env v) φ)
  | _, env, .all φ => finAll (fun v => evalFODTC S (snocEnv env v) φ)
  | _, env, .dtc _ φ s t =>
    dtcReach (fun u v => evalFODTC S (appendEnv (appendEnv env u) v) φ)
      (fun i => env (s i)) (fun i => env (t i))

/-- A binary language `L` belongs to `FO(DTC)` iff some `FODTCForm 0` sentence defines `L`. -/
def InFODTC (L : Lang) : Prop :=
  ∃ φ : FODTCForm 0, ∀ w : List Bool, evalFODTC (WordStruct.ofList w) Fin.elim0 φ = L w

/-- First-order logic with transitive closure `FO(TC)`. -/
inductive FOTCForm : Nat → Type where
  | tt {m : Nat} : FOTCForm m
  | ff {m : Nat} : FOTCForm m
  | input {m : Nat} (x : Fin m) : FOTCForm m
  | eq {m : Nat} (x y : Fin m) : FOTCForm m
  | lt {m : Nat} (x y : Fin m) : FOTCForm m
  | not {m : Nat} (φ : FOTCForm m) : FOTCForm m
  | and {m : Nat} (φ ψ : FOTCForm m) : FOTCForm m
  | or {m : Nat} (φ ψ : FOTCForm m) : FOTCForm m
  | ex {m : Nat} (φ : FOTCForm (m + 1)) : FOTCForm m
  | all {m : Nat} (φ : FOTCForm (m + 1)) : FOTCForm m
  | tc {m : Nat} (k : Nat) (φ : FOTCForm (m + k + k)) (s t : Fin k → Fin m) : FOTCForm m

/-- Evaluates an `FOTCForm m` over an ordered word structure `S : WordStruct n`. -/
def evalFOTC {n : Nat} (S : WordStruct n) : ∀ {m : Nat}, (Fin m → Fin n) → FOTCForm m → Bool
  | _, _, .tt => true
  | _, _, .ff => false
  | _, env, .input x => S.bit (env x)
  | _, env, .eq x y => decide (env x = env y)
  | _, env, .lt x y => decide ((env x).val < (env y).val)
  | _, env, .not φ => !evalFOTC S env φ
  | _, env, .and φ ψ => evalFOTC S env φ && evalFOTC S env ψ
  | _, env, .or φ ψ => evalFOTC S env φ || evalFOTC S env ψ
  | _, env, .ex φ => finAny (fun v => evalFOTC S (snocEnv env v) φ)
  | _, env, .all φ => finAll (fun v => evalFOTC S (snocEnv env v) φ)
  | _, env, .tc _ φ s t =>
    tcReach (fun u v => evalFOTC S (appendEnv (appendEnv env u) v) φ)
      (fun i => env (s i)) (fun i => env (t i))

/-- A binary language `L` belongs to `FO(TC)` iff some `FOTCForm 0` sentence defines `L`. -/
def InFOTC (L : Lang) : Prop :=
  ∃ φ : FOTCForm 0, ∀ w : List Bool, evalFOTC (WordStruct.ofList w) Fin.elim0 φ = L w

/-- Typed heterogeneous environment assigning a `k`-ary relation on `Fin n` to each arity in `ar`. -/
inductive RelEnv (n : Nat) : List Nat → Type where
  | nil : RelEnv n []
  | cons {k : Nat} {ar : List Nat} (R : Rel n k) (rest : RelEnv n ar) : RelEnv n (k :: ar)

/-- Looks up relation `j : Fin ar.length` in `RelEnv n ar`. -/
def RelEnv.get {n : Nat} : ∀ {ar : List Nat}, RelEnv n ar → (j : Fin ar.length) → Rel n ar[j.val]
  | _ :: _, .cons R _, ⟨0, _⟩ => R
  | _ :: _, .cons _ rest, ⟨j + 1, hj⟩ => rest.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Lookup at index `0` in `RelEnv.cons R rest` is definitionally `R`. -/
@[simp] theorem RelEnv.get_zero {n k : Nat} {ar : List Nat} (R : Rel n k) (rest : RelEnv n ar) :
    (RelEnv.cons R rest).get ⟨0, Nat.zero_lt_succ _⟩ = R := rfl

/-- Lookup at index `j.succ` in `RelEnv.cons R rest` is `rest.get j`. -/
@[simp] theorem RelEnv.get_succ {n k : Nat} {ar : List Nat} (R : Rel n k) (rest : RelEnv n ar)
    (j : Fin ar.length) : (RelEnv.cons R rest).get j.succ = rest.get j := rfl

/-- Fixed-point logic formulas `FPForm ar m` with bound relation arities `ar` and `m` free variables.
Syntactically positive formulas (`IsPosLFP`) define `FO(LFP)`; unrestricted formulas define
`FO(PFP)`. -/
inductive FPForm : List Nat → Nat → Type where
  | tt {ar : List Nat} {m : Nat} : FPForm ar m
  | ff {ar : List Nat} {m : Nat} : FPForm ar m
  | input {ar : List Nat} {m : Nat} (x : Fin m) : FPForm ar m
  | eq {ar : List Nat} {m : Nat} (x y : Fin m) : FPForm ar m
  | lt {ar : List Nat} {m : Nat} (x y : Fin m) : FPForm ar m
  | rel {ar : List Nat} {m : Nat} (j : Fin ar.length) (args : Fin ar[j.val] → Fin m) : FPForm ar m
  | not {ar : List Nat} {m : Nat} (φ : FPForm ar m) : FPForm ar m
  | and {ar : List Nat} {m : Nat} (φ ψ : FPForm ar m) : FPForm ar m
  | or {ar : List Nat} {m : Nat} (φ ψ : FPForm ar m) : FPForm ar m
  | ex {ar : List Nat} {m : Nat} (φ : FPForm ar (m + 1)) : FPForm ar m
  | all {ar : List Nat} {m : Nat} (φ : FPForm ar (m + 1)) : FPForm ar m
  | fp {ar : List Nat} {m : Nat} (k : Nat) (body : FPForm (k :: ar) (m + k))
      (args : Fin k → Fin m) : FPForm ar m

mutual
/-- Syntactic positivity check: relation variable `idx` occurs only positively in `φ`. -/
def PosIn : ∀ {ar : List Nat} {m : Nat}, Fin ar.length → FPForm ar m → Bool
  | _, _, _, .tt => true
  | _, _, _, .ff => true
  | _, _, _, .input _ => true
  | _, _, _, .eq _ _ => true
  | _, _, _, .lt _ _ => true
  | _, _, _, .rel _ _ => true
  | _, _, idx, .not φ => NegIn idx φ
  | _, _, idx, .and φ ψ => PosIn idx φ && PosIn idx ψ
  | _, _, idx, .or φ ψ => PosIn idx φ && PosIn idx ψ
  | _, _, idx, .ex φ => PosIn idx φ
  | _, _, idx, .all φ => PosIn idx φ
  | ar, _, idx, .fp k body _ => PosIn (ar := k :: ar) idx.succ body

/-- Syntactic negativity check: relation variable `idx` occurs only negatively in `φ`. -/
def NegIn : ∀ {ar : List Nat} {m : Nat}, Fin ar.length → FPForm ar m → Bool
  | _, _, _, .tt => true
  | _, _, _, .ff => true
  | _, _, _, .input _ => true
  | _, _, _, .eq _ _ => true
  | _, _, _, .lt _ _ => true
  | _, _, idx, .rel j _ => decide (j ≠ idx)
  | _, _, idx, .not φ => PosIn idx φ
  | _, _, idx, .and φ ψ => NegIn idx φ && NegIn idx ψ
  | _, _, idx, .or φ ψ => NegIn idx φ && NegIn idx ψ
  | _, _, idx, .ex φ => NegIn idx φ
  | _, _, idx, .all φ => NegIn idx φ
  | ar, _, idx, .fp k body _ => NegIn (ar := k :: ar) idx.succ body
end

/-- Well-formedness predicate for `FO(LFP)`: every fixed-point binder `fp` is positive in its
bound relation variable `0`. -/
def IsPosLFP : ∀ {ar : List Nat} {m : Nat}, FPForm ar m → Bool
  | _, _, .tt => true
  | _, _, .ff => true
  | _, _, .input _ => true
  | _, _, .eq _ _ => true
  | _, _, .lt _ _ => true
  | _, _, .rel _ _ => true
  | _, _, .not φ => IsPosLFP φ
  | _, _, .and φ ψ => IsPosLFP φ && IsPosLFP ψ
  | _, _, .or φ ψ => IsPosLFP φ && IsPosLFP ψ
  | _, _, .ex φ => IsPosLFP φ
  | _, _, .all φ => IsPosLFP φ
  | ar, _, .fp k body _ => PosIn (ar := k :: ar) ⟨0, Nat.zero_lt_succ _⟩ body && IsPosLFP body

/-- Evaluates an `FPForm ar m` under least fixed-point semantics (`≤ n^k` stages per `fp`). -/
def evalLFP {n : Nat} (S : WordStruct n) :
    ∀ {ar : List Nat} {m : Nat}, RelEnv n ar → (Fin m → Fin n) → FPForm ar m → Bool
  | _, _, _, _, .tt => true
  | _, _, _, _, .ff => false
  | _, _, _, env, .input x => S.bit (env x)
  | _, _, _, env, .eq x y => decide (env x = env y)
  | _, _, _, env, .lt x y => decide ((env x).val < (env y).val)
  | _, _, ρ, env, .rel j args => ρ.get j (fun i => env (args i))
  | _, _, ρ, env, .not φ => !evalLFP S ρ env φ
  | _, _, ρ, env, .and φ ψ => evalLFP S ρ env φ && evalLFP S ρ env ψ
  | _, _, ρ, env, .or φ ψ => evalLFP S ρ env φ || evalLFP S ρ env ψ
  | _, _, ρ, env, .ex φ => finAny (fun v => evalLFP S ρ (snocEnv env v) φ)
  | _, _, ρ, env, .all φ => finAll (fun v => evalLFP S ρ (snocEnv env v) φ)
  | _, _, ρ, env, .fp k body args =>
    let F : Rel n k → Rel n k := fun R u => evalLFP S (.cons R ρ) (appendEnv env u) body
    lfpFixpoint F (fun i => env (args i))

/-- Evaluates an `FPForm ar m` under partial fixed-point semantics (`≤ 2^(n^k)` stages per `fp`). -/
def evalPFP {n : Nat} (S : WordStruct n) :
    ∀ {ar : List Nat} {m : Nat}, RelEnv n ar → (Fin m → Fin n) → FPForm ar m → Bool
  | _, _, _, _, .tt => true
  | _, _, _, _, .ff => false
  | _, _, _, env, .input x => S.bit (env x)
  | _, _, _, env, .eq x y => decide (env x = env y)
  | _, _, _, env, .lt x y => decide ((env x).val < (env y).val)
  | _, _, ρ, env, .rel j args => ρ.get j (fun i => env (args i))
  | _, _, ρ, env, .not φ => !evalPFP S ρ env φ
  | _, _, ρ, env, .and φ ψ => evalPFP S ρ env φ && evalPFP S ρ env ψ
  | _, _, ρ, env, .or φ ψ => evalPFP S ρ env φ || evalPFP S ρ env ψ
  | _, _, ρ, env, .ex φ => finAny (fun v => evalPFP S ρ (snocEnv env v) φ)
  | _, _, ρ, env, .all φ => finAll (fun v => evalPFP S ρ (snocEnv env v) φ)
  | _, _, ρ, env, .fp k body args =>
    let F : Rel n k → Rel n k := fun R u => evalPFP S (.cons R ρ) (appendEnv env u) body
    pfpFixpoint F (fun i => env (args i))

/-- A binary language `L` belongs to `FO(LFP)` iff some positive `FPForm [] 0` sentence defines `L`. -/
def InFOLFP (L : Lang) : Prop :=
  ∃ φ : FPForm [] 0, IsPosLFP φ = true ∧
    ∀ w : List Bool, evalLFP (WordStruct.ofList w) .nil Fin.elim0 φ = L w

/-- A binary language `L` belongs to `FO(PFP)` iff some `FPForm [] 0` sentence defines `L`. -/
def InFOPFP (L : Lang) : Prop :=
  ∃ φ : FPForm [] 0, ∀ w : List Bool, evalPFP (WordStruct.ofList w) .nil Fin.elim0 φ = L w

/-- Pointwise relation-environment agreement except possibly an increase at coordinate `idx`. -/
def RelEnvLeAt {n : Nat} {ar : List Nat} (idx : Fin ar.length) (ρ₁ ρ₂ : RelEnv n ar) : Prop :=
  (∀ j : Fin ar.length, j ≠ idx → ρ₁.get j = ρ₂.get j) ∧ RelLe (ρ₁.get idx) (ρ₂.get idx)

/-- **Monotonicity and Antitonicity of `FO(LFP)`:** for every `IsPosLFP` formula `φ`, `evalLFP` is
monotone in any relation variable `idx` with `PosIn idx φ = true` and antitone in any `idx` with
`NegIn idx φ = true`. -/
theorem evalLFP_mono_anti {n : Nat} (S : WordStruct n) :
    ∀ {ar : List Nat} {m : Nat} (φ : FPForm ar m), IsPosLFP φ = true →
      ∀ (idx : Fin ar.length) (ρ₁ ρ₂ : RelEnv n ar) (env : Fin m → Fin n),
        RelEnvLeAt idx ρ₁ ρ₂ →
        (PosIn idx φ = true → evalLFP S ρ₁ env φ = true → evalLFP S ρ₂ env φ = true) ∧
        (NegIn idx φ = true → evalLFP S ρ₂ env φ = true → evalLFP S ρ₁ env φ = true)
  | _, _, .tt, _, _, _, _, _, _ => ⟨fun _ h => h, fun _ h => h⟩
  | _, _, .ff, _, _, _, _, _, _ => ⟨fun _ h => h, fun _ h => h⟩
  | _, _, .input _, _, _, _, _, _, _ => ⟨fun _ h => h, fun _ h => h⟩
  | _, _, .eq _ _, _, _, _, _, _, _ => ⟨fun _ h => h, fun _ h => h⟩
  | _, _, .lt _ _, _, _, _, _, _, _ => ⟨fun _ h => h, fun _ h => h⟩
  | _, _, .rel j args, _, idx, ρ₁, ρ₂, env, ⟨hoth, hle⟩ => by
    constructor
    · intro _ h
      simp only [evalLFP] at h ⊢
      by_cases hj : j = idx
      · subst hj; exact hle _ h
      · rw [← hoth j hj]; exact h
    · intro hneg h
      simp only [NegIn, decide_eq_true_eq] at hneg
      simp only [evalLFP] at h ⊢
      rw [hoth j hneg]; exact h
  | _, _, .not φ, hpos, idx, ρ₁, ρ₂, env, hρ => by
    have ih := evalLFP_mono_anti S φ hpos idx ρ₁ ρ₂ env hρ
    constructor
    · intro hp h
      simp only [PosIn] at hp
      simp only [evalLFP, Bool.not_eq_true'] at h ⊢
      cases h2 : evalLFP S ρ₂ env φ with
      | false => rfl
      | true => have := ih.2 hp h2; rw [h] at this; cases this
    · intro hn h
      simp only [NegIn] at hn
      simp only [evalLFP, Bool.not_eq_true'] at h ⊢
      cases h1 : evalLFP S ρ₁ env φ with
      | false => rfl
      | true => have := ih.1 hn h1; rw [h] at this; cases this
  | _, _, .and φ ψ, hpos, idx, ρ₁, ρ₂, env, hρ => by
    simp only [IsPosLFP, Bool.and_eq_true] at hpos
    have ih1 := evalLFP_mono_anti S φ hpos.1 idx ρ₁ ρ₂ env hρ
    have ih2 := evalLFP_mono_anti S ψ hpos.2 idx ρ₁ ρ₂ env hρ
    constructor
    · intro hp h
      simp only [PosIn, Bool.and_eq_true] at hp
      simp only [evalLFP, Bool.and_eq_true] at h ⊢
      exact ⟨ih1.1 hp.1 h.1, ih2.1 hp.2 h.2⟩
    · intro hn h
      simp only [NegIn, Bool.and_eq_true] at hn
      simp only [evalLFP, Bool.and_eq_true] at h ⊢
      exact ⟨ih1.2 hn.1 h.1, ih2.2 hn.2 h.2⟩
  | _, _, .or φ ψ, hpos, idx, ρ₁, ρ₂, env, hρ => by
    simp only [IsPosLFP, Bool.and_eq_true] at hpos
    have ih1 := evalLFP_mono_anti S φ hpos.1 idx ρ₁ ρ₂ env hρ
    have ih2 := evalLFP_mono_anti S ψ hpos.2 idx ρ₁ ρ₂ env hρ
    constructor
    · intro hp h
      simp only [PosIn, Bool.and_eq_true] at hp
      simp only [evalLFP, Bool.or_eq_true] at h ⊢
      exact h.imp (ih1.1 hp.1) (ih2.1 hp.2)
    · intro hn h
      simp only [NegIn, Bool.and_eq_true] at hn
      simp only [evalLFP, Bool.or_eq_true] at h ⊢
      exact h.imp (ih1.2 hn.1) (ih2.2 hn.2)
  | _, _, .ex φ, hpos, idx, ρ₁, ρ₂, env, hρ => by
    constructor
    · intro hp h
      simp only [evalLFP, finAny_eq_true] at h ⊢
      obtain ⟨v, hv⟩ := h
      exact ⟨v, (evalLFP_mono_anti S φ hpos idx ρ₁ ρ₂ (snocEnv env v) hρ).1 hp hv⟩
    · intro hn h
      simp only [evalLFP, finAny_eq_true] at h ⊢
      obtain ⟨v, hv⟩ := h
      exact ⟨v, (evalLFP_mono_anti S φ hpos idx ρ₁ ρ₂ (snocEnv env v) hρ).2 hn hv⟩
  | _, _, .all φ, hpos, idx, ρ₁, ρ₂, env, hρ => by
    constructor
    · intro hp h
      simp only [evalLFP, finAll_eq_true] at h ⊢
      intro v
      exact (evalLFP_mono_anti S φ hpos idx ρ₁ ρ₂ (snocEnv env v) hρ).1 hp (h v)
    · intro hn h
      simp only [evalLFP, finAll_eq_true] at h ⊢
      intro v
      exact (evalLFP_mono_anti S φ hpos idx ρ₁ ρ₂ (snocEnv env v) hρ).2 hn (h v)
  | ar, _, .fp k body args, hpos, idx, ρ₁, ρ₂, env, ⟨hoth, hle⟩ => by
    simp only [IsPosLFP, Bool.and_eq_true] at hpos
    let F₁ : Rel n k → Rel n k := fun R u => evalLFP S (.cons R ρ₁) (appendEnv env u) body
    let F₂ : Rel n k → Rel n k := fun R u => evalLFP S (.cons R ρ₂) (appendEnv env u) body
    have hF1_mono : MonoOp F₁ := fun R R' hRR' u hu =>
      (evalLFP_mono_anti S body hpos.2 (⟨0, Nat.zero_lt_succ _⟩ : Fin (k :: ar).length)
        (.cons R ρ₁) (.cons R' ρ₁)
        (appendEnv env u) ⟨fun j hj => by
          cases j using Fin.cases with
          | zero => exact absurd rfl hj
          | succ _ => rfl, hRR'⟩).1 hpos.1 hu
    have hF2_mono : MonoOp F₂ := fun R R' hRR' u hu =>
      (evalLFP_mono_anti S body hpos.2 (⟨0, Nat.zero_lt_succ _⟩ : Fin (k :: ar).length)
        (.cons R ρ₂) (.cons R' ρ₂)
        (appendEnv env u) ⟨fun j hj => by
          cases j using Fin.cases with
          | zero => exact absurd rfl hj
          | succ _ => rfl, hRR'⟩).1 hpos.1 hu
    have hρ_lift : ∀ R : Rel n k,
        RelEnvLeAt (ar := k :: ar) idx.succ (.cons R ρ₁) (.cons R ρ₂) := fun R =>
      ⟨fun j hj => by
        cases j using Fin.cases with
        | zero => rfl
        | succ j' => exact hoth j' (fun heq => hj (congrArg Fin.succ heq)), hle⟩
    constructor
    · intro hp h
      have hstage : ∀ t, RelLe (iterOp F₁ t) (iterOp F₂ t) := fun t => by
        induction t with
        | zero => exact fun _ hu => by simp [iterOp, iterFrom] at hu
        | succ t ih =>
          intro u hu
          have h1 : F₁ (iterOp F₂ t) u = true := hF1_mono _ _ ih u hu
          exact (evalLFP_mono_anti S body hpos.2 (idx.succ : Fin (k :: ar).length)
            (.cons (iterOp F₂ t) ρ₁)
            (.cons (iterOp F₂ t) ρ₂) (appendEnv env u) (hρ_lift _)).1 hp h1
      exact hstage (n ^ k) _ h
    · intro hn h
      have hstage : ∀ t, RelLe (iterOp F₂ t) (iterOp F₁ t) := fun t => by
        induction t with
        | zero => exact fun _ hu => by simp [iterOp, iterFrom] at hu
        | succ t ih =>
          intro u hu
          have h1 : F₂ (iterOp F₁ t) u = true := hF2_mono _ _ ih u hu
          exact (evalLFP_mono_anti S body hpos.2 (idx.succ : Fin (k :: ar).length)
            (.cons (iterOp F₁ t) ρ₁)
            (.cons (iterOp F₁ t) ρ₂) (appendEnv env u) (hρ_lift _)).2 hn h1
      exact hstage (n ^ k) _ h

/-- The fixed-point operator of any positive `FPForm` body is monotone. -/
theorem evalLFP_body_mono {n k : Nat} {ar : List Nat} {m : Nat} (S : WordStruct n)
    (ρ : RelEnv n ar) (env : Fin m → Fin n) (body : FPForm (k :: ar) (m + k))
    (hpos0 : PosIn (ar := k :: ar) ⟨0, Nat.zero_lt_succ _⟩ body = true)
    (hpos : IsPosLFP body = true) :
    MonoOp (fun R u => evalLFP S (.cons R ρ) (appendEnv env u) body) :=
  fun R₁ R₂ hle u hu =>
    (evalLFP_mono_anti S body hpos (⟨0, Nat.zero_lt_succ _⟩ : Fin (k :: ar).length)
      (.cons R₁ ρ) (.cons R₂ ρ)
      (appendEnv env u) ⟨fun j hj => by
        cases j using Fin.cases with
        | zero => exact absurd rfl hj
        | succ _ => rfl, hle⟩).1 hpos0 hu

/-- On every syntactically positive `FO(LFP)` formula, `evalLFP` and `evalPFP` agree identically. -/
theorem evalLFP_eq_evalPFP {n : Nat} (S : WordStruct n) :
    ∀ {ar : List Nat} {m : Nat} (φ : FPForm ar m), IsPosLFP φ = true →
      ∀ (ρ : RelEnv n ar) (env : Fin m → Fin n),
        evalLFP S ρ env φ = evalPFP S ρ env φ
  | _, _, .tt, _, _, _ => rfl
  | _, _, .ff, _, _, _ => rfl
  | _, _, .input _, _, _, _ => rfl
  | _, _, .eq _ _, _, _, _ => rfl
  | _, _, .lt _ _, _, _, _ => rfl
  | _, _, .rel _ _, _, _, _ => rfl
  | _, _, .not φ, hpos, ρ, env => by
    simp only [evalLFP, evalPFP, evalLFP_eq_evalPFP S φ hpos ρ env]
  | _, _, .and φ ψ, hpos, ρ, env => by
    simp only [IsPosLFP, Bool.and_eq_true] at hpos
    simp only [evalLFP, evalPFP, evalLFP_eq_evalPFP S φ hpos.1 ρ env,
      evalLFP_eq_evalPFP S ψ hpos.2 ρ env]
  | _, _, .or φ ψ, hpos, ρ, env => by
    simp only [IsPosLFP, Bool.and_eq_true] at hpos
    simp only [evalLFP, evalPFP, evalLFP_eq_evalPFP S φ hpos.1 ρ env,
      evalLFP_eq_evalPFP S ψ hpos.2 ρ env]
  | _, _, .ex φ, hpos, ρ, env => by
    simp only [evalLFP, evalPFP]
    congr 1; funext v; exact evalLFP_eq_evalPFP S φ hpos ρ (snocEnv env v)
  | _, _, .all φ, hpos, ρ, env => by
    simp only [evalLFP, evalPFP]
    congr 1; funext v; exact evalLFP_eq_evalPFP S φ hpos ρ (snocEnv env v)
  | _, _, .fp k body args, hpos, ρ, env => by
    simp only [IsPosLFP, Bool.and_eq_true] at hpos
    simp only [evalLFP, evalPFP]
    have hFeq : (fun R u => evalLFP S (.cons R ρ) (appendEnv env u) body) =
        (fun R u => evalPFP S (.cons R ρ) (appendEnv env u) body) := by
      funext R u; exact evalLFP_eq_evalPFP S body hpos.2 (.cons R ρ) (appendEnv env u)
    rw [← hFeq, pfpFixpoint_eq_lfpFixpoint (evalLFP_body_mono S ρ env body hpos.1 hpos.2)]

/-! ## Section 4: Variable Substitution, `FO` Threshold Helpers, & Inclusion Hierarchy -/

/-- Lifts a variable substitution `σ : Fin m → Fin m'` under one binder. -/
def liftVarSubst {m m' : Nat} (σ : Fin m → Fin m') : Fin (m + 1) → Fin (m' + 1) :=
  fun i => if h : i.val < m then (σ ⟨i.val, h⟩).castSucc else Fin.last m'

/-- Lifts a variable substitution `σ : Fin m → Fin m'` under `k` binders. -/
def liftVarSubstK {m m' : Nat} (k : Nat) (σ : Fin m → Fin m') : Fin (m + k) → Fin (m' + k) :=
  fun i => if h : i.val < m then Fin.castAdd k (σ ⟨i.val, h⟩) else Fin.natAdd m' ⟨i.val - m, by omega⟩

/-- Compatibility of `liftVarSubst` with `snocEnv`. -/
theorem snocEnv_comp_liftVarSubst {n m m' : Nat} (env : Fin m' → Fin n) (σ : Fin m → Fin m')
    (v : Fin n) : (fun i => snocEnv env v (liftVarSubst σ i)) = snocEnv (fun i => env (σ i)) v := by
  funext i; unfold liftVarSubst snocEnv
  by_cases h : i.val < m
  · simp [h, (σ ⟨i.val, h⟩).isLt]
  · simp [h]

/-- Compatibility of `liftVarSubstK` with `appendEnv`. -/
theorem appendEnv_comp_liftVarSubstK {n m m' k : Nat} (env : Fin m' → Fin n) (σ : Fin m → Fin m')
    (u : Tuple n k) :
    (fun i => appendEnv env u (liftVarSubstK k σ i)) = appendEnv (fun i => env (σ i)) u := by
  funext i; unfold liftVarSubstK appendEnv
  by_cases h : i.val < m
  · simp [h, (σ ⟨i.val, h⟩).isLt]
  · simp only [h, ↓reduceDIte, Fin.natAdd]
    have hnot : ¬ (m' + (i.val - m) < m') := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1; exact Fin.ext (by simp)

/-- Substitutes free variables along `σ : Fin m → Fin m'` in an `FOForm m`. -/
def substFO : ∀ {m m' : Nat}, (Fin m → Fin m') → FOForm m → FOForm m'
  | _, _, _, .tt => .tt
  | _, _, _, .ff => .ff
  | _, _, σ, .input x => .input (σ x)
  | _, _, σ, .eq x y => .eq (σ x) (σ y)
  | _, _, σ, .lt x y => .lt (σ x) (σ y)
  | _, _, σ, .not φ => .not (substFO σ φ)
  | _, _, σ, .and φ ψ => .and (substFO σ φ) (substFO σ ψ)
  | _, _, σ, .or φ ψ => .or (substFO σ φ) (substFO σ ψ)
  | _, _, σ, .ex φ => .ex (substFO (liftVarSubst σ) φ)
  | _, _, σ, .all φ => .all (substFO (liftVarSubst σ) φ)

/-- Semantics of `substFO`. -/
theorem evalFO_substFO {n : Nat} (S : WordStruct n) :
    ∀ {m m' : Nat} (σ : Fin m → Fin m') (φ : FOForm m) (env : Fin m' → Fin n),
      evalFO S env (substFO σ φ) = evalFO S (fun i => env (σ i)) φ
  | _, _, _, .tt, _ => rfl
  | _, _, _, .ff, _ => rfl
  | _, _, _, .input _, _ => rfl
  | _, _, _, .eq _ _, _ => rfl
  | _, _, _, .lt _ _, _ => rfl
  | _, _, σ, .not φ, env => by simp [substFO, evalFO, evalFO_substFO S σ φ env]
  | _, _, σ, .and φ ψ, env => by
    simp [substFO, evalFO, evalFO_substFO S σ φ env, evalFO_substFO S σ ψ env]
  | _, _, σ, .or φ ψ, env => by
    simp [substFO, evalFO, evalFO_substFO S σ φ env, evalFO_substFO S σ ψ env]
  | _, _, σ, .ex φ, env => by
    simp only [substFO, evalFO]
    congr 1; funext v
    rw [evalFO_substFO S (liftVarSubst σ) φ, snocEnv_comp_liftVarSubst]
  | _, _, σ, .all φ, env => by
    simp only [substFO, evalFO]
    congr 1; funext v
    rw [evalFO_substFO S (liftVarSubst σ) φ, snocEnv_comp_liftVarSubst]

/-- Substitutes free variables along `σ : Fin m → Fin m'` in an `FOTCForm m`. -/
def substFOTC : ∀ {m m' : Nat}, (Fin m → Fin m') → FOTCForm m → FOTCForm m'
  | _, _, _, .tt => .tt
  | _, _, _, .ff => .ff
  | _, _, σ, .input x => .input (σ x)
  | _, _, σ, .eq x y => .eq (σ x) (σ y)
  | _, _, σ, .lt x y => .lt (σ x) (σ y)
  | _, _, σ, .not φ => .not (substFOTC σ φ)
  | _, _, σ, .and φ ψ => .and (substFOTC σ φ) (substFOTC σ ψ)
  | _, _, σ, .or φ ψ => .or (substFOTC σ φ) (substFOTC σ ψ)
  | _, _, σ, .ex φ => .ex (substFOTC (liftVarSubst σ) φ)
  | _, _, σ, .all φ => .all (substFOTC (liftVarSubst σ) φ)
  | _, _, σ, .tc k φ s t =>
    .tc k (substFOTC (liftVarSubstK k (liftVarSubstK k σ)) φ) (fun i => σ (s i)) (fun i => σ (t i))

/-- Semantics of `substFOTC`. -/
theorem evalFOTC_substFOTC {n : Nat} (S : WordStruct n) :
    ∀ {m m' : Nat} (σ : Fin m → Fin m') (φ : FOTCForm m) (env : Fin m' → Fin n),
      evalFOTC S env (substFOTC σ φ) = evalFOTC S (fun i => env (σ i)) φ
  | _, _, _, .tt, _ => rfl
  | _, _, _, .ff, _ => rfl
  | _, _, _, .input _, _ => rfl
  | _, _, _, .eq _ _, _ => rfl
  | _, _, _, .lt _ _, _ => rfl
  | _, _, σ, .not φ, env => by simp [substFOTC, evalFOTC, evalFOTC_substFOTC S σ φ env]
  | _, _, σ, .and φ ψ, env => by
    simp [substFOTC, evalFOTC, evalFOTC_substFOTC S σ φ env, evalFOTC_substFOTC S σ ψ env]
  | _, _, σ, .or φ ψ, env => by
    simp [substFOTC, evalFOTC, evalFOTC_substFOTC S σ φ env, evalFOTC_substFOTC S σ ψ env]
  | _, _, σ, .ex φ, env => by
    simp only [substFOTC, evalFOTC]
    congr 1; funext v
    rw [evalFOTC_substFOTC S (liftVarSubst σ) φ, snocEnv_comp_liftVarSubst]
  | _, _, σ, .all φ, env => by
    simp only [substFOTC, evalFOTC]
    congr 1; funext v
    rw [evalFOTC_substFOTC S (liftVarSubst σ) φ, snocEnv_comp_liftVarSubst]
  | _, _, σ, .tc k φ s t, env => by
    simp only [substFOTC, evalFOTC]
    have hE : (fun u v => evalFOTC S (appendEnv (appendEnv env u) v)
        (substFOTC (liftVarSubstK k (liftVarSubstK k σ)) φ)) =
        (fun u v => evalFOTC S (appendEnv (appendEnv (fun i => env (σ i)) u) v) φ) := by
      funext u v
      rw [evalFOTC_substFOTC S _ φ, appendEnv_comp_liftVarSubstK, appendEnv_comp_liftVarSubstK]
    rw [hE]

/-- Substitutes free individual variables along `σ` in an `FPForm ar m`. -/
def substFP : ∀ {ar : List Nat} {m m' : Nat}, (Fin m → Fin m') → FPForm ar m → FPForm ar m'
  | _, _, _, _, .tt => .tt
  | _, _, _, _, .ff => .ff
  | _, _, _, σ, .input x => .input (σ x)
  | _, _, _, σ, .eq x y => .eq (σ x) (σ y)
  | _, _, _, σ, .lt x y => .lt (σ x) (σ y)
  | _, _, _, σ, .rel j args => .rel j (fun i => σ (args i))
  | _, _, _, σ, .not φ => .not (substFP σ φ)
  | _, _, _, σ, .and φ ψ => .and (substFP σ φ) (substFP σ ψ)
  | _, _, _, σ, .or φ ψ => .or (substFP σ φ) (substFP σ ψ)
  | _, _, _, σ, .ex φ => .ex (substFP (liftVarSubst σ) φ)
  | _, _, _, σ, .all φ => .all (substFP (liftVarSubst σ) φ)
  | _, _, _, σ, .fp k body args =>
    .fp k (substFP (liftVarSubstK k σ) body) (fun i => σ (args i))

/-- `substFP` preserves `PosIn` and `NegIn`. -/
theorem posIn_negIn_substFP : ∀ {ar : List Nat} {m m' : Nat} (σ : Fin m → Fin m')
    (φ : FPForm ar m) (idx : Fin ar.length),
    PosIn idx (substFP σ φ) = PosIn idx φ ∧ NegIn idx (substFP σ φ) = NegIn idx φ
  | _, _, _, _, .tt, _ => ⟨rfl, rfl⟩
  | _, _, _, _, .ff, _ => ⟨rfl, rfl⟩
  | _, _, _, _, .input _, _ => ⟨rfl, rfl⟩
  | _, _, _, _, .eq _ _, _ => ⟨rfl, rfl⟩
  | _, _, _, _, .lt _ _, _ => ⟨rfl, rfl⟩
  | _, _, _, _, .rel _ _, _ => ⟨rfl, rfl⟩
  | _, _, _, σ, .not φ, idx =>
    ⟨(posIn_negIn_substFP σ φ idx).2, (posIn_negIn_substFP σ φ idx).1⟩
  | _, _, _, σ, .and φ ψ, idx => by
    have h1 := posIn_negIn_substFP σ φ idx
    have h2 := posIn_negIn_substFP σ ψ idx
    simp [substFP, PosIn, NegIn, h1.1, h1.2, h2.1, h2.2]
  | _, _, _, σ, .or φ ψ, idx => by
    have h1 := posIn_negIn_substFP σ φ idx
    have h2 := posIn_negIn_substFP σ ψ idx
    simp [substFP, PosIn, NegIn, h1.1, h1.2, h2.1, h2.2]
  | _, _, _, σ, .ex φ, idx => posIn_negIn_substFP (liftVarSubst σ) φ idx
  | _, _, _, σ, .all φ, idx => posIn_negIn_substFP (liftVarSubst σ) φ idx
  | ar, _, _, σ, .fp k body _, idx =>
    posIn_negIn_substFP (ar := k :: ar) (liftVarSubstK k σ) body idx.succ

/-- `substFP` preserves `IsPosLFP`. -/
theorem isPosLFP_substFP : ∀ {ar : List Nat} {m m' : Nat} (σ : Fin m → Fin m') (φ : FPForm ar m),
    IsPosLFP (substFP σ φ) = IsPosLFP φ
  | _, _, _, _, .tt => rfl
  | _, _, _, _, .ff => rfl
  | _, _, _, _, .input _ => rfl
  | _, _, _, _, .eq _ _ => rfl
  | _, _, _, _, .lt _ _ => rfl
  | _, _, _, _, .rel _ _ => rfl
  | _, _, _, σ, .not φ => isPosLFP_substFP σ φ
  | _, _, _, σ, .and φ ψ => by simp [substFP, IsPosLFP, isPosLFP_substFP σ φ, isPosLFP_substFP σ ψ]
  | _, _, _, σ, .or φ ψ => by simp [substFP, IsPosLFP, isPosLFP_substFP σ φ, isPosLFP_substFP σ ψ]
  | _, _, _, σ, .ex φ => isPosLFP_substFP (liftVarSubst σ) φ
  | _, _, _, σ, .all φ => isPosLFP_substFP (liftVarSubst σ) φ
  | _, _, _, σ, .fp k body _ => by
    simp [substFP, IsPosLFP, (posIn_negIn_substFP (liftVarSubstK k σ) body _).1,
      isPosLFP_substFP (liftVarSubstK k σ) body]

/-- Semantics of `substFP` under `evalLFP`. -/
theorem evalLFP_substFP {n : Nat} (S : WordStruct n) :
    ∀ {ar : List Nat} {m m' : Nat} (σ : Fin m → Fin m') (φ : FPForm ar m)
      (ρ : RelEnv n ar) (env : Fin m' → Fin n),
      evalLFP S ρ env (substFP σ φ) = evalLFP S ρ (fun i => env (σ i)) φ
  | _, _, _, _, .tt, _, _ => rfl
  | _, _, _, _, .ff, _, _ => rfl
  | _, _, _, _, .input _, _, _ => rfl
  | _, _, _, _, .eq _ _, _, _ => rfl
  | _, _, _, _, .lt _ _, _, _ => rfl
  | _, _, _, _, .rel _ _, _, _ => rfl
  | _, _, _, σ, .not φ, ρ, env => by simp [substFP, evalLFP, evalLFP_substFP S σ φ ρ env]
  | _, _, _, σ, .and φ ψ, ρ, env => by
    simp [substFP, evalLFP, evalLFP_substFP S σ φ ρ env, evalLFP_substFP S σ ψ ρ env]
  | _, _, _, σ, .or φ ψ, ρ, env => by
    simp [substFP, evalLFP, evalLFP_substFP S σ φ ρ env, evalLFP_substFP S σ ψ ρ env]
  | _, _, _, σ, .ex φ, ρ, env => by
    simp only [substFP, evalLFP]
    congr 1; funext v
    rw [evalLFP_substFP S (liftVarSubst σ) φ ρ, snocEnv_comp_liftVarSubst]
  | _, _, _, σ, .all φ, ρ, env => by
    simp only [substFP, evalLFP]
    congr 1; funext v
    rw [evalLFP_substFP S (liftVarSubst σ) φ ρ, snocEnv_comp_liftVarSubst]
  | _, _, _, σ, .fp k body args, ρ, env => by
    simp only [substFP, evalLFP]
    have hF : (fun R u => evalLFP S (.cons R ρ) (appendEnv env u) (substFP (liftVarSubstK k σ) body)) =
        (fun R u => evalLFP S (.cons R ρ) (appendEnv (fun i => env (σ i)) u) body) := by
      funext R u
      rw [evalLFP_substFP S (liftVarSubstK k σ) body (.cons R ρ), appendEnv_comp_liftVarSubstK]
    rw [hF]

/-- Appends two relation environments. -/
def RelEnv.append {n : Nat} : ∀ {ar₁ ar₂ : List Nat}, RelEnv n ar₁ → RelEnv n ar₂ →
    RelEnv n (ar₁ ++ ar₂)
  | [], _, .nil, ρ₂ => ρ₂
  | _ :: _, _, .cons R r₁, ρ₂ => .cons R (r₁.append ρ₂)

/-- Lookup in `RelEnv.append` for an index in the left prefix `ar₁`. -/
theorem RelEnv.get_append_left {n : Nat} : ∀ {ar₁ ar₂ : List Nat}
    (ρ₁ : RelEnv n ar₁) (ρ₂ : RelEnv n ar₂) (j : Fin ar₁.length)
    (u : Tuple n ((ar₁ ++ ar₂)[j.val]'(by simp; omega))),
    (ρ₁.append ρ₂).get ⟨j.val, by simp; omega⟩ u =
      ρ₁.get j (fun i => u (Fin.cast (List.getElem_append_left j.isLt).symm i))
  | [], _, .nil, _, j, _ => j.elim0
  | _ :: _, _, .cons _ _, _, ⟨0, _⟩, _ => rfl
  | _ :: _, _, .cons _ r₁, ρ₂, ⟨j + 1, hj⟩, u =>
    RelEnv.get_append_left r₁ ρ₂ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ u

/-- Shifts an `FPForm pref m` into context `pref ++ ar`, keeping bound indices `< pref.length`
unchanged. -/
def weakenRelSuffix {ar : List Nat} : ∀ {pref : List Nat} {m : Nat},
    FPForm pref m → FPForm (pref ++ ar) m
  | _, _, .tt => .tt
  | _, _, .ff => .ff
  | _, _, .input x => .input x
  | _, _, .eq x y => .eq x y
  | _, _, .lt x y => .lt x y
  | pref, _, .rel j args =>
    let j' : Fin (pref ++ ar).length := ⟨j.val, by simp; omega⟩
    have hget : (pref ++ ar)[j'.val] = pref[j.val] := List.getElem_append_left j.isLt
    .rel j' (fun i => args (Fin.cast hget i))
  | _, _, .not φ => .not (weakenRelSuffix φ)
  | _, _, .and φ ψ => .and (weakenRelSuffix φ) (weakenRelSuffix ψ)
  | _, _, .or φ ψ => .or (weakenRelSuffix φ) (weakenRelSuffix ψ)
  | _, _, .ex φ => .ex (weakenRelSuffix φ)
  | _, _, .all φ => .all (weakenRelSuffix φ)
  | _, _, .fp k body args => .fp k (weakenRelSuffix body) args

/-- `weakenRelSuffix` preserves `PosIn` and `NegIn` for indices in `pref`, and makes indices in
`ar` both positive and negative (they do not occur). -/
theorem posIn_negIn_weakenRelSuffix {ar : List Nat} :
    ∀ {pref : List Nat} {m : Nat} (φ : FPForm pref m) (idx : Fin (pref ++ ar).length),
      (∀ h : idx.val < pref.length,
        PosIn idx (weakenRelSuffix (ar := ar) φ) = PosIn ⟨idx.val, h⟩ φ ∧
        NegIn idx (weakenRelSuffix (ar := ar) φ) = NegIn ⟨idx.val, h⟩ φ) ∧
      (pref.length ≤ idx.val →
        PosIn idx (weakenRelSuffix (ar := ar) φ) = true ∧
        NegIn idx (weakenRelSuffix (ar := ar) φ) = true)
  | _, _, .tt, _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  | _, _, .ff, _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  | _, _, .input _, _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  | _, _, .eq _ _, _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  | _, _, .lt _ _, _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  | pref, _, .rel j _, idx => by
    constructor
    · intro h
      refine ⟨rfl, ?_⟩
      simp only [weakenRelSuffix, NegIn, decide_eq_decide]
      constructor
      · intro hne heq
        apply hne
        exact Fin.ext (show j.val = idx.val from congrArg Fin.val heq)
      · intro hne heq
        apply hne
        exact Fin.ext (show j.val = idx.val from congrArg Fin.val heq)
    · intro hge
      refine ⟨rfl, ?_⟩
      simp only [weakenRelSuffix, NegIn, decide_eq_true_eq]
      intro heq
      have hval : j.val = idx.val := congrArg Fin.val heq
      have hj := j.isLt
      omega
  | _, _, .not φ, idx => by
    have ih := posIn_negIn_weakenRelSuffix (ar := ar) φ idx
    exact ⟨fun h => ⟨(ih.1 h).2, (ih.1 h).1⟩, fun h => ⟨(ih.2 h).2, (ih.2 h).1⟩⟩
  | _, _, .and φ ψ, idx => by
    have ih1 := posIn_negIn_weakenRelSuffix (ar := ar) φ idx
    have ih2 := posIn_negIn_weakenRelSuffix (ar := ar) ψ idx
    exact ⟨fun h => by simp [weakenRelSuffix, PosIn, NegIn, (ih1.1 h).1, (ih1.1 h).2,
        (ih2.1 h).1, (ih2.1 h).2],
      fun h => by simp [weakenRelSuffix, PosIn, NegIn, (ih1.2 h).1, (ih1.2 h).2,
        (ih2.2 h).1, (ih2.2 h).2]⟩
  | _, _, .or φ ψ, idx => by
    have ih1 := posIn_negIn_weakenRelSuffix (ar := ar) φ idx
    have ih2 := posIn_negIn_weakenRelSuffix (ar := ar) ψ idx
    exact ⟨fun h => by simp [weakenRelSuffix, PosIn, NegIn, (ih1.1 h).1, (ih1.1 h).2,
        (ih2.1 h).1, (ih2.1 h).2],
      fun h => by simp [weakenRelSuffix, PosIn, NegIn, (ih1.2 h).1, (ih1.2 h).2,
        (ih2.2 h).1, (ih2.2 h).2]⟩
  | _, _, .ex φ, idx => posIn_negIn_weakenRelSuffix (ar := ar) φ idx
  | _, _, .all φ, idx => posIn_negIn_weakenRelSuffix (ar := ar) φ idx
  | pref, _, .fp k body _, idx => by
    have ih := posIn_negIn_weakenRelSuffix (ar := ar) (pref := k :: pref) body
      (idx.succ : Fin ((k :: pref) ++ ar).length)
    exact ⟨fun h => ih.1 (Nat.succ_lt_succ h), fun h => ih.2 (Nat.succ_le_succ h)⟩

/-- `weakenRelSuffix` preserves `IsPosLFP`. -/
theorem isPosLFP_weakenRelSuffix {ar : List Nat} :
    ∀ {pref : List Nat} {m : Nat} (φ : FPForm pref m),
      IsPosLFP (weakenRelSuffix (ar := ar) φ) = IsPosLFP φ
  | _, _, .tt => rfl
  | _, _, .ff => rfl
  | _, _, .input _ => rfl
  | _, _, .eq _ _ => rfl
  | _, _, .lt _ _ => rfl
  | _, _, .rel _ _ => rfl
  | _, _, .not φ => isPosLFP_weakenRelSuffix φ
  | _, _, .and φ ψ => by simp [weakenRelSuffix, IsPosLFP, isPosLFP_weakenRelSuffix φ,
      isPosLFP_weakenRelSuffix ψ]
  | _, _, .or φ ψ => by simp [weakenRelSuffix, IsPosLFP, isPosLFP_weakenRelSuffix φ,
      isPosLFP_weakenRelSuffix ψ]
  | _, _, .ex φ => isPosLFP_weakenRelSuffix φ
  | _, _, .all φ => isPosLFP_weakenRelSuffix φ
  | pref, _, .fp k body _ => by
    have h0 := (posIn_negIn_weakenRelSuffix (ar := ar) (pref := k :: pref) body
      (⟨0, Nat.zero_lt_succ _⟩ : Fin ((k :: pref) ++ ar).length)).1 (Nat.zero_lt_succ _)
    change (PosIn (ar := k :: (pref ++ ar)) ⟨0, Nat.zero_lt_succ _⟩ (weakenRelSuffix body) &&
        IsPosLFP (weakenRelSuffix body)) =
      (PosIn (ar := k :: pref) ⟨0, Nat.zero_lt_succ _⟩ body && IsPosLFP body)
    rw [h0.1, isPosLFP_weakenRelSuffix body]

/-- Semantics of `weakenRelSuffix` under `evalLFP`. -/
theorem evalLFP_weakenRelSuffix {n : Nat} (S : WordStruct n) {ar : List Nat} (ρ₂ : RelEnv n ar) :
    ∀ {pref : List Nat} {m : Nat} (φ : FPForm pref m) (ρ₁ : RelEnv n pref) (env : Fin m → Fin n),
      evalLFP S (ρ₁.append ρ₂) env (weakenRelSuffix (ar := ar) φ) = evalLFP S ρ₁ env φ
  | _, _, .tt, _, _ => rfl
  | _, _, .ff, _, _ => rfl
  | _, _, .input _, _, _ => rfl
  | _, _, .eq _ _, _, _ => rfl
  | _, _, .lt _ _, _, _ => rfl
  | pref, _, .rel j args, ρ₁, env => by
    simp only [weakenRelSuffix, evalLFP]
    rw [RelEnv.get_append_left ρ₁ ρ₂ j]
    rfl
  | _, _, .not φ, ρ₁, env => by simp [weakenRelSuffix, evalLFP, evalLFP_weakenRelSuffix S ρ₂ φ ρ₁]
  | _, _, .and φ ψ, ρ₁, env => by
    simp [weakenRelSuffix, evalLFP, evalLFP_weakenRelSuffix S ρ₂ φ ρ₁,
      evalLFP_weakenRelSuffix S ρ₂ ψ ρ₁]
  | _, _, .or φ ψ, ρ₁, env => by
    simp [weakenRelSuffix, evalLFP, evalLFP_weakenRelSuffix S ρ₂ φ ρ₁,
      evalLFP_weakenRelSuffix S ρ₂ ψ ρ₁]
  | _, _, .ex φ, ρ₁, env => by
    simp only [weakenRelSuffix, evalLFP]
    congr 1; funext v; exact evalLFP_weakenRelSuffix S ρ₂ φ ρ₁ (snocEnv env v)
  | _, _, .all φ, ρ₁, env => by
    simp only [weakenRelSuffix, evalLFP]
    congr 1; funext v; exact evalLFP_weakenRelSuffix S ρ₂ φ ρ₁ (snocEnv env v)
  | _, _, .fp k body args, ρ₁, env => by
    simp only [weakenRelSuffix, evalLFP]
    have hF : (fun R u => evalLFP S (.cons R (ρ₁.append ρ₂)) (appendEnv env u)
        (weakenRelSuffix (ar := ar) body)) =
        (fun R u => evalLFP S (.cons R ρ₁) (appendEnv env u) body) := by
      funext R u
      exact evalLFP_weakenRelSuffix S ρ₂ body (.cons R ρ₁) (appendEnv env u)
    rw [hF]

/-! ### Reusable `FO` Finite-Threshold and Exact-Word Helpers -/

/-- Builds `∃ x_0 ... x_{k-1}, φ` in `FOForm`. -/
def foExistsK : ∀ (k : Nat) {m : Nat}, FOForm (m + k) → FOForm m
  | 0, _, φ => φ
  | k + 1, _, φ => foExistsK k (.ex φ)

/-- Semantics of `foExistsK`. -/
theorem evalFO_foExistsK {n : Nat} (S : WordStruct n) :
    ∀ (k : Nat) {m : Nat} (φ : FOForm (m + k)) (env : Fin m → Fin n),
      evalFO S env (foExistsK k φ) = tupleAny n k (fun u => evalFO S (appendEnv env u) φ)
  | 0, m, φ, env => by
    simp only [foExistsK, tupleAny]
    have h : appendEnv env (Fin.elim0 : Tuple n 0) = env := by
      funext i; unfold appendEnv; simp
    rw [h]
  | k + 1, m, φ, env => by
    simp only [foExistsK, evalFO_foExistsK S k (.ex φ) env, evalFO]
    apply Bool.eq_iff_iff.mpr
    simp only [tupleAny_eq_true, finAny_eq_true]
    constructor
    · rintro ⟨u, v, hv⟩
      let u' : Tuple n (k + 1) := fun i =>
        if h : i.val < k then u ⟨i.val, h⟩ else v
      refine ⟨u', ?_⟩
      have hEq : appendEnv env u' = snocEnv (appendEnv env u) v := by
        funext i; unfold appendEnv snocEnv u'
        by_cases h1 : i.val < m
        · simp [h1, show i.val < m + k by omega]
        · by_cases h2 : i.val < m + k
          · simp [h1, h2, show i.val - m < k by omega]
          · simp [h1, h2, show ¬ (i.val - m < k) by omega]
      rw [hEq]; exact hv
    · rintro ⟨u', hu'⟩
      let u : Tuple n k := fun i => u' i.castSucc
      let v : Fin n := u' (Fin.last k)
      refine ⟨u, v, ?_⟩
      have hEq : snocEnv (appendEnv env u) v = appendEnv env u' := by
        funext i; unfold appendEnv snocEnv u v
        by_cases h1 : i.val < m
        · simp [h1, show i.val < m + k by omega]
        · by_cases h2 : i.val < m + k
          · simp only [h1, h2, ↓reduceDIte]
            exact congrArg u' (Fin.ext rfl)
          · simp only [h1, h2, ↓reduceDIte, Fin.last]
            exact congrArg u' (Fin.ext (by simp; omega))
      rw [hEq]; exact hu'

/-- Conjunction over a list of `FOForm m` formulas. -/
def foAndList {m : Nat} : List (FOForm m) → FOForm m
  | [] => .tt
  | φ :: rest => .and φ (foAndList rest)

/-- Disjunction over a list of `FOForm m` formulas. -/
def foOrList {m : Nat} : List (FOForm m) → FOForm m
  | [] => .ff
  | φ :: rest => .or φ (foOrList rest)

/-- Semantics of `foAndList`. -/
theorem evalFO_foAndList {n m : Nat} (S : WordStruct n) (env : Fin m → Fin n) :
    ∀ (fs : List (FOForm m)),
      evalFO S env (foAndList fs) = true ↔ ∀ φ ∈ fs, evalFO S env φ = true
  | [] => by simp [foAndList, evalFO]
  | φ :: rest => by
    simp only [foAndList, evalFO, Bool.and_eq_true, evalFO_foAndList S env rest, List.mem_cons]
    exact ⟨fun ⟨h1, h2⟩ ψ hψ => hψ.elim (fun h => h ▸ h1) (h2 ψ),
      fun h => ⟨h φ (Or.inl rfl), fun ψ hψ => h ψ (Or.inr hψ)⟩⟩

/-- Semantics of `foOrList`. -/
theorem evalFO_foOrList {n m : Nat} (S : WordStruct n) (env : Fin m → Fin n) :
    ∀ (fs : List (FOForm m)),
      evalFO S env (foOrList fs) = true ↔ ∃ φ ∈ fs, evalFO S env φ = true
  | [] => by simp [foOrList, evalFO]
  | φ :: rest => by
    simp only [foOrList, evalFO, Bool.or_eq_true, evalFO_foOrList S env rest, List.mem_cons]
    constructor
    · rintro (h | ⟨ψ, hψ, hev⟩)
      · exact ⟨φ, Or.inl rfl, h⟩
      · exact ⟨ψ, Or.inr hψ, hev⟩
    · rintro ⟨ψ, rfl | hψ, hev⟩
      · exact Or.inl hev
      · exact Or.inr ⟨ψ, hψ, hev⟩

/-- Strictly increasing chain `x_0 < x_1 < ⋯ < x_{k-1}` on `Fin k`. -/
def foChainLt : ∀ (k : Nat), FOForm k
  | 0 => .tt
  | 1 => .tt
  | k + 2 =>
    .and (substFO (fun i : Fin (k + 1) => i.castSucc) (foChainLt (k + 1)))
      (.lt ⟨k, by omega⟩ ⟨k + 1, Nat.lt_succ_self _⟩)

/-- `foChainLt k` holds on `u : Tuple n k` iff `u` is strictly increasing. -/
theorem evalFO_foChainLt {n : Nat} (S : WordStruct n) :
    ∀ (k : Nat) (u : Tuple n k),
      evalFO S u (foChainLt k) = true ↔ ∀ i j : Fin k, i.val < j.val → (u i).val < (u j).val
  | 0, _ => ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | 1, _ => ⟨fun _ i j h => by omega, fun _ => rfl⟩
  | k + 2, u => by
    simp only [foChainLt, evalFO, Bool.and_eq_true, evalFO_substFO, evalFO_foChainLt S (k + 1),
      decide_eq_true_eq]
    constructor
    · rintro ⟨hprev, hlast⟩ i j hij
      by_cases hj : j.val < k + 1
      · exact hprev ⟨i.val, by omega⟩ ⟨j.val, hj⟩ hij
      · have hjeq : j = ⟨k + 1, Nat.lt_succ_self _⟩ := Fin.ext (by have := j.isLt; simp; omega)
        subst hjeq
        by_cases hi : i.val = k
        · have hieq : i = ⟨k, by omega⟩ := Fin.ext hi
          rw [hieq]; exact hlast
        · exact Nat.lt_trans (hprev ⟨i.val, by have := i.isLt; omega⟩ ⟨k, by omega⟩ (by
            have := i.isLt; simp at hij ⊢; omega)) hlast
    · intro h
      exact ⟨fun i j hij => h i.castSucc j.castSucc hij,
        h ⟨k, by omega⟩ ⟨k + 1, Nat.lt_succ_self _⟩ (Nat.lt_succ_self k)⟩

/-- `FO` sentence expressing `N₀ ≤ n` (`∃ x_0 < x_1 < ⋯ < x_{N₀-1}`). -/
def sizeAtLeastForm (N₀ : Nat) : FOForm 0 :=
  foExistsK N₀ (substFO (fun i : Fin N₀ => ⟨i.val, by omega⟩) (foChainLt N₀))

/-- `sizeAtLeastForm N₀` holds on `S : WordStruct n` iff `N₀ ≤ n`. -/
theorem evalFO_sizeAtLeastForm {n : Nat} (S : WordStruct n) (N₀ : Nat) :
    evalFO S Fin.elim0 (sizeAtLeastForm N₀) = true ↔ N₀ ≤ n := by
  simp only [sizeAtLeastForm, evalFO_foExistsK, tupleAny_eq_true, evalFO_substFO,
    evalFO_foChainLt]
  have happ : ∀ (u : Tuple n N₀) (i : Fin N₀),
      appendEnv Fin.elim0 u ⟨i.val, by omega⟩ = u i := fun u i => by
    unfold appendEnv; simp
  constructor
  · rintro ⟨u, hu⟩
    cases N₀ with
    | zero => exact Nat.zero_le n
    | succ m =>
      have hge : ∀ i : Fin (m + 1), i.val ≤ (u i).val := by
        intro ⟨iv, hiv⟩
        induction iv with
        | zero => exact Nat.zero_le _
        | succ j ih =>
          have h1 : j ≤ (u ⟨j, by omega⟩).val := ih (by omega)
          have h2 := hu ⟨j, by omega⟩ ⟨j + 1, hiv⟩ (Nat.lt_succ_self j)
          rw [happ, happ] at h2
          show j + 1 ≤ (u ⟨j + 1, hiv⟩).val
          omega
      have hlast : m ≤ (u ⟨m, Nat.lt_succ_self m⟩).val := hge ⟨m, Nat.lt_succ_self m⟩
      have hlt := (u ⟨m, Nat.lt_succ_self m⟩).isLt
      omega
  · intro hle
    refine ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩, fun i j hij => ?_⟩
    rw [happ, happ]; exact hij

/-- `FOForm m` asserting `∀ y, y = x_0 ∨ ⋯ ∨ y = x_{m-1}` (no other universe elements exist). -/
def foOnlyTheseVars (m : Nat) : FOForm m :=
  .all (foOrList ((List.finRange m).map (fun i => .eq (Fin.last m) i.castSucc)))

/-- `FOForm m` asserting `InputBit(x_i) = w i` for every `i : Fin m`. -/
def foMatchBits {m : Nat} (w : Fin m → Bool) : FOForm m :=
  foAndList ((List.finRange m).map (fun i => if w i then .input i else .not (.input i)))

/-- `FO` sentence characterizing the exact binary word `w : Fin m → Bool`. -/
def exactWordForm (m : Nat) (w : Fin m → Bool) : FOForm 0 :=
  foExistsK m (substFO (fun i : Fin m => ⟨i.val, by omega⟩)
    (.and (.and (foChainLt m) (foOnlyTheseVars m)) (foMatchBits w)))

/-- `exactWordForm m w` holds on `WordStruct.ofList xs` iff `xs = List.ofFn w`. -/
theorem evalFO_exactWordForm (m : Nat) (w : Fin m → Bool) (xs : List Bool) :
    evalFO (WordStruct.ofList xs) Fin.elim0 (exactWordForm m w) = true ↔ xs = List.ofFn w := by
  simp only [exactWordForm, evalFO_foExistsK, tupleAny_eq_true, evalFO_substFO, evalFO,
    Bool.and_eq_true, evalFO_foChainLt]
  have happ : ∀ u : Tuple xs.length m,
      (fun i : Fin m => appendEnv Fin.elim0 u ⟨i.val, by omega⟩) = u := by
    intro u; funext i; unfold appendEnv; simp
  constructor
  · rintro ⟨u, ⟨hinc, hcov⟩, hbits⟩
    have hinc' : ∀ i j : Fin m, i.val < j.val → (u i).val < (u j).val := fun i j hij => by
      have := hinc i j hij
      have hi : appendEnv Fin.elim0 u ⟨i.val, by omega⟩ = u i := congrFun (happ u) i
      have hj : appendEnv Fin.elim0 u ⟨j.val, by omega⟩ = u j := congrFun (happ u) j
      rwa [hi, hj] at this
    rw [happ u] at hcov hbits
    have hm_le : m ≤ xs.length := by
      cases m with
      | zero => exact Nat.zero_le _
      | succ m' =>
        have hge : ∀ i : Fin (m' + 1), i.val ≤ (u i).val := by
          intro ⟨iv, hiv⟩
          induction iv with
          | zero => exact Nat.zero_le _
          | succ j ih =>
            have h1 : j ≤ (u ⟨j, by omega⟩).val := ih (by omega)
            have h2 := hinc' ⟨j, by omega⟩ ⟨j + 1, hiv⟩ (Nat.lt_succ_self j)
            show j + 1 ≤ (u ⟨j + 1, hiv⟩).val
            omega
        have hlast : m' ≤ (u ⟨m', Nat.lt_succ_self m'⟩).val := hge ⟨m', Nat.lt_succ_self m'⟩
        have hlt := (u ⟨m', Nat.lt_succ_self m'⟩).isLt
        omega
    have hxs_le : xs.length ≤ m := by
      apply Classical.byContradiction; intro hgt
      have hcov' : ∀ y : Fin xs.length, ∃ i : Fin m, y = u i := fun y => by
        have hy := (finAll_eq_true _).mp hcov y
        obtain ⟨ψ, hψ, hev⟩ := (evalFO_foOrList _ _ _).mp hy
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hψ
        simp only [evalFO, snocEnv_last, snocEnv_castSucc, decide_eq_true_eq] at hev
        exact ⟨i, hev⟩
      let pick (j : Nat) : Nat :=
        if hj : j < xs.length then
          match (List.finRange m).find? (fun i => decide (u i = ⟨j, hj⟩)) with
          | some i => i.val
          | none => 0
        else 0
      have hpick_lt : ∀ j < m + 1, pick j < m := fun j hj => by
        have hj' : j < xs.length := by omega
        simp only [pick, hj', ↓reduceDIte]
        cases hfind : (List.finRange m).find? (fun i => decide (u i = ⟨j, hj'⟩)) with
        | none =>
          obtain ⟨i, hi⟩ := hcov' ⟨j, hj'⟩
          have hmem : i ∈ List.finRange m := List.mem_finRange i
          have hpred : decide (u i = ⟨j, hj'⟩) = true := decide_eq_true hi.symm
          exact absurd hpred (List.find?_eq_none.mp hfind i hmem)
        | some i => exact i.isLt
      have hpick_spec : ∀ j (hj : j < xs.length),
          ∃ hi : pick j < m, u ⟨pick j, hi⟩ = ⟨j, hj⟩ := fun j hj => by
        cases hfind : (List.finRange m).find? (fun i => decide (u i = ⟨j, hj⟩)) with
        | none =>
          obtain ⟨i, hi⟩ := hcov' ⟨j, hj⟩
          have hmem : i ∈ List.finRange m := List.mem_finRange i
          have hpred : decide (u i = ⟨j, hj⟩) = true := decide_eq_true hi.symm
          exact absurd hpred (List.find?_eq_none.mp hfind i hmem)
        | some i =>
          have hsat := List.find?_some hfind
          simp only [decide_eq_true_eq] at hsat
          have hpi : pick j = i.val := by simp [pick, hj, hfind]
          refine ⟨hpi ▸ i.isLt, ?_⟩
          have hfin : (⟨pick j, hpi ▸ i.isLt⟩ : Fin m) = i := Fin.ext hpi
          rw [hfin]; exact hsat
      obtain ⟨j1, j2, hj12, hj2, hpeq⟩ := nat_pigeonhole (M := m) (N := m + 1) pick hpick_lt
        (Nat.lt_succ_self m)
      obtain ⟨hi1, hu1⟩ := hpick_spec j1 (by omega)
      obtain ⟨hi2, hu2⟩ := hpick_spec j2 (by omega)
      have hfin : (⟨pick j1, hi1⟩ : Fin m) = ⟨pick j2, hi2⟩ := Fin.ext hpeq
      rw [hfin] at hu1
      have hval := congrArg Fin.val (hu1.symm.trans hu2)
      simp at hval; omega
    have hlen : xs.length = m := Nat.le_antisymm hxs_le hm_le
    -- Because `u : Fin m → Fin m` is strictly increasing, `u i = i` for all `i`.
    have hu_id : ∀ i : Fin m, (u i).val = i.val := by
      have hge : ∀ i : Fin m, i.val ≤ (u i).val := by
        intro ⟨iv, hiv⟩
        induction iv with
        | zero => exact Nat.zero_le _
        | succ j ih =>
          have h1 : j ≤ (u ⟨j, by omega⟩).val := ih (by omega)
          have h2 := hinc' ⟨j, by omega⟩ ⟨j + 1, hiv⟩ (Nat.lt_succ_self j)
          show j + 1 ≤ (u ⟨j + 1, hiv⟩).val
          omega
      have hle_rev : ∀ d (i : Fin m), i.val + d = m → (u i).val + d ≤ m := by
        intro d
        induction d with
        | zero => intro i _; omega
        | succ d ih =>
          intro i hi
          cases d with
          | zero => have := (u i).isLt; omega
          | succ d' =>
            have hnext : i.val + 1 < m := by omega
            have h1 := ih ⟨i.val + 1, hnext⟩ (by simp; omega)
            have h2 := hinc' i ⟨i.val + 1, hnext⟩ (Nat.lt_succ_self i.val)
            omega
      intro i
      have h1 := hge i
      have h2 := hle_rev (m - i.val) i (by omega)
      omega
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.getElem_ofFn]
    have hmem : (if w ⟨i, by omega⟩ then FOForm.input ⟨i, by omega⟩
        else FOForm.not (FOForm.input ⟨i, by omega⟩)) ∈
        (List.finRange m).map (fun j => if w j then FOForm.input j else FOForm.not (FOForm.input j)) :=
      List.mem_map.mpr ⟨⟨i, by omega⟩, List.mem_finRange _, rfl⟩
    have hbi := (evalFO_foAndList _ _ _).mp hbits _ hmem
    have hui : (u ⟨i, by omega⟩).val = i := hu_id ⟨i, by omega⟩
    cases hw : w ⟨i, by omega⟩ with
    | true =>
      simp only [hw, ↓reduceIte, evalFO, WordStruct.ofList, hui] at hbi
      exact hbi
    | false =>
      simp only [hw, Bool.false_eq_true, ↓reduceIte, evalFO, WordStruct.ofList, hui,
        Bool.not_eq_true'] at hbi
      exact hbi
  · intro hxs
    subst hxs
    let u : Tuple (List.ofFn w).length m := fun i => ⟨i.val, by simp [i.isLt]⟩
    refine ⟨u, ⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      have hi : appendEnv Fin.elim0 u ⟨i.val, by omega⟩ = u i := congrFun (happ u) i
      have hj : appendEnv Fin.elim0 u ⟨j.val, by omega⟩ = u j := congrFun (happ u) j
      rw [hi, hj]; exact hij
    · simp only [happ, foOnlyTheseVars, evalFO, finAll_eq_true]
      intro y
      apply (evalFO_foOrList _ _ _).mpr
      have hy : y.val < m := by simpa using y.isLt
      refine ⟨.eq (Fin.last m) (⟨y.val, hy⟩ : Fin m).castSucc,
        List.mem_map.mpr ⟨⟨y.val, hy⟩, List.mem_finRange _, rfl⟩, ?_⟩
      simp [evalFO, u, snocEnv, hy]
    · simp only [happ, foMatchBits]
      apply (evalFO_foAndList _ _ _).mpr
      intro ψ hψ
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hψ
      cases hw : w i <;> simp [evalFO, WordStruct.ofList, u, hw]

/-- Enumerates all `2^m` binary tuples `Fin m → Bool`. -/
def allBoolTuples : ∀ (m : Nat), List (Fin m → Bool)
  | 0 => [Fin.elim0]
  | m + 1 =>
    (allBoolTuples m).map (fun t => Fin.cases false t) ++
    (allBoolTuples m).map (fun t => Fin.cases true t)

/-- Every `w : Fin m → Bool` appears in `allBoolTuples m`. -/
theorem mem_allBoolTuples : ∀ {m : Nat} (w : Fin m → Bool), w ∈ allBoolTuples m
  | 0, w => by
    have hw : w = Fin.elim0 := funext (fun i => i.elim0)
    rw [hw]; simp [allBoolTuples]
  | m + 1, w => by
    simp only [allBoolTuples, List.mem_append, List.mem_map]
    have hdecomp : Fin.cases (w ⟨0, Nat.zero_lt_succ m⟩) (fun i => w i.succ) = w := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    cases h0 : w ⟨0, Nat.zero_lt_succ m⟩ with
    | false =>
      left; refine ⟨fun i => w i.succ, mem_allBoolTuples _, ?_⟩
      rw [← h0]; exact hdecomp
    | true =>
      right; refine ⟨fun i => w i.succ, mem_allBoolTuples _, ?_⟩
      rw [← h0]; exact hdecomp

/-- `FO` sentence deciding `L` exactly on all words of length `< N₀` (and `false` for `≥ N₀`). -/
def smallWordsForm (L : Lang) (N₀ : Nat) : FOForm 0 :=
  foOrList ((List.range N₀).flatMap fun m =>
    ((allBoolTuples m).filter (fun w => L (List.ofFn w))).map (exactWordForm m))

/-- `smallWordsForm L N₀` holds on `xs` iff `xs.length < N₀ ∧ L xs = true`. -/
theorem evalFO_smallWordsForm (L : Lang) (N₀ : Nat) (xs : List Bool) :
    evalFO (WordStruct.ofList xs) Fin.elim0 (smallWordsForm L N₀) = true ↔
      xs.length < N₀ ∧ L xs = true := by
  simp only [smallWordsForm, evalFO_foOrList, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter]
  constructor
  · rintro ⟨_, ⟨m, hm, w, ⟨_, hLw⟩, rfl⟩, hev⟩
    have hxs := (evalFO_exactWordForm m w xs).mp hev
    subst hxs
    exact ⟨by simpa using hm, hLw⟩
  · rintro ⟨hlen, hL⟩
    let w : Fin xs.length → Bool := fun i => xs[i.val]'i.isLt
    have hxs_eq : xs = List.ofFn w := by
      apply List.ext_getElem (by simp)
      intro i h1 h2; simp [w]
    refine ⟨exactWordForm xs.length w, ⟨xs.length, hlen, w, ⟨mem_allBoolTuples w, ?_⟩, rfl⟩,
      (evalFO_exactWordForm xs.length w xs).mpr hxs_eq⟩
    rwa [← hxs_eq]

/-! ### Descriptive Logic Inclusion Hierarchy: `FO ⊆ FO(DTC) ⊆ FO(TC) ⊆ FO(LFP) ⊆ FO(PFP)` -/

/-- Embeds `FOForm m` into `FODTCForm m`. -/
def foToFODTC : ∀ {m : Nat}, FOForm m → FODTCForm m
  | _, .tt => .tt
  | _, .ff => .ff
  | _, .input x => .input x
  | _, .eq x y => .eq x y
  | _, .lt x y => .lt x y
  | _, .not φ => .not (foToFODTC φ)
  | _, .and φ ψ => .and (foToFODTC φ) (foToFODTC ψ)
  | _, .or φ ψ => .or (foToFODTC φ) (foToFODTC ψ)
  | _, .ex φ => .ex (foToFODTC φ)
  | _, .all φ => .all (foToFODTC φ)

/-- `foToFODTC` preserves evaluation identically. -/
theorem evalFODTC_foToFODTC {n : Nat} (S : WordStruct n) :
    ∀ {m : Nat} (env : Fin m → Fin n) (φ : FOForm m),
      evalFODTC S env (foToFODTC φ) = evalFO S env φ
  | _, _, .tt => rfl
  | _, _, .ff => rfl
  | _, _, .input _ => rfl
  | _, _, .eq _ _ => rfl
  | _, _, .lt _ _ => rfl
  | _, env, .not φ => by simp [foToFODTC, evalFODTC, evalFO, evalFODTC_foToFODTC S env φ]
  | _, env, .and φ ψ => by
    simp [foToFODTC, evalFODTC, evalFO, evalFODTC_foToFODTC S env φ, evalFODTC_foToFODTC S env ψ]
  | _, env, .or φ ψ => by
    simp [foToFODTC, evalFODTC, evalFO, evalFODTC_foToFODTC S env φ, evalFODTC_foToFODTC S env ψ]
  | _, env, .ex φ => by
    simp only [foToFODTC, evalFODTC, evalFO]
    congr 1; funext v; exact evalFODTC_foToFODTC S (snocEnv env v) φ
  | _, env, .all φ => by
    simp only [foToFODTC, evalFODTC, evalFO]
    congr 1; funext v; exact evalFODTC_foToFODTC S (snocEnv env v) φ

/-- **`FO ⊆ FO(DTC)`:** every `FO`-definable language is `FO(DTC)`-definable. -/
theorem imm87_fo_subset_fodtc {L : Lang} (h : InFO L) : InFODTC L := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨foToFODTC φ, fun w => (evalFODTC_foToFODTC _ _ φ).trans (hφ w)⟩

/-- Universal quantifier over `k` fresh variables in `FOTCForm`. -/
def fotcForAllK : ∀ (k : Nat) {m : Nat}, FOTCForm (m + k) → FOTCForm m
  | 0, _, φ => φ
  | k + 1, _, φ => fotcForAllK k (.all φ)

/-- Semantics of `fotcForAllK`. -/
theorem evalFOTC_fotcForAllK {n : Nat} (S : WordStruct n) :
    ∀ (k : Nat) {m : Nat} (φ : FOTCForm (m + k)) (env : Fin m → Fin n),
      evalFOTC S env (fotcForAllK k φ) = tupleAll n k (fun u => evalFOTC S (appendEnv env u) φ)
  | 0, m, φ, env => by
    simp only [fotcForAllK, tupleAll]
    have h : appendEnv env (Fin.elim0 : Tuple n 0) = env := by
      funext i; unfold appendEnv; simp
    rw [h]
  | k + 1, m, φ, env => by
    simp only [fotcForAllK, evalFOTC_fotcForAllK S k (.all φ) env, evalFOTC]
    apply Bool.eq_iff_iff.mpr
    simp only [tupleAll_eq_true, finAll_eq_true]
    constructor
    · intro h u'
      let u : Tuple n k := fun i => u' i.castSucc
      let v : Fin n := u' (Fin.last k)
      have hEq : snocEnv (appendEnv env u) v = appendEnv env u' := by
        funext i; unfold appendEnv snocEnv u v
        by_cases h1 : i.val < m
        · simp [h1, show i.val < m + k by omega]
        · by_cases h2 : i.val < m + k
          · simp only [h1, h2, ↓reduceDIte]; exact congrArg u' (Fin.ext rfl)
          · simp only [h1, h2, ↓reduceDIte, Fin.last]; exact congrArg u' (Fin.ext (by simp; omega))
      rw [← hEq]; exact h u v
    · intro h u v
      let u' : Tuple n (k + 1) := fun i => if hi : i.val < k then u ⟨i.val, hi⟩ else v
      have hEq : appendEnv env u' = snocEnv (appendEnv env u) v := by
        funext i; unfold appendEnv snocEnv u'
        by_cases h1 : i.val < m
        · simp [h1, show i.val < m + k by omega]
        · by_cases h2 : i.val < m + k
          · simp [h1, h2, show i.val - m < k by omega]
          · simp [h1, h2, show ¬ (i.val - m < k) by omega]
      rw [← hEq]; exact h u'

/-- `FOTCForm` asserting componentwise equality of two `k`-tuples of variable indices. -/
def fotcTupleEq {m : Nat} (k : Nat) (a b : Fin k → Fin m) : FOTCForm m :=
  match k with
  | 0 => .tt
  | k' + 1 => .and (.eq (a ⟨0, Nat.zero_lt_succ k'⟩) (b ⟨0, Nat.zero_lt_succ k'⟩))
      (fotcTupleEq k' (fun i => a i.succ) (fun i => b i.succ))

/-- Semantics of `fotcTupleEq`. -/
theorem evalFOTC_fotcTupleEq {n m : Nat} (S : WordStruct n) (env : Fin m → Fin n) :
    ∀ (k : Nat) (a b : Fin k → Fin m),
      evalFOTC S env (fotcTupleEq k a b) = tupleEq (fun i => env (a i)) (fun i => env (b i))
  | 0, _, _ => rfl
  | k' + 1, a, b => by
    simp only [fotcTupleEq, evalFOTC, evalFOTC_fotcTupleEq S env k', tupleEq, finAll]

/-- Deterministic sub-relation formula `φ_det(env, ū, v̄) := φ(env, ū, v̄) ∧ ∀ z̄, φ(env, ū, z̄) → z̄ = v̄`. -/
def detRelFOTC {m : Nat} (k : Nat) (φ : FOTCForm (m + k + k)) : FOTCForm (m + k + k) :=
  let σ : Fin (m + k + k) → Fin (m + k + k + k) := fun i =>
    if h : i.val < m + k then ⟨i.val, by omega⟩
    else ⟨m + k + k + (i.val - (m + k)), by omega⟩
  let eqZV : FOTCForm (m + k + k + k) :=
    fotcTupleEq k
      (fun i => ⟨m + k + k + i.val, by have := i.isLt; omega⟩)
      (fun i => ⟨m + k + i.val, by have := i.isLt; omega⟩)
  .and φ (fotcForAllK k (.or (.not (substFOTC σ φ)) eqZV))

/-- `detRelFOTC k φ` evaluates identically to `detEdge` of `φ`. -/
theorem evalFOTC_detRelFOTC {n m : Nat} (S : WordStruct n) (k : Nat) (φ : FOTCForm (m + k + k))
    (env : Fin m → Fin n) (u v : Tuple n k) :
    evalFOTC S (appendEnv (appendEnv env u) v) (detRelFOTC k φ) =
      detEdge (fun a b => evalFOTC S (appendEnv (appendEnv env a) b) φ) u v := by
  simp only [detRelFOTC, evalFOTC, evalFOTC_fotcForAllK, evalFOTC_substFOTC, evalFOTC_fotcTupleEq,
    detEdge]
  congr 1; congr 1; funext z
  have h1 : (fun i : Fin (m + k + k) =>
      appendEnv (appendEnv (appendEnv env u) v) z
        (if h : i.val < m + k then ⟨i.val, by omega⟩ else ⟨m + k + k + (i.val - (m + k)), by omega⟩)) =
      appendEnv (appendEnv env u) z := by
    funext i; unfold appendEnv
    by_cases h1 : i.val < m + k
    · simp [h1, show i.val < m + k + k by omega]
    · simp only [h1, ↓reduceDIte]
      have hnot : ¬ (m + k + k + (i.val - (m + k)) < m + k + k) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; apply Fin.ext; simp
  have h2 : (fun i : Fin k => appendEnv (appendEnv (appendEnv env u) v) z
      ⟨m + k + k + i.val, by have := i.isLt; omega⟩) = z := by
    funext i; unfold appendEnv
    have hnot : ¬ (m + k + k + i.val < m + k + k) := by omega
    simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; simp
  have h3 : (fun i : Fin k => appendEnv (appendEnv (appendEnv env u) v) z
      ⟨m + k + i.val, by have := i.isLt; omega⟩) = v := by
    funext i; unfold appendEnv
    have hlt : m + k + i.val < m + k + k := by have := i.isLt; omega
    have hnot : ¬ (m + k + i.val < m + k) := by omega
    simp only [hlt, hnot, ↓reduceDIte]; congr 1; apply Fin.ext; simp
  rw [h1, h2, h3]

/-- Compiles `FODTCForm m` into an equivalent `FOTCForm m` via `detRelFOTC`. -/
def fodtcToFOTC : ∀ {m : Nat}, FODTCForm m → FOTCForm m
  | _, .tt => .tt
  | _, .ff => .ff
  | _, .input x => .input x
  | _, .eq x y => .eq x y
  | _, .lt x y => .lt x y
  | _, .not φ => .not (fodtcToFOTC φ)
  | _, .and φ ψ => .and (fodtcToFOTC φ) (fodtcToFOTC ψ)
  | _, .or φ ψ => .or (fodtcToFOTC φ) (fodtcToFOTC ψ)
  | _, .ex φ => .ex (fodtcToFOTC φ)
  | _, .all φ => .all (fodtcToFOTC φ)
  | _, .dtc k φ s t => .tc k (detRelFOTC k (fodtcToFOTC φ)) s t

/-- `fodtcToFOTC` preserves evaluation identically. -/
theorem evalFOTC_fodtcToFOTC {n : Nat} (S : WordStruct n) :
    ∀ {m : Nat} (env : Fin m → Fin n) (φ : FODTCForm m),
      evalFOTC S env (fodtcToFOTC φ) = evalFODTC S env φ
  | _, _, .tt => rfl
  | _, _, .ff => rfl
  | _, _, .input _ => rfl
  | _, _, .eq _ _ => rfl
  | _, _, .lt _ _ => rfl
  | _, env, .not φ => by simp [fodtcToFOTC, evalFOTC, evalFODTC, evalFOTC_fodtcToFOTC S env φ]
  | _, env, .and φ ψ => by
    simp [fodtcToFOTC, evalFOTC, evalFODTC, evalFOTC_fodtcToFOTC S env φ,
      evalFOTC_fodtcToFOTC S env ψ]
  | _, env, .or φ ψ => by
    simp [fodtcToFOTC, evalFOTC, evalFODTC, evalFOTC_fodtcToFOTC S env φ,
      evalFOTC_fodtcToFOTC S env ψ]
  | _, env, .ex φ => by
    simp only [fodtcToFOTC, evalFOTC, evalFODTC]
    congr 1; funext v; exact evalFOTC_fodtcToFOTC S (snocEnv env v) φ
  | _, env, .all φ => by
    simp only [fodtcToFOTC, evalFOTC, evalFODTC]
    congr 1; funext v; exact evalFOTC_fodtcToFOTC S (snocEnv env v) φ
  | _, env, .dtc k φ s t => by
    simp only [fodtcToFOTC, evalFOTC, evalFODTC, dtcReach]
    have hE : (fun u v => evalFOTC S (appendEnv (appendEnv env u) v)
        (detRelFOTC k (fodtcToFOTC φ))) =
        detEdge (fun u v => evalFODTC S (appendEnv (appendEnv env u) v) φ) := by
      funext u v
      rw [evalFOTC_detRelFOTC]
      congr 1; funext a b; exact evalFOTC_fodtcToFOTC S (appendEnv (appendEnv env a) b) φ
    rw [hE]

/-- **`FO(DTC) ⊆ FO(TC)`:** every `FO(DTC)`-definable language is `FO(TC)`-definable. -/
theorem imm87_fodtc_subset_fotc {L : Lang} (h : InFODTC L) : InFOTC L := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨fodtcToFOTC φ, fun w => (evalFOTC_fodtcToFOTC _ _ φ).trans (hφ w)⟩

/-- Existential quantifier over `k` fresh variables in `FPForm ar`. -/
def fpExistsK {ar : List Nat} : ∀ (k : Nat) {m : Nat}, FPForm ar (m + k) → FPForm ar m
  | 0, _, φ => φ
  | k + 1, _, φ => fpExistsK k (.ex φ)

/-- `fpExistsK` preserves `PosIn`, `NegIn`, and `IsPosLFP`. -/
theorem fpExistsK_pos {ar : List Nat} :
    ∀ (k : Nat) {m : Nat} (φ : FPForm ar (m + k)),
      (∀ idx, PosIn idx (fpExistsK k φ) = PosIn idx φ) ∧
      IsPosLFP (fpExistsK k φ) = IsPosLFP φ
  | 0, _, _ => ⟨fun _ => rfl, rfl⟩
  | k + 1, _, φ => fpExistsK_pos k (.ex φ)

/-- Semantics of `fpExistsK` under `evalLFP`. -/
theorem evalLFP_fpExistsK {n : Nat} (S : WordStruct n) {ar : List Nat} (ρ : RelEnv n ar) :
    ∀ (k : Nat) {m : Nat} (φ : FPForm ar (m + k)) (env : Fin m → Fin n),
      evalLFP S ρ env (fpExistsK k φ) = tupleAny n k (fun u => evalLFP S ρ (appendEnv env u) φ)
  | 0, m, φ, env => by
    simp only [fpExistsK, tupleAny]
    have h : appendEnv env (Fin.elim0 : Tuple n 0) = env := by
      funext i; unfold appendEnv; simp
    rw [h]
  | k + 1, m, φ, env => by
    simp only [fpExistsK, evalLFP_fpExistsK S ρ k (.ex φ) env, evalLFP]
    apply Bool.eq_iff_iff.mpr
    simp only [tupleAny_eq_true, finAny_eq_true]
    constructor
    · rintro ⟨u, v, hv⟩
      let u' : Tuple n (k + 1) := fun i => if hi : i.val < k then u ⟨i.val, hi⟩ else v
      refine ⟨u', ?_⟩
      have hEq : appendEnv env u' = snocEnv (appendEnv env u) v := by
        funext i; unfold appendEnv snocEnv u'
        by_cases h1 : i.val < m
        · simp [h1, show i.val < m + k by omega]
        · by_cases h2 : i.val < m + k
          · simp [h1, h2, show i.val - m < k by omega]
          · simp [h1, h2, show ¬ (i.val - m < k) by omega]
      rw [hEq]; exact hv
    · rintro ⟨u', hu'⟩
      let u : Tuple n k := fun i => u' i.castSucc
      let v : Fin n := u' (Fin.last k)
      refine ⟨u, v, ?_⟩
      have hEq : snocEnv (appendEnv env u) v = appendEnv env u' := by
        funext i; unfold appendEnv snocEnv u v
        by_cases h1 : i.val < m
        · simp [h1, show i.val < m + k by omega]
        · by_cases h2 : i.val < m + k
          · simp only [h1, h2, ↓reduceDIte]; exact congrArg u' (Fin.ext rfl)
          · simp only [h1, h2, ↓reduceDIte, Fin.last]; exact congrArg u' (Fin.ext (by simp; omega))
      rw [hEq]; exact hu'

/-- `FPForm ar m` asserting componentwise equality of two `k`-tuples of variable indices. -/
def fpTupleEq {ar : List Nat} {m : Nat} (k : Nat) (a b : Fin k → Fin m) : FPForm ar m :=
  match k with
  | 0 => .tt
  | k' + 1 => .and (.eq (a ⟨0, Nat.zero_lt_succ k'⟩) (b ⟨0, Nat.zero_lt_succ k'⟩))
      (fpTupleEq k' (fun i => a i.succ) (fun i => b i.succ))

/-- `fpTupleEq` is positive in all relation variables and satisfies `IsPosLFP`. -/
theorem fpTupleEq_pos {ar : List Nat} {m : Nat} :
    ∀ (k : Nat) (a b : Fin k → Fin m),
      (∀ idx, PosIn idx (fpTupleEq (ar := ar) k a b) = true) ∧
      IsPosLFP (fpTupleEq (ar := ar) k a b) = true
  | 0, _, _ => ⟨fun _ => rfl, rfl⟩
  | k' + 1, a, b => by
    have ih := fpTupleEq_pos (ar := ar) k' (fun i => a i.succ) (fun i => b i.succ)
    exact ⟨fun idx => by simp [fpTupleEq, PosIn, ih.1 idx], by simp [fpTupleEq, IsPosLFP, ih.2]⟩

/-- Semantics of `fpTupleEq`. -/
theorem evalLFP_fpTupleEq {n m : Nat} {ar : List Nat} (S : WordStruct n) (ρ : RelEnv n ar)
    (env : Fin m → Fin n) : ∀ (k : Nat) (a b : Fin k → Fin m),
      evalLFP S ρ env (fpTupleEq k a b) = tupleEq (fun i => env (a i)) (fun i => env (b i))
  | 0, _, _ => rfl
  | k' + 1, a, b => by
    simp only [fpTupleEq, evalLFP, evalLFP_fpTupleEq S ρ env k', tupleEq, finAll]

/-- Splits a `(k + k)`-tuple into its first `k` and last `k` components. -/
def pairTuple {n k : Nat} (u v : Tuple n k) : Tuple n (k + k) :=
  fun i => if h : i.val < k then u ⟨i.val, h⟩ else v ⟨i.val - k, by omega⟩

/-- Left half of a `(k + k)`-tuple. -/
def fstTuple {n k : Nat} (uv : Tuple n (k + k)) : Tuple n k :=
  fun i => uv ⟨i.val, by have := i.isLt; omega⟩

/-- Right half of a `(k + k)`-tuple. -/
def sndTuple {n k : Nat} (uv : Tuple n (k + k)) : Tuple n k :=
  fun i => uv ⟨k + i.val, by have := i.isLt; omega⟩

/-- `pairTuple (fstTuple uv) (sndTuple uv) = uv`. -/
theorem pairTuple_fst_snd {n k : Nat} (uv : Tuple n (k + k)) :
    pairTuple (fstTuple uv) (sndTuple uv) = uv := by
  funext i; unfold pairTuple fstTuple sndTuple
  by_cases h : i.val < k
  · simp [h]
  · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; simp; omega

/-- Helper inductive clause `x̄ = ȳ ∨ ∃ z̄, φLFP(x̄, z̄) ∧ R(z̄, ȳ)` for compiling `TC` to `LFP`. -/
def fotcTcBody {m : Nat} (k : Nat) (φLFP0 : FPForm [] (m + k + k)) :
    FPForm [k + k] (m + (k + k)) :=
  let φLFP : FPForm [k + k] (m + k + k) := weakenRelSuffix (ar := [k + k]) (pref := []) φLFP0
  let σXZ : Fin (m + k + k) → Fin (m + (k + k) + k) := fun i =>
    if h1 : i.val < m then ⟨i.val, by omega⟩
    else if h2 : i.val < m + k then ⟨i.val, by omega⟩
    else ⟨m + (k + k) + (i.val - (m + k)), by omega⟩
  let relZY : FPForm [k + k] (m + (k + k) + k) :=
    .rel (⟨0, Nat.zero_lt_succ 0⟩ : Fin [k + k].length) (fun i =>
      if h : i.val < k then ⟨m + (k + k) + i.val, by omega⟩
      else ⟨m + k + (i.val - k), by have hi : i.val < k + k := i.isLt; omega⟩)
  let eqXY : FPForm [k + k] (m + (k + k)) :=
    fpTupleEq k (fun i => ⟨m + i.val, by have := i.isLt; omega⟩)
      (fun i => ⟨m + k + i.val, by have := i.isLt; omega⟩)
  let stepClause : FPForm [k + k] (m + (k + k)) :=
    fpExistsK k (.and (substFP σXZ φLFP) relZY)
  .or eqXY stepClause

/-- Compiles `FOTCForm m` into an equivalent positive `FO(LFP)` formula `FPForm [] m` via the
positive inductive clause `R(x̄, ȳ) ↔ x̄ = ȳ ∨ ∃ z̄, φ(x̄, z̄) ∧ R(z̄, ȳ)`. -/
def fotcToFOLFP : ∀ {m : Nat}, FOTCForm m → FPForm [] m
  | _, .tt => .tt
  | _, .ff => .ff
  | _, .input x => .input x
  | _, .eq x y => .eq x y
  | _, .lt x y => .lt x y
  | _, .not φ => .not (fotcToFOLFP φ)
  | _, .and φ ψ => .and (fotcToFOLFP φ) (fotcToFOLFP ψ)
  | _, .or φ ψ => .or (fotcToFOLFP φ) (fotcToFOLFP ψ)
  | _, .ex φ => .ex (fotcToFOLFP φ)
  | _, .all φ => .all (fotcToFOLFP φ)
  | m, .tc k φ s t =>
    let stArgs : Fin (k + k) → Fin m := fun i =>
      if h : i.val < k then s ⟨i.val, h⟩ else t ⟨i.val - k, by omega⟩
    .fp (k + k) (fotcTcBody k (fotcToFOLFP φ)) stArgs

/-- Every `fotcTcBody` clause is positive in its bound relation `0` and satisfies `IsPosLFP`. -/
theorem fotcTcBody_pos {m : Nat} (k : Nat) (φLFP0 : FPForm [] (m + k + k))
    (hpos : IsPosLFP φLFP0 = true) :
    PosIn (ar := [k + k]) ⟨0, Nat.zero_lt_succ 0⟩ (fotcTcBody k φLFP0) = true ∧
    IsPosLFP (fotcTcBody k φLFP0) = true := by
  have hφ_pos : IsPosLFP (weakenRelSuffix (ar := [k + k]) (pref := []) φLFP0) = true := by
    rw [isPosLFP_weakenRelSuffix]; exact hpos
  have hφ_pos0 : PosIn (ar := [k + k]) ⟨0, Nat.zero_lt_succ 0⟩
      (weakenRelSuffix (ar := [k + k]) (pref := []) φLFP0) = true :=
    ((posIn_negIn_weakenRelSuffix (ar := [k + k]) (pref := []) φLFP0
      (⟨0, Nat.zero_lt_succ 0⟩ : Fin ([] ++ [k + k]).length)).2 (Nat.zero_le _)).1
  have hEq := fpTupleEq_pos (ar := [k + k]) (m := m + (k + k)) k
    (fun i => ⟨m + i.val, by have := i.isLt; omega⟩)
    (fun i => ⟨m + k + i.val, by have := i.isLt; omega⟩)
  have hEx := @fpExistsK_pos [k + k] k (m + (k + k))
  unfold fotcTcBody
  constructor
  · simp only [PosIn, Bool.and_eq_true, hEq.1, (hEx _).1, (posIn_negIn_substFP _ _ _).1, hφ_pos0,
      and_self]
  · simp only [IsPosLFP, Bool.and_eq_true, hEq.2, (hEx _).2, isPosLFP_substFP, hφ_pos, and_self]

/-- Every formula produced by `fotcToFOLFP` is syntactically positive (`IsPosLFP = true`). -/
theorem fotcToFOLFP_isPosLFP : ∀ {m : Nat} (φ : FOTCForm m), IsPosLFP (fotcToFOLFP φ) = true
  | _, .tt => rfl
  | _, .ff => rfl
  | _, .input _ => rfl
  | _, .eq _ _ => rfl
  | _, .lt _ _ => rfl
  | _, .not φ => fotcToFOLFP_isPosLFP φ
  | _, .and φ ψ => by simp [fotcToFOLFP, IsPosLFP, fotcToFOLFP_isPosLFP φ, fotcToFOLFP_isPosLFP ψ]
  | _, .or φ ψ => by simp [fotcToFOLFP, IsPosLFP, fotcToFOLFP_isPosLFP φ, fotcToFOLFP_isPosLFP ψ]
  | _, .ex φ => fotcToFOLFP_isPosLFP φ
  | _, .all φ => fotcToFOLFP_isPosLFP φ
  | _, .tc k φ _ _ => by
    have hb := fotcTcBody_pos k (fotcToFOLFP φ) (fotcToFOLFP_isPosLFP φ)
    simp only [fotcToFOLFP, IsPosLFP, Bool.and_eq_true]
    exact hb

/-- `fotcToFOLFP` preserves evaluation identically under `evalLFP`. -/
theorem evalLFP_fotcToFOLFP {n : Nat} (S : WordStruct n) :
    ∀ {m : Nat} (env : Fin m → Fin n) (φ : FOTCForm m),
      evalLFP S .nil env (fotcToFOLFP φ) = evalFOTC S env φ
  | _, _, .tt => rfl
  | _, _, .ff => rfl
  | _, _, .input _ => rfl
  | _, _, .eq _ _ => rfl
  | _, _, .lt _ _ => rfl
  | _, env, .not φ => by simp [fotcToFOLFP, evalLFP, evalFOTC, evalLFP_fotcToFOLFP S env φ]
  | _, env, .and φ ψ => by
    simp [fotcToFOLFP, evalLFP, evalFOTC, evalLFP_fotcToFOLFP S env φ,
      evalLFP_fotcToFOLFP S env ψ]
  | _, env, .or φ ψ => by
    simp [fotcToFOLFP, evalLFP, evalFOTC, evalLFP_fotcToFOLFP S env φ,
      evalLFP_fotcToFOLFP S env ψ]
  | _, env, .ex φ => by
    simp only [fotcToFOLFP, evalLFP, evalFOTC]
    congr 1; funext v; exact evalLFP_fotcToFOLFP S (snocEnv env v) φ
  | _, env, .all φ => by
    simp only [fotcToFOLFP, evalLFP, evalFOTC]
    congr 1; funext v; exact evalLFP_fotcToFOLFP S (snocEnv env v) φ
  | m, env, .tc k φ s t => by
    let E : Tuple n k → Tuple n k → Bool := fun u v =>
      evalFOTC S (appendEnv (appendEnv env u) v) φ
    let body : FPForm [k + k] (m + (k + k)) := fotcTcBody k (fotcToFOLFP φ)
    have hpos_full := fotcTcBody_pos k (fotcToFOLFP φ) (fotcToFOLFP_isPosLFP φ)
    let F : Rel n (k + k) → Rel n (k + k) := fun R uv =>
      evalLFP S (.cons R .nil) (appendEnv env uv) body
    have hF_spec : ∀ R uv, F R uv = true ↔
        fstTuple uv = sndTuple uv ∨
        ∃ z : Tuple n k, E (fstTuple uv) z = true ∧ R (pairTuple z (sndTuple uv)) = true := by
      intro R uv
      simp only [F, body, fotcTcBody, evalLFP, Bool.or_eq_true, evalLFP_fpTupleEq,
        tupleEq_eq_true, evalLFP_fpExistsK, tupleAny_eq_true, Bool.and_eq_true, evalLFP_substFP]
      have hfst : (fun i : Fin k => appendEnv env uv ⟨m + i.val, by have := i.isLt; omega⟩) =
          fstTuple uv := by
        funext i; unfold appendEnv fstTuple
        have hnot : ¬ (m + i.val < m) := by omega
        simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; simp
      have hsnd : (fun i : Fin k => appendEnv env uv ⟨m + k + i.val, by have := i.isLt; omega⟩) =
          sndTuple uv := by
        funext i; unfold appendEnv sndTuple
        have hnot : ¬ (m + k + i.val < m) := by omega
        simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; simp; omega
      rw [hfst, hsnd]
      apply or_congr_right
      apply exists_congr; intro z
      have harg1 : (fun i : Fin (m + k + k) =>
          appendEnv (appendEnv env uv) z
            (if h1 : i.val < m then ⟨i.val, by omega⟩
             else if h2 : i.val < m + k then ⟨i.val, by omega⟩
             else ⟨m + (k + k) + (i.val - (m + k)), by omega⟩)) =
          appendEnv (appendEnv env (fstTuple uv)) z := by
        funext i; unfold appendEnv fstTuple
        by_cases h1 : i.val < m
        · simp [h1, show i.val < m + (k + k) by omega, show i.val < m + k by omega]
        · by_cases h2 : i.val < m + k
          · simp only [h1, h2, ↓reduceDIte, show i.val < m + (k + k) by omega]
          · simp only [h1, h2, ↓reduceDIte]
            have hnot : ¬ (m + (k + k) + (i.val - (m + k)) < m + (k + k)) := by omega
            simp only [hnot, ↓reduceDIte]; exact congrArg z (Fin.ext (by simp))
      have harg2 : (fun i : Fin ([k + k][0]) =>
          appendEnv (appendEnv env uv) z
            (if h : i.val < k then ⟨m + (k + k) + i.val, by omega⟩
             else ⟨m + k + (i.val - k), by have hi : i.val < k + k := i.isLt; omega⟩)) =
          pairTuple z (sndTuple uv) := by
        funext i; unfold appendEnv pairTuple sndTuple
        by_cases h : i.val < k
        · simp only [h, ↓reduceDIte]
          have hnot : ¬ (m + (k + k) + i.val < m + (k + k)) := by omega
          simp only [hnot, ↓reduceDIte]; exact congrArg z (Fin.ext (by simp))
        · simp only [h, ↓reduceDIte]
          have hlt : m + k + (i.val - k) < m + (k + k) := by have hi : i.val < k + k := i.isLt; omega
          have hnot : ¬ (m + k + (i.val - k) < m) := by omega
          simp only [hlt, hnot, ↓reduceDIte]; exact congrArg uv (Fin.ext (by simp; omega))
      rw [harg1, harg2]
      have hweak : evalLFP S (.cons R .nil) (appendEnv (appendEnv env (fstTuple uv)) z)
          (weakenRelSuffix (ar := [k + k]) (pref := []) (fotcToFOLFP φ)) =
          E (fstTuple uv) z := by
        have hw := evalLFP_weakenRelSuffix S (.cons R .nil) (fotcToFOLFP φ) .nil
          (appendEnv (appendEnv env (fstTuple uv)) z)
        simpa [RelEnv.append, E, evalLFP_fotcToFOLFP S] using hw
      rw [hweak]; rfl
    have hMono : MonoOp F := evalLFP_body_mono S .nil env body hpos_full.1 hpos_full.2
    -- Knaster–Tarski characterizes `lfpFixpoint F` as exact `Reach E`.
    let Rreach : Rel n (k + k) := fun uv => tcReach E (fstTuple uv) (sndTuple uv)
    have hpre : RelLe (F Rreach) Rreach := fun uv huv => by
      rw [hF_spec] at huv
      simp only [Rreach, tcReach_eq_true] at huv ⊢
      rcases huv with heq | ⟨z, hez, hzr⟩
      · exact heq ▸ Reach.refl _
      · have hfz : fstTuple (pairTuple z (sndTuple uv)) = z := by
          funext i; unfold fstTuple pairTuple; simp [i.isLt]
        have hsz : sndTuple (pairTuple z (sndTuple uv)) = sndTuple uv := by
          funext i; unfold sndTuple pairTuple
          have hnot : ¬ (k + i.val < k) := by omega
          simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; simp
        rw [hfz, hsz] at hzr
        exact Reach.step hez hzr
    have hle1 : RelLe (lfpFixpoint F) Rreach := lfpFixpoint_least hMono hpre
    have hle2 : ∀ a b, Reach (fun x y => E x y = true) a b →
        lfpFixpoint F (pairTuple a b) = true := fun a b hr => by
      induction hr with
      | refl x =>
        rw [← lfpFixpoint_isFixpoint hMono, hF_spec]
        left
        funext i; unfold fstTuple sndTuple pairTuple
        have hnot : ¬ (k + i.val < k) := by omega
        simp only [i.isLt, hnot, ↓reduceDIte]; congr 1; apply Fin.ext; simp
      | @step x y z hxy _ ih =>
        rw [← lfpFixpoint_isFixpoint hMono, hF_spec]
        right
        refine ⟨y, ?_, ?_⟩
        · have hfx : fstTuple (pairTuple x z) = x := by
            funext i; unfold fstTuple pairTuple; simp [i.isLt]
          rwa [hfx]
        · have hsz : sndTuple (pairTuple x z) = z := by
            funext i; unfold sndTuple pairTuple
            have hnot : ¬ (k + i.val < k) := by omega
            simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; simp
          rwa [hsz]
    apply Bool.eq_iff_iff.mpr
    simp only [fotcToFOLFP, evalLFP, evalFOTC]
    have hpair : (fun i : Fin (k + k) =>
        env (if h : i.val < k then s ⟨i.val, h⟩ else t ⟨i.val - k, by omega⟩)) =
        pairTuple (fun i => env (s i)) (fun i => env (t i)) := by
      funext i; unfold pairTuple; split <;> rfl
    change lfpFixpoint F _ = true ↔ tcReach E (fun i => env (s i)) (fun i => env (t i)) = true
    rw [hpair, tcReach_eq_true]
    constructor
    · intro hl
      have hrr := hle1 _ hl
      simp only [Rreach, tcReach_eq_true] at hrr
      have hfs : fstTuple (pairTuple (fun i => env (s i)) (fun i => env (t i))) =
          fun i => env (s i) := by funext i; unfold fstTuple pairTuple; simp [i.isLt]
      have hst : sndTuple (pairTuple (fun i => env (s i)) (fun i => env (t i))) =
          fun i => env (t i) := by
        funext i; unfold sndTuple pairTuple
        have hnot : ¬ (k + i.val < k) := by omega
        simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; simp
      rwa [hfs, hst] at hrr
    · exact hle2 _ _

/-- **`FO(TC) ⊆ FO(LFP)`:** every `FO(TC)`-definable language is `FO(LFP)`-definable. -/
theorem imm87_fotc_subset_folfp {L : Lang} (h : InFOTC L) : InFOLFP L := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨fotcToFOLFP φ, fotcToFOLFP_isPosLFP φ,
    fun w => (evalLFP_fotcToFOLFP _ _ φ).trans (hφ w)⟩

/-- **`FO(LFP) ⊆ FO(PFP)`:** every `FO(LFP)`-definable language is `FO(PFP)`-definable. -/
theorem imm87_folfp_subset_fopfp {L : Lang} (h : InFOLFP L) : InFOPFP L := by
  obtain ⟨φ, hpos, hφ⟩ := h
  exact ⟨φ, fun w => (evalLFP_eq_evalPFP _ φ hpos .nil Fin.elim0).symm.trans (hφ w)⟩

/-- **Descriptive Logic Inclusion Hierarchy (Immerman 1987):**
`FO ⊆ FO(DTC) ⊆ FO(TC) ⊆ FO(LFP) ⊆ FO(PFP)` on ordered finite binary word structures. -/
theorem imm87_descriptive_logic_hierarchy (L : Lang) :
    (InFO L → InFODTC L) ∧ (InFODTC L → InFOTC L) ∧
    (InFOTC L → InFOLFP L) ∧ (InFOLFP L → InFOPFP L) :=
  ⟨imm87_fo_subset_fodtc, imm87_fodtc_subset_fotc,
   imm87_fotc_subset_folfp, imm87_folfp_subset_fopfp⟩

/-! ## Section 5: Concrete Multi-Tape Turing Machine Model (`L`, `NL`, `P`, `PSPACE`) -/

/-- Explicit finite-cardinality witness `Q ≃ Fin card` for Turing-machine state spaces. -/
class FinStates (Q : Type) where
  -- Number of distinct control states.
  card : Nat
  -- Encoding into `Fin card`.
  toFin : Q → Fin card
  -- Decoding from `Fin card`.
  ofFin : Fin card → Q
  -- Left inverse law.
  left_inv : ∀ q, ofFin (toFin q) = q
  -- Right inverse law.
  right_inv : ∀ i, toFin (ofFin i) = i

instance : FinStates Unit where
  card := 1
  toFin _ := ⟨0, Nat.zero_lt_one⟩
  ofFin _ := ()
  left_inv _ := rfl
  right_inv i := Fin.ext (by omega)

instance : FinStates Bool where
  card := 2
  toFin b := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  ofFin i := decide (i.val = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by
    apply Fin.ext
    have hi := i.isLt
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

instance (n : Nat) : FinStates (Fin n) where
  card := n
  toFin := id
  ofFin := id
  left_inv _ := rfl
  right_inv _ := rfl

instance {Q : Type} [hQ : FinStates Q] : FinStates (Option Q) where
  card := hQ.card + 1
  toFin
    | none => ⟨0, Nat.zero_lt_succ _⟩
    | some q => (hQ.toFin q).succ
  ofFin i :=
    if h : i.val = 0 then none
    else some (hQ.ofFin ⟨i.val - 1, by omega⟩)
  left_inv q := by
    cases q with
    | none => simp
    | some q => simp [hQ.left_inv]
  right_inv i := by
    apply Fin.ext
    by_cases h : i.val = 0
    · simp [h]
    · simp [h, hQ.right_inv]; omega

instance {Q₁ Q₂ : Type} [h1 : FinStates Q₁] [h2 : FinStates Q₂] : FinStates (Q₁ ⊕ Q₂) where
  card := h1.card + h2.card
  toFin
    | .inl q => ⟨(h1.toFin q).val, by have := (h1.toFin q).isLt; omega⟩
    | .inr q => ⟨h1.card + (h2.toFin q).val, by have := (h2.toFin q).isLt; omega⟩
  ofFin i :=
    if h : i.val < h1.card then .inl (h1.ofFin ⟨i.val, h⟩)
    else .inr (h2.ofFin ⟨i.val - h1.card, by omega⟩)
  left_inv q := by
    cases q with
    | inl q => simp [(h1.toFin q).isLt, h1.left_inv]
    | inr q =>
      have hnot : ¬ (h1.card + (h2.toFin q).val < h1.card) := by omega
      simp [hnot, h2.left_inv]
  right_inv i := by
    apply Fin.ext
    by_cases h : i.val < h1.card
    · simp [h, h1.right_inv]
    · simp [h, h2.right_inv]; omega

instance {Q₁ Q₂ : Type} [h1 : FinStates Q₁] [h2 : FinStates Q₂] : FinStates (Q₁ × Q₂) where
  card := h1.card * h2.card
  toFin p :=
    ⟨(h1.toFin p.1).val * h2.card + (h2.toFin p.2).val, by
      have ha := (h1.toFin p.1).isLt
      have hb := (h2.toFin p.2).isLt
      have h1' : ((h1.toFin p.1).val + 1) * h2.card ≤ h1.card * h2.card :=
        Nat.mul_le_mul_right h2.card ha
      rw [Nat.add_mul, Nat.one_mul] at h1'
      omega⟩
  ofFin i :=
    if h2pos : 0 < h2.card then
      (h1.ofFin ⟨i.val / h2.card, Nat.div_lt_of_lt_mul (Nat.mul_comm h1.card h2.card ▸ i.isLt)⟩,
       h2.ofFin ⟨i.val % h2.card, Nat.mod_lt i.val h2pos⟩)
    else
      absurd i.isLt (by
        have h0 : h1.card * h2.card = 0 := by
          have : h2.card = 0 := by omega
          simp [this]
        omega)
  left_inv p := by
    have h2pos : 0 < h2.card := Nat.lt_of_le_of_lt (Nat.zero_le _) (h2.toFin p.2).isLt
    simp only [h2pos, ↓reduceDIte]
    have hb := (h2.toFin p.2).isLt
    have hdiv : ((h1.toFin p.1).val * h2.card + (h2.toFin p.2).val) / h2.card = (h1.toFin p.1).val := by
      rw [Nat.mul_comm (h1.toFin p.1).val, Nat.mul_add_div h2pos, Nat.div_eq_of_lt hb, Nat.add_zero]
    have hmod : ((h1.toFin p.1).val * h2.card + (h2.toFin p.2).val) % h2.card = (h2.toFin p.2).val := by
      rw [Nat.mul_comm (h1.toFin p.1).val, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hb]
    have hlt_div : ((h1.toFin p.1).val * h2.card + (h2.toFin p.2).val) / h2.card < h1.card := by
      rw [hdiv]; exact (h1.toFin p.1).isLt
    have h1eq : h1.ofFin ⟨((h1.toFin p.1).val * h2.card + (h2.toFin p.2).val) / h2.card, hlt_div⟩ = p.1 :=
      (congrArg h1.ofFin (Fin.ext hdiv)).trans (h1.left_inv p.1)
    have h2eq : h2.ofFin ⟨((h1.toFin p.1).val * h2.card + (h2.toFin p.2).val) % h2.card,
        Nat.mod_lt _ h2pos⟩ = p.2 :=
      (congrArg h2.ofFin (Fin.ext hmod)).trans (h2.left_inv p.2)
    exact Prod.ext h1eq h2eq
  right_inv i := by
    have h2pos : 0 < h2.card := by
      apply Classical.byContradiction; intro h0
      have hprod : h1.card * h2.card = 0 := by
        have : h2.card = 0 := by omega
        simp [this]
      have hlt := i.isLt
      omega
    apply Fin.ext
    simp only [h2pos, ↓reduceDIte, h1.right_inv, h2.right_inv]
    have hdm := Nat.div_add_mod i.val h2.card
    rw [Nat.mul_comm] at hdm
    exact hdm

/-- Head movement direction on a tape. -/
inductive Dir where
  | left
  | stay
  | right
deriving DecidableEq, Repr

/-- Symbol read from the read-only input tape (with explicit left/right endmarkers). -/
inductive InputSym where
  | bos
  | bit (b : Bool)
  | eos
deriving DecidableEq, Repr

/-- Four-symbol alphabet for read/write work tapes (`bos` sentinel at cell `0`, `blank`, `0`, `1`). -/
inductive TapeSym where
  | bos
  | blank
  | b0
  | b1
deriving DecidableEq, Repr

/-- Encodes `TapeSym` into its 2-bit code (`0 .. 3`). -/
def TapeSym.encode : TapeSym → Nat
  | .bos => 0
  | .blank => 1
  | .b0 => 2
  | .b1 => 3

/-- Decodes a 2-bit code (`0 .. 3`) back into `TapeSym`. -/
def TapeSym.decode : Nat → TapeSym
  | 0 => .bos
  | 1 => .blank
  | 2 => .b0
  | _ => .b1

/-- Left inverse `TapeSym.decode s.encode = s`. -/
@[simp] theorem TapeSym.decode_encode (s : TapeSym) : TapeSym.decode s.encode = s := by
  cases s <;> rfl

/-- Result of a single transition step of a `t`-work-tape Turing machine. -/
inductive StepOutcome (Q : Type) (t : Nat) where
  | cont (q' : Q) (inDir : Dir) (workAct : Fin t → TapeSym × Dir)
  | halt (out : Bool)

/-- Deterministic multi-tape Turing machine with 1 read-only input tape and `t` work tapes. -/
structure DTM (Q : Type) (t : Nat) where
  -- Initial control state.
  start : Q
  -- Deterministic transition function.
  delta : Q → InputSym → (Fin t → TapeSym) → StepOutcome Q t

/-- Nondeterministic multi-tape Turing machine with 1 read-only input tape and `t` work tapes. -/
structure NTM (Q : Type) (t : Nat) where
  -- Initial control state.
  start : Q
  -- Nondeterministic transition list (empty list = rejecting dead-end / abort).
  delta : Q → InputSym → (Fin t → TapeSym) → List (StepOutcome Q t)

/-- Instantaneous configuration of a `t`-work-tape Turing machine. -/
structure TMConfig (Q : Type) (t : Nat) where
  -- Current control state.
  state : Q
  -- Read-only input head position in `0 .. n + 1` (`0 = bos`, `1..n = input bits`, `n+1 = eos`).
  inHead : Nat
  -- Current head position on each of the `t` work tapes.
  workHead : Fin t → Nat
  -- Contents of each of the `t` work tapes.
  workTape : Fin t → Nat → TapeSym

/-- Initial configuration: input head and all work heads at cell `0` (`bos`), all other work cells
`blank`. -/
def initConfig {Q : Type} (q₀ : Q) (t : Nat) : TMConfig Q t where
  state := q₀
  inHead := 0
  workHead := fun _ => 0
  workTape := fun _ p => if p = 0 then .bos else .blank

/-- Reads the symbol at position `pos` on the read-only input tape for word `w`. -/
def readInput (w : List Bool) (pos : Nat) : InputSym :=
  match pos with
  | 0 => .bos
  | i + 1 => if h : i < w.length then .bit (w[i]'h) else .eos

/-- Moves the read-only input head within `[0, n + 1]`. -/
def moveInHead (n : Nat) (pos : Nat) (d : Dir) : Nat :=
  match d with
  | .left => pos - 1
  | .stay => pos
  | .right => if pos ≤ n then pos + 1 else pos

/-- Moves a work head on `Nat` (clamped at `0` on left). -/
def moveWorkHead (pos : Nat) (d : Dir) : Nat :=
  match d with
  | .left => pos - 1
  | .stay => pos
  | .right => pos + 1

/-- Writes `sym` at cell `pos` on a single tape. -/
def writeCell (tape : Nat → TapeSym) (pos : Nat) (sym : TapeSym) : Nat → TapeSym :=
  fun p => if p = pos then sym else tape p

/-- Applies a single non-halting transition to a configuration `c`. -/
def applyStep {Q : Type} {t : Nat} (w : List Bool) (c : TMConfig Q t)
    (q' : Q) (inDir : Dir) (workAct : Fin t → TapeSym × Dir) : TMConfig Q t where
  state := q'
  inHead := moveInHead w.length c.inHead inDir
  workHead := fun j => moveWorkHead (c.workHead j) (workAct j).2
  workTape := fun j => writeCell (c.workTape j) (c.workHead j) (workAct j).1

/-- `moveInHead` preserves the invariant `pos ≤ n + 1`. -/
theorem moveInHead_le (n pos : Nat) (d : Dir) (h : pos ≤ n + 1) :
    moveInHead n pos d ≤ n + 1 := by
  cases d with
  | left => simp [moveInHead]; omega
  | stay => exact h
  | right => simp only [moveInHead]; split <;> omega

/-- Exact deterministic execution trace of `M : DTM Q t` on input `w`, bounded by work-head space
`S` at every visited configuration, halting in `steps` steps at final configuration `c_end` with
output `out : Bool`. -/
inductive DTM.Exec {Q : Type} {t : Nat} (M : DTM Q t) (w : List Bool) (S : Nat) :
    Nat → TMConfig Q t → TMConfig Q t → Bool → Prop where
  | halt {c : TMConfig Q t} {b : Bool}
      (hS : ∀ j, c.workHead j ≤ S)
      (hδ : M.delta c.state (readInput w c.inHead) (fun j => c.workTape j (c.workHead j)) = .halt b) :
      M.Exec w S 0 c c b
  | step {k : Nat} {c c_end : TMConfig Q t} {q' : Q} {inDir : Dir}
      {workAct : Fin t → TapeSym × Dir} {b : Bool}
      (hS : ∀ j, c.workHead j ≤ S)
      (hδ : M.delta c.state (readInput w c.inHead) (fun j => c.workTape j (c.workHead j)) =
        .cont q' inDir workAct)
      (hrest : M.Exec w S k (applyStep w c q' inDir workAct) c_end b) :
      M.Exec w S (k + 1) c c_end b

/-- Exact nondeterministic execution trace of `M : NTM Q t` on input `w`, bounded by work-head
space `S` at every visited configuration, halting in `steps` steps at `c_end` with output `out`. -/
inductive NTM.Exec {Q : Type} {t : Nat} (M : NTM Q t) (w : List Bool) (S : Nat) :
    Nat → TMConfig Q t → TMConfig Q t → Bool → Prop where
  | halt {c : TMConfig Q t} {b : Bool}
      (hS : ∀ j, c.workHead j ≤ S)
      (hδ : StepOutcome.halt b ∈
        M.delta c.state (readInput w c.inHead) (fun j => c.workTape j (c.workHead j))) :
      M.Exec w S 0 c c b
  | step {k : Nat} {c c_end : TMConfig Q t} {q' : Q} {inDir : Dir}
      {workAct : Fin t → TapeSym × Dir} {b : Bool}
      (hS : ∀ j, c.workHead j ≤ S)
      (hδ : StepOutcome.cont q' inDir workAct ∈
        M.delta c.state (readInput w c.inHead) (fun j => c.workTape j (c.workHead j)))
      (hrest : M.Exec w S k (applyStep w c q' inDir workAct) c_end b) :
      M.Exec w S (k + 1) c c_end b

/-- Determinism of `DTM.Exec`: step count, final configuration, and output are unique. -/
theorem DTM.exec_deterministic {Q : Type} {t : Nat} {M : DTM Q t} {w : List Bool} {S₁ S₂ : Nat}
    {k₁ k₂ : Nat} {c c₁ c₂ : TMConfig Q t} {b₁ b₂ : Bool}
    (h1 : M.Exec w S₁ k₁ c c₁ b₁) (h2 : M.Exec w S₂ k₂ c c₂ b₂) :
    k₁ = k₂ ∧ c₁ = c₂ ∧ b₁ = b₂ := by
  induction h1 generalizing k₂ S₂ with
  | halt _ hδ1 =>
    cases h2 with
    | halt _ hδ2 =>
      rw [hδ1] at hδ2; cases hδ2; exact ⟨rfl, rfl, rfl⟩
    | step _ hδ2 _ =>
      rw [hδ1] at hδ2; cases hδ2
  | step _ hδ1 _ ih =>
    cases h2 with
    | halt _ hδ2 =>
      rw [hδ1] at hδ2; cases hδ2
    | step _ hδ2 hrest2 =>
      rw [hδ1] at hδ2; cases hδ2
      obtain ⟨hk, hc, hb⟩ := ih hrest2
      exact ⟨congrArg Nat.succ hk, hc, hb⟩

/-- Monotonicity of `DTM.Exec` in the space bound `S`. -/
theorem DTM.exec_mono_space {Q : Type} {t : Nat} {M : DTM Q t} {w : List Bool}
    {S₁ S₂ k : Nat} {c c_end : TMConfig Q t} {b : Bool}
    (hS : S₁ ≤ S₂) (h : M.Exec w S₁ k c c_end b) : M.Exec w S₂ k c c_end b := by
  induction h with
  | halt hs hδ => exact .halt (fun j => Nat.le_trans (hs j) hS) hδ
  | step hs hδ _ ih => exact .step (fun j => Nat.le_trans (hs j) hS) hδ ih

/-- Monotonicity of `NTM.Exec` in the space bound `S`. -/
theorem NTM.exec_mono_space {Q : Type} {t : Nat} {M : NTM Q t} {w : List Bool}
    {S₁ S₂ k : Nat} {c c_end : TMConfig Q t} {b : Bool}
    (hS : S₁ ≤ S₂) (h : M.Exec w S₁ k c c_end b) : M.Exec w S₂ k c c_end b := by
  induction h with
  | halt hs hδ => exact .halt (fun j => Nat.le_trans (hs j) hS) hδ
  | step hs hδ _ ih => exact .step (fun j => Nat.le_trans (hs j) hS) hδ ih

/-- Every `DTM.Exec` run starting at `c` with `workHead j ≤ B` stays within `B + k` space. -/
theorem DTM.exec_space_le_steps {Q : Type} {t : Nat} {M : DTM Q t} {w : List Bool}
    {S k : Nat} {c c_end : TMConfig Q t} {b : Bool} (B : Nat)
    (hB : ∀ j, c.workHead j ≤ B) (h : M.Exec w S k c c_end b) :
    M.Exec w (B + k) k c c_end b := by
  induction h generalizing B with
  | halt _ hδ => exact .halt hB hδ
  | @step k' c c_end q' inDir workAct b _ hδ _ ih =>
    have hB' : ∀ j, (applyStep w c q' inDir workAct).workHead j ≤ B + 1 := fun j => by
      simp only [applyStep, moveWorkHead]
      have hj := hB j
      cases (workAct j).2 <;> simp <;> omega
    have hrest' := ih (B + 1) hB'
    have heq : B + 1 + k' = B + (k' + 1) := by omega
    rw [heq] at hrest'
    exact .step (fun j => Nat.le_trans (hB j) (Nat.le_add_right B (k' + 1))) hδ hrest'

/-- Embeds a deterministic `DTM Q t` as a singleton-branch `NTM Q t`. -/
def DTM.toNTM {Q : Type} {t : Nat} (M : DTM Q t) : NTM Q t where
  start := M.start
  delta q a s := [M.delta q a s]

/-- `M.toNTM.Exec` agrees exactly with `M.Exec`. -/
theorem DTM.toNTM_exec_iff {Q : Type} {t : Nat} (M : DTM Q t) (w : List Bool) (S k : Nat)
    (c c_end : TMConfig Q t) (b : Bool) :
    M.toNTM.Exec w S k c c_end b ↔ M.Exec w S k c c_end b := by
  constructor
  · intro h
    induction h with
    | halt hs hδ =>
      simp only [DTM.toNTM, List.mem_singleton] at hδ
      exact .halt hs hδ.symm
    | step hs hδ _ ih =>
      simp only [DTM.toNTM, List.mem_singleton] at hδ
      exact .step hs hδ.symm ih
  · intro h
    induction h with
    | halt hs hδ =>
      exact .halt hs (by simp [DTM.toNTM, hδ])
    | step hs hδ _ ih =>
      exact .step hs (by simp [DTM.toNTM, hδ]) ih

/-- **Deterministic Logarithmic Space (`L`):** languages decided by a deterministic multi-tape TM
in work space `c * Nat.log2 (n + 1) + c`. -/
def InL (L : Lang) : Prop :=
  ∃ (Q : Type) (_ : FinStates Q) (t : Nat) (M : DTM Q t) (c : Nat),
    ∀ w : List Bool, ∃ steps c_end,
      M.Exec w (c * Nat.log2 (w.length + 1) + c) steps (initConfig M.start t) c_end (L w)

/-- **Nondeterministic Logarithmic Space (`NL`):** languages accepted by a nondeterministic
multi-tape TM in work space `c * Nat.log2 (n + 1) + c`. -/
def InNL (L : Lang) : Prop :=
  ∃ (Q : Type) (_ : FinStates Q) (t : Nat) (M : NTM Q t) (c : Nat),
    ∀ w : List Bool,
      L w = true ↔ ∃ steps c_end,
        M.Exec w (c * Nat.log2 (w.length + 1) + c) steps (initConfig M.start t) c_end true

/-- **Deterministic Polynomial Time (`P`):** languages decided by a deterministic multi-tape TM
halting within `c * (n + 1) ^ k + c` steps. -/
def InP (L : Lang) : Prop :=
  ∃ (Q : Type) (_ : FinStates Q) (t : Nat) (M : DTM Q t) (c k : Nat),
    ∀ w : List Bool, ∃ steps c_end,
      steps ≤ c * (w.length + 1) ^ k + c ∧
      M.Exec w (c * (w.length + 1) ^ k + c) steps (initConfig M.start t) c_end (L w)

/-- **Deterministic Polynomial Space (`PSPACE`):** languages decided by a deterministic multi-tape
TM in work space `c * (n + 1) ^ k + c`. -/
def InPSPACE (L : Lang) : Prop :=
  ∃ (Q : Type) (_ : FinStates Q) (t : Nat) (M : DTM Q t) (c k : Nat),
    ∀ w : List Bool, ∃ steps c_end,
      M.Exec w (c * (w.length + 1) ^ k + c) steps (initConfig M.start t) c_end (L w)

/-- Direct machine inclusion: `L ⊆ NL`. -/
theorem inL_subset_inNL {L : Lang} (h : InL L) : InNL L := by
  obtain ⟨Q, hQ, t, M, c, hM⟩ := h
  refine ⟨Q, hQ, t, M.toNTM, c, fun w => ?_⟩
  obtain ⟨steps, c_end, hex⟩ := hM w
  constructor
  · intro hLw
    rw [hLw] at hex
    exact ⟨steps, c_end, (M.toNTM_exec_iff w _ steps _ c_end true).mpr hex⟩
  · rintro ⟨steps', c_end', hex'⟩
    have hdet := (M.toNTM_exec_iff w _ steps' _ c_end' true).mp hex'
    have ⟨_, _, hb⟩ := DTM.exec_deterministic hex hdet
    exact hb

/-- Direct machine inclusion: `P ⊆ PSPACE`. -/
theorem inP_subset_inPSPACE {L : Lang} (h : InP L) : InPSPACE L := by
  obtain ⟨Q, hQ, t, M, c, k, hM⟩ := h
  refine ⟨Q, hQ, t, M, c, k, fun w => ?_⟩
  obtain ⟨steps, c_end, _, hex⟩ := hM w
  exact ⟨steps, c_end, hex⟩

end PNP.Imm87FixedPointAndTCLogicCore
