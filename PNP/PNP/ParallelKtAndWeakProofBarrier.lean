import PNP.WindowCollapseAndMetaComplexity
import PNP.Depth3TC0AndPRFFrontier
import PNP.BoundedDepthFregeAndInterpolation

/-!
# Parallel Kolmogorov Complexity $KP_{\mathcal{C}}$, Semantic Pseudo-Reductions, and Bounded-Arithmetic Proof-Lower-Bound Barriers

Formalizes and connects three interacting results in meta-complexity, semantic proof complexity,
and bounded-arithmetic proof-lower-bound barriers:

1. **Parallel Kolmogorov Complexity $KP_{\mathcal{C}}$ ↔ Natural Proofs & Constant-Depth PRFs (Carmosino–Juvekar `ECCC TR26-176`):**
   - Defines circuit-class parallel Kolmogorov complexity `HasSmallKP C s y` (`∃ c ∈ C` of size `≤ s`
     whose truth table equals `y`), instantiated concretely on `AC^0[3]`, depth-2 `TC^0`, depth-3
     `TC^0`, and general `OracleCircuit`.
   - Proves the **Counting / Random-Table Incompressibility Theorem**
     (`kp_high_complexity_large_density`): whenever at most `2 ^ (2 ^ n - 1)` truth tables have
     small `KP` in class `C`, `¬HasSmallKP C s y` has `LargeDensity` (`≥ 1 / 2` of all `2 ^ (2 ^ n)`
     truth tables, `invDenom = 2`).
   - Proves the exact **Natural-Property ↔ One-Sided Gap-`KP` Approximator Equivalence**
     (`natural_property_iff_kp_gap_approximator`).
   - Proves **`depth3_tc0_prf_implies_kp_average_case_hard`**, wiring directly into
     `TC0Depth3PRF`, alongside `parity_not_in_kp_ac0`, `ip2_not_in_kp_depth2_tc0`, and the
     `TimeBoundedCompressible` meta-complexity link.

2. **Semantic Proof Systems & Pseudo-Reduction Operators (Alekseev et al. `ECCC TR26-316` & `TR26-319`):**
   - Formalizes `SemanticLineLanguage`, `SemanticDerivation`, and `SemanticRefutation` (subsuming
     `DAGResProof`, `ParityExtendedResProof`, and `FregeProof`).
   - Formalizes `PseudoReductionOp` (size/step-capacity local-consistency closure operator) and
     `MeasurePseudoReductionOp` (measure/width/degree-band pseudo-reduction operator), proving the
     **Master Semantic Lower-Bound Metatheorems** (`pseudo_reduction_forces_semantic_size_lower_bound`
     and `measure_pseudo_reduction_forces_lower_bound`).
   - Instantiates concrete lower bounds for `weakPhpCNF m n` (`WeakPigeon`, `weakPhpCNF_unsat` and
     derived-width `> n / 3` + `2 ^ n` tree-like lower bound) and `gridTseitinCNF m`
     (`m / 16` semantic width → `2 ^ (m ^ 2 / 4096)` `DAGRes` size lower bound) vs. polynomial
     `ParityExtendedRes` (`Res(⊕)`) refutations (`≤ 2 * m ^ 4 + 1`).

3. **Bounded-Arithmetic Unprovability of `Frege`/`EF` Lower Bounds → SNARGs (Hsieh–Jain–Li–Mathialagan `ePrint 2026/1180`):**
   - Formalizes `BoundedArithmeticTheory`, `TautologyGenerator`, `TheoryCannotCertifyHardTautologies`,
     and `SuccinctRefutationArgument`.
   - Proves `unprovability_of_ef_bounds_yields_sound_succinct_argument`,
     `breaking_succinct_arguments_yields_provable_ef_bounds`, and their iff synthesis, plus concrete
     `Peano` unprovability links (`consistency_switched_verifier_unprovable_soundness` and
     `pa_cannot_prove_no_contradiction_trigger`) and `DisjointNPVerifierPair` / `fregeSystem` bridges.

All theorems in Sections 1–2 and the pure core of Section 3 (including the main synthesis theorem
`k12_parallel_kt_and_weak_proof_barrier_synthesis`) use only `[propext, Quot.sound]` (`0`
`Classical.choice`), with `Classical.choice` strictly isolated to upstream `Peano` arithmetic bridges.
-/

namespace PNP.ParallelKtAndWeakProofBarrier

open PNP
open PNP.NaturalProofsBarrier
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.Depth3TC0AndPRFFrontier
open PNP.WindowCollapseAndMetaComplexity

section K12a

open PNP.AC0ParityLowerBound

/-! ## Section 1: Parallel Kolmogorov Complexity $KP_{\mathcal{C}}$ ↔ Natural Proofs & Constant-Depth PRFs -/

/-- Canonical truth-table word type (`List Bool`), unified across all sections of this module. -/
abbrev TTWord := List Bool

/-- Abstract parallel circuit class for circuit-bounded Kolmogorov complexity $KP_{\mathcal{C}}$
(Carmosino–Juvekar `ECCC TR26-176`). -/
structure ParallelCircuitClass where
  Circuit : Type
  varCount : Circuit → Nat
  WellFormed : Circuit → Prop
  size : Circuit → Nat
  eval : Circuit → TTWord → Bool
  table : Nat → Circuit → TTWord
  table_length : ∀ (n : Nat) (c : Circuit), (table n c).length = 2 ^ n

/-- **Circuit-Class Parallel Kolmogorov Complexity (`HasSmallKP C s y`):**
truth table `y` has $KP_{\mathcal{C}}(y) \le s$ iff `y` has length `2 ^ n` and is the truth table
of some well-formed `n`-variable circuit `c ∈ C` of size `≤ s`. -/
def HasSmallKP (C : ParallelCircuitClass) (s : Nat) (y : TTWord) : Prop :=
  ∃ n : Nat, y.length = 2 ^ n ∧
    ∃ c : C.Circuit, C.WellFormed c ∧ C.varCount c = n ∧ C.size c ≤ s ∧ C.table n c = y

/-- Slice-indexed view of `HasSmallKP` fixing `y.length = 2 ^ n`. -/
def HasSmallKPAt (C : ParallelCircuitClass) (n s : Nat) (y : TTWord) : Prop :=
  ∃ c : C.Circuit, C.WellFormed c ∧ C.varCount c = n ∧ C.size c ≤ s ∧ C.table n c = y

private theorem bool_beq_eq_true : ∀ a b : Bool, (a == b) = true ↔ a = b := by decide

private theorem div_lt_of_lt_mul_cf {a m n : Nat} (h : a < m * n) : a / n < m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.mul_zero] at h; omega
  · rcases Nat.lt_or_ge (a / n) m with hlt | hge
    · exact hlt
    · have hmul : m * n ≤ (a / n) * n := Nat.mul_le_mul_right n hge
      have hdiv : (a / n) * n + a % n = a := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod a n
      omega

private theorem two_pow_le_two_pow {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  have hd : ∃ d, b = a + d := ⟨b - a, by omega⟩
  rcases hd with ⟨d, rfl⟩
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
      have ih' : 2 ^ a ≤ 2 ^ (a + d) := ih (by omega)
      rw [← Nat.add_assoc, Nat.pow_succ]
      omega

private theorem two_pow_lt_two_pow {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : 2 ^ (a + 1) ≤ 2 ^ b := two_pow_le_two_pow h
  rw [Nat.pow_succ] at h1
  have hpos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
  omega

private theorem two_pow_injective {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · have hlt2 : 2 ^ a < 2 ^ b := two_pow_lt_two_pow hlt
    omega
  · exact heq
  · have hlt2 : 2 ^ b < 2 ^ a := two_pow_lt_two_pow hgt
    omega

/-- When `y.length = 2 ^ n`, `HasSmallKP C s y` is equivalent to the fixed-slice predicate `HasSmallKPAt C n s y`. -/
theorem hasSmallKP_iff_hasSmallKPAt (C : ParallelCircuitClass) (n s : Nat) (y : TTWord)
    (hy : y.length = 2 ^ n) :
    HasSmallKP C s y ↔ HasSmallKPAt C n s y := by
  constructor
  · rintro ⟨m, hym, c, hwf, hvc, hsz, htab⟩
    have hmn : m = n := two_pow_injective (by rw [← hym, hy])
    subst hmn
    exact ⟨c, hwf, hvc, hsz, htab⟩
  · rintro ⟨c, hwf, hvc, hsz, htab⟩
    exact ⟨n, hy, c, hwf, hvc, hsz, htab⟩

/-- Monotonicity of `HasSmallKP` in the circuit size bound `s`. -/
theorem hasSmallKP_mono {C : ParallelCircuitClass} {s₁ s₂ : Nat} {y : TTWord}
    (hs : s₁ ≤ s₂) (h : HasSmallKP C s₁ y) : HasSmallKP C s₂ y := by
  rcases h with ⟨n, hy, c, hwf, hvc, hsz, htab⟩
  exact ⟨n, hy, c, hwf, hvc, Nat.le_trans hsz hs, htab⟩

/-- Monotone class embedding preserves small `KP` complexity. -/
theorem hasSmallKP_of_embedding {C₁ C₂ : ParallelCircuitClass}
    (f : C₁.Circuit → C₂.Circuit)
    (hf_wf : ∀ c, C₁.WellFormed c → C₂.WellFormed (f c))
    (hf_vc : ∀ c, C₂.varCount (f c) = C₁.varCount c)
    (hf_sz : ∀ c, C₁.WellFormed c → C₂.size (f c) ≤ C₁.size c)
    (hf_tab : ∀ n c, C₁.WellFormed c → C₂.table n (f c) = C₁.table n c)
    {s : Nat} {y : TTWord} (h : HasSmallKP C₁ s y) :
    HasSmallKP C₂ s y := by
  rcases h with ⟨n, hy, c, hwf, hvc, hsz, htab⟩
  refine ⟨n, hy, f c, hf_wf c hwf, ?_, ?_, ?_⟩
  · rw [hf_vc c, hvc]
  · exact Nat.le_trans (hf_sz c hwf) hsz
  · rw [hf_tab n c hwf, htab]

/-- Constructive finite list cover of truth tables achievable with `HasSmallKPAt C n s`. -/
def BoundedSmallTableCount (C : ParallelCircuitClass) (n s bound : Nat) : Prop :=
  ∃ tables : List TTWord, tables.length ≤ bound ∧
    ∀ y : TTWord, HasSmallKPAt C n s y → y ∈ tables

/-- **Usefulness against `ParallelCircuitClass`:** from threshold `n₀`, `P` returns `false` on
every `n`-variable circuit truth table of size `≤ s n`. -/
def UsefulAgainstKPClass (P : TruthTableProperty) (C : ParallelCircuitClass)
    (s : Nat → Nat) : Prop :=
  ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ c : C.Circuit,
    C.WellFormed c → C.varCount c = n → C.size c ≤ s n →
      P n (C.table n c) = false

/-- **One-sided average-case gap-`KP` approximator (`TR26-176`):** `D` rejects every truth table
with `HasSmallKP C (s n) y` from `n₀` onward, yet accepts at least a `1 / invDenom n` fraction
of random `2 ^ n`-bit truth tables. -/
def OneSidedKPGapApproximator (C : ParallelCircuitClass) (s invDenom : Nat → Nat)
    (D : TruthTableProperty) : Prop :=
  (∃ n₀ : Nat, ∀ n ≥ n₀, ∀ y : TTWord, y.length = 2 ^ n →
    HasSmallKP C (s n) y → D n y = false) ∧
  LargeDensity D invDenom

/-- **Exact Equivalence (`natural_property_iff_kp_gap_approximator`, `[propext, Quot.sound]`):**
`P` is a (`LargeDensity`, `UsefulAgainstKPClass`) natural property for `(C, s)` if and only if
`P` is a one-sided average-case gap-`KP` approximator separating `HasSmallKP C (s n)` (`P = false`)
from a `≥ 1 / invDenom` fraction of all `2 ^ n`-bit truth tables (`P = true`). -/
theorem natural_property_iff_kp_gap_approximator
    (P : TruthTableProperty) (C : ParallelCircuitClass) (s invDenom : Nat → Nat) :
    (LargeDensity P invDenom ∧ UsefulAgainstKPClass P C s) ↔
      OneSidedKPGapApproximator C s invDenom P := by
  constructor
  · rintro ⟨hLarge, ⟨n₀, hn₀⟩⟩
    refine ⟨⟨n₀, ?_⟩, hLarge⟩
    intro n hn y hy hkp
    rcases (hasSmallKP_iff_hasSmallKPAt C n (s n) y hy).mp hkp with ⟨c, hwf, hvc, hsz, htab⟩
    rw [← htab]
    exact hn₀ n hn c hwf hvc hsz
  · rintro ⟨⟨n₀, hn₀⟩, hLarge⟩
    refine ⟨hLarge, ⟨n₀, ?_⟩⟩
    intro n hn c hwf hvc hsz
    have hy : (C.table n c).length = 2 ^ n := C.table_length n c
    exact hn₀ n hn (C.table n c) hy ⟨n, hy, c, hwf, hvc, hsz, rfl⟩

/-! ### Constructive List Counting & `kp_high_complexity_large_density` -/

private theorem length_filter_true_add_false {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.filter_cons]
      cases hpa : p a with
      | true =>
          simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.length_cons]
          omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons]
          omega

private def listErase {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: l => if a = b then l else b :: listErase a l

private theorem mem_listErase_of_ne {α : Type} [DecidableEq α] {a x : α} (hne : x ≠ a) :
    ∀ {l : List α}, x ∈ l → x ∈ listErase a l
  | [], hx => nomatch hx
  | b :: l, hx => by
      dsimp only [listErase]
      split_ifs with hab
      · subst hab
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd rfl hne
        · exact hx'
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem b (mem_listErase_of_ne hne hx')

private theorem length_listErase_add_one {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → (listErase a l).length + 1 = l.length
  | [], ha => nomatch ha
  | b :: l, ha => by
      dsimp only [listErase]
      split_ifs with hab
      · rfl
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact absurd rfl hab
        · simp only [List.length_cons]
          have ih := length_listErase_add_one ha'
          omega

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a t ih =>
      intro l₂ hnd hsub
      have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
      have ha_notin : a ∉ t := (List.nodup_cons.mp hnd).1
      have ha_l2 : a ∈ l₂ := hsub a List.mem_cons_self
      have hsub_t : ∀ x ∈ t, x ∈ listErase a l₂ := by
        intro x hx
        have hne : x ≠ a := fun h => ha_notin (h ▸ hx)
        exact mem_listErase_of_ne hne (hsub x (List.mem_cons_of_mem a hx))
      have hlen_ih : t.length ≤ (listErase a l₂).length := ih hnd_t hsub_t
      have hlen_erase : (listErase a l₂).length + 1 = l₂.length :=
        length_listErase_add_one ha_l2
      simp only [List.length_cons]
      omega

private theorem two_pow_eq_two_mul_half (n : Nat) :
    2 ^ (2 ^ n) = 2 * 2 ^ (2 ^ n - 1) := by
  have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hsub : 2 ^ n = (2 ^ n - 1) + 1 := by omega
  conv_lhs => rw [hsub, Nat.pow_succ]
  exact Nat.mul_comm _ 2

/-- Truth-table property built from a computable finite table-cover `enum : Nat → List TTWord`:
accepts `y` iff `y ∉ enum n`. -/
def kpHardFromCover (enum : Nat → List TTWord) : TruthTableProperty :=
  fun n y => !(enum n).contains y

/-- `kpHardFromCover enum n` rejects (`false`) every truth table `y` listed in `enum n`. -/
theorem kpHardFromCover_rejects_cover (enum : Nat → List TTWord)
    {n : Nat} {y : TTWord} (hy : y ∈ enum n) :
    kpHardFromCover enum n y = false := by
  simp only [kpHardFromCover, Bool.not_eq_false', List.contains_eq_mem, decide_eq_true_eq]
  exact hy

private theorem kpHardFromCover_largeDensity (enum : Nat → List TTWord)
    (hbound : ∀ n : Nat, (enum n).length ≤ 2 ^ (2 ^ n - 1)) :
    LargeDensity (kpHardFromCover enum) (fun _ => 2) := by
  intro n
  dsimp only
  have hsum : uniformHits (kpHardFromCover enum) n +
      ((allTruthTables n).filter (fun y => !(kpHardFromCover enum n y))).length = 2 ^ (2 ^ n) := by
    unfold uniformHits; rw [length_filter_true_add_false, allTruthTables_length]
  have hsub : ∀ y ∈ (allTruthTables n).filter (fun y => !(kpHardFromCover enum n y)), y ∈ enum n := by
    intro y hy
    simpa only [List.mem_filter, kpHardFromCover, Bool.not_not, List.contains_eq_mem, decide_eq_true_eq] using
      (List.mem_filter.mp hy).2
  have hle_half : ((allTruthTables n).filter (fun y => !(kpHardFromCover enum n y))).length ≤ 2 ^ (2 ^ n - 1) :=
    Nat.le_trans (nodup_length_le_of_subset ((allTruthTables_nodup n).filter _) hsub) (hbound n)
  have hpow_eq := two_pow_eq_two_mul_half n
  omega

/-- **Counting / Random-Table Incompressibility (`kp_high_complexity_large_density`,
`[propext, Quot.sound]`):**
Whenever a computable finite cover `enum n` of `HasSmallKPAt C n (s n)` has at most
`2 ^ (2 ^ n - 1)` truth tables at slice `n`, the `KP`-hard property
`kpHardFromCover enum` rejects all `HasSmallKP C (s n)` truth tables and has `LargeDensity`
(`≥ 1 / 2` of all `2 ^ (2 ^ n)` truth tables, `invDenom = 2`). -/
theorem kp_high_complexity_large_density
    (C : ParallelCircuitClass) (s : Nat → Nat) (enum : Nat → List TTWord)
    (hcover : ∀ n y, HasSmallKPAt C n (s n) y → y ∈ enum n)
    (hbound : ∀ n : Nat, (enum n).length ≤ 2 ^ (2 ^ n - 1)) :
    LargeDensity (kpHardFromCover enum) (fun _ => 2) ∧
    UsefulAgainstKPClass (kpHardFromCover enum) C s ∧
    OneSidedKPGapApproximator C s (fun _ => 2) (kpHardFromCover enum) :=
  have hL := kpHardFromCover_largeDensity enum hbound
  have hU : UsefulAgainstKPClass (kpHardFromCover enum) C s :=
    ⟨0, fun n _ c hwf hvc hsz => kpHardFromCover_rejects_cover enum (hcover n _ ⟨c, hwf, hvc, hsz, rfl⟩)⟩
  ⟨hL, hU, (natural_property_iff_kp_gap_approximator _ C s _).mp ⟨hL, hU⟩⟩

/-- Guarded cover: keeps `enum n` iff `(enum n).length ≤ 2 ^ (2 ^ n - 1)` so `LargeDensity` holds
for **all `n`**, while preserving usefulness above any threshold `n₀` where the bound holds. -/
def guardedCover (enum : Nat → List TTWord) (n : Nat) : List TTWord :=
  if (enum n).length ≤ 2 ^ (2 ^ n - 1) then enum n else []

/-- Asymptotic counting theorem: if a cover `enum n` stays `≤ 2 ^ (2 ^ n - 1)` from `n₀` onward, the guarded `kpHardFromCover` property has `LargeDensity` everywhere and is useful from `n₀`. -/
theorem kp_high_complexity_large_density_asymptotic
    (C : ParallelCircuitClass) (s : Nat → Nat) (enum : Nat → List TTWord)
    (hcover : ∀ n y, HasSmallKPAt C n (s n) y → y ∈ enum n)
    (hbound : ∃ n₀ : Nat, ∀ n ≥ n₀, (enum n).length ≤ 2 ^ (2 ^ n - 1)) :
    LargeDensity (kpHardFromCover (guardedCover enum)) (fun _ => 2) ∧
    UsefulAgainstKPClass (kpHardFromCover (guardedCover enum)) C s ∧
    OneSidedKPGapApproximator C s (fun _ => 2) (kpHardFromCover (guardedCover enum)) := by
  have hL := kpHardFromCover_largeDensity (guardedCover enum) fun n => by
    unfold guardedCover; split_ifs with h; exact h; exact Nat.zero_le _
  obtain ⟨n₀, hn₀⟩ := hbound
  have hU : UsefulAgainstKPClass (kpHardFromCover (guardedCover enum)) C s := by
    refine ⟨n₀, fun n hn c hwf hvc hsz => kpHardFromCover_rejects_cover _ ?_⟩
    unfold guardedCover
    rw [ite_eq_left_iff.mpr (fun hneg => absurd (hn₀ n hn) hneg)]
    exact hcover n _ ⟨c, hwf, hvc, hsz, rfl⟩
  exact ⟨hL, hU, (natural_property_iff_kp_gap_approximator _ C s _).mp ⟨hL, hU⟩⟩

/-! ### Self-Delimiting Prefix Codec, Enumerator, & Concrete Instantiations (`AC^0[3]`, `TC^0_2`, `TC^0_3`, `OracleCircuit`) -/

/-- Enumerates all binary words of length `≤ s`. -/
def allWordsUpTo : Nat → List TTWord
  | 0 => [[]]
  | s + 1 => [] :: (allWordsUpTo s).map (false :: ·) ++ (allWordsUpTo s).map (true :: ·)

/-- Number of binary words of length `≤ s` is strictly less than `2 ^ (s + 1)`. -/
theorem allWordsUpTo_length_lt : ∀ s : Nat, (allWordsUpTo s).length < 2 ^ (s + 1) := by
  intro s
  induction s with
  | zero => decide
  | succ s ih =>
      rw [allWordsUpTo]
      simp only [List.cons_append, List.length_cons, List.length_append, List.length_map]
      rw [Nat.pow_succ]
      omega

/-- Completeness of `allWordsUpTo s`: every binary word of length `≤ s` belongs to it. -/
theorem mem_allWordsUpTo_of_length_le :
    ∀ {s : Nat} {w : TTWord}, w.length ≤ s → w ∈ allWordsUpTo s := by
  intro s
  induction s with
  | zero =>
      intro w hw
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
      subst hnil
      simp [allWordsUpTo]
  | succ s ih =>
      intro w hw
      cases w with
      | nil => simp [allWordsUpTo]
      | cons b bs =>
          simp only [List.length_cons] at hw
          have hmem : bs ∈ allWordsUpTo s := ih (by omega)
          rw [allWordsUpTo]
          cases b with
          | false =>
              apply List.mem_cons_of_mem
              exact List.mem_append_left _ (List.mem_map_of_mem hmem)
          | true =>
              apply List.mem_cons_of_mem
              exact List.mem_append_right _ (List.mem_map_of_mem hmem)

/-- Binary representation (`0 ↦ []`, LSB-first without trailing zero). -/
private def binNat : Nat → TTWord
  | 0 => []
  | n + 1 => decide ((n + 1) % 2 = 1) :: binNat ((n + 1) / 2)
termination_by n => n
decreasing_by exact Nat.div_lt_self (Nat.succ_pos _) (by decide)

private def unbinNat : TTWord → Nat :=
  List.foldr (fun b acc => 2 * acc + if b then 1 else 0) 0

private theorem unbinNat_binNat : ∀ n : Nat, unbinNat (binNat n) = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => unfold unbinNat binNat; rfl
      | succ k =>
          unfold unbinNat
          rw [binNat, List.foldr_cons]
          have hih : List.foldr (fun b acc => 2 * acc + if b = true then 1 else 0) 0
              (binNat ((k + 1) / 2)) = (k + 1) / 2 :=
            ih ((k + 1) / 2) (Nat.div_lt_self (Nat.succ_pos k) (by decide))
          rw [hih]
          rcases Nat.mod_two_eq_zero_or_one (k + 1) with hm | hm
          · simp only [hm, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            have := Nat.div_add_mod (k + 1) 2; rw [hm, Nat.add_zero] at this; exact this
          · simp only [hm, decide_true, ↓reduceIte]
            have := Nat.div_add_mod (k + 1) 2; rw [hm] at this; exact this

/-- Self-delimiting unary-length-prefixed encoding of `Nat`. -/
def encodeNatPF (n : Nat) : TTWord :=
  let b := binNat n
  List.replicate b.length true ++ [false] ++ b

private def readOnesPF : Nat → TTWord → Option (Nat × TTWord)
  | _, [] => none
  | k, false :: rest =>
      if rest.length < k then none
      else
        let bits := rest.take k
        let val := unbinNat bits
        if binNat val == bits then some (val, rest.drop k) else none
  | k, true :: rest => readOnesPF (k + 1) rest

/-- Prefix-free decoder inverse to `encodeNatPF`. -/
def parseNatPF (xs : TTWord) : Option (Nat × TTWord) :=
  readOnesPF 0 xs

private theorem readOnesPF_replicate (k m : Nat) (rest : TTWord) :
    readOnesPF m (List.replicate k true ++ rest) = readOnesPF (m + k) rest := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append, readOnesPF, ih (m + 1), Nat.add_assoc, Nat.add_comm 1 k]

private theorem beq_self_ttword : ∀ xs : TTWord, (xs == xs) = true
  | [] => rfl
  | false :: xs => beq_self_ttword xs
  | true :: xs => beq_self_ttword xs

/-- Round-trip decoding identity `parseNatPF (encodeNatPF n ++ rest) = some (n, rest)`. -/
theorem parseNatPF_encodeNatPF (n : Nat) (rest : TTWord) :
    parseNatPF (encodeNatPF n ++ rest) = some (n, rest) := by
  unfold parseNatPF encodeNatPF
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [readOnesPF_replicate, Nat.zero_add]
  simp only [readOnesPF]
  have hnotlt : ¬ (binNat n ++ rest).length < (binNat n).length := by
    rw [List.length_append]
    omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnotlt)]
  have htake : (binNat n ++ rest).take (binNat n).length = binNat n := by
    rw [List.take_left]
  have hdrop : (binNat n ++ rest).drop (binNat n).length = rest := by
    rw [List.drop_left]
  rw [htake, hdrop, unbinNat_binNat]
  rw [beq_self_ttword]
  rfl

private def encodeListBodyPF {α : Type} (enc : α → TTWord) : List α → TTWord
  | [] => []
  | a :: l => enc a ++ encodeListBodyPF enc l

/-- Prefix-free list encoding prepending `encodeNatPF l.length` to element encodings. -/
def encodeListPF {α : Type} (enc : α → TTWord) (l : List α) : TTWord :=
  encodeNatPF l.length ++ encodeListBodyPF enc l

private def parseListCountPF {α : Type} (p : TTWord → Option (α × TTWord)) :
    Nat → TTWord → Option (List α × TTWord)
  | 0, xs => some ([], xs)
  | k + 1, xs =>
      match p xs with
      | none => none
      | some (a, xs1) =>
          match parseListCountPF p k xs1 with
          | none => none
          | some (l, xs2) => some (a :: l, xs2)

/-- Prefix-free list decoder inverse to `encodeListPF`. -/
def parseListPF {α : Type} (p : TTWord → Option (α × TTWord)) (xs : TTWord) :
    Option (List α × TTWord) :=
  match parseNatPF xs with
  | none => none
  | some (len, xs1) => parseListCountPF p len xs1

private theorem parseListCountPF_encodeListBodyPF {α : Type} (enc : α → TTWord)
    (p : TTWord → Option (α × TTWord))
    (hp : ∀ a rest, p (enc a ++ rest) = some (a, rest)) :
    ∀ (l : List α) (rest : TTWord),
      parseListCountPF p l.length (encodeListBodyPF enc l ++ rest) = some (l, rest) := by
  intro l
  induction l with
  | nil => intro rest; rfl
  | cons a l ih =>
      intro rest
      simp only [List.length_cons, encodeListBodyPF, List.append_assoc, parseListCountPF]
      rw [hp a (encodeListBodyPF enc l ++ rest)]
      dsimp only
      rw [ih rest]

/-- Round-trip decoding identity for `parseListPF` on `encodeListPF`. -/
theorem parseListPF_encodeListPF {α : Type} (enc : α → TTWord)
    (p : TTWord → Option (α × TTWord))
    (hp : ∀ a rest, p (enc a ++ rest) = some (a, rest))
    (l : List α) (rest : TTWord) :
    parseListPF p (encodeListPF enc l ++ rest) = some (l, rest) := by
  unfold parseListPF encodeListPF
  rw [List.append_assoc, parseNatPF_encodeNatPF]
  exact parseListCountPF_encodeListBodyPF enc p hp l rest

/-- Prefix-free binary encoding of an `AC0GateOp` (`AC^0[3]`). -/
def encodeAC0Gate : AC0GateOp → TTWord
  | .const b => [false, false, false, b]
  | .input idx => [false, false, true] ++ encodeNatPF idx
  | .neg s => [false, true, false] ++ encodeNatPF s
  | .andGate srcs => [false, true, true] ++ encodeListPF encodeNatPF srcs
  | .orGate srcs => [true, false, false] ++ encodeListPF encodeNatPF srcs
  | .mod3 srcs => [true, false, true] ++ encodeListPF encodeNatPF srcs

/-- Prefix-free decoder for `AC0GateOp` inverse to `encodeAC0Gate`. -/
def parseAC0Gate : TTWord → Option (AC0GateOp × TTWord)
  | false :: false :: false :: b :: rest => some (.const b, rest)
  | false :: false :: true :: rest =>
      match parseNatPF rest with
      | none => none
      | some (idx, rest1) => some (.input idx, rest1)
  | false :: true :: false :: rest =>
      match parseNatPF rest with
      | none => none
      | some (s, rest1) => some (.neg s, rest1)
  | false :: true :: true :: rest =>
      match parseListPF parseNatPF rest with
      | none => none
      | some (srcs, rest1) => some (.andGate srcs, rest1)
  | true :: false :: false :: rest =>
      match parseListPF parseNatPF rest with
      | none => none
      | some (srcs, rest1) => some (.orGate srcs, rest1)
  | true :: false :: true :: rest =>
      match parseListPF parseNatPF rest with
      | none => none
      | some (srcs, rest1) => some (.mod3 srcs, rest1)
  | _ => none

/-- Round-trip decoding identity for `parseAC0Gate` on `encodeAC0Gate`. -/
theorem parseAC0Gate_encodeAC0Gate (g : AC0GateOp) (rest : TTWord) :
    parseAC0Gate (encodeAC0Gate g ++ rest) = some (g, rest) := by
  cases g with
  | const _ => rfl
  | input _ | neg _ =>
      simp only [encodeAC0Gate, List.cons_append, List.nil_append, parseAC0Gate, parseNatPF_encodeNatPF]
  | andGate _ | orGate _ | mod3 _ =>
      simp only [encodeAC0Gate, List.cons_append, List.nil_append, parseAC0Gate,
        parseListPF_encodeListPF encodeNatPF parseNatPF parseNatPF_encodeNatPF]

/-- Prefix-free binary encoding and decoder for `AC0Circuit` (`AC^0[3]`). -/
def encodeAC0 (C : AC0Circuit) : TTWord :=
  encodeNatPF C.varCount ++ encodeListPF encodeAC0Gate C.gates ++ encodeNatPF C.output

/-- Prefix-free decoder for `AC0Circuit` inverse to `encodeAC0`. -/
def parseAC0 (xs : TTWord) : Option AC0Circuit :=
  match parseNatPF xs with
  | none => none
  | some (vc, xs1) =>
      match parseListPF parseAC0Gate xs1 with
      | none => none
      | some (gs, xs2) =>
          match parseNatPF xs2 with
          | none => none
          | some (out, xs3) => if xs3.isEmpty then some ⟨vc, gs, out⟩ else none

/-- Round-trip decoding identity `parseAC0 (encodeAC0 C) = some C`. -/
theorem parseAC0_encodeAC0 (C : AC0Circuit) : parseAC0 (encodeAC0 C) = some C := by
  unfold parseAC0 encodeAC0
  rw [List.append_assoc, parseNatPF_encodeNatPF]
  dsimp only
  rw [parseListPF_encodeListPF encodeAC0Gate parseAC0Gate parseAC0Gate_encodeAC0Gate]
  dsimp only
  rw [← List.append_nil (encodeNatPF C.output), parseNatPF_encodeNatPF]
  rfl

/-- Decidable `Bool` checker for `AC0Circuit.WellFormed`. -/
def ac0WellFormedB (C : AC0Circuit) : Bool :=
  decide (C.output < C.gates.length) &&
  (List.finRange C.gates.length).all (fun i => (C.gates[i.val]).valid C.varCount i.val)

/-- Boolean checker `ac0WellFormedB C` agrees with `C.WellFormed`. -/
theorem ac0WellFormedB_eq_true_iff (C : AC0Circuit) :
    ac0WellFormedB C = true ↔ C.WellFormed := by
  simp only [ac0WellFormedB, AC0Circuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, true_implies]

/-- Depth-`≤ d` `AC^0[3]` circuit class measured by self-delimiting description length. -/
def ac0_3Class (d : Nat) : ParallelCircuitClass where
  Circuit := AC0Circuit
  varCount := AC0Circuit.varCount
  WellFormed := fun C => C.WellFormed ∧ C.depth ≤ d
  size := fun C => (encodeAC0 C).length
  eval := AC0Circuit.eval
  table := ac0Table
  table_length := ac0Table_length

/-- Decidable finite cover of all `HasSmallKPAt (ac0_3Class d) n s` truth tables. -/
def ac0SmallTables (d n s : Nat) : List TTWord :=
  (allWordsUpTo s).filterMap fun w =>
    match parseAC0 w with
    | some C =>
        if ac0WellFormedB C && decide (C.depth ≤ d) && decide (C.varCount = n) then
          some (ac0Table n C)
        else none
    | none => none

private theorem filterMap_length_le {α β : Type} (f : α → Option β) (l : List α) :
    (l.filterMap f).length ≤ l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.filterMap_cons]
      cases f a with
      | none => simp only [List.length_cons]; omega
      | some b => simp only [List.length_cons]; omega

/-- Strict cardinality bound `(ac0SmallTables d n s).length < 2 ^ (s + 1)`. -/
theorem ac0SmallTables_length_lt (d n s : Nat) :
    (ac0SmallTables d n s).length < 2 ^ (s + 1) := by
  unfold ac0SmallTables
  exact Nat.lt_of_le_of_lt (filterMap_length_le _ (allWordsUpTo s)) (allWordsUpTo_length_lt s)

/-- Coverage lemma: every truth table with `HasSmallKPAt (ac0_3Class d) n s y` lies in `ac0SmallTables d n s`. -/
theorem ac0SmallTables_covers (d n s : Nat) (y : TTWord)
    (h : HasSmallKPAt (ac0_3Class d) n s y) :
    y ∈ ac0SmallTables d n s := by
  rcases h with ⟨C, ⟨hwf, hd⟩, hvc, hsz, htab⟩
  change AC0Circuit at C
  unfold ac0SmallTables
  rw [List.mem_filterMap]
  refine ⟨encodeAC0 C, mem_allWordsUpTo_of_length_le hsz, ?_⟩
  rw [parseAC0_encodeAC0]
  dsimp only
  have hwfb : ac0WellFormedB C = true := (ac0WellFormedB_eq_true_iff C).mpr hwf
  simp only [hwfb, Bool.true_and]
  have hcond : (decide (C.depth ≤ d) && decide (C.varCount = n)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hd, hvc⟩
  rw [ite_eq_left_iff.mpr (fun hneg => absurd hcond hneg)]
  exact congrArg some htab

/-- Explicit `AC^0[3]` high-`KP` property (Carmosino–Juvekar `TR26-176`). -/
theorem kp_high_complexity_ac0_3 (d : Nat) (s : Nat → Nat)
    (hs : ∃ n₀ : Nat, ∀ n ≥ n₀, s n + 2 ≤ 2 ^ n) :
    LargeDensity (kpHardFromCover (guardedCover (fun n => ac0SmallTables d n (s n)))) (fun _ => 2) ∧
    UsefulAgainstKPClass (kpHardFromCover (guardedCover (fun n => ac0SmallTables d n (s n)))) (ac0_3Class d) s ∧
    OneSidedKPGapApproximator (ac0_3Class d) s (fun _ => 2)
      (kpHardFromCover (guardedCover (fun n => ac0SmallTables d n (s n)))) := by
  apply kp_high_complexity_large_density_asymptotic (ac0_3Class d) s (fun n => ac0SmallTables d n (s n))
  · intro n y hy
    exact ac0SmallTables_covers d n (s n) y hy
  · obtain ⟨n₀, hn₀⟩ := hs
    refine ⟨n₀, fun n hn => ?_⟩
    have hlt := ac0SmallTables_length_lt d n (s n)
    have hpow : 2 ^ (s n + 1) ≤ 2 ^ (2 ^ n - 1) :=
      two_pow_le_two_pow (by have := hn₀ n hn; omega)
    omega

/-- Gate count of an `AC0Circuit` is bounded above by its prefix-free encoding length `(encodeAC0 C).length`. -/
theorem ac0_gates_length_le_encodeAC0 (C : AC0Circuit) :
    C.gates.length ≤ (encodeAC0 C).length := by
  have henc_pos : ∀ g : AC0GateOp, 1 ≤ (encodeAC0Gate g).length := by
    intro g
    cases g <;> simp only [encodeAC0Gate, List.length_cons, List.length_nil, List.length_append] <;> omega
  have hbody : ∀ l : List AC0GateOp, l.length ≤ (encodeListBodyPF encodeAC0Gate l).length := by
    intro l
    induction l with
    | nil => rfl
    | cons g gs ih =>
        simp only [List.length_cons, encodeListBodyPF, List.length_append]
        have hg := henc_pos g
        omega
  unfold encodeAC0 encodeListPF
  simp only [List.length_append]
  have hb := hbody C.gates
  omega

/-- Truth table of the `n`-variable parity function. -/
def parityTable (n : Nat) : TTWord :=
  (ConstructiveKarpLipton.wordsOfLen n).map parityWord

/-- Length of `parityTable n` is `2 ^ n`. -/
theorem parityTable_length (n : Nat) : (parityTable n).length = 2 ^ n := by
  simp [parityTable, ConstructiveKarpLipton.wordsOfLen_length]

private theorem list_eq_of_map_eq {α β : Type} :
    ∀ {l : List α} {f g : α → β}, l.map f = l.map g → ∀ x ∈ l, f x = g x
  | [], _, _, _, _, hx => nomatch hx
  | _ :: _, _, _, h, _, hx => by
      simp only [List.map_cons, List.cons.injEq] at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact list_eq_of_map_eq h.2 _ hx'

/-- **`AC^0[3]` Parity Lower Bound in `KP` Form (`parity_not_in_kp_ac0`):** no polynomial-size
depth-`d` `AC^0[3]` circuit family achieves `HasSmallKPAt (ac0_3Class d) n (A * (n + 2) ^ k) (parityTable n)`
for all `n`. -/
theorem parity_not_in_kp_ac0 (d A k : Nat) :
    ∀ C : Nat → AC0Circuit,
      (∀ n : Nat, (ac0_3Class d).WellFormed (C n)) →
      (∀ n : Nat, (ac0_3Class d).varCount (C n) = n) →
      (∀ n : Nat, (ac0_3Class d).size (C n) ≤ A * (n + 2) ^ k) →
        ¬ ∀ n : Nat, (ac0_3Class d).table n (C n) = parityTable n := by
  intro C hwf hvc hsz heq
  apply parity_not_in_AC0 d A k C
    (fun n => (hwf n).1) hvc (fun n => (hwf n).2)
    (fun n => Nat.le_trans (ac0_gates_length_le_encodeAC0 (C n)) (hsz n))
  intro n x hx
  exact list_eq_of_map_eq (heq n) x hx

/-! ### Depth-2 `TC^0` and Depth-3 `TC^0` `KP` Instantiations + `TC0Depth3PRF` Hardness -/

/-- Depth-`≤ d` `TC^0` circuit class (in particular `d = 2` and `d = 3`), measured by
canonical clamped description length `(encodeTC0 (clampTC0 C)).length`. -/
def tc0Class (d : Nat) : ParallelCircuitClass where
  Circuit := TC0Circuit
  varCount := TC0Circuit.varCount
  WellFormed := fun C => C.WellFormed ∧ C.depth ≤ d
  size := fun C => (encodeTC0 (clampTC0 C)).length
  eval := TC0Circuit.eval
  table := tc0Table
  table_length := tc0Table_length

/-- Parallel circuit class of depth-`≤ 2` `TC^0` circuits. -/
abbrev depth2TC0Class : ParallelCircuitClass := tc0Class 2
/-- Parallel circuit class of depth-`≤ 3` `TC^0` circuits. -/
abbrev depth3TC0Class : ParallelCircuitClass := tc0Class 3

/-- Monotone inclusion `HasSmallKP depth2TC0Class s y → HasSmallKP depth3TC0Class s y`. -/
theorem depth2TC0_embeds_depth3TC0 {s : Nat} {y : TTWord} :
    HasSmallKP depth2TC0Class s y → HasSmallKP depth3TC0Class s y :=
  @hasSmallKP_of_embedding depth2TC0Class depth3TC0Class (fun C => C)
    (fun _ ⟨hwf, hd⟩ => ⟨hwf, Nat.le_trans hd (by decide)⟩)
    (fun _ => rfl) (fun _ _ => Nat.le_refl _) (fun _ _ _ => rfl) s y

/-- Decidable finite cover of `HasSmallKPAt (tc0Class d) n s`, enumerating `parseTC0` over all
binary words of length `≤ s` (strictly `< 2 ^ (s + 1)` truth tables). -/
def tc0SmallTables (n s : Nat) : List TTWord :=
  (allWordsUpTo s).filterMap fun w =>
    match parseTC0 w with
    | some C =>
        if decide (C.varCount = n) then
          some (tc0Table n C)
        else none
    | none => none

/-- Strict cardinality bound `(tc0SmallTables n s).length < 2 ^ (s + 1)`. -/
theorem tc0SmallTables_length_lt (n s : Nat) :
    (tc0SmallTables n s).length < 2 ^ (s + 1) := by
  unfold tc0SmallTables
  exact Nat.lt_of_le_of_lt (filterMap_length_le _ (allWordsUpTo s)) (allWordsUpTo_length_lt s)

/-- Coverage lemma: every truth table with `HasSmallKPAt (tc0Class d) n s y` lies in `tc0SmallTables n s`. -/
theorem tc0SmallTables_covers (d n s : Nat) (y : TTWord)
    (h : HasSmallKPAt (tc0Class d) n s y) :
    y ∈ tc0SmallTables n s := by
  rcases h with ⟨C, ⟨hwf, _hd⟩, hvc, hsz, htab⟩
  change TC0Circuit at C
  unfold tc0SmallTables
  rw [List.mem_filterMap]
  refine ⟨encodeTC0 (clampTC0 C), mem_allWordsUpTo_of_length_le hsz, ?_⟩
  rw [parseTC0_encodeTC0]
  dsimp only
  have hvc_c : (clampTC0 C).varCount = n := hvc
  have htab_c : tc0Table n (clampTC0 C) = y := by
    have ht := clampTC0_table hwf
    have hvc' : C.varCount = n := hvc
    rw [← hvc']
    simpa only [clampTC0, hvc'] using ht.trans (by rw [hvc']; exact htab)
  rw [ite_eq_left_iff.mpr (fun hneg => absurd (by simpa only [decide_eq_true_eq] using hvc_c) hneg), htab_c]

/-- Counting theorem for depth-2 `TC^0` and depth-3 `TC^0`. -/
theorem kp_high_complexity_tc0 (d : Nat) (s : Nat → Nat)
    (hs : ∃ n₀ : Nat, ∀ n ≥ n₀, s n + 2 ≤ 2 ^ n) :
    LargeDensity (kpHardFromCover (guardedCover (fun n => tc0SmallTables n (s n)))) (fun _ => 2) ∧
    UsefulAgainstKPClass (kpHardFromCover (guardedCover (fun n => tc0SmallTables n (s n)))) (tc0Class d) s ∧
    OneSidedKPGapApproximator (tc0Class d) s (fun _ => 2)
      (kpHardFromCover (guardedCover (fun n => tc0SmallTables n (s n)))) := by
  apply kp_high_complexity_large_density_asymptotic (tc0Class d) s (fun n => tc0SmallTables n (s n))
  · intro n y hy
    exact tc0SmallTables_covers d n (s n) y hy
  · obtain ⟨n₀, hn₀⟩ := hs
    refine ⟨n₀, fun n hn => ?_⟩
    have hlt := tc0SmallTables_length_lt n (s n)
    have hpow : 2 ^ (s n + 1) ≤ 2 ^ (2 ^ n - 1) :=
      two_pow_le_two_pow (by have := hn₀ n hn; omega)
    omega

/-- **Depth-2 `TC^0` Inner-Product Lower Bound (`ip2_not_in_kp_depth2_tc0`):** any depth-2 `MAJ ∘ LTF`
circuit computing `ip2` on `2 * n` bits requires `(gates.length + 1) * (2 * W + 1) ≥ 2 ^ (n / 2)`. -/
theorem ip2_not_in_kp_depth2_tc0 (n W : Nat) (C : Depth2MAJLTFCircuit (2 * n))
    (hW : ∀ g ∈ C.gates, g.weightSum ≤ W)
    (hcomp : ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n,
      ∀ y ∈ ConstructiveKarpLipton.wordsOfLen n, C.eval (x ++ y) = ip2 x y) :
    2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1) :=
  (ip2_depth2_tc0_exp_lower_bound n W C hW hcomp).2

/-- Connecting `UsefulAgainstKPClass` at `depth3CodePolyBound A k` directly to
`UsefulAgainstDepth3TC0 P A k`. -/
theorem usefulAgainstKP_depth3_implies_usefulAgainstDepth3TC0
    (P : TruthTableProperty) (A k : Nat)
    (hKP : UsefulAgainstKPClass P depth3TC0Class (depth3CodePolyBound A k)) :
    UsefulAgainstDepth3TC0 P A k := by
  obtain ⟨n₀, hn₀⟩ := hKP
  refine ⟨n₀, fun n hn C hwf hvc hd hgates hwire hwt => ?_⟩
  have hpoly : (encodeTC0 (clampTC0 C)).length ≤ depth3CodePolyBound A k n :=
    encodeTC0_clampTC0_poly_le C hwf hvc hgates hwire hwt
  exact hn₀ n hn C ⟨hwf, hd⟩ hvc hpoly

/-- **Choice-Free PRF Hardness for Gap-`KP` (`depth3_tc0_prf_implies_kp_average_case_hard_choice_free`,
100% `[propext, Quot.sound]`):**
Wiring directly into `no_natural_proof_against_depth3_tc0_choice_free`, any depth-3 `TC^0` PRF
ensemble `F` secure against non-uniform `OracleCircuit` distinguishers (`CircuitPRFSecure`) blocks
every `CircuitConstructiveProperty` from being a one-sided average-case `OneSidedKPGapApproximator`
for `depth3TC0Class` at polynomial bound `depth3CodePolyBound A k`. -/
theorem depth3_tc0_prf_implies_kp_average_case_hard_choice_free {A k : Nat} {invDenom : Nat → Nat}
    (F : TC0PRFEnsemble 3 A k)
    (hWire : ∀ (n : Nat) (s : Fin (F.seedCount n)), tc0WireCount (F.fn n s) ≤ A * (n + 2) ^ k)
    (P : TruthTableProperty) (D : Nat → Nat)
    (hCons : CircuitConstructiveProperty P D)
    (hSec : CircuitPRFSecure (tc0PRFToPRFEnsemble F hWire) D invDenom) :
    ¬ OneSidedKPGapApproximator depth3TC0Class (depth3CodePolyBound A k) invDenom P := by
  intro hApprox
  have hnat := (natural_property_iff_kp_gap_approximator P depth3TC0Class
    (depth3CodePolyBound A k) invDenom).mpr hApprox
  obtain ⟨C_dist, hCD⟩ := hCons
  let Fens := tc0PRFToPRFEnsemble F hWire
  refine no_natural_proof_against_depth3_tc0_choice_free F hWire
    (fun Q => ∀ n T, T.length = 2 ^ n → Q n T = ConstructiveKarpLipton.evalPure (C_dist n) T)
    (fun Q hQ => ?_) P ⟨fun n T hT => ((hCD n).2.2.2 T hT).symm, hnat.1,
      usefulAgainstKP_depth3_implies_usefulAgainstDepth3TC0 P A k hnat.2⟩
  rintro ⟨n₀, hn₀⟩
  apply hSec C_dist (fun n => ⟨(hCD n).1, (hCD n).2.1, (hCD n).2.2.1⟩)
  refine ⟨n₀, fun n hn => ?_⟩
  have hDist := hn₀ n hn
  unfold DistinguishesPRFWithInvAdvantage at hDist ⊢
  have hu : uniformHits Q n =
      uniformHits (fun n T => ConstructiveKarpLipton.evalPure (C_dist n) T) n := by
    unfold uniformHits
    congr 1
    exact List.filter_congr fun T hT => hQ n T ((mem_allTruthTables_iff n T).mp hT)
  have hf : prfHits Fens Q n =
      prfHits Fens (fun n T => ConstructiveKarpLipton.evalPure (C_dist n) T) n := by
    unfold prfHits
    congr 1
    exact List.filter_congr fun s _ =>
      hQ n _ (ConstructiveKarpLipton.circuitTable_length n (Fens.fn n s))
  have hgap : prfDistinguishGap Fens Q n =
      prfDistinguishGap Fens (fun n T => ConstructiveKarpLipton.evalPure (C_dist n) T) n := by
    unfold prfDistinguishGap
    rw [hu, hf]
  rwa [← hgap]

/-- **PRF Hardness for Gap-`KP` (`depth3_tc0_prf_implies_kp_average_case_hard`):**
Wiring directly into `TC0Depth3PRF`, any depth-3 `TC^0` PRF ensemble blocks every
`ConstructiveProperty` (and non-uniform `CircuitConstructiveProperty`) from being a
one-sided average-case `OneSidedKPGapApproximator` for `depth3TC0Class` at polynomial bound
`depth3CodePolyBound A k` (first conjunct inherits `Classical.choice` from `TC0Depth3PRF`/`BinaryMachine`). -/
theorem depth3_tc0_prf_implies_kp_average_case_hard {A k : Nat} {invDenom : Nat → Nat}
    (F : TC0Depth3PRF A k invDenom) :
    (∀ P : TruthTableProperty, ConstructiveProperty P →
      ¬ OneSidedKPGapApproximator depth3TC0Class (depth3CodePolyBound A k) invDenom P) ∧
    (∀ (P : TruthTableProperty) (D : Nat → Nat),
      CircuitConstructiveProperty P D →
      CircuitPRFSecure (tc0PRFToPRFEnsemble F.ens F.wireCount_le) D invDenom →
      ¬ OneSidedKPGapApproximator depth3TC0Class (depth3CodePolyBound A k) invDenom P) := by
  refine ⟨fun P hCons hApprox => ?_, fun P D hCons hSec =>
    depth3_tc0_prf_implies_kp_average_case_hard_choice_free F.ens F.wireCount_le P D hCons hSec⟩
  have hnat := (natural_property_iff_kp_gap_approximator P depth3TC0Class
    (depth3CodePolyBound A k) invDenom).mpr hApprox
  exact (no_natural_proof_against_depth3_tc0_under_prf F P).1
    ⟨hCons, hnat.1, usefulAgainstKP_depth3_implies_usefulAgainstDepth3TC0 P A k hnat.2⟩

/-- General `OracleCircuit` class measured by bit-encoded length
`(OracleCircuit.encode C).length`. -/
def oracleCircuitClass : ParallelCircuitClass where
  Circuit := OracleCircuit.Circuit
  varCount := OracleCircuit.Circuit.varCount
  WellFormed := OracleCircuit.Circuit.WellFormed
  size := fun C => (OracleCircuit.encode C).length
  eval := ConstructiveKarpLipton.evalPure
  table := ConstructiveKarpLipton.circuitTable
  table_length := ConstructiveKarpLipton.circuitTable_length

/-- Definitional equivalence between `UsefulAgainstKPClass P oracleCircuitClass S` and `UsefulAgainstBitSize P S`. -/
theorem usefulAgainstKP_oracle_iff_usefulAgainstBitSize
    (P : TruthTableProperty) (S : Nat → Nat) :
    UsefulAgainstKPClass P oracleCircuitClass S ↔ UsefulAgainstBitSize P S := by
  rfl

/-- **Time-Bounded Compressibility Meta-Complexity Link (`time_bounded_compressible_implies_hasSmallKP`):**
any truth table generated bit-by-bit in time `t_step` by a `BinaryMachine` program `(p, d)`
(`TableBitGenerates`) has polynomial `HasSmallKP oracleCircuitClass` complexity
`(8 * (1323 * (p.length + d.length + n + t_step + 2) ^ 3) ^ 2)` (inherits `Classical.choice`
from `WindowCollapseAndMetaComplexity.bounded_time_generator_induces_small_circuit`). -/
theorem time_bounded_compressible_implies_hasSmallKP
    (p : BinaryMachine.Program) (d T : TTWord) (n t_step : Nat)
    (hT : T.length = 2 ^ n) (hgen : TableBitGenerates p d T n t_step) :
    HasSmallKP oracleCircuitClass
      (8 * (1323 * (p.length + d.length + n + t_step + 2) ^ 3) ^ 2) T := by
  obtain ⟨C, hsz, hwf, hvc, heval⟩ := bounded_time_generator_induces_small_circuit p d T n t_step hgen
  refine ⟨n, hT, C, hwf, hvc, hsz, ?_⟩
  have hmap : oracleCircuitClass.table n C =
      (ConstructiveKarpLipton.wordsOfLen n).map (ConstructiveKarpLipton.evalTable n T) := by
    change ConstructiveKarpLipton.circuitTable n C = _
    unfold ConstructiveKarpLipton.circuitTable
    refine List.map_congr_left fun x hx => ?_
    exact heval x ((ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hx)
  rw [hmap]
  exact ConstructiveKarpLipton.map_evalTable_eq_of_length hT

end K12a

section K12b

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation

/-! ## Section 2: Semantic Proof Systems, Pseudo-Reduction Operators (`TR26-316`), & `WeakPigeon` / `Res(⊕)` Separation -/

/-- Abstract line language for a semantic proof system over `n` Boolean variables (`TR26-316`). -/
structure SemanticLineLanguage (n : Nat) where
  Line : Type
  eval : Line → Assignment n → Bool
  measure : Line → Nat
  bot : Line
  bot_eval : ∀ a : Assignment n, eval bot a = false

/-- A single step of a semantic derivation over `cnf` in line language `L`.
`axiomGroup cs` must carry an explicit subset `cs ⊆ cnf` (with `cs.length ≤ 1` for single-axiom
proof systems such as Resolution and Frege, preventing 1-step collapse of `CNF` unsatisfiability). -/
inductive SemanticStep {n : Nat} (L : SemanticLineLanguage n) (cnf : CNF n) where
  | axiomGroup (cs : List (Clause n)) (hcs : ∀ c ∈ cs, c ∈ cnf) (line : L.Line)
      (hsound : ∀ a : Assignment n, (∀ c ∈ cs, Clause.eval c a = true) → L.eval line a = true)
  | tautology (line : L.Line) (hsound : ∀ a : Assignment n, L.eval line a = true)
  | infer (deps : List Nat) (line : L.Line)

/-- Extract the derived semantic line produced by a `SemanticStep`. -/
def SemanticStep.line {n : Nat} {L : SemanticLineLanguage n} {cnf : CNF n} :
    SemanticStep L cnf → L.Line
  | .axiomGroup _ _ l _ => l
  | .tautology l _ => l
  | .infer _ l => l

/-- Number of CNF axiom clauses cited by a `SemanticStep` (`0` for tautologies and inferences). -/
def SemanticStep.axiomFanIn {n : Nat} {L : SemanticLineLanguage n} {cnf : CNF n} :
    SemanticStep L cnf → Nat
  | .axiomGroup cs _ _ _ => cs.length
  | .tautology _ _ => 0
  | .infer _ _ => 0

/-- Number of premise indices cited by a `SemanticStep` (`0` for axioms and tautologies). -/
def SemanticStep.arity {n : Nat} {L : SemanticLineLanguage n} {cnf : CNF n} :
    SemanticStep L cnf → Nat
  | .axiomGroup _ _ _ _ => 0
  | .tautology _ _ => 0
  | .infer deps _ => deps.length

/-- Stepwise semantic soundness relative to previously derived lines `prev`. -/
def SemanticStep.Valid {n : Nat} {L : SemanticLineLanguage n} {cnf : CNF n}
    (prev : List L.Line) : SemanticStep L cnf → Prop
  | .axiomGroup _ _ _ _ => True
  | .tautology _ _ => True
  | .infer deps line =>
      (∀ i ∈ deps, i < prev.length) ∧
      ∀ a : Assignment n, (∀ d ∈ deps.filterMap (fun i => prev[i]?), L.eval d a = true) →
        L.eval line a = true

/-- Recursive validity predicate checking a sequence of `SemanticStep`s against accumulated derived lines `prev`. -/
def semanticStepsValid {n : Nat} {L : SemanticLineLanguage n} {cnf : CNF n} :
    List L.Line → List (SemanticStep L cnf) → Prop
  | _, [] => True
  | prev, s :: rest => s.Valid prev ∧ semanticStepsValid (prev ++ [s.line]) rest

/-- Extract the list of derived lines from a list of `SemanticStep`s. -/
def semanticLines {n : Nat} {L : SemanticLineLanguage n} {cnf : CNF n}
    (steps : List (SemanticStep L cnf)) : List L.Line :=
  steps.map SemanticStep.line

/-- Semantic proof derivation over `L` and `cnf`. -/
structure SemanticDerivation {n : Nat} (L : SemanticLineLanguage n) (cnf : CNF n) where
  steps : List (SemanticStep L cnf)
  valid : semanticStepsValid [] steps

/-- Proof size (number of steps) of a `SemanticDerivation`. -/
def SemanticDerivation.size {n : Nat} {L : SemanticLineLanguage n} {cnf : CNF n}
    (π : SemanticDerivation L cnf) : Nat :=
  π.steps.length

/-- Maximum line measure (`L.measure`) attained across all steps of a `SemanticDerivation`. -/
def SemanticDerivation.maxMeasure {n : Nat} {L : SemanticLineLanguage n} {cnf : CNF n}
    (π : SemanticDerivation L cnf) : Nat :=
  π.steps.foldl (fun acc s => max acc (L.measure s.line)) 0

/-- Maximum axiom fan-in attained across all steps of a `SemanticDerivation`. -/
def SemanticDerivation.maxAxiomFanIn {n : Nat} {L : SemanticLineLanguage n} {cnf : CNF n}
    (π : SemanticDerivation L cnf) : Nat :=
  π.steps.foldl (fun acc s => max acc s.axiomFanIn) 0

/-- Maximum inference arity attained across all steps of a `SemanticDerivation`. -/
def SemanticDerivation.maxInferArity {n : Nat} {L : SemanticLineLanguage n} {cnf : CNF n}
    (π : SemanticDerivation L cnf) : Nat :=
  π.steps.foldl (fun acc s => max acc s.arity) 0

/-- Semantic refutation concluding `L.bot` as its final line. -/
structure SemanticRefutation {n : Nat} (L : SemanticLineLanguage n) (cnf : CNF n)
    extends SemanticDerivation L cnf where
  nonempty : steps ≠ []
  last_bot : (steps.getLast nonempty).line = L.bot

private theorem foldl_max_le {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat),
      (∀ x ∈ l, f x ≤ l.foldl (fun m d => max m (f d)) init) ∧
      init ≤ l.foldl (fun m d => max m (f d)) init
  | [], init => ⟨(fun _ hx => nomatch hx), Nat.le_refl _⟩
  | a :: l, init => by
      have ih := foldl_max_le f l (max init (f a))
      constructor
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Nat.le_trans (Nat.le_max_right _ _) ih.2
        · exact ih.1 x hx'
      · exact Nat.le_trans (Nat.le_max_left _ _) ih.2

/-- Every step's line measure is bounded by `π.maxMeasure`. -/
theorem SemanticDerivation.measure_le_maxMeasure {n : Nat} {L : SemanticLineLanguage n}
    {cnf : CNF n} (π : SemanticDerivation L cnf) {s : SemanticStep L cnf}
    (hs : s ∈ π.steps) : L.measure s.line ≤ π.maxMeasure :=
  (foldl_max_le (fun s => L.measure s.line) π.steps 0).1 s hs

/-- Every step's axiom fan-in is bounded by `π.maxAxiomFanIn`. -/
theorem SemanticDerivation.axiomFanIn_le_maxAxiomFanIn {n : Nat} {L : SemanticLineLanguage n}
    {cnf : CNF n} (π : SemanticDerivation L cnf) {s : SemanticStep L cnf}
    (hs : s ∈ π.steps) : s.axiomFanIn ≤ π.maxAxiomFanIn :=
  (foldl_max_le SemanticStep.axiomFanIn π.steps 0).1 s hs

/-- Every step's inference arity is bounded by `π.maxInferArity`. -/
theorem SemanticDerivation.arity_le_maxInferArity {n : Nat} {L : SemanticLineLanguage n}
    {cnf : CNF n} (π : SemanticDerivation L cnf) {s : SemanticStep L cnf}
    (hs : s ∈ π.steps) : s.arity ≤ π.maxInferArity :=
  (foldl_max_le SemanticStep.arity π.steps 0).1 s hs

private theorem step_append_prop {α : Type} {P : α → Prop} {prev : List α} {x : α}
    (hp : ∀ l ∈ prev, P l) (hx : P x) : ∀ l ∈ prev ++ [x], P l := fun l hl =>
  (List.mem_append.mp hl).elim (hp l) fun h => (List.mem_singleton.mp h) ▸ hx

private theorem filterMap_getElem_all {α : Type} {P : α → Prop} {prev : List α}
    (hp : ∀ l ∈ prev, P l) (deps : List Nat) :
    ∀ d ∈ deps.filterMap (fun i => prev[i]?), P d := fun d hd =>
  let ⟨_, _, hget⟩ := List.mem_filterMap.mp hd
  hp d (List.mem_of_getElem? hget)

private theorem mem_filterMap_1 {α : Type} {prev : List α} {i : Nat} {x : α}
    (h : prev[i]? = some x) : x ∈ [i].filterMap (fun k => prev[k]?) :=
  List.mem_filterMap.mpr ⟨i, List.mem_cons_self, h⟩

private theorem mem_filterMap_2L {α : Type} {prev : List α} {i j : Nat} {x : α}
    (h : prev[i]? = some x) : x ∈ [i, j].filterMap (fun k => prev[k]?) :=
  List.mem_filterMap.mpr ⟨i, List.mem_cons_self, h⟩

private theorem mem_filterMap_2R {α : Type} {prev : List α} {i j : Nat} {x : α}
    (h : prev[j]? = some x) : x ∈ [i, j].filterMap (fun k => prev[k]?) :=
  List.mem_filterMap.mpr ⟨j, List.mem_cons_of_mem i List.mem_cons_self, h⟩

private theorem semanticStepsValid_sound {n : Nat} {L : SemanticLineLanguage n} {cnf : CNF n}
    {a : Assignment n} (ha : CNF.eval cnf a = true) :
    ∀ {prev : List L.Line} {steps : List (SemanticStep L cnf)},
      (∀ l ∈ prev, L.eval l a = true) →
      semanticStepsValid prev steps →
      ∀ l ∈ prev ++ semanticLines steps, L.eval l a = true
  | prev, [], hprev, _ => fun l hl => hprev l (List.append_nil prev ▸ hl)
  | prev, s :: rest, hprev, ⟨hs, hrest⟩ => by
      have hline : L.eval s.line a = true := by
        cases s with
        | axiomGroup cs hcs line hsound => exact hsound a fun c hc => List.all_eq_true.mp ha c (hcs c hc)
        | tautology line hsound => exact hsound a
        | infer deps line => exact hs.2 a (filterMap_getElem_all hprev deps)
      have ih := semanticStepsValid_sound ha (step_append_prop hprev hline) hrest
      intro l hl
      exact ih l (List.append_assoc prev [s.line] (semanticLines rest) ▸ hl)

/-- Soundness of every `SemanticRefutation` (`[propext, Quot.sound]`). -/
theorem semanticRefutation_unsat {n : Nat} {L : SemanticLineLanguage n} {cnf : CNF n}
    (π : SemanticRefutation L cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : CNF.eval cnf a with
  | false => rfl
  | true =>
      have hsound := semanticStepsValid_sound ha (prev := []) (fun _ hx => nomatch hx) π.valid
      have hbot_mem : L.bot ∈ ([] : List L.Line) ++ semanticLines π.steps := by
        rw [List.nil_append, ← π.last_bot]
        exact List.mem_map_of_mem (List.getLast_mem π.nonempty)
      have hev := hsound L.bot hbot_mem
      rw [L.bot_eval a] at hev
      cases hev

/-! ### Concrete Embeddings (`DAGResProof`, `ParityExtendedResProof`, `FregeProof`) -/

/-- Clause language for Resolution (`measure := clauseWidth`, `bot := []`). -/
def clauseLineLang (n : Nat) : SemanticLineLanguage n where
  Line := Clause n
  eval := Clause.eval
  measure := clauseWidth
  bot := []
  bot_eval := Clause.eval_nil

/-- Mixed Clause / GF(2)-XOR line language for `ParityExtendedResProof` (`Res(⊕)`). -/
def proofLineLang (n : Nat) : SemanticLineLanguage n where
  Line := ProofLine n
  eval := ProofLine.eval
  measure := fun
    | .inl c => clauseWidth c
    | .inr eq => eq.vars.length
  bot := .inl []
  bot_eval := fun a => Clause.eval_nil a

/-- Propositional formula language for `FregeProof`. -/
@[reducible] def fregeLineLang (n : Nat) : SemanticLineLanguage n where
  Line := FregeFormula n
  eval := fun φ a => φ.eval a
  measure := fun _ => 1
  bot := .falsum
  bot_eval := fun _ => rfl

private theorem clause_eval_of_subset {n : Nat} {c₀ c : Clause n} {a : Assignment n}
    (hsub : c₀.all (fun lt => decide (lt ∈ c)) = true) (hc₀ : Clause.eval c₀ a = true) :
    Clause.eval c a = true := by
  simp only [Clause.eval, List.any_eq_true] at hc₀ ⊢
  rcases hc₀ with ⟨lt, hmem, hlt⟩
  exact ⟨lt, decide_eq_true_eq.mp (List.all_eq_true.mp hsub lt hmem), hlt⟩

private theorem resolve_clause_sound {n : Nat} {v : Fin n} {cL cR c : Clause n}
    {a : Assignment n}
    (_hvL : (⟨v, true⟩ : Lit n) ∈ cL) (_hvR : (⟨v, false⟩ : Lit n) ∈ cR)
    (hsubL : cL.all (fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) = true)
    (hsubR : cR.all (fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c)) = true)
    (hcL : Clause.eval cL a = true) (hcR : Clause.eval cR a = true) :
    Clause.eval c a = true := by
  cases hav : a v with
  | true =>
      simp only [Clause.eval, List.any_eq_true] at hcR ⊢
      rcases hcR with ⟨lt, hmem, hlt⟩
      have hdisj := List.all_eq_true.mp hsubR lt hmem
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hdisj
      rcases hdisj with rfl | hinc
      · simp [Lit.eval, hav] at hlt
      · exact ⟨lt, hinc, hlt⟩
  | false =>
      simp only [Clause.eval, List.any_eq_true] at hcL ⊢
      rcases hcL with ⟨lt, hmem, hlt⟩
      have hdisj := List.all_eq_true.mp hsubL lt hmem
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hdisj
      rcases hdisj with rfl | hinc
      · simp [Lit.eval, hav] at hlt
      · exact ⟨lt, hinc, hlt⟩

private def dagResStepToSemantic {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (s : DAGResStep n) (hs : s.isValid cnf prev = true) : SemanticStep (clauseLineLang n) cnf :=
  match s with
  | .axiomClause c =>
      .axiomGroup [c] (by
        intro x hx
        rw [List.mem_singleton] at hx; subst hx
        simpa [DAGResStep.isValid, decide_eq_true_eq] using hs) c (fun a ha => ha c List.mem_cons_self)
  | .weaken idx c => .infer [idx] c
  | .resolve _ iL iR c => .infer [iL, iR] c

private theorem lt_of_getElem?_eq_some {α : Type} {l : List α} {i : Nat} {x : α}
    (h : l[i]? = some x) : i < l.length :=
  match Nat.lt_or_ge i l.length with
  | .inl hlt => hlt
  | .inr hge => by rw [List.getElem?_eq_none hge] at h; cases h

private theorem mem_pair_bounds {a b bound : Nat} (ha : a < bound) (hb : b < bound) :
    ∀ k ∈ [a, b], k < bound := fun _ hk =>
  (List.mem_cons.mp hk).elim (· ▸ ha) fun h => (List.mem_singleton.mp h) ▸ hb

private theorem mem_singleton_bound {a bound : Nat} (ha : a < bound) :
    ∀ k ∈ [a], k < bound := fun _ hk => (List.mem_singleton.mp hk) ▸ ha

private theorem dagResStepToSemantic_valid {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (s : DAGResStep n) (hs : s.isValid cnf prev = true) :
    (dagResStepToSemantic cnf prev s hs).Valid prev := by
  cases s with
  | axiomClause c => trivial
  | weaken idx c =>
      simp only [DAGResStep.isValid] at hs
      cases hget : prev[idx]? with
      | none => rw [hget] at hs; cases hs
      | some c₀ =>
          rw [hget] at hs
          exact ⟨mem_singleton_bound (lt_of_getElem?_eq_some hget),
            fun _ hdeps => clause_eval_of_subset hs (hdeps c₀ (mem_filterMap_1 hget))⟩
  | resolve v iL iR c =>
      simp only [DAGResStep.isValid] at hs
      cases hL : prev[iL]? with
      | none => rw [hL] at hs; cases hs
      | some cL =>
          cases hR : prev[iR]? with
          | none => rw [hL, hR] at hs; cases hs
          | some cR =>
              rw [hL, hR] at hs
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
              exact ⟨mem_pair_bounds (lt_of_getElem?_eq_some hL) (lt_of_getElem?_eq_some hR),
                fun _ hdeps => resolve_clause_sound hs.1.1.1 hs.1.1.2 hs.1.2 hs.2
                  (hdeps cL (mem_filterMap_2L hL)) (hdeps cR (mem_filterMap_2R hR))⟩

private theorem getLast_stepMap {α β γ : Type} {f : β → γ} {g : α → γ} {s' : β} {s : α} :
    ∀ {rec : List β} {rest : List α}, rec.length = rest.length → f s' = g s →
      (∀ (hne : rest ≠ []) (hne' : rec ≠ []), f (rec.getLast hne') = g (rest.getLast hne)) →
      ∀ (hne : s :: rest ≠ []) (hne' : s' :: rec ≠ []),
        f ((s' :: rec).getLast hne') = g ((s :: rest).getLast hne)
  | [], [], _, hs, _, _, _ => hs
  | _ :: _, [], hlen, _, _, _, _ => by cases hlen
  | [], _ :: _, hlen, _, _, _, _ => by cases hlen
  | r' :: rs', r :: rs, _, _, hrec, _, _ => by
      rw [List.getLast_cons (List.cons_ne_nil r' rs'), List.getLast_cons (List.cons_ne_nil r rs)]
      exact hrec (List.cons_ne_nil r rs) (List.cons_ne_nil r' rs')

private def dagResStepsToSemantic {n : Nat} (cnf : CNF n) (prev : List (Clause n)) :
    ∀ (steps : List (DAGResStep n)), dagStepsValid cnf prev steps = true →
      { sem : List (SemanticStep (clauseLineLang n) cnf) //
        sem.length = steps.length ∧
        semanticStepsValid prev sem ∧
        semanticLines sem = steps.map DAGResStep.clause ∧
        (∀ s' ∈ sem, s'.axiomFanIn ≤ 1 ∧ s'.arity ≤ 2 ∧
          ∃ s ∈ steps, s'.line = s.clause) ∧
        ∀ (hne : steps ≠ []) (hne' : sem ≠ []),
          (sem.getLast hne').line = (steps.getLast hne).clause }
  | [], _ => ⟨[], rfl, trivial, rfl, (fun _ hx => nomatch hx), fun hne _ => absurd rfl hne⟩
  | s :: rest, hv => by
      have hs : s.isValid cnf prev = true := (Bool.and_eq_true _ _).mp hv |>.1
      have hrest : dagStepsValid cnf (prev ++ [s.clause]) rest = true := (Bool.and_eq_true _ _).mp hv |>.2
      let s' := dagResStepToSemantic cnf prev s hs
      have hs'line : s'.line = s.clause := by cases s <;> rfl
      have hrec := dagResStepsToSemantic cnf (prev ++ [s.clause]) rest hrest
      refine ⟨s' :: hrec.1, congrArg Nat.succ hrec.2.1,
        ⟨dagResStepToSemantic_valid cnf prev s hs, by rw [hs'line]; exact hrec.2.2.1⟩,
        by simp only [semanticLines, List.map_cons, hs'line]; exact congrArg (s.clause :: ·) hrec.2.2.2.1,
        ?_, getLast_stepMap hrec.2.1 hs'line hrec.2.2.2.2.2⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · refine ⟨by cases s with | axiomClause _ => exact Nat.le_refl 1 | _ => exact Nat.zero_le 1,
          by cases s with | axiomClause _ => exact Nat.zero_le 2 | weaken _ _ => exact Nat.succ_le_succ (Nat.zero_le 1) | resolve _ _ _ _ => exact Nat.le_refl 2,
          s, List.mem_cons_self, hs'line⟩
      · obtain ⟨hf, ha, u, hu, hlu⟩ := hrec.2.2.2.2.1 x hx'
        exact ⟨hf, ha, u, List.mem_cons_of_mem s hu, hlu⟩

/-- Embeds any `DAGResProof` into `SemanticRefutation (clauseLineLang n) cnf` preserving size
exactly, `maxMeasure ≤ π.width`, `maxAxiomFanIn ≤ 1`, and `maxInferArity ≤ 2`. -/
def dagResToSemantic {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    SemanticRefutation (clauseLineLang n) cnf :=
  let hres := dagResStepsToSemantic cnf [] π.steps π.valid
  have hne' : hres.1 ≠ [] := by
    intro hnil
    have hlen := hres.2.1
    rw [hnil] at hlen
    exact π.nonempty (List.eq_nil_of_length_eq_zero hlen.symm)
  { steps := hres.1
    valid := hres.2.2.1
    nonempty := hne'
    last_bot := by
      have hl := hres.2.2.2.2.2 π.nonempty hne'
      rw [hl, π.last_nil]
      rfl }

/-- `dagResToSemantic` preserves proof size exactly. -/
theorem dagResToSemantic_size {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    (dagResToSemantic π).size = π.size :=
  (dagResStepsToSemantic cnf [] π.steps π.valid).2.1

/-- `dagResToSemantic` bounds `maxMeasure ≤ π.width`, `maxAxiomFanIn ≤ 1`, and `maxInferArity ≤ 2`. -/
theorem dagResToSemantic_bounds {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    (dagResToSemantic π).maxMeasure ≤ π.width ∧
    (dagResToSemantic π).maxAxiomFanIn ≤ 1 ∧
    (dagResToSemantic π).maxInferArity ≤ 2 := by
  let hres := dagResStepsToSemantic cnf [] π.steps π.valid
  have hfold : ∀ {α : Type} (f : α → Nat) (B : Nat) (l : List α),
      (∀ x ∈ l, f x ≤ B) → l.foldl (fun m d => max m (f d)) 0 ≤ B := by
    intro α f B l hl
    suffices hs : ∀ init : Nat, init ≤ B → l.foldl (fun m d => max m (f d)) init ≤ B from
      hs 0 (Nat.zero_le B)
    induction l with
    | nil => intro init hi; exact hi
    | cons a l ih =>
        intro init hi
        rw [List.foldl_cons]
        exact ih (fun x hx => hl x (List.mem_cons_of_mem a hx)) (max init (f a))
          (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩)
  refine ⟨hfold _ _ _ ?_, hfold _ _ _ ?_, hfold _ _ _ ?_⟩
  · intro s' hs'
    obtain ⟨_, _, s, hs, hline⟩ := hres.2.2.2.2.1 s' hs'
    change clauseWidth s'.line ≤ π.width
    rw [hline]
    exact clauseWidth_le_dagStepsWidth hs
  · intro s' hs'
    exact (hres.2.2.2.2.1 s' hs').1
  · intro s' hs'
    exact (hres.2.2.2.2.1 s' hs').2.1

private theorem xorList_append_eq {n : Nat} (a : Assignment n) (xs ys : List (Fin n)) :
    xorList a (xs ++ ys) = xor (xorList a xs) (xorList a ys) := by
  induction xs with
  | nil =>
      simp only [List.nil_append, xorList]
      cases xorList a ys <;> rfl
  | cons x xs ih =>
      simp only [List.cons_append, xorList, ih]
      cases a x <;> cases xorList a xs <;> cases xorList a ys <;> rfl

private def parityExtStepToSemantic {n : Nat} (cnf : CNF n) (prev : List (ProofLine n))
    (s : ParityExtendedStep n) (hs : s.isValid cnf prev = true) :
    SemanticStep (proofLineLang n) cnf :=
  match s with
  | .clauseStep (.axiomClause c) =>
      .axiomGroup [c] (by
        intro x hx; rw [List.mem_singleton] at hx; subst hx
        simpa [ParityExtendedStep.isValid, decide_eq_true_eq] using hs)
        (.inl c) (fun a ha => ha c List.mem_cons_self)
  | .clauseStep (.weaken idx c) => .infer [idx] (.inl c)
  | .clauseStep (.resolve _ iL iR c) => .infer [iL, iR] (.inl c)
  | .parityFromCNF vs rhs =>
      .axiomGroup (parityClausesAux vs rhs) (by
        intro c hc
        simp only [ParityExtendedStep.isValid, List.all_eq_true, decide_eq_true_eq] at hs
        exact hs c hc) (.inr ⟨vs, rhs⟩) (by
        intro a ha
        have hev : (parityClausesAux vs rhs).eval a = true :=
          List.all_eq_true.mpr (fun c hc => ha c hc)
        rw [parityClausesAux_eval] at hev
        exact hev)
  | .parityAdd i j vs rhs => .infer [i, j] (.inr ⟨vs, rhs⟩)
  | .contraFromXor i => .infer [i] (.inl [])

private theorem parityExtStepToSemantic_valid {n : Nat} (cnf : CNF n) (prev : List (ProofLine n))
    (s : ParityExtendedStep n) (hs : s.isValid cnf prev = true) :
    (parityExtStepToSemantic cnf prev s hs).Valid prev := by
  cases s with
  | clauseStep cs =>
      cases cs with
      | axiomClause c => trivial
      | weaken idx c =>
          simp only [ParityExtendedStep.isValid] at hs
          cases hget : prev[idx]? with
          | none => rw [hget] at hs; cases hs
          | some l =>
              cases l with
              | inr _ => rw [hget] at hs; cases hs
              | inl c₀ =>
                  rw [hget] at hs
                  exact ⟨mem_singleton_bound (lt_of_getElem?_eq_some hget),
                    fun _ hdeps => clause_eval_of_subset hs (hdeps (.inl c₀) (mem_filterMap_1 hget))⟩
      | resolve v iL iR c =>
          simp only [ParityExtendedStep.isValid] at hs
          cases hL : prev[iL]? with
          | none => rw [hL] at hs; cases hs
          | some lL =>
              cases lL with
              | inr _ => rw [hL] at hs; cases hs
              | inl cL =>
                  cases hR : prev[iR]? with
                  | none => rw [hL, hR] at hs; cases hs
                  | some lR =>
                      cases lR with
                      | inr _ => rw [hL, hR] at hs; cases hs
                      | inl cR =>
                          rw [hL, hR] at hs
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
                          exact ⟨mem_pair_bounds (lt_of_getElem?_eq_some hL) (lt_of_getElem?_eq_some hR),
                            fun _ hdeps => resolve_clause_sound hs.1.1.1 hs.1.1.2 hs.1.2 hs.2
                              (hdeps (.inl cL) (mem_filterMap_2L hL)) (hdeps (.inl cR) (mem_filterMap_2R hR))⟩
  | parityFromCNF vs rhs => trivial
  | parityAdd i j vs rhs =>
      simp only [ParityExtendedStep.isValid] at hs
      cases hi : prev[i]? with
      | none => rw [hi] at hs; cases hs
      | some li =>
          cases li with
          | inl _ => rw [hi] at hs; cases hs
          | inr e1 =>
              cases hj : prev[j]? with
              | none => rw [hi, hj] at hs; cases hs
              | some lj =>
                  cases lj with
                  | inl _ => rw [hi, hj] at hs; cases hs
                  | inr e2 =>
                      rw [hi, hj] at hs
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
                      refine ⟨mem_pair_bounds (lt_of_getElem?_eq_some hi) (lt_of_getElem?_eq_some hj), fun a hdeps => ?_⟩
                      have h1 := hdeps (.inr e1) (mem_filterMap_2L hi)
                      have h2 := hdeps (.inr e2) (mem_filterMap_2R hj)
                      simp only [proofLineLang, ProofLine.eval, XorConstraint.eval, bool_beq_eq_true] at h1 h2 ⊢
                      rw [hs.1, hs.2, xorList_parityCancel, xorList_append_eq, h1, h2]
  | contraFromXor i =>
      simp only [ParityExtendedStep.isValid] at hs
      cases hi : prev[i]? with
      | none => rw [hi] at hs; cases hs
      | some li =>
          cases li with
          | inl _ => rw [hi] at hs; cases hs
          | inr e =>
              rw [hi] at hs; simp only [decide_eq_true_eq] at hs
              refine ⟨mem_singleton_bound (lt_of_getElem?_eq_some hi), fun a hdeps => ?_⟩
              have hev := hdeps (.inr e) (mem_filterMap_1 hi)
              rw [hs] at hev
              simp only [proofLineLang, ProofLine.eval, XorConstraint.eval, xorList, bool_beq_eq_true] at hev
              cases hev

private def parityExtStepsToSemantic {n : Nat} (cnf : CNF n) (prev : List (ProofLine n)) :
    ∀ (steps : List (ParityExtendedStep n)), parityExtStepsValid cnf prev steps = true →
      { sem : List (SemanticStep (proofLineLang n) cnf) //
        sem.length = steps.length ∧
        semanticStepsValid prev sem ∧
        (∀ (hne : steps ≠ []) (hne' : sem ≠ []),
          (sem.getLast hne').line = (steps.getLast hne).line) }
  | [], _ => ⟨[], rfl, trivial, fun hne _ => absurd rfl hne⟩
  | s :: rest, hv => by
      have hs : s.isValid cnf prev = true := (Bool.and_eq_true _ _).mp hv |>.1
      have hrest : parityExtStepsValid cnf (prev ++ [s.line]) rest = true := (Bool.and_eq_true _ _).mp hv |>.2
      let s' := parityExtStepToSemantic cnf prev s hs
      have hs'line : s'.line = s.line := by
        cases s with
        | clauseStep cs => cases cs <;> rfl
        | parityFromCNF _ _ | parityAdd _ _ _ _ | contraFromXor _ => rfl
      have hs'valid : s'.Valid prev := parityExtStepToSemantic_valid cnf prev s hs
      have hrec := parityExtStepsToSemantic cnf (prev ++ [s.line]) rest hrest
      exact ⟨s' :: hrec.1, congrArg Nat.succ hrec.2.1,
        ⟨hs'valid, by rw [hs'line]; exact hrec.2.2.1⟩, getLast_stepMap hrec.2.1 hs'line hrec.2.2.2⟩

/-- Embeds any `ParityExtendedResProof` (`Res(⊕)`) into `SemanticRefutation (proofLineLang n) cnf`
with identical proof size `π.size`. -/
def parityExtToSemantic {n : Nat} {cnf : CNF n} (π : ParityExtendedResProof cnf) :
    SemanticRefutation (proofLineLang n) cnf :=
  let hres := parityExtStepsToSemantic cnf [] π.steps π.valid
  have hne' : hres.1 ≠ [] := by
    intro hnil
    have hlen := hres.2.1
    rw [hnil] at hlen
    exact π.nonempty (List.eq_nil_of_length_eq_zero hlen.symm)
  { steps := hres.1
    valid := hres.2.2.1
    nonempty := hne'
    last_bot := by
      have hl := hres.2.2.2 π.nonempty hne'
      rw [hl, π.last_nil]
      rfl }

/-- `parityExtToSemantic` preserves proof size exactly. -/
theorem parityExtToSemantic_size {n : Nat} {cnf : CNF n} (π : ParityExtendedResProof cnf) :
    (parityExtToSemantic π).size = π.size :=
  (parityExtStepsToSemantic cnf [] π.steps π.valid).2.1

/-! ### Abstract Pseudo-Reduction Operators (`TR26-316`) & Master Lower-Bound Metatheorems -/

/-- **Abstract Size-Capacity Pseudo-Reduction / Local-Consistency Operator (`TR26-316`):**
maintains a local pseudo-evaluation state `s` (`cost s ≤ cap`) that can consistently absorb
every `1`-clause axiom step and every sound semantic inference step without ever accepting `Lines.bot`. -/
structure PseudoReductionOp {n : Nat} (cnf : CNF n) (Lines : SemanticLineLanguage n) (cap : Nat) where
  State : Type
  cost : State → Nat
  accepts : State → Lines.Line → Bool
  init : State
  init_cost : cost init = 0
  never_bot : ∀ s : State, cost s ≤ cap → accepts s Lines.bot = false
  extend_axiom : ∀ s : State, cost s < cap →
    ∀ (cs : List (Clause n)), cs.length ≤ 1 → (∀ c ∈ cs, c ∈ cnf) →
      ∀ (line : Lines.Line),
        (∀ a : Assignment n, (∀ c ∈ cs, Clause.eval c a = true) → Lines.eval line a = true) →
        ∃ s' : State, cost s' ≤ cost s + 1 ∧
          (∀ prev : Lines.Line, accepts s prev = true → accepts s' prev = true) ∧
          accepts s' line = true
  extend_infer : ∀ s : State, cost s < cap →
    ∀ (deps : List Lines.Line) (line : Lines.Line),
      (∀ d ∈ deps, accepts s d = true) →
      (∀ a : Assignment n, (∀ d ∈ deps, Lines.eval d a = true) → Lines.eval line a = true) →
      ∃ s' : State, cost s' ≤ cost s + 1 ∧
        (∀ prev : Lines.Line, accepts s prev = true → accepts s' prev = true) ∧
        accepts s' line = true

private theorem pseudoReduction_prefix_invariant {n : Nat} {cnf : CNF n}
    {Lines : SemanticLineLanguage n} {cap : Nat}
    (R : PseudoReductionOp cnf Lines cap) :
    ∀ (steps : List (SemanticStep Lines cnf)) (prev : List Lines.Line) (s : R.State),
      R.cost s + steps.length ≤ cap →
      (∀ s' ∈ steps, s'.axiomFanIn ≤ 1) →
      semanticStepsValid prev steps →
      (∀ l ∈ prev, R.accepts s l = true) →
      ∃ sEnd : R.State, R.cost sEnd ≤ cap ∧
        ∀ l ∈ prev ++ semanticLines steps, R.accepts sEnd l = true
  | [], prev, s, hcap, _, _, hprev => ⟨s, hcap, fun l hl => hprev l (List.append_nil prev ▸ hl)⟩
  | st :: rest, prev, s, hcap, hfan, ⟨hst_valid, hrest_valid⟩, hprev => by
      have hcost_lt : R.cost s < cap := by simp only [List.length_cons] at hcap; omega
      have hstep : ∃ s₁ : R.State, R.cost s₁ ≤ R.cost s + 1 ∧
          (∀ l ∈ prev ++ [st.line], R.accepts s₁ l = true) := by
        cases st with
        | axiomGroup cs hcs line hsound =>
            obtain ⟨s₁, hc₁, hmono, hacc⟩ := R.extend_axiom s hcost_lt cs (hfan _ List.mem_cons_self) hcs line hsound
            exact ⟨s₁, hc₁, step_append_prop (fun l hl => hmono l (hprev l hl)) hacc⟩
        | tautology line hsound =>
            obtain ⟨s₁, hc₁, hmono, hacc⟩ := R.extend_infer s hcost_lt [] line (fun _ hx => nomatch hx) (fun a _ => hsound a)
            exact ⟨s₁, hc₁, step_append_prop (fun l hl => hmono l (hprev l hl)) hacc⟩
        | infer deps line =>
            obtain ⟨s₁, hc₁, hmono, hacc⟩ :=
              R.extend_infer s hcost_lt (deps.filterMap (fun i => prev[i]?)) line
                (filterMap_getElem_all hprev deps) hst_valid.2
            exact ⟨s₁, hc₁, step_append_prop (fun l hl => hmono l (hprev l hl)) hacc⟩
      obtain ⟨s₁, hc₁, hprev₁⟩ := hstep
      have hcap₁ : R.cost s₁ + rest.length ≤ cap := by simp only [List.length_cons] at hcap; omega
      obtain ⟨sEnd, hEndCap, hEndAcc⟩ :=
        pseudoReduction_prefix_invariant R rest (prev ++ [st.line]) s₁ hcap₁
          (fun s' hs' => hfan s' (List.mem_cons_of_mem st hs')) hrest_valid hprev₁
      exact ⟨sEnd, hEndCap, fun l hl => hEndAcc l (List.append_assoc prev [st.line] (semanticLines rest) ▸ hl)⟩

/-- **Master Semantic Size Lower-Bound Metatheorem
(`pseudo_reduction_forces_semantic_size_lower_bound`, `[propext, Quot.sound]`):**
If `cnf` admits a `PseudoReductionOp` over `Lines` of capacity `cap`, then every semantic
refutation `π` of `cnf` in `Lines` (with single-clause axioms `maxAxiomFanIn ≤ 1`) has size
strictly greater than `cap`. -/
theorem pseudo_reduction_forces_semantic_size_lower_bound {n : Nat} {cnf : CNF n}
    {Lines : SemanticLineLanguage n} {cap : Nat}
    (R : PseudoReductionOp cnf Lines cap)
    (π : SemanticRefutation Lines cnf) (hfan : π.maxAxiomFanIn ≤ 1) :
    cap < π.size :=
  match Nat.lt_or_ge cap π.size with
  | .inl hlt => hlt
  | .inr hle' => by
      exfalso
      have hcap : R.cost R.init + π.steps.length ≤ cap := by
        rw [R.init_cost, Nat.zero_add]
        exact hle'
      have hfan_each : ∀ s ∈ π.steps, s.axiomFanIn ≤ 1 := fun s hs =>
        Nat.le_trans (π.toSemanticDerivation.axiomFanIn_le_maxAxiomFanIn hs) hfan
      obtain ⟨sEnd, hEndCap, hEndAcc⟩ :=
        pseudoReduction_prefix_invariant R π.steps [] R.init hcap hfan_each π.valid (fun _ hx => nomatch hx)
      have hbot : Lines.bot ∈ ([] : List Lines.Line) ++ semanticLines π.steps := by
        rw [List.nil_append, ← π.last_bot]
        exact List.mem_map_of_mem (List.getLast_mem π.nonempty)
      have hev := hEndAcc Lines.bot hbot
      rw [R.never_bot sEnd hEndCap] at hev
      cases hev

/-- **Abstract Line-Measure / Width / Degree Pseudo-Reduction Operator (`TR26-316`):**
a subadditive pseudo-reduction complexity cost `AtMostCost k ℓ` on lines that stays `≤ lo` on all
`1`-clause axioms, expands subadditively to `≤ hi` on `≤ maxArity`-ary semantic inferences, cannot
hold at `hi` on `Lines.bot`, and collapses any small-measure (`Lines.measure ℓ ≤ cap`) line from
cost `≤ hi` back down to `≤ lo` (`small_line_gap`). -/
structure MeasurePseudoReductionOp {n : Nat} (cnf : CNF n) (Lines : SemanticLineLanguage n)
    (cap maxArity : Nat) where
  AtMostCost : Nat → Lines.Line → Prop
  lo : Nat
  hi : Nat
  lo_to_hi : ∀ line : Lines.Line, AtMostCost lo line → AtMostCost hi line
  axiom_cost : ∀ (cs : List (Clause n)), cs.length ≤ 1 → (∀ c ∈ cs, c ∈ cnf) →
    ∀ (line : Lines.Line),
      (∀ a : Assignment n, (∀ c ∈ cs, Clause.eval c a = true) → Lines.eval line a = true) →
      AtMostCost lo line
  infer_subadditive : ∀ (deps : List Lines.Line) (line : Lines.Line),
    deps.length ≤ maxArity → (∀ d ∈ deps, AtMostCost lo d) →
    (∀ a : Assignment n, (∀ d ∈ deps, Lines.eval d a = true) → Lines.eval line a = true) →
    AtMostCost hi line
  bot_heavy : ¬ AtMostCost hi Lines.bot
  small_line_gap : ∀ line : Lines.Line,
    Lines.measure line ≤ cap → AtMostCost hi line → AtMostCost lo line

private theorem measurePseudoReduction_prefix_invariant {n : Nat} {cnf : CNF n}
    {Lines : SemanticLineLanguage n} {cap maxArity : Nat}
    (R : MeasurePseudoReductionOp cnf Lines cap maxArity) :
    ∀ (steps : List (SemanticStep Lines cnf)) (prev : List Lines.Line),
      (∀ s ∈ steps, s.axiomFanIn ≤ 1 ∧ s.arity ≤ maxArity ∧ Lines.measure s.line ≤ cap) →
      semanticStepsValid prev steps →
      (∀ l ∈ prev, R.AtMostCost R.lo l) →
      ∀ l ∈ prev ++ semanticLines steps, R.AtMostCost R.lo l
  | [], prev, _, _, hprev => fun l hl => hprev l (List.append_nil prev ▸ hl)
  | st :: rest, prev, hbounds, ⟨hst_valid, hrest_valid⟩, hprev => by
      have hst_b := hbounds st List.mem_cons_self
      have hst_cost : R.AtMostCost R.lo st.line := by
        cases st with
        | axiomGroup cs hcs line hsound => exact R.axiom_cost cs hst_b.1 hcs line hsound
        | tautology line hsound =>
            exact R.small_line_gap line hst_b.2.2
              (R.infer_subadditive [] line (Nat.zero_le _) (fun _ hx => nomatch hx) (fun a _ => hsound a))
        | infer deps line =>
            exact R.small_line_gap line hst_b.2.2
              (R.infer_subadditive (deps.filterMap (fun i => prev[i]?)) line
                (Nat.le_trans (filterMap_length_le _ deps) hst_b.2.1) (filterMap_getElem_all hprev deps) hst_valid.2)
      have ih := measurePseudoReduction_prefix_invariant R rest (prev ++ [st.line])
        (fun s hs => hbounds s (List.mem_cons_of_mem st hs)) hrest_valid (step_append_prop hprev hst_cost)
      exact fun l hl => ih l (List.append_assoc prev [st.line] (semanticLines rest) ▸ hl)

/-- **Master Line-Measure / Width Lower-Bound Metatheorem
(`measure_pseudo_reduction_forces_lower_bound`, `[propext, Quot.sound]`):**
Every `SemanticRefutation` of `cnf` in `Lines` (with `maxAxiomFanIn ≤ 1` and `maxInferArity ≤ maxArity`)
against a `MeasurePseudoReductionOp` of capacity `cap` must have `cap < π.maxMeasure`. -/
theorem measure_pseudo_reduction_forces_lower_bound {n : Nat} {cnf : CNF n}
    {Lines : SemanticLineLanguage n} {cap maxArity : Nat}
    (R : MeasurePseudoReductionOp cnf Lines cap maxArity)
    (π : SemanticRefutation Lines cnf)
    (hfan : π.maxAxiomFanIn ≤ 1) (har : π.maxInferArity ≤ maxArity) :
    cap < π.maxMeasure :=
  match Nat.lt_or_ge cap π.maxMeasure with
  | .inl hlt => hlt
  | .inr hle' => by
      exfalso
      have hbounds : ∀ s ∈ π.steps, s.axiomFanIn ≤ 1 ∧ s.arity ≤ maxArity ∧ Lines.measure s.line ≤ cap := by
        intro s hs
        exact ⟨Nat.le_trans (π.toSemanticDerivation.axiomFanIn_le_maxAxiomFanIn hs) hfan,
          Nat.le_trans (π.toSemanticDerivation.arity_le_maxInferArity hs) har,
          Nat.le_trans (π.toSemanticDerivation.measure_le_maxMeasure hs) hle'⟩
      have hlo : ∀ l ∈ ([] : List Lines.Line) ++ semanticLines π.steps, R.AtMostCost R.lo l :=
        measurePseudoReduction_prefix_invariant R π.steps [] hbounds π.valid (fun _ hx => nomatch hx)
      have hbot : Lines.bot ∈ ([] : List Lines.Line) ++ semanticLines π.steps := by
        rw [List.nil_append, ← π.last_bot]
        exact List.mem_map_of_mem (List.getLast_mem π.nonempty)
      exact R.bot_heavy (R.lo_to_hi Lines.bot (hlo Lines.bot hbot))

/-- Corollary for `DAGResProof`: any `MeasurePseudoReductionOp` of capacity `cap` forces `cap < π.width`. -/
theorem measure_pseudo_reduction_forces_dagRes_width {n : Nat} {cnf : CNF n} {cap : Nat}
    (R : MeasurePseudoReductionOp cnf (clauseLineLang n) cap 2)
    (π : DAGResProof cnf) : cap < π.width := by
  have hsem := measure_pseudo_reduction_forces_lower_bound R (dagResToSemantic π)
    (dagResToSemantic_bounds π).2.1 (dagResToSemantic_bounds π).2.2
  exact Nat.lt_of_lt_of_le hsem (dagResToSemantic_bounds π).1

/-! ### `FregeProof` Embedding into `SemanticRefutation` -/

private def fregeStepToSemantic {n : Nat} (cnf : CNF n) (prev : List (FregeFormula n))
    (s : FregeStep n) (hs : s.isValid cnf prev = true) :
    SemanticStep (fregeLineLang n) cnf :=
  match s with
  | .hyp c =>
      .axiomGroup [c] (by
        intro x hx; rw [List.mem_singleton] at hx; subst hx
        simpa [FregeStep.isValid, decide_eq_true_eq] using hs)
        (clauseToFrege c) (fun a ha => by
          change (clauseToFrege c).eval a = true
          rw [clauseToFrege_eval]
          exact ha c List.mem_cons_self)
  | .axK φ ψ =>
      .tautology (.imp φ (.imp ψ φ)) (fun a => by
        simp only [FregeFormula.eval]
        cases φ.eval a <;> cases ψ.eval a <;> rfl)
  | .axS φ ψ χ =>
      .tautology (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ))) (fun a => by
        simp only [FregeFormula.eval]
        cases φ.eval a <;> cases ψ.eval a <;> cases χ.eval a <;> rfl)
  | .axDN φ =>
      .tautology (.imp (.neg (.neg φ)) φ) (fun a => by
        simp only [FregeFormula.eval, FregeFormula.neg]
        cases φ.eval a <;> rfl)
  | .mp i j => .infer [i, j] (s.formula prev)

private theorem fregeStepToSemantic_valid {n : Nat} (cnf : CNF n) (prev : List (FregeFormula n))
    (s : FregeStep n) (hs : s.isValid cnf prev = true) :
    (fregeStepToSemantic cnf prev s hs).Valid prev := by
  cases s with
  | hyp _ | axK _ _ | axS _ _ _ | axDN _ => trivial
  | mp i j =>
      simp only [FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨⟨hlti, hltj⟩, hmatch⟩
      have hgi : prev[i]? = some (prev.getD i .falsum) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlti, Option.getD_some]
      have hgj : prev[j]? = some (prev.getD j .falsum) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltj, Option.getD_some]
      refine ⟨mem_pair_bounds hlti hltj, fun a hdeps => ?_⟩
      have hi_ev := hdeps _ (mem_filterMap_2L hgi)
      have hj_ev := hdeps _ (mem_filterMap_2R hgj)
      cases hdj : prev.getD j .falsum with
      | var _ => rw [hdj] at hmatch; cases hmatch
      | falsum => rw [hdj] at hmatch; cases hmatch
      | imp φ ψ =>
          rw [hdj] at hmatch; simp only [decide_eq_true_eq] at hmatch
          change FregeFormula.eval a ((FregeStep.mp i j).formula prev) = true
          simp only [FregeStep.formula, hdj]
          rw [hdj] at hj_ev; rw [hmatch] at hi_ev
          change FregeFormula.eval a φ = true at hi_ev
          change ((!FregeFormula.eval a φ) || FregeFormula.eval a ψ) = true at hj_ev
          rw [hi_ev] at hj_ev
          exact hj_ev

private def fregeStepsToSemantic {n : Nat} (cnf : CNF n) (prev : List (FregeFormula n)) :
    ∀ (steps : List (FregeStep n)), fregeStepsValid cnf prev steps = true →
      { sem : List (SemanticStep (fregeLineLang n) cnf) //
        sem.length = steps.length ∧
        semanticStepsValid prev sem ∧
        prev ++ semanticLines sem = fregeRun prev steps ∧
        ∀ s' ∈ sem, s'.axiomFanIn ≤ 1 ∧ s'.arity ≤ 2 }
  | [], _ => ⟨[], ⟨rfl, trivial, (by simp [semanticLines, fregeRun]), (fun _ hx => nomatch hx)⟩⟩
  | s :: rest, hv => by
      have hs : s.isValid cnf prev = true := (Bool.and_eq_true _ _).mp hv |>.1
      have hrest : fregeStepsValid cnf (prev ++ [s.formula prev]) rest = true :=
        (Bool.and_eq_true _ _).mp hv |>.2
      let s' := fregeStepToSemantic cnf prev s hs
      have hs'line : s'.line = s.formula prev := by
        cases s <;> rfl
      have hs'valid : s'.Valid prev := fregeStepToSemantic_valid cnf prev s hs
      have hrec := fregeStepsToSemantic cnf (prev ++ [s.formula prev]) rest hrest
      refine ⟨s' :: hrec.1, congrArg Nat.succ hrec.2.1, ⟨hs'valid, by rw [hs'line]; exact hrec.2.2.1⟩, ?_, ?_⟩
      · have h := hrec.2.2.2.1
        rw [List.append_assoc, List.singleton_append] at h
        simp only [semanticLines, List.map_cons, hs'line, fregeRun]
        exact h
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨by cases s with | hyp _ => exact Nat.le_refl 1 | _ => exact Nat.zero_le 1,
            by cases s with | mp _ _ => exact Nat.le_refl 2 | _ => exact Nat.zero_le 2⟩
        · exact hrec.2.2.2.2 x hx'

private theorem getLast_eq_getD_len_sub_one {α : Type} (l : List α) (hne : l ≠ []) (d : α) :
    l.getLast hne = l.getD (l.length - 1) d := by
  rw [List.getLast_eq_getElem, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by have := List.length_pos_of_ne_nil hne; omega), Option.getD_some]

/-- Embeds any `FregeProof` into `SemanticRefutation (fregeLineLang n) cnf` preserving size `π.size`. -/
def fregeToSemantic {n : Nat} {cnf : CNF n} (π : FregeProof cnf) :
    SemanticRefutation (fregeLineLang n) cnf :=
  let hres := fregeStepsToSemantic cnf [] π.steps π.valid
  have hne' : hres.1 ≠ [] := by
    intro hnil
    have hlen := hres.2.1
    rw [hnil] at hlen
    exact π.nonempty (List.eq_nil_of_length_eq_zero hlen.symm)
  { steps := hres.1
    valid := hres.2.2.1
    nonempty := hne'
    last_bot := by
      have hrun : semanticLines hres.1 = fregeRun [] π.steps := by
        simpa only [List.nil_append] using hres.2.2.2.1
      have hlen_run : (fregeRun [] π.steps).length = π.steps.length := by
        rw [fregeRun_length [] π.steps, List.length_nil, Nat.zero_add]
      have hne_lines : semanticLines hres.1 ≠ [] := by
        intro h
        dsimp only [semanticLines] at h
        exact hne' (List.map_eq_nil_iff.mp h)
      have hgetLast_line : (hres.1.getLast hne').line = (semanticLines hres.1).getLast hne_lines := by
        dsimp only [semanticLines]
        exact (List.getLast_map hne_lines).symm
      have hne_run : fregeRun [] π.steps ≠ [] := fun h => by
        rw [← hrun] at h
        exact hne_lines h
      have hlast_run : (semanticLines hres.1).getLast hne_lines =
          (fregeRun [] π.steps).getLast hne_run := by
        congr 1
      rw [hgetLast_line, hlast_run, getLast_eq_getD_len_sub_one (fregeRun [] π.steps) hne_run .falsum,
        hlen_run, π.last_falsum] }

/-! ### Concrete `WeakPigeon(m, n)`, Pseudo-Reduction Instantiations, & `Res(⊕)` Separation -/

/-- Variable index encoding "pigeon `i : Fin m` sits in hole `j : Fin n`" for `WeakPigeon(m, n)`. -/
def weakPhpVar (m n : Nat) (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.val * n + j.val, by
    have hi : i.val + 1 ≤ m := i.isLt
    have hj : j.val < n := j.isLt
    calc
      i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left hj (i.val * n)
      _ = (i.val + 1) * n := by rw [Nat.succ_mul]
      _ ≤ m * n := Nat.mul_le_mul_right n hi⟩

/-- Totality clause for pigeon `i : Fin m` in `WeakPigeon(m, n)`: `⋁_{j < n} x_{i, j}`. -/
def weakPhpTotalityClause (m n : Nat) (i : Fin m) : Clause (m * n) :=
  (List.finRange n).map (fun j => ⟨weakPhpVar m n i j, true⟩)

/-- Injectivity clause for pigeons `i₁, i₂ : Fin m` and hole `j : Fin n` in `WeakPigeon(m, n)`. -/
def weakPhpInjectivityClause (m n : Nat) (i₁ i₂ : Fin m) (j : Fin n) : Clause (m * n) :=
  [⟨weakPhpVar m n i₁ j, false⟩, ⟨weakPhpVar m n i₂ j, false⟩]

/-- General **`WeakPigeon(m, n)`** CNF (`m` pigeons, `n` holes; `phpCNF n` is `m = n + 1`). -/
def weakPhpCNF (m n : Nat) : CNF (m * n) :=
  (List.finRange m).map (weakPhpTotalityClause m n) ++
    (List.finRange m).flatMap (fun i₁ =>
      ((List.finRange m).filter (fun i₂ => decide (i₁.val < i₂.val))).flatMap (fun i₂ =>
        (List.finRange n).map (fun j => weakPhpInjectivityClause m n i₁ i₂ j)))

/-- Injectivity of `weakPhpVar m n` on `(pigeon, hole)` pairs. -/
theorem weakPhpVar_inj {m n : Nat} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n}
    (h : weakPhpVar m n i₁ j₁ = weakPhpVar m n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have heq : i₁.val * n + j₁.val = i₂.val * n + j₂.val := congrArg Fin.val h
  have hi1 : j₁.val < n := j₁.isLt
  have hi2 : j₂.val < n := j₂.isLt
  have hdiv : i₁.val = i₂.val := by
    have h1 := congrArg (· / n) heq
    rw [Nat.add_comm (i₁.val * n), Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hi1, Nat.zero_add,
      Nat.add_comm (i₂.val * n), Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hi2, Nat.zero_add] at h1
    exact h1
  have hjv : j₁.val = j₂.val := by
    rw [hdiv] at heq; omega
  exact ⟨Fin.ext hdiv, Fin.ext hjv⟩

/-- Constructive unsatisfiability of **`WeakPigeon(m, n)`** (`n + 1 ≤ m`) via reduction to `phpCNF_unsat`. -/
theorem weakPhpCNF_unsat (m n : Nat) (hm : n + 1 ≤ m) :
    (weakPhpCNF m n).Unsatisfiable := by
  intro a
  cases ha : (weakPhpCNF m n).eval a with
  | false => rfl
  | true =>
      have hall := List.all_eq_true.mp ha
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hi0 : (0 : Nat) < m := by omega
        have hc : weakPhpTotalityClause m 0 ⟨0, hi0⟩ ∈ weakPhpCNF m 0 :=
          List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange ⟨0, hi0⟩))
        have hev := hall _ hc
        simp [weakPhpTotalityClause, Clause.eval] at hev
      · let a' : Assignment ((n + 1) * n) := fun v =>
          let i : Fin (n + 1) := ⟨v.val / n, div_lt_of_lt_mul_cf v.isLt⟩
          let j : Fin n := ⟨v.val % n, Nat.mod_lt _ hn_pos⟩
          a (weakPhpVar m n ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ j)
        have ha'_eq : ∀ (i : Fin (n + 1)) (j : Fin n),
            a' (phpVar n i j) = a (weakPhpVar m n ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ j) := by
          intro i j
          have hv : (phpVar n i j).val = i.val * n + j.val := rfl
          have hdiv : (phpVar n i j).val / n = i.val := by
            rw [hv, Nat.add_comm, Nat.add_mul_div_right _ _ hn_pos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
          have hmod : (phpVar n i j).val % n = j.val := by
            rw [hv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
          simp only [a', Fin.eta, hdiv, hmod]
        have hphp : (phpCNF n).eval a' = true := by
          rw [CNF.eval, List.all_eq_true]
          intro c hc
          rw [phpCNF, List.mem_append] at hc
          rcases hc with hc | hc
          · rw [List.mem_map] at hc
            rcases hc with ⟨i, _, rfl⟩
            have hc_m : weakPhpTotalityClause m n ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ∈ weakPhpCNF m n :=
              List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange _))
            have hev := hall _ hc_m
            simp only [phpTotalityClause, weakPhpTotalityClause, Clause.eval, List.any_eq_true,
              List.mem_map, List.mem_finRange, true_and] at hev ⊢
            rcases hev with ⟨_, ⟨j, rfl⟩, hj⟩
            refine ⟨_, ⟨j, rfl⟩, ?_⟩
            simpa [Lit.eval, ha'_eq i j] using hj
          · rw [List.mem_flatMap] at hc
            rcases hc with ⟨i₁, _, hc⟩
            rw [List.mem_flatMap] at hc
            rcases hc with ⟨i₂, hi₂, hc⟩
            rw [List.mem_filter] at hi₂
            have hlt : i₁.val < i₂.val := decide_eq_true_eq.mp hi₂.2
            rw [List.mem_map] at hc
            rcases hc with ⟨j, _, rfl⟩
            have hc_m : weakPhpInjectivityClause m n
                ⟨i₁.val, Nat.lt_of_lt_of_le i₁.isLt hm⟩
                ⟨i₂.val, Nat.lt_of_lt_of_le i₂.isLt hm⟩ j ∈ weakPhpCNF m n := by
              apply List.mem_append_right
              rw [List.mem_flatMap]
              refine ⟨⟨i₁.val, Nat.lt_of_lt_of_le i₁.isLt hm⟩, List.mem_finRange _, ?_⟩
              rw [List.mem_flatMap]
              refine ⟨⟨i₂.val, Nat.lt_of_lt_of_le i₂.isLt hm⟩,
                List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hlt⟩,
                List.mem_map_of_mem (List.mem_finRange j)⟩
            have hev := hall _ hc_m
            simp only [phpInjectivityClause, weakPhpInjectivityClause, Clause.eval, List.any_cons,
              List.any_nil, Bool.or_false, Lit.eval] at hev ⊢
            simpa [ha'_eq i₁ j, ha'_eq i₂ j] using hev
        have hunsat := phpCNF_unsat n a'
        rw [hphp] at hunsat
        cases hunsat

/-! ### Constructive `WeakPigeon` Pseudo-Reduction Operators (`Size` & `Width`) -/

private def holeSatB (m n : Nat) (a : Assignment (m * n)) : Bool :=
  (List.finRange m).all fun i₁ =>
    ((List.finRange m).filter fun i₂ => decide (i₁.val < i₂.val)).all fun i₂ =>
      (List.finRange n).all fun j =>
        !(a (weakPhpVar m n i₁ j) && a (weakPhpVar m n i₂ j))

private def pigeonSatB (m n : Nat) (i : Fin m) (a : Assignment (m * n)) : Bool :=
  (weakPhpTotalityClause m n i).eval a

private def goodForB (m n : Nat) (I : List (Fin m)) (a : Assignment (m * n)) : Bool :=
  holeSatB m n a && I.all fun i => pigeonSatB m n i a

private theorem holeSatB_eq_true_iff {m n : Nat} {a : Assignment (m * n)} :
    holeSatB m n a = true ↔
      ∀ (i₁ i₂ : Fin m) (j : Fin n), i₁.val < i₂.val →
        ¬ (a (weakPhpVar m n i₁ j) = true ∧ a (weakPhpVar m n i₂ j) = true) := by
  simp only [holeSatB, List.all_eq_true, List.mem_finRange, List.mem_filter,
    decide_eq_true_eq, true_and, Bool.not_eq_true', true_implies]
  constructor
  · intro h i₁ i₂ j hlt ⟨h1, h2⟩
    have hfalse := h i₁ i₂ hlt j
    rw [h1, h2] at hfalse
    cases hfalse
  · intro h i₁ i₂ hlt j
    cases h1 : a (weakPhpVar m n i₁ j) <;> cases h2 : a (weakPhpVar m n i₂ j) <;> try rfl
    exfalso
    exact h i₁ i₂ j hlt ⟨h1, h2⟩

private theorem holeSatB_any_neq {m n : Nat} {a : Assignment (m * n)}
    (hsat : holeSatB m n a = true) {i₁ i₂ : Fin m} {j : Fin n} (hne : i₁ ≠ i₂)
    (h1 : a (weakPhpVar m n i₁ j) = true) (h2 : a (weakPhpVar m n i₂ j) = true) : False := by
  have h := holeSatB_eq_true_iff.mp hsat
  rcases Nat.lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
  · exact h i₁ i₂ j hlt ⟨h1, h2⟩
  · exact hne (Fin.ext heq)
  · exact h i₂ i₁ j hgt ⟨h2, h1⟩

private def wordToAssign (N : Nat) (w : TTWord) : Assignment N :=
  fun v => w.getD v.val false

private def assignToWord (N : Nat) (a : Assignment N) : TTWord :=
  (List.finRange N).map a

private theorem assignToWord_length (N : Nat) (a : Assignment N) :
    (assignToWord N a).length = N := by
  simp [assignToWord, List.length_map, List.length_finRange]

private theorem wordToAssign_assignToWord (N : Nat) (a : Assignment N) :
    wordToAssign N (assignToWord N a) = a := by
  funext v
  simp only [wordToAssign, assignToWord, List.getD_eq_getElem?_getD]
  have hv : v.val < ((List.finRange N).map a).length := by
    simp [List.length_map, List.length_finRange, v.isLt]
  rw [List.getElem?_eq_getElem hv, Option.getD_some, List.getElem_map, List.getElem_finRange]
  exact congrArg a (Fin.ext rfl)

private def impliedByPigeonsB {m n : Nat} (Lines : SemanticLineLanguage (m * n))
    (I : List (Fin m)) (line : Lines.Line) : Bool :=
  (ConstructiveKarpLipton.wordsOfLen (m * n)).all fun w =>
    !goodForB m n I (wordToAssign (m * n) w) || Lines.eval line (wordToAssign (m * n) w)

private theorem impliedByPigeonsB_eq_true_iff {m n : Nat} (Lines : SemanticLineLanguage (m * n))
    (I : List (Fin m)) (line : Lines.Line) :
    impliedByPigeonsB Lines I line = true ↔
      ∀ a : Assignment (m * n), goodForB m n I a = true → Lines.eval line a = true := by
  unfold impliedByPigeonsB
  rw [List.all_eq_true]
  constructor
  · intro h a ha
    let w := assignToWord (m * n) a
    have hw_mem : w ∈ ConstructiveKarpLipton.wordsOfLen (m * n) :=
      (ConstructiveKarpLipton.mem_wordsOfLen_iff (m * n) w).mpr (assignToWord_length (m * n) a)
    have hor := h w hw_mem
    rw [wordToAssign_assignToWord] at hor
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hor
    rcases hor with hbad | hok
    · rw [hbad] at ha; cases ha
    · exact hok
  · intro h w _
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    cases hgood : goodForB m n I (wordToAssign (m * n) w) with
    | false => left; rfl
    | true => right; exact h (wordToAssign (m * n) w) hgood

private def eraseDupsFin {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ l then eraseDupsFin l else a :: eraseDupsFin l

private theorem mem_eraseDupsFin_iff {α : Type} [DecidableEq α] (a : α) :
    ∀ l : List α, a ∈ eraseDupsFin l ↔ a ∈ l
  | [] => by simp [eraseDupsFin]
  | b :: l => by
      dsimp only [eraseDupsFin]
      split_ifs with h
      · rw [mem_eraseDupsFin_iff a l]
        exact ⟨fun ha => List.mem_cons_of_mem b ha, fun ha => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact h
          · exact ha'⟩
      · simp only [List.mem_cons]
        rw [mem_eraseDupsFin_iff a l]

private theorem nodup_eraseDupsFin {α : Type} [DecidableEq α] :
    ∀ l : List α, (eraseDupsFin l).Nodup
  | [] => List.nodup_nil
  | b :: l => by
      dsimp only [eraseDupsFin]
      split_ifs with h
      · exact nodup_eraseDupsFin l
      · exact List.nodup_cons.mpr ⟨fun hb => h ((mem_eraseDupsFin_iff b l).mp hb), nodup_eraseDupsFin l⟩

private theorem length_eraseDupsFin_le {α : Type} [DecidableEq α] :
    ∀ l : List α, (eraseDupsFin l).length ≤ l.length
  | [] => Nat.le_refl 0
  | _ :: l => by
      dsimp only [eraseDupsFin]
      split_ifs
      · simp only [List.length_cons]; exact Nat.le_trans (length_eraseDupsFin_le l) (Nat.le_succ _)
      · simp only [List.length_cons]; exact Nat.succ_le_succ (length_eraseDupsFin_le l)

private def holeOfVar (m n : Nat) (hn : 0 < n) (v : Fin (m * n)) : Fin n :=
  ⟨v.val % n, Nat.mod_lt _ hn⟩

private def pigeonOfVar (m n : Nat) (v : Fin (m * n)) : Fin m :=
  ⟨v.val / n, div_lt_of_lt_mul_cf v.isLt⟩

private theorem holeOfVar_weakPhpVar {m n : Nat} (hn : 0 < n) (i : Fin m) (j : Fin n) :
    holeOfVar m n hn (weakPhpVar m n i j) = j := by
  apply Fin.ext
  change (i.val * n + j.val) % n = j.val
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

private theorem pigeonOfVar_weakPhpVar {m n : Nat} (hn : 0 < n) (i : Fin m) (j : Fin n) :
    pigeonOfVar m n (weakPhpVar m n i j) = i := by
  apply Fin.ext
  change (i.val * n + j.val) / n = i.val
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]

private theorem weakPhpVar_pigeon_hole {m n : Nat} (hn : 0 < n) (v : Fin (m * n)) :
    weakPhpVar m n (pigeonOfVar m n v) (holeOfVar m n hn v) = v := by
  apply Fin.ext
  change (v.val / n) * n + v.val % n = v.val
  rw [Nat.mul_comm, Nat.div_add_mod]

private def listIdxOf {α : Type} [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | b :: l => if a = b then 0 else listIdxOf a l + 1

private theorem listIdxOf_lt_of_mem {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → listIdxOf a l < l.length
  | [], ha => nomatch ha
  | b :: l, ha => by
      dsimp only [listIdxOf]
      split_ifs with heq
      · simp only [List.length_cons]; omega
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact absurd rfl heq
        · simp only [List.length_cons]; exact Nat.succ_lt_succ (listIdxOf_lt_of_mem ha')

private theorem listIdxOf_inj {α : Type} [DecidableEq α] :
    ∀ {l : List α} {a b : α}, a ∈ l → b ∈ l → listIdxOf a l = listIdxOf b l → a = b
  | [], _, _, ha, _, _ => nomatch ha
  | x :: l, a, b, ha, hb, heq => by
      dsimp only [listIdxOf] at heq
      by_cases hax : a = x <;> by_cases hbx : b = x
      · exact hax.trans hbx.symm
      · simp only [hax, hbx, ↓reduceIte] at heq
        omega
      · simp only [hax, hbx, ↓reduceIte] at heq
        omega
      · simp only [hax, hbx, ↓reduceIte] at heq
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact absurd rfl hax
        · rcases List.mem_cons.mp hb with rfl | hb'
          · exact absurd rfl hbx
          · exact listIdxOf_inj ha' hb' (Nat.succ.inj heq)

private theorem exists_good_matching_of_le {m n : Nat} (I : List (Fin m)) (hI : I.length ≤ n) :
    ∃ a : Assignment (m * n), goodForB m n I a = true := by
  let u := eraseDupsFin I
  have hu_le : u.length ≤ n := Nat.le_trans (length_eraseDupsFin_le I) hI
  let a : Assignment (m * n) := fun v =>
    if hn : 0 < n then
      let i := pigeonOfVar m n v
      let j := holeOfVar m n hn v
      u.any (fun x => decide (x.val = i.val)) && decide (j.val = listIdxOf i u)
    else false
  have ha_eq : ∀ (i : Fin m) (j : Fin n),
      a (weakPhpVar m n i j) =
        (u.any (fun x => decide (x.val = i.val)) && decide (j.val = listIdxOf i u)) := by
    intro i j
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    dsimp only [a]
    simp only [hn, ↓reduceDIte, pigeonOfVar_weakPhpVar hn, holeOfVar_weakPhpVar hn]
  refine ⟨a, ?_⟩
  simp only [goodForB, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rw [holeSatB_eq_true_iff]
    intro i₁ i₂ j hlt ⟨h1, h2⟩
    rw [ha_eq i₁ j] at h1
    rw [ha_eq i₂ j] at h2
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h1 h2
    rcases h1.1 with ⟨x₁, hx₁, hx₁_eq⟩
    rcases h2.1 with ⟨x₂, hx₂, hx₂_eq⟩
    have hi₁_mem : i₁ ∈ u := Fin.ext hx₁_eq ▸ hx₁
    have hi₂_mem : i₂ ∈ u := Fin.ext hx₂_eq ▸ hx₂
    have heq_idx : listIdxOf i₁ u = listIdxOf i₂ u := h1.2.symm.trans h2.2
    have heq_i := listIdxOf_inj hi₁_mem hi₂_mem heq_idx
    rw [heq_i] at hlt
    exact Nat.lt_irrefl _ hlt
  · intro i hi
    have hi_u : i ∈ u := (mem_eraseDupsFin_iff i I).mpr hi
    have hidx : listIdxOf i u < n := Nat.lt_of_lt_of_le (listIdxOf_lt_of_mem hi_u) hu_le
    let j : Fin n := ⟨listIdxOf i u, hidx⟩
    simp only [pigeonSatB, weakPhpTotalityClause, Clause.eval, List.any_eq_true,
      List.mem_map, List.mem_finRange, true_and]
    refine ⟨_, ⟨j, rfl⟩, ?_⟩
    simp only [Lit.eval, beq_true]
    rw [ha_eq i j]
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
    exact ⟨⟨i, hi_u, rfl⟩, rfl⟩

private theorem weakPhpCNF_mem_cases {m n : Nat} {c : Clause (m * n)} (hc : c ∈ weakPhpCNF m n) :
    (∃ i : Fin m, c = weakPhpTotalityClause m n i) ∨
    (∃ i₁ i₂ : Fin m, ∃ j : Fin n, i₁.val < i₂.val ∧ c = weakPhpInjectivityClause m n i₁ i₂ j) := by
  rw [weakPhpCNF, List.mem_append] at hc
  rcases hc with hc | hc
  · rw [List.mem_map] at hc
    rcases hc with ⟨i, _, rfl⟩
    exact Or.inl ⟨i, rfl⟩
  · rw [List.mem_flatMap] at hc
    rcases hc with ⟨i₁, _, hc⟩
    rw [List.mem_flatMap] at hc
    rcases hc with ⟨i₂, hi₂, hc⟩
    rw [List.mem_filter] at hi₂
    have hlt : i₁.val < i₂.val := decide_eq_true_eq.mp hi₂.2
    rw [List.mem_map] at hc
    rcases hc with ⟨j, _, rfl⟩
    exact Or.inr ⟨i₁, i₂, j, hlt, rfl⟩

private theorem weakPhpInjectivity_impliedByPigeonsB {m n : Nat}
    (Lines : SemanticLineLanguage (m * n)) (I : List (Fin m))
    {i₁ i₂ : Fin m} {j : Fin n} (hlt : i₁.val < i₂.val) {line : Lines.Line}
    (hsound : ∀ a : Assignment (m * n),
      (∀ c ∈ [weakPhpInjectivityClause m n i₁ i₂ j], Clause.eval c a = true) →
      Lines.eval line a = true) :
    impliedByPigeonsB Lines I line = true := by
  rw [impliedByPigeonsB_eq_true_iff]
  intro a ha
  apply hsound a
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  simp only [goodForB, Bool.and_eq_true] at ha
  have hinj := holeSatB_eq_true_iff.mp ha.1 i₁ i₂ j hlt
  simp only [weakPhpInjectivityClause, Clause.eval, List.any_cons, List.any_nil,
    Bool.or_false, Lit.eval, Bool.or_eq_true]
  cases h1 : a (weakPhpVar m n i₁ j) <;> cases h2 : a (weakPhpVar m n i₂ j)
  · left; rfl
  · left; rfl
  · right; rfl
  · exact absurd ⟨h1, h2⟩ hinj

private theorem weakPhpSize_never_bot (m n : Nat) (Lines : SemanticLineLanguage (m * n))
    (I : List (Fin m)) (hI : I.length ≤ n) :
    impliedByPigeonsB Lines I Lines.bot = false := by
  obtain ⟨a, ha⟩ := exists_good_matching_of_le I hI
  cases hbot : impliedByPigeonsB Lines I Lines.bot with
  | false => rfl
  | true =>
      have hev := (impliedByPigeonsB_eq_true_iff Lines I Lines.bot).mp hbot a ha
      rw [Lines.bot_eval a] at hev
      cases hev

private theorem weakPhpSize_extend_axiom (m n : Nat) (Lines : SemanticLineLanguage (m * n))
    (s : List (Fin m)) (_ : s.length < n)
    (cs : List (Clause (m * n))) (hcs_len : cs.length ≤ 1)
    (hcs : ∀ c ∈ cs, c ∈ weakPhpCNF m n) (line : Lines.Line)
    (hsound : ∀ a : Assignment (m * n),
      (∀ c ∈ cs, Clause.eval c a = true) → Lines.eval line a = true) :
    ∃ s' : List (Fin m), s'.length ≤ s.length + 1 ∧
      (∀ prev, impliedByPigeonsB Lines s prev = true → impliedByPigeonsB Lines s' prev = true) ∧
      impliedByPigeonsB Lines s' line = true := by
  cases cs with
  | nil =>
      refine ⟨s, Nat.le_succ _, fun _ h => h, ?_⟩
      rw [impliedByPigeonsB_eq_true_iff]
      intro a _
      exact hsound a (fun _ hx => nomatch hx)
  | cons c rest =>
      cases rest with
      | cons _ _ => exact absurd (Nat.le_of_succ_le_succ hcs_len) (Nat.not_succ_le_zero _)
      | nil =>
          rcases weakPhpCNF_mem_cases (hcs c List.mem_cons_self) with
            ⟨i, rfl⟩ | ⟨i₁, i₂, j, hlt, rfl⟩
          · refine ⟨i :: s, Nat.le_refl _, fun prev hprev => ?_, ?_⟩
            · rw [impliedByPigeonsB_eq_true_iff] at hprev ⊢
              intro a ha
              simp only [goodForB, List.all_cons, Bool.and_eq_true] at ha
              exact hprev a (by simp only [goodForB, Bool.and_eq_true]; exact ⟨ha.1, ha.2.2⟩)
            · rw [impliedByPigeonsB_eq_true_iff]
              intro a ha
              apply hsound a
              intro x hx; rw [List.mem_singleton] at hx; subst hx
              simp only [goodForB, List.all_cons, Bool.and_eq_true] at ha
              exact ha.2.1
          · exact ⟨s, Nat.le_succ _, fun _ h => h,
              weakPhpInjectivity_impliedByPigeonsB Lines s hlt hsound⟩

private theorem weakPhpSize_extend_infer (m n : Nat) (Lines : SemanticLineLanguage (m * n))
    (s : List (Fin m)) (_ : s.length < n) (deps : List Lines.Line) (line : Lines.Line)
    (hdeps : ∀ d ∈ deps, impliedByPigeonsB Lines s d = true)
    (hsound : ∀ a : Assignment (m * n),
      (∀ d ∈ deps, Lines.eval d a = true) → Lines.eval line a = true) :
    ∃ s' : List (Fin m), s'.length ≤ s.length + 1 ∧
      (∀ prev, impliedByPigeonsB Lines s prev = true → impliedByPigeonsB Lines s' prev = true) ∧
      impliedByPigeonsB Lines s' line = true := by
  refine ⟨s, Nat.le_succ _, fun _ h => h, ?_⟩
  rw [impliedByPigeonsB_eq_true_iff]
  intro a ha
  apply hsound a
  intro d hd
  exact (impliedByPigeonsB_eq_true_iff Lines s d).mp (hdeps d hd) a ha

/-- **Concrete `WeakPigeon(m, n)` Size Pseudo-Reduction (`weakPhpSizePseudoReduction`,
`[propext, Quot.sound]`):** works for ANY `SemanticLineLanguage (m * n)` at capacity `cap = n`! -/
def weakPhpSizePseudoReduction (m n : Nat) (Lines : SemanticLineLanguage (m * n)) :
    PseudoReductionOp (weakPhpCNF m n) Lines n where
  State := List (Fin m)
  cost := List.length
  accepts := impliedByPigeonsB Lines
  init := []
  init_cost := rfl
  never_bot := weakPhpSize_never_bot m n Lines
  extend_axiom := weakPhpSize_extend_axiom m n Lines
  extend_infer := weakPhpSize_extend_infer m n Lines

/-- Concrete size lower bound: every single-axiom `SemanticRefutation` of `weakPhpCNF m n` in any line language has size `> n`. -/
theorem weakPhp_semantic_size_lower_bound (m n : Nat) (Lines : SemanticLineLanguage (m * n))
    (π : SemanticRefutation Lines (weakPhpCNF m n)) (hfan : π.maxAxiomFanIn ≤ 1) :
    n < π.size :=
  pseudo_reduction_forces_semantic_size_lower_bound (weakPhpSizePseudoReduction m n Lines) π hfan

private theorem clause_eval_dedupLits {N : Nat} (c : Clause N) (a : Assignment N) :
    Clause.eval (dedupLits c) a = Clause.eval c a := by
  cases h : Clause.eval c a with
  | true =>
      simp only [Clause.eval, List.any_eq_true] at h ⊢
      rcases h with ⟨l, hl, hla⟩
      exact ⟨l, mem_dedupLits.mpr hl, hla⟩
  | false =>
      cases ht : Clause.eval (dedupLits c) a with
      | false => rfl
      | true =>
          exfalso
          simp only [Clause.eval, List.any_eq_true] at ht
          rcases ht with ⟨l, hl, hla⟩
          have hc_t : Clause.eval c a = true := by
            simp only [Clause.eval, List.any_eq_true]
            exact ⟨l, mem_dedupLits.mp hl, hla⟩
          rw [h] at hc_t
          cases hc_t

private theorem weakPhp_hole_steal {m n : Nat} (hn : 0 < n)
    (i₀ : Fin m) (I' : List (Fin m)) (c : Clause (m * n))
    (hfit : I'.length + clauseWidth c < n)
    (himp : impliedByPigeonsB (clauseLineLang (m * n)) (i₀ :: I') c = true) :
    impliedByPigeonsB (clauseLineLang (m * n)) I' c = true := by
  cases hres : impliedByPigeonsB (clauseLineLang (m * n)) I' c with
  | true => rfl
  | false =>
      exfalso
      have hfind : ∃ w ∈ ConstructiveKarpLipton.wordsOfLen (m * n),
          goodForB m n I' (wordToAssign (m * n) w) = true ∧
          Clause.eval c (wordToAssign (m * n) w) = false :=
        match hf : (ConstructiveKarpLipton.wordsOfLen (m * n)).find?
            (fun w => goodForB m n I' (wordToAssign (m * n) w) &&
              !Clause.eval c (wordToAssign (m * n) w)) with
        | some w =>
            ⟨w, List.mem_of_find?_eq_some hf, by
              have hs := List.find?_some hf
              simpa only [Bool.and_eq_true, Bool.not_eq_true'] using hs⟩
        | none => by
            have hall : impliedByPigeonsB (clauseLineLang (m * n)) I' c = true := by
              unfold impliedByPigeonsB
              rw [List.all_eq_true]
              intro w hw
              have hneg := List.find?_eq_none.mp hf w hw
              simp only [Bool.and_eq_true, Bool.not_eq_true', not_and] at hneg
              simp only [Bool.or_eq_true, Bool.not_eq_true']
              cases hg : goodForB m n I' (wordToAssign (m * n) w) with
              | false => left; rfl
              | true =>
                  right
                  cases hc : Clause.eval c (wordToAssign (m * n) w) with
                  | true => change Clause.eval c (wordToAssign (m * n) w) = true; exact hc
                  | false => exact absurd hc (hneg hg)
            rw [hall] at hres
            cases hres
      rcases hfind with ⟨w, _, hgood_a, hc_a⟩
      let a := wordToAssign (m * n) w
      have ha_hole : holeSatB m n a = true := ((Bool.and_eq_true _ _).mp hgood_a).1
      have ha_pig : ∀ i ∈ I', pigeonSatB m n i a = true :=
        List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hgood_a).2
      let c' := dedupLits c
      have hc'_eval : Clause.eval c' a = false := by rw [clause_eval_dedupLits]; exact hc_a
      let holeWitness : Fin m → Fin n := fun i =>
        ((List.finRange n).find? (fun j => a (weakPhpVar m n i j))).getD ⟨0, hn⟩
      have hhw_spec : ∀ i ∈ I', a (weakPhpVar m n i (holeWitness i)) = true := by
        intro i hi
        have hp := ha_pig i hi
        simp only [pigeonSatB, weakPhpTotalityClause, Clause.eval, List.any_eq_true,
          List.mem_map, List.mem_finRange, true_and, Lit.eval, bool_beq_eq_true] at hp
        rcases hp with ⟨_, ⟨j₀, rfl⟩, hj₀⟩
        cases hf : (List.finRange n).find? (fun j => a (weakPhpVar m n i j)) with
        | none =>
            have hnone := List.find?_eq_none.mp hf j₀ (List.mem_finRange j₀)
            exact absurd hj₀ hnone
        | some j₁ =>
            have hj₁ := List.find?_some hf
            simpa only [holeWitness, hf, Option.getD_some] using hj₁
      let a' : Assignment (m * n) := fun v =>
        I'.any (fun i => decide (v = weakPhpVar m n i (holeWitness i))) ||
        c'.any (fun l => decide (l = ⟨v, false⟩))
      have ha'_sub : ∀ v, a' v = true → a v = true := by
        intro v hv
        simp only [a', Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hv
        rcases hv with ⟨i, hi, rfl⟩ | ⟨l, hl, hleq⟩
        · exact hhw_spec i hi
        · subst hleq
          cases ha_false : a v with
          | true => rfl
          | false =>
              exfalso
              have ht : Clause.eval c' a = true := by
                simp only [Clause.eval, List.any_eq_true]
                exact ⟨⟨v, false⟩, hl, by dsimp only [Lit.eval]; rw [ha_false]; rfl⟩
              rw [hc'_eval] at ht
              cases ht
      let blocked : List (Fin n) := I'.map holeWitness ++ c'.map (fun l => holeOfVar m n hn l.var)
      have hblocked_len : blocked.length < (List.finRange n).length := by
        simp only [blocked, List.length_append, List.length_map, List.length_finRange]
        exact hfit
      have hfree : ∃ j : Fin n, j ∉ blocked :=
        match hf : (List.finRange n).find? (fun j => !(blocked.any (fun x => decide (x.val = j.val)))) with
        | some j => ⟨j, fun hj => by
            have hs := List.find?_some hf
            simp only [Bool.not_eq_true'] at hs
            have htrue : blocked.any (fun x => decide (x.val = j.val)) = true :=
              List.any_eq_true.mpr ⟨j, hj, decide_eq_true rfl⟩
            rw [htrue] at hs
            cases hs⟩
        | none => by
            have hsub : ∀ j ∈ List.finRange n, j ∈ blocked := fun j hj => by
              have hneg := List.find?_eq_none.mp hf j hj
              cases hany : blocked.any (fun x => decide (x.val = j.val)) with
              | false => simp only [hany, Bool.not_false] at hneg; exact absurd trivial hneg
              | true =>
                  simp only [List.any_eq_true, decide_eq_true_eq] at hany
                  rcases hany with ⟨x, hx, hxval⟩
                  exact Fin.ext hxval.symm ▸ hx
            have hle := nodup_length_le_of_subset (List.nodup_finRange n) hsub
            exact absurd hle (Nat.not_le_of_gt hblocked_len)
      rcases hfree with ⟨jStar, hjStar⟩
      let a'' : Assignment (m * n) := fun v =>
        if v = weakPhpVar m n i₀ jStar then true else a' v
      have ha'_not_jStar : ∀ i : Fin m, a' (weakPhpVar m n i jStar) = false := by
        intro i
        cases h : a' (weakPhpVar m n i jStar) with
        | false => rfl
        | true =>
            exfalso
            simp only [a', Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
            rcases h with ⟨i₁, hi₁, heq⟩ | ⟨l, hl, hleq⟩
            · have hinj := (weakPhpVar_inj heq).2
              apply hjStar
              exact List.mem_append_left _ (hinj ▸ List.mem_map_of_mem hi₁)
            · apply hjStar
              apply List.mem_append_right
              have hhole : holeOfVar m n hn l.var = jStar := by
                rw [hleq]
                exact holeOfVar_weakPhpVar hn i jStar
              rw [← hhole]
              exact List.mem_map_of_mem hl
      have hgood_a'' : goodForB m n (i₀ :: I') a'' = true := by
        simp only [goodForB, Bool.and_eq_true, List.all_eq_true]
        constructor
        · rw [holeSatB_eq_true_iff]
          intro i₁ i₂ j hlt ⟨h1, h2⟩
          if hj : j = jStar then
            have hi_eq : ∀ i', a'' (weakPhpVar m n i' j) = true → i' = i₀ := fun i' hi' =>
              if hne : i' = i₀ then hne else by
                dsimp only [a''] at hi'
                rw [ite_eq_right_iff.mpr (fun he => absurd (weakPhpVar_inj he).1 hne), hj, ha'_not_jStar i'] at hi'
                cases hi'
            rw [hi_eq i₁ h1, hi_eq i₂ h2] at hlt
            exact Nat.lt_irrefl _ hlt
          else
            have ha_j : ∀ i', a'' (weakPhpVar m n i' j) = true → a (weakPhpVar m n i' j) = true := fun i' hi' => by
              dsimp only [a''] at hi'
              rw [ite_eq_right_iff.mpr (fun he => absurd (weakPhpVar_inj he).2 hj)] at hi'
              exact ha'_sub _ hi'
            exact holeSatB_eq_true_iff.mp ha_hole i₁ i₂ j hlt ⟨ha_j i₁ h1, ha_j i₂ h2⟩
        · intro i hi
          rcases List.mem_cons.mp hi with rfl | hi'
          · simp only [pigeonSatB, weakPhpTotalityClause, Clause.eval, List.any_eq_true,
              List.mem_map, List.mem_finRange, true_and, Lit.eval, bool_beq_eq_true]
            refine ⟨_, ⟨jStar, rfl⟩, ?_⟩
            dsimp only [a'']
            exact ite_eq_left_iff.mpr (fun h => absurd rfl h)
          · simp only [pigeonSatB, weakPhpTotalityClause, Clause.eval, List.any_eq_true,
              List.mem_map, List.mem_finRange, true_and, Lit.eval, bool_beq_eq_true]
            refine ⟨_, ⟨holeWitness i, rfl⟩, ?_⟩
            dsimp only [a'']
            split_ifs
            · rfl
            · dsimp only [a']
              rw [Bool.or_eq_true]
              left
              rw [List.any_eq_true]
              exact ⟨i, hi', decide_eq_true rfl⟩
      have hc_a'' : Clause.eval c a'' = false := by
        rw [← clause_eval_dedupLits]
        cases ht : Clause.eval c' a'' with
        | false => rfl
        | true =>
            exfalso
            simp only [Clause.eval, List.any_eq_true] at ht
            rcases ht with ⟨l, hl, hlt⟩
            dsimp only [Lit.eval] at hlt
            cases hsign : l.sign with
            | false =>
                have hl_eq : l = ⟨l.var, false⟩ := by cases l; cases hsign; rfl
                have ha'_v : a' l.var = true := by
                  simp only [a', Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
                  exact Or.inr ⟨l, hl, hl_eq⟩
                have ha''_v : a'' l.var = true := by
                  dsimp only [a'']
                  split_ifs
                  · rfl
                  · exact ha'_v
                rw [ha''_v, hsign] at hlt
                cases hlt
            | true =>
                have hl_pos : l = ⟨l.var, true⟩ := by cases l; cases hsign; rfl
                have hnot_star : l.var ≠ weakPhpVar m n i₀ jStar := by
                  intro heq
                  apply hjStar
                  apply List.mem_append_right
                  have hhole : holeOfVar m n hn l.var = jStar := by rw [heq]; exact holeOfVar_weakPhpVar hn i₀ jStar
                  rw [← hhole]
                  exact List.mem_map_of_mem hl
                have ha'_v : a' l.var = true := by
                  simpa only [a'', hnot_star, ↓reduceIte, hsign, beq_true] using hlt
                have ha_v : a l.var = true := ha'_sub l.var ha'_v
                have hc'_t : Clause.eval c' a = true := by
                  simp only [Clause.eval, List.any_eq_true]
                  exact ⟨l, hl, by dsimp only [Lit.eval]; rw [hsign, ha_v]; rfl⟩
                rw [hc'_eval] at hc'_t
                cases hc'_t
      have himp_ev := (impliedByPigeonsB_eq_true_iff (clauseLineLang (m * n)) (i₀ :: I') c).mp himp a'' hgood_a''
      change Clause.eval c a'' = true at himp_ev
      rw [hc_a''] at himp_ev
      cases himp_ev

private theorem weakPhpWidth_lo_to_hi (m n : Nat) (C : (clauseLineLang (m * n)).Line) :
    (∃ I : List (Fin m), I.length ≤ n / 3 ∧ impliedByPigeonsB (clauseLineLang (m * n)) I C = true) →
    (∃ I : List (Fin m), I.length ≤ 2 * (n / 3) ∧ impliedByPigeonsB (clauseLineLang (m * n)) I C = true) :=
  fun ⟨I, hI, himp⟩ => ⟨I, Nat.le_trans hI (by rw [Nat.two_mul]; exact Nat.le_add_right _ _), himp⟩

private theorem weakPhpWidth_axiom_cost (m n : Nat) (hn3 : 3 ≤ n)
    (cs : List (Clause (m * n))) (hcs_len : cs.length ≤ 1)
    (hcs : ∀ c ∈ cs, c ∈ weakPhpCNF m n) (line : (clauseLineLang (m * n)).Line)
    (hsound : ∀ a : Assignment (m * n),
      (∀ c ∈ cs, Clause.eval c a = true) → (clauseLineLang (m * n)).eval line a = true) :
    ∃ I : List (Fin m), I.length ≤ n / 3 ∧
      impliedByPigeonsB (clauseLineLang (m * n)) I line = true := by
  cases cs with
  | nil =>
      refine ⟨[], Nat.zero_le _, ?_⟩
      rw [impliedByPigeonsB_eq_true_iff]
      intro a _
      exact hsound a (fun _ hx => nomatch hx)
  | cons c rest =>
      cases rest with
      | cons _ _ => exact absurd (Nat.le_of_succ_le_succ hcs_len) (Nat.not_succ_le_zero _)
      | nil =>
          rcases weakPhpCNF_mem_cases (hcs c List.mem_cons_self) with
            ⟨i, rfl⟩ | ⟨i₁, i₂, j, hlt, rfl⟩
          · refine ⟨[i], (Nat.div_le_div_right (c := 3) hn3 : 3 / 3 ≤ n / 3), ?_⟩
            rw [impliedByPigeonsB_eq_true_iff]
            intro a ha
            apply hsound a
            intro x hx; rw [List.mem_singleton] at hx; subst hx
            simp only [goodForB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ha
            exact ha.2
          · exact ⟨[], Nat.zero_le _,
              weakPhpInjectivity_impliedByPigeonsB (clauseLineLang (m * n)) [] hlt hsound⟩

private theorem weakPhpWidth_infer_subadditive (m n : Nat)
    (deps : List ((clauseLineLang (m * n)).Line)) (line : (clauseLineLang (m * n)).Line)
    (hlen : deps.length ≤ 2)
    (hdeps : ∀ d ∈ deps, ∃ I : List (Fin m), I.length ≤ n / 3 ∧
      impliedByPigeonsB (clauseLineLang (m * n)) I d = true)
    (hsound : ∀ a : Assignment (m * n),
      (∀ d ∈ deps, (clauseLineLang (m * n)).eval d a = true) →
      (clauseLineLang (m * n)).eval line a = true) :
    ∃ I : List (Fin m), I.length ≤ 2 * (n / 3) ∧
      impliedByPigeonsB (clauseLineLang (m * n)) I line = true := by
  cases deps with
  | nil =>
      refine ⟨[], Nat.zero_le _, ?_⟩
      rw [impliedByPigeonsB_eq_true_iff]
      intro a _
      exact hsound a (fun _ hx => nomatch hx)
  | cons d₁ ds =>
      cases ds with
      | nil =>
          obtain ⟨I₁, hI₁, himp₁⟩ := hdeps d₁ List.mem_cons_self
          refine ⟨I₁, Nat.le_trans hI₁ (by rw [Nat.two_mul]; exact Nat.le_add_right _ _), ?_⟩
          rw [impliedByPigeonsB_eq_true_iff]
          intro a ha
          apply hsound a
          intro d hd; rw [List.mem_singleton] at hd; subst hd
          exact (impliedByPigeonsB_eq_true_iff (clauseLineLang (m * n)) I₁ d).mp himp₁ a ha
      | cons d₂ ds' =>
          cases ds' with
          | cons _ _ => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hlen)) (Nat.not_succ_le_zero _)
          | nil =>
              obtain ⟨I₁, hI₁, himp₁⟩ := hdeps d₁ List.mem_cons_self
              obtain ⟨I₂, hI₂, himp₂⟩ := hdeps d₂ (List.mem_cons_of_mem d₁ List.mem_cons_self)
              refine ⟨I₁ ++ I₂, by rw [List.length_append, Nat.two_mul]; exact Nat.add_le_add hI₁ hI₂, ?_⟩
              rw [impliedByPigeonsB_eq_true_iff]
              intro a ha
              simp only [goodForB, List.all_append, Bool.and_eq_true] at ha
              apply hsound a
              intro d hd
              rcases List.mem_cons.mp hd with rfl | hd'
              · exact (impliedByPigeonsB_eq_true_iff (clauseLineLang (m * n)) I₁ d).mp himp₁ a
                  (by simp only [goodForB, Bool.and_eq_true]; exact ⟨ha.1, ha.2.1⟩)
              · rw [List.mem_singleton] at hd'; subst hd'
                exact (impliedByPigeonsB_eq_true_iff (clauseLineLang (m * n)) I₂ d).mp himp₂ a
                  (by simp only [goodForB, Bool.and_eq_true]; exact ⟨ha.1, ha.2.2⟩)

private theorem weakPhpWidth_bot_heavy (m n : Nat) :
    ¬ ∃ I : List (Fin m), I.length ≤ 2 * (n / 3) ∧
      impliedByPigeonsB (clauseLineLang (m * n)) I (clauseLineLang (m * n)).bot = true := by
  rintro ⟨I, hI, himp⟩
  obtain ⟨a, ha⟩ := exists_good_matching_of_le I (by omega : I.length ≤ n)
  have hev := (impliedByPigeonsB_eq_true_iff (clauseLineLang (m * n)) I []).mp himp a ha
  cases hev

private theorem weakPhpWidth_small_line_gap (m n : Nat) (hn3 : 3 ≤ n) (C : (clauseLineLang (m * n)).Line)
    (hwidth : (clauseLineLang (m * n)).measure C ≤ n / 3)
    (hhi : ∃ I : List (Fin m), I.length ≤ 2 * (n / 3) ∧
      impliedByPigeonsB (clauseLineLang (m * n)) I C = true) :
    ∃ I₀ : List (Fin m), I₀.length ≤ n / 3 ∧
      impliedByPigeonsB (clauseLineLang (m * n)) I₀ C = true := by
  rcases hhi with ⟨I, hI_hi, himp⟩
  have hgap : ∀ (k : Nat) (J : List (Fin m)), J.length ≤ k →
      J.length ≤ 2 * (n / 3) → impliedByPigeonsB (clauseLineLang (m * n)) J C = true →
      ∃ I₀ : List (Fin m), I₀.length ≤ n / 3 ∧ impliedByPigeonsB (clauseLineLang (m * n)) I₀ C = true := by
    intro k
    induction k with
    | zero =>
        intro J hJ _ hJimp
        exact ⟨J, Nat.le_trans hJ (Nat.zero_le _), hJimp⟩
    | succ k ih =>
        intro J hJ hJhi hJimp
        if hle : J.length ≤ n / 3 then
          exact ⟨J, hle, hJimp⟩
        else
          cases J with
          | nil => exact absurd (Nat.zero_le _) hle
          | cons i₀ J' =>
              simp only [List.length_cons] at hJ hJhi
              change clauseWidth C ≤ n / 3 at hwidth
              have hsum : (J'.length + 1) + clauseWidth C ≤ 2 * (n / 3) + (n / 3) :=
                Nat.add_le_add hJhi hwidth
              have hfit : J'.length + clauseWidth C < n := by
                rw [Nat.succ_add] at hsum
                exact Nat.le_trans hsum (by rw [← Nat.succ_mul]; exact Nat.mul_div_le n 3)
              have hJ'imp := weakPhp_hole_steal (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn3) i₀ J' C hfit hJimp
              exact ih J' (Nat.le_of_succ_le_succ hJ) (Nat.le_trans (Nat.le_succ _) hJhi) hJ'imp
  exact hgap I.length I (Nat.le_refl _) hI_hi himp

/-- **Concrete `WeakPigeon(m, n)` Width `MeasurePseudoReductionOp` (`cap = n / 3`, `maxArity = 2`,
`[propext, Quot.sound]`):** distills the `TR26-316` pseudo-reduction gap (`lo = n / 3`, `hi = 2 * (n / 3)`). -/
def weakPhpWidthPseudoReduction (m n : Nat) (hn3 : 3 ≤ n) (_hm : n + 1 ≤ m) :
    MeasurePseudoReductionOp (weakPhpCNF m n) (clauseLineLang (m * n)) (n / 3) 2 where
  AtMostCost k C := ∃ I : List (Fin m), I.length ≤ k ∧ impliedByPigeonsB (clauseLineLang (m * n)) I C = true
  lo := n / 3
  hi := 2 * (n / 3)
  lo_to_hi := weakPhpWidth_lo_to_hi m n
  axiom_cost := weakPhpWidth_axiom_cost m n hn3
  infer_subadditive := weakPhpWidth_infer_subadditive m n
  bot_heavy := weakPhpWidth_bot_heavy m n
  small_line_gap := weakPhpWidth_small_line_gap m n hn3

/-- Concrete clause-width lower bound: every single-axiom binary-inference semantic clause refutation of `weakPhpCNF m n` (`3 ≤ n`, `n + 1 ≤ m`) has `maxMeasure > n / 3`. -/
theorem weakPhp_semantic_clause_width_lower_bound (m n : Nat) (hn3 : 3 ≤ n) (hm : n + 1 ≤ m)
    (π : SemanticRefutation (clauseLineLang (m * n)) (weakPhpCNF m n))
    (hfan : π.maxAxiomFanIn ≤ 1) (har : π.maxInferArity ≤ 2) :
    n / 3 < π.maxMeasure :=
  measure_pseudo_reduction_forces_lower_bound (weakPhpWidthPseudoReduction m n hn3 hm) π hfan har

/-- **Concrete `WeakPigeon` and `gridTseitin` Exponential-vs-Polynomial Semantic Separation
(`k12b_semantic_pseudo_reduction_and_separation`, `[propext, Quot.sound]`):**
1. **`WeakPigeon(m, n)` (`n + 1 ≤ m`, `3 ≤ n`)** is unsatisfiable, admits a size-`n` `PseudoReductionOp`
   for every single-axiom `SemanticRefutation` (`n < π.size`) and a width-`n / 3`
   `MeasurePseudoReductionOp` (`n / 3 < π.maxMeasure`) on clauses, while `phpCNF n` requires
   `2 ^ n ≤ t.leaves ≤ t.size` in `TreeResTree`.
2. **`gridTseitinCNF m` (`m ≥ 2`)** embeds every `DAGResProof` into
   `SemanticRefutation (clauseLineLang _)` forcing semantic width `≥ m ^ 3 / 9` and exponential size
   `≥ 2 ^ (m ^ 2 / 4096)`, whereas `ParityExtendedResProof` (`Res(⊕)`) embeds into
   `SemanticRefutation (proofLineLang _)` with polynomial size `≤ 2 * m ^ 4 + 1`. -/
theorem k12b_semantic_pseudo_reduction_and_separation :
    (∀ m n : Nat, n + 1 ≤ m → (weakPhpCNF m n).Unsatisfiable) ∧
    (∀ (m n : Nat) (Lines : SemanticLineLanguage (m * n))
      (π : SemanticRefutation Lines (weakPhpCNF m n)), π.maxAxiomFanIn ≤ 1 → n < π.size) ∧
    (∀ (m n : Nat), 3 ≤ n → n + 1 ≤ m →
      ∀ π : SemanticRefutation (clauseLineLang (m * n)) (weakPhpCNF m n),
        π.maxAxiomFanIn ≤ 1 → π.maxInferArity ≤ 2 → n / 3 < π.maxMeasure) ∧
    (∀ (n : Nat) (t : TreeResTree ((n + 1) * n)), t.isValid (phpCNF n) = true →
      t.rootClause = [] → 2 ^ n ≤ t.leaves ∧ t.leaves ≤ t.size) ∧
    (∀ (m : Nat) (hm : 2 ≤ m) (π : DAGResProof (gridTseitinCNF m hm)),
      m ^ 3 / 9 ≤ π.width ∧ 2 ^ (m ^ 2 / 4096) ≤ (dagResToSemantic π).size) ∧
    (∀ (m : Nat) (hm : 2 ≤ m),
      ∃ π : SemanticRefutation (proofLineLang (grid4Graph m hm).numE) (gridTseitinCNF m hm),
        π.size ≤ 2 * m ^ 4 + 1) := by
  refine ⟨weakPhpCNF_unsat, weakPhp_semantic_size_lower_bound,
    weakPhp_semantic_clause_width_lower_bound, ?_, ?_, ?_⟩
  · intro n t hval hnil
    exact ⟨(php_tree_resolution_exp_lower_bound n t hval hnil).1, TreeResTree.leaves_le_size t⟩
  · intro m hm π
    refine ⟨gridTseitin_dag_width_lower_bound m hm π, ?_⟩
    rw [dagResToSemantic_size π]
    exact gridTseitin_dag_resolution_lower_bound m hm π
  · intro m hm
    obtain ⟨π, hsz⟩ := gridTseitin_parity_refutation_linear m hm
    refine ⟨parityExtToSemantic π, ?_⟩
    rw [parityExtToSemantic_size π]
    exact hsz

end K12b

section K12c

open PNP.OptimalProofSystems
open PNP.SATCertificate
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation

/-! ## Section 3: Bounded-Arithmetic Unprovability of `Frege`/`EF` Lower Bounds → SNARGs (`ePrint 2026/1180`) -/

/-- Abstract tautology generator outputting unsatisfiable formulas `inst n` (`unSatWord = true`). -/
structure TautologyGenerator where
  inst : Nat → TTWord
  inst_unsat : ∀ n : Nat, unSatWord (inst n) = true

/-- Canonical tautology generator from any `DisjointNPVerifierPair`. -/
def disjointPairTautologyGen (P : DisjointNPVerifierPair) : TautologyGenerator where
  inst := fun n => encodeFormula (P.splitCNF n).toCNF.toFormula
  inst_unsat := fun n =>
    (CNF.unsat_iff_unSatWord (P.splitCNF n).toCNF).mp (P.splitCNF_unsat n)

/-- Canonical tautology generator from `WeakPigeon(m + n + 1, n)`. -/
def weakPhpTautologyGen (offset : Nat) : TautologyGenerator where
  inst := fun n => encodeFormula (weakPhpCNF (offset + n + 1) n).toFormula
  inst_unsat := fun n =>
    (CNF.unsat_iff_unSatWord (weakPhpCNF (offset + n + 1) n)).mp
      (weakPhpCNF_unsat (offset + n + 1) n (by omega))

/-- Canonical tautology generator from `gridTseitinCNF (m + 2)`. -/
def gridTseitinTautologyGen : TautologyGenerator where
  inst := fun m => encodeFormula (gridTseitinCNF (m + 2) (by omega)).toFormula
  inst_unsat := fun m => (gridTseitin_unsat (m + 2) (by omega)).2

/-- Choice-free soundness-verified refutation checker (`unSatWord`). -/
structure RefutationVerifier where
  accepts : TTWord → TTWord → Bool
  sound : ∀ x pf : TTWord, accepts x pf = true → unSatWord x = true

/-- Embeds any upstream `CookReckhowSystem` into `RefutationVerifier` (using `ClockedVerifierFor`). -/
def cookReckhowToRefutationVerifier (S : CookReckhowSystem) : RefutationVerifier where
  accepts := S.accepts
  sound := fun _ _ h => S.accepts_sound h

/-- Language of formulas admitting an `S`-refutation of length at most `B x.length`. -/
def BoundedProofLang (S : RefutationVerifier) (B : Nat → Nat) (x : TTWord) : Prop :=
  ∃ pf : TTWord, pf.length ≤ B x.length ∧ S.accepts x pf = true

/-- Abstract formal theory (bounded arithmetic `PV`/`S^1_2`/`IΣ₁`, or `Peano`) equipped with
propositional unsatisfiability and proof-lower-bound claims, staying 100% `[propext, Quot.sound]`. -/
structure BoundedArithmeticTheory where
  Sent : Type
  Provable : Sent → Prop
  Consistent : Prop
  unsatClaim : TTWord → Sent
  noShortProofClaim : RefutationVerifier → TTWord → Nat → Sent
  -- Soundness-transfer closure: if `x = y` is a concrete equality, proving `noShortProof` for `x`
  -- transfers to `y`.
  eq_transfer : ∀ (S : RefutationVerifier) {x y : TTWord} {b : Nat},
    x = y → Provable (noShortProofClaim S x b) → Provable (noShortProofClaim S y b)

/-- **`TheoryCannotCertifyHardTautologies T S G B` (`ePrint 2026/1180`):**
no index `k : Nat` exists where theory `T` simultaneously certifies `G.inst k` is unsatisfiable
AND proves that `S` has no refutation of `G.inst k` of size `≤ B (G.inst k).length`. -/
def TheoryCannotCertifyHardTautologies (T : BoundedArithmeticTheory) (S : RefutationVerifier)
    (G : TautologyGenerator) (B : Nat → Nat) : Prop :=
  ∀ k : Nat, ¬ (T.Provable (T.unsatClaim (G.inst k)) ∧
    T.Provable (T.noShortProofClaim S (G.inst k) (B (G.inst k).length)))

/-- Polynomial-bounds form: `T` cannot certify a hard tautology instance against `S` for ANY
polynomial bound `c * (m + 1) ^ k`. -/
def TheoryCannotCertifySuperPolyHardTautologies (T : BoundedArithmeticTheory)
    (S : RefutationVerifier) (G : TautologyGenerator) : Prop :=
  ∀ c k : Nat, TheoryCannotCertifyHardTautologies T S G (fun m => c * (m + 1) ^ k)

/-- **Succinct Non-Interactive Refutation Argument (`SuccinctRefutationArgument`):**
a candidate verifier `verify x π` checking succinct arguments `|π| ≤ argBound |x|`. -/
structure SuccinctRefutationArgument where
  verify : TTWord → TTWord → Bool
  argBound : Nat → Nat
  unSatSound : ∀ x π : TTWord, verify x π = true → unSatWord x = true

/-- A `T`-provable adversary trying to break argument `V` against `BoundedProofLang S B`:
outputs a concrete pair `(x, π)` accepted by `V` (`V.verify x π = true`) together with a
`T`-proof that `x` is unsatisfiable (`unsatClaim x`) AND has no short `S`-proof
(`noShortProofClaim S x (B x.length)`). -/
structure TProvableRefutationAdversary (T : BoundedArithmeticTheory) (S : RefutationVerifier)
    (B : Nat → Nat) (V : SuccinctRefutationArgument) where
  claimX : TTWord
  claimPi : TTWord
  accepted : V.verify claimX claimPi = true
  t_proves_unsat : T.Provable (T.unsatClaim claimX)
  t_proves_no_short_proof : T.Provable (T.noShortProofClaim S claimX (B claimX.length))

/-- `V` is computationally sound for `(S, B)` against all `T`-provable adversaries if no
`TProvableRefutationAdversary T S B V` exists. -/
def SoundAgainstTProvableAdversaries (T : BoundedArithmeticTheory) (S : RefutationVerifier)
    (B : Nat → Nat) (V : SuccinctRefutationArgument) : Prop :=
  IsEmpty (TProvableRefutationAdversary T S B V)

private theorem parseNatPF_match_eq {G : TautologyGenerator} {x π : TTWord}
    (hl : (match parseNatPF π with | some (k, []) => decide (x = G.inst k) | _ => false) = true) :
    ∃ k : Nat, x = G.inst k := by
  cases hp : parseNatPF π with
  | none => rw [hp] at hl; cases hl
  | some res =>
      rcases res with ⟨k, rest⟩
      cases rest with
      | nil => rw [hp] at hl; exact ⟨k, decide_eq_true_eq.mp hl⟩
      | cons _ _ => rw [hp] at hl; cases hl

/-- Canonical `ePrint 2026/1180` generator-coupled succinct refutation argument `V_G` for
`BoundedProofLang S B`: accepts `O(log k)`-bit proof `encodeNatPF k` on any `G.inst k`,
or any valid size-`≤ B x.length` `S`-refutation. -/
def generatorSuccinctArg (S : RefutationVerifier) (B : Nat → Nat)
    (G : TautologyGenerator) : SuccinctRefutationArgument where
  verify x π :=
    (match parseNatPF π with
     | some (k, []) => decide (x = G.inst k)
     | _ => false) ||
    (decide (π.length ≤ B x.length) && S.accepts x π)
  argBound n := B n + 1
  unSatSound := fun x π h => by
    rcases Bool.or_eq_true_iff.mp h with hl | hr
    · obtain ⟨k, hEq⟩ := parseNatPF_match_eq hl; exact hEq ▸ G.inst_unsat k
    · exact S.sound x π ((Bool.and_eq_true _ _).mp hr).2

/-- Completeness & `O(log k)` succinctness of `generatorSuccinctArg S B G`. -/
theorem generatorSuccinctArg_complete_and_succinct (S : RefutationVerifier) (B : Nat → Nat)
    (G : TautologyGenerator) :
    (∀ x : TTWord, BoundedProofLang S B x →
      ∃ π : TTWord, π.length ≤ B x.length ∧ (generatorSuccinctArg S B G).verify x π = true) ∧
    (∀ k : Nat,
      (generatorSuccinctArg S B G).verify (G.inst k) (encodeNatPF k) = true) := by
  refine ⟨fun x ⟨pf, hlen, hacc⟩ => ⟨pf, hlen, ?_⟩, fun k => ?_⟩
  · unfold generatorSuccinctArg
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right
    exact ⟨hlen, hacc⟩
  · unfold generatorSuccinctArg
    dsimp only
    have hp : parseNatPF (encodeNatPF k) = some (k, []) := by
      simpa only [List.append_nil] using parseNatPF_encodeNatPF k []
    rw [hp]
    simp

/-- **`S`-Soundness Reduction Property:** every `(x, π)` accepted by `V` either admits a short
`S`-proof (`BoundedProofLang S B x`, so `T` cannot consistently refute it when `T` respects `S`),
or lands in `G.inst` (`k : Nat`)! -/
def ShortSProofsReduction (T : BoundedArithmeticTheory) (S : RefutationVerifier)
    (B : Nat → Nat) (G : TautologyGenerator) (V : SuccinctRefutationArgument) : Prop :=
  (∀ x π : TTWord, V.verify x π = true →
    BoundedProofLang S B x ∨ ∃ k : Nat, x = G.inst k) ∧
  (∀ x : TTWord, BoundedProofLang S B x → ¬ T.Provable (T.noShortProofClaim S x (B x.length)))

/-- Whenever `T` respects `S` (cannot falsely prove `noShortProof` for formulas in `BoundedProofLang S B`), `generatorSuccinctArg S B G` satisfies `ShortSProofsReduction`. -/
theorem generatorSuccinctArg_has_reduction (T : BoundedArithmeticTheory) (S : RefutationVerifier)
    (B : Nat → Nat) (G : TautologyGenerator)
    (hSoundT : ∀ x : TTWord, BoundedProofLang S B x →
      ¬ T.Provable (T.noShortProofClaim S x (B x.length))) :
    ShortSProofsReduction T S B G (generatorSuccinctArg S B G) := by
  refine ⟨fun x π h => ?_, hSoundT⟩
  unfold generatorSuccinctArg at h
  rcases Bool.or_eq_true_iff.mp h with hl | hr
  · exact Or.inr (parseNatPF_match_eq hl)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; exact Or.inl ⟨π, hr.1, hr.2⟩

/-- **Forward Barrier Theorem (`unprovability_of_ef_bounds_yields_sound_succinct_argument`,
100% `[propext, Quot.sound]`):**
If `S` (such as `Frege` / `Extended Frege`) reduces `V`'s soundness outside `G` (`ShortSProofsReduction`)
yet theory `T` cannot certify `S`-lower bounds against `G` (`TheoryCannotCertifyHardTautologies`),
then `V` is computationally sound against all `T`-provable adversaries. -/
theorem unprovability_of_ef_bounds_yields_sound_succinct_argument
    (T : BoundedArithmeticTheory) (S : RefutationVerifier) (B : Nat → Nat)
    (G : TautologyGenerator) (V : SuccinctRefutationArgument)
    (hRed : ShortSProofsReduction T S B G V)
    (hUnprov : TheoryCannotCertifyHardTautologies T S G B) :
    SoundAgainstTProvableAdversaries T S B V := by
  refine ⟨fun A => ?_⟩
  rcases hRed.1 A.claimX A.claimPi A.accepted with hShort | ⟨k, hEq⟩
  · exact hRed.2 A.claimX hShort A.t_proves_no_short_proof
  · refine hUnprov k ⟨?_, ?_⟩
    · rw [← hEq]; exact A.t_proves_unsat
    · have htr := T.eq_transfer S hEq A.t_proves_no_short_proof
      simpa [hEq] using htr

/-- **Converse Barrier Theorem (`breaking_succinct_arguments_yields_provable_ef_bounds`,
100% `[propext, Quot.sound]`):**
Breaking `generatorSuccinctArg S B G` against `T`-provable adversaries directly yields a
`T`-provable `S`-lower bound refuting `TheoryCannotCertifyHardTautologies T S G B`. -/
theorem breaking_succinct_arguments_yields_provable_ef_bounds
    (T : BoundedArithmeticTheory) (S : RefutationVerifier) (B : Nat → Nat)
    (G : TautologyGenerator)
    (hSoundT : ∀ x : TTWord, BoundedProofLang S B x →
      ¬ T.Provable (T.noShortProofClaim S x (B x.length)))
    (hBreak : ¬ SoundAgainstTProvableAdversaries T S B (generatorSuccinctArg S B G)) :
    ¬ TheoryCannotCertifyHardTautologies T S G B := by
  intro hUnprov
  exact hBreak (unprovability_of_ef_bounds_yields_sound_succinct_argument
    T S B G (generatorSuccinctArg S B G) (generatorSuccinctArg_has_reduction T S B G hSoundT) hUnprov)

/-- Constructive witnessed break extraction (`0` `Classical.choice`): any
`TProvableRefutationAdversary` breaking `generatorSuccinctArg S B G` explicitly exhibits `k : Nat`
whose `G.inst k` is `T`-certified UNSAT and `T`-certified to lack size-`≤ B` `S`-proofs. -/
theorem breaking_generatorSuccinctArg_extracts_hard_tautology
    (T : BoundedArithmeticTheory) (S : RefutationVerifier) (B : Nat → Nat)
    (G : TautologyGenerator)
    (hSoundT : ∀ x : TTWord, BoundedProofLang S B x →
      ¬ T.Provable (T.noShortProofClaim S x (B x.length)))
    (A : TProvableRefutationAdversary T S B (generatorSuccinctArg S B G)) :
    ∃ k : Nat,
      T.Provable (T.unsatClaim (G.inst k)) ∧
      T.Provable (T.noShortProofClaim S (G.inst k) (B (G.inst k).length)) := by
  have hacc := A.accepted
  unfold generatorSuccinctArg at hacc
  rcases Bool.or_eq_true_iff.mp hacc with hl | hr
  · obtain ⟨k, hk_eq⟩ := parseNatPF_match_eq hl
    exact ⟨k, hk_eq ▸ A.t_proves_unsat, by simpa [hk_eq] using T.eq_transfer S hk_eq A.t_proves_no_short_proof⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    exact absurd A.t_proves_no_short_proof (hSoundT A.claimX ⟨A.claimPi, hr.1, hr.2⟩)

/-- **Exact `ePrint 2026/1180` Biconditional (`succinct_argument_iff_unprovable_ef_bounds`,
100% `[propext, Quot.sound]`):**
Under `S`-soundness of `T`, `T` cannot certify `S`-lower bounds on `G` IF AND ONLY IF
`generatorSuccinctArg S B G` is computationally sound against ALL `T`-provable adversaries! -/
theorem succinct_argument_iff_unprovable_ef_bounds
    (T : BoundedArithmeticTheory) (S : RefutationVerifier) (B : Nat → Nat)
    (G : TautologyGenerator)
    (hSoundT : ∀ x : TTWord, BoundedProofLang S B x →
      ¬ T.Provable (T.noShortProofClaim S x (B x.length))) :
    TheoryCannotCertifyHardTautologies T S G B ↔
      SoundAgainstTProvableAdversaries T S B (generatorSuccinctArg S B G) := by
  constructor
  · intro hUnprov
    exact unprovability_of_ef_bounds_yields_sound_succinct_argument
      T S B G (generatorSuccinctArg S B G) (generatorSuccinctArg_has_reduction T S B G hSoundT) hUnprov
  · intro hSound k ⟨hunsat, hnolb⟩
    let adv : TProvableRefutationAdversary T S B (generatorSuccinctArg S B G) :=
      { claimX := G.inst k
        claimPi := encodeNatPF k
        accepted := (generatorSuccinctArg_complete_and_succinct S B G).2 k
        t_proves_unsat := hunsat
        t_proves_no_short_proof := hnolb }
    exact hSound.false adv

/-- **Interpolation & Hard Disjoint-Pair SNARG Bridge (`[propext, Quot.sound]`):**
combines `prf_or_hard_disjoint_pair_blocks_feasible_interpolation` (`Frege` / `CryptoCommitmentPair` /
`SuperPolyDisjointPairHard`) with the `disjointPairTautologyGen` succinct argument equivalence. -/
theorem k12c_h10c_interpolation_and_snarg_barrier :
    (∀ (S : CNFProofSystem) (C : CryptoCommitmentPair) (cRef kRef : Nat),
      (∀ n : Nat, ∃ π : S.Proof (C.toDisjointPair.splitCNF n).toCNF,
        S.size π ≤ cRef * (n + 1) ^ kRef) →
      ¬ AdmitsPolyFeasibleInterpolation S) ∧
    (∀ (P : DisjointNPVerifierPair) (cRef kRef : Nat),
      SuperPolyDisjointPairHard P →
      (∀ n : Nat, ∃ π : FregeProof (P.splitCNF n).toCNF,
        π.size ≤ cRef * (n + 1) ^ kRef) →
      ¬ AdmitsPolyFeasibleInterpolation fregeSystem) ∧
    (∀ (T : BoundedArithmeticTheory) (S : RefutationVerifier) (B : Nat → Nat)
      (P : DisjointNPVerifierPair),
      (∀ x : TTWord, BoundedProofLang S B x →
        ¬ T.Provable (T.noShortProofClaim S x (B x.length))) →
      (TheoryCannotCertifyHardTautologies T S (disjointPairTautologyGen P) B ↔
        SoundAgainstTProvableAdversaries T S B
          (generatorSuccinctArg S B (disjointPairTautologyGen P)))) := by
  refine ⟨prf_or_hard_disjoint_pair_blocks_feasible_interpolation.1,
    prf_or_hard_disjoint_pair_blocks_feasible_interpolation.2, ?_⟩
  intro T S B P hSoundT
  exact succinct_argument_iff_unprovable_ef_bounds T S B (disjointPairTautologyGen P) hSoundT

end K12c

/-! ### Concrete `Peano` Unprovability Bridges (using upstream `Peano` `Classical.choice`) -/

section PeanoEFBarrier

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.OptimalProofSystems

/-- **Concrete `Peano` Unprovability Bridge:**
Under `Entailment.Consistent Peano`, `switchedUnsatProof` is genuinely sound and complete on
`coSatWord` (`switchedUnsatProof_sound`, `switchedUnsatProof_complete`) and `switchedHardTable` is
genuinely incompressible (`switchedHardTable_genuinely_hard_in_nat`), yet `Peano` cannot certify
`switchedSoundnessSentence` (`consistency_switched_verifier_unprovable_soundness`) nor rule
out `switchedNonCollapsePiSentence` (`pa_cannot_prove_no_contradiction_trigger`). -/
theorem k12c_peano_d1d_d6_concrete_unprovability [Entailment.Consistent Peano] :
    (∀ x pf : TTWord, switchedUnsatProof x pf = true → coSatWord x = true) ∧
    (∀ x : TTWord, coSatWord x = true → ∃ pf : TTWord, switchedUnsatProof x pf = true) ∧
    (Peano ⊬ switchedSoundnessSentence) ∧
    (¬ PeanoSoundCert switchedUnsatPred) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
      ¬ ConstructiveKarpLipton.HasCircuitOfBitSize
        (ConstructiveKarpLipton.evalTable n (switchedHardTable n S)) n S) ∧
    (Peano ⊬ switchedGuardASTSentence) ∧
    (Peano ⊬ switchedGuardBlueprintSentence) ∧
    (Peano ⊬ switchedNonCollapsePiSentence) := by
  have hhard := switchedHardTable_genuinely_hard_in_nat
  have hpa := pa_cannot_prove_no_contradiction_trigger
  refine ⟨switchedUnsatProof_sound, switchedUnsatProof_complete,
    consistency_switched_verifier_unprovable_soundness,
    consistency_switched_verifier_unprovable_soundness,
    hhard.2.2, hpa.2.1, hpa.2.2.1, hpa.2.2.2.1⟩

end PeanoEFBarrier

/-! ## Section 4: Unified Synthesis (`[propext, Quot.sound]` + `Peano` Variant) -/

/-- **Unified Synthesis (`k12_parallel_kt_and_weak_proof_barrier_synthesis`,
100% `[propext, Quot.sound]`):**
Unites:
- **Parallel Kolmogorov complexity (`TR26-176`):** `HasSmallKP` counting / `LargeDensity` (`kp_high_complexity_large_density`),
  exact equivalence (`natural_property_iff_kp_gap_approximator`), `AC^0[3]`/`TC^0_2`/`TC^0_3` gap-`KP`
  impossibility under `TC0PRFEnsemble` (`depth3_tc0_prf_implies_kp_average_case_hard_choice_free`),
  and `parity` / `ip2` `KP` lower bounds;
- **Semantic proof complexity (`TR26-316` & `TR26-319`):** semantic proof soundness (`semanticRefutation_unsat`),
  master size & measure/width lower bounds (`pseudo_reduction_forces_semantic_size_lower_bound`,
  `measure_pseudo_reduction_forces_lower_bound`), and concrete `WeakPigeon` / `phpCNF` / `gridTseitin` vs
  `ParityExtendedRes` (`Res(⊕)`) exponential-vs-polynomial separation (`k12b_semantic_pseudo_reduction_and_separation`);
- **Bounded-arithmetic barrier (`ePrint 2026/1180`):** unprovability of `Frege`/`EF` lower bounds
  iff succinct refutation argument soundness (`unprovability_of_ef_bounds_yields_sound_succinct_argument`,
  `breaking_succinct_arguments_yields_provable_ef_bounds`, `succinct_argument_iff_unprovable_ef_bounds`),
  paired with `DisjointNPVerifierPair` / `CryptoCommitmentPair` interpolation failure (`k12c_h10c_interpolation_and_snarg_barrier`). -/
theorem k12_parallel_kt_and_weak_proof_barrier_synthesis :
    -- `K12a`: Natural Property ↔ Gap-`KP`, Counting, & Choice-Free Depth-3 `TC^0` PRF Hardness
    ((∀ (P : TruthTableProperty) (C : ParallelCircuitClass) (s invDenom : Nat → Nat),
      (LargeDensity P invDenom ∧ UsefulAgainstKPClass P C s) ↔
        OneSidedKPGapApproximator C s invDenom P) ∧
     (∀ (C : ParallelCircuitClass) (s : Nat → Nat) (enum : Nat → List TTWord),
       (∀ n y, HasSmallKPAt C n (s n) y → y ∈ enum n) →
       (∀ n : Nat, (enum n).length ≤ 2 ^ (2 ^ n - 1)) →
         LargeDensity (kpHardFromCover enum) (fun _ => 2) ∧
         UsefulAgainstKPClass (kpHardFromCover enum) C s ∧
         OneSidedKPGapApproximator C s (fun _ => 2) (kpHardFromCover enum)) ∧
     (∀ {A k : Nat} {invDenom : Nat → Nat} (F : TC0PRFEnsemble 3 A k)
       (hWire : ∀ (n : Nat) (s : Fin (F.seedCount n)), tc0WireCount (F.fn n s) ≤ A * (n + 2) ^ k)
       (P : TruthTableProperty) (D : Nat → Nat),
       CircuitConstructiveProperty P D →
       CircuitPRFSecure (tc0PRFToPRFEnsemble F hWire) D invDenom →
       ¬ OneSidedKPGapApproximator depth3TC0Class (depth3CodePolyBound A k) invDenom P)) ∧
    -- `K12b`: Semantic Pseudo-Reductions, `WeakPigeon`, & `Res(⊕)` Separation
    ((∀ {n : Nat} {cnf : PNP.PigeonholeTreeResolution.CNF n}
        {Lines : SemanticLineLanguage n} {cap : Nat},
        PseudoReductionOp cnf Lines cap →
        ∀ (π : SemanticRefutation Lines cnf), π.maxAxiomFanIn ≤ 1 → cap < π.size) ∧
     (∀ {n : Nat} {cnf : PNP.PigeonholeTreeResolution.CNF n}
        {Lines : SemanticLineLanguage n} {cap maxArity : Nat},
        MeasurePseudoReductionOp cnf Lines cap maxArity →
        ∀ (π : SemanticRefutation Lines cnf),
        π.maxAxiomFanIn ≤ 1 → π.maxInferArity ≤ maxArity → cap < π.maxMeasure) ∧
     ((∀ m n : Nat, n + 1 ≤ m → (weakPhpCNF m n).Unsatisfiable) ∧
      (∀ (m n : Nat) (Lines : SemanticLineLanguage (m * n))
        (π : SemanticRefutation Lines (weakPhpCNF m n)), π.maxAxiomFanIn ≤ 1 → n < π.size) ∧
      (∀ (m n : Nat), 3 ≤ n → n + 1 ≤ m →
        ∀ π : SemanticRefutation (clauseLineLang (m * n)) (weakPhpCNF m n),
          π.maxAxiomFanIn ≤ 1 → π.maxInferArity ≤ 2 → n / 3 < π.maxMeasure) ∧
      (∀ (n : Nat) (t : PNP.PigeonholeTreeResolution.TreeResTree ((n + 1) * n)),
        t.isValid (PNP.PigeonholeTreeResolution.phpCNF n) = true →
        t.rootClause = [] → 2 ^ n ≤ t.leaves ∧ t.leaves ≤ t.size) ∧
      (∀ (m : Nat) (hm : 2 ≤ m) (π : PNP.DAGResolutionWidthSize.DAGResProof
          (PNP.DAGResolutionWidthSize.gridTseitinCNF m hm)),
        m ^ 3 / 9 ≤ π.width ∧
        2 ^ (m ^ 2 / 4096) ≤ (dagResToSemantic π).size) ∧
      (∀ (m : Nat) (hm : 2 ≤ m),
        ∃ π : SemanticRefutation (proofLineLang (PNP.DAGResolutionWidthSize.grid4Graph m hm).numE)
            (PNP.DAGResolutionWidthSize.gridTseitinCNF m hm),
          π.size ≤ 2 * m ^ 4 + 1))) ∧
    -- `K12c`: Bounded-Arithmetic Unprovability ↔ SNARGs & `H10c` Interpolation Barrier
    ((∀ (T : BoundedArithmeticTheory) (S : RefutationVerifier)
        (B : Nat → Nat) (G : TautologyGenerator) (V : SuccinctRefutationArgument),
        ShortSProofsReduction T S B G V →
        TheoryCannotCertifyHardTautologies T S G B →
        SoundAgainstTProvableAdversaries T S B V) ∧
     (∀ (T : BoundedArithmeticTheory) (S : RefutationVerifier)
        (B : Nat → Nat) (G : TautologyGenerator),
        (∀ x : TTWord, BoundedProofLang S B x →
          ¬ T.Provable (T.noShortProofClaim S x (B x.length))) →
        (TheoryCannotCertifyHardTautologies T S G B ↔
          SoundAgainstTProvableAdversaries T S B (generatorSuccinctArg S B G))) ∧
     ((∀ (S : PNP.BoundedDepthFregeAndInterpolation.CNFProofSystem)
        (C : PNP.BoundedDepthFregeAndInterpolation.CryptoCommitmentPair) (cRef kRef : Nat),
        (∀ n : Nat, ∃ π : S.Proof (C.toDisjointPair.splitCNF n).toCNF,
          S.size π ≤ cRef * (n + 1) ^ kRef) →
        ¬ PNP.BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation S) ∧
      (∀ (P : PNP.BoundedDepthFregeAndInterpolation.DisjointNPVerifierPair) (cRef kRef : Nat),
        PNP.BoundedDepthFregeAndInterpolation.SuperPolyDisjointPairHard P →
        (∀ n : Nat, ∃ π : PNP.BoundedDepthFregeAndInterpolation.FregeProof (P.splitCNF n).toCNF,
          π.size ≤ cRef * (n + 1) ^ kRef) →
        ¬ PNP.BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation
          PNP.BoundedDepthFregeAndInterpolation.fregeSystem))) := by
  refine ⟨⟨natural_property_iff_kp_gap_approximator,
      kp_high_complexity_large_density,
      fun F hWire P D hCons hSec =>
        depth3_tc0_prf_implies_kp_average_case_hard_choice_free F hWire P D hCons hSec⟩,
    ⟨fun R π hfan => pseudo_reduction_forces_semantic_size_lower_bound R π hfan,
      fun R π hfan har => measure_pseudo_reduction_forces_lower_bound R π hfan har,
      k12b_semantic_pseudo_reduction_and_separation⟩,
    ⟨unprovability_of_ef_bounds_yields_sound_succinct_argument,
      succinct_argument_iff_unprovable_ef_bounds,
      k12c_h10c_interpolation_and_snarg_barrier.1,
      k12c_h10c_interpolation_and_snarg_barrier.2.1⟩⟩

/-- Extended synthesis including upstream `BinaryMachine`-backed `TC0Depth3PRF`,
`TableBitGenerates`, `CookReckhowSystem`, and concrete `Peano` unprovability
(inheriting `Classical.choice` from upstream `NaturalProofsBarrier` / `OptimalProofSystems` / `Peano`). -/
theorem k12_full_literature_synthesis_with_peano
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (P : TruthTableProperty) (C : ParallelCircuitClass) (s invDenom : Nat → Nat),
      (LargeDensity P invDenom ∧ UsefulAgainstKPClass P C s) ↔
        OneSidedKPGapApproximator C s invDenom P) ∧
    (∀ {A k : Nat} {invDenom : Nat → Nat}, TC0Depth3PRF A k invDenom →
      ∀ P : TruthTableProperty, ConstructiveProperty P →
        ¬ OneSidedKPGapApproximator depth3TC0Class (depth3CodePolyBound A k) invDenom P) ∧
    (∀ (p : BinaryMachine.Program) (d T : TTWord) (n t_step : Nat),
      T.length = 2 ^ n → TableBitGenerates p d T n t_step →
        HasSmallKP oracleCircuitClass
          (8 * (1323 * (p.length + d.length + n + t_step + 2) ^ 3) ^ 2) T) ∧
    (∀ (T : BoundedArithmeticTheory) (S : PNP.OptimalProofSystems.CookReckhowSystem)
      (B : Nat → Nat) (G : TautologyGenerator),
      (∀ x : TTWord, BoundedProofLang (cookReckhowToRefutationVerifier S) B x →
        ¬ T.Provable (T.noShortProofClaim (cookReckhowToRefutationVerifier S) x (B x.length))) →
      (TheoryCannotCertifyHardTautologies T (cookReckhowToRefutationVerifier S) G B ↔
        SoundAgainstTProvableAdversaries T (cookReckhowToRefutationVerifier S) B
          (generatorSuccinctArg (cookReckhowToRefutationVerifier S) B G))) ∧
    (∀ x pf : TTWord, PNP.OptimalProofSystems.switchedUnsatProof x pf = true →
      PNP.OptimalProofSystems.coSatWord x = true) ∧
    (FFL.Entailment.Unprovable FFL.FirstOrder.Arithmetic.Peano
      PNP.OptimalProofSystems.switchedSoundnessSentence) ∧
    (FFL.Entailment.Unprovable FFL.FirstOrder.Arithmetic.Peano
      PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence) :=
  ⟨k12_parallel_kt_and_weak_proof_barrier_synthesis.1.1,
   fun F P hCons => (depth3_tc0_prf_implies_kp_average_case_hard F).1 P hCons,
   time_bounded_compressible_implies_hasSmallKP,
   fun T S B G hSoundT =>
     succinct_argument_iff_unprovable_ef_bounds T (cookReckhowToRefutationVerifier S) B G hSoundT,
   k12c_peano_d1d_d6_concrete_unprovability.1,
   k12c_peano_d1d_d6_concrete_unprovability.2.2.1,
   k12c_peano_d1d_d6_concrete_unprovability.2.2.2.2.2.2.2⟩

end PNP.ParallelKtAndWeakProofBarrier
