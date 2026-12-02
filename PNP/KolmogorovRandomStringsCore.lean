/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.UniversalMachineNKt
import PNP.RangeAvoidanceAndNktAsymmetry
import PNP.SATTimeSpaceTradeoff

/-!
# Kolmogorov-Random Strings Core: `K`, `Kt`, `KS`, `KT`, Counting Density, Invariance, and Immunity

This module develops the core Kolmogorov-complexity foundations required for the meta-complexity
oracle-power theorems of Eric Allender, Harry Buhrman, Michal Koucký, Dieter van Melkebeek, and
Detlef Ronneburger, *"Power from Random Strings"*, *SIAM Journal on Computing* **35**(6):1467–1493
(2006), `doi:10.1137/050628994`, directly over the repository's concrete three-symbol
`PNP.BinaryMachine` universal execution model (`PNP.UniversalMachineNKt`) and physical space-bounded
configurations (`PNP.SATTimeSpaceTradeoff`).

## Main Contents

1. **Unbounded Universal Complexity `K_U` and Resource-Bounded Variants `Kt`, `KS`, `KT`
   (Section 1):**
   - Prefix-free time-unbounded Kolmogorov complexity `HasCondKBound` / `HasKBound` over
     `UniversalMachineNKt.UnivProg`, proved single-valued (`univRun_det`), monotone, and strictly
     below Levin complexity `HasBMKtBound` (`hasBMKtBound_imp_hasKBound`).
   - Exact computable decision procedure `decideHasBMKtBound` / `decideInRKt_c` showing that
     `HasBMKtBound` and `InRKt_c` are constructively decidable (`decideHasBMKtBound_iff`,
     `decideInRKt_c_iff`).
   - Bit-indexed space-bounded (`HasBitKSBound`) and time-bounded (`HasBitKTBound`) complexity
     models matching Allender's `KS` and `KT` random-string sets `R_{KS}` and `R_{KT}`, together
     with the hierarchy `R_K ⊆ R_{Kt}` (`inRK_c_imp_inRKt_c`) and `R_K ⊆ R_{K, half}`
     (`inRK_imp_inRK_half`).
2. **Universality Invariance (Section 2):**
   - Exact additive invariance (`plainK_additive_invariance`) between any two `BinaryMachine`
     interpreters linked by a constant simulator prefix, and universal-program invariance
     (`univProg_invariance_of_rawBM`) embedding arbitrary `BinaryMachine.Program` interpreters
     into `HasKBound`.
3. **Unconditional Quantitative Counting & Density Bounds (Section 3):**
   - Finite pigeonhole upper bound (`nodup_hasCondKBound_length_le`): any duplicate-free list of
     words with `HasCondKBound aux x B` has length at most `2 ^ (B + 1) - 1`.
   - Quantitative lower bounds on `R_{K, c}`, `R_K`, `R_{K, half}`, `R_{Kt, c}`, `R_{KS, c}`, and
     `R_{KT, c}`: existence of random strings at every length `n ≥ 1` (`exists_inRK_of_len`,
     `exists_inRKt_of_len`, `exists_inRKS_of_len`), exact cardinality bound
     `2 ^ n - (2 ^ (n - c) - 1)` for `c < n` (`card_inRK_c_ge`), and strict `> 1/2` density for
     `R_{K, 1}` (`inRK_gap1_density_gt_half`), `R_{Kt, 1}` (`inRKt_gap1_density_gt_half`), and
     `R_{KS, 1}` (`inRKS_gap1_density_gt_half`), alongside choice-free bridges to
     `UniversalMachineNKt.exists_bmKt_incompressible_word` and
     `RangeAvoidanceAndNktAsymmetry.nkt_counting_incompressibility`.
4. **Unconditional Immunity, Non-Recursiveness, and Chaitin's Incompleteness Ceiling (Section 4):**
   - Berry-paradox proof that neither `R_{K, c}` (`rk_is_immune`) nor `R_{K, half}`
     (`rk_half_is_immune`) contains any infinite `BinaryMachine`-enumerable subset.
   - Explicit Chaitin incompleteness ceiling (`chaitin_incompleteness_ceiling`): any sound
     `BinaryMachine` certifier of membership in `R_{K, c}` fails beyond a concrete constant length
     bound depending only on `|encodeBM E|` and `c`.

**Scope boundary.** Unbounded `HasKBound` and `InRK_c` are defined over the concrete universal
`UnivProg` / `BinaryMachine` model without time limits; classical decidability is used only to
filter finite lists by undecidable predicates (`InRK_c`), whereas the constructive `bmKt` decider
and finite-list pigeonhole bounds require no `Classical.choice`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KolmogorovRandomStringsCore

open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff)
open PNP.UniversalMachineNKt (Word UnivProg encodeUnivProg decodeUnivProg
  decodeUnivProg_encodeUnivProg encodeUnivProg_length_ge_seven univRun univRun_mono
  runBMOutput runBMOutput_mono encodeBM encodeNatPF encodeNatPF_length encodeNatBits
  encodeNatBits_length bitWidth bitWidth_mono lt_two_pow_bitWidth log2_mono lt_two_pow_log2_succ
  two_pow_log2_le allWordsUpTo allWordsUpTo_length mem_allWordsUpTo_iff
  HasBMKtBound HasCondBMKtBound hasBMKtBound_mono
  firstBMKtIncompressibleWord exists_bmKt_incompressible_word bm_generator_logarithmic_kt_bound)
open PNP.SATTimeSpaceTradeoff (SpaceBounded)
open PNP.ClockedSearch (Executes)

/-! ## Section 1: Universal `K`, `Kt`, `KS`, and `KT` Definitions and Hierarchy -/

/-- Time-unbounded determinism of `univRun`: if the same universal program `p` on auxiliary input
`aux` halts with `x` in `t₁` steps and with `y` in `t₂` steps, then `x = y`. -/
theorem univRun_det {p : UnivProg} {aux x y : Word} {t₁ t₂ : Nat}
    (h₁ : univRun p aux t₁ = some x) (h₂ : univRun p aux t₂ = some y) : x = y := by
  have h1' := univRun_mono (Nat.le_max_left t₁ t₂) h₁
  have h2' := univRun_mono (Nat.le_max_right t₁ t₂) h₂
  exact Option.some.inj (h1'.symm.trans h2')

/-- Conditional time-unbounded universal Kolmogorov complexity `K_U(x | aux) ≤ B`: some
self-delimiting `UnivProg` of bit-length `≤ B` outputs `x` given `aux` in finite time. -/
def HasCondKBound (aux x : Word) (B : Nat) : Prop :=
  ∃ (p : UnivProg) (t : Nat), (encodeUnivProg p).length ≤ B ∧ univRun p aux t = some x

/-- Unconditional time-unbounded universal Kolmogorov complexity `K_U(x) ≤ B`. -/
def HasKBound (x : Word) (B : Nat) : Prop :=
  HasCondKBound [] x B

/-- Monotonicity of `HasCondKBound` in the description-length budget `B`. -/
theorem hasCondKBound_mono {aux x : Word} {B₁ B₂ : Nat} (hle : B₁ ≤ B₂)
    (h : HasCondKBound aux x B₁) : HasCondKBound aux x B₂ := by
  rcases h with ⟨p, t, hc, hr⟩
  exact ⟨p, t, Nat.le_trans hc hle, hr⟩

/-- Monotonicity of `HasKBound` in the description-length budget `B`. -/
theorem hasKBound_mono {x : Word} {B₁ B₂ : Nat} (hle : B₁ ≤ B₂)
    (h : HasKBound x B₁) : HasKBound x B₂ :=
  hasCondKBound_mono hle h

/-- Conditional Levin `bmKt` complexity upper-bounds time-unbounded `K_U` complexity. -/
theorem hasCondBMKtBound_imp_hasCondKBound {aux x : Word} {B : Nat}
    (h : HasCondBMKtBound aux x B) : HasCondKBound aux x B := by
  rcases h with ⟨p, t, hc, hr⟩
  exact ⟨p, t, by omega, hr⟩

/-- Unconditional Levin `bmKt` complexity upper-bounds time-unbounded `K_U` complexity. -/
theorem hasBMKtBound_imp_hasKBound {x : Word} {B : Nat}
    (h : HasBMKtBound x B) : HasKBound x B :=
  hasCondBMKtBound_imp_hasCondKBound h

/-- Embedding a raw `BinaryMachine.Program` run `runBMOutput M d t = some x` into `HasKBound`. -/
theorem rawBM_to_hasKBound {M : BinaryMachine.Program} {d x : Word} {t : Nat}
    (hrun : runBMOutput M d t = some x) :
    HasKBound x ((encodeBM M).length + 2 * bitWidth d.length + d.length + 2) := by
  refine ⟨.raw M d, t, ?_, by simpa [univRun] using hrun⟩
  simp only [encodeUnivProg, List.length_cons, List.length_append, encodeNatPF_length]
  omega

/-- Conditional gap-`c` Kolmogorov-random strings: `K_U(x | aux) ≥ |x| - c`, phrased without
natural-number truncation as `∀ p t, univRun p aux t = some x → |x| ≤ |encodeUnivProg p| + c`. -/
def InCondRK_c (c : Nat) (aux x : Word) : Prop :=
  ∀ (p : UnivProg) (t : Nat), univRun p aux t = some x → x.length ≤ (encodeUnivProg p).length + c

/-- Gap-`c` Kolmogorov-random strings `R_{K, c} = { x : K_U(x) ≥ |x| - c }`. -/
def InRK_c (c : Nat) (x : Word) : Prop :=
  InCondRK_c c [] x

/-- Canonical Kolmogorov-random strings `R_K = { x : K_U(x) ≥ |x| }`. -/
def InRK (x : Word) : Prop :=
  InRK_c 0 x

/-- Linear-slope half-random strings `R_{K, half} = { x : 2 * K_U(x) ≥ |x| }`. -/
def InRK_half (x : Word) : Prop :=
  ∀ (p : UnivProg) (t : Nat), univRun p [] t = some x → x.length ≤ 2 * (encodeUnivProg p).length

/-- Gap-`c` Levin time-bounded random strings `R_{Kt, c} = { x : Kt_U(x) ≥ |x| - c }`. -/
def InRKt_c (c : Nat) (x : Word) : Prop :=
  ∀ (p : UnivProg) (t : Nat), univRun p [] t = some x →
    x.length ≤ (encodeUnivProg p).length + Nat.log2 (t + 1) + c

/-- Canonical Levin time-bounded random strings `R_{Kt} = { x : Kt_U(x) ≥ |x| }`. -/
def InRKt (x : Word) : Prop :=
  InRKt_c 0 x

/-- Linear-slope half-random Levin strings `R_{Kt, half} = { x : 2 * Kt_U(x) ≥ |x| }`. -/
def InRKt_half (x : Word) : Prop :=
  ∀ (p : UnivProg) (t : Nat), univRun p [] t = some x →
    x.length ≤ 2 * ((encodeUnivProg p).length + Nat.log2 (t + 1))

/-- Monotonicity of `InRK_c` in the gap parameter `c`. -/
theorem inRK_c_mono {c₁ c₂ : Nat} {x : Word} (hle : c₁ ≤ c₂) (h : InRK_c c₁ x) :
    InRK_c c₂ x :=
  fun p t hr => Nat.le_trans (h p t hr) (Nat.add_le_add_left hle _)

/-- Monotonicity of `InRKt_c` in the gap parameter `c`. -/
theorem inRKt_c_mono {c₁ c₂ : Nat} {x : Word} (hle : c₁ ≤ c₂) (h : InRKt_c c₁ x) :
    InRKt_c c₂ x :=
  fun p t hr => Nat.le_trans (h p t hr) (Nat.add_le_add_left hle _)

/-- Hierarchy inclusion `R_{K, c} ⊆ R_{Kt, c}`: every `K`-random string is `Kt`-random. -/
theorem inRK_c_imp_inRKt_c {c : Nat} {x : Word} (h : InRK_c c x) : InRKt_c c x := by
  intro p t hr
  have h1 := h p t hr
  omega

/-- Hierarchy inclusion `R_K ⊆ R_{Kt}`. -/
theorem inRK_imp_inRKt {x : Word} (h : InRK x) : InRKt x :=
  inRK_c_imp_inRKt_c h

/-- Hierarchy inclusion `R_K ⊆ R_{K, half}`. -/
theorem inRK_imp_inRK_half {x : Word} (h : InRK x) : InRK_half x := by
  intro p t hr
  have h1 := h p t hr
  omega

/-- Hierarchy inclusion `R_{K, half} ⊆ R_{Kt, half}`. -/
theorem inRK_half_imp_inRKt_half {x : Word} (h : InRK_half x) : InRKt_half x := by
  intro p t hr
  have h1 := h p t hr
  omega

/-- Exact equivalence between `InCondRK_c c aux x` and `¬ HasCondKBound aux x (|x| - c - 1)`
whenever `c < x.length`. -/
theorem inCondRK_c_iff_not_hasCondKBound {c : Nat} {aux x : Word} (hcx : c < x.length) :
    InCondRK_c c aux x ↔ ¬ HasCondKBound aux x (x.length - c - 1) := by
  constructor
  · rintro hrk ⟨p, t, hlen, hrun⟩
    have hge := hrk p t hrun
    omega
  · intro hnot p t hrun
    by_contra hlt
    exact hnot ⟨p, t, by omega, hrun⟩

/-- Exact equivalence between `InRK_c c x` and `¬ HasKBound x (|x| - c - 1)` for `c < x.length`. -/
theorem inRK_c_iff_not_hasKBound {c : Nat} {x : Word} (hcx : c < x.length) :
    InRK_c c x ↔ ¬ HasKBound x (x.length - c - 1) :=
  inCondRK_c_iff_not_hasCondKBound hcx

/-- Exact equivalence between `InRK_half x` and `¬ HasKBound x ((|x| - 1) / 2)` for `1 ≤ x.length`. -/
theorem inRK_half_iff_not_hasKBound {x : Word} (hx : 1 ≤ x.length) :
    InRK_half x ↔ ¬ HasKBound x ((x.length - 1) / 2) := by
  constructor
  · rintro hrk ⟨p, t, hlen, hrun⟩
    have hge := hrk p t hrun
    omega
  · intro hnot p t hrun
    by_contra hlt
    exact hnot ⟨p, t, by omega, hrun⟩

/-- Exact equivalence between `InRKt_c c x` and `¬ HasBMKtBound x (|x| - c - 1)` for `c < x.length`. -/
theorem inRKt_c_iff_not_hasBMKtBound {c : Nat} {x : Word} (hcx : c < x.length) :
    InRKt_c c x ↔ ¬ HasBMKtBound x (x.length - c - 1) := by
  constructor
  · rintro hrkt ⟨p, t, hlen, hrun⟩
    have hge := hrkt p t hrun
    omega
  · intro hnot p t hrun
    by_contra hlt
    exact hnot ⟨p, t, by omega, hrun⟩

/-! ### Exact Computable Decidability of `HasBMKtBound` and `R_{Kt, c}` -/

/-- Exact maximum step count `t` satisfying `Nat.log2 (t + 1) ≤ k`: namely `2 ^ (k + 1) - 2`. -/
def exactMaxTime (k : Nat) : Nat :=
  2 ^ (k + 1) - 2

/-- For every `k : Nat`, `Nat.log2 (exactMaxTime k + 1) ≤ k`. -/
theorem log2_exactMaxTime_succ_le (k : Nat) : Nat.log2 (exactMaxTime k + 1) ≤ k := by
  unfold exactMaxTime
  have hpow : 2 ≤ 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hlt : 2 ^ (k + 1) - 2 + 1 < 2 ^ (k + 1) := by omega
  exact UniversalMachineNKt.log2_le_of_lt_two_pow _ k hlt

/-- Every `t` with `Nat.log2 (t + 1) ≤ k` satisfies `t ≤ exactMaxTime k`. -/
theorem le_exactMaxTime_of_log2_le {k t : Nat} (h : Nat.log2 (t + 1) ≤ k) :
    t ≤ exactMaxTime k := by
  unfold exactMaxTime
  have hlt := lt_two_pow_log2_succ (t + 1)
  have hpow : 2 ^ (Nat.log2 (t + 1) + 1) ≤ 2 ^ (k + 1) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.add_le_add_right h 1)
  omega

/-- Exact finite list of all words with `HasCondBMKtBound aux x B`. -/
def exactBMKtWords (aux : Word) (B : Nat) : List Word :=
  (allWordsUpTo B).filterMap fun u =>
    if u.length < 7 then none
    else match decodeUnivProg u with
    | none => none
    | some p => univRun p aux (exactMaxTime (B - u.length))

/-- Exact constructive characterization: `x ∈ exactBMKtWords aux B ↔ HasCondBMKtBound aux x B`. -/
theorem mem_exactBMKtWords_iff (aux x : Word) (B : Nat) :
    x ∈ exactBMKtWords aux B ↔ HasCondBMKtBound aux x B := by
  constructor
  · intro hmem
    obtain ⟨u, hu_mem, hu_run⟩ := List.mem_filterMap.mp hmem
    have hu_len : u.length ≤ B := (mem_allWordsUpTo_iff B u).mp hu_mem
    split at hu_run
    · cases hu_run
    · cases hdec : decodeUnivProg u with
      | none => rw [hdec] at hu_run; cases hu_run
      | some p =>
          rw [hdec] at hu_run
          have hu_eq : u = encodeUnivProg p :=
            (UniversalMachineNKt.decodeUnivProg_eq_some_iff u p).mp hdec
          refine ⟨p, exactMaxTime (B - u.length), ?_, hu_run⟩
          have hlog := log2_exactMaxTime_succ_le (B - u.length)
          rw [← hu_eq]; omega
  · rintro ⟨p, t, hc, hr⟩
    let u := encodeUnivProg p
    have hu_len : u.length ≤ B := by dsimp only [u]; omega
    have hu_ge7 : 7 ≤ u.length := encodeUnivProg_length_ge_seven p
    have hnot_lt7 : ¬ u.length < 7 := by omega
    have ht_le : t ≤ exactMaxTime (B - u.length) :=
      le_exactMaxTime_of_log2_le (by dsimp only [u]; omega)
    refine List.mem_filterMap.mpr ⟨u, (mem_allWordsUpTo_iff B u).mpr hu_len, ?_⟩
    simp only [hnot_lt7, ↓reduceIte, u, decodeUnivProg_encodeUnivProg]
    exact univRun_mono ht_le hr

/-- Exact choice-free Boolean decider for `HasBMKtBound x B`. -/
def decideHasBMKtBound (x : Word) (B : Nat) : Bool :=
  (exactBMKtWords [] B).contains x

/-- Exact correctness of `decideHasBMKtBound`. -/
theorem decideHasBMKtBound_iff (x : Word) (B : Nat) :
    decideHasBMKtBound x B = true ↔ HasBMKtBound x B := by
  unfold decideHasBMKtBound HasBMKtBound
  rw [List.elem_iff, mem_exactBMKtWords_iff]

/-- Exact choice-free Boolean decider for `InRKt_c c x`. -/
def decideInRKt_c (c : Nat) (x : Word) : Bool :=
  if c < x.length then !(decideHasBMKtBound x (x.length - c - 1)) else true

/-- Exact correctness of `decideInRKt_c`: `R_{Kt, c}` is constructively decidable. -/
theorem decideInRKt_c_iff (c : Nat) (x : Word) :
    decideInRKt_c c x = true ↔ InRKt_c c x := by
  unfold decideInRKt_c
  by_cases hcx : c < x.length
  · simp only [hcx, ↓reduceIte, Bool.not_eq_true']
    rw [inRKt_c_iff_not_hasBMKtBound hcx]
    constructor
    · intro hf hkt; rw [(decideHasBMKtBound_iff x _).mpr hkt] at hf; cases hf
    · intro hnot
      cases hb : decideHasBMKtBound x (x.length - c - 1)
      · rfl
      · exact absurd ((decideHasBMKtBound_iff x _).mp hb) hnot
  · simp only [hcx, ↓reduceIte, true_iff]
    intro p t _
    omega

/-! ### Bit-Indexed Space-Bounded `KS` and Time-Bounded `KT` Complexity (Allender 2001 / ABKMR 2006) -/

/-- Self-delimiting bit-query input encoding `(d, n, i)` for Allender's bit-indexed `KS` / `KT`
measures: `encodeNatPF d.length ++ d ++ encodeNatPF n ++ encodeNatBits (bitWidth n) i`. -/
def bitQueryInput (d : Word) (n i : Nat) : Word :=
  encodeNatPF d.length ++ d ++ encodeNatPF n ++ encodeNatBits (bitWidth n) i

/-- Space-bounded execution predicate: `M` halts on `input` with Boolean output `b` in `t` steps
while keeping every intermediate configuration within `SpaceBounded S`. -/
def BitSpaceEval (M : BinaryMachine.Program) (input : Word) (S : Nat) (b : Bool) : Prop :=
  ∃ (t : Nat) (final : BinaryMachine.Config),
    Executes (BinaryMachine.step M) (BinaryMachine.initial input) t final ∧
    (∀ k ≤ t, ∀ mid : BinaryMachine.Config,
      Executes (BinaryMachine.step M) (BinaryMachine.initial input) k mid →
      SpaceBounded S mid) ∧
    BinaryMachine.haltOutput M final = some b

/-- Determinism of `BitSpaceEval`: a `BinaryMachine.Program` can halt with at most one Boolean bit
on a given `input`. -/
theorem bitSpaceEval_det {M : BinaryMachine.Program} {input : Word} {S₁ S₂ : Nat} {b₁ b₂ : Bool}
    (h₁ : BitSpaceEval M input S₁ b₁) (h₂ : BitSpaceEval M input S₂ b₂) : b₁ = b₂ := by
  rcases h₁ with ⟨t₁, f₁, hex₁, _, hhalt₁⟩
  rcases h₂ with ⟨t₂, f₂, hex₂, _, hhalt₂⟩
  have hstep_none : ∀ c b, BinaryMachine.haltOutput M c = some b → BinaryMachine.step M c = none := by
    intro c b hh
    unfold BinaryMachine.haltOutput at hh
    unfold BinaryMachine.step
    cases hl : BinaryMachine.lookup M c.1 c.2.2.1 with
    | none => rw [hl] at hh; cases hh
    | some ins =>
        rw [hl] at hh
        rcases ins with ⟨ns, op⟩
        cases op with
        | zero => simp [BinaryMachine.action]
        | succ op' => simp at hh
  have heq_t : t₁ = t₂ := by
    rcases Nat.lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · exfalso
      have hsplit : ∀ {k₁ k₂ : Nat} {c₀ c₁ c₂ : BinaryMachine.Config},
          k₁ < k₂ → Executes (BinaryMachine.step M) c₀ k₁ c₁ →
          Executes (BinaryMachine.step M) c₀ k₂ c₂ →
          BinaryMachine.step M c₁ ≠ none := by
        intro k₁
        induction k₁ with
        | zero =>
            intro k₂ c₀ c₁ c₂ hlt' h1 h2
            cases h1
            cases h2 with
            | refl => omega
            | next hs _ => intro hn; rw [hn] at hs; cases hs
        | succ k₁ ih =>
            intro k₂ c₀ c₁ c₂ hlt' h1 h2
            cases h1 with
            | next hs1 h1' =>
                cases h2 with
                | refl => omega
                | next hs2 h2' =>
                    have hmid := Option.some.inj (hs1.symm.trans hs2)
                    subst hmid
                    exact ih (by omega) h1' h2'
      exact hsplit hlt hex₁ hex₂ (hstep_none f₁ b₁ hhalt₁)
    · exact heq
    · exfalso
      have hsplit : ∀ {k₁ k₂ : Nat} {c₀ c₁ c₂ : BinaryMachine.Config},
          k₁ < k₂ → Executes (BinaryMachine.step M) c₀ k₁ c₁ →
          Executes (BinaryMachine.step M) c₀ k₂ c₂ →
          BinaryMachine.step M c₁ ≠ none := by
        intro k₁
        induction k₁ with
        | zero =>
            intro k₂ c₀ c₁ c₂ hlt' h1 h2
            cases h1
            cases h2 with
            | refl => omega
            | next hs _ => intro hn; rw [hn] at hs; cases hs
        | succ k₁ ih =>
            intro k₂ c₀ c₁ c₂ hlt' h1 h2
            cases h1 with
            | next hs1 h1' =>
                cases h2 with
                | refl => omega
                | next hs2 h2' =>
                    have hmid := Option.some.inj (hs1.symm.trans hs2)
                    subst hmid
                    exact ih (by omega) h1' h2'
      exact hsplit hgt hex₂ hex₁ (hstep_none f₂ b₂ hhalt₂)
  subst heq_t
  have hf : f₁ = f₂ := by
    have hdet : ∀ {k : Nat} {c₀ c₁ c₂ : BinaryMachine.Config},
        Executes (BinaryMachine.step M) c₀ k c₁ → Executes (BinaryMachine.step M) c₀ k c₂ →
        c₁ = c₂ := by
      intro k
      induction k with
      | zero => intro c₀ c₁ c₂ h1 h2; cases h1; cases h2; rfl
      | succ k ih =>
          intro c₀ c₁ c₂ h1 h2
          cases h1 with
          | next hs1 h1' =>
              cases h2 with
              | next hs2 h2' =>
                  have hmid := Option.some.inj (hs1.symm.trans hs2)
                  subst hmid
                  exact ih h1' h2'
    exact hdet hex₁ hex₂
  subst hf
  exact Option.some.inj (hhalt₁.symm.trans hhalt₂)

/-- Bit-indexed space-bounded Kolmogorov complexity `KS(x) ≤ B` (Allender–Buhrman–Koucký–van
Melkebeek–Ronneburger 2006): a prefix-free program description `(M, d)` plus space bound `S`
satisfies `|encodeUnivProg (.raw M d)| + S ≤ B` and computes every bit `x[i]` on `bitQueryInput d |x| i`
within `SpaceBounded S`. -/
def HasBitKSBound (x : Word) (B : Nat) : Prop :=
  ∃ (M : BinaryMachine.Program) (d : Word) (S : Nat),
    (encodeUnivProg (.raw M d)).length + S ≤ B ∧
    ∀ (i : Nat) (hi : i < x.length), BitSpaceEval M (bitQueryInput d x.length i) S x[i]

/-- Bit-indexed time-bounded Kolmogorov complexity `KT(x) ≤ B`: a prefix-free program description
`(M, d)` plus per-bit step budget `t` satisfies `|encodeUnivProg (.raw M d)| + t ≤ B` and computes
every bit `x[i]` via `BinaryMachine.evaluate M (bitQueryInput d |x| i) t = some x[i]`. -/
def HasBitKTBound (x : Word) (B : Nat) : Prop :=
  ∃ (M : BinaryMachine.Program) (d : Word) (t : Nat),
    (encodeUnivProg (.raw M d)).length + t ≤ B ∧
    ∀ (i : Nat) (hi : i < x.length),
      BinaryMachine.evaluate M (bitQueryInput d x.length i) t = some x[i]

/-- Gap-`c` space-bounded random strings `R_{KS, c} = { x : KS(x) ≥ |x| - c }`. -/
def InRKS_c (c : Nat) (x : Word) : Prop :=
  ∀ (M : BinaryMachine.Program) (d : Word) (S : Nat),
    (∀ (i : Nat) (hi : i < x.length), BitSpaceEval M (bitQueryInput d x.length i) S x[i]) →
    x.length ≤ (encodeUnivProg (.raw M d)).length + S + c

/-- Canonical space-bounded random strings `R_{KS} = { x : KS(x) ≥ |x| }`. -/
def InRKS (x : Word) : Prop :=
  InRKS_c 0 x

/-- Gap-`c` bit-time-bounded random strings `R_{KT, c} = { x : KT(x) ≥ |x| - c }`. -/
def InRKT_c (c : Nat) (x : Word) : Prop :=
  ∀ (M : BinaryMachine.Program) (d : Word) (t : Nat),
    (∀ (i : Nat) (hi : i < x.length),
      BinaryMachine.evaluate M (bitQueryInput d x.length i) t = some x[i]) →
    x.length ≤ (encodeUnivProg (.raw M d)).length + t + c

/-- Canonical bit-time-bounded random strings `R_{KT} = { x : KT(x) ≥ |x| }`. -/
def InRKT (x : Word) : Prop :=
  InRKT_c 0 x

/-- Exact equivalence `InRKS_c c x ↔ ¬ HasBitKSBound x (|x| - c - 1)` for `c < x.length`. -/
theorem inRKS_c_iff_not_hasBitKSBound {c : Nat} {x : Word} (hcx : c < x.length) :
    InRKS_c c x ↔ ¬ HasBitKSBound x (x.length - c - 1) := by
  constructor
  · rintro hrks ⟨M, d, S, hlen, heval⟩
    have hge := hrks M d S heval
    omega
  · intro hnot M d S heval
    by_contra hlt
    exact hnot ⟨M, d, S, by omega, heval⟩

/-- Exact equivalence `InRKT_c c x ↔ ¬ HasBitKTBound x (|x| - c - 1)` for `c < x.length`. -/
theorem inRKT_c_iff_not_hasBitKTBound {c : Nat} {x : Word} (hcx : c < x.length) :
    InRKT_c c x ↔ ¬ HasBitKTBound x (x.length - c - 1) := by
  constructor
  · rintro hrkt ⟨M, d, t, hlen, heval⟩
    have hge := hrkt M d t heval
    omega
  · intro hnot M d t heval
    by_contra hlt
    exact hnot ⟨M, d, t, by omega, heval⟩

/-! ## Section 2: Universality Invariance -/

/-- Plain (unframed) Kolmogorov complexity `K_U(x) ≤ B` relative to an arbitrary
`BinaryMachine.Program` interpreter `U`. -/
def HasPlainKBound (U : BinaryMachine.Program) (x : Word) (B : Nat) : Prop :=
  ∃ (d : Word) (t : Nat), d.length ≤ B ∧ runBMOutput U d t = some x

/-- **Additive Universality Invariance (`plainK_additive_invariance`):**
If interpreter `U` simulates interpreter `V` via a fixed simulator prefix `e_V`
(`∀ d t x, runBMOutput V d t = some x → ∃ t', runBMOutput U (e_V ++ d) t' = some x`), then
`K_U(x) ≤ K_V(x) + |e_V|` for every word `x`. -/
theorem plainK_additive_invariance (U V : BinaryMachine.Program) (e_V : Word)
    (hsim : ∀ (d x : Word) (t : Nat), runBMOutput V d t = some x →
      ∃ t' : Nat, runBMOutput U (e_V ++ d) t' = some x)
    {x : Word} {B : Nat} (hV : HasPlainKBound V x B) :
    HasPlainKBound U x (B + e_V.length) := by
  rcases hV with ⟨d, t, hd, hrun⟩
  obtain ⟨t', hrun'⟩ := hsim d x t hrun
  refine ⟨e_V ++ d, t', ?_, hrun'⟩
  rw [List.length_append]
  omega

/-- Mutual universality invariance: two mutually simulating interpreters `U` and `V` agree on plain
Kolmogorov complexity up to their additive simulator-prefix constants. -/
theorem plainK_mutual_invariance (U V : BinaryMachine.Program) (e_V e_U : Word)
    (hUV : ∀ (d x : Word) (t : Nat), runBMOutput V d t = some x →
      ∃ t' : Nat, runBMOutput U (e_V ++ d) t' = some x)
    (hVU : ∀ (d x : Word) (t : Nat), runBMOutput U d t = some x →
      ∃ t' : Nat, runBMOutput V (e_U ++ d) t' = some x)
    (x : Word) (B : Nat) :
    (HasPlainKBound V x B → HasPlainKBound U x (B + e_V.length)) ∧
    (HasPlainKBound U x B → HasPlainKBound V x (B + e_U.length)) :=
  ⟨plainK_additive_invariance U V e_V hUV, plainK_additive_invariance V U e_U hVU⟩

/-- Universal-program invariance: every plain `BinaryMachine.Program` description of length `≤ B`
under interpreter `V` embeds into `HasKBound` with overhead `|encodeBM V| + 2 * bitWidth B + 2`. -/
theorem univProg_invariance_of_rawBM (V : BinaryMachine.Program) {x : Word} {B : Nat}
    (hV : HasPlainKBound V x B) :
    HasKBound x (B + (encodeBM V).length + 2 * bitWidth B + 2) := by
  rcases hV with ⟨d, t, hd, hrun⟩
  have hbw : bitWidth d.length ≤ bitWidth B := bitWidth_mono hd
  exact hasKBound_mono (by omega) (rawBM_to_hasKBound hrun)

/-! ## Section 3: Unconditional Quantitative Counting and Density Bounds -/

private theorem list_filter_ne_length_lt {α : Type} [DecidableEq α]
    {ys : List α} {x : α} (hx : x ∈ ys) :
    (ys.filter (fun y => decide (y ≠ x))).length < ys.length := by
  induction ys with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.filter_cons, List.length_cons]
      by_cases hyx : y = x
      · subst hyx
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      · simp only [ne_eq, hyx, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd rfl hyx
        · exact Nat.succ_lt_succ (ih hx')

private theorem nodup_length_le_of_subset {β : Type} [DecidableEq β]
    {xs ys : List β} (hnd : xs.Nodup) (hsub : ∀ z ∈ xs, z ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
      obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
      have ha_mem : a ∈ ys := hsub a List.mem_cons_self
      have hlen := ih has_nd (ys := ys.filter (fun y => decide (y ≠ a))) fun z hz => by
        have hne : z ≠ a := fun h => ha_not (h ▸ hz)
        exact List.mem_filter.mpr ⟨hsub z (List.mem_cons_of_mem a hz), decide_eq_true hne⟩
      have hlt := list_filter_ne_length_lt ha_mem
      rw [List.length_cons]
      omega

/-- Finite-list pigeonhole bound: if `xs` is duplicate-free and `f` maps `xs` injectively into
`ys`, then `xs.length ≤ ys.length`. -/
theorem nodup_length_le_of_inj {α β : Type} [DecidableEq β]
    {xs : List α} {ys : List β} (f : α → β) (hnd : xs.Nodup)
    (hmaps : ∀ a ∈ xs, f a ∈ ys)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    xs.length ≤ ys.length := by
  have hnd_map : (xs.map f).Nodup := by
    induction xs with
    | nil => exact List.nodup_nil
    | cons a as ih =>
        obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih has_nd
          (fun x hx => hmaps x (List.mem_cons_of_mem a hx))
          (fun x hx y hy hxy =>
            hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
        intro hmem
        obtain ⟨b, hb_mem, hfb⟩ := List.mem_map.mp hmem
        have hba := hinj b (List.mem_cons_of_mem a hb_mem) a List.mem_cons_self hfb
        exact ha_not (hba ▸ hb_mem)
  simpa only [List.length_map] using nodup_length_le_of_subset hnd_map (fun z hz => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz; exact hmaps a ha)

/-- **Choice-Free Counting Bound for Witnessed `HasCondKBound` Lists:**
Given explicit witnessing programs `prog : Word → UnivProg` for every `x ∈ L`, any duplicate-free
list `L` has length at most `2 ^ (B + 1) - 1`. -/
theorem nodup_witnessed_kBound_length_le {aux : Word} {B : Nat} {L : List Word}
    (hnd : L.Nodup) (prog : Word → UnivProg)
    (hlen : ∀ x ∈ L, (encodeUnivProg (prog x)).length ≤ B)
    (hrun : ∀ x ∈ L, ∃ t : Nat, univRun (prog x) aux t = some x) :
    L.length ≤ 2 ^ (B + 1) - 1 := by
  have hle := nodup_length_le_of_inj (fun x => encodeUnivProg (prog x)) hnd
    (ys := allWordsUpTo B)
    (fun x hx => (mem_allWordsUpTo_iff B _).mpr (hlen x hx))
    (fun x hx y hy heq => by
      have hp : prog x = prog y := by
        have hdec := congrArg decodeUnivProg heq
        simp only [decodeUnivProg_encodeUnivProg, Option.some.injEq] at hdec
        exact hdec
      obtain ⟨tx, htx⟩ := hrun x hx
      obtain ⟨ty, hty⟩ := hrun y hy
      rw [hp] at htx
      exact univRun_det htx hty)
  rwa [allWordsUpTo_length] at hle

/-- **Unconditional Counting Upper Bound for `HasCondKBound`:**
Every duplicate-free list `L` of words satisfying `HasCondKBound aux x B` has length at most
`2 ^ (B + 1) - 1`. -/
theorem nodup_hasCondKBound_length_le {aux : Word} {B : Nat} {L : List Word}
    (hnd : L.Nodup) (hB : ∀ x ∈ L, HasCondKBound aux x B) :
    L.length ≤ 2 ^ (B + 1) - 1 := by
  classical
  let prog : Word → UnivProg := fun x =>
    if h : HasCondKBound aux x B then Classical.choose h else .raw [] []
  refine nodup_witnessed_kBound_length_le (aux := aux) hnd prog ?_ ?_
  · intro x hx
    have h := hB x hx
    simp only [prog, h, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec h)).1
  · intro x hx
    have h := hB x hx
    simp only [prog, h, ↓reduceDIte]
    exact ⟨Classical.choose (Classical.choose_spec h),
      (Classical.choose_spec (Classical.choose_spec h)).2⟩

private theorem bitSpaceEval_det_eq {M₁ M₂ : BinaryMachine.Program} {q₁ q₂ : Word}
    {S₁ S₂ : Nat} {b₁ b₂ : Bool} (hM : M₁ = M₂) (hq : q₁ = q₂)
    (h₁ : BitSpaceEval M₁ q₁ S₁ b₁) (h₂ : BitSpaceEval M₂ q₂ S₂ b₂) : b₁ = b₂ := by
  subst hM; subst hq; exact bitSpaceEval_det h₁ h₂

private theorem bmEvaluate_det_eq {M₁ M₂ : BinaryMachine.Program} {q₁ q₂ : Word}
    {t₁ t₂ : Nat} {b₁ b₂ : Bool} (hM : M₁ = M₂) (hq : q₁ = q₂)
    (h₁ : BinaryMachine.evaluate M₁ q₁ t₁ = some b₁)
    (h₂ : BinaryMachine.evaluate M₂ q₂ t₂ = some b₂) : b₁ = b₂ := by
  subst hM; subst hq
  obtain ⟨k₁, hk₁, f₁, he₁, ho₁⟩ := (BinaryMachine.evaluate_spec M₁ q₁ t₁ b₁).mp h₁
  obtain ⟨k₂, hk₂, f₂, he₂, ho₂⟩ := (BinaryMachine.evaluate_spec M₁ q₁ t₂ b₂).mp h₂
  have hm1 : BinaryMachine.evaluate M₁ q₁ (max t₁ t₂) = some b₁ :=
    (BinaryMachine.evaluate_spec M₁ q₁ (max t₁ t₂) b₁).mpr
      ⟨k₁, Nat.le_trans hk₁ (Nat.le_max_left _ _), f₁, he₁, ho₁⟩
  have hm2 : BinaryMachine.evaluate M₁ q₁ (max t₁ t₂) = some b₂ :=
    (BinaryMachine.evaluate_spec M₁ q₁ (max t₁ t₂) b₂).mpr
      ⟨k₂, Nat.le_trans hk₂ (Nat.le_max_right _ _), f₂, he₂, ho₂⟩
  exact Option.some.inj (hm1.symm.trans hm2)

/-- **Unconditional Counting Upper Bound for `HasBitKSBound` at Fixed Length `n`:**
Every duplicate-free list `L` of `n`-bit words satisfying `HasBitKSBound x B` has length at most
`2 ^ (B + 1) - 1`. -/
theorem nodup_hasBitKSBound_length_le {n B : Nat} {L : List Word}
    (hnd : L.Nodup) (hlen : ∀ x ∈ L, x.length = n)
    (hB : ∀ x ∈ L, HasBitKSBound x B) :
    L.length ≤ 2 ^ (B + 1) - 1 := by
  classical
  let enc : Word → Word := fun x =>
    if h : HasBitKSBound x B then
      encodeUnivProg (.raw (Classical.choose h) (Classical.choose (Classical.choose_spec h)))
    else []
  have hle := nodup_length_le_of_inj enc hnd (ys := allWordsUpTo B)
    (fun x hx => by
      have h := hB x hx
      simp only [enc, h, ↓reduceDIte]
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
      have hle_b := hspec.1
      exact (mem_allWordsUpTo_iff B _).mpr (by omega))
    (fun x hx y hy heq => by
      have hxB := hB x hx
      have hyB := hB y hy
      simp only [enc, hxB, hyB, ↓reduceDIte] at heq
      have hdec := congrArg decodeUnivProg heq
      simp only [decodeUnivProg_encodeUnivProg, Option.some.injEq] at hdec
      obtain ⟨hM, hd⟩ := UnivProg.raw.inj hdec
      have hxSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hxB))
      have hySpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hyB))
      apply List.ext_getElem (by rw [hlen x hx, hlen y hy])
      intro i hi1 hi2
      exact bitSpaceEval_det_eq hM
        (congrArg₂ (fun d m => bitQueryInput d m i) hd ((hlen x hx).trans (hlen y hy).symm))
        (hxSpec.2 i hi1) (hySpec.2 i hi2))
  rwa [allWordsUpTo_length] at hle

/-- **Unconditional Counting Upper Bound for `HasBitKTBound` at Fixed Length `n`:**
Every duplicate-free list `L` of `n`-bit words satisfying `HasBitKTBound x B` has length at most
`2 ^ (B + 1) - 1`. -/
theorem nodup_hasBitKTBound_length_le {n B : Nat} {L : List Word}
    (hnd : L.Nodup) (hlen : ∀ x ∈ L, x.length = n)
    (hB : ∀ x ∈ L, HasBitKTBound x B) :
    L.length ≤ 2 ^ (B + 1) - 1 := by
  classical
  let enc : Word → Word := fun x =>
    if h : HasBitKTBound x B then
      encodeUnivProg (.raw (Classical.choose h) (Classical.choose (Classical.choose_spec h)))
    else []
  have hle := nodup_length_le_of_inj enc hnd (ys := allWordsUpTo B)
    (fun x hx => by
      have h := hB x hx
      simp only [enc, h, ↓reduceDIte]
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
      have hle_b := hspec.1
      exact (mem_allWordsUpTo_iff B _).mpr (by omega))
    (fun x hx y hy heq => by
      have hxB := hB x hx
      have hyB := hB y hy
      simp only [enc, hxB, hyB, ↓reduceDIte] at heq
      have hdec := congrArg decodeUnivProg heq
      simp only [decodeUnivProg_encodeUnivProg, Option.some.injEq] at hdec
      obtain ⟨hM, hd⟩ := UnivProg.raw.inj hdec
      have hxSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hxB))
      have hySpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hyB))
      apply List.ext_getElem (by rw [hlen x hx, hlen y hy])
      intro i hi1 hi2
      exact bmEvaluate_det_eq hM
        (congrArg₂ (fun d m => bitQueryInput d m i) hd ((hlen x hx).trans (hlen y hy).symm))
        (hxSpec.2 i hi1) (hySpec.2 i hi2))
  rwa [allWordsUpTo_length] at hle

/-- Classical Boolean characteristic predicate for `InRK_c c`. -/
noncomputable def rkGapBool (c : Nat) (x : Word) : Bool := by
  classical exact decide (InRK_c c x)

/-- Classical Boolean characteristic predicate for `InRK`. -/
noncomputable def rkBool (x : Word) : Bool :=
  rkGapBool 0 x

/-- Classical Boolean characteristic predicate for `InRK_half`. -/
noncomputable def rkHalfBool (x : Word) : Bool := by
  classical exact decide (InRK_half x)

/-- Classical Boolean characteristic predicate for `InRKS_c c`. -/
noncomputable def rksGapBool (c : Nat) (x : Word) : Bool := by
  classical exact decide (InRKS_c c x)

/-- Exact specification of `rkGapBool`. -/
theorem rkGapBool_eq_true_iff (c : Nat) (x : Word) :
    rkGapBool c x = true ↔ InRK_c c x := by
  unfold rkGapBool
  simp only [decide_eq_true_eq]

/-- Exact specification of `rkBool`. -/
theorem rkBool_eq_true_iff (x : Word) :
    rkBool x = true ↔ InRK x :=
  rkGapBool_eq_true_iff 0 x

/-- Exact specification of `rkHalfBool`. -/
theorem rkHalfBool_eq_true_iff (x : Word) :
    rkHalfBool x = true ↔ InRK_half x := by
  unfold rkHalfBool
  simp only [decide_eq_true_eq]

/-- Exact specification of `rksGapBool`. -/
theorem rksGapBool_eq_true_iff (c : Nat) (x : Word) :
    rksGapBool c x = true ↔ InRKS_c c x := by
  unfold rksGapBool
  simp only [decide_eq_true_eq]

private theorem list_filter_compl_sum {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.length_cons] <;> omega

/-- **Quantitative Counting Lower Bound for `R_{K, c}` (`card_inRK_c_ge`):**
For every `n` and `c < n`, at least `2 ^ n - (2 ^ (n - c) - 1)` strings of length `n` belong to
`R_{K, c}`. -/
theorem card_inRK_c_ge (n c : Nat) (hcn : c < n) :
    2 ^ n - (2 ^ (n - c) - 1) ≤ ((wordsOfLen n).filter (rkGapBool c)).length := by
  have hsum := list_filter_compl_sum (wordsOfLen n) (rkGapBool c)
  rw [wordsOfLen_length] at hsum
  have hcompl_le : ((wordsOfLen n).filter (fun x => !(rkGapBool c x))).length ≤
      2 ^ (n - c) - 1 := by
    have hnd : ((wordsOfLen n).filter (fun x => !(rkGapBool c x))).Nodup :=
      (wordsOfLen_nodup n).filter _
    have hB : ∀ x ∈ (wordsOfLen n).filter (fun x => !(rkGapBool c x)),
        HasKBound x (n - c - 1) := by
      intro x hx
      obtain ⟨hx_mem, hx_neg⟩ := List.mem_filter.mp hx
      have hx_len : x.length = n := (mem_wordsOfLen_iff n x).mp hx_mem
      have hnot : ¬ InRK_c c x := by
        intro hrk
        have ht := (rkGapBool_eq_true_iff c x).mpr hrk
        rw [ht] at hx_neg; cases hx_neg
      have hiff := inRK_c_iff_not_hasKBound (c := c) (x := x) (by omega)
      rw [hx_len] at hiff
      by_contra hnb
      exact hnot (hiff.mpr hnb)
    have hle := nodup_hasCondKBound_length_le (aux := []) hnd hB
    have hexp : n - c - 1 + 1 = n - c := by omega
    rwa [hexp] at hle
  rw [← hsum]
  exact Nat.sub_le_of_le_add (Nat.add_le_add_left hcompl_le _)

/-- **Unconditional Existence of Kolmogorov-Random Strings at Every Length `n ≥ 1`:**
For every `n ≥ 1`, there exists `x ∈ {0, 1}^n` with `InRK x` (`K_U(x) ≥ n`). -/
theorem exists_inRK_of_len (n : Nat) (hn : 1 ≤ n) :
    ∃ x : Word, x.length = n ∧ InRK x := by
  have hcard := card_inRK_c_ge n 0 (by omega)
  simp only [Nat.sub_zero] at hcard
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hne : ((wordsOfLen n).filter (rkGapBool 0)).length ≠ 0 := by omega
  cases hfilt : (wordsOfLen n).filter (rkGapBool 0) with
  | nil => rw [hfilt] at hne; exact absurd rfl hne
  | cons x xs =>
      have hx_mem : x ∈ (wordsOfLen n).filter (rkGapBool 0) := by rw [hfilt]; exact List.mem_cons_self
      obtain ⟨hx_len_mem, hx_rk⟩ := List.mem_filter.mp hx_mem
      exact ⟨x, (mem_wordsOfLen_iff n x).mp hx_len_mem, (rkGapBool_eq_true_iff 0 x).mp hx_rk⟩

/-- **Strict `> 1/2` Density of `R_{K, 1}` (`inRK_gap1_density_gt_half`):**
For every length `n ≥ 2`, strictly more than half of all `2 ^ n` binary strings lie in `R_{K, 1}`
(`2 ^ (n - 1) + 1 ≤ |R_{K, 1} ∩ {0,1}^n|`). -/
theorem inRK_gap1_density_gt_half (n : Nat) (hn : 2 ≤ n) :
    2 ^ (n - 1) + 1 ≤ ((wordsOfLen n).filter (rkGapBool 1)).length := by
  have hcard := card_inRK_c_ge n 1 (by omega)
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have heq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ, Nat.mul_comm]
  have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  omega

/-- **Quantitative Counting Lower Bound for `R_{K, half}` (`card_inRK_half_ge`):**
For every `n ≥ 1`, at least `2 ^ n - (2 ^ ((n - 1) / 2 + 1) - 1)` strings of length `n` lie in
`R_{K, half}`. -/
theorem card_inRK_half_ge (n : Nat) (hn : 1 ≤ n) :
    2 ^ n - (2 ^ ((n - 1) / 2 + 1) - 1) ≤ ((wordsOfLen n).filter rkHalfBool).length := by
  have hsum := list_filter_compl_sum (wordsOfLen n) rkHalfBool
  rw [wordsOfLen_length] at hsum
  have hcompl_le : ((wordsOfLen n).filter (fun x => !(rkHalfBool x))).length ≤
      2 ^ ((n - 1) / 2 + 1) - 1 := by
    have hnd := (wordsOfLen_nodup n).filter (fun x => !(rkHalfBool x))
    refine nodup_hasCondKBound_length_le (aux := []) hnd ?_
    intro x hx
    obtain ⟨hx_mem, hx_neg⟩ := List.mem_filter.mp hx
    have hx_len : x.length = n := (mem_wordsOfLen_iff n x).mp hx_mem
    have hnot : ¬ InRK_half x := by
      intro hrk
      have ht := (rkHalfBool_eq_true_iff x).mpr hrk
      rw [ht] at hx_neg; cases hx_neg
    have hiff := inRK_half_iff_not_hasKBound (x := x) (by omega)
    rw [hx_len] at hiff
    by_contra hnb
    exact hnot (hiff.mpr hnb)
  rw [← hsum]
  exact Nat.sub_le_of_le_add (Nat.add_le_add_left hcompl_le _)

/-- **Quantitative Counting Lower Bound for `R_{Kt, c}` (`card_inRKt_c_ge`):**
Using the exact constructive decider `decideInRKt_c`, at least `2 ^ n - (2 ^ (n - c) - 1)` strings
of length `n` belong to `R_{Kt, c}` for every `c < n`. -/
theorem card_inRKt_c_ge (n c : Nat) (hcn : c < n) :
    2 ^ n - (2 ^ (n - c) - 1) ≤ ((wordsOfLen n).filter (decideInRKt_c c)).length := by
  have hcard := card_inRK_c_ge n c hcn
  have hle : ((wordsOfLen n).filter (rkGapBool c)).length ≤
      ((wordsOfLen n).filter (decideInRKt_c c)).length := by
    have hmono : ∀ l : List Word,
        (l.filter (rkGapBool c)).length ≤ (l.filter (decideInRKt_c c)).length := by
      intro l
      induction l with
      | nil => exact Nat.le_refl 0
      | cons a as ih =>
          simp only [List.filter_cons]
          cases h1 : rkGapBool c a with
          | false =>
              cases decideInRKt_c c a <;> simp only [Bool.false_eq_true, ↓reduceIte,
                List.length_cons] <;> omega
          | true =>
              have h2 : decideInRKt_c c a = true :=
                (decideInRKt_c_iff c a).mpr (inRK_c_imp_inRKt_c ((rkGapBool_eq_true_iff c a).mp h1))
              simp only [h2, ↓reduceIte, List.length_cons]
              omega
    exact hmono (wordsOfLen n)
  omega

/-- **Unconditional Existence of `R_{Kt}`-Random Strings at Every Length `n ≥ 1`** (choice-free,
via `UniversalMachineNKt.exists_bmKt_incompressible_word`). -/
theorem exists_inRKt_of_len (n : Nat) (hn : 1 ≤ n) :
    ∃ x : Word, x.length = n ∧ InRKt x := by
  obtain ⟨hlen, hnot⟩ := exists_bmKt_incompressible_word hn
  refine ⟨firstBMKtIncompressibleWord n, hlen, ?_⟩
  have hiff := inRKt_c_iff_not_hasBMKtBound (c := 0) (x := firstBMKtIncompressibleWord n) (by omega)
  rw [hlen, Nat.sub_zero] at hiff
  exact hiff.mpr hnot

/-- **Strict `> 1/2` Density of `R_{Kt, 1}` (`inRKt_gap1_density_gt_half`):**
For every `n ≥ 2`, strictly more than `2 ^ (n - 1)` strings of length `n` satisfy `decideInRKt_c 1`. -/
theorem inRKt_gap1_density_gt_half (n : Nat) (hn : 2 ≤ n) :
    2 ^ (n - 1) + 1 ≤ ((wordsOfLen n).filter (decideInRKt_c 1)).length := by
  have hcard := card_inRKt_c_ge n 1 (by omega)
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have heq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ, Nat.mul_comm]
  have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  omega

/-- **Quantitative Counting Lower Bound for `R_{KS, c}` (`card_inRKS_c_ge`):**
For every `n` and `c < n`, at least `2 ^ n - (2 ^ (n - c) - 1)` strings of length `n` belong to
`R_{KS, c}`. -/
theorem card_inRKS_c_ge (n c : Nat) (hcn : c < n) :
    2 ^ n - (2 ^ (n - c) - 1) ≤ ((wordsOfLen n).filter (rksGapBool c)).length := by
  have hsum := list_filter_compl_sum (wordsOfLen n) (rksGapBool c)
  rw [wordsOfLen_length] at hsum
  have hcompl_le : ((wordsOfLen n).filter (fun x => !(rksGapBool c x))).length ≤
      2 ^ (n - c) - 1 := by
    have hnd := (wordsOfLen_nodup n).filter (fun x => !(rksGapBool c x))
    have hlen : ∀ x ∈ (wordsOfLen n).filter (fun x => !(rksGapBool c x)), x.length = n := by
      intro x hx
      exact (mem_wordsOfLen_iff n x).mp (List.mem_filter.mp hx).1
    have hB : ∀ x ∈ (wordsOfLen n).filter (fun x => !(rksGapBool c x)),
        HasBitKSBound x (n - c - 1) := by
      intro x hx
      obtain ⟨hx_mem, hx_neg⟩ := List.mem_filter.mp hx
      have hx_len : x.length = n := (mem_wordsOfLen_iff n x).mp hx_mem
      have hnot : ¬ InRKS_c c x := by
        intro hrks
        have ht := (rksGapBool_eq_true_iff c x).mpr hrks
        rw [ht] at hx_neg; cases hx_neg
      have hiff := inRKS_c_iff_not_hasBitKSBound (c := c) (x := x) (by omega)
      rw [hx_len] at hiff
      by_contra hnb
      exact hnot (hiff.mpr hnb)
    have hle := nodup_hasBitKSBound_length_le hnd hlen hB
    have hexp : n - c - 1 + 1 = n - c := by omega
    rwa [hexp] at hle
  rw [← hsum]
  exact Nat.sub_le_of_le_add (Nat.add_le_add_left hcompl_le _)

/-- **Unconditional Existence of `R_{KS}`-Random Strings at Every Length `n ≥ 1`.** -/
theorem exists_inRKS_of_len (n : Nat) (hn : 1 ≤ n) :
    ∃ x : Word, x.length = n ∧ InRKS x := by
  have hcard := card_inRKS_c_ge n 0 (by omega)
  simp only [Nat.sub_zero] at hcard
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hne : ((wordsOfLen n).filter (rksGapBool 0)).length ≠ 0 := by omega
  cases hfilt : (wordsOfLen n).filter (rksGapBool 0) with
  | nil => rw [hfilt] at hne; exact absurd rfl hne
  | cons x xs =>
      have hx_mem : x ∈ (wordsOfLen n).filter (rksGapBool 0) := by rw [hfilt]; exact List.mem_cons_self
      obtain ⟨hx_len_mem, hx_rks⟩ := List.mem_filter.mp hx_mem
      exact ⟨x, (mem_wordsOfLen_iff n x).mp hx_len_mem, (rksGapBool_eq_true_iff 0 x).mp hx_rks⟩

/-- **Strict `> 1/2` Density of `R_{KS, 1}` (`inRKS_gap1_density_gt_half`).** -/
theorem inRKS_gap1_density_gt_half (n : Nat) (hn : 2 ≤ n) :
    2 ^ (n - 1) + 1 ≤ ((wordsOfLen n).filter (rksGapBool 1)).length := by
  have hcard := card_inRKS_c_ge n 1 (by omega)
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have heq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.pow_succ, Nat.mul_comm]
  have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  omega

/-- Bridge to published `RangeAvoidanceAndNktAsymmetry`: nondeterministic Levin `nKt`
incompressibility coexists with `R_K`, `R_{Kt}`, and `R_{KS}` at every length `n ≥ 2`. -/
theorem meta_complexity_incompressibility_quad_bridge (n : Nat) (hn : 2 ≤ n) :
    (∃ x : Word, x.length = n ∧ InRK x) ∧
    (∃ x : Word, x.length = n ∧ InRKt x) ∧
    (∃ x : Word, x.length = n ∧ InRKS x) ∧
    (∃ x : Word, x.length = n ∧ ¬ RangeAvoidanceAndNktAsymmetry.HasSmallNKt x (n - 2)) :=
  ⟨exists_inRK_of_len n (by omega),
   exists_inRKt_of_len n (by omega),
   exists_inRKS_of_len n (by omega),
   RangeAvoidanceAndNktAsymmetry.nkt_counting_incompressibility [] n (n - 2) (by omega)⟩

/-! ## Section 4: Immunity of `R_K`, Non-Recursiveness, and Chaitin's Incompleteness Ceiling -/

/-- Logarithmic growth dominance: for every additive offset `A`, `2 ^ (A + 8)` strictly exceeds
`A + 3 * bitWidth (2 ^ (A + 8)) + 1` (since `bitWidth (2 ^ m) = m + 1` and `4 * m + 4 < 2 ^ m`
for `m ≥ 8`). -/
theorem pow_two_dominates_linear_bitWidth (A : Nat) :
    let m := A + 8
    A + 3 * bitWidth (2 ^ m) + 1 < 2 ^ m := by
  intro m
  have hbw : bitWidth (2 ^ m) = m + 1 := by
    unfold bitWidth
    rw [UniversalMachineNKt.log2_two_pow]
  rw [hbw]
  have hdom : ∀ k : Nat, 4 * (k + 8) < 2 ^ (k + 8) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
        rw [show k + 1 + 8 = (k + 8) + 1 by omega, Nat.pow_succ]
        omega
  have h1 := hdom A
  dsimp only [m] at h1 ⊢
  omega

private theorem bitWidth_le_self {m : Nat} (hm : 1 ≤ m) : bitWidth m ≤ m := by
  have hlt : m < 2 ^ m := by
    induction m with
    | zero => omega
    | succ k ih =>
        cases k with
        | zero => decide
        | succ j =>
            have h1 := ih (by omega)
            rw [Nat.pow_succ]
            omega
  have hlog : Nat.log2 m ≤ m - 1 := by
    apply UniversalMachineNKt.log2_le_of_lt_two_pow
    have heq : m - 1 + 1 = m := by omega
    rw [heq]
    exact hlt
  unfold bitWidth
  omega

/-- Concrete Berry-paradox threshold `berryThreshold M c` for a `BinaryMachine.Program` `M` and
gap `c`: any `M` emitting a string of length `≥ berryThreshold M c` on its binary input encoding
produces a string outside `R_{K, c}`. -/
def berryThreshold (M : BinaryMachine.Program) (c : Nat) : Nat :=
  2 ^ ((encodeBM M).length + c + 12)

private theorem berry_rk_contradiction (c : Nat) (M : BinaryMachine.Program) {t : Nat} {x : Word}
    (hrun : runBMOutput M (encodeNatBits (bitWidth (berryThreshold M c))
      (berryThreshold M c)) t = some x)
    (hkx : berryThreshold M c ≤ x.length) (hrk : InRK_c c x) : False := by
  let k := berryThreshold M c
  let d := encodeNatBits (bitWidth k) k
  have hd_len : d.length = bitWidth k := encodeNatBits_length (bitWidth k) k
  have hbound : x.length ≤ (encodeUnivProg (.raw M d)).length + c :=
    hrk (.raw M d) t (by simpa [univRun] using hrun)
  have henc_len : (encodeUnivProg (.raw M d)).length =
      (encodeBM M).length + 2 * bitWidth (bitWidth k) + bitWidth k + 2 := by
    simp only [encodeUnivProg, List.length_cons, List.length_append, encodeNatPF_length, hd_len]
    omega
  have hbw_k : bitWidth k = (encodeBM M).length + c + 13 := by
    dsimp only [k, berryThreshold, bitWidth]
    rw [UniversalMachineNKt.log2_two_pow]
  have hbw2 : bitWidth (bitWidth k) ≤ bitWidth k := bitWidth_le_self (by omega)
  have hdom := pow_two_dominates_linear_bitWidth ((encodeBM M).length + c + 4)
  dsimp only at hdom
  have hbw_dom : bitWidth (2 ^ ((encodeBM M).length + c + 12)) = (encodeBM M).length + c + 13 := by
    unfold bitWidth; rw [UniversalMachineNKt.log2_two_pow]
  have hsum : (encodeBM M).length + c + 4 + 8 = (encodeBM M).length + c + 12 := by omega
  rw [hsum, hbw_dom] at hdom
  change 2 ^ ((encodeBM M).length + c + 12) ≤ x.length at hkx
  omega

/-- **Unconditional Immunity of `R_{K, c}` (`rk_is_immune`):**
No `BinaryMachine.Program` `M` can computably enumerate an infinite (unbounded-length) subset of
`R_{K, c}`: specifically, `M` cannot map every binary length target `k` (encoded as
`encodeNatBits (bitWidth k) k`) to a word `x ∈ R_{K, c}` of length `≥ k`. -/
theorem rk_is_immune (c : Nat) (M : BinaryMachine.Program) :
    ¬ (∀ k : Nat, ∃ (t : Nat) (x : Word),
        runBMOutput M (encodeNatBits (bitWidth k) k) t = some x ∧
        k ≤ x.length ∧ InRK_c c x) := by
  intro hall
  obtain ⟨t, x, hrun, hkx, hrk⟩ := hall (berryThreshold M c)
  exact berry_rk_contradiction c M hrun hkx hrk

/-- **Unconditional Immunity of `R_{K, half}` (`rk_half_is_immune`):**
Even the linear-slope random-string set `R_{K, half} = { x : 2 * K_U(x) ≥ |x| }` contains no
infinite `BinaryMachine`-enumerable subset. -/
theorem rk_half_is_immune (M : BinaryMachine.Program) :
    ¬ (∀ k : Nat, ∃ (t : Nat) (x : Word),
        runBMOutput M (encodeNatBits (bitWidth k) k) t = some x ∧
        k ≤ x.length ∧ InRK_half x) := by
  intro hall
  let A := 2 * (encodeBM M).length + 6
  let k := 2 ^ (A + 8)
  obtain ⟨t, x, hrun, hkx, hrk⟩ := hall k
  let d := encodeNatBits (bitWidth k) k
  have hd_len : d.length = bitWidth k := encodeNatBits_length (bitWidth k) k
  have hbound : x.length ≤ 2 * (encodeUnivProg (.raw M d)).length :=
    hrk (.raw M d) t (by simpa [univRun] using hrun)
  have henc_len : (encodeUnivProg (.raw M d)).length =
      (encodeBM M).length + 2 * bitWidth (bitWidth k) + bitWidth k + 2 := by
    simp only [encodeUnivProg, List.length_cons, List.length_append, encodeNatPF_length, hd_len]
    omega
  have hbw_k : bitWidth k = A + 9 := by
    dsimp only [k, bitWidth]
    rw [UniversalMachineNKt.log2_two_pow]
  have hbw2 : bitWidth (bitWidth k) ≤ bitWidth k := bitWidth_le_self (by omega)
  have hdom : ∀ m : Nat, 8 * (m + 8) + 20 < 2 ^ (m + 8) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
        rw [show m + 1 + 8 = (m + 8) + 1 by omega, Nat.pow_succ]
        omega
  have h1 := hdom A
  change 2 ^ (A + 8) ≤ x.length at hkx
  omega

/-- A sound `BinaryMachine` certifier for `R_{K, c}`: whenever `E` halts on binary target `k`,
its output `x` has length `≥ k` and satisfies `InRK_c c x`. -/
structure SoundRKCertifier (c : Nat) where
  prog : BinaryMachine.Program
  sound : ∀ (k t : Nat) (x : Word),
    runBMOutput prog (encodeNatBits (bitWidth k) k) t = some x →
    k ≤ x.length ∧ InRK_c c x

/-- **Chaitin's Incompleteness Ceiling (`chaitin_incompleteness_ceiling`):**
Every sound `BinaryMachine` certifier `E` for `R_{K, c}` fails to halt on `berryThreshold E.prog c`
(even though `> 2 ^ (berryThreshold E.prog c - 1)` strings of that length satisfy `InRK_c c` for
`c ≥ 1`, and at least one satisfies `InRK`). -/
theorem chaitin_incompleteness_ceiling (c : Nat) (E : SoundRKCertifier c) :
    (∀ (t : Nat) (x : Word),
      runBMOutput E.prog (encodeNatBits (bitWidth (berryThreshold E.prog c))
        (berryThreshold E.prog c)) t ≠ some x) ∧
    (∃ x : Word, x.length = berryThreshold E.prog c ∧ InRK_c c x) := by
  constructor
  · intro t x hrun
    have ⟨hkx, hrk⟩ := E.sound (berryThreshold E.prog c) t x hrun
    exact berry_rk_contradiction c E.prog hrun hkx hrk
  · obtain ⟨x, hxlen, hrk⟩ := exists_inRK_of_len (berryThreshold E.prog c) (Nat.one_le_two_pow)
    exact ⟨x, hxlen, inRK_c_mono (Nat.zero_le c) hrk⟩

/-- **Non-Recursiveness of `R_K` (Relative to Any Effective Length-Search Compilation):**
If a language `L` agrees with `InRK_c c` and admits an effective `BinaryMachine` witness finder
returning an element of `{ x ∈ {0, 1}^k | L x = true }` for every `k ≥ 1`, a contradiction ensues. -/
theorem rk_not_effectively_enumerable (c : Nat) (L : Word → Bool)
    (hL : ∀ x : Word, L x = true ↔ InRK_c c x)
    (M : BinaryMachine.Program)
    (hFind : ∀ k : Nat, 1 ≤ k → ∃ (t : Nat) (x : Word),
      runBMOutput M (encodeNatBits (bitWidth k) k) t = some x ∧
      x.length = k ∧ L x = true) : False := by
  have hbt : 1 ≤ berryThreshold M c := Nat.one_le_two_pow
  obtain ⟨t, x, hrun, hxlen, hLx⟩ := hFind (berryThreshold M c) hbt
  exact berry_rk_contradiction c M hrun (by omega) ((hL x).mp hLx)

end PNP.KolmogorovRandomStringsCore
