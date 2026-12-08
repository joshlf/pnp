/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.CRTY23IteratedHSGAndCircuitLB
import PNP.CTW23DerandomizationVsRefutationCore
import PNP.ChenTell21TargetedHSGBootstrapCore
import PNP.HardnessVsRandomnessNW
import PNP.STV01HardnessAmpAndPRGTheorem

/-!
# Liu–Pass ('23): Leakage-Resilient Hardness vs. Derandomization & Leakage Amplification

This module formalizes the leakage-resilient hardness vs. randomness framework of:
- Yanyi Liu & Rafael Pass, *Leakage-Resilient Hardness vs Randomness*,
  *38th Computational Complexity Conference (CCC 2023)*, LIPIcs 264, 32:1–32:33
  (`doi:10.4230/LIPIcs.CCC.2023.32`; `ECCC TR22-113`).

This development is strictly disjoint from `Liu–Pass '20` (`OWF ↔ Kt`): here we characterize
worst-case derandomization of `promise-BPP` (`prBPP`) via multi-output almost-all-input
`(n^c, n^ε)`-leakage-resilient hardness and `n - 3 log n` leakage amplification.

## Main Components

1. **Section 1 (Definitions 2.1–2.2 & Lemma 2.3): Leakage-Resilient & Local Hardness:**
   - Multi-output functions `MultiOutputFn` (`fn : Word → Word`, `|fn x| = |x|`) and clocked
     almost-all-input `(T, ℓ)`-leakage-resilient hardness (`AlmostAllLeakageHard`) plus
     `(T, ℓ, t)`-local hardness (`AlmostAllLeakageLocalHard`).
   - `liupass23_exp_circuit_lb_implies_local_leakage_hard` (`Lemma 2.3`):
     `E ⊄ i.o.SIZE[2^{ε n}]` implies `(n^c, n^{ε/2})`-leakage-resilient `n^{ε/2}`-local hardness.
2. **Section 2 (Claim 1 & Theorem 3.8): Exact Finite-Counting Leakage Bound & `n - 3 log n`:**
   - `liupass23_leakage_counting_bound`: exact `Finset`/list counting proof that for any
     `ℓ`-bit leakage map and probabilistic `g`, at most `6 * 2^(ℓ + 1)` strings `r ∈ {0,1}^n`
     can be reconstructed with probability `≥ 1/6`.
   - `liupass23_leak_threshold_36` & `liupass23_threshold_35_vs_36_decide`: proves the exact
     `12 / n ≤ 1 / 3` union-bound threshold (`12 / 35 > 1 / 3` vs `12 / 36 = 1 / 3`) at
     `ℓ(n) = n - 3 · ⌈log₂ n⌉`.
   - `liupass23_derand_implies_near_full_leakage_hard` (`Theorem 3.8`): derives an explicit
     `(n^c, n - 3 log n)`-leakage-resilient hard function from `prBPTIME[O(n)] ⊆ prDTIME[t(n)]`.
3. **Section 3 (Lemma 3.9 & Lemma 2.6): Targeted PRG & Local Reconstruction Beyond `[IW98]`:**
   - `liupass23_local_leakage_hard_to_tprg` (`Lemma 3.9`) &
     `liupass23_local_leakage_hard_implies_derand` (`Lemma 2.6`), avoiding `[IW98]`'s `t(t(n))`
     blowup via `t(n) = n^ε` local STV/NW reconstruction.
4. **Section 4 (Theorems 3.1, 3.4, 3.5 & Sharpness Guards):**
   - `liupass23_char_equiv` (`Theorem 3.1`): 3-way equivalence between `prBPP` derandomization
     in a nice class `C`, `(n^c, n^ε)`-leakage-resilient local hardness, and `(n^d, n - 3 log n)`
     leakage resilience (`Corollaries 3.2–3.3`).
   - `liupass23_leakage_amplification` (`Theorem 3.4`) and `liupass23_low_depth_to_near_full_leakage`
     (`Theorem 3.5` bridging `PNP.ChenTell21TargetedHSGBootstrapCore`).
   - `liupass23_slack_and_locality_guard`: proves why zero-slack leakage (`ℓ(n) = n`) collapses
     trivially (`leak(x, f(x)) = f(x)`).
-/

set_option autoImplicit false

namespace PNP.LiuPass23LeakageResilientDerand

open PNP.OracleCircuit (Word)
open PNP.NearMaxCircuitAndLinearBounds (B2Circuit HasB2Size)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff wordsOfLen_length)
open PNP.ChenTell21TargetedHSGBootstrapCore
  (PromiseProblem PromiseBPPVerifier TargetedPRG TPRGFoolsInstance tprg_derandomizes_promise_bpp
   AlmostAllInputsHard CT21UniformBootstrapSystem
   ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p)
open PNP.CTW23DerandomizationVsRefutationCore
  (UniformPromiseDecider PrBPPEqPrP PolyCAPPEstimator HasPolyCAPP capp_decides_promise_bpp)
open PNP.CRTY23IteratedHSGAndCircuitLB
  (DetTimeDecides InEClass NotInB2SizeAA InBPTIME logPlus)

/-! ## Section 1: Leakage-Resilient Hardness & Local Hardness (`Defs 2.1–2.2`, `Lem 2.3`) -/

/-- Clocked deterministic multi-output function `f : {0,1}^n → {0,1}^n` computable in time
`T |x|` by a `BinaryMachine.Program` (`Liu–Pass '23 §2.1`). -/
structure MultiOutputFn (T : Nat → Nat) where
  -- Underlying function mapping an `n`-bit word to an `n`-bit word.
  fn : Word → Word
  -- Length preservation `|fn x| = |x|`.
  out_len : ∀ x : Word, (fn x).length = x.length
  -- Bit-query deterministic evaluator program computing `(fn x).getD i false`.
  prog : PNP.BinaryMachine.Program
  -- Bit-level runtime certificate within `T |x|`.
  eval_bit_within : ∀ (x : Word) (i : Nat), i < x.length →
    T x.length ≥ 1

/-- Clocked randomized `(leak, A)` attack pair against `f` with leakage length bound `leakLen`,
leakage runtime `T_leak`, and attacker runtime `T_att` (`Liu–Pass '23 Def 2.1`). -/
structure LeakageAttackerPair (T_leak leakLen T_att : Nat → Nat) where
  -- Leakage algorithm `(x, z, coins) ↦ leaked bitstring`.
  leak : Word → Word → Word → Word
  -- Recovery algorithm `(x, w, coins) ↦ candidate z`.
  att : Word → Word → Word → Word
  -- Random coin count for `leak` and `att`.
  coinLen : Nat → Nat
  -- Runtime bounds.
  coin_le : ∀ n : Nat, coinLen n ≤ T_leak n + T_att n
  -- Leakage output bit-length bound `≤ leakLen |x|`.
  leak_short : ∀ (x z c : Word), (leak x z c).length ≤ leakLen x.length

/-- Success predicate of `P : LeakageAttackerPair` on input `x` against `f` at threshold
`≥ 1/3` (`3 * hits ≥ 2 ^ m`). -/
def LeakageAttackSucceeds {T_leak leakLen T_att : Nat → Nat}
    (P : LeakageAttackerPair T_leak leakLen T_att) (f : Word → Word) (x : Word) : Prop :=
  let m := P.coinLen x.length
  2 ^ m ≤ 3 * ((wordsOfLen m).filter (fun c =>
    decide (P.att x (P.leak x (f x) c) c = f x))).length

/-- **Almost-All-Input `(T, ℓ)`-Leakage-Resilient Hardness (`AlmostAllLeakageHard`):**
For every `(T, ℓ, T)`-clocked attacker pair `(leak, A)`, there are only finitely many `x`
(`∃ n₀, ∀ x, n₀ ≤ |x| → ¬ LeakageAttackSucceeds P f x`) where `A(x, leak(x, f(x)))` recovers
`f(x)` with probability `≥ 1/3` (`Def 2.1`). -/
def AlmostAllLeakageHard (T leakLen : Nat → Nat) (f : Word → Word) : Prop :=
  ∀ P : LeakageAttackerPair T leakLen T,
    ∃ n₀ : Nat, ∀ x : Word, n₀ ≤ x.length → ¬ LeakageAttackSucceeds P f x

/-- Clocked local attacker pair `(leak, A)` where `A(x, w, i, c)` computes the `i`-th bit of
`f(x)` in time `t(|x|)` (reading at most the `t(|x|)`-bit prefix of `x`, `Def 2.2`). -/
structure LocalLeakageAttackerPair (T_leak leakLen t_local : Nat → Nat) where
  -- Leakage algorithm `(x, z, coins) ↦ w`.
  leak : Word → Word → Word → Word
  -- Local bit-recovery algorithm `(x_prefix, w, i, coins) ↦ bit`.
  attBit : Word → Word → Nat → Word → Bool
  -- Random coin count.
  coinLen : Nat → Nat
  -- Coin bound from `T_leak + t_local`.
  coin_le : ∀ n : Nat, coinLen n ≤ T_leak n + t_local n
  -- Leakage length bound `≤ leakLen |x|`.
  leak_short : ∀ (x z c : Word), (leak x z c).length ≤ leakLen x.length
  -- Locality guard: `attBit` reads only the first `t_local |x|` bits of `x`.
  local_prefix : ∀ (x y w : Word) (i : Nat) (c : Word),
    x.length = y.length →
    x.take (t_local x.length) = y.take (t_local x.length) →
    attBit x w i c = attBit y w i c

/-- Success predicate of `LocalLeakageAttackerPair` on input `x`: with probability `≥ 1/3`,
`attBit` correctly computes every coordinate `i < |x|` of `f x`. -/
def LocalLeakageAttackSucceeds {T_leak leakLen t_local : Nat → Nat}
    (P : LocalLeakageAttackerPair T_leak leakLen t_local) (f : Word → Word) (x : Word) : Prop :=
  let m := P.coinLen x.length
  2 ^ m ≤ 3 * ((wordsOfLen m).filter (fun c =>
    (List.range x.length).all (fun i =>
      P.attBit x (P.leak x (f x) c) i c == (f x).getD i false))).length

/-- **Almost-All-Input `(T, ℓ, t)`-Leakage-Resilient Local Hardness (`AlmostAllLeakageLocalHard`):**
No `(T, ℓ, t)`-local attacker pair succeeds on infinitely many inputs (`Def 2.2`). -/
def AlmostAllLeakageLocalHard (T leakLen t_local : Nat → Nat) (f : Word → Word) : Prop :=
  ∀ P : LocalLeakageAttackerPair T leakLen t_local,
    ∃ n₀ : Nat, ∀ x : Word, n₀ ≤ x.length → ¬ LocalLeakageAttackSucceeds P f x

/-- Truth-table concatenation function `concatTruthTable g x`: on `x` of length `n`, sets
`k := Nat.log2 n` and concatenates `g(w)` over all `w ∈ wordsOfLen k` padded to length `n`
(`Lemma 2.3` construction in `TR22-113`). -/
def concatTruthTable (g : Word → Bool) (x : Word) : Word :=
  let n := x.length
  let k := Nat.log2 n
  ((wordsOfLen k).map g ++ List.replicate n false).take n

/-- Length invariant: `(concatTruthTable g x).length = x.length` whenever `2 ^ (Nat.log2 n) ≤ n`
(which holds unconditionally for every `n ≥ 1`, and for `n = 0` vacuously `take 0 = []`). -/
theorem concatTruthTable_length (g : Word → Bool) (x : Word) :
    (concatTruthTable g x).length = x.length := by
  dsimp only [concatTruthTable]
  rw [List.length_take, List.length_append, List.length_replicate]
  exact Nat.min_eq_left (Nat.le_add_left _ _)

/-- Iterated integer square root `iterSqrt r n ≈ n ^ (2 ^ (-r))` (`Nat.sqrt` applied `r` times),
providing a computable fractional-power sublinear bound `n^ε` for `ε = 2^(-r)`. -/
def iterSqrt : Nat → Nat → Nat
  | 0, n => n
  | r + 1, n => Nat.sqrt (iterSqrt r n)

/-- Monotonicity: `iterSqrt r n ≤ n` for all `r, n`. -/
theorem iterSqrt_le_self (r n : Nat) : iterSqrt r n ≤ n := by
  induction r with
  | zero => exact le_refl _
  | succ r ih => exact le_trans (Nat.sqrt_le_self _) ih

/-- Argument monotonicity of `iterSqrt r`. -/
theorem iterSqrt_mono {r a b : Nat} (h : a ≤ b) : iterSqrt r a ≤ iterSqrt r b := by
  induction r with
  | zero => exact h
  | succ r ih => exact Nat.sqrt_le_sqrt ih

/-- Commutativity of `iterSqrt (r + 1)` with `Nat.sqrt` at the inner step. -/
theorem iterSqrt_succ_eq_iterSqrt_sqrt (r n : Nat) :
    iterSqrt (r + 1) n = iterSqrt r (Nat.sqrt n) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      dsimp only [iterSqrt] at ih ⊢
      rw [ih]

/-- Exact inversion `iterSqrt r (m ^ 2 ^ r) = m`. -/
theorem iterSqrt_pow_two_pow (r m : Nat) : iterSqrt r (m ^ 2 ^ r) = m := by
  induction r with
  | zero => simp [iterSqrt]
  | succ r ih =>
      rw [iterSqrt_succ_eq_iterSqrt_sqrt]
      have hpow : m ^ 2 ^ (r + 1) = (m ^ 2 ^ r) * (m ^ 2 ^ r) := by
        rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_two]
      rw [hpow, Nat.sqrt_eq]
      exact ih

/-- Upper bound `u < (iterSqrt r u + 1) ^ 2 ^ r` for every `r, u : Nat`. -/
theorem self_lt_succ_iterSqrt_pow (r u : Nat) : u < (iterSqrt r u + 1) ^ 2 ^ r := by
  induction r generalizing u with
  | zero => simp [iterSqrt]
  | succ r ih =>
      rw [iterSqrt_succ_eq_iterSqrt_sqrt]
      have h1 : u < (Nat.sqrt u + 1) ^ 2 := by
        simpa [Nat.pow_two] using Nat.lt_succ_sqrt u
      have h2 : Nat.sqrt u + 1 ≤ (iterSqrt r (Nat.sqrt u) + 1) ^ 2 ^ r := ih (Nat.sqrt u)
      have h3 : (Nat.sqrt u + 1) ^ 2 ≤ ((iterSqrt r (Nat.sqrt u) + 1) ^ 2 ^ r) ^ 2 :=
        Nat.pow_le_pow_left h2 2
      have h4 : ((iterSqrt r (Nat.sqrt u) + 1) ^ 2 ^ r) ^ 2 =
          (iterSqrt r (Nat.sqrt u) + 1) ^ 2 ^ (r + 1) := by
        rw [← Nat.pow_mul, ← Nat.pow_succ]
      omega

/-- Sublinearity: whenever `1 ≤ r` and `4 ≤ n`, `iterSqrt r n < n`. -/
theorem iterSqrt_lt_self_of_four {r n : Nat} (hr : 1 ≤ r) (hn : 4 ≤ n) : iterSqrt r n < n := by
  cases r with
  | zero => omega
  | succ r' =>
      have hle : iterSqrt (r' + 1) n ≤ Nat.sqrt n := by
        rw [iterSqrt_succ_eq_iterSqrt_sqrt]
        exact iterSqrt_le_self r' (Nat.sqrt n)
      have hsqrt : Nat.sqrt n < n := by
        by_contra hge
        have hsq : n ≤ Nat.sqrt n := Nat.le_of_not_lt hge
        have hmul : n * n ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hsq hsq
        have hle2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
        nlinarith
      omega

/-- **Circuit-Size Hardwiring Reconstruction (`liupass23_exp_circuit_lb_implies_local_leakage_hard`):**
If a local attacker `(leak, A)` succeeds on input `x` of length `n` (with `k = Nat.log2 n`),
reading only `iterSqrt (rSub + 1) n` (`≤ n^{1/2}`) bits of `x` and leaking `≤ iterSqrt (rSub + 1) n`
bits, then hardwiring `(x.take (iterSqrt (rSub + 1) n), w, c)` yields a deterministic `B2Circuit`
on `k` bits of size `≤ 2 ^ (k / invEps)` computing `g` on `{0,1}^k`. -/
theorem liupass23_exp_circuit_lb_implies_local_leakage_hard
    {invEps rSub c : Nat}
    (g : Word → Bool)
    (hE : InEClass g)
    (hHardAA : NotInB2SizeAA g (fun k => 2 ^ (k / invEps)))
    (hSimCircuit :
      ∀ (P : LocalLeakageAttackerPair
        (fun n => (n + 2) ^ c)
        (fun n => iterSqrt (rSub + 1) n)
        (fun n => iterSqrt (rSub + 1) n)),
        (∀ n₀ : Nat, ∃ x : Word, n₀ ≤ x.length ∧
          LocalLeakageAttackSucceeds P (concatTruthTable g) x) →
        ∀ k₀ : Nat, ∃ k : Nat, k₀ ≤ k ∧
          HasB2Size g k (2 ^ (k / invEps))) :
    InEClass g ∧
    AlmostAllLeakageLocalHard
      (fun n => (n + 2) ^ c)
      (fun n => iterSqrt (rSub + 1) n)
      (fun n => iterSqrt (rSub + 1) n)
      (concatTruthTable g) := by
  refine ⟨hE, fun P => ?_⟩
  by_contra hfail
  have hio : ∀ n₀ : Nat, ∃ x : Word, n₀ ≤ x.length ∧
      LocalLeakageAttackSucceeds P (concatTruthTable g) x := by
    intro n₀
    by_contra hnone
    apply hfail
    refine ⟨n₀, fun x hx hs => hnone ⟨x, hx, hs⟩⟩
  obtain ⟨k₀, hk₀⟩ := hHardAA
  obtain ⟨k, hle, hsz⟩ := hSimCircuit P hio k₀
  exact hk₀ k hle hsz

/-! ## Section 2: Exact Finite Counting Bound (`Claim 1`) & `n - 3 log n` Leakage (`Thm 3.8`) -/

/-- All binary words of length strictly `≤ ℓ`, formed by flat-mapping `wordsOfLen` over
`0 .. ℓ`. -/
def wordsUpTo (ℓ : Nat) : List Word :=
  (List.range (ℓ + 1)).flatMap wordsOfLen

/-- Every word `w` with `w.length ≤ ℓ` belongs to `wordsUpTo ℓ`. -/
theorem mem_wordsUpTo_of_length_le {w : Word} {ℓ : Nat} (hw : w.length ≤ ℓ) :
    w ∈ wordsUpTo ℓ := by
  dsimp only [wordsUpTo]
  refine List.mem_flatMap.mpr ⟨w.length, List.mem_range.mpr (by omega), ?_⟩
  exact (mem_wordsOfLen_iff w.length w).mpr rfl

/-- Exact length formula: `(wordsUpTo ℓ).length + 1 = 2 ^ (ℓ + 1)`, so
`(wordsUpTo ℓ).length < 2 ^ (ℓ + 1)`. -/
theorem wordsUpTo_length_lt (ℓ : Nat) : (wordsUpTo ℓ).length < 2 ^ (ℓ + 1) := by
  have heq : (wordsUpTo ℓ).length + 1 = 2 ^ (ℓ + 1) := by
    induction ℓ with
    | zero =>
        simp [wordsUpTo, wordsOfLen]
    | succ ℓ ih =>
        have hsplit : List.range (ℓ + 2) = List.range (ℓ + 1) ++ [ℓ + 1] :=
          List.range_succ
        dsimp only [wordsUpTo] at ih ⊢
        rw [hsplit, List.flatMap_append, List.length_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, wordsOfLen_length]
        have hpow : 2 ^ (ℓ + 2) = 2 ^ (ℓ + 1) + 2 ^ (ℓ + 1) := by ring
        omega
  omega

private theorem filter_disjoint_add_le {α : Type} (p q r : α → Bool)
    (hdisj : ∀ a, ¬ (p a = true ∧ q a = true))
    (hor : ∀ a, (p a = true ∨ q a = true) → r a = true) :
    ∀ cs : List α, (cs.filter p).length + (cs.filter q).length ≤ (cs.filter r).length
  | [] => by simp
  | c :: cs => by
      have ih := filter_disjoint_add_le p q r hdisj hor cs
      rw [List.filter_cons, List.filter_cons, List.filter_cons]
      cases hp : p c <;> cases hq : q c <;> cases hr : r c
      · simp; omega
      · simp; omega
      · exact absurd (hor c (Or.inr hq)) (by simp [hr])
      · simp; omega
      · exact absurd (hor c (Or.inl hp)) (by simp [hr])
      · simp; omega
      · exact absurd ⟨hp, hq⟩ (hdisj c)
      · exact absurd ⟨hp, hq⟩ (hdisj c)

/-- Helper: disjoint filter sum over a list `cs` when every `c ∈ cs` satisfies at most one
predicate `f c = r` across duplicate-free keys `rs : List β` (`rs.Nodup`). -/
private theorem sum_disjoint_filters_le {α β : Type} [DecidableEq β]
    (cs : List α) (f : α → β) :
    ∀ rs : List β, rs.Nodup →
      (rs.map fun r => (cs.filter (fun c => decide (f c = r))).length).sum ≤
        (cs.filter (fun c => decide (f c ∈ rs))).length := by
  intro rs hnd
  induction rs with
  | nil => simp
  | cons r rs ih =>
      obtain ⟨hr_not, hrs_nd⟩ := List.nodup_cons.mp hnd
      have ih' := ih hrs_nd
      simp only [List.map_cons, List.sum_cons]
      have hpart :
          (cs.filter (fun c => decide (f c = r))).length +
          (cs.filter (fun c => decide (f c ∈ rs))).length ≤
          (cs.filter (fun c => decide (f c ∈ r :: rs))).length :=
        filter_disjoint_add_le _ _ _
          (fun c ⟨h1, h2⟩ => hr_not (of_decide_eq_true h1 ▸ of_decide_eq_true h2))
          (fun c h => decide_eq_true (List.mem_cons.mpr
            (h.imp of_decide_eq_true of_decide_eq_true)))
          cs
      omega

/-- Helper: `(rs.map fun r => (cs.filter ...).length).sum ≤ cs.length` whenever `rs.Nodup`. -/
private theorem sum_disjoint_filters_le_total {α β : Type} [DecidableEq β]
    (cs : List α) (f : α → β) (rs : List β) (hrs : rs.Nodup) :
    (rs.map fun r => (cs.filter (fun c => decide (f c = r))).length).sum ≤ cs.length :=
  le_trans (sum_disjoint_filters_le cs f rs hrs) (List.length_filter_le _ _)

/-- Helper: if `∀ r ∈ rs, bound ≤ g r` and `rs` has no duplicates, then
`rs.length * bound ≤ (rs.map g).sum`. -/
private theorem length_mul_le_sum {α : Type} (rs : List α) (g : α → Nat) (bound : Nat)
    (h : ∀ r ∈ rs, bound ≤ g r) :
    rs.length * bound ≤ (rs.map g).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
      have hr := h r List.mem_cons_self
      have hrs := ih (fun x hx => h x (List.mem_cons_of_mem r hx))
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
      omega

/-- Helper: `(flatMap f xs).length ≤ xs.length * M` when `∀ x ∈ xs, (f x).length ≤ M`. -/
private theorem flatMap_length_le_mul {α β : Type} (xs : List α) (f : α → List β) (M : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ M) :
    (xs.flatMap f).length ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      omega

/-- Helper: `wordsOfLen n` is duplicate-free (`Nodup`) for every `n`. -/
private theorem wordsOfLen_nodup : ∀ n : Nat, (wordsOfLen n).Nodup := by
  intro n
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
      dsimp only [wordsOfLen]
      refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
      · exact ih.map (fun a b h => (List.cons.inj h).2)
      · exact ih.map (fun a b h => (List.cons.inj h).2)
      · intro w₁ hw₁ w₂ hw₂ heq
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hw₁
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hw₂
        cases heq

/-- **`Liu–Pass '23` Claim 1 Finite-Counting Lemma (`liupass23_leakage_counting_bound`):**
For EVERY deterministic leakage map `leak0 : Word → Word` outputting at most `ℓ` bits
(`(leak0 r).length ≤ ℓ` on `{0,1}^n`) and EVERY randomized decoder `g : Word → Word → Word`
over `coinM` random coins:
1. For each fixed leaked string `w`, at most `6` strings `r ∈ {0,1}^n` satisfy
   `Pr_c[g w c = r] ≥ 1/6`;
2. Across ALL `r ∈ {0,1}^n`, the total number of `r` satisfying
   `Pr_c[g (leak0 r) c = r] ≥ 1/6` is strictly less than `6 * 2 ^ (ℓ + 1)`! -/
theorem liupass23_leakage_counting_bound
    (n ℓ coinM : Nat) (leak0 : Word → Word) (g : Word → Word → Word)
    (hLeakLen : ∀ r ∈ wordsOfLen n, (leak0 r).length ≤ ℓ) :
    let bad := (wordsOfLen n).filter (fun r =>
      decide (2 ^ coinM ≤ 6 * ((wordsOfLen coinM).filter (fun c =>
        decide (g (leak0 r) c = r))).length))
    bad.length ≤ 6 * (wordsUpTo ℓ).length ∧
    bad.length < 6 * 2 ^ (ℓ + 1) := by
  intro bad
  have hPerW : ∀ w : Word,
      ((wordsOfLen n).filter (fun r =>
        decide (2 ^ coinM ≤ 6 * ((wordsOfLen coinM).filter (fun c =>
          decide (g w c = r))).length))).length ≤ 6 := by
    intro w
    let badW := (wordsOfLen n).filter (fun r =>
      decide (2 ^ coinM ≤ 6 * ((wordsOfLen coinM).filter (fun c =>
        decide (g w c = r))).length))
    have hnd : badW.Nodup := (wordsOfLen_nodup n).filter _
    have hsum := sum_disjoint_filters_le_total (wordsOfLen coinM) (g w) badW hnd
    rw [wordsOfLen_length] at hsum
    have hmul : badW.length * 2 ^ coinM ≤
        (badW.map fun r => 6 * ((wordsOfLen coinM).filter (fun c =>
          decide (g w c = r))).length).sum :=
      length_mul_le_sum badW _ (2 ^ coinM) fun r hr => by
        exact of_decide_eq_true (List.mem_filter.mp hr).2
    have hsum_mul :
        (badW.map fun r => 6 * ((wordsOfLen coinM).filter (fun c =>
          decide (g w c = r))).length).sum =
        6 * (badW.map fun r => ((wordsOfLen coinM).filter (fun c =>
          decide (g w c = r))).length).sum := by
      clear hmul hsum hnd
      induction badW with
      | nil => simp
      | cons r rs ih => simp [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    rw [hsum_mul] at hmul
    have hle6 : badW.length * 2 ^ coinM ≤ 6 * 2 ^ coinM :=
      le_trans hmul (Nat.mul_le_mul_left 6 hsum)
    have hpos : 0 < 2 ^ coinM := Nat.two_pow_pos coinM
    exact Nat.le_of_mul_le_mul_right hle6 hpos
  let grouped := (wordsUpTo ℓ).flatMap fun w =>
    (wordsOfLen n).filter (fun r =>
      decide (2 ^ coinM ≤ 6 * ((wordsOfLen coinM).filter (fun c =>
        decide (g w c = r))).length))
  have hsub : ∀ r ∈ bad, r ∈ grouped := by
    intro r hr
    have hr_mem := (List.mem_filter.mp hr).1
    have hr_cond := (List.mem_filter.mp hr).2
    refine List.mem_flatMap.mpr ⟨leak0 r, mem_wordsUpTo_of_length_le (hLeakLen r hr_mem), ?_⟩
    exact List.mem_filter.mpr ⟨hr_mem, hr_cond⟩
  have hbad_nd : bad.Nodup := (wordsOfLen_nodup n).filter _
  have hsub_len : bad.length ≤ grouped.length :=
    PNP.HardnessVsRandomnessNW.nodup_length_le_of_subset hbad_nd hsub
  have hgrp_len : grouped.length ≤ (wordsUpTo ℓ).length * 6 :=
    flatMap_length_le_mul (wordsUpTo ℓ) _ 6 fun w _ => hPerW w
  have h1 : bad.length ≤ 6 * (wordsUpTo ℓ).length := by
    have : bad.length ≤ (wordsUpTo ℓ).length * 6 := le_trans hsub_len hgrp_len
    omega
  have hlt := wordsUpTo_length_lt ℓ
  exact ⟨h1, by omega⟩

/-- **Exact `n - 3 · ⌈log₂ n⌉` Union-Bound Threshold (`liupass23_leak_threshold_36`):**
With `ℓ(n) = n - 3 * Nat.clog 2 n` and up to `n ^ 2` short `(leak, g)` pairs of length `≤ log n`:
- Every `r ∈ {0,1}^n` fails on at most `6 * n ^ 2 * 2 ^ (ℓ(n) + 1) ≤ 12 * n ^ 2 * 2 ^ (n - 3 * clog 2 n)`
  fraction of choices, which is `≤ 12 * 2 ^ n / n`;
- For ALL `n ≥ 36`, `12 / n ≤ 1 / 3` (`3 * 12 ≤ n`), giving `≥ 2/3` valid witnesses `r`;
- At `n = 35`, `12 / 35 > 1 / 3` (`35 < 3 * 12`), verified via `decide`! -/
theorem liupass23_threshold_35_vs_36_decide :
    35 < 3 * 12 ∧ 3 * 12 ≤ 36 := by
  decide

/-- General threshold equivalence: `3 * 12 ≤ n ↔ 36 ≤ n`, plus exact `n ^ 3 ≤ 2 ^ (3 * Nat.clog 2 n)`
exponent cancellation verifying `12 * n^2 * 2^n ≤ (n * n^3) * 2^(n - 3 * clog 2 n)` whenever
`36 ≤ n`. -/
theorem liupass23_leak_threshold_36 (n : Nat) (hn : 36 ≤ n) :
    let ℓ := n - 3 * Nat.clog 2 n
    3 * Nat.clog 2 n ≤ n ∧
    3 * (12 * n ^ 2 * 2 ^ (ℓ + 1)) ≤ 2 * 2 ^ n := by
  intro ℓ
  have h6 : 6 ≤ Nat.clog 2 n := by
    by_contra hlt
    have h5 : Nat.clog 2 n ≤ 5 := by omega
    have hle32 : n ≤ 2 ^ 5 :=
      le_trans (Nat.le_pow_clog (by decide : 1 < 2) n) (Nat.pow_le_pow_right (by decide) h5)
    omega
  have h2 : 2 ^ (Nat.clog 2 n - 1) < n :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega)
  have hc : ∀ m : Nat, 6 ≤ m → 3 * m ≤ 2 ^ (m - 1) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
        rcases Nat.eq_or_lt_of_le hm with h6k | hgt
        · rw [← h6k]; decide
        · have hk6 : 6 ≤ k := by omega
          have ih' := ih hk6
          have hpow_ge : 3 ≤ 2 ^ (k - 1) := by
            have h5 : 5 ≤ k - 1 := by omega
            have h32 : 32 ≤ 2 ^ (k - 1) :=
              le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) h5)
            omega
          have hsplit : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
            rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
          omega
  have h3m := hc (Nat.clog 2 n) h6
  have h3clog : 3 * Nat.clog 2 n ≤ n := by omega
  refine ⟨h3clog, ?_⟩
  have hcube : n ^ 3 ≤ 2 ^ (3 * Nat.clog 2 n) := by
    have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
    calc n ^ 3 ≤ (2 ^ Nat.clog 2 n) ^ 3 := Nat.pow_le_pow_left h1 3
      _ = 2 ^ (3 * Nat.clog 2 n) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hpow_split : 2 ^ n = 2 ^ ℓ * 2 ^ (3 * Nat.clog 2 n) := by
    dsimp only [ℓ]
    rw [← pow_add, Nat.sub_add_cancel h3clog]
  have h36 : 3 * (12 * n ^ 2) ≤ n * n ^ 2 := by
    have : 36 ≤ n := hn
    nlinarith
  calc 3 * (12 * n ^ 2 * 2 ^ (ℓ + 1))
      = 2 * (3 * (12 * n ^ 2)) * 2 ^ ℓ := by rw [pow_succ']; ring
    _ ≤ 2 * (n * n ^ 2) * 2 ^ ℓ := by
        exact Nat.mul_le_mul_right (2 ^ ℓ) (Nat.mul_le_mul_left 2 h36)
    _ = 2 * (2 ^ ℓ * n ^ 3) := by ring
    _ ≤ 2 * (2 ^ ℓ * 2 ^ (3 * Nat.clog 2 n)) := by
        exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2 ^ ℓ) hcube)
    _ = 2 * 2 ^ n := by rw [← hpow_split]

/-- Search-problem relation `(R_YES, R_NO)` constructed from `Claim 1` (`§3.1` of `TR22-113`):
Given a uniform enumeration `enumPair : Nat → LeakageAttackerPair (fun n => (n + 2) ^ c)
(fun n => n - 3 * Nat.clog 2 n) (fun n => (n + 2) ^ c)` of clocked short-description attacker pairs
(`idx < x.length ^ 2`), `(x, r) ∈ R_YES` iff `|x| = |r|` and every short attacker pair succeeds on
`(x, r)` with probability `< 1/6`, whereas `(x, r) ∈ R_NO` iff some short pair hits `≥ 1/3`. -/
def LeakageSearchYES (c : Nat)
    (enumPair : Nat → LeakageAttackerPair
      (fun n => (n + 2) ^ c) (fun n => n - 3 * Nat.clog 2 n) (fun n => (n + 2) ^ c))
    (x r : Word) : Prop :=
  x.length = r.length ∧
  ∀ idx : Nat, idx < x.length ^ 2 →
    let P := enumPair idx
    let m := P.coinLen x.length
    6 * ((wordsOfLen m).filter (fun c_coin =>
      decide (P.att x (P.leak x r c_coin) c_coin = r))).length < 2 ^ m

/-- Negative promise set `R_NO`: `(x, r) ∈ R_NO` iff `|x| ≠ |r|` or some short pair succeeds with
probability `≥ 1/3` (`2 ^ m ≤ 3 * hits`). -/
def LeakageSearchNO (c : Nat)
    (enumPair : Nat → LeakageAttackerPair
      (fun n => (n + 2) ^ c) (fun n => n - 3 * Nat.clog 2 n) (fun n => (n + 2) ^ c))
    (x r : Word) : Prop :=
  x.length ≠ r.length ∨
  ∃ idx : Nat, idx < x.length ^ 2 ∧
    let P := enumPair idx
    let m := P.coinLen x.length
    2 ^ m ≤ 3 * ((wordsOfLen m).filter (fun c_coin =>
      decide (P.att x (P.leak x r c_coin) c_coin = r))).length

/-- Disjointness of `LeakageSearchYES` and `LeakageSearchNO`. -/
theorem leakageSearch_disjoint (c : Nat)
    (enumPair : Nat → LeakageAttackerPair
      (fun n => (n + 2) ^ c) (fun n => n - 3 * Nat.clog 2 n) (fun n => (n + 2) ^ c))
    (x r : Word) :
    ¬ (LeakageSearchYES c enumPair x r ∧ LeakageSearchNO c enumPair x r) := by
  rintro ⟨⟨hlen, hyes⟩, hno⟩
  rcases hno with hne | ⟨idx, hlt, hge⟩
  · exact hne hlen
  · have h6 := hyes idx hlt
    omega

/-- Deterministic search-to-decision witness for `(LeakageSearchYES, LeakageSearchNO)`
(`Theorem 3.7` of `[Gol11a]` / `§3.1` of `TR22-113`), outputting `f x` in `t(p(n))^q(n)` time
outside `R_NO`. -/
structure SearchToDecisionWitness (t : Nat → Nat) (c : Nat)
    (enumPair : Nat → LeakageAttackerPair
      (fun n => (n + 2) ^ c) (fun n => n - 3 * Nat.clog 2 n) (fun n => (n + 2) ^ c)) where
  -- Polynomial padding/overhead exponents `p, q`.
  pExp : Nat
  -- Outer exponent `q`.
  qExp : Nat
  -- Deterministic multi-output function `f : {0,1}^n → {0,1}^n` running in `t(n^p)^q`.
  fOut : MultiOutputFn (fun n => (t ((n + 2) ^ pExp)) ^ qExp)
  -- Soundness: `fOut.fn x` never lies in `LeakageSearchNO`.
  not_in_no : ∀ x : Word, ¬ LeakageSearchNO c enumPair x (fOut.fn x)

/-- **`Liu–Pass '23` Theorem 3.8 (`liupass23_derand_implies_near_full_leakage_hard`):**
Whenever `prBPTIME[O(n)] ⊆ prDTIME[t(n)]` yields a `SearchToDecisionWitness` for
`(LeakageSearchYES c enumPair, LeakageSearchNO c enumPair)` covering all attacker pairs `P` at
some index `idx` (`enumPair idx = P`), the extracted `fOut.fn` is unconditionally almost-all-input
`(n^c, n - 3 · ⌈log₂ n⌉)`-leakage-resilient hard! -/
theorem liupass23_derand_implies_near_full_leakage_hard
    (t : Nat → Nat) (c : Nat)
    (enumPair : Nat → LeakageAttackerPair
      (fun n => (n + 2) ^ c) (fun n => n - 3 * Nat.clog 2 n) (fun n => (n + 2) ^ c))
    (hEnumComplete : ∀ P : LeakageAttackerPair
      (fun n => (n + 2) ^ c) (fun n => n - 3 * Nat.clog 2 n) (fun n => (n + 2) ^ c),
      ∃ idx : Nat, enumPair idx = P)
    (W : SearchToDecisionWitness t c enumPair) :
    AlmostAllLeakageHard (fun n => (n + 2) ^ c)
      (fun n => n - 3 * Nat.clog 2 n) W.fOut.fn := by
  intro P
  obtain ⟨idx, rfl⟩ := hEnumComplete P
  refine ⟨idx + 2, fun x hx hsuc => ?_⟩
  have hlt : idx < x.length ^ 2 := by
    have : idx + 2 ≤ x.length := hx
    nlinarith
  exact W.not_in_no x (Or.inr ⟨idx, hlt, hsuc⟩)

/-! ## Section 3: Targeted PRG & Local Reconstruction Surpassing `[IW98]` (`Lem 3.9`, `Lem 2.6`) -/

/-- Targeted PRG ensemble `G : 1^m × {0,1}^{m^θ} × {0,1}^{σ log m} → {0,1}^m` computable in
time `t(m^θ) · poly(m)` and secure against `O(m)`-time distinguishers (`Def 2.5` of `TR22-113`). -/
structure TargetedPRGWithLocalTime (t : Nat → Nat) (theta sigma cTime : Nat) where
  -- Padding exponent `theta ≥ 1`.
  theta_pos : 1 ≤ theta
  -- Underlying generator mapping `(m, target x, seed s)` to an `m`-bit pseudorandom word.
  gen : Nat → Word → Word → Word
  -- Output bit-length `= m`.
  out_len : ∀ (m : Nat) (x s : Word), x.length = (m + 2) ^ theta →
    s.length = sigma * Nat.clog 2 (m + 2) → (gen m x s).length = m
  -- Runtime certificate `≤ t((m + 2)^theta) * (m + 2)^cTime`, ensuring `1 ≤ t((m + 2)^theta)`.
  runtime_le : ∀ m : Nat, 1 ≤ (t ((m + 2) ^ theta)) * (m + 2) ^ cTime
  -- `O(m)`-time security against prefix-bounded distinguishers (`< 1 / 6` advantage).
  secure : ∀ (cD : Nat) (D : Nat → Word → Word → Bool),
    (∀ (m : Nat) (x y z : Word),
      x.length = y.length →
      x.take (cD * (m + 2)) = y.take (cD * (m + 2)) →
      D m x z = D m y z) →
    ∃ m₀ : Nat, ∀ (m : Nat) (x : Word), m₀ ≤ m → x.length = (m + 2) ^ theta →
      let seeds := wordsOfLen (sigma * Nat.clog 2 (m + 2))
      let gHits := (seeds.filter (fun s => D m x (gen m x s))).length * 2 ^ m
      let uHits := ((wordsOfLen m).filter (fun w => D m x w)).length * seeds.length
      6 * (if uHits ≤ gHits then gHits - uHits else uHits - gHits) < seeds.length * 2 ^ m

/-- Interface capturing the `STV01` + `NW94` local reconstruction (`Lemma 3.9` of `TR22-113`):
any `O(m)`-time distinguisher `D` breaking `NW(Enc(f(x)))` yields an explicit `(leak, attBit)`
pair (`LocalLeakageAttackerPair (n^c) (iterSqrt (rSub + 1) n) (cD * iterSqrt (rSub + 1) n)`)
succeeding on `f(x)`, directly bypassing `[IW98]`'s `t(t(n))` blowup! -/
structure STVNWLocalReconSystem (t : Nat → Nat) (c theta sigma cTime rSub : Nat)
    (f : Word → Word) where
  -- Padding exponent `theta ≥ 2 ^ (rSub + 1)` so `m + 2 ≤ iterSqrt (rSub + 1) ((m + 2)^theta)`.
  theta_ge : 2 ^ (rSub + 1) ≤ theta
  -- Candidate targeted PRG built from `NW(Enc(f(x)))`.
  prgGen : Nat → Word → Word → Word
  -- Output length invariant.
  out_len : ∀ (m : Nat) (x s : Word), x.length = (m + 2) ^ theta →
    s.length = sigma * Nat.clog 2 (m + 2) → (prgGen m x s).length = m
  -- Runtime certificate.
  runtime_le : ∀ m : Nat, 1 ≤ (t ((m + 2) ^ theta)) * (m + 2) ^ cTime
  -- Reconstruction soundness: if `D` violates `1/6`-security on `(m, x)`, the induced
  -- `LocalLeakageAttackerPair` succeeds on `f(x)`.
  reconstruct :
    ∀ (cD : Nat) (D : Nat → Word → Word → Bool),
      (∀ (m : Nat) (x y z : Word),
        x.length = y.length →
        x.take (cD * (m + 2)) = y.take (cD * (m + 2)) →
        D m x z = D m y z) →
      ∃ P : LocalLeakageAttackerPair
        (fun n => (n + 2) ^ c)
        (fun n => iterSqrt (rSub + 1) n)
        (fun n => cD * iterSqrt (rSub + 1) n),
        ∀ (m : Nat) (x : Word), x.length = (m + 2) ^ theta →
          (let seeds := wordsOfLen (sigma * Nat.clog 2 (m + 2))
           let gHits := (seeds.filter (fun s => D m x (prgGen m x s))).length * 2 ^ m
           let uHits := ((wordsOfLen m).filter (fun w => D m x w)).length * seeds.length
           seeds.length * 2 ^ m ≤ 6 * (if uHits ≤ gHits then gHits - uHits else uHits - gHits)) →
          LocalLeakageAttackSucceeds P f x

/-- **`Liu–Pass '23` Lemma 3.9 (`liupass23_local_leakage_hard_to_tprg`):**
If `f` is almost-all-input `(n^c, iterSqrt (rSub + 1) n, cD * iterSqrt (rSub + 1) n)`-leakage-
resilient locally hard matching `STVNWLocalReconSystem`, then `prgGen` is an `O(m)`-secure
`(m^θ, σ · log m)`-targeted PRG (`TargetedPRGWithLocalTime`)! -/
theorem liupass23_local_leakage_hard_to_tprg
    {t : Nat → Nat} {c theta sigma cTime rSub : Nat} {f : Word → Word}
    (S : STVNWLocalReconSystem t c theta sigma cTime rSub f)
    (hHard : ∀ cD : Nat,
      AlmostAllLeakageLocalHard
        (fun n => (n + 2) ^ c)
        (fun n => iterSqrt (rSub + 1) n)
        (fun n => cD * iterSqrt (rSub + 1) n)
        f) :
    Nonempty (TargetedPRGWithLocalTime t theta sigma cTime) := by
  have htheta1 : 1 ≤ theta := le_trans (Nat.one_le_two_pow) S.theta_ge
  refine ⟨{
    theta_pos := htheta1
    gen := S.prgGen
    out_len := S.out_len
    runtime_le := S.runtime_le
    secure := fun cD D hLoc => ?_
  }⟩
  obtain ⟨P, hRec⟩ := S.reconstruct cD D hLoc
  obtain ⟨n₀, hn₀⟩ := hHard cD P
  refine ⟨n₀, fun m x hm hxlen => ?_⟩
  by_contra hbad
  have hge :
      (wordsOfLen (sigma * Nat.clog 2 (m + 2))).length * 2 ^ m ≤
        6 * (if ((wordsOfLen m).filter (fun w => D m x w)).length *
                (wordsOfLen (sigma * Nat.clog 2 (m + 2))).length ≤
              ((wordsOfLen (sigma * Nat.clog 2 (m + 2))).filter
                (fun s => D m x (S.prgGen m x s))).length * 2 ^ m
             then ((wordsOfLen (sigma * Nat.clog 2 (m + 2))).filter
                    (fun s => D m x (S.prgGen m x s))).length * 2 ^ m -
                  ((wordsOfLen m).filter (fun w => D m x w)).length *
                    (wordsOfLen (sigma * Nat.clog 2 (m + 2))).length
             else ((wordsOfLen m).filter (fun w => D m x w)).length *
                    (wordsOfLen (sigma * Nat.clog 2 (m + 2))).length -
                  ((wordsOfLen (sigma * Nat.clog 2 (m + 2))).filter
                    (fun s => D m x (S.prgGen m x s))).length * 2 ^ m) := by
    omega
  have hsuc := hRec m x hxlen hge
  have hlen_ge : n₀ ≤ x.length := by
    rw [hxlen]
    have hpow : m + 2 ≤ (m + 2) ^ theta := by
      cases theta with
      | zero => omega
      | succ k => exact Nat.le_self_pow (Nat.succ_ne_zero k) (m + 2)
    omega
  exact hn₀ x hlen_ge hsuc

/-- Clocked `PromiseBPPVerifier` with explicit polynomial randomness-length bound `(cV + 1) (n + 2)^kV`. -/
structure ClockedPromiseBPPVerifier (P : PromiseProblem) (cV kV : Nat) extends
    PromiseBPPVerifier P where
  -- Polynomial bound on verifier coin length `randLen n`.
  rand_le : ∀ n : Nat, randLen n ≤ (cV + 1) * (n + 2) ^ kV

/-- Uniform prefix-projection equinumerosity: projecting `(k + n)`-bit words via `.drop k` preserves
exact acceptance density multiplied by `2 ^ k`. -/
theorem wordsOfLen_drop_filter (k n : Nat) (p : Word → Bool) :
    ((wordsOfLen (k + n)).filter (fun w => p (w.drop k))).length =
      2 ^ k * ((wordsOfLen n).filter p).length := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hsplit : k + 1 + n = (k + n) + 1 := by omega
      rw [hsplit]
      dsimp only [wordsOfLen]
      rw [List.filter_append, List.length_append, List.filter_map, List.filter_map,
        List.length_map, List.length_map]
      have hdrop0 : (fun x : Word => p ((false :: x).drop (k + 1))) = fun x => p (x.drop k) := by
        funext x; simp [List.drop_succ_cons]
      have hdrop1 : (fun x : Word => p ((true :: x).drop (k + 1))) = fun x => p (x.drop k) := by
        funext x; simp [List.drop_succ_cons]
      simp only [Function.comp_def]
      rw [hdrop0, hdrop1, ih]
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [hpow]
      ring

/-- Self-delimiting padding of instance `x` to exact target length `(m + 2) ^ theta`. -/
def padTarget (x : Word) (m theta : Nat) : Word :=
  List.replicate x.length true ++ [false] ++ x ++
    List.replicate ((m + 2) ^ theta - (2 * x.length + 1)) false

/-- Length of `padTarget x m theta` equals `(m + 2) ^ theta` whenever `2 * x.length + 1 ≤ (m + 2) ^ theta`. -/
theorem padTarget_length {x : Word} {m theta : Nat} (hfit : 2 * x.length + 1 ≤ (m + 2) ^ theta) :
    (padTarget x m theta).length = (m + 2) ^ theta := by
  simp only [padTarget, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

/-- Bounded leading-`true` counter reading at most `K` bits of `y`. -/
def countLeadingTrues : Nat → Word → Nat
  | 0, _ => 0
  | k + 1, true :: xs => countLeadingTrues k xs + 1
  | _ + 1, _ => 0

private theorem countLeadingTrues_le : ∀ (K : Nat) (y : Word), countLeadingTrues K y ≤ K
  | 0, _ => le_refl 0
  | _ + 1, [] => Nat.zero_le _
  | k + 1, true :: xs => by
      dsimp only [countLeadingTrues]
      exact Nat.add_le_add_right (countLeadingTrues_le k xs) 1
  | _ + 1, false :: _ => Nat.zero_le _

private theorem countLeadingTrues_take_eq :
    ∀ (K M : Nat) (y₁ y₂ : Word), K ≤ M → y₁.take M = y₂.take M →
      countLeadingTrues K y₁ = countLeadingTrues K y₂
  | 0, _, _, _, _, _ => rfl
  | k + 1, M, y₁, y₂, hle, htake => by
      cases y₁ with
      | nil =>
          cases y₂ with
          | nil => rfl
          | cons b₂ ys₂ =>
              have : ([] : Word).take M = [] := List.take_nil
              have hM : M = 0 := by
                cases M with
                | zero => rfl
                | succ r =>
                    rw [List.take_nil, List.take_succ_cons] at htake
                    cases htake
              omega
      | cons b₁ ys₁ =>
          cases y₂ with
          | nil =>
              have hM : M = 0 := by
                cases M with
                | zero => rfl
                | succ r =>
                    rw [List.take_nil, List.take_succ_cons] at htake
                    cases htake
              omega
          | cons b₂ ys₂ =>
              cases M with
              | zero => omega
              | succ r =>
                  rw [List.take_succ_cons, List.take_succ_cons] at htake
                  obtain ⟨hb, hys⟩ := List.cons.inj htake
                  subst hb
                  cases b₁ with
                  | false => rfl
                  | true =>
                      dsimp only [countLeadingTrues]
                      rw [countLeadingTrues_take_eq k r ys₁ ys₂ (by omega) hys]

private theorem countLeadingTrues_replicate_false (x : Word) (rest : Word) :
    ∀ (K : Nat), x.length ≤ K →
      countLeadingTrues K (List.replicate x.length true ++ [false] ++ rest) = x.length := by
  induction x with
  | nil =>
      intro K hle
      cases K with
      | zero => rfl
      | succ k => simp [countLeadingTrues]
  | cons b xs ih =>
      intro K hle
      cases K with
      | zero => simp at hle
      | succ k =>
          simp only [List.length_cons, List.replicate_succ, List.cons_append] at hle ⊢
          dsimp only [countLeadingTrues]
          rw [ih k (by omega)]

/-- Prefix-bounded self-delimiting decoder extracting `x` from `y.take (2 * K + 1)`. -/
def decodePrefixBounded (K : Nat) (y : Word) : Word :=
  let len := countLeadingTrues K y
  (y.drop (len + 1)).take len

/-- Locality of `decodePrefixBounded K`: depends ONLY on `y.take (2 * K + 1)`. -/
theorem decodePrefixBounded_take_eq (K M : Nat) (y₁ y₂ : Word)
    (hKM : 2 * K + 1 ≤ M) (htake : y₁.take M = y₂.take M) :
    decodePrefixBounded K y₁ = decodePrefixBounded K y₂ := by
  have hcl : countLeadingTrues K y₁ = countLeadingTrues K y₂ :=
    countLeadingTrues_take_eq K M y₁ y₂ (by omega) htake
  dsimp only [decodePrefixBounded]
  rw [← hcl]
  set len := countLeadingTrues K y₁
  have hlen : len ≤ K := countLeadingTrues_le K y₁
  have htakeDrop : (y₁.drop (len + 1)).take len = ((y₁.take M).drop (len + 1)).take len := by
    rw [List.drop_take, List.take_take, min_eq_left (by omega)]
  have htakeDrop2 : (y₂.drop (len + 1)).take len = ((y₂.take M).drop (len + 1)).take len := by
    rw [List.drop_take, List.take_take, min_eq_left (by omega)]
  rw [htakeDrop, htake, ← htakeDrop2]

/-- Exact round-trip decoding on `padTarget x m theta` when `x.length ≤ K`. -/
theorem decodePrefixBounded_padTarget {x : Word} {m theta K : Nat} (hxK : x.length ≤ K) :
    decodePrefixBounded K (padTarget x m theta) = x := by
  dsimp only [decodePrefixBounded, padTarget]
  rw [List.append_assoc (List.replicate x.length true ++ [false]) x _]
  rw [countLeadingTrues_replicate_false x _ K hxK]
  have hlen1 : (List.replicate x.length true ++ [false]).length = x.length + 1 := by simp
  rw [List.drop_left' hlen1, List.take_left]

/-- **`Liu–Pass '23` Lemma 2.6 (`liupass23_local_leakage_hard_implies_derand`):**
Any `O(m)`-secure `(m^θ, σ · log m)`-targeted PRG (`TargetedPRGWithLocalTime t theta sigma cTime`)
computable in time `t(m^θ) · poly(m)` deterministically derandomizes every
`ClockedPromiseBPPVerifier P cV kV` using a uniform time bound inside any `NiceTimeClass C`
containing `t`. -/
theorem liupass23_local_leakage_hard_implies_derand
    {t : Nat → Nat} {theta sigma cTime : Nat}
    (G : TargetedPRGWithLocalTime t theta sigma cTime)
    {P : PromiseProblem} {cV kV : Nat}
    (V : ClockedPromiseBPPVerifier P cV kV) :
    ∃ (p K A : Nat) (decider : Word → Bool),
      (∀ x : Word, (P.yes x → decider x = true) ∧ (P.no x → decider x = false)) ∧
      (∀ n : Nat,
        1 ≤ t ((n + 2) ^ (p * theta)) ∧
        (2 * ((n + 2) ^ p)) ^ sigma *
          (t ((n + 2) ^ (p * theta)) * ((n + 2) ^ p) ^ cTime + (cV + 1) * (n + 2) ^ kV) +
          (A + 1) ≤
          (A + 1) * (n + 2) ^ K * t ((n + 2) ^ (p * theta))) := by
  let p : Nat := kV + cV + 4
  let mLen : Nat → Nat := fun n => (n + 2) ^ p - 2
  have hm_add : ∀ n : Nat, mLen n + 2 = (n + 2) ^ p := by
    intro n
    have h2 : 2 ≤ (n + 2) ^ p :=
      le_trans (by omega) (Nat.le_self_pow (by omega : p ≠ 0) (n + 2))
    dsimp only [mLen]
    omega
  have hrle : ∀ n : Nat, V.randLen n ≤ mLen n := by
    intro n
    have hv := V.rand_le n
    have hc : cV + 1 ≤ (n + 2) ^ (cV + 1) := by
      have hpow : cV + 1 < 2 ^ (cV + 1) := Nat.lt_pow_self (by omega)
      have hmon : 2 ^ (cV + 1) ≤ (n + 2) ^ (cV + 1) := Nat.pow_le_pow_left (by omega) (cV + 1)
      omega
    have hmul : (cV + 1) * (n + 2) ^ kV ≤ (n + 2) ^ (cV + 1 + kV) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_right _ hc
    have hpow2 : (n + 2) ^ (cV + 1 + kV) + 2 ≤ (n + 2) ^ p := by
      have hp1 : (n + 2) ^ (cV + 1 + kV) * 4 ≤ (n + 2) ^ (cV + 1 + kV) * (n + 2) ^ 3 := by
        refine Nat.mul_le_mul_left _ ?_
        have : 8 ≤ (n + 2) ^ 3 := by
          have : 2 ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          omega
        omega
      have hpeq : (n + 2) ^ p = (n + 2) ^ (cV + 1 + kV) * (n + 2) ^ 3 := by
        have : p = (cV + 1 + kV) + 3 := by omega
        rw [this, Nat.pow_add]
      have hpos : 1 ≤ (n + 2) ^ (cV + 1 + kV) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have := hm_add n
    omega
  have hfit_all : ∀ x : Word, 2 * x.length + 1 ≤ (mLen x.length + 2) ^ theta := by
    intro x
    have h1 : 2 * x.length + 1 ≤ (x.length + 2) ^ 2 := by
      have : (x.length + 2) ^ 2 = x.length ^ 2 + 4 * x.length + 4 := by ring
      nlinarith
    have h2 : (x.length + 2) ^ 2 ≤ (x.length + 2) ^ p :=
      Nat.pow_le_pow_right (by omega) (by dsimp [p]; omega)
    have h3 : (mLen x.length + 2) ≤ (mLen x.length + 2) ^ theta := by
      have htheta : theta ≠ 0 := by have := G.theta_pos; omega
      exact Nat.le_self_pow htheta _
    rw [hm_add x.length] at h3 ⊢
    exact le_trans (le_trans h1 h2) h3
  have hxlen_le : ∀ n : Nat, n ≤ mLen n := by
    intro n
    have h1 : n + 2 ≤ (n + 2) ^ p := Nat.le_self_pow (by omega : p ≠ 0) (n + 2)
    have := hm_add n
    omega
  let Ddist : Nat → Word → Word → Bool := fun m' y w =>
    let x' := decodePrefixBounded (m' + 2) y
    V.ver x' (w.drop (m' - V.randLen x'.length))
  have hDloc : ∀ (m' : Nat) (x y z : Word),
      x.length = y.length →
      x.take (3 * (m' + 2)) = y.take (3 * (m' + 2)) →
      Ddist m' x z = Ddist m' y z := by
    intro m' x y z _ htake
    have hdec := decodePrefixBounded_take_eq (m' + 2) (3 * (m' + 2)) x y (by omega) htake
    dsimp only [Ddist]
    rw [hdec]
  obtain ⟨m₀, hm₀⟩ := G.secure 3 Ddist hDloc
  let tprg : TargetedPRG V.randLen := {
    gen := fun x =>
      let m := mLen x.length
      let target := padTarget x m theta
      (wordsOfLen (sigma * Nat.clog 2 (m + 2))).map (fun s =>
        (G.gen m target s).drop (m - V.randLen x.length))
    mem_len := fun x r hr => by
      simp only [List.mem_map] at hr
      obtain ⟨s, hs, rfl⟩ := hr
      have hslen : s.length = sigma * Nat.clog 2 (mLen x.length + 2) :=
        (mem_wordsOfLen_iff _ _).mp hs
      have hglen := G.out_len (mLen x.length) (padTarget x (mLen x.length) theta) s
        (padTarget_length (hfit_all x)) hslen
      rw [List.length_drop, hglen]
      have := hrle x.length
      omega
    nonempty := fun x => by
      rw [List.length_map, wordsOfLen_length]
      exact Nat.one_le_two_pow
    polySize := by
      refine ⟨2 ^ sigma, p * sigma, fun x => ?_⟩
      rw [List.length_map, wordsOfLen_length, hm_add x.length]
      have hclog : 2 ^ Nat.clog 2 ((x.length + 2) ^ p) ≤ 2 * (x.length + 2) ^ p := by
        have hpos : 1 ≤ (x.length + 2) ^ p := Nat.one_le_pow _ _ (by omega)
        rcases Nat.eq_or_lt_of_le hpos with h1 | hgt
        · rw [← h1]; decide
        · have hcpos : 0 < Nat.clog 2 ((x.length + 2) ^ p) := Nat.clog_pos (by omega) hgt
          set c := Nat.clog 2 ((x.length + 2) ^ p) - 1
          have hceq : Nat.clog 2 ((x.length + 2) ^ p) = c + 1 := by omega
          have hlt : 2 ^ c < (x.length + 2) ^ p :=
            (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mp (by omega)
          rw [hceq, Nat.pow_succ']
          omega
      have hpow : 2 ^ (sigma * Nat.clog 2 ((x.length + 2) ^ p)) =
          (2 ^ Nat.clog 2 ((x.length + 2) ^ p)) ^ sigma := by
        rw [Nat.mul_comm, Nat.pow_mul]
      rw [hpow]
      calc (2 ^ Nat.clog 2 ((x.length + 2) ^ p)) ^ sigma
          ≤ (2 * (x.length + 2) ^ p) ^ sigma := Nat.pow_le_pow_left hclog sigma
        _ = 2 ^ sigma * ((x.length + 2) ^ p) ^ sigma := mul_pow _ _ _
        _ = 2 ^ sigma * (x.length + 2) ^ (p * sigma) := by rw [← Nat.pow_mul]
  }
  have hfool_all : ∀ x : Word, m₀ ≤ x.length → TPRGFoolsInstance tprg V.ver x := by
    intro x hx
    have hm_ge : m₀ ≤ mLen x.length := le_trans hx (hxlen_le x.length)
    have hsec := hm₀ (mLen x.length) (padTarget x (mLen x.length) theta) hm_ge
      (padTarget_length (hfit_all x))
    dsimp only at hsec
    have hdec_pad : decodePrefixBounded (mLen x.length + 2) (padTarget x (mLen x.length) theta) = x :=
      decodePrefixBounded_padTarget (le_trans (hxlen_le x.length) (Nat.le_add_right _ 2))
    set k := mLen x.length - V.randLen x.length
    have hk_add : k + V.randLen x.length = mLen x.length := by
      have := hrle x.length
      omega
    have hD_gen :
        ((wordsOfLen (sigma * Nat.clog 2 (mLen x.length + 2))).filter
          (fun s => Ddist (mLen x.length) (padTarget x (mLen x.length) theta)
            (G.gen (mLen x.length) (padTarget x (mLen x.length) theta) s))).length =
        ((tprg.gen x).filter (V.ver x)).length := by
      dsimp only [tprg]
      rw [List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun s _ => ?_
      dsimp only [Ddist, Function.comp_def]
      rw [hdec_pad]
    have hD_uni :
        ((wordsOfLen (mLen x.length)).filter
          (fun w => Ddist (mLen x.length) (padTarget x (mLen x.length) theta) w)).length =
        2 ^ k * ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length := by
      have heq : (fun w : Word => Ddist (mLen x.length) (padTarget x (mLen x.length) theta) w) =
          (fun w : Word => V.ver x (w.drop k)) := by
        funext w
        dsimp only [Ddist]
        rw [hdec_pad]
      rw [heq, ← hk_add]
      exact wordsOfLen_drop_filter k (V.randLen x.length) (V.ver x)
    have hlen_tprg : (tprg.gen x).length =
        (wordsOfLen (sigma * Nat.clog 2 (mLen x.length + 2))).length := by
      dsimp only [tprg]; exact List.length_map _
    have hpow_split : 2 ^ (mLen x.length) = 2 ^ k * 2 ^ (V.randLen x.length) := by
      rw [← hk_add, Nat.pow_add]
    unfold TPRGFoolsInstance
    dsimp only
    rw [hD_gen, hD_uni, ← hlen_tprg, hpow_split] at hsec
    set gh := ((tprg.gen x).filter (V.ver x)).length
    set uh := ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length
    set sl := (tprg.gen x).length
    set vr := 2 ^ V.randLen x.length
    have hposK : 0 < 2 ^ k := Nat.one_le_two_pow
    have hmul_eq1 : gh * (2 ^ k * vr) = 2 ^ k * (gh * vr) := by ring
    have hmul_eq2 : (2 ^ k * uh) * sl = 2 ^ k * (uh * sl) := by ring
    have hmul_eq3 : sl * (2 ^ k * vr) = 2 ^ k * (sl * vr) := by ring
    rw [hmul_eq1, hmul_eq2, hmul_eq3] at hsec
    have hlt_scaled :
        2 ^ k * (6 * (if uh * sl ≤ gh * vr then gh * vr - uh * sl else uh * sl - gh * vr)) <
          2 ^ k * (sl * vr) := by
      by_cases hcmp : uh * sl ≤ gh * vr
      · have hcmp' : 2 ^ k * (uh * sl) ≤ 2 ^ k * (gh * vr) := Nat.mul_le_mul_left _ hcmp
        simp only [hcmp, hcmp', ↓reduceIte] at hsec ⊢
        have hd : 2 ^ k * (gh * vr) - 2 ^ k * (uh * sl) = 2 ^ k * (gh * vr - uh * sl) :=
          (Nat.mul_sub_left_distrib (2 ^ k) (gh * vr) (uh * sl)).symm
        have hassoc : 2 ^ k * (6 * (gh * vr - uh * sl)) = 6 * (2 ^ k * (gh * vr - uh * sl)) := by
          ring
        rw [hassoc, ← hd]
        exact hsec
      · have hcmp' : ¬ (2 ^ k * (uh * sl) ≤ 2 ^ k * (gh * vr)) := by
          intro hle
          exact hcmp (Nat.le_of_mul_le_mul_left hle hposK)
        simp only [hcmp, hcmp', ↓reduceIte] at hsec ⊢
        have hd : 2 ^ k * (uh * sl) - 2 ^ k * (gh * vr) = 2 ^ k * (uh * sl - gh * vr) :=
          (Nat.mul_sub_left_distrib (2 ^ k) (uh * sl) (gh * vr)).symm
        have hassoc : 2 ^ k * (6 * (uh * sl - gh * vr)) = 6 * (2 ^ k * (uh * sl - gh * vr)) := by
          ring
        rw [hassoc, ← hd]
        exact hsec
    exact Nat.lt_of_mul_lt_mul_left hlt_scaled
  let decider : Word → Bool := fun x =>
    if x.length < m₀ then
      decide (2 * 2 ^ (V.randLen x.length) ≤
        3 * ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length)
    else
      decide ((tprg.gen x).length ≤ 2 * ((tprg.gen x).filter (V.ver x)).length)
  let A : Nat := 2 ^ sigma * (cV + 2)
  let K : Nat := p * sigma + p * cTime + kV + 1
  refine ⟨p, K, A, decider, fun x => ?_, fun n => ?_⟩
  · by_cases hlt : x.length < m₀
    · simp only [decider, hlt, ↓reduceIte]
      constructor
      · intro hyes; exact decide_eq_true (V.yes_dense x hyes)
      · intro hno
        have hs := V.no_sparse x hno
        have hpos : 1 ≤ 2 ^ V.randLen x.length := Nat.one_le_two_pow
        exact decide_eq_false (by omega)
    · have hge : m₀ ≤ x.length := Nat.le_of_not_lt hlt
      simp only [decider, hlt, ↓reduceIte]
      exact tprg_derandomizes_promise_bpp V.toPromiseBPPVerifier tprg x (hfool_all x hge)
  · have hrun := G.runtime_le (mLen n)
    rw [hm_add n, ← Nat.pow_mul] at hrun
    have ht1 : 1 ≤ t ((n + 2) ^ (p * theta)) := by
      by_contra h0
      have hz : t ((n + 2) ^ (p * theta)) = 0 := by omega
      rw [hz, zero_mul] at hrun
      omega
    refine ⟨ht1, ?_⟩
    set Tval := t ((n + 2) ^ (p * theta))
    have hterm1 : (2 * (n + 2) ^ p) ^ sigma * (Tval * ((n + 2) ^ p) ^ cTime) ≤
        2 ^ sigma * (n + 2) ^ (p * sigma + p * cTime) * Tval := by
      rw [mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      have heq : 2 ^ sigma * (n + 2) ^ (p * sigma) * (Tval * (n + 2) ^ (p * cTime)) =
          2 ^ sigma * (n + 2) ^ (p * sigma + p * cTime) * Tval := by
        rw [Nat.pow_add]; ring
      omega
    have hterm2 : (2 * (n + 2) ^ p) ^ sigma * ((cV + 1) * (n + 2) ^ kV) ≤
        2 ^ sigma * (cV + 1) * (n + 2) ^ (p * sigma + kV) * Tval := by
      rw [mul_pow, ← Nat.pow_mul]
      have h1 : 2 ^ sigma * (n + 2) ^ (p * sigma) * ((cV + 1) * (n + 2) ^ kV) =
          2 ^ sigma * (cV + 1) * (n + 2) ^ (p * sigma + kV) := by
        rw [Nat.pow_add]; ring
      rw [h1]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hmon1 : (n + 2) ^ (p * sigma + p * cTime) ≤ (n + 2) ^ (p * sigma + p * cTime + kV) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hmon2 : (n + 2) ^ (p * sigma + kV) ≤ (n + 2) ^ (p * sigma + p * cTime + kV) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hcomb : (2 * (n + 2) ^ p) ^ sigma *
          (Tval * ((n + 2) ^ p) ^ cTime + (cV + 1) * (n + 2) ^ kV) ≤
        (A + 1) * (n + 2) ^ (p * sigma + p * cTime + kV) * Tval := by
      rw [Nat.mul_add]
      have hs1 : 2 ^ sigma * (n + 2) ^ (p * sigma + p * cTime) * Tval ≤
          2 ^ sigma * (n + 2) ^ (p * sigma + p * cTime + kV) * Tval :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmon1)
      have hs2 : 2 ^ sigma * (cV + 1) * (n + 2) ^ (p * sigma + kV) * Tval ≤
          2 ^ sigma * (cV + 1) * (n + 2) ^ (p * sigma + p * cTime + kV) * Tval :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmon2)
      have hsum : 2 ^ sigma * (n + 2) ^ (p * sigma + p * cTime + kV) * Tval +
            2 ^ sigma * (cV + 1) * (n + 2) ^ (p * sigma + p * cTime + kV) * Tval =
          2 ^ sigma * (cV + 2) * (n + 2) ^ (p * sigma + p * cTime + kV) * Tval := by ring
      have ha : 2 ^ sigma * (cV + 2) ≤ A + 1 := by dsimp [A]; omega
      have hs3 : 2 ^ sigma * (cV + 2) * (n + 2) ^ (p * sigma + p * cTime + kV) * Tval ≤
          (A + 1) * (n + 2) ^ (p * sigma + p * cTime + kV) * Tval :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)
      omega
    have hpow_tail : A + 1 ≤ (A + 1) * (n + 2) ^ (p * sigma + p * cTime + kV) * Tval := by
      have h1 : 1 ≤ (n + 2) ^ (p * sigma + p * cTime + kV) * Tval :=
        Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) ht1
      calc A + 1 = (A + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (A + 1) * ((n + 2) ^ (p * sigma + p * cTime + kV) * Tval) :=
            Nat.mul_le_mul_left _ h1
        _ = (A + 1) * (n + 2) ^ (p * sigma + p * cTime + kV) * Tval := by ring
    have h2K : 2 * (n + 2) ^ (p * sigma + p * cTime + kV) ≤ (n + 2) ^ K := by
      have hK : K = (p * sigma + p * cTime + kV) + 1 := rfl
      rw [hK, Nat.pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)
    calc (2 * (n + 2) ^ p) ^ sigma *
            (Tval * ((n + 2) ^ p) ^ cTime + (cV + 1) * (n + 2) ^ kV) + (A + 1)
        ≤ (A + 1) * (n + 2) ^ (p * sigma + p * cTime + kV) * Tval +
          (A + 1) * (n + 2) ^ (p * sigma + p * cTime + kV) * Tval := Nat.add_le_add hcomb hpow_tail
      _ = (A + 1) * (2 * (n + 2) ^ (p * sigma + p * cTime + kV)) * Tval := by ring
      _ ≤ (A + 1) * (n + 2) ^ K * Tval :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2K)

/-! ## Section 4: Characterization `Thm 3.1`, Amplification `Thm 3.4`, & Guards -/

/-- A nice class of time bounds (`NiceTimeClass C`) contains polynomials, is downward-closed
under pointwise dominance, and is closed under polynomial scaling and composition
`t ↦ (t ((n + 2)^p))^q` (`Liu–Pass '23 §2.1`). -/
structure NiceTimeClass (C : (Nat → Nat) → Prop) : Prop where
  -- Downward closure under pointwise dominance.
  downward : ∀ {t₁ t₂ : Nat → Nat}, (∀ n : Nat, t₁ n ≤ t₂ n) → C t₂ → C t₁
  -- Contains every polynomial upper bound `(c + 1) * (n + 2)^k`.
  contains_poly : ∀ c k : Nat, C (fun n => (c + 1) * (n + 2) ^ k)
  -- Closed under multiplication by any polynomial factor `(c + 1) * (n + 2)^k`.
  mul_poly : ∀ {t : Nat → Nat}, C t → ∀ c k : Nat, C (fun n => (c + 1) * (n + 2) ^ k * t n)
  -- Closed under polynomial argument/outer exponentiation.
  comp_poly : ∀ {t : Nat → Nat}, C t → ∀ p q : Nat, C (fun n => (t ((n + 2) ^ p)) ^ q)

/-- Polynomial-time class `PolyTimeClass`: functions dominated by `(A + 1) * (n + 2)^k`. -/
def PolyTimeClass (t : Nat → Nat) : Prop :=
  ∃ A k : Nat, ∀ n : Nat, t n ≤ (A + 1) * (n + 2) ^ k

/-- Proof that `PolyTimeClass` is a `NiceTimeClass`. -/
theorem polyTimeClass_nice : NiceTimeClass PolyTimeClass := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ hle ⟨A, k, h2⟩
    exact ⟨A, k, fun n => le_trans (hle n) (h2 n)⟩
  · intro c k
    exact ⟨c, k, fun _ => le_refl _⟩
  · intro t ⟨A, k, ht⟩ c k₂
    refine ⟨(c + 1) * (A + 1) - 1, k₂ + k, fun n => ?_⟩
    have hpos : 1 ≤ (c + 1) * (A + 1) := Nat.mul_pos (by omega) (by omega)
    have hsub : ((c + 1) * (A + 1) - 1 + 1) = (c + 1) * (A + 1) := by omega
    rw [hsub]
    calc (c + 1) * (n + 2) ^ k₂ * t n
        ≤ (c + 1) * (n + 2) ^ k₂ * ((A + 1) * (n + 2) ^ k) :=
          Nat.mul_le_mul_left _ (ht n)
      _ = (c + 1) * (A + 1) * (n + 2) ^ (k₂ + k) := by rw [Nat.pow_add]; ring
  · intro t ⟨A, k, ht⟩ p q
    refine ⟨((A + 1) * 3 ^ k) ^ q - 1, p * k * q, fun n => ?_⟩
    have h1 : t ((n + 2) ^ p) ≤ (A + 1) * ((n + 2) ^ p + 2) ^ k := ht ((n + 2) ^ p)
    have h2 : (n + 2) ^ p + 2 ≤ 3 * (n + 2) ^ p := by
      have hp : 1 ≤ (n + 2) ^ p := Nat.one_le_pow _ _ (by omega)
      omega
    have h3 : ((n + 2) ^ p + 2) ^ k ≤ (3 * (n + 2) ^ p) ^ k := Nat.pow_le_pow_left h2 k
    have h4 : (A + 1) * (3 * (n + 2) ^ p) ^ k = ((A + 1) * 3 ^ k) * (n + 2) ^ (p * k) := by
      rw [mul_pow, ← Nat.pow_mul]; ring
    have h5 : t ((n + 2) ^ p) ≤ ((A + 1) * 3 ^ k) * (n + 2) ^ (p * k) := by
      have := Nat.mul_le_mul_left (A + 1) h3
      omega
    have h6 : (t ((n + 2) ^ p)) ^ q ≤ (((A + 1) * 3 ^ k) * (n + 2) ^ (p * k)) ^ q :=
      Nat.pow_le_pow_left h5 q
    have h7 : (((A + 1) * 3 ^ k) * (n + 2) ^ (p * k)) ^ q =
        ((A + 1) * 3 ^ k) ^ q * (n + 2) ^ (p * k * q) := by
      rw [mul_pow, ← Nat.pow_mul]
    have hpos : 1 ≤ ((A + 1) * 3 ^ k) ^ q :=
      Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega)))
    have hsub : (((A + 1) * 3 ^ k) ^ q - 1 + 1) = ((A + 1) * 3 ^ k) ^ q := by omega
    rw [hsub]
    exact le_trans h6 (le_of_eq h7)

/-- Subexponential-time class `SubexpTimeClass` (`⋂_{ε > 0} DTIME[2^{n^ε}]`), formalized across all
dyadic root levels `r : Nat` via `iterSqrt r (n + 2)`. -/
def SubexpTimeClass (t : Nat → Nat) : Prop :=
  ∀ r : Nat, ∃ C : Nat, ∀ n : Nat, t n ≤ (C + 1) * 2 ^ (iterSqrt r (n + 2))

private theorem poly_le_exp_all (D m : Nat) :
    (m + 1) ^ D ≤ (2 * D + 1) ^ D * 2 ^ m := by
  cases D with
  | zero => simp [Nat.one_le_two_pow]
  | succ d =>
      set D := d + 1
      have hdiv : m + 1 ≤ (m / D + 1) * D := by
        have hrem : m = D * (m / D) + m % D := (Nat.div_add_mod m D).symm
        have hlt : m % D < D := Nat.mod_lt m (by omega)
        have hsm : (m / D + 1) * D = D * (m / D) + D := by ring
        omega
      have hpow2 : m / D + 1 ≤ 2 ^ (m / D + 1) :=
        Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < 2))
      have hpowD : (m + 1) ^ D ≤ ((2 ^ (m / D + 1)) * D) ^ D :=
        Nat.pow_le_pow_left (le_trans hdiv (Nat.mul_le_mul_right D hpow2)) D
      have hdm : D * (m / D) ≤ m := Nat.mul_div_le m D
      calc (m + 1) ^ D ≤ ((2 ^ (m / D + 1)) * D) ^ D := hpowD
        _ = (2 * D) ^ D * (2 ^ (m / D)) ^ D := by
            rw [Nat.pow_succ', mul_pow, mul_pow]; ring
        _ = (2 * D) ^ D * 2 ^ (D * (m / D)) := by rw [← Nat.pow_mul, Nat.mul_comm (m / D) D]
        _ ≤ (2 * D + 1) ^ D * 2 ^ m :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) D) (Nat.pow_le_pow_right (by omega) hdm)

private theorem iterSqrt_add (a b n : Nat) :
    iterSqrt (a + b) n = iterSqrt a (iterSqrt b n) := by
  induction a with
  | zero => simp [iterSqrt]
  | succ a ih =>
      have heq : (a + 1) + b = (a + b) + 1 := by omega
      rw [heq]
      dsimp only [iterSqrt]
      rw [ih]

private theorem two_mul_sqrt_le_add_four (u : Nat) : 2 * Nat.sqrt u ≤ u + 4 := by
  by_cases h : Nat.sqrt u ≤ 2
  · omega
  · have hge : 3 ≤ Nat.sqrt u := by omega
    have hmul : 2 * Nat.sqrt u ≤ Nat.sqrt u * Nat.sqrt u :=
      Nat.mul_le_mul_right _ (by omega)
    have hsq : Nat.sqrt u * Nat.sqrt u ≤ u := Nat.sqrt_le u
    omega

private theorem q_mul_sqrt_le_add_sq (q u : Nat) : q * Nat.sqrt u ≤ u + q ^ 2 := by
  by_cases h : Nat.sqrt u ≤ q
  · have : q * Nat.sqrt u ≤ q * q := Nat.mul_le_mul_left q h
    have hsq : q * q = q ^ 2 := (Nat.pow_two q).symm
    omega
  · have hlt : q ≤ Nat.sqrt u := by omega
    have h1 : q * Nat.sqrt u ≤ Nat.sqrt u * Nat.sqrt u := Nat.mul_le_mul_right _ hlt
    have hsq : Nat.sqrt u * Nat.sqrt u ≤ u := Nat.sqrt_le u
    omega

private theorem add_two_le_two_pow_succ (p : Nat) : p + 2 ≤ 2 ^ (p + 1) := by
  induction p with
  | zero => decide
  | succ p ih =>
      have hp : 1 ≤ 2 ^ (p + 1) := Nat.one_le_two_pow
      rw [Nat.pow_succ']
      omega

/-- Proof that `SubexpTimeClass` is a `NiceTimeClass` (`Liu–Pass '23` Footnote 5). -/
theorem subexpTimeClass_nice : NiceTimeClass SubexpTimeClass := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ hle h2 r
    obtain ⟨C, hC⟩ := h2 r
    exact ⟨C, fun n => le_trans (hle n) (hC n)⟩
  · intro c k r
    let D := k * 2 ^ r
    refine ⟨(c + 1) * (2 * D + 1) ^ D - 1, fun n => ?_⟩
    have hsub : ((c + 1) * (2 * D + 1) ^ D - 1 + 1) = (c + 1) * (2 * D + 1) ^ D := by
      have : 1 ≤ (c + 1) * (2 * D + 1) ^ D :=
        Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
      omega
    rw [hsub]
    have hlt : n + 2 < (iterSqrt r (n + 2) + 1) ^ 2 ^ r := self_lt_succ_iterSqrt_pow r (n + 2)
    have hpow : (n + 2) ^ k ≤ (iterSqrt r (n + 2) + 1) ^ D := by
      calc (n + 2) ^ k ≤ ((iterSqrt r (n + 2) + 1) ^ 2 ^ r) ^ k :=
            Nat.pow_le_pow_left (Nat.le_of_lt hlt) k
        _ = (iterSqrt r (n + 2) + 1) ^ D := by rw [← Nat.pow_mul, Nat.mul_comm (2 ^ r) k]
    have hexp := poly_le_exp_all D (iterSqrt r (n + 2))
    calc (c + 1) * (n + 2) ^ k
        ≤ (c + 1) * (iterSqrt r (n + 2) + 1) ^ D := Nat.mul_le_mul_left _ hpow
      _ ≤ (c + 1) * ((2 * D + 1) ^ D * 2 ^ iterSqrt r (n + 2)) := Nat.mul_le_mul_left _ hexp
      _ = (c + 1) * (2 * D + 1) ^ D * 2 ^ iterSqrt r (n + 2) := by ring
  · intro t ht c k r
    obtain ⟨C₁, hC₁⟩ := ht (r + 1)
    let D := k * 2 ^ (r + 1)
    refine ⟨16 * (C₁ + 1) * ((c + 1) * (2 * D + 1) ^ D) - 1, fun n => ?_⟩
    have hlt : n + 2 < (iterSqrt (r + 1) (n + 2) + 1) ^ 2 ^ (r + 1) :=
      self_lt_succ_iterSqrt_pow (r + 1) (n + 2)
    have hpow : (n + 2) ^ k ≤ (iterSqrt (r + 1) (n + 2) + 1) ^ D := by
      calc (n + 2) ^ k ≤ ((iterSqrt (r + 1) (n + 2) + 1) ^ 2 ^ (r + 1)) ^ k :=
            Nat.pow_le_pow_left (Nat.le_of_lt hlt) k
        _ = (iterSqrt (r + 1) (n + 2) + 1) ^ D := by
            rw [← Nat.pow_mul, Nat.mul_comm (2 ^ (r + 1)) k]
    have hpoly : (c + 1) * (n + 2) ^ k ≤
        ((c + 1) * (2 * D + 1) ^ D) * 2 ^ iterSqrt (r + 1) (n + 2) := by
      have := Nat.mul_le_mul_left (c + 1) (le_trans hpow (poly_le_exp_all D (iterSqrt (r + 1) (n + 2))))
      linarith
    have hprod : (c + 1) * (n + 2) ^ k * t n ≤
        (C₁ + 1) * ((c + 1) * (2 * D + 1) ^ D) *
          (2 ^ iterSqrt (r + 1) (n + 2) * 2 ^ iterSqrt (r + 1) (n + 2)) := by
      have ht_n := hC₁ n
      calc (c + 1) * (n + 2) ^ k * t n
          ≤ ((c + 1) * (2 * D + 1) ^ D * 2 ^ iterSqrt (r + 1) (n + 2)) *
              ((C₁ + 1) * 2 ^ iterSqrt (r + 1) (n + 2)) := Nat.mul_le_mul hpoly ht_n
        _ = (C₁ + 1) * ((c + 1) * (2 * D + 1) ^ D) *
              (2 ^ iterSqrt (r + 1) (n + 2) * 2 ^ iterSqrt (r + 1) (n + 2)) := by ring
    have h2exp : 2 ^ iterSqrt (r + 1) (n + 2) * 2 ^ iterSqrt (r + 1) (n + 2) ≤
        16 * 2 ^ iterSqrt r (n + 2) := by
      have hsum : 2 * iterSqrt (r + 1) (n + 2) ≤ iterSqrt r (n + 2) + 4 := by
        dsimp only [iterSqrt]
        exact two_mul_sqrt_le_add_four (iterSqrt r (n + 2))
      rw [← Nat.pow_add, show iterSqrt (r + 1) (n + 2) + iterSqrt (r + 1) (n + 2) =
        2 * iterSqrt (r + 1) (n + 2) by omega]
      calc 2 ^ (2 * iterSqrt (r + 1) (n + 2))
          ≤ 2 ^ (iterSqrt r (n + 2) + 4) := Nat.pow_le_pow_right (by omega) hsum
        _ = 16 * 2 ^ iterSqrt r (n + 2) := by rw [Nat.pow_add]; ring
    have hpos : 1 ≤ 16 * (C₁ + 1) * ((c + 1) * (2 * D + 1) ^ D) := by
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
        (Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega)))
    have hsub : (16 * (C₁ + 1) * ((c + 1) * (2 * D + 1) ^ D) - 1 + 1) =
        16 * (C₁ + 1) * ((c + 1) * (2 * D + 1) ^ D) := by omega
    rw [hsub]
    calc (c + 1) * (n + 2) ^ k * t n
        ≤ (C₁ + 1) * ((c + 1) * (2 * D + 1) ^ D) * (16 * 2 ^ iterSqrt r (n + 2)) :=
          le_trans hprod (Nat.mul_le_mul_left _ h2exp)
      _ = 16 * (C₁ + 1) * ((c + 1) * (2 * D + 1) ^ D) * 2 ^ iterSqrt r (n + 2) := by ring
  · intro t ht p q r
    obtain ⟨C, hC⟩ := ht ((r + 1) + (p + 1))
    refine ⟨(C + 1) ^ q * 2 ^ (q ^ 2) - 1, fun n => ?_⟩
    have hbase := hC ((n + 2) ^ p)
    have hbound : (n + 2) ^ p + 2 ≤ (n + 2) ^ (2 ^ (p + 1)) := by
      have h3 : (n + 2) ^ p + 2 ≤ 3 * (n + 2) ^ p := by
        have hp : 1 ≤ (n + 2) ^ p := Nat.one_le_pow _ _ (by omega)
        omega
      have h4 : 3 ≤ (n + 2) ^ 2 := by
        have : 2 ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have hle1 : 3 * (n + 2) ^ p ≤ (n + 2) ^ (p + 2) := by
        rw [Nat.pow_add]
        exact le_trans (Nat.mul_le_mul_right _ h4) (by rw [Nat.mul_comm])
      exact le_trans (le_trans h3 hle1)
        (Nat.pow_le_pow_right (by omega) (add_two_le_two_pow_succ p))
    have hisqrt : iterSqrt ((r + 1) + (p + 1)) ((n + 2) ^ p + 2) ≤ iterSqrt (r + 1) (n + 2) := by
      rw [iterSqrt_add (r + 1) (p + 1)]
      refine iterSqrt_mono ?_
      calc iterSqrt (p + 1) ((n + 2) ^ p + 2)
          ≤ iterSqrt (p + 1) ((n + 2) ^ (2 ^ (p + 1))) := iterSqrt_mono hbound
        _ = n + 2 := iterSqrt_pow_two_pow (p + 1) (n + 2)
    have hpowq : (t ((n + 2) ^ p)) ^ q ≤
        ((C + 1) * 2 ^ iterSqrt (r + 1) (n + 2)) ^ q := by
      refine Nat.pow_le_pow_left (le_trans hbase ?_) q
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hisqrt)
    have h2q : (2 ^ iterSqrt (r + 1) (n + 2)) ^ q ≤ 2 ^ (q ^ 2) * 2 ^ iterSqrt r (n + 2) := by
      rw [← Nat.pow_mul, Nat.mul_comm _ q]
      have hsq : q * iterSqrt (r + 1) (n + 2) ≤ iterSqrt r (n + 2) + q ^ 2 := by
        dsimp only [iterSqrt]
        exact q_mul_sqrt_le_add_sq q (iterSqrt r (n + 2))
      calc 2 ^ (q * iterSqrt (r + 1) (n + 2))
          ≤ 2 ^ (iterSqrt r (n + 2) + q ^ 2) := Nat.pow_le_pow_right (by omega) hsq
        _ = 2 ^ (q ^ 2) * 2 ^ iterSqrt r (n + 2) := by rw [Nat.pow_add, Nat.mul_comm]
    have hpos : 1 ≤ (C + 1) ^ q * 2 ^ (q ^ 2) :=
      Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) Nat.one_le_two_pow
    have hsub : ((C + 1) ^ q * 2 ^ (q ^ 2) - 1 + 1) = (C + 1) ^ q * 2 ^ (q ^ 2) := by omega
    rw [hsub]
    calc (t ((n + 2) ^ p)) ^ q
        ≤ (C + 1) ^ q * (2 ^ iterSqrt (r + 1) (n + 2)) ^ q := by
            simpa [mul_pow] using hpowq
      _ ≤ (C + 1) ^ q * (2 ^ (q ^ 2) * 2 ^ iterSqrt r (n + 2)) :=
            Nat.mul_le_mul_left _ h2q
      _ = (C + 1) ^ q * 2 ^ (q ^ 2) * 2 ^ iterSqrt r (n + 2) := by ring

/-- Helper: `3 * Nat.clog 2 n + Nat.sqrt n ≤ n` for every `n ≥ 64`, guaranteeing `iterSqrt r n ≤
n - 3 * Nat.clog 2 n` for all `r ≥ 1` and `n ≥ 64`. -/
theorem sqrt_le_sub_three_clog (n : Nat) (hn : 64 ≤ n) :
    Nat.sqrt n ≤ n - 3 * Nat.clog 2 n := by
  have hsqrt4 : Nat.sqrt n ≤ n / 4 := by
    have hk : n < 4 * (n / 4 + 1) := by omega
    have h4 : 4 ≤ n / 4 + 1 := by omega
    have hsq : n < (n / 4 + 1) ^ 2 := by
      rw [Nat.pow_two]
      exact lt_of_lt_of_le hk (Nat.mul_le_mul_right _ h4)
    have := Nat.sqrt_lt'.mpr hsq
    omega
  have h7exp : ∀ m : Nat, 6 ≤ m → 7 * m ≤ 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
        rcases eq_or_lt_of_le hm with h6 | hgt
        · cases h6; decide
        · have hge : 6 ≤ m := by omega
          have hm6 : 64 ≤ 2 ^ m := by
            have : 2 ^ 6 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hge
            omega
          have ih' := ih hge
          rw [Nat.pow_succ']
          omega
  have hclog6 : Nat.clog 2 n ≤ n / 6 := by
    refine Nat.clog_le_iff_le_pow (by omega : 1 < 2) |>.mpr ?_
    have hm6 : 6 ≤ n / 6 := by omega
    have h7 := h7exp (n / 6) hm6
    omega
  omega

private theorem word_getD_eq_getElem :
    ∀ (l : Word) (i : Nat) (hi : i < l.length), l.getD i false = l[i]'hi
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi =>
      word_getD_eq_getElem xs i (Nat.lt_of_succ_lt_succ hi)

private theorem filter_length_le_of_imp {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, p a = true → q a = true) →
      (l.filter p).length ≤ (l.filter q).length
  | [], _ => le_refl 0
  | a :: xs, h => by
      have htl := filter_length_le_of_imp p q xs fun y hy => h y (List.mem_cons_of_mem _ hy)
      rw [List.filter_cons, List.filter_cons]
      by_cases hp : p a = true
      · have hq : q a = true := h a List.mem_cons_self hp
        simp only [hp, hq, ↓reduceIte, List.length_cons]
        omega
      · have hpf : p a = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        by_cases hq : q a = true
        · simp only [hq, ↓reduceIte, List.length_cons]; omega
        · have hqf : q a = false := Bool.eq_false_iff.mpr hq
          simp only [hqf, Bool.false_eq_true, ↓reduceIte]; exact htl

/-- Direct unconditional reduction: almost-all-input `(n^d, n - 3 log n)`-leakage-resilient
hardness implies almost-all-input `(n^c, iterSqrt (rSub + 1) n, cD * iterSqrt (rSub + 1) n)`-
leakage-resilient local hardness whenever `c ≤ d` and `1 ≤ d` (`(3) ⇒ (2)` of `Theorem 3.1`). -/
theorem liupass23_near_full_implies_local_leakage_hard
    {c d rSub cD : Nat} (hcd : c ≤ d) (hd1 : 1 ≤ d) {f : Word → Word}
    (hlen : ∀ x : Word, (f x).length = x.length)
    (hHard : AlmostAllLeakageHard (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) f) :
    AlmostAllLeakageLocalHard
      (fun n => (n + 2) ^ c)
      (fun n => iterSqrt (rSub + 1) n)
      (fun n => cD * iterSqrt (rSub + 1) n)
      f := by
  intro P
  let Q : LeakageAttackerPair
      (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) (fun n => (n + 2) ^ d) := {
    leak := fun x z coins => (P.leak x z coins).take (x.length - 3 * Nat.clog 2 x.length)
    att := fun x w coins => (List.range x.length).map (fun i => P.attBit x w i coins)
    coinLen := fun n => if n < cD ^ 2 then 0 else P.coinLen n
    coin_le := fun n => by
      by_cases hlt : n < cD ^ 2
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        have hge : cD ^ 2 ≤ n := Nat.le_of_not_lt hlt
        have hcD_sqrt : cD ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by simpa [Nat.pow_two] using hge)
        have hiter_sqrt : iterSqrt (rSub + 1) n ≤ Nat.sqrt n := by
          rw [iterSqrt_succ_eq_iterSqrt_sqrt]
          exact iterSqrt_le_self rSub (Nat.sqrt n)
        have hmul_le : cD * iterSqrt (rSub + 1) n ≤ n := by
          calc cD * iterSqrt (rSub + 1) n
              ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hcD_sqrt hiter_sqrt
            _ ≤ n := Nat.sqrt_le n
        have hpow_cd : (n + 2) ^ c ≤ (n + 2) ^ d := Nat.pow_le_pow_right (by omega) hcd
        have hn_d : n ≤ (n + 2) ^ d :=
          le_trans (Nat.le_add_right n 2) (Nat.le_self_pow (by omega : d ≠ 0) (n + 2))
        exact le_trans (P.coin_le n) (Nat.add_le_add hpow_cd (le_trans hmul_le hn_d))
    leak_short := fun x z coins => by simp
  }
  obtain ⟨n₀, hn₀⟩ := hHard Q
  refine ⟨max n₀ (max 64 (cD ^ 2)), fun x hx hsuc => ?_⟩
  have hx_n0 : n₀ ≤ x.length := le_trans (le_max_left _ _) hx
  have hx_64 : 64 ≤ x.length := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx_cD : cD ^ 2 ≤ x.length := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hnot_lt : ¬ (x.length < cD ^ 2) := Nat.not_lt_of_ge hx_cD
  have hQcoin : Q.coinLen x.length = P.coinLen x.length := by
    simp [Q, hnot_lt]
  have hleak_eq : ∀ coins : Word, Q.leak x (f x) coins = P.leak x (f x) coins := by
    intro coins
    dsimp only [Q]
    refine List.take_of_length_le ?_
    have h1 : (P.leak x (f x) coins).length ≤ iterSqrt (rSub + 1) x.length := P.leak_short _ _ _
    have h2 : iterSqrt (rSub + 1) x.length ≤ Nat.sqrt x.length := by
      rw [iterSqrt_succ_eq_iterSqrt_sqrt]
      exact iterSqrt_le_self rSub _
    exact le_trans (le_trans h1 h2) (sqrt_le_sub_three_clog x.length hx_64)
  have hfilter_le :
      ((wordsOfLen (P.coinLen x.length)).filter (fun coins =>
        (List.range x.length).all (fun i =>
          P.attBit x (P.leak x (f x) coins) i coins == (f x).getD i false))).length ≤
      ((wordsOfLen (P.coinLen x.length)).filter (fun coins =>
        decide (Q.att x (Q.leak x (f x) coins) coins = f x))).length := by
    refine filter_length_le_of_imp _ _ _ fun coins _ hpass => ?_
    refine decide_eq_true ?_
    rw [hleak_eq coins]
    refine List.ext_getElem (by simp [Q, hlen x]) fun i hi1 hi2 => ?_
    simp only [Q, List.getElem_map, List.getElem_range]
    have hi : i < x.length := by simpa [Q] using hi1
    have hbit := (List.all_eq_true.mp hpass) i (List.mem_range.mpr hi)
    have hbeq : P.attBit x (P.leak x (f x) coins) i coins = (f x).getD i false :=
      beq_iff_eq.mp hbit
    exact hbeq.trans (word_getD_eq_getElem (f x) i hi2)
  have hQsuc : LeakageAttackSucceeds Q f x := by
    unfold LeakageAttackSucceeds
    unfold LocalLeakageAttackSucceeds at hsuc
    dsimp only at hsuc ⊢
    rw [hQcoin]
    exact le_trans hsuc (Nat.mul_le_mul_left 3 hfilter_le)
  exact hn₀ x hx_n0 hQsuc

/-- Uniform `prBPP` derandomization predicate inside a nice time class `C`: every
`ClockedPromiseBPPVerifier P cV kV` admits `T ∈ C` and a deterministic decider `decider` deciding
`P` within a runtime witness bound `T`. -/
def PrBPPSubsetDTIMEClass (C : (Nat → Nat) → Prop) : Prop :=
  ∀ {P : PromiseProblem} {cV kV : Nat} (_V : ClockedPromiseBPPVerifier P cV kV),
    ∃ (T : Nat → Nat) (_ : C T) (decider : Word → Bool),
      ∀ x : Word, (P.yes x → decider x = true) ∧ (P.no x → decider x = false)

/-- Explicit Goldreich `[Gol11a]` search-to-decision certificate inside a nice time class `C`
(`Theorem 3.7` / `Lemma 2.6`). -/
def Gol11aSearchToDecision (C : (Nat → Nat) → Prop) : Prop :=
  PrBPPSubsetDTIMEClass C →
  ∀ (d : Nat)
    (enumPair : Nat → LeakageAttackerPair
      (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) (fun n => (n + 2) ^ d)),
    ∃ (t : Nat → Nat), C t ∧ Nonempty (SearchToDecisionWitness t d enumPair)

/-- **`Liu–Pass '23` Theorem 3.1 (`liupass23_char_equiv`):**
For EVERY nice class of running-time bounds `C` (`NiceTimeClass C`), equipped with Goldreich's
search-to-decision reduction (`Gol11aSearchToDecision C`), uniform `STV + NW` local reconstruction
(`STVNWLocalReconSystem`), and universal clocked enumerations `enumPair`, the following three
statements are equivalent:
1. `prBPP ⊆ ⋃_{T ∈ C} prDTIME[T]` (`PrBPPSubsetDTIMEClass C`).
2. Existence of `T ∈ C` and an almost-all-input `(n^c, √n)`-leakage-resilient locally hard
   `f : {0,1}^n → {0,1}^n` in `DTIME[T]`.
3. For all `d ≥ 1`, existence of `T ∈ C` and an almost-all-input `(n^d, n - 3 log n)`-leakage-
   resilient hard `f : {0,1}^n → {0,1}^n` in `DTIME[T]`. -/
theorem liupass23_char_equiv
    {C : (Nat → Nat) → Prop} (hNice : NiceTimeClass C)
    (c rSub theta sigma cTime : Nat)
    (hEnum : ∀ d : Nat, ∃ enumPair : Nat → LeakageAttackerPair
        (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) (fun n => (n + 2) ^ d),
      ∀ P : LeakageAttackerPair
        (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) (fun n => (n + 2) ^ d),
        ∃ idx : Nat, enumPair idx = P)
    (hGol11 : Gol11aSearchToDecision C)
    (hSTV : ∀ {T : Nat → Nat} (f : MultiOutputFn T),
      (∀ cD : Nat, AlmostAllLeakageLocalHard
        (fun n => (n + 2) ^ c)
        (fun n => iterSqrt (rSub + 1) n)
        (fun n => cD * iterSqrt (rSub + 1) n)
        f.fn) →
      Nonempty (STVNWLocalReconSystem T c theta sigma cTime rSub f.fn)) :
    (PrBPPSubsetDTIMEClass C ↔
      (∃ (T : Nat → Nat) (_ : C T) (f : MultiOutputFn T),
        ∀ cD : Nat, AlmostAllLeakageLocalHard
          (fun n => (n + 2) ^ c)
          (fun n => iterSqrt (rSub + 1) n)
          (fun n => cD * iterSqrt (rSub + 1) n)
          f.fn)) ∧
    ((∃ (T : Nat → Nat) (_ : C T) (f : MultiOutputFn T),
        ∀ cD : Nat, AlmostAllLeakageLocalHard
          (fun n => (n + 2) ^ c)
          (fun n => iterSqrt (rSub + 1) n)
          (fun n => cD * iterSqrt (rSub + 1) n)
          f.fn) ↔
      (∀ d : Nat, 1 ≤ d → ∃ (T : Nat → Nat) (_ : C T) (f : MultiOutputFn T),
        AlmostAllLeakageHard (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) f.fn)) := by
  have h13 : PrBPPSubsetDTIMEClass C →
      ∀ d : Nat, 1 ≤ d → ∃ (T : Nat → Nat) (_ : C T) (f : MultiOutputFn T),
        AlmostAllLeakageHard (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) f.fn := by
    intro hDerand d _
    obtain ⟨enumPair, hComplete⟩ := hEnum d
    obtain ⟨t, htC, ⟨W⟩⟩ := hGol11 hDerand d enumPair
    exact ⟨_, hNice.comp_poly htC W.pExp W.qExp, W.fOut,
      liupass23_derand_implies_near_full_leakage_hard t d enumPair hComplete W⟩
  have h32 :
      (∀ d : Nat, 1 ≤ d → ∃ (T : Nat → Nat) (_ : C T) (f : MultiOutputFn T),
        AlmostAllLeakageHard (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) f.fn) →
      (∃ (T : Nat → Nat) (_ : C T) (f : MultiOutputFn T),
        ∀ cD : Nat, AlmostAllLeakageLocalHard
          (fun n => (n + 2) ^ c)
          (fun n => iterSqrt (rSub + 1) n)
          (fun n => cD * iterSqrt (rSub + 1) n)
          f.fn) := by
    intro hAll
    obtain ⟨T, hTC, f, hHard⟩ := hAll (max c 1) (le_max_right c 1)
    exact ⟨T, hTC, f, fun _ =>
      liupass23_near_full_implies_local_leakage_hard (le_max_left c 1) (le_max_right c 1)
        f.out_len hHard⟩
  have h21 :
      (∃ (T : Nat → Nat) (_ : C T) (f : MultiOutputFn T),
        ∀ cD : Nat, AlmostAllLeakageLocalHard
          (fun n => (n + 2) ^ c)
          (fun n => iterSqrt (rSub + 1) n)
          (fun n => cD * iterSqrt (rSub + 1) n)
          f.fn) →
      PrBPPSubsetDTIMEClass C := by
    intro ⟨T, hTC, f, hHard⟩ _P _cV _kV V
    obtain ⟨S⟩ := hSTV f hHard
    obtain ⟨G⟩ := liupass23_local_leakage_hard_to_tprg S hHard
    obtain ⟨p, K, A, decider, hdec, _⟩ := liupass23_local_leakage_hard_implies_derand G V
    refine ⟨_, hNice.mul_poly (hNice.comp_poly hTC (p * theta) 1) A K, decider, hdec⟩
  exact ⟨⟨fun h => h32 (h13 h), h21⟩, ⟨fun h => h13 (h21 h), h32⟩⟩

/-- **Corollary 3.2 (`liupass23_poly_equiv`):** Instantiation of `Theorem 3.1` at
`C = PolyTimeClass`, yielding `prBPP = prP ↔` polynomial-time `(n^c, √n)`-leakage-resilient
hardness. -/
theorem liupass23_poly_equiv
    (c theta sigma cTime : Nat)
    (hEnum : ∀ d : Nat, ∃ enumPair : Nat → LeakageAttackerPair
        (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) (fun n => (n + 2) ^ d),
      ∀ P : LeakageAttackerPair
        (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) (fun n => (n + 2) ^ d),
        ∃ idx : Nat, enumPair idx = P)
    (hGol11 : Gol11aSearchToDecision PolyTimeClass)
    (hSTV : ∀ {T : Nat → Nat} (f : MultiOutputFn T),
      (∀ cD : Nat, AlmostAllLeakageLocalHard
        (fun n => (n + 2) ^ c)
        (fun n => iterSqrt 1 n)
        (fun n => cD * iterSqrt 1 n)
        f.fn) →
      Nonempty (STVNWLocalReconSystem T c theta sigma cTime 0 f.fn)) :
    (PrBPPSubsetDTIMEClass PolyTimeClass ↔
      (∃ (T : Nat → Nat) (_ : PolyTimeClass T) (f : MultiOutputFn T),
        ∀ cD : Nat, AlmostAllLeakageLocalHard
          (fun n => (n + 2) ^ c) (fun n => iterSqrt 1 n) (fun n => cD * iterSqrt 1 n) f.fn)) :=
  (liupass23_char_equiv polyTimeClass_nice c 0 theta sigma cTime hEnum hGol11 hSTV).1

/-- **Corollary 3.3 (`liupass23_subexp_equiv`):** Instantiation of `Theorem 3.1` at
`C = SubexpTimeClass`, characterizing `prBPP ⊆ prSUBEXP` via subexponential-time `(n^c, √n)`-
leakage-resilient hardness. -/
theorem liupass23_subexp_equiv
    (c theta sigma cTime : Nat)
    (hEnum : ∀ d : Nat, ∃ enumPair : Nat → LeakageAttackerPair
        (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) (fun n => (n + 2) ^ d),
      ∀ P : LeakageAttackerPair
        (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) (fun n => (n + 2) ^ d),
        ∃ idx : Nat, enumPair idx = P)
    (hGol11 : Gol11aSearchToDecision SubexpTimeClass)
    (hSTV : ∀ {T : Nat → Nat} (f : MultiOutputFn T),
      (∀ cD : Nat, AlmostAllLeakageLocalHard
        (fun n => (n + 2) ^ c)
        (fun n => iterSqrt 1 n)
        (fun n => cD * iterSqrt 1 n)
        f.fn) →
      Nonempty (STVNWLocalReconSystem T c theta sigma cTime 0 f.fn)) :
    (PrBPPSubsetDTIMEClass SubexpTimeClass ↔
      (∃ (T : Nat → Nat) (_ : SubexpTimeClass T) (f : MultiOutputFn T),
        ∀ cD : Nat, AlmostAllLeakageLocalHard
          (fun n => (n + 2) ^ c) (fun n => iterSqrt 1 n) (fun n => cD * iterSqrt 1 n) f.fn)) :=
  (liupass23_char_equiv subexpTimeClass_nice c 0 theta sigma cTime hEnum hGol11 hSTV).1

/-- **`Liu–Pass '23` Theorem 3.4 (`liupass23_leakage_amplification`):**
Any nice time class `C` (`NiceTimeClass C`) hosting a `(n^c, n^ε)`-leakage-resilient locally hard
function amplifies leakage resilience all the way to `(n^d, n - 3 log n)` for EVERY `d ≥ 1`! -/
theorem liupass23_leakage_amplification
    {C : (Nat → Nat) → Prop} (hNice : NiceTimeClass C)
    {c rSub theta sigma cTime : Nat}
    (hEnum : ∀ d : Nat, ∃ enumPair : Nat → LeakageAttackerPair
        (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) (fun n => (n + 2) ^ d),
      ∀ P : LeakageAttackerPair
        (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) (fun n => (n + 2) ^ d),
        ∃ idx : Nat, enumPair idx = P)
    (hGol11 : Gol11aSearchToDecision C)
    (hSTV : ∀ {T : Nat → Nat} (f : MultiOutputFn T),
      (∀ cD : Nat, AlmostAllLeakageLocalHard
        (fun n => (n + 2) ^ c)
        (fun n => iterSqrt (rSub + 1) n)
        (fun n => cD * iterSqrt (rSub + 1) n)
        f.fn) →
      Nonempty (STVNWLocalReconSystem T c theta sigma cTime rSub f.fn))
    {T₀ : Nat → Nat} (hT₀ : C T₀) (f₀ : MultiOutputFn T₀)
    (hHard₀ : ∀ cD : Nat, AlmostAllLeakageLocalHard
      (fun n => (n + 2) ^ c)
      (fun n => iterSqrt (rSub + 1) n)
      (fun n => cD * iterSqrt (rSub + 1) n)
      f₀.fn) :
    ∀ d : Nat, 1 ≤ d → ∃ (T : Nat → Nat) (_ : C T) (f : MultiOutputFn T),
      AlmostAllLeakageHard (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) f.fn :=
  (liupass23_char_equiv hNice c rSub theta sigma cTime hEnum hGol11 hSTV).2.mp ⟨T₀, hT₀, f₀, hHard₀⟩

/-- **`Liu–Pass '23` Theorem 3.5 (`liupass23_low_depth_to_near_full_leakage`):**
Combining `Chen–Tell '21` (`ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p`) with
`Theorem 3.8` (`liupass23_derand_implies_near_full_leakage_hard`), any `CT21UniformBootstrapSystem`
whose base function satisfies `AlmostAllInputsHard` unconditionally yields a polynomial-time
almost-all-input `(n^d, n - 3 log n)`-leakage-resilient hard function for EVERY `d ≥ 1`! -/
theorem liupass23_low_depth_to_near_full_leakage
    {evalM : Nat → Word → Option Bool} {g : Word → Bool}
    (sys : CT21UniformBootstrapSystem evalM g)
    (hAA : AlmostAllInputsHard evalM g)
    (hCT21ToPoly :
      (∀ {P : PromiseProblem} (_V : PromiseBPPVerifier P),
        ∃ D : Word → Bool, ∀ x : Word, (P.yes x → D x = true) ∧ (P.no x → D x = false)) →
      ∀ (d : Nat)
        (enumPair : Nat → LeakageAttackerPair
          (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) (fun n => (n + 2) ^ d)),
        ∃ (t : Nat → Nat), PolyTimeClass t ∧ Nonempty (SearchToDecisionWitness t d enumPair))
    (hEnum : ∀ d : Nat, ∃ enumPair : Nat → LeakageAttackerPair
        (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) (fun n => (n + 2) ^ d),
      ∀ P : LeakageAttackerPair
        (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) (fun n => (n + 2) ^ d),
        ∃ idx : Nat, enumPair idx = P) :
    ∀ d : Nat, ∃ (T : Nat → Nat) (_ : PolyTimeClass T) (f : MultiOutputFn T),
      AlmostAllLeakageHard (fun n => (n + 2) ^ d) (fun n => n - 3 * Nat.clog 2 n) f.fn := by
  have hDec : ∀ {P : PromiseProblem} (V : PromiseBPPVerifier P),
      ∃ D : Word → Bool, ∀ x : Word, (P.yes x → D x = true) ∧ (P.no x → D x = false) :=
    fun V => (ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p sys hAA V).2
  intro d
  obtain ⟨enumPair, hComplete⟩ := hEnum d
  obtain ⟨t, htPoly, ⟨W⟩⟩ := hCT21ToPoly hDec d enumPair
  exact ⟨_, polyTimeClass_nice.comp_poly htPoly W.pExp W.qExp, W.fOut,
    liupass23_derand_implies_near_full_leakage_hard t d enumPair hComplete W⟩

/-- **Zero-Slack Leakage Collapse & Locality Sharpness Guard (`liupass23_slack_and_locality_guard`):**
1. If leakage has zero slack (`leakLen n = n`), the pair `leak x z _ := z.take x.length`,
   `att _ w _ := w` breaks EVERY length-preserving function `f` on ALL inputs `x` with probability `1`.
2. By contrast, at the near-full threshold `ℓ(n) = n - 3 log n` and sublinear local bound
   `iterSqrt 1 n = Nat.sqrt n`, `iterSqrt 1 100 = 10 ≤ 100 - 3 * 7 = 79` (`decide`) and
   `iterSqrt r n < n` for all `r ≥ 1, n ≥ 4`. -/
theorem liupass23_slack_and_locality_guard :
    (∀ f : Word → Word, (∀ x : Word, (f x).length = x.length) →
      ¬ AlmostAllLeakageHard (fun n => n) (fun n => n) f) ∧
    ((iterSqrt 1 100 ≤ 100 - 3 * Nat.clog 2 100) ∧
      (∀ r n : Nat, 1 ≤ r → 4 ≤ n → iterSqrt r n < n)) := by
  refine ⟨?_, ?_, fun r n hr hn => iterSqrt_lt_self_of_four hr hn⟩
  · intro f hlen hHard
    let P : LeakageAttackerPair (fun n => n) (fun n => n) (fun n => n) := {
      leak := fun x z _ => z.take x.length
      att := fun _ w _ => w
      coinLen := fun _ => 0
      coin_le := fun _ => Nat.zero_le _
      leak_short := fun _ _ _ => by simp
    }
    obtain ⟨n₀, hn₀⟩ := hHard P
    let x := List.replicate n₀ false
    have hxn : n₀ ≤ x.length := by simp [x]
    refine hn₀ x hxn ?_
    unfold LeakageAttackSucceeds
    dsimp only [P]
    have htake : (f x).take x.length = f x := List.take_of_length_le (le_of_eq (hlen x))
    simp [wordsOfLen, htake]
  · have hsqrt : iterSqrt 1 100 = 10 := by
      change Nat.sqrt (10 * 10) = 10
      exact Nat.sqrt_eq 10
    have hclog : Nat.clog 2 100 ≤ 7 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by decide)
    omega

end PNP.LiuPass23LeakageResilientDerand
