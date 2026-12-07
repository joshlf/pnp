/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under the MIT and Apache 2.0 licenses as described in the file LICENSE-MIT and LICENSE-APACHE.
-/
import PNP.BFS09NExpAndMAExpAdviceLBCore

/-!
# Buhrman–Fortnow–Santhanam (ICALP 2009): `BPEXP` Advice Bounds and Relativized `i.o.` Barrier

This module formalizes the remaining two main pillars of Buhrman, Fortnow, and Santhanam
(*Unconditional Lower Bounds against Advice*, ICALP 2009, LNCS 5555, pp. 195–209):

1. **Sub-Polynomial Advice (`n^{o(1)}`) and `BPEXP` Lower Bounds (BFS09 Theorem 3):**
   - `SubPolyAdvice a` (`∀ k ≥ 1, ∃ N₀, ∀ n ≥ N₀, a n ^ k ≤ n`), with proved concrete witnesses
     for constant, `Nat.log2`, and `(Nat.log2 n) ^ 2` advice functions.
   - Unconditional deterministic-vs-probabilistic fixed-polynomial separation
     `dtime_not_in_bptime_subpoly_advice` and unconditional win-win split
     `bfs09_bpexp_win_win_split`.
   - `bfs09_bpexp_not_in_bpp_subpoly_advice`: given the explicit instance-checker collapse bridge
     `ExpInstanceCheckerCollapse a` (BFS09 Section 3 / Babai–Fortnow–Nisan–Wigderson), every
     sub-polynomial advice bound `a` satisfies `BPEXP ⊄ BPP / a`.
2. **Relativized Almost-Everywhere Barrier (BFS09 Theorem 4 — 100% Unconditional):**
   - `bfs09BarrierOracle : Word → Bool`, constructed explicitly by stage-by-stage monotone closure
     across a super-exponentially spaced length tower `stageLen s`, encoding every `NEXP^A`
     language into single-query tags at infinitely many lengths while freezing accepting traces so
     later additions never disturb earlier witnesses.
   - `bfs09_relativized_nexp_in_io_np`: proves unconditionally that
     `∃ A : Word → Bool, ∀ L : Word → Bool, InNEXPOracle A L → InIONPOracle A L`,
     establishing why relativizing techniques cannot upgrade BFS09's advice separations to
     almost-everywhere (`a.e.`) lower bounds.
-/

namespace PNP.BFS09BPExpAndOracleBarrierTheorem

open PNP.BFS09AdviceHierarchyCore
open PNP.BFS09NExpAndMAExpAdviceLBCore

/-! ## Section 1: Sub-Polynomial Advice (`n^{o(1)}`) and `BPEXP` Lower Bounds -/

/-- A function `a : Nat → Nat` is sub-polynomial (`a(n) = n^{o(1)}`) if for every positive integer
exponent `k ≥ 1`, eventually `a(n)^k ≤ n`. -/
def SubPolyAdvice (a : Nat → Nat) : Prop :=
  ∀ k : Nat, 1 ≤ k → ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → a n ^ k ≤ n

/-- Every constant advice function is sub-polynomial. -/
theorem subPolyAdvice_const (c : Nat) : SubPolyAdvice (fun _ => c) := by
  intro k _
  exact ⟨c ^ k, fun _ hn => hn⟩

/-- Elementary binary logarithm bound: `2 ^ Nat.log2 n ≤ n` for every `n ≥ 1`. -/
theorem two_pow_log2_le : ∀ n : Nat, 1 ≤ n → 2 ^ Nat.log2 n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h2 : n < 2
    · have h1 : n = 1 := by omega
      subst h1; decide
    · have hge2 : 2 ≤ n := by omega
      rw [Nat.log2_def]
      simp only [hge2, ↓reduceIte, Nat.pow_succ]
      have hsub := ih (n / 2) (by omega) (by omega)
      omega

/-- Logarithmic advice `Nat.log2` is sub-polynomial (`log₂ n = n^{o(1)}`). -/
theorem subPolyAdvice_log2 : SubPolyAdvice Nat.log2 := by
  intro k hk
  rcases exists_shiftedPow_lt_two_pow k with ⟨M₀, hM₀⟩
  refine ⟨max (M₀ ^ k) 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hnM : M₀ ^ k ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  by_cases hlt : Nat.log2 n < M₀
  · exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt hlt) k) hnM
  · have hge : M₀ ≤ Nat.log2 n := by omega
    have hpow : Nat.log2 n ^ k ≤ (Nat.log2 n + 2) ^ k := Nat.pow_le_pow_left (by omega) k
    have hexp : (Nat.log2 n + 2) ^ k + 1 ≤ 2 ^ Nat.log2 n := hM₀ (Nat.log2 n) hge
    have hlog := two_pow_log2_le n hn1
    omega

/-- Polylogarithmic advice `(Nat.log2 n) ^ 2` is sub-polynomial. -/
theorem subPolyAdvice_log2_sq : SubPolyAdvice (fun n => (Nat.log2 n) ^ 2) := by
  intro k hk
  rcases subPolyAdvice_log2 (2 * k) (by omega) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn => ?_⟩
  have h1 := hN₀ n hn
  rw [← Nat.pow_mul]
  exact h1

/-- Every sub-polynomial advice function is eventually bounded by `n` (taking `k = 1`). -/
theorem subPolyAdvice_eventually_le_id {a : Nat → Nat} (ha : SubPolyAdvice a) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → a n ≤ n := by
  rcases ha 1 (by omega) with ⟨N₀, hN₀⟩
  exact ⟨N₀, fun n hn => by simpa using hN₀ n hn⟩

/-- Unconditional deterministic-vs-probabilistic separation against any sub-polynomial advice `a`:
for every exponent `k ≥ 1`, there exists a language in `DTIME(2^{(n+2)^{k+3}})` (hence in `EXP`
and `BPEXP`) that cannot be decided in `BPTIME(c * (n+1)^k) / a(n)`. -/
theorem dtime_not_in_bptime_subpoly_advice {a : Nat → Nat} (ha : SubPolyAdvice a)
    (c k : Nat) (hk : 1 ≤ k) :
    ∃ L : Word → Bool,
      InDTIME (fun n => 2 ^ ((n + 2) ^ (k + 3))) L ∧
      ¬ InBPTIMEAdvice (fun n => c * (n + 1) ^ k) a L := by
  rcases subPolyAdvice_eventually_le_id ha with ⟨N₀, hN₀⟩
  let K := max (2 * c + 3) (N₀ + 1)
  let L := dtimeAdviceDiagLang (.expPow (k + 1)) (.shiftedPow (k + 1))
  refine ⟨L, dtimeAdviceDiagLang_in_dtime (k + 1) (by omega), ?_⟩
  intro hBP
  have hDT := inBPTIMEAdvice_subset_inDTIMEAdvice_exp (.poly c k) hBP
  rcases hDT with ⟨p, adv, hadv, hspec⟩
  let adv' : Nat → Word := fun n => if n < N₀ then [] else adv n
  let tbl := finitePatchTable L N₀
  let p' : BFS09Prog := .patchFinite N₀ tbl p
  have hDT_K : InDTIMEAdvice (fun n => 2 ^ (K * (n + 2) ^ k)) (fun n => K * (n + 2) ^ k) L := by
    refine ⟨p', adv', ?_, ?_⟩
    · intro n
      by_cases hlt : n < N₀
      · simp [adv', hlt]
      · simp only [adv', hlt, ↓reduceIte]
        have h1 : (adv n).length ≤ a n := hadv n
        have h2 : a n ≤ n := hN₀ n (by omega)
        have h3 : n ≤ (n + 2) ^ k :=
          Nat.le_trans (by omega : n ≤ n + 2)
            (Nat.le_self_pow (by omega : k ≠ 0) (n + 2))
        have hK1 : 1 ≤ K := by omega
        have h4 : (n + 2) ^ k ≤ K * (n + 2) ^ k := by
          calc
            (n + 2) ^ k = 1 * (n + 2) ^ k := (Nat.one_mul _).symm
            _ ≤ K * (n + 2) ^ k := Nat.mul_le_mul_right _ hK1
        omega
    · intro x
      have hne : 2 ^ (K * (x.length + 2) ^ k) ≠ 0 := by
        have := Nat.pow_pos (a := 2) (n := K * (x.length + 2) ^ k) (by omega); omega
      by_cases hlt : x.length < N₀
      · have htbl : tbl.length + 1 ≤ 2 ^ (K * (x.length + 2) ^ k) := by
          have htlen : tbl.length < 2 ^ (N₀ + 1) := by
            dsimp only [tbl, finitePatchTable]
            cases N₀ with
            | zero => simp
            | succ k₀ =>
              rw [List.length_map]
              have h1 := wordsUpTo_length_lt k₀
              have h2 : 2 ^ (k₀ + 1) ≤ 2 ^ (k₀ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
              omega
          have hpow1 : N₀ + 1 ≤ K := Nat.le_max_right _ _
          have hpow2 : 1 ≤ (x.length + 2) ^ k := Nat.pow_pos (by omega)
          have hpow3 : K ≤ K * (x.length + 2) ^ k := by
            calc
              K = K * 1 := (Nat.mul_one K).symm
              _ ≤ K * (x.length + 2) ^ k := Nat.mul_le_mul_left K hpow2
          have hpow4 : 2 ^ (N₀ + 1) ≤ 2 ^ (K * (x.length + 2) ^ k) :=
            Nat.pow_le_pow_right (by omega) (Nat.le_trans hpow1 hpow3)
          omega
        unfold evalProg evalTrace; conv => lhs; unfold evalCore
        simp only [p', hne, ↓reduceDIte, hlt, ↓reduceIte, htbl]
        exact congrArg some (lookupTable_finitePatchTable L N₀ hlt)
      · have hfuel : 2 ^ (2 * evalTimeSpec (.poly c k) x.length + 3) + 1 ≤
            2 ^ (K * (x.length + 2) ^ k) := by
          dsimp only [evalTimeSpec]
          have h1 : (x.length + 1) ^ k ≤ (x.length + 2) ^ k :=
            Nat.pow_le_pow_left (by omega) k
          have h2 : 2 * (c * (x.length + 1) ^ k) ≤ (2 * c) * (x.length + 2) ^ k := by
            rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left (2 * c) h1
          have hpos : 2 ≤ (x.length + 2) ^ k := by
            have hstep : 2 ≤ x.length + 2 := by omega
            exact Nat.le_trans hstep (Nat.le_self_pow (by omega : k ≠ 0) (x.length + 2))
          have h3 : 2 * (c * (x.length + 1) ^ k) + 4 ≤ (2 * c + 3) * (x.length + 2) ^ k := by
            rw [Nat.add_mul]; omega
          have h4 : (2 * c + 3) * (x.length + 2) ^ k ≤ K * (x.length + 2) ^ k :=
            Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
          have h5 : 2 ^ (2 * (c * (x.length + 1) ^ k) + 4) ≤ 2 ^ (K * (x.length + 2) ^ k) :=
            Nat.pow_le_pow_right (by omega) (Nat.le_trans h3 h4)
          rw [Nat.pow_succ] at h5
          have hpos2 : 1 ≤ 2 ^ (2 * (c * (x.length + 1) ^ k) + 3) := Nat.pow_pos (by omega)
          omega
        unfold evalProg evalTrace; conv => lhs; unfold evalCore
        simp only [p', hne, ↓reduceDIte, hlt, ↓reduceIte, adv']
        have hspec_x := hspec x
        dsimp only at hspec_x
        exact evalProg_mono (by omega) (Nat.le_refl 0) hspec_x
  exact dtimeAdviceDiagLang_not_in_dtimeAdvice_const k K hDT_K

/-- Explicit collapse bridge `ExpInstanceCheckerCollapse a` capturing the BFS09 Section 3
instance-checker / Babai–Fortnow–Nisan–Wigderson win-win step: if `EXP ⊆ BPP / a` and
`BPEXP ⊆ BPP / a` with sub-polynomial advice `a`, then guessing and instance-checking `a` bits of
advice inside a single `BPEXP` universal machine collapses all of `EXP` into a single fixed
`BPTIME(c * (n + 1)^d) / a` level (with `(c, d)` independent of `L`). -/
structure ExpInstanceCheckerCollapse (a : Nat → Nat) : Prop where
  -- Fixed polynomial time bound `(c, d)` absorbing all of `EXP` into `BPTIME(c*(n+1)^d) / a`
  -- whenever both `EXP` and `BPEXP` lie in `BPP / a`.
  collapse_exp_to_fixed_bptime :
    (∀ L : Word → Bool, InEXP L → InBPPAdvice a L) →
    (∀ L : Word → Bool, InBPEXP L → InBPPAdvice a L) →
    ∃ c d : Nat, 1 ≤ d ∧ ∀ L : Word → Bool, InEXP L →
      InBPTIMEAdvice (fun n => c * (n + 1) ^ d) a L

/-- **BFS09 Main Theorem 3 (`bfs09_bpexp_not_in_bpp_subpoly_advice`):**
For every sub-polynomial advice function `a` (`SubPolyAdvice a`), given the explicit
instance-checker collapse bridge `ExpInstanceCheckerCollapse a`, there exists a language
`L ∈ InBPEXP` outside `InBPPAdvice a`. -/
theorem bfs09_bpexp_not_in_bpp_subpoly_advice (a : Nat → Nat) (ha : SubPolyAdvice a)
    (hBridge : ExpInstanceCheckerCollapse a) :
    ∃ L : Word → Bool, InBPEXP L ∧ ¬ InBPPAdvice a L := by
  exact Classical.byContradiction fun h => by
    have hBPEXP : ∀ L : Word → Bool, InBPEXP L → InBPPAdvice a L :=
      fun L hL => Classical.byContradiction fun hnot => h ⟨L, hL, hnot⟩
    have hEXP : ∀ L : Word → Bool, InEXP L → InBPPAdvice a L :=
      fun L hL => hBPEXP L (inEXP_implies_inBPEXP hL)
    rcases hBridge.collapse_exp_to_fixed_bptime hEXP hBPEXP with ⟨c, d, hd, hFixed⟩
    rcases dtime_not_in_bptime_subpoly_advice ha c d hd with ⟨L, hL_DT, hL_notBP⟩
    exact hL_notBP (hFixed L ⟨d + 3, hL_DT⟩)

/-- Unconditional win-win disjunction for `BPEXP` vs. `BPP / a` (zero external collapse hypotheses):
either `EXP ⊄ BPP / a` (yielding `BPEXP ⊄ BPP / a` directly via `InEXP ⊆ InBPEXP`), OR
`EXP ⊆ BPP / a`. -/
theorem bfs09_bpexp_win_win_split (a : Nat → Nat) :
    (∃ L : Word → Bool, InBPEXP L ∧ ¬ InBPPAdvice a L) ∨
    (∀ L : Word → Bool, InEXP L → InBPPAdvice a L) := by
  by_cases hEXP : ∀ L : Word → Bool, InEXP L → InBPPAdvice a L
  · exact Or.inr hEXP
  · left
    exact Classical.byContradiction fun hnot =>
      hEXP fun L hL => Classical.byContradiction fun hno =>
        hnot ⟨L, inEXP_implies_inBPEXP hL, hno⟩

/-! ## Section 2: Combinatorial Pigeonhole Helpers for Oracle Construction -/

/-- If `l₁` has no duplicates and every element of `l₁` lies in `l₂`, then
`l₁.length ≤ l₂.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ a ∈ l₁, a ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (by simp)
    have hsub' : ∀ b ∈ as, b ∈ l₂.erase a := by
      intro b hb
      have hne : b ≠ a := fun heq => hnd.1 (heq ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (hsub b (by simp [hb]))
    have ih := nodup_length_le_of_subset as (l₂.erase a) hnd.2 hsub'
    have hlen : (l₂.erase a).length = l₂.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha
    rw [List.length_cons]
    omega

/-- Pigeonhole principle on duplicate-free lists: if `l₁.Nodup` and `l₂.length < l₁.length`, then
some element of `l₁` is absent from `l₂`. -/
theorem exists_mem_not_mem_of_length_lt {α : Type} [DecidableEq α]
    {l₁ l₂ : List α} (hnd : l₁.Nodup) (hlt : l₂.length < l₁.length) :
    ∃ a ∈ l₁, a ∉ l₂ := by
  exact Classical.byContradiction fun h => by
    have hsub : ∀ a ∈ l₁, a ∈ l₂ := fun a ha =>
      Classical.byContradiction fun hnot => h ⟨a, ha, hnot⟩
    have hle := nodup_length_le_of_subset l₁ l₂ hnd hsub
    omega

/-- Tag encoding `[true, false] ++ x ++ y` used by `BFS09Prog.oracleTagCheck`. -/
def tagQuery (x y : Word) : Word :=
  [true, false] ++ x ++ y

/-- Length of `tagQuery x y`. -/
@[simp] theorem tagQuery_length (x y : Word) :
    (tagQuery x y).length = x.length + y.length + 2 := by
  simp [tagQuery]

/-- Injectivity of `tagQuery` on pairs `(x, y)` with fixed `x.length`. -/
theorem tagQuery_injective {x₁ y₁ x₂ y₂ : Word}
    (hx : x₁.length = x₂.length) (h : tagQuery x₁ y₁ = tagQuery x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  unfold tagQuery at h
  simp only [List.append_assoc] at h
  have h1 : x₁ ++ y₁ = x₂ ++ y₂ := List.append_cancel_left h
  exact List.append_inj h1 hx

/-! ## Section 3: Relativized Almost-Everywhere Barrier (`∃ A, NEXP^A ⊆ i.o.-NP^A`, BFS09 Theorem 4) -/

/-- Super-exponentially spaced stage input-length tower `stageLen s`.
At stage `s`, the machine `(decodeProg (stageProgCode s), stageExpDeg s)` runs in time
`T = 2 ^ ((stageLen s + 2) ^ (stageExpDeg s))` with `stageExpDeg s ≤ s`, so every query
asked at stage `s` has length `< T < stageLen (s + 1)`, strictly below all tags of stages `> s`. -/
def stageLen : Nat → Nat
  | 0 => 4
  | s + 1 => 2 ^ ((stageLen s + 2) ^ (s + 3)) + stageLen s + 4

/-- Program code handled at stage `s` (every `(e, k)` recurs at arbitrarily large stages). -/
def stageProgCode (s : Nat) : Nat :=
  unmixFst (unmixFst s)

/-- Time exponent `k` handled at stage `s` (always satisfies `stageExpDeg s ≤ s`). -/
def stageExpDeg (s : Nat) : Nat :=
  unmixSnd (unmixFst s)

/-- Witness / tag-suffix length `m = (n + 2) ^ (k + 2) + 2` matching `BFS09Prog.oracleTagCheck k`. -/
def stageWitLen (s : Nat) : Nat :=
  (stageLen s + 2) ^ (stageExpDeg s + 2) + 2

/-- Time, witness, and query budget `T = 2 ^ ((n + 2) ^ k)` at stage `s`. -/
def stageBudget (s : Nat) : Nat :=
  2 ^ ((stageLen s + 2) ^ stageExpDeg s)

/-- Total length of every oracle tag `[true, false] ++ x ++ y` added at stage `s`. -/
def stageTagLen (s : Nat) : Nat :=
  stageLen s + stageWitLen s + 2

/-- Every stage input length satisfies `4 ≤ stageLen s` and `s ≤ stageLen s`. -/
theorem stageLen_bounds : ∀ s : Nat, 4 ≤ stageLen s ∧ s ≤ stageLen s
  | 0 => by simp [stageLen]
  | s + 1 => by
    have ih := stageLen_bounds s
    have hpos : 1 ≤ 2 ^ ((stageLen s + 2) ^ (s + 3)) := Nat.pow_pos (by omega)
    simp only [stageLen]
    omega

/-- `stageExpDeg s ≤ s` for every stage `s`. -/
theorem stageExpDeg_le (s : Nat) : stageExpDeg s ≤ s :=
  Nat.le_trans (unmixSnd_le (unmixFst s)) (unmixFst_le s)

/-- Every `(e, k)` and threshold `N₀` is visited at some stage `s` with `N₀ ≤ stageLen s`. -/
theorem exists_stage_for_prog (e k N₀ : Nat) :
    ∃ s : Nat, N₀ ≤ stageLen s ∧ stageProgCode s = e ∧ stageExpDeg s = k := by
  refine ⟨mixNat (mixNat e k) N₀, ?_, ?_, ?_⟩
  · have h1 : N₀ ≤ mixNat (mixNat e k) N₀ := by
      have h := unmixSnd_le (mixNat (mixNat e k) N₀)
      rw [unmixSnd_mixNat] at h; exact h
    exact Nat.le_trans h1 (stageLen_bounds _).2
  · simp [stageProgCode, unmixFst_mixNat]
  · simp [stageExpDeg, unmixFst_mixNat, unmixSnd_mixNat]

/-- Stage budget isolation: `stageBudget s < stageLen (s + 1)`. -/
theorem stageBudget_lt_next_stageLen (s : Nat) : stageBudget s < stageLen (s + 1) := by
  dsimp only [stageBudget, stageLen]
  have hk : stageExpDeg s ≤ s + 3 := Nat.le_trans (stageExpDeg_le s) (by omega)
  have h1 : (stageLen s + 2) ^ stageExpDeg s ≤ (stageLen s + 2) ^ (s + 3) :=
    Nat.pow_le_pow_right (by omega) hk
  have h2 : 2 ^ ((stageLen s + 2) ^ stageExpDeg s) ≤ 2 ^ ((stageLen s + 2) ^ (s + 3)) :=
    Nat.pow_le_pow_right (by omega) h1
  omega

/-- Strict band separation: `stageLen s < stageTagLen s < stageLen (s + 1)`. -/
theorem stageTagLen_between (s : Nat) :
    stageLen s < stageTagLen s ∧ stageTagLen s < stageLen (s + 1) := by
  constructor
  · dsimp only [stageTagLen, stageWitLen]; omega
  · dsimp only [stageTagLen, stageWitLen, stageLen]
    have hk : stageExpDeg s + 2 ≤ s + 3 := by have := stageExpDeg_le s; omega
    have hpow : (stageLen s + 2) ^ (stageExpDeg s + 2) ≤ (stageLen s + 2) ^ (s + 3) :=
      Nat.pow_le_pow_right (by omega) hk
    have hlt : (stageLen s + 2) ^ (s + 3) < 2 ^ ((stageLen s + 2) ^ (s + 3)) :=
      lt_two_pow_self _
    -- Compare `(n + 2)^(k+2) + 4` against `2^((n+2)^(s+3)) + 4`: we need `+ 4` vs `+ 4`,
    -- wait: `stageTagLen s = stageLen s + (stageLen s + 2)^(k+2) + 4`, while
    -- `stageLen (s+1) = 2^((stageLen s + 2)^(s+3)) + stageLen s + 4`.
    omega

/-- `stageLen` is strictly monotone in `s`. -/
theorem stageLen_strictMono : ∀ {s₁ s₂ : Nat}, s₁ < s₂ → stageLen s₁ < stageLen s₂ := by
  intro s₁ s₂ hlt
  induction s₂ with
  | zero => omega
  | succ s₂ ih =>
    have hstep : stageLen s₂ < stageLen (s₂ + 1) :=
      Nat.lt_trans (stageTagLen_between s₂).1 (stageTagLen_between s₂).2
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | rfl
    · exact Nat.lt_trans (ih h1) hstep
    · exact hstep

/-- `stageTagLen` is strictly monotone in `s`. -/
theorem stageTagLen_strictMono {s₁ s₂ : Nat} (hlt : s₁ < s₂) :
    stageTagLen s₁ < stageTagLen s₂ := by
  have h1 : stageTagLen s₁ < stageLen (s₁ + 1) := (stageTagLen_between s₁).2
  have h2 : stageLen (s₁ + 1) ≤ stageLen s₂ := by
    rcases Nat.lt_or_eq_of_le hlt with hlt' | rfl
    · exact Nat.le_of_lt (stageLen_strictMono hlt')
    · exact Nat.le_refl _
  exact Nat.lt_trans (Nat.lt_of_lt_of_le h1 h2) (stageTagLen_between s₂).1

/-- Monotonicity of `stageLen` for `s₁ ≤ s₂`. -/
theorem stageLen_mono {s₁ s₂ : Nat} (hle : s₁ ≤ s₂) : stageLen s₁ ≤ stageLen s₂ := by
  rcases Nat.lt_or_eq_of_le hle with hlt | rfl
  · exact Nat.le_of_lt (stageLen_strictMono hlt)
  · exact Nat.le_refl _

/-- Key pigeonhole inequality within stage `s`:
`2 ^ (stageLen s) * stageBudget s < 2 ^ (stageWitLen s)`.
Thus even after freezing up to `stageBudget s` queries for every input `x` of length `stageLen s`,
strictly fewer than `2 ^ (stageWitLen s)` queries are frozen, leaving an unfrozen tag suffix `y`. -/
theorem stage_pigeonhole_bound (s : Nat) :
    2 ^ stageLen s * stageBudget s < 2 ^ stageWitLen s := by
  dsimp only [stageBudget, stageWitLen]
  rw [← Nat.pow_add]
  refine Nat.pow_lt_pow_right (by omega) ?_
  have hn : 4 ≤ stageLen s := (stageLen_bounds s).1
  let n := stageLen s
  let k := stageExpDeg s
  have hpow_ge : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
  have hsq : (n + 2) ^ (k + 2) = (n + 2) ^ k * (n + 2) * (n + 2) := by
    rw [Nat.pow_succ, Nat.pow_succ]
  have h2 : (n + 2) ^ k * (n + 2) * (n + 2) ≥ 2 * ((n + 2) ^ k * (n + 2)) := by
    have : 2 ≤ n + 2 := by omega
    calc
      2 * ((n + 2) ^ k * (n + 2)) = (n + 2) ^ k * (n + 2) * 2 := Nat.mul_comm _ _
      _ ≤ (n + 2) ^ k * (n + 2) * (n + 2) := Nat.mul_le_mul_left _ this
  have h3 : n + 2 ≤ (n + 2) ^ k * (n + 2) := by
    calc
      n + 2 = 1 * (n + 2) := (Nat.one_mul _).symm
      _ ≤ (n + 2) ^ k * (n + 2) := Nat.mul_le_mul_right _ hpow_ge
  have h4 : (n + 2) ^ k ≤ (n + 2) ^ k * (n + 2) := by
    calc
      (n + 2) ^ k = (n + 2) ^ k * 1 := (Nat.mul_one _).symm
      _ ≤ (n + 2) ^ k * (n + 2) := Nat.mul_le_mul_left _ (by omega)
  change n + (n + 2) ^ k < (n + 2) ^ (k + 2) + 2
  omega

/-- Mutable stage-closure state recording the encoded `(x, y)` tag pairs and the frozen query
list accumulated so far at stage `s`. -/
structure StageState where
  -- Encoded pairs `(x, y)` meaning `tagQuery x y` is added to the oracle at this stage.
  encoded : List (Word × Word)
  -- Queries frozen along chosen accepting traces for every encoded `x`.
  frozen : List Word

/-- Extend a base oracle `base` by setting `tagQuery xy.1 xy.2` to `true` for all `xy ∈ enc`. -/
def extendOracle (base : Word → Bool) (enc : List (Word × Word)) (q : Word) : Bool :=
  base q || enc.any (fun xy => q == tagQuery xy.1 xy.2)

/-- Single monotone-closure step at stage `s`: if some unencoded input `x` of length `stageLen s`
has an accepting witness `w` under `extendOracle base st.encoded`, freeze all queries on that
accepting trace, pick an unfrozen tag suffix `y` of length `stageWitLen s`, and record `(x, y)`. -/
def stageStep (s : Nat) (base : Word → Bool) (st : StageState) : StageState :=
  let n := stageLen s
  let p := decodeProg (stageProgCode s)
  let T := stageBudget s
  let m := stageWitLen s
  let O := extendOracle base st.encoded
  match (indexedWords n).find? (fun x =>
      !(st.encoded.any fun xy => xy.1 == x) &&
      (wordsUpTo T).any (fun w => (evalTrace O p x w [] [] T T).1 == some true)) with
  | none => st
  | some x =>
    match (wordsUpTo T).find? (fun w => (evalTrace O p x w [] [] T T).1 == some true) with
    | none => st
    | some w =>
      let qs := (evalTrace O p x w [] [] T T).2
      let newFrozen := qs ++ st.frozen
      match (wordsOfLen m).find? (fun y => !(newFrozen.contains (tagQuery x y))) with
      | none => st
      | some y => { encoded := (x, y) :: st.encoded, frozen := newFrozen }

/-- Iterate `stageStep s base` `iters` times starting from the empty state. -/
def stageIter (s : Nat) (base : Word → Bool) : Nat → StageState
  | 0 => { encoded := [], frozen := [] }
  | k + 1 => stageStep s base (stageIter s base k)

/-- Final fixed-point state for stage `s`, reached within `2 ^ stageLen s + 1` steps. -/
def stageFinal (s : Nat) (base : Word → Bool) : StageState :=
  stageIter s base (2 ^ stageLen s + 1)

/-- Prefix oracle accumulated through stages `0, ..., s - 1`. -/
def stageOracle : Nat → Word → Bool
  | 0 => emptyOracle
  | s + 1 => extendOracle (stageOracle s) (stageFinal s (stageOracle s)).encoded

/-- Locate the unique stage `s` whose tag length equals `len` (if any). Since `s < stageTagLen s`,
searching `List.range len` is complete. -/
def findStageForLen (len : Nat) : Option Nat :=
  (List.range len).find? fun s => stageTagLen s == len

/-- **The Explicit BFS09 Barrier Oracle (`bfs09BarrierOracle`):**
Computable oracle encoding every `NEXP^A` language into single-query `NP^A` tags at infinitely
many stage lengths `stageLen s`. -/
def bfs09BarrierOracle (q : Word) : Bool :=
  match findStageForLen q.length with
  | none => false
  | some s => stageOracle (s + 1) q

/-! ### Section 3.1: Stage-Closure Invariants and Fixed-Point Proof -/

/-- Structural and semantic invariant maintained by every iterate `stageIter s base k`. -/
def StageInv (s : Nat) (base : Word → Bool) (st : StageState) : Prop :=
  (∀ xy ∈ st.encoded, xy.1.length = stageLen s ∧ xy.2.length = stageWitLen s) ∧
  (st.encoded.map Prod.fst).Nodup ∧
  st.frozen.length ≤ st.encoded.length * stageBudget s ∧
  (∀ xy ∈ st.encoded,
    ∃ w : Word, w.length ≤ stageBudget s ∧
      (evalTrace (extendOracle base st.encoded) (decodeProg (stageProgCode s))
        xy.1 w [] [] (stageBudget s) (stageBudget s)).1 = some true ∧
      ∀ q ∈ (evalTrace (extendOracle base st.encoded) (decodeProg (stageProgCode s))
        xy.1 w [] [] (stageBudget s) (stageBudget s)).2, q ∈ st.frozen)

/-- Under `StageInv`, `st.encoded.length ≤ 2 ^ stageLen s`. -/
theorem stageInv_encoded_length_le {s : Nat} {base : Word → Bool} {st : StageState}
    (hinv : StageInv s base st) :
    st.encoded.length ≤ 2 ^ stageLen s := by
  have hsub : ∀ x ∈ st.encoded.map Prod.fst, x ∈ wordsOfLen (stageLen s) := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨xy, hxy, rfl⟩
    exact (mem_wordsOfLen_iff _ _).mpr (hinv.1 xy hxy).1
  have hle := nodup_length_le_of_subset (st.encoded.map Prod.fst) (wordsOfLen (stageLen s))
    hinv.2.1 hsub
  simpa [List.length_map, wordsOfLen_length] using hle

/-- If `x` has length `stageLen s` and is absent from `st.encoded.map Prod.fst`, then under
`StageInv` we have `st.encoded.length + 1 ≤ 2 ^ stageLen s`. -/
theorem stageInv_encoded_length_lt_of_fresh {s : Nat} {base : Word → Bool} {st : StageState}
    {x : Word} (hinv : StageInv s base st) (hxlen : x.length = stageLen s)
    (hfresh : x ∉ st.encoded.map Prod.fst) :
    st.encoded.length + 1 ≤ 2 ^ stageLen s := by
  have hnd : (x :: st.encoded.map Prod.fst).Nodup :=
    List.nodup_cons.mpr ⟨hfresh, hinv.2.1⟩
  have hsub : ∀ u ∈ x :: st.encoded.map Prod.fst, u ∈ wordsOfLen (stageLen s) := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact (mem_wordsOfLen_iff _ _).mpr hxlen
    · rw [List.mem_map] at hu'
      rcases hu' with ⟨xy, hxy, rfl⟩
      exact (mem_wordsOfLen_iff _ _).mpr (hinv.1 xy hxy).1
  have hle := nodup_length_le_of_subset (x :: st.encoded.map Prod.fst) (wordsOfLen (stageLen s))
    hnd hsub
  simpa [List.length_cons, List.length_map, wordsOfLen_length] using hle

/-- Extending `st.encoded` by `(x, y)` leaves `extendOracle` unchanged on every query
`q ≠ tagQuery x y`. -/
theorem extendOracle_cons_ne (base : Word → Bool) (enc : List (Word × Word))
    (x y q : Word) (hne : q ≠ tagQuery x y) :
    extendOracle base ((x, y) :: enc) q = extendOracle base enc q := by
  unfold extendOracle
  have hbeq : (q == tagQuery x y) = false := beq_false_of_ne hne
  simp [hbeq]

/-- `stageStep` preserves `StageInv`, and whenever some unencoded `x` of length `stageLen s` has
an accepting witness under `extendOracle base st.encoded`, `stageStep` strictly increases
`st.encoded.length` by `1`. -/
theorem stageStep_spec (s : Nat) (base : Word → Bool) (st : StageState)
    (hinv : StageInv s base st) :
    StageInv s base (stageStep s base st) ∧
    ((∃ x : Word, x.length = stageLen s ∧
        x ∉ st.encoded.map Prod.fst ∧
        ∃ w : Word, w.length ≤ stageBudget s ∧
          (evalTrace (extendOracle base st.encoded) (decodeProg (stageProgCode s))
            x w [] [] (stageBudget s) (stageBudget s)).1 = some true) →
      (stageStep s base st).encoded.length = st.encoded.length + 1) := by
  let n := stageLen s
  let p := decodeProg (stageProgCode s)
  let T := stageBudget s
  let m := stageWitLen s
  let O := extendOracle base st.encoded
  let predX : Word → Bool := fun x =>
    !(st.encoded.any fun xy => xy.1 == x) &&
    (wordsUpTo T).any (fun w => (evalTrace O p x w [] [] T T).1 == some true)
  cases hfx : (indexedWords n).find? predX with
  | none =>
    have hstep_eq : stageStep s base st = st := by
      unfold stageStep; dsimp only; rw [hfx]
    rw [hstep_eq]
    refine ⟨hinv, ?_⟩
    rintro ⟨x, hxlen, hfresh, w, hwle, hacc⟩
    have hx_mem : x ∈ indexedWords n := by
      unfold indexedWords
      rw [List.mem_map]
      refine ⟨idxOfWord x, List.mem_range.mpr ?_, ?_⟩
      · have hlt := idxOfWord_lt x; rw [hxlen] at hlt; exact hlt
      · dsimp only [n]; rw [← hxlen]; exact wordOfIdx_idxOfWord x
    have hpred_false : ¬ predX x = true := List.find?_eq_none.mp hfx x hx_mem
    have hnot_any : (st.encoded.any fun xy => xy.1 == x) = false := by
      cases h : st.encoded.any (fun xy => xy.1 == x) with
      | false => rfl
      | true =>
        rw [List.any_eq_true] at h
        rcases h with ⟨xy, hxy, hxeq⟩
        exact absurd (List.mem_map.mpr ⟨xy, hxy, beq_iff_eq.mp hxeq⟩) hfresh
    have hany_w : (wordsUpTo T).any (fun w => (evalTrace O p x w [] [] T T).1 == some true) =
        true := by
      rw [List.any_eq_true]
      exact ⟨w, (mem_wordsUpTo_iff T w).mpr hwle, beq_iff_eq.mpr hacc⟩
    have hpred_true : predX x = true := by
      dsimp only [predX]; rw [hnot_any, hany_w]; rfl
    exact absurd hpred_true hpred_false
  | some x =>
    have hx_mem : x ∈ indexedWords n := List.mem_of_find?_eq_some hfx
    have hx_pred : predX x = true := List.find?_some hfx
    have hx_len : x.length = n := by
      unfold indexedWords at hx_mem
      rw [List.mem_map] at hx_mem
      rcases hx_mem with ⟨i, _, rfl⟩
      exact wordOfIdx_length n i
    dsimp only [predX] at hx_pred
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hx_pred
    have hx_fresh : x ∉ st.encoded.map Prod.fst := by
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨xy, hxy, hxeq⟩
      have htrue : (st.encoded.any fun uv => uv.1 == x) = true :=
        List.any_eq_true.mpr ⟨xy, hxy, beq_iff_eq.mpr hxeq⟩
      rw [htrue] at hx_pred; cases hx_pred.1
    have hfw_ne_none : (wordsUpTo T).find?
        (fun w => (evalTrace O p x w [] [] T T).1 == some true) ≠ none := by
      intro hnone
      rcases List.any_eq_true.mp hx_pred.2 with ⟨w0, hw0, hacc0⟩
      have hff := List.find?_eq_none.mp hnone w0 hw0
      exact hff hacc0
    cases hfw : (wordsUpTo T).find?
        (fun w => (evalTrace O p x w [] [] T T).1 == some true) with
    | none => exact absurd hfw hfw_ne_none
    | some w =>
      have hw_mem : w ∈ wordsUpTo T := List.mem_of_find?_eq_some hfw
      have hw_le : w.length ≤ T := (mem_wordsUpTo_iff T w).mp hw_mem
      have hw_acc_b := List.find?_some hfw
      have hw_acc : (evalTrace O p x w [] [] T T).1 = some true := beq_iff_eq.mp hw_acc_b
      let qs := (evalTrace O p x w [] [] T T).2
      let newFrozen := qs ++ st.frozen
      have hqs_le : qs.length ≤ T :=
        (evalCore_queries_bound (fun _ q => O q) p x w [] [] [] 0 T T).2.1
      have hlen_lt : newFrozen.length < 2 ^ m := by
        have hst_lt : st.encoded.length + 1 ≤ 2 ^ n :=
          stageInv_encoded_length_lt_of_fresh hinv hx_len hx_fresh
        have hfr : newFrozen.length ≤ (st.encoded.length + 1) * T := by
          dsimp only [newFrozen]
          rw [List.length_append, Nat.succ_mul]
          have hfr0 : st.frozen.length ≤ st.encoded.length * T := hinv.2.2.1
          omega
        have hmul : (st.encoded.length + 1) * T ≤ 2 ^ n * T :=
          Nat.mul_le_mul_right T hst_lt
        exact Nat.lt_of_le_of_lt (Nat.le_trans hfr hmul) (stage_pigeonhole_bound s)
      have htags_nodup : ((wordsOfLen m).map (tagQuery x)).Nodup :=
        nodup_map_injective (fun y₁ y₂ heq => (tagQuery_injective rfl heq).2)
          (wordsOfLen_nodup m)
      have htags_len : ((wordsOfLen m).map (tagQuery x)).length = 2 ^ m := by
        rw [List.length_map, wordsOfLen_length]
      have hfy_ne_none : (wordsOfLen m).find?
          (fun y => !(newFrozen.contains (tagQuery x y))) ≠ none := by
        intro hnone
        rcases exists_mem_not_mem_of_length_lt (l₂ := newFrozen) htags_nodup
            (by rw [htags_len]; exact hlen_lt) with ⟨q0, hq0_mem, hq0_not⟩
        rw [List.mem_map] at hq0_mem
        rcases hq0_mem with ⟨y0, hy0, rfl⟩
        have hff := List.find?_eq_none.mp hnone y0 hy0
        exact hq0_not (by simpa using hff)
      cases hfy : (wordsOfLen m).find?
          (fun y => !(newFrozen.contains (tagQuery x y))) with
      | none => exact absurd hfy hfy_ne_none
      | some y =>
        have hy_mem : y ∈ wordsOfLen m := List.mem_of_find?_eq_some hfy
        have hy_len : y.length = m := (mem_wordsOfLen_iff m y).mp hy_mem
        have hy_not_frozen : tagQuery x y ∉ newFrozen := by
          have hpred := List.find?_some hfy
          rw [Bool.not_eq_true'] at hpred
          intro hmem
          have htrue : newFrozen.contains (tagQuery x y) = true := List.elem_iff.mpr hmem
          rw [htrue] at hpred; cases hpred
        have hstep_eq : stageStep s base st =
            { encoded := (x, y) :: st.encoded, frozen := newFrozen } := by
          unfold stageStep; dsimp only
          rw [hfx]; dsimp only; rw [hfw]; dsimp only; rw [hfy]
        rw [hstep_eq]
        refine ⟨?_, fun _ => rfl⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro uv huv
          rcases List.mem_cons.mp huv with rfl | huv'
          · exact ⟨hx_len, hy_len⟩
          · exact hinv.1 uv huv'
        · rw [List.map_cons, List.nodup_cons]
          exact ⟨hx_fresh, hinv.2.1⟩
        · dsimp only [newFrozen]
          rw [List.length_append, List.length_cons, Nat.succ_mul]
          have hfr0 : st.frozen.length ≤ st.encoded.length * T := hinv.2.2.1
          change qs.length + st.frozen.length ≤ st.encoded.length * T + T
          omega
        · intro uv huv
          let O' := extendOracle base ((x, y) :: st.encoded)
          rcases List.mem_cons.mp huv with rfl | huv'
          · have htrace_eq : evalTrace O p x w [] [] T T = evalTrace O' p x w [] [] T T := by
              refine evalTrace_congr O O' p x w [] [] T T ?_
              intro q hq
              have hne : q ≠ tagQuery x y := fun heq =>
                hy_not_frozen (List.mem_append_left st.frozen (heq ▸ hq))
              exact (extendOracle_cons_ne base st.encoded x y q hne).symm
            refine ⟨w, hw_le, ?_, ?_⟩
            · rw [← htrace_eq]; exact hw_acc
            · rw [← htrace_eq]; intro q hq; exact List.mem_append_left st.frozen hq
          · rcases hinv.2.2.2 uv huv' with ⟨w', hw'_le, hw'_acc, hw'_fr⟩
            have htrace_eq : evalTrace O p uv.1 w' [] [] T T =
                evalTrace O' p uv.1 w' [] [] T T := by
              refine evalTrace_congr O O' p uv.1 w' [] [] T T ?_
              intro q hq
              have hne : q ≠ tagQuery x y := fun heq =>
                hy_not_frozen (List.mem_append_right qs (heq ▸ hw'_fr q hq))
              exact (extendOracle_cons_ne base st.encoded x y q hne).symm
            refine ⟨w', hw'_le, ?_, ?_⟩
            · rw [← htrace_eq]; exact hw'_acc
            · rw [← htrace_eq]; intro q hq; exact List.mem_append_right qs (hw'_fr q hq)

/-- Every iterate `stageIter s base k` satisfies `StageInv s base`. -/
theorem stageIter_inv (s : Nat) (base : Word → Bool) :
    ∀ k : Nat, StageInv s base (stageIter s base k)
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro xy hxy; cases hxy
    · simp [stageIter]
    · simp [stageIter]
    · intro xy hxy; cases hxy
  | k + 1 => (stageStep_spec s base (stageIter s base k) (stageIter_inv s base k)).1

/-- Fixed-point preservation: once `stageStep s base st = st`, every further iteration stays at
`st`. -/
theorem stageStep_no_growth_fixed (s : Nat) (base : Word → Bool) (st : StageState)
    (hinv : StageInv s base st)
    (hno : (stageStep s base st).encoded.length ≠ st.encoded.length + 1) :
    stageStep s base st = st := by
  let n := stageLen s
  let p := decodeProg (stageProgCode s)
  let T := stageBudget s
  let m := stageWitLen s
  let O := extendOracle base st.encoded
  let predX : Word → Bool := fun x =>
    !(st.encoded.any fun xy => xy.1 == x) &&
    (wordsUpTo T).any (fun w => (evalTrace O p x w [] [] T T).1 == some true)
  cases hfx : (indexedWords n).find? predX with
  | none => unfold stageStep; dsimp only; rw [hfx]
  | some x =>
    have hx_mem : x ∈ indexedWords n := List.mem_of_find?_eq_some hfx
    have hx_pred : predX x = true := List.find?_some hfx
    have hx_len : x.length = n := by
      unfold indexedWords at hx_mem
      rw [List.mem_map] at hx_mem
      rcases hx_mem with ⟨i, _, rfl⟩
      exact wordOfIdx_length n i
    dsimp only [predX] at hx_pred
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hx_pred
    have hx_fresh : x ∉ st.encoded.map Prod.fst := by
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨xy, hxy, hxeq⟩
      have htrue : (st.encoded.any fun uv => uv.1 == x) = true :=
        List.any_eq_true.mpr ⟨xy, hxy, beq_iff_eq.mpr hxeq⟩
      rw [htrue] at hx_pred; cases hx_pred.1
    rcases List.any_eq_true.mp hx_pred.2 with ⟨w, hw_mem, hw_acc⟩
    have hgrow := (stageStep_spec s base st hinv).2
      ⟨x, hx_len, hx_fresh, w, (mem_wordsUpTo_iff T w).mp hw_mem, beq_iff_eq.mp hw_acc⟩
    exact absurd hgrow hno

/-- If `stageStep s base (stageIter s base k) = stageIter s base k`, then for every `j ≥ k`,
`stageIter s base j = stageIter s base k`. -/
theorem stageIter_eq_of_fixed (s : Nat) (base : Word → Bool) {k : Nat}
    (hfix : stageStep s base (stageIter s base k) = stageIter s base k) :
    ∀ j : Nat, k ≤ j → stageIter s base j = stageIter s base k := by
  intro j hkj
  refine nat_le_induction (P := fun j => stageIter s base j = stageIter s base k)
    rfl (fun r _ ih => ?_) j hkj
  dsimp only [stageIter]
  rw [ih, hfix]

/-- **Stage Fixed-Point Theorem (`stageFinal_fixed`):**
Within `2 ^ stageLen s + 1` iterations, `stageIter` reaches a fixed point, so `stageFinal s base`
satisfies BOTH `StageInv` AND completeness: every `x` of length `stageLen s` accepted under
`extendOracle base (stageFinal s base).encoded` is encoded in `(stageFinal s base).encoded`. -/
theorem stageFinal_complete (s : Nat) (base : Word → Bool) {x : Word} (hx : x.length = stageLen s)
    (hacc : ∃ w : Word, w.length ≤ stageBudget s ∧
      (evalTrace (extendOracle base (stageFinal s base).encoded)
        (decodeProg (stageProgCode s)) x w [] [] (stageBudget s) (stageBudget s)).1 = some true) :
    ∃ y : Word, (x, y) ∈ (stageFinal s base).encoded := by
  have hfix : stageStep s base (stageFinal s base) = stageFinal s base := by
    exact Classical.byContradiction fun hne => by
      have hgrow_all : ∀ k : Nat, k ≤ 2 ^ stageLen s + 1 →
          (stageIter s base k).encoded.length = k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          have hnot_fix : stageStep s base (stageIter s base k) ≠ stageIter s base k := by
            intro hfk
            have hfinal := stageIter_eq_of_fixed s base hfk (2 ^ stageLen s + 1) (by omega)
            dsimp only [stageFinal] at hne
            rw [hfinal] at hne
            exact hne hfk
          have hlen_succ : (stageStep s base (stageIter s base k)).encoded.length =
              (stageIter s base k).encoded.length + 1 := by
            exact Classical.byContradiction fun hno =>
              hnot_fix (stageStep_no_growth_fixed s base (stageIter s base k)
                (stageIter_inv s base k) hno)
          dsimp only [stageIter]
          rw [hlen_succ, ih (by omega)]
      have hlen_big := hgrow_all (2 ^ stageLen s + 1) (Nat.le_refl _)
      have hlen_le := stageInv_encoded_length_le (stageIter_inv s base (2 ^ stageLen s + 1))
      omega
  have hmem_fst : x ∈ (stageFinal s base).encoded.map Prod.fst := by
    exact Classical.byContradiction fun hfresh => by
      have hgrow := (stageStep_spec s base (stageFinal s base)
        (stageIter_inv s base (2 ^ stageLen s + 1))).2 ⟨x, hx, hfresh, hacc⟩
      rw [hfix] at hgrow
      omega
  rw [List.mem_map] at hmem_fst
  rcases hmem_fst with ⟨⟨x', y⟩, hmem, heq⟩
  dsimp only at heq
  subst heq
  exact ⟨y, hmem⟩

/-! ### Section 3.2: Cross-Stage Isolation and Oracle Equivalence -/

/-- Every query answered `true` by `stageOracle s` has length `stageTagLen s'` for some `s' < s`. -/
theorem stageOracle_true_len : ∀ (s : Nat) (q : Word),
    stageOracle s q = true → ∃ s' : Nat, s' < s ∧ stageTagLen s' = q.length
  | 0, _, h => by simp [stageOracle, emptyOracle] at h
  | s + 1, q, h => by
    unfold stageOracle extendOracle at h
    rw [Bool.or_eq_true] at h
    rcases h with hprev | hcur
    · rcases stageOracle_true_len s q hprev with ⟨s', hs', hlen⟩
      exact ⟨s', by omega, hlen⟩
    · rw [List.any_eq_true] at hcur
      rcases hcur with ⟨xy, hxy, hqeq⟩
      have hinv := (stageIter_inv s (stageOracle s) (2 ^ stageLen s + 1)).1 xy hxy
      have hq : q = tagQuery xy.1 xy.2 := beq_iff_eq.mp hqeq
      refine ⟨s, by omega, ?_⟩
      rw [hq, tagQuery_length, hinv.1, hinv.2]; rfl

/-- If `q.length ≠ stageTagLen s`, then stage `s` leaves `stageOracle` unchanged on `q`. -/
theorem stageOracle_succ_of_ne_len {s : Nat} {q : Word} (hne : q.length ≠ stageTagLen s) :
    stageOracle (s + 1) q = stageOracle s q := by
  conv => lhs; unfold stageOracle extendOracle
  have hany : ((stageFinal s (stageOracle s)).encoded.any
      fun xy => q == tagQuery xy.1 xy.2) = false := by
    cases h : (stageFinal s (stageOracle s)).encoded.any (fun xy => q == tagQuery xy.1 xy.2) with
    | false => rfl
    | true =>
      rw [List.any_eq_true] at h
      rcases h with ⟨xy, hxy, hqeq⟩
      have hinv := (stageIter_inv s (stageOracle s) (2 ^ stageLen s + 1)).1 xy hxy
      have hq : q = tagQuery xy.1 xy.2 := beq_iff_eq.mp hqeq
      have hlen : q.length = stageTagLen s := by
        rw [hq, tagQuery_length, hinv.1, hinv.2]; rfl
      exact absurd hlen hne
  rw [hany, Bool.or_false]

/-- For every `s₁ ≤ s₂`, if `q.length < stageLen (s₁ + 1)`, then
`stageOracle s₂ q = stageOracle (s₁ + 1) q`. -/
theorem stageOracle_stable_of_lt {s₁ s₂ : Nat} {q : Word}
    (hle : s₁ + 1 ≤ s₂) (hq : q.length < stageLen (s₁ + 1)) :
    stageOracle s₂ q = stageOracle (s₁ + 1) q := by
  refine nat_le_induction (P := fun s₂ => stageOracle s₂ q = stageOracle (s₁ + 1) q)
    rfl (fun r hr ih => ?_) s₂ hle
  have hlt : q.length < stageTagLen r := by
    have h1 : stageLen (s₁ + 1) ≤ stageLen r := stageLen_mono hr
    exact Nat.lt_trans (Nat.lt_of_lt_of_le hq h1) (stageTagLen_between r).1
  rw [stageOracle_succ_of_ne_len (by omega), ih]

/-- `findStageForLen (stageTagLen s) = some s` for every stage `s`. -/
theorem findStageForLen_stageTagLen (s : Nat) :
    findStageForLen (stageTagLen s) = some s := by
  have hs_lt : s < stageTagLen s :=
    Nat.lt_of_le_of_lt (stageLen_bounds s).2 (stageTagLen_between s).1
  unfold findStageForLen
  cases hf : (List.range (stageTagLen s)).find? (fun s' => stageTagLen s' == stageTagLen s) with
  | none =>
    have hff := List.find?_eq_none.mp hf s (List.mem_range.mpr hs_lt)
    simp at hff
  | some s' =>
    have heq_b := List.find?_some hf
    have heq : stageTagLen s' = stageTagLen s := beq_iff_eq.mp heq_b
    have hss : s' = s := by
      by_cases hlt : s' < s
      · exact absurd heq (Nat.ne_of_lt (stageTagLen_strictMono hlt))
      · by_cases hgt : s < s'
        · exact absurd heq.symm (Nat.ne_of_lt (stageTagLen_strictMono hgt))
        · omega
    rw [hss]

/-- **Stage Agreement Theorem (`bfs09BarrierOracle_eq_stageOracle`):**
On every query `q` of length `< stageLen (s + 1)`, the full oracle `bfs09BarrierOracle` agrees
exactly with `stageOracle (s + 1)`. -/
theorem bfs09BarrierOracle_eq_stageOracle {s : Nat} {q : Word}
    (hq : q.length < stageLen (s + 1)) :
    bfs09BarrierOracle q = stageOracle (s + 1) q := by
  unfold bfs09BarrierOracle
  cases hf : findStageForLen q.length with
  | none =>
    cases hst : stageOracle (s + 1) q with
    | false => rfl
    | true =>
      rcases stageOracle_true_len (s + 1) q hst with ⟨s', _, hlen⟩
      have hsome := findStageForLen_stageTagLen s'
      rw [hlen] at hsome
      rw [hsome] at hf; cases hf
  | some s' =>
    unfold findStageForLen at hf
    have hlen_b := List.find?_some hf
    have hlen : stageTagLen s' = q.length := beq_iff_eq.mp hlen_b
    have hs'_le : s' ≤ s := by
      exact Classical.byContradiction fun hgt => by
        have h1 : stageLen (s + 1) ≤ stageLen s' := stageLen_mono (by omega)
        have h2 : stageLen s' < stageTagLen s' := (stageTagLen_between s').1
        omega
    have hq' : q.length < stageLen (s' + 1) := by
      rw [← hlen]; exact (stageTagLen_between s').2
    exact (stageOracle_stable_of_lt (by omega) hq').symm

/-- **Exact Tag Readback (`bfs09BarrierOracle_tagQuery_iff`):**
For every stage `s`, input `x` of length `stageLen s`, and suffix `y` of length `stageWitLen s`,
`bfs09BarrierOracle (tagQuery x y) = true` iff `(x, y) ∈ (stageFinal s (stageOracle s)).encoded`. -/
theorem bfs09BarrierOracle_tagQuery_iff (s : Nat) {x y : Word}
    (hx : x.length = stageLen s) (hy : y.length = stageWitLen s) :
    bfs09BarrierOracle (tagQuery x y) = true ↔
      (x, y) ∈ (stageFinal s (stageOracle s)).encoded := by
  have hlen : (tagQuery x y).length = stageTagLen s := by
    rw [tagQuery_length, hx, hy]; rfl
  have horacle : bfs09BarrierOracle (tagQuery x y) = stageOracle (s + 1) (tagQuery x y) := by
    unfold bfs09BarrierOracle
    rw [hlen, findStageForLen_stageTagLen s]
  rw [horacle]
  conv => lhs; unfold stageOracle extendOracle
  have hprev_false : stageOracle s (tagQuery x y) = false := by
    cases hp : stageOracle s (tagQuery x y) with
    | false => rfl
    | true =>
      rcases stageOracle_true_len s (tagQuery x y) hp with ⟨s', hs', hlen'⟩
      have hlt := stageTagLen_strictMono hs'
      omega
  rw [hprev_false, Bool.false_or, List.any_eq_true]
  constructor
  · rintro ⟨⟨x', y'⟩, hmem, hbeq⟩
    have hinv := (stageIter_inv s (stageOracle s) (2 ^ stageLen s + 1)).1 (x', y') hmem
    have heq := tagQuery_injective (by rw [hx, hinv.1]) (beq_iff_eq.mp hbeq)
    rw [heq.1, heq.2]
    exact hmem
  · intro hmem
    exact ⟨(x, y), hmem, beq_iff_eq.mpr rfl⟩

/-- **Concrete Witness (`bfs09_barrier_oracle_witness`):**
Relative to the explicit computable oracle `bfs09BarrierOracle`, every language in `NEXP^A`
lies in `i.o.-NP^A`. -/
theorem bfs09_barrier_oracle_witness :
    ∀ L : Word → Bool,
      InNEXPOracle bfs09BarrierOracle L → InIONPOracle bfs09BarrierOracle L := by
  intro L hL
  rcases hL with ⟨p, k, hspec⟩
  refine ⟨.oracleTagCheck k, 3, k + 2, fun N₀ => ?_⟩
  rcases exists_stage_for_prog (encodeProg p) k N₀ with ⟨s, hs_ge, hs_code, hs_deg⟩
  refine ⟨stageLen s, hs_ge, fun x hx => ?_⟩
  let n := stageLen s
  let T := stageBudget s
  let m := stageWitLen s
  let B := 3 * (n + 2) ^ (k + 2)
  have hT_eq : T = 2 ^ ((x.length + 2) ^ k) := by
    dsimp only [T, stageBudget]; rw [hx, hs_deg]
  have hm_eq : m = (n + 2) ^ (k + 2) + 2 := by
    dsimp only [m, stageWitLen, n]; rw [hs_deg]
  have hp_eq : decodeProg (stageProgCode s) = p := by
    rw [hs_code, decodeProg_encodeProg]
  have hn4 : 4 ≤ n := (stageLen_bounds s).1
  have hpow_ge : n + 5 ≤ (n + 2) ^ (k + 2) := by
    have h1 : (n + 2) ^ 2 ≤ (n + 2) ^ (k + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (n + 2) ^ 2 = (n + 2) * (n + 2) := by rw [Nat.pow_succ, Nat.pow_one]
    have h3 : (n + 2) * 6 ≤ (n + 2) * (n + 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hB_pos : 1 ≤ B := by dsimp only [B]; omega
  have hB_ne : B ≠ 0 := by omega
  have hm_le_B : m ≤ B := by rw [hm_eq]; dsimp only [B]; omega
  have hq_le_B : ∀ w : Word, w.length = m → (tagQuery x w).length + 1 ≤ B := by
    intro w hw
    rw [tagQuery_length, hx, hw, hm_eq]
    dsimp only [B]; omega
  have htrace_agree : ∀ w : Word,
      evalTrace bfs09BarrierOracle p x w [] [] T T =
      evalTrace (stageOracle (s + 1)) p x w [] [] T T := by
    intro w
    refine evalTrace_congr bfs09BarrierOracle (stageOracle (s + 1)) p x w [] [] T T ?_
    intro q hq
    have hq_lt : q.length < T :=
      (evalCore_queries_bound (fun _ q0 => bfs09BarrierOracle q0) p x w [] [] [] 0 T T).2.2 q hq
    exact bfs09BarrierOracle_eq_stageOracle
      (Nat.lt_trans hq_lt (stageBudget_lt_next_stageLen s))
  have htag_eval : ∀ w : Word,
      evalProg bfs09BarrierOracle (.oracleTagCheck k) x w [] [] B B = some true ↔
        w.length = m ∧ bfs09BarrierOracle (tagQuery x w) = true := by
    intro w
    unfold evalProg evalTrace; conv => lhs; unfold evalCore
    simp only [hB_ne, ↓reduceDIte]
    have htarget : (x.length + 2) ^ (k + 2) + 2 = m := by rw [hx, hm_eq]
    rw [htarget]
    by_cases hwm : w.length = m
    · have hbeq : (w.length == m) = true := beq_iff_eq.mpr hwm
      have hcond : ([true, false] ++ x ++ w).length + 1 ≤ B ∧ 1 ≤ B :=
        ⟨hq_le_B w hwm, hB_pos⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd hbeq h), dite_eq_left_of_eq_true (eq_true hcond)]
      simp only [Option.some.injEq]
      exact ⟨fun h => ⟨hwm, h⟩, fun h => h.2⟩
    · have hbeq : (w.length == m) = false := beq_false_of_ne hwm
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro h; exact absurd h.1 hwm
  rw [hspec x, ← hT_eq]
  constructor
  · rintro ⟨w, hwle, hacc⟩
    have hacc_stage : (evalTrace (stageOracle (s + 1)) p x w [] [] T T).1 = some true := by
      rw [← htrace_agree w]; exact hacc
    have hacc_ext : (evalTrace (extendOracle (stageOracle s) (stageFinal s (stageOracle s)).encoded)
        (decodeProg (stageProgCode s)) x w [] [] T T).1 = some true := by
      rw [hp_eq]; exact hacc_stage
    rcases stageFinal_complete s (stageOracle s) hx ⟨w, hwle, hacc_ext⟩ with ⟨y, hy_mem⟩
    have hy_len : y.length = m :=
      ((stageIter_inv s (stageOracle s) (2 ^ stageLen s + 1)).1 (x, y) hy_mem).2
    have hbar_true : bfs09BarrierOracle (tagQuery x y) = true :=
      (bfs09BarrierOracle_tagQuery_iff s hx hy_len).mpr hy_mem
    exact ⟨y, by rw [hy_len]; exact hm_le_B, (htag_eval y).mpr ⟨hy_len, hbar_true⟩⟩
  · rintro ⟨w, _, hacc⟩
    rcases (htag_eval w).mp hacc with ⟨hw_len, hbar_true⟩
    have hmem : (x, w) ∈ (stageFinal s (stageOracle s)).encoded :=
      (bfs09BarrierOracle_tagQuery_iff s hx hw_len).mp hbar_true
    rcases (stageIter_inv s (stageOracle s) (2 ^ stageLen s + 1)).2.2.2 (x, w) hmem
      with ⟨w', hw'_le, hw'_acc, _⟩
    rw [hp_eq] at hw'_acc
    have hacc_bar : (evalTrace bfs09BarrierOracle p x w' [] [] T T).1 = some true := by
      rw [htrace_agree w']; exact hw'_acc
    exact ⟨w', hw'_le, hacc_bar⟩

/-- **BFS09 Main Theorem 4 — Relativized Almost-Everywhere Barrier (`bfs09_relativized_nexp_in_io_np`):**
There exists a concrete computable oracle `A : Word → Bool` (`bfs09BarrierOracle`) relative to
which every language in `NEXP^A` lies in `i.o.-NP^A`. Hence no relativizing proof can upgrade
BFS09's `NEXP ⊄ NP / n^c` lower bound to an almost-everywhere (`a.e.`) separation. -/
theorem bfs09_relativized_nexp_in_io_np :
    ∃ A : Word → Bool, ∀ L : Word → Bool, InNEXPOracle A L → InIONPOracle A L :=
  ⟨bfs09BarrierOracle, bfs09_barrier_oracle_witness⟩

end PNP.BFS09BPExpAndOracleBarrierTheorem
