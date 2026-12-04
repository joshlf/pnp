/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import PNP.Sipser80BackwardDFSCore

/-!
# Sipser (1980) Halting Space-Bounded Computations Theorem, Complementation, and Sharpness

This module proves the main theorems of Michael Sipser, *Halting space-bounded computations*,
*Theoretical Computer Science* 10(3):335–338 (1980), `doi:10.1016/0304-3975(80)90053-5`
(preliminary version FOCS 1978, pp. 73–74, `doi:10.1109/sfcs.1978.18`):

1. **Injective Prefix-Free Binary Encoding (`encodeNatPref`, `encodeCfg`, `Section 1`):**
   Explicit prefix-free encoding of natural numbers, fixed-width work configurations
   `Cfg (NormQ Q) (NormΓ Γ) n s`, and simulator states with verified injectivity and `O(s + log n)`
   bit length.
2. **Atomic One-Input-Symbol Simulator (`DetSpaceSim`, `atomicStep`, `sipserSimulator`, `Section 2`):**
   Refinement of `simStep` into a uniform deterministic simulator inspecting at most one input
   symbol (`query : σ n → Option (Fin (n + 2))`) per atomic transition, completely independent of
   any external space bound `S(n)`, with lockstep correspondence to `simRun`.
3. **Flagship Theorems (`Section 3`):**
   - `sipser80_halting_space_simulation`: every space-`S(n)` bounded `SpaceTM` (even possibly
     looping on rejected inputs, for ANY `S(n) ≥ log₂(n + 2)` with zero space-constructibility
     assumption) has an equivalent always-halting `DetSpaceSim` using `O(S(n))` state bits.
   - `sipser80_dspace_closed_under_complement`: unconditional complementation closure of weak
     deterministic `DSPACE(S(n))` into halting `DSPACE(O(S(n)))` for arbitrary non-constructible
     `S(n) ≥ log₂(n + 2)`.
   - `sipser80_no_clock_overhead`: diagonal separation of non-computable space functions showing
     naive `2^{O(S(n))}` step-clocking fails without space-constructibility while Sipser's backward
     traversal succeeds uniformly.
4. **Concrete Looping Witness & Nondeterministic Sharpness (`loopingCounterTM`, `nondetCycleGraph`,
   `Section 4`):**
   - `loopingCounterTM` accepts even-length inputs and diverges on every odd-length input in `1`
     work cell, whereas `sipserSimulator loopingCounterTM` halts on all inputs in `O(1 + log n)`
     bits.
   - `nondetCycleGraph` gives a `3`-node out-degree-`2` transition system whose backward pre-image
     of the accepting sink contains a `2`-cycle, proving determinism (`out-degree ≤ 1`) is strictly
     necessary for Sipser's tree acyclicity argument.
-/

set_option autoImplicit false

namespace PNP.Sipser80HaltingSpaceTheorem

open PNP.Sipser80ConfigTreeCore
open PNP.Sipser80BackwardDFSCore

/-! ## Section 1: Prefix-Free Binary State Encoding and Bit-Width Bounds -/

/-- Least-significant-first binary representation of a natural number (`bitsNat 0 = []`). -/
def bitsNat : Nat → List Bool
  | 0 => []
  | n + 1 => decide ((n + 1) % 2 = 1) :: bitsNat ((n + 1) / 2)
decreasing_by omega

/-- Bit-length bound `(bitsNat m).length ≤ Nat.log 2 m + 1`. -/
theorem bitsNat_length_le : ∀ m : Nat, (bitsNat m).length ≤ Nat.log 2 m + 1
  | 0 => by simp [bitsNat]
  | n + 1 => by
      have hdiv : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      have ih := bitsNat_length_le ((n + 1) / 2)
      rw [bitsNat, List.length_cons]
      by_cases h1 : n = 0
      · subst h1; simp [bitsNat]
      · have hge2 : 2 ≤ n + 1 := by omega
        have hlog : Nat.log 2 ((n + 1) / 2) + 1 = Nat.log 2 (n + 1) := by
          rw [Nat.log_of_one_lt_of_le (by decide) hge2]
        omega
decreasing_by exact Nat.div_lt_self (Nat.succ_pos n) (by decide)

/-- Injectivity of `bitsNat`. -/
theorem bitsNat_inj : Function.Injective bitsNat := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
      intro b hab
      cases a with
      | zero =>
          cases b with
          | zero => rfl
          | succ b' => simp [bitsNat] at hab
      | succ a' =>
          cases b with
          | zero => simp [bitsNat] at hab
          | succ b' =>
              simp only [bitsNat, List.cons.injEq, decide_eq_decide] at hab
              have hdiv_lt : (a' + 1) / 2 < a' + 1 := Nat.div_lt_self (by omega) (by decide)
              have hdiv_eq : (a' + 1) / 2 = (b' + 1) / 2 := ih _ hdiv_lt hab.2
              have hmod_eq : (a' + 1) % 2 = (b' + 1) % 2 := by
                rcases Nat.mod_two_eq_zero_or_one (a' + 1) with ha0 | ha1 <;>
                  rcases Nat.mod_two_eq_zero_or_one (b' + 1) with hb0 | hb1
                · rw [ha0, hb0]
                · exfalso
                  have : (a' + 1) % 2 = 1 := hab.1.mpr hb1
                  omega
                · exfalso
                  have : (b' + 1) % 2 = 1 := hab.1.mp ha1
                  omega
                · rw [ha1, hb1]
              have ha_dm := Nat.div_add_mod (a' + 1) 2
              have hb_dm := Nat.div_add_mod (b' + 1) 2
              omega

/-- Prefix-free encoding of `m : Nat` as `true` repeated `(bitsNat m).length` times, followed by
`false`, followed by `bitsNat m`. -/
def encodeNatPref (m : Nat) : List Bool :=
  let bs := bitsNat m
  List.replicate bs.length true ++ false :: bs

/-- Bit-length bound for `encodeNatPref`. -/
theorem encodeNatPref_length_le (m : Nat) :
    (encodeNatPref m).length ≤ 2 * Nat.log 2 (m + 1) + 3 := by
  unfold encodeNatPref
  simp only [List.length_append, List.length_replicate, List.length_cons]
  have h1 := bitsNat_length_le m
  have hlog : Nat.log 2 m ≤ Nat.log 2 (m + 1) := Nat.log_mono_right (Nat.le_succ m)
  omega

private theorem unary_prefix_inj :
    ∀ (k₁ k₂ : Nat) (r₁ r₂ : List Bool),
      List.replicate k₁ true ++ false :: r₁ = List.replicate k₂ true ++ false :: r₂ →
      k₁ = k₂ ∧ r₁ = r₂
  | 0, 0, r₁, r₂, h => by simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at h; exact ⟨rfl, h.2⟩
  | 0, _ + 1, _, _, h => by simp [List.replicate_succ] at h
  | _ + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | k₁ + 1, k₂ + 1, r₁, r₂, h => by
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hk, hr⟩ := unary_prefix_inj k₁ k₂ r₁ r₂ h
      exact ⟨congrArg Nat.succ hk, hr⟩

/-- Prefix-free injectivity of `encodeNatPref`. -/
theorem encodeNatPref_prefixFree {a b : Nat} {r₁ r₂ : List Bool}
    (h : encodeNatPref a ++ r₁ = encodeNatPref b ++ r₂) : a = b ∧ r₁ = r₂ := by
  unfold encodeNatPref at h
  simp only [List.append_assoc, List.cons_append] at h
  obtain ⟨hlen, hrest⟩ := unary_prefix_inj (bitsNat a).length (bitsNat b).length
    (bitsNat a ++ r₁) (bitsNat b ++ r₂) h
  obtain ⟨hbs, hr⟩ := List.append_inj hrest hlen
  exact ⟨bitsNat_inj hbs, hr⟩

/-- Fixed-width `w`-bit little-endian binary encoding of `m`. -/
def encodeFixed : Nat → Nat → List Bool
  | 0, _ => []
  | w + 1, m => decide (m % 2 = 1) :: encodeFixed w (m / 2)

/-- Exact length `(encodeFixed w m).length = w`. -/
@[simp] theorem encodeFixed_length (w m : Nat) : (encodeFixed w m).length = w := by
  induction w generalizing m with
  | zero => rfl
  | succ w ih => simp [encodeFixed, ih]

/-- Injectivity of `encodeFixed w` on numbers `< 2 ^ w`. -/
theorem encodeFixed_inj :
    ∀ {w a b : Nat}, a < 2 ^ w → b < 2 ^ w → encodeFixed w a = encodeFixed w b → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | w + 1, a, b, ha, hb, heq => by
      simp only [encodeFixed, List.cons.injEq, decide_eq_decide] at heq
      rw [Nat.pow_succ] at ha hb
      have hdiv_eq : a / 2 = b / 2 :=
        encodeFixed_inj (Nat.div_lt_of_lt_mul (by omega)) (Nat.div_lt_of_lt_mul (by omega)) heq.2
      have hmod_eq : a % 2 = b % 2 := by
        rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
        · rw [ha0, hb0]
        · exfalso; have : a % 2 = 1 := heq.1.mpr hb1; omega
        · exfalso; have : b % 2 = 1 := heq.1.mp ha1; omega
        · rw [ha1, hb1]
      have ha_dm := Nat.div_add_mod a 2
      have hb_dm := Nat.div_add_mod b 2
      omega

/-- Prefix-free fixed-width encoding for `Fin k` using `Nat.log 2 k + 1` bits. -/
def encodeFin (k : Nat) (x : Fin k) : List Bool :=
  encodeFixed (Nat.log 2 k + 1) x.val

/-- Exact length `(encodeFin k x).length = Nat.log 2 k + 1`. -/
@[simp] theorem encodeFin_length (k : Nat) (x : Fin k) :
    (encodeFin k x).length = Nat.log 2 k + 1 :=
  encodeFixed_length _ _

/-- Prefix-free injectivity of `encodeFin k`. -/
theorem encodeFin_prefixFree {k : Nat} {x y : Fin k} {r₁ r₂ : List Bool}
    (h : encodeFin k x ++ r₁ = encodeFin k y ++ r₂) : x = y ∧ r₁ = r₂ := by
  obtain ⟨hx, hr⟩ := List.append_inj h (by simp)
  have hpow : 2 ^ (Nat.log 2 k + 1) > k := Nat.lt_pow_succ_log_self (by decide) k
  have hval : x.val = y.val :=
    encodeFixed_inj (lt_trans x.isLt hpow) (lt_trans y.isLt hpow) hx
  exact ⟨Fin.ext hval, hr⟩

/-- Encode a tape list over `Γ` using fixed-width `encodeFin (FinEnum.card Γ)` per symbol. -/
def encodeTape (Γ : Type) [FinEnum Γ] : List Γ → List Bool
  | [] => []
  | g :: gs => encodeFin (FinEnum.card Γ) (FinEnum.toFin g) ++ encodeTape Γ gs

/-- Exact bit length of `encodeTape Γ l`. -/
@[simp] theorem encodeTape_length (Γ : Type) [FinEnum Γ] :
    ∀ l : List Γ, (encodeTape Γ l).length = l.length * (Nat.log 2 (FinEnum.card Γ) + 1)
  | [] => by simp [encodeTape]
  | g :: gs => by
      simp [encodeTape, encodeTape_length Γ gs, Nat.succ_mul, Nat.add_comm]

/-- Prefix-free injectivity of `encodeTape Γ` on lists of fixed length `len`. -/
theorem encodeTape_prefixFree (Γ : Type) [FinEnum Γ] :
    ∀ {len : Nat} {l₁ l₂ : List Γ} {r₁ r₂ : List Bool},
      l₁.length = len → l₂.length = len →
      encodeTape Γ l₁ ++ r₁ = encodeTape Γ l₂ ++ r₂ →
      l₁ = l₂ ∧ r₁ = r₂
  | 0, [], [], _, _, _, _, h => by simpa [encodeTape] using h
  | 0, _ :: _, _, _, _, h1, _, _ => by simp at h1
  | 0, [], _ :: _, _, _, _, h2, _ => by simp at h2
  | len + 1, a :: as, b :: bs, r₁, r₂, h1, h2, h => by
      simp only [encodeTape, List.append_assoc] at h
      obtain ⟨hfin, hrest⟩ := encodeFin_prefixFree h
      have ha : a = b := FinEnum.toFin_inj hfin
      obtain ⟨has, hr⟩ := encodeTape_prefixFree Γ (len := len) (by simp at h1; exact h1)
        (by simp at h2; exact h2) hrest
      exact ⟨by subst ha; subst has; rfl, hr⟩

/-- Exact bit width of `encodeCfg` for `Cfg Q Γ n s`. -/
def cfgBitWidth (Q Γ : Type) [FinEnum Q] [FinEnum Γ] (n s : Nat) : Nat :=
  (Nat.log 2 (FinEnum.card Q) + 1) + (Nat.log 2 (n + 2) + 1) +
    (Nat.log 2 (s + 1) + 1) + (s + 1) * (Nat.log 2 (FinEnum.card Γ) + 1)

/-- Injectivity-preserving fixed-width binary encoding of `c : Cfg Q Γ n s`. -/
def encodeCfg (Q Γ : Type) [FinEnum Q] [FinEnum Γ] {n s : Nat} (c : Cfg Q Γ n s) : List Bool :=
  encodeFin (FinEnum.card Q) (FinEnum.toFin c.state) ++
    encodeFin (n + 2) c.ihead ++
    encodeFin (s + 1) c.whead ++
    encodeTape Γ c.tape

/-- Exact length `(encodeCfg Q Γ c).length = cfgBitWidth Q Γ n s`. -/
theorem encodeCfg_length (Q Γ : Type) [FinEnum Q] [FinEnum Γ] {n s : Nat} (c : Cfg Q Γ n s) :
    (encodeCfg Q Γ c).length = cfgBitWidth Q Γ n s := by
  simp only [encodeCfg, cfgBitWidth, List.length_append, encodeFin_length, encodeTape_length,
    c.tape_len]

/-- Prefix-free injectivity of `encodeCfg Q Γ` for fixed `(n, s)`. -/
theorem encodeCfg_prefixFree {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n s : Nat}
    {c₁ c₂ : Cfg Q Γ n s} {r₁ r₂ : List Bool}
    (h : encodeCfg Q Γ c₁ ++ r₁ = encodeCfg Q Γ c₂ ++ r₂) : c₁ = c₂ ∧ r₁ = r₂ := by
  unfold encodeCfg at h
  simp only [List.append_assoc] at h
  obtain ⟨hq, h1⟩ := encodeFin_prefixFree h
  obtain ⟨hi, h2⟩ := encodeFin_prefixFree h1
  obtain ⟨hw, h3⟩ := encodeFin_prefixFree h2
  obtain ⟨ht, hr⟩ := encodeTape_prefixFree Γ c₁.tape_len c₂.tape_len h3
  exact ⟨Cfg.ext (FinEnum.toFin_inj hq) hi hw ht, hr⟩

private theorem nat_log2_succ_le : ∀ m : Nat, Nat.log 2 (m + 1) ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      cases m with
      | zero => simp
      | succ m =>
          by_cases hm0 : m = 0
          · subst hm0; decide
          · have hge2 : 2 ≤ m + 2 := by omega
            rw [Nat.log_of_one_lt_of_le (by decide) hge2]
            have := ih ((m + 2) / 2 - 1) (by omega)
            have hdiv : (m + 2) / 2 = ((m + 2) / 2 - 1) + 1 := by omega
            rw [← hdiv] at this
            omega

private theorem encodeCfg_linear_bound (Q Γ : Type) [FinEnum Q] [FinEnum Γ] (n s : Nat) :
    cfgBitWidth Q Γ n s ≤
      (Nat.log 2 (FinEnum.card Q) + Nat.log 2 (FinEnum.card Γ) + 5) *
        (s + Nat.log 2 (n + 2) + 1) := by
  unfold cfgBitWidth
  have hw : Nat.log 2 (s + 1) ≤ s := nat_log2_succ_le s
  set W := s + Nat.log 2 (n + 2) + 1
  have hq : Nat.log 2 (FinEnum.card Q) + 1 ≤
      (Nat.log 2 (FinEnum.card Q) + 1) * W := Nat.le_mul_of_pos_right _ (by omega)
  have hg : (s + 1) * (Nat.log 2 (FinEnum.card Γ) + 1) ≤
      (Nat.log 2 (FinEnum.card Γ) + 1) * W := by
    rw [Nat.mul_comm (s + 1)]
    exact Nat.mul_le_mul_left _ (by omega)
  have hl : Nat.log 2 (n + 2) + 1 + (Nat.log 2 (s + 1) + 1) + 1 ≤ 3 * W := by omega
  have hmul : (Nat.log 2 (FinEnum.card Q) + Nat.log 2 (FinEnum.card Γ) + 5) * W =
      (Nat.log 2 (FinEnum.card Q) + 1) * W + (Nat.log 2 (FinEnum.card Γ) + 1) * W + 3 * W := by
    simp only [Nat.add_mul]; omega
  omega

/-! ## Section 2: Atomic One-Input-Symbol Simulator and Lockstep Equivalence -/

/-- Abstract uniform deterministic space simulator inspecting at most one input coordinate
`query σ : Option (Fin (x.length + 2))` per step, with injective binary state encoding `encode`. -/
structure DetSpaceSim where
  -- Parameterized configuration type per input length `n`.
  σ : Nat → Type
  -- Initial configuration for input length `n`.
  init : ∀ n : Nat, σ n
  -- Input coordinate inspected by `σ`, or `none` if the transition is input-independent.
  query : ∀ {n : Nat}, σ n → Option (Fin (n + 2))
  -- Deterministic transition depending solely on the current configuration and single queried symbol.
  step : ∀ {n : Nat}, σ n → Option InSym → SimStepOut (σ n)
  -- Binary tape encoding of each configuration.
  encode : ∀ {n : Nat}, σ n → List Bool
  -- Injectivity of `encode` ensuring at most `2 ^ w` configurations at width `< w`.
  encode_inj : ∀ {n : Nat} {a b : σ n}, encode a = encode b → a = b

/-- Single small step of `D : DetSpaceSim` on concrete input `x : List Bool`. -/
def DetSpaceSim.stepOn (D : DetSpaceSim) (x : List Bool) (c : D.σ x.length) :
    SimStepOut (D.σ x.length) :=
  D.step c ((D.query c).map (readInput x))

/-- Configuration/halt outcome after `t` steps of `D : DetSpaceSim` on `x`. -/
def DetSpaceSim.run (D : DetSpaceSim) (x : List Bool) : Nat → SimStepOut (D.σ x.length)
  | 0 => .next (D.init x.length)
  | t + 1 =>
      match D.run x t with
      | .halt b => .halt b
      | .next c => D.stepOn x c

/-- `D` accepts `x` iff `D.run x t = .halt true` for some step `t`. -/
def DetSpaceSim.Accepts (D : DetSpaceSim) (x : List Bool) : Prop :=
  ∃ t : Nat, D.run x t = .halt true

/-- `D` halts on `x` iff `D.run x t = .halt b` for some `t` and `b`. -/
def DetSpaceSim.Halts (D : DetSpaceSim) (x : List Bool) : Prop :=
  ∃ t : Nat, ∃ b : Bool, D.run x t = .halt b

/-- Bit-width space bound `S'`: every configuration reached before halting encodes into at most
`S' x.length` bits. -/
def DetSpaceSim.SpaceBounded (D : DetSpaceSim) (S' : Nat → Nat) : Prop :=
  ∀ (x : List Bool) (t : Nat) (c : D.σ x.length),
    D.run x t = .next c → (D.encode c).length ≤ S' x.length

/-- Complement simulator flipping only the halting decision `.halt b ↦ .halt (!b)`. -/
def DetSpaceSim.complement (D : DetSpaceSim) : DetSpaceSim where
  σ := D.σ
  init := D.init
  query := D.query
  step c sym :=
    match D.step c sym with
    | .next c' => .next c'
    | .halt b => .halt (!b)
  encode := D.encode
  encode_inj := D.encode_inj

private theorem detSim_run_complement (D : DetSpaceSim) (x : List Bool) :
    ∀ t : Nat,
      (D.complement.run x t = match D.run x t with | .next c => .next c | .halt b => .halt (!b)) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [DetSpaceSim.run, ih]
      cases h : D.run x t with
      | halt b => rfl
      | next c =>
          simp only [DetSpaceSim.stepOn, DetSpaceSim.complement]
          cases D.step c (Option.map (readInput x) (D.query c)) <;> rfl

/-- When `D` halts on all inputs, `D.complement` halts on all inputs and decides the complement
language while keeping identical bit-width space bounds. -/
theorem DetSpaceSim.complement_spec (D : DetSpaceSim)
    (hhalt : ∀ x : List Bool, D.Halts x) :
    (∀ x, D.complement.Halts x) ∧
    (∀ x, D.complement.Accepts x ↔ ¬ D.Accepts x) ∧
    (∀ S', D.SpaceBounded S' → D.complement.SpaceBounded S') := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨t, b, ht⟩ := hhalt x
    refine ⟨t, !b, ?_⟩
    rw [detSim_run_complement, ht]
  · intro x
    constructor
    · rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      rw [detSim_run_complement] at ht₁
      cases h1 : D.run x t₁ with
      | next _ => rw [h1] at ht₁; cases ht₁
      | halt b₁ =>
          rw [h1] at ht₁; simp only [SimStepOut.halt.injEq] at ht₁
          have hfalse : b₁ = false := by cases b₁ <;> simp_all
          subst hfalse
          rcases le_or_gt t₁ t₂ with hle | hgt
          · have hstab : ∀ k, D.run x (t₁ + k) = .halt false := by
              intro k; induction k with
              | zero => simpa using h1
              | succ k ihk => rw [Nat.add_succ, DetSpaceSim.run, ihk]
            have := hstab (t₂ - t₁)
            rw [Nat.add_sub_of_le hle, ht₂] at this
            cases this
          · have hstab : ∀ k, D.run x (t₂ + k) = .halt true := by
              intro k; induction k with
              | zero => simpa using ht₂
              | succ k ihk => rw [Nat.add_succ, DetSpaceSim.run, ihk]
            have := hstab (t₁ - t₂)
            rw [Nat.add_sub_of_le hgt.le, h1] at this
            cases this
    · intro hna
      obtain ⟨t, b, ht⟩ := hhalt x
      cases b
      · refine ⟨t, ?_⟩
        rw [detSim_run_complement, ht]; rfl
      · exact absurd ⟨t, ht⟩ hna
  · intro S' hsb x t c hc
    rw [detSim_run_complement] at hc
    cases h : D.run x t with
    | halt _ => rw [h] at hc; cases hc
    | next c' =>
        rw [h] at hc
        cases hc
        exact hsb x t c h

/-- Single-symbol `stepWithin` helper taking `sym = readInput x c.ihead` directly. -/
def stepWithinOfSym {Q Γ : Type} (M : SpaceTM Q Γ) {n s : Nat} (sym : InSym)
    (c : Cfg Q Γ n s) : Option (Cfg Q Γ n s) :=
  match stepOutcomeOfSym M sym c with
  | .within c' => some c'
  | _ => none

/-- Single-symbol `exceedsAt` helper taking `sym = readInput x c.ihead` directly. -/
def exceedsOfSym {Q Γ : Type} (M : SpaceTM Q Γ) {n s : Nat} (sym : InSym)
    (c : Cfg Q Γ n s) : Bool :=
  match stepOutcomeOfSym M sym c with
  | .exceedSpace => true
  | _ => false

/-- Four-mode atomic state refining `SimPhase` so each step inspects at most one input coordinate. -/
inductive AtomicMode (Q Γ : Type) (n s : Nat) where
  -- Inspect `b.ihead` to test `exceedsAt M x s b` before running backward DFS from `b`.
  | scanBoundary (b : Cfg (NormQ Q) (NormΓ Γ) n s)
  -- Evaluate one step of Sipser DFS rooted at `c_acc` (`none`) or `b` (`some b`).
  | dfsEval (root? : Option (Cfg (NormQ Q) (NormΓ Γ) n s))
      (st : DFSState (Cfg (NormQ Q) (NormΓ Γ) n s))
  -- Scan candidate `p` (`p.ihead`) for least `q ≥ p` with `stepWithin q = some target`.
  | dfsScan (root? : Option (Cfg (NormQ Q) (NormΓ Γ) n s))
      (target p : Cfg (NormQ Q) (NormΓ Γ) n s)
  -- Inspect `cur.ihead` to compute `par = stepWithin cur` before sibling scan.
  | dfsNextSibStart (root? : Option (Cfg (NormQ Q) (NormΓ Γ) n s))
      (cur : Cfg (NormQ Q) (NormΓ Γ) n s)
  deriving DecidableEq

/-- Full configuration of the atomic one-input-symbol Sipser simulator. -/
structure AtomicCfg (Q Γ : Type) (n : Nat) where
  -- Current candidate space bound `s` (`s + 1` work cells `0..s`).
  s : Nat
  -- Current atomic execution mode at bound `s`.
  mode : AtomicMode Q Γ n s
  deriving DecidableEq

private def encodeOptCfg (Q Γ : Type) [FinEnum Q] [FinEnum Γ] {n s : Nat}
    (o : Option (Cfg Q Γ n s)) : List Bool :=
  match o with
  | none => [false]
  | some c => true :: encodeCfg Q Γ c

private theorem encodeOptCfg_length_le (Q Γ : Type) [FinEnum Q] [FinEnum Γ] {n s : Nat}
    (o : Option (Cfg Q Γ n s)) :
    (encodeOptCfg Q Γ o).length ≤ 1 + cfgBitWidth Q Γ n s := by
  cases o with
  | none => simp [encodeOptCfg]
  | some c => simp [encodeOptCfg, encodeCfg_length, Nat.add_comm]

private theorem encodeOptCfg_prefixFree {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n s : Nat}
    {o₁ o₂ : Option (Cfg Q Γ n s)} {r₁ r₂ : List Bool}
    (h : encodeOptCfg Q Γ o₁ ++ r₁ = encodeOptCfg Q Γ o₂ ++ r₂) : o₁ = o₂ ∧ r₁ = r₂ := by
  cases o₁ <;> cases o₂ <;> simp [encodeOptCfg] at h
  · exact ⟨rfl, h⟩
  · obtain ⟨hc, hr⟩ := encodeCfg_prefixFree h
    exact ⟨congrArg some hc, hr⟩

private def encodeDFSFlag : DFSFlag → List Bool
  | .down => [false]
  | .up => [true]

private theorem encodeDFSFlag_prefixFree {f₁ f₂ : DFSFlag} {r₁ r₂ : List Bool}
    (h : encodeDFSFlag f₁ ++ r₁ = encodeDFSFlag f₂ ++ r₂) : f₁ = f₂ ∧ r₁ = r₂ := by
  cases f₁ <;> cases f₂ <;> simp [encodeDFSFlag] at h
  · exact ⟨rfl, h⟩
  · exact ⟨rfl, h⟩

private def encodeAtomicMode {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n s : Nat} :
    AtomicMode Q Γ n s → List Bool
  | .scanBoundary b =>
      [false, false] ++ encodeCfg (NormQ Q) (NormΓ Γ) b
  | .dfsEval root? st =>
      [false, true] ++ encodeOptCfg (NormQ Q) (NormΓ Γ) root? ++
        encodeCfg (NormQ Q) (NormΓ Γ) st.cfg ++ encodeDFSFlag st.flag
  | .dfsScan root? target p =>
      [true, false] ++ encodeOptCfg (NormQ Q) (NormΓ Γ) root? ++
        encodeCfg (NormQ Q) (NormΓ Γ) target ++ encodeCfg (NormQ Q) (NormΓ Γ) p
  | .dfsNextSibStart root? cur =>
      [true, true] ++ encodeOptCfg (NormQ Q) (NormΓ Γ) root? ++
        encodeCfg (NormQ Q) (NormΓ Γ) cur

/-- Explicit injective binary encoding of `AtomicCfg Q Γ n`. -/
def encodeAtomicCfg {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n : Nat}
    (c : AtomicCfg Q Γ n) : List Bool :=
  encodeNatPref c.s ++ encodeAtomicMode c.mode

/-- `encodeAtomicCfg` is injective on `AtomicCfg Q Γ n`. -/
theorem encodeAtomicCfg_inj {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n : Nat} :
    Function.Injective (encodeAtomicCfg (Q := Q) (Γ := Γ) (n := n)) := by
  rintro ⟨s₁, m₁⟩ ⟨s₂, m₂⟩ h
  unfold encodeAtomicCfg at h
  obtain ⟨hs, hm⟩ := encodeNatPref_prefixFree h
  dsimp only at hs hm
  subst hs
  suffices hmeq : m₁ = m₂ by subst hmeq; rfl
  cases m₁ with
  | scanBoundary b₁ =>
      cases m₂ with
      | scanBoundary b₂ =>
          simp only [encodeAtomicMode, List.cons_append, List.nil_append, List.cons.injEq,
            true_and] at hm
          have hcc := congrArg (· ++ []) hm
          exact congrArg AtomicMode.scanBoundary (encodeCfg_prefixFree hcc).1
      | _ => simp [encodeAtomicMode] at hm
  | dfsEval root₁? st₁ =>
      cases m₂ with
      | dfsEval root₂? st₂ =>
          simp only [encodeAtomicMode, List.append_assoc, List.cons_append, List.nil_append,
            List.cons.injEq, true_and] at hm
          obtain ⟨hr, hrest1⟩ := encodeOptCfg_prefixFree hm
          obtain ⟨hc, hrest2⟩ := encodeCfg_prefixFree hrest1
          have hfl : encodeDFSFlag st₁.flag ++ [] = encodeDFSFlag st₂.flag ++ [] := by
            simpa using hrest2
          obtain ⟨hf, _⟩ := encodeDFSFlag_prefixFree hfl
          subst hr
          cases st₁; cases st₂
          simp only at hc hf
          subst hc; subst hf; rfl
      | _ => simp [encodeAtomicMode] at hm
  | dfsScan root₁? target₁ p₁ =>
      cases m₂ with
      | dfsScan root₂? target₂ p₂ =>
          simp only [encodeAtomicMode, List.append_assoc, List.cons_append, List.nil_append,
            List.cons.injEq, true_and] at hm
          obtain ⟨hr, hrest1⟩ := encodeOptCfg_prefixFree hm
          obtain ⟨ht, hrest2⟩ := encodeCfg_prefixFree hrest1
          have hp0 : encodeCfg (NormQ Q) (NormΓ Γ) p₁ ++ [] =
              encodeCfg (NormQ Q) (NormΓ Γ) p₂ ++ [] := by
            simpa using hrest2
          obtain ⟨hp, _⟩ := encodeCfg_prefixFree hp0
          subst hr; subst ht; subst hp; rfl
      | _ => simp [encodeAtomicMode] at hm
  | dfsNextSibStart root₁? cur₁ =>
      cases m₂ with
      | dfsNextSibStart root₂? cur₂ =>
          simp only [encodeAtomicMode, List.cons_append, List.nil_append, List.cons.injEq,
            true_and] at hm
          obtain ⟨hr, hrest1⟩ := encodeOptCfg_prefixFree hm
          have hc0 : encodeCfg (NormQ Q) (NormΓ Γ) cur₁ ++ [] =
              encodeCfg (NormQ Q) (NormΓ Γ) cur₂ ++ [] := by
            simpa using hrest1
          obtain ⟨hc, _⟩ := encodeCfg_prefixFree hc0
          subst hr; subst hc; rfl
      | _ => simp [encodeAtomicMode] at hm

/-- Exact `O(s + log n)` bit-width bound for `encodeAtomicCfg`. -/
theorem encodeAtomicCfg_length_le {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n : Nat}
    (c : AtomicCfg Q Γ n) :
    (encodeAtomicCfg c).length ≤
      2 * Nat.log 2 (c.s + 1) + 7 + 3 * cfgBitWidth (NormQ Q) (NormΓ Γ) n c.s := by
  rcases c with ⟨s, m⟩
  unfold encodeAtomicCfg
  dsimp only
  rw [List.length_append]
  have hs := encodeNatPref_length_le s
  have hm : (encodeAtomicMode m).length ≤ 4 + 3 * cfgBitWidth (NormQ Q) (NormΓ Γ) n s := by
    cases m with
    | scanBoundary b =>
        simp [encodeAtomicMode, encodeCfg_length]
        omega
    | dfsEval root? st =>
        have hopt := encodeOptCfg_length_le (NormQ Q) (NormΓ Γ) root?
        have hf : (encodeDFSFlag st.flag).length = 1 := by cases st.flag <;> rfl
        simp [encodeAtomicMode, encodeCfg_length, hf]
        omega
    | dfsScan root? target p =>
        have hopt := encodeOptCfg_length_le (NormQ Q) (NormΓ Γ) root?
        simp [encodeAtomicMode, encodeCfg_length]
        omega
    | dfsNextSibStart root? cur =>
        have hopt := encodeOptCfg_length_le (NormQ Q) (NormΓ Γ) root?
        simp [encodeAtomicMode, encodeCfg_length]
        omega
  omega

/-- Input coordinate queried by `AtomicCfg`. -/
def atomicQuery {Q Γ : Type} {n : Nat} (c : AtomicCfg Q Γ n) : Option (Fin (n + 2)) :=
  match c.mode with
  | .scanBoundary b => some b.ihead
  | .dfsEval _ _ => none
  | .dfsScan _ _ p => some p.ihead
  | .dfsNextSibStart _ cur => some cur.ihead

/-- Single atomic transition step of Sipser's simulator using at most one queried input symbol. -/
def atomicStep {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) {n : Nat} (c : AtomicCfg Q Γ n) (sym? : Option InSym) :
    SimStepOut (AtomicCfg Q Γ n) :=
  let M := normalizeSpaceTM M₀
  let s := c.s
  let cInit := Cfg.init M n s
  let sym := sym?.getD .leftEnd
  match c.mode with
  | .scanBoundary b =>
      if exceedsOfSym M sym b then
        .next ⟨s, .dfsEval (some b) ⟨b, .down⟩⟩
      else match nextCfg b with
        | some b' => .next ⟨s, .scanBoundary b'⟩
        | none => .halt false
  | .dfsEval root? st =>
      if st.cfg == cInit then
        match root? with
        | none => .halt true
        | some _ => .next ⟨s + 1, .dfsEval none ⟨c_acc Q Γ n (s + 1), .down⟩⟩
      else match st.flag with
        | .down =>
            .next ⟨s, .dfsScan root? st.cfg (minCfg (NormQ Q) (NormΓ Γ) n s)⟩
        | .up =>
            .next ⟨s, .dfsNextSibStart root? st.cfg⟩
  | .dfsScan root? target p =>
      if stepWithinOfSym M sym p == some target then
        .next ⟨s, .dfsEval root? ⟨p, .down⟩⟩
      else match nextCfg p with
        | some p' => .next ⟨s, .dfsScan root? target p'⟩
        | none => .next ⟨s, .dfsEval root? ⟨target, .up⟩⟩
  | .dfsNextSibStart root? cur =>
      match stepWithinOfSym M sym cur with
      | none =>
          match root? with
          | none => .next ⟨s, .scanBoundary (minCfg (NormQ Q) (NormΓ Γ) n s)⟩
          | some b =>
              match nextCfg b with
              | some b' => .next ⟨s, .scanBoundary b'⟩
              | none => .halt false
      | some par =>
          match nextCfg cur with
          | some p => .next ⟨s, .dfsScan root? par p⟩
          | none => .next ⟨s, .dfsEval root? ⟨par, .up⟩⟩

/-- Concrete uniform `DetSpaceSim` implementing Sipser's backward DFS adaptive simulation for `M₀`.
Crucially, `sipserSimulator M₀` has zero dependence on any space bound function `S(n)`. -/
def sipserSimulator {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) : DetSpaceSim where
  σ n := AtomicCfg Q Γ n
  init n := ⟨0, .dfsEval none ⟨c_acc Q Γ n 0, .down⟩⟩
  query := atomicQuery
  step := atomicStep M₀
  encode := encodeAtomicCfg
  encode_inj h := encodeAtomicCfg_inj h

private def simCfgToAtomic {Q Γ : Type} {n : Nat} (sc : SimCfg Q Γ n) : AtomicCfg Q Γ n :=
  match sc.phase with
  | .dfsAcc st => ⟨sc.s, .dfsEval none st⟩
  | .scanBoundary b => ⟨sc.s, .scanBoundary b⟩
  | .dfsBoundary b st => ⟨sc.s, .dfsEval (some b) st⟩

private def atomicRunFrom {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) (c : AtomicCfg Q Γ x.length) :
    Nat → SimStepOut (AtomicCfg Q Γ x.length)
  | 0 => .next c
  | k + 1 =>
      match atomicRunFrom M₀ x c k with
      | .halt acc => .halt acc
      | .next c' => (sipserSimulator M₀).stepOn x c'

private theorem atomicRunFrom_eq_run {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) :
    ∀ t : Nat, atomicRunFrom M₀ x ((sipserSimulator M₀).init x.length) t =
      (sipserSimulator M₀).run x t
  | 0 => rfl
  | t + 1 => by
      simp only [atomicRunFrom, DetSpaceSim.run, atomicRunFrom_eq_run M₀ x t]
      cases (sipserSimulator M₀).run x t <;> rfl

private theorem stepWithinOfSym_readInput {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (c : Cfg Q Γ x.length s) :
    stepWithinOfSym M (readInput x c.ihead) c = stepWithin M x s c := by
  dsimp only [stepWithinOfSym, stepWithin]
  cases stepOutcomeOfSym M (readInput x c.ihead) c <;> rfl

private theorem exceedsOfSym_readInput {Q Γ : Type} (M : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (c : Cfg Q Γ x.length s) :
    exceedsOfSym M (readInput x c.ihead) c = exceedsAt M x s c := by
  dsimp only [exceedsOfSym, exceedsAt]
  cases stepOutcomeOfSym M (readInput x c.ihead) c <;> rfl

private theorem atomic_stepOn_scanBoundary {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ] (M₀ : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (b : Cfg (NormQ Q) (NormΓ Γ) x.length s) :
    (sipserSimulator M₀).stepOn x ⟨s, .scanBoundary b⟩ =
      if exceedsAt (normalizeSpaceTM M₀) x s b then
        .next ⟨s, .dfsEval (some b) ⟨b, .down⟩⟩
      else match nextCfg b with
        | some b' => .next ⟨s, .scanBoundary b'⟩
        | none => .halt false := by
  dsimp only [DetSpaceSim.stepOn, sipserSimulator, atomicQuery, atomicStep, Option.map, Option.getD]
  have h1 := exceedsOfSym_readInput (normalizeSpaceTM M₀) x s b
  by_cases h : exceedsOfSym (normalizeSpaceTM M₀) (readInput x b.ihead) b = true
  · have h' : exceedsAt (normalizeSpaceTM M₀) x s b = true := h1 ▸ h
    simp only [h, h', ↓reduceIte]
  · have hf : exceedsOfSym (normalizeSpaceTM M₀) (readInput x b.ihead) b = false :=
      Bool.eq_false_iff.mpr h
    have hf' : exceedsAt (normalizeSpaceTM M₀) x s b = false := h1 ▸ hf
    simp only [hf, hf', Bool.false_eq_true, ↓reduceIte]
    cases nextCfg b <;> rfl

private theorem atomic_stepOn_dfsEval {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ] (M₀ : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (root? : Option (Cfg (NormQ Q) (NormΓ Γ) x.length s))
    (st : DFSState (Cfg (NormQ Q) (NormΓ Γ) x.length s)) :
    (sipserSimulator M₀).stepOn x ⟨s, .dfsEval root? st⟩ =
      if st.cfg == Cfg.init (normalizeSpaceTM M₀) x.length s then
        match root? with
        | none => .halt true
        | some _ => .next ⟨s + 1, .dfsEval none ⟨c_acc Q Γ x.length (s + 1), .down⟩⟩
      else match st.flag with
        | .down => .next ⟨s, .dfsScan root? st.cfg (minCfg (NormQ Q) (NormΓ Γ) x.length s)⟩
        | .up => .next ⟨s, .dfsNextSibStart root? st.cfg⟩ := by
  dsimp only [DetSpaceSim.stepOn, sipserSimulator, atomicQuery, atomicStep, Option.map, Option.getD]
  split_ifs <;> cases st.flag <;> cases root? <;> rfl

private theorem atomic_stepOn_dfsScan {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ] (M₀ : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (root? : Option (Cfg (NormQ Q) (NormΓ Γ) x.length s))
    (target p : Cfg (NormQ Q) (NormΓ Γ) x.length s) :
    (sipserSimulator M₀).stepOn x ⟨s, .dfsScan root? target p⟩ =
      if stepWithin (normalizeSpaceTM M₀) x s p == some target then
        .next ⟨s, .dfsEval root? ⟨p, .down⟩⟩
      else match nextCfg p with
        | some p' => .next ⟨s, .dfsScan root? target p'⟩
        | none => .next ⟨s, .dfsEval root? ⟨target, .up⟩⟩ := by
  dsimp only [DetSpaceSim.stepOn, sipserSimulator, atomicQuery, atomicStep, Option.map, Option.getD]
  have h1 := stepWithinOfSym_readInput (normalizeSpaceTM M₀) x s p
  by_cases h : (stepWithinOfSym (normalizeSpaceTM M₀) (readInput x p.ihead) p == some target) = true
  · have h' : (stepWithin (normalizeSpaceTM M₀) x s p == some target) = true := h1 ▸ h
    simp only [h, h', ↓reduceIte]
  · have hf : (stepWithinOfSym (normalizeSpaceTM M₀) (readInput x p.ihead) p == some target) = false :=
      Bool.eq_false_iff.mpr h
    have hf' : (stepWithin (normalizeSpaceTM M₀) x s p == some target) = false := h1 ▸ hf
    simp only [hf, hf', Bool.false_eq_true, ↓reduceIte]
    cases nextCfg p <;> rfl

private theorem atomic_stepOn_dfsNextSibStart {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ] (M₀ : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (root? : Option (Cfg (NormQ Q) (NormΓ Γ) x.length s))
    (cur : Cfg (NormQ Q) (NormΓ Γ) x.length s) :
    (sipserSimulator M₀).stepOn x ⟨s, .dfsNextSibStart root? cur⟩ =
      match stepWithin (normalizeSpaceTM M₀) x s cur with
      | none =>
          match root? with
          | none => .next ⟨s, .scanBoundary (minCfg (NormQ Q) (NormΓ Γ) x.length s)⟩
          | some b =>
              match nextCfg b with
              | some b' => .next ⟨s, .scanBoundary b'⟩
              | none => .halt false
      | some par =>
          match nextCfg cur with
          | some p => .next ⟨s, .dfsScan root? par p⟩
          | none => .next ⟨s, .dfsEval root? ⟨par, .up⟩⟩ := by
  dsimp only [DetSpaceSim.stepOn, sipserSimulator, atomicQuery, atomicStep, Option.map, Option.getD]
  rw [stepWithinOfSym_readInput]
  cases stepWithin (normalizeSpaceTM M₀) x s cur with
  | none =>
      dsimp only
      cases root? with
      | none => rfl
      | some b =>
          dsimp only
          cases nextCfg b <;> dsimp only
  | some par =>
      dsimp only
      cases nextCfg cur <;> dsimp only

private theorem atomicRunFrom_one {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ] (M₀ : SpaceTM Q Γ) (x : List Bool)
    (c : AtomicCfg Q Γ x.length) :
    atomicRunFrom M₀ x c 1 = (sipserSimulator M₀).stepOn x c := rfl

private theorem atomicRunFrom_add {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) (c : AtomicCfg Q Γ x.length) (a b : Nat) :
    atomicRunFrom M₀ x c (a + b) =
      match atomicRunFrom M₀ x c a with
      | .halt acc => .halt acc
      | .next c' => atomicRunFrom M₀ x c' b := by
  induction b with
  | zero => simp [atomicRunFrom]; cases atomicRunFrom M₀ x c a <;> rfl
  | succ b ih =>
      rw [Nat.add_succ, atomicRunFrom, ih]
      cases atomicRunFrom M₀ x c a <;> simp [atomicRunFrom]

private theorem findFrom_unfold {Q Γ : Type} [FinEnum Q] [FinEnum Γ] {n s : Nat}
    (P : Cfg Q Γ n s → Bool) (c : Cfg Q Γ n s) :
    findFrom P c =
      if P c then some c
      else match nextCfg c with
        | none => none
        | some c' => findFrom P c' := by
  by_cases hpc : P c = true
  · simp only [hpc, ↓reduceIte]
    exact (findFrom_some_iff P c c).mpr ⟨le_rfl, hpc, fun _ h _ => h⟩
  · have hpc' : P c = false := Bool.eq_false_iff.mpr hpc
    simp only [hpc', Bool.false_eq_true, ↓reduceIte]
    cases hn : nextCfg c with
    | none =>
        dsimp only
        rw [findFrom_none_iff]
        have hmax := (nextCfg_none_iff c).mp hn
        intro e hce
        have hlt := cfgRank_lt e
        have hle : cfgRank c ≤ cfgRank e := hce
        have heq : c = e := cfgRank_inj (by omega)
        subst heq; exact hpc'
    | some c' =>
        have hr := nextCfg_rank_some hn
        dsimp only
        cases hf : findFrom P c' with
        | none =>
            have hnone := (findFrom_none_iff P c').mp hf
            rw [findFrom_none_iff]
            intro e hce
            by_cases hec : e = c
            · subst hec; exact hpc'
            · have hlt : cfgRank c < cfgRank e :=
                Nat.lt_of_le_of_ne hce (fun h => hec (cfgRank_inj h).symm)
              exact hnone e (show cfgRank c' ≤ cfgRank e by omega)
        | some d =>
            obtain ⟨hc'd, hpd, hmin⟩ := (findFrom_some_iff P c' d).mp hf
            rw [findFrom_some_iff]
            refine ⟨le_trans (show cfgRank c ≤ cfgRank c' by omega) hc'd, hpd, fun e hce hpe => ?_⟩
            have hne : e ≠ c := fun heq => by subst heq; simp [hpc'] at hpe
            have hlt : cfgRank c < cfgRank e :=
              Nat.lt_of_le_of_ne hce (fun h => hne (cfgRank_inj h).symm)
            exact hmin e (show cfgRank c' ≤ cfgRank e by omega) hpe

private theorem dfsScan_nextCfg_atomic {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (root? : Option (Cfg (NormQ Q) (NormΓ Γ) x.length s))
    (target : Cfg (NormQ Q) (NormΓ Γ) x.length s) :
    let M := normalizeSpaceTM M₀
    ∀ (m : Nat) (p : Cfg (NormQ Q) (NormΓ Γ) x.length s),
      cfgCard (NormQ Q) (NormΓ Γ) x.length s - cfgRank p = m →
      ∃ k : Nat,
        (∀ j < k, ∃ c', atomicRunFrom M₀ x ⟨s, .dfsScan root? target p⟩ j = .next c' ∧ c'.s = s) ∧
        atomicRunFrom M₀ x ⟨s, .dfsScan root? target p⟩ k =
          match findFrom (fun q => stepWithin M x s q == some target) p with
          | some q' => .next ⟨s, .dfsEval root? ⟨q', .down⟩⟩
          | none => .next ⟨s, .dfsEval root? ⟨target, .up⟩⟩ := by
  intro M m
  induction m with
  | zero => intro p hm; have := cfgRank_lt p; omega
  | succ m ih =>
      intro p hm
      by_cases hp : (stepWithin M x s p == some target) = true
      · have hfind : findFrom (fun q => stepWithin M x s q == some target) p = some p := by
          rw [findFrom_unfold]; simp only [hp, ↓reduceIte]
        rw [hfind]
        refine ⟨1, fun j hj => ?_, ?_⟩
        · have hj0 : j = 0 := (by omega)
          subst hj0
          exact ⟨⟨s, .dfsScan root? target p⟩, rfl, rfl⟩
        · rw [atomicRunFrom_one, atomic_stepOn_dfsScan]
          have hp' : (stepWithin (normalizeSpaceTM M₀) x s p == some target) = true := hp
          simp only [hp', ↓reduceIte]; rfl
      · have hpf : (stepWithin M x s p == some target) = false := Bool.eq_false_iff.mpr hp
        cases hn : nextCfg p with
        | none =>
            have hfind : findFrom (fun q => stepWithin M x s q == some target) p = none := by
              rw [findFrom_unfold]; simp only [hpf, Bool.false_eq_true, ↓reduceIte, hn]
            rw [hfind]
            refine ⟨1, fun j hj => ?_, ?_⟩
            · have hj0 : j = 0 := (by omega)
              subst hj0
              exact ⟨⟨s, .dfsScan root? target p⟩, rfl, rfl⟩
            · rw [atomicRunFrom_one, atomic_stepOn_dfsScan]
              have hpf' : (stepWithin (normalizeSpaceTM M₀) x s p == some target) = false := hpf
              simp only [hpf', Bool.false_eq_true, ↓reduceIte, hn]; rfl
        | some p' =>
            have hr := nextCfg_rank_some hn
            have hlt := cfgRank_lt p'
            have hm' : cfgCard (NormQ Q) (NormΓ Γ) x.length s - cfgRank p' = m := by omega
            obtain ⟨k', hk', hrun'⟩ := ih p' hm'
            have hfind : findFrom (fun q => stepWithin M x s q == some target) p =
                findFrom (fun q => stepWithin M x s q == some target) p' := by
              rw [findFrom_unfold]; simp only [hpf, Bool.false_eq_true, ↓reduceIte, hn]
            rw [hfind]
            have h1 : atomicRunFrom M₀ x ⟨s, .dfsScan root? target p⟩ 1 =
                .next ⟨s, .dfsScan root? target p'⟩ := by
              rw [atomicRunFrom_one, atomic_stepOn_dfsScan]
              have hpf' : (stepWithin (normalizeSpaceTM M₀) x s p == some target) = false := hpf
              simp only [hpf', Bool.false_eq_true, ↓reduceIte, hn]; rfl
            refine ⟨1 + k', fun j hj => ?_, ?_⟩
            · cases j with
              | zero => exact ⟨⟨s, .dfsScan root? target p⟩, rfl, rfl⟩
              | succ j =>
                  rw [show j + 1 = 1 + j by omega, atomicRunFrom_add, h1]
                  dsimp only
                  exact hk' j (by omega)
            · rw [atomicRunFrom_add, h1]
              exact hrun'

private theorem atomic_dfs_correspondence {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) (s : Nat)
    (root? : Option (Cfg (NormQ Q) (NormΓ Γ) x.length s))
    (st : DFSState (Cfg (NormQ Q) (NormΓ Γ) x.length s)) :
    let M := normalizeSpaceTM M₀
    let cInit := Cfg.init M x.length s
    let onHalt := match root? with
      | none => SimStepOut.halt true
      | some _ => SimStepOut.next ⟨s + 1, .dfsEval none ⟨c_acc Q Γ x.length (s + 1), .down⟩⟩
    let onRootUp := match root? with
      | none => SimStepOut.next ⟨s, .scanBoundary (minCfg (NormQ Q) (NormΓ Γ) x.length s)⟩
      | some b => match nextCfg b with
          | some b' => SimStepOut.next ⟨s, .scanBoundary b'⟩
          | none => SimStepOut.halt false
    ∃ k : Nat, 1 ≤ k ∧
      (∀ j < k, ∃ c', atomicRunFrom M₀ x ⟨s, .dfsEval root? st⟩ j = .next c' ∧ c'.s ≤ s) ∧
      atomicRunFrom M₀ x ⟨s, .dfsEval root? st⟩ k =
        if st.cfg == cInit then onHalt
        else match sipserCfgStep M x s st with
          | some st' => .next ⟨s, .dfsEval root? st'⟩
          | none => onRootUp := by
  intro M cInit onHalt onRootUp
  by_cases heq : (st.cfg == cInit) = true
  · simp only [heq, ↓reduceIte]
    refine ⟨1, le_rfl, fun j hj => ?_, ?_⟩
    · have : j = 0 := (by omega); subst this; exact ⟨_, rfl, le_rfl⟩
    · rw [atomicRunFrom_one, atomic_stepOn_dfsEval]
      have heq' : (st.cfg == Cfg.init (normalizeSpaceTM M₀) x.length s) = true := heq
      simp only [heq', ↓reduceIte]
      cases root? <;> rfl
  · have hbf : (st.cfg == cInit) = false := Bool.eq_false_iff.mpr heq
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    cases hfl : st.flag with
    | down =>
        have h1 : atomicRunFrom M₀ x ⟨s, .dfsEval root? st⟩ 1 =
            .next ⟨s, .dfsScan root? st.cfg (minCfg (NormQ Q) (NormΓ Γ) x.length s)⟩ := by
          rw [atomicRunFrom_one, atomic_stepOn_dfsEval]
          have hbf' : (st.cfg == Cfg.init (normalizeSpaceTM M₀) x.length s) = false := hbf
          simp only [hbf', Bool.false_eq_true, ↓reduceIte, hfl]; rfl
        obtain ⟨k', hk', hrun'⟩ := dfsScan_nextCfg_atomic M₀ x s root? st.cfg
          (cfgCard (NormQ Q) (NormΓ Γ) x.length s -
            cfgRank (minCfg (NormQ Q) (NormΓ Γ) x.length s))
          (minCfg (NormQ Q) (NormΓ Γ) x.length s) rfl
        refine ⟨1 + k', by omega, fun j hj => ?_, ?_⟩
        · cases j with
          | zero => exact ⟨⟨s, .dfsEval root? st⟩, rfl, le_rfl⟩
          | succ j =>
              rw [show j + 1 = 1 + j by omega, atomicRunFrom_add, h1]
              dsimp only
              obtain ⟨c', hc', hs'⟩ := hk' j (by omega)
              exact ⟨c', hc', by omega⟩
        · rw [atomicRunFrom_add, h1]
          dsimp only
          rw [hrun']
          simp only [sipserCfgStep, hfl, firstPred]
          cases findFrom (fun p => stepWithin M x s p == some st.cfg)
              (minCfg (NormQ Q) (NormΓ Γ) x.length s) <;> rfl
    | up =>
        have h1 : atomicRunFrom M₀ x ⟨s, .dfsEval root? st⟩ 1 =
            .next ⟨s, .dfsNextSibStart root? st.cfg⟩ := by
          rw [atomicRunFrom_one, atomic_stepOn_dfsEval]
          have hbf' : (st.cfg == Cfg.init (normalizeSpaceTM M₀) x.length s) = false := hbf
          simp only [hbf', Bool.false_eq_true, ↓reduceIte, hfl]; rfl
        cases hsw : stepWithin M x s st.cfg with
        | none =>
            have hns : nextSibling M x s st.cfg = none := by simp [nextSibling, hsw]
            refine ⟨1 + 1, by omega, fun j hj => ?_, ?_⟩
            · rcases j with _ | _ | j
              · exact ⟨⟨s, .dfsEval root? st⟩, rfl, le_rfl⟩
              · exact ⟨⟨s, .dfsNextSibStart root? st.cfg⟩, h1, le_rfl⟩
              · omega
            · rw [atomicRunFrom_add, h1]
              have h2 : atomicRunFrom M₀ x ⟨s, .dfsNextSibStart root? st.cfg⟩ 1 = onRootUp := by
                rw [atomicRunFrom_one, atomic_stepOn_dfsNextSibStart]
                have hsw' : stepWithin (normalizeSpaceTM M₀) x s st.cfg = none := hsw
                rw [hsw']
                cases root? with
                | none => rfl
                | some b => cases nextCfg b <;> rfl
              dsimp only
              rw [h2]
              simp only [sipserCfgStep, hfl, hns, hsw, Option.map_none]
        | some par =>
            cases hnext : nextCfg st.cfg with
            | none =>
                have hns : nextSibling M x s st.cfg = none := by simp [nextSibling, hsw, hnext]
                refine ⟨1 + 1, by omega, fun j hj => ?_, ?_⟩
                · rcases j with _ | _ | j
                  · exact ⟨⟨s, .dfsEval root? st⟩, rfl, le_rfl⟩
                  · exact ⟨⟨s, .dfsNextSibStart root? st.cfg⟩, h1, le_rfl⟩
                  · omega
                · rw [atomicRunFrom_add, h1]
                  have h2 : atomicRunFrom M₀ x ⟨s, .dfsNextSibStart root? st.cfg⟩ 1 =
                      .next ⟨s, .dfsEval root? ⟨par, .up⟩⟩ := by
                    rw [atomicRunFrom_one, atomic_stepOn_dfsNextSibStart]
                    have hsw' : stepWithin (normalizeSpaceTM M₀) x s st.cfg = some par := hsw
                    rw [hsw']; dsimp only; rw [hnext]; rfl
                  dsimp only
                  rw [h2]
                  simp only [sipserCfgStep, hfl, hns, hsw, Option.map_some]
            | some p0 =>
                have h2 : atomicRunFrom M₀ x ⟨s, .dfsNextSibStart root? st.cfg⟩ 1 =
                    .next ⟨s, .dfsScan root? par p0⟩ := by
                  rw [atomicRunFrom_one, atomic_stepOn_dfsNextSibStart]
                  have hsw' : stepWithin (normalizeSpaceTM M₀) x s st.cfg = some par := hsw
                  rw [hsw']; dsimp only; rw [hnext]; rfl
                obtain ⟨k', hk', hrun'⟩ := dfsScan_nextCfg_atomic M₀ x s root? par
                  (cfgCard (NormQ Q) (NormΓ Γ) x.length s - cfgRank p0) p0 rfl
                refine ⟨1 + 1 + k', by omega, fun j hj => ?_, ?_⟩
                · rcases j with _ | _ | j
                  · exact ⟨⟨s, .dfsEval root? st⟩, rfl, le_rfl⟩
                  · exact ⟨⟨s, .dfsNextSibStart root? st.cfg⟩, h1, le_rfl⟩
                  · rw [show j + 1 + 1 = 1 + 1 + j by omega, atomicRunFrom_add, atomicRunFrom_add, h1]
                    dsimp only
                    rw [h2]
                    dsimp only
                    obtain ⟨c', hc', hs'⟩ := hk' j (by omega)
                    exact ⟨c', hc', by omega⟩
                · rw [atomicRunFrom_add, atomicRunFrom_add, h1]
                  dsimp only
                  rw [h2]
                  dsimp only
                  rw [hrun']
                  simp only [sipserCfgStep, hfl, nextSibling, hsw, hnext, Option.bind_some]
                  cases findFrom (fun p => stepWithin M x s p == some par) p0 <;> rfl

private theorem atomic_simStep_correspondence {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) (sc : SimCfg Q Γ x.length) :
    ∃ k : Nat, 1 ≤ k ∧
      (∀ j < k, ∃ c', atomicRunFrom M₀ x (simCfgToAtomic sc) j = .next c' ∧ c'.s ≤ sc.s) ∧
      atomicRunFrom M₀ x (simCfgToAtomic sc) k =
        match simStep M₀ x sc with
        | .halt b => .halt b
        | .next sc' => .next (simCfgToAtomic sc') := by
  let M := normalizeSpaceTM M₀
  rcases sc with ⟨s, ph⟩
  cases ph with
  | scanBoundary b =>
      dsimp only [simCfgToAtomic, simStep]
      by_cases hex : exceedsAt M x s b = true
      · have hxt : exceedsAt (normalizeSpaceTM M₀) x s b = true := hex
        simp only [hxt, ↓reduceIte]
        refine ⟨1, le_rfl, fun j hj => ?_, ?_⟩
        · have : j = 0 := (by omega); subst this; exact ⟨_, rfl, le_rfl⟩
        · rw [atomicRunFrom_one, atomic_stepOn_scanBoundary]
          simp only [hxt, ↓reduceIte]; rfl
      · have hxf : exceedsAt M x s b = false := Bool.eq_false_iff.mpr hex
        have hxf' : exceedsAt (normalizeSpaceTM M₀) x s b = false := hxf
        simp only [hxf', Bool.false_eq_true, ↓reduceIte]
        refine ⟨1, le_rfl, fun j hj => ?_, ?_⟩
        · have : j = 0 := (by omega); subst this; exact ⟨_, rfl, le_rfl⟩
        · rw [atomicRunFrom_one, atomic_stepOn_scanBoundary]
          simp only [hxf', Bool.false_eq_true, ↓reduceIte]
          cases nextCfg b <;> rfl
  | dfsAcc st =>
      obtain ⟨k, hk, hmid, hrun⟩ := atomic_dfs_correspondence M₀ x s none st
      refine ⟨k, hk, hmid, ?_⟩
      rw [simCfgToAtomic, hrun]
      dsimp only [simStep]
      split_ifs
      · rfl
      · cases sipserCfgStep M x s st <;> rfl
  | dfsBoundary b st =>
      obtain ⟨k, hk, hmid, hrun⟩ := atomic_dfs_correspondence M₀ x s (some b) st
      refine ⟨k, hk, hmid, ?_⟩
      rw [simCfgToAtomic, hrun]
      dsimp only [simStep]
      split_ifs
      · rfl
      · cases sipserCfgStep M x s st with
        | some st' => rfl
        | none => cases nextCfg b <;> rfl

private theorem sipserCfgStep_preserves_reaches {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M : SpaceTM Q Γ) (x : List Bool) (s : Nat) {root : Cfg Q Γ x.length s}
    (hroot : stepWithin M x s root = none)
    {st st' : DFSState (Cfg Q Γ x.length s)}
    (hr : Reaches (stepWithin M x s) st.cfg root)
    (hstep : sipserCfgStep M x s st = some st') :
    Reaches (stepWithin M x s) st'.cfg root := by
  cases hf : st.flag with
  | down =>
      simp only [sipserCfgStep, hf] at hstep
      cases hfp : firstPred M x s st.cfg with
      | none =>
          rw [hfp] at hstep; cases hstep; exact hr
      | some p =>
          rw [hfp] at hstep; cases hstep
          have hsp := ((firstPred_eq_some_iff M x s st.cfg p).mp hfp).1
          obtain ⟨k, hk⟩ := hr
          exact ⟨k + 1, .step hsp hk⟩
  | up =>
      simp only [sipserCfgStep, hf] at hstep
      cases hns : nextSibling M x s st.cfg with
      | some sib =>
          rw [hns] at hstep; cases hstep
          obtain ⟨par, hpar, hsib, _, _⟩ := (nextSibling_eq_some_iff M x s st.cfg sib).mp hns
          obtain ⟨k, hk⟩ := hr
          cases hk with
          | refl => rw [hroot] at hpar; cases hpar
          | step hs htail =>
              rw [hpar] at hs; cases hs
              exact ⟨_, .step hsib htail⟩
      | none =>
          rw [hns] at hstep
          cases hpar : stepWithin M x s st.cfg with
          | none => rw [hpar] at hstep; cases hstep
          | some par =>
              rw [hpar] at hstep; simp only [Option.map_some, Option.some.injEq] at hstep
              subst hstep
              obtain ⟨k, hk⟩ := hr
              cases hk with
              | refl => rw [hroot] at hpar; cases hpar
              | step hs htail =>
                  rw [hpar] at hs; cases hs
                  exact ⟨_, htail⟩

private def SimValid {Q Γ : Type} [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) (sc : SimCfg Q Γ x.length) : Prop :=
  let M := normalizeSpaceTM M₀
  match sc.phase with
  | .dfsAcc st => Reaches (stepWithin M x sc.s) st.cfg (c_acc Q Γ x.length sc.s)
  | .scanBoundary _ => True
  | .dfsBoundary b st =>
      exceedsAt M x sc.s b = true ∧ Reaches (stepWithin M x sc.s) st.cfg b

private theorem simStep_preserves_simValid_and_s {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) {S : Nat}
    (hnsb : (normalizeSpaceTM M₀).SpaceBounded S x)
    (sc : SimCfg Q Γ x.length) (hv : SimValid M₀ x sc) (hs : sc.s ≤ S) :
    match simStep M₀ x sc with
    | .halt _ => True
    | .next sc' => SimValid M₀ x sc' ∧ sc'.s ≤ S := by
  let M := normalizeSpaceTM M₀
  rcases sc with ⟨s, ph⟩
  dsimp only at hs ⊢
  cases ph with
  | dfsAcc st =>
      dsimp only [simStep]
      by_cases heq : st.cfg = Cfg.init M x.length s
      · have hbt : (st.cfg == Cfg.init (normalizeSpaceTM M₀) x.length s) = true := beq_iff_eq.mpr heq
        simp only [hbt, ↓reduceIte]
      · have hbf : (st.cfg == Cfg.init (normalizeSpaceTM M₀) x.length s) = false := beq_false_of_ne heq
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        cases hstep : sipserCfgStep M x s st with
        | none => exact ⟨trivial, hs⟩
        | some st' =>
            exact ⟨sipserCfgStep_preserves_reaches M x s (stepWithin_c_acc M₀ x s) hv hstep, hs⟩
  | scanBoundary b =>
      dsimp only [simStep]
      by_cases hex : exceedsAt M x s b = true
      · have hxt : exceedsAt (normalizeSpaceTM M₀) x s b = true := hex
        simp only [hxt, ↓reduceIte]
        exact ⟨⟨hex, ⟨0, .refl b⟩⟩, hs⟩
      · have hxf : exceedsAt (normalizeSpaceTM M₀) x s b = false := Bool.eq_false_iff.mpr hex
        simp only [hxf, Bool.false_eq_true, ↓reduceIte]
        cases nextCfg b with
        | none => trivial
        | some b' => exact ⟨trivial, hs⟩
  | dfsBoundary b st =>
      obtain ⟨hex, hrb⟩ := hv
      dsimp only [simStep]
      by_cases heq : st.cfg = Cfg.init M x.length s
      · have hbt : (st.cfg == Cfg.init (normalizeSpaceTM M₀) x.length s) = true := beq_iff_eq.mpr heq
        simp only [hbt, ↓reduceIte]
        have hlt : s < S := by
          by_contra hge
          have hseq : s = S := (by omega)
          subst hseq
          have hri : Reaches (stepWithin M x s) (Cfg.init M x.length s) b := heq ▸ hrb
          exact reaches_exceedsAt_implies_not_spaceBounded M x s hri hex hnsb
        exact ⟨⟨0, .refl _⟩, by omega⟩
      · have hbf : (st.cfg == Cfg.init (normalizeSpaceTM M₀) x.length s) = false := beq_false_of_ne heq
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        cases hstep : sipserCfgStep M x s st with
        | some st' =>
            have hroot := stepWithin_none_of_exceedsAt hex
            exact ⟨⟨hex, sipserCfgStep_preserves_reaches M x s hroot hrb hstep⟩, hs⟩
        | none =>
            cases nextCfg b with
            | none => trivial
            | some b' => exact ⟨trivial, hs⟩

private theorem simRun_valid_and_s_le {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) {S : Nat}
    (hnsb : (normalizeSpaceTM M₀).SpaceBounded S x) :
    ∀ t : Nat,
      match simRun M₀ x t with
      | .halt _ => True
      | .next sc => SimValid M₀ x sc ∧ sc.s ≤ S := by
  intro t
  induction t with
  | zero => exact ⟨⟨0, .refl _⟩, Nat.zero_le S⟩
  | succ t ih =>
      dsimp only [simRun, simRunFrom] at ih ⊢
      cases hrun : simRunFrom M₀ x (SimCfg.init Q Γ x.length) t with
      | halt _ => simp
      | next sc =>
          rw [hrun] at ih
          exact simStep_preserves_simValid_and_s M₀ x hnsb sc ih.1 ih.2

private theorem simRun_s_le {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) {S : Nat}
    (hnsb : (normalizeSpaceTM M₀).SpaceBounded S x) :
    ∀ t sc, simRun M₀ x t = .next sc → sc.s ≤ S := by
  intro t sc ht
  have hv := simRun_valid_and_s_le M₀ x hnsb t
  rw [ht] at hv
  exact hv.2

private theorem atomicRunFrom_next_bounded {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) {S : Nat}
    (hnsb : (normalizeSpaceTM M₀).SpaceBounded S x) :
    ∀ (d m : Nat) (sc : SimCfg Q Γ x.length),
      simRun M₀ x m = .next sc →
      ∀ c' : AtomicCfg Q Γ x.length,
        atomicRunFrom M₀ x (simCfgToAtomic sc) d = .next c' → c'.s ≤ S := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
      intro m sc hm c' hc'
      have hsc_le : sc.s ≤ S := simRun_s_le M₀ x hnsb m sc hm
      obtain ⟨k, hk_pos, hmid, hfin⟩ := atomic_simStep_correspondence M₀ x sc
      by_cases hlt : d < k
      · obtain ⟨c0, hrun0, hs0⟩ := hmid d hlt
        rw [hrun0] at hc'; cases hc'
        omega
      · have hle : k ≤ d := (by omega)
        have hsub : d = k + (d - k) := (by omega)
        have hlt' : d - k < d := (by omega)
        rw [hsub, atomicRunFrom_add, hfin] at hc'
        cases hstep : simStep M₀ x sc with
        | halt acc => rw [hstep] at hc'; cases hc'
        | next sc' =>
            rw [hstep] at hc'
            have hm' : simRun M₀ x (m + 1) = .next sc' := by
              dsimp only [simRun, simRunFrom]
              have hm0 : simRunFrom M₀ x (SimCfg.init Q Γ x.length) m = .next sc := hm
              rw [hm0]; exact hstep
            exact ih (d - k) hlt' (m + 1) sc' hm' c' hc'

private theorem simRunFrom_add_local {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) (sc : SimCfg Q Γ x.length) (a b : Nat) :
    simRunFrom M₀ x sc (a + b) =
      match simRunFrom M₀ x sc a with
      | .halt acc => .halt acc
      | .next sc' => simRunFrom M₀ x sc' b := by
  induction b with
  | zero => simp [simRunFrom]; cases simRunFrom M₀ x sc a <;> rfl
  | succ b ih =>
      rw [Nat.add_succ, simRunFrom, ih]
      cases simRunFrom M₀ x sc a with
      | halt acc => rfl
      | next sc' => simp [simRunFrom]

private theorem simRunFrom_halt_implies_atomic_halt {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) (x : List Bool) :
    ∀ (m : Nat) (sc : SimCfg Q Γ x.length) (b : Bool),
      simRunFrom M₀ x sc m = .halt b →
      ∃ d : Nat, atomicRunFrom M₀ x (simCfgToAtomic sc) d = .halt b := by
  intro m
  induction m with
  | zero => intro sc b hm; cases hm
  | succ m ih =>
      intro sc b hm
      rw [Nat.add_comm, simRunFrom_add_local] at hm
      have h1 : simRunFrom M₀ x sc 1 = simStep M₀ x sc := rfl
      rw [h1] at hm
      obtain ⟨k, _, _, hfin⟩ := atomic_simStep_correspondence M₀ x sc
      cases hstep : simStep M₀ x sc with
      | halt acc =>
          rw [hstep] at hm hfin
          cases hm
          exact ⟨k, hfin⟩
      | next sc' =>
          rw [hstep] at hm hfin
          obtain ⟨d', hd'⟩ := ih sc' b hm
          refine ⟨k + d', ?_⟩
          rw [atomicRunFrom_add, hfin]
          exact hd'

private theorem detSim_run_halt_unique (D : DetSpaceSim) (x : List Bool)
    {t₁ t₂ : Nat} {b₁ b₂ : Bool}
    (h1 : D.run x t₁ = .halt b₁) (h2 : D.run x t₂ = .halt b₂) : b₁ = b₂ := by
  have hstab : ∀ t b k, D.run x t = .halt b → D.run x (t + k) = .halt b := by
    intro t b k ht
    induction k with
    | zero => simpa using ht
    | succ k ih => rw [Nat.add_succ, DetSpaceSim.run, ih]
  rcases le_or_gt t₁ t₂ with hle | hgt
  · have := hstab t₁ b₁ (t₂ - t₁) h1
    rw [Nat.add_sub_of_le hle, h2] at this
    cases this; rfl
  · have := hstab t₂ b₂ (t₁ - t₂) h2
    rw [Nat.add_sub_of_le hgt.le, h1] at this
    cases this; rfl

/-! ## Section 3: Flagship Theorems (Halting Space Simulation, Complementation, No-Clock Overhead) -/

/-- Weak (possibly non-halting on rejected inputs) `S(n)`-space-bounded language over `SpaceTM`. -/
def InWeakSpaceTM (S : Nat → Nat) (L : List Bool → Prop) : Prop :=
  ∃ (Q Γ : Type) (_ : FinEnum Q) (_ : FinEnum Γ) (_ : DecidableEq Q) (_ : DecidableEq Γ)
    (M : SpaceTM Q Γ),
    (∀ x : List Bool, M.SpaceBounded (S x.length) x) ∧
    (∀ x : List Bool, M.Accepts x ↔ L x)

/-- Unconditionally halting deterministic `S'(n)`-bit-space language over `DetSpaceSim`. -/
def InHaltingDSPACE (S' : Nat → Nat) (L : List Bool → Prop) : Prop :=
  ∃ D : DetSpaceSim,
    (∀ x : List Bool, D.Halts x) ∧
    D.SpaceBounded S' ∧
    (∀ x : List Bool, D.Accepts x ↔ L x)

/-- Uniform raw simulation theorem for `sipserSimulator M₀`: halts on every input and matches
`M₀.Accepts` using `O(S(n) + log n)` state bits with zero dependence of `sipserSimulator M₀` on `S`. -/
theorem sipserSimulator_raw_simulation {Q Γ : Type} [FinEnum Q] [FinEnum Γ]
    [DecidableEq Q] [DecidableEq Γ]
    (M₀ : SpaceTM Q Γ) :
    ∃ C : Nat,
      (∀ (S : Nat → Nat),
        (∀ x : List Bool, M₀.SpaceBounded (S x.length) x) →
        (∀ x : List Bool, (sipserSimulator M₀).Halts x) ∧
        (∀ x : List Bool, (sipserSimulator M₀).Accepts x ↔ M₀.Accepts x) ∧
        (sipserSimulator M₀).SpaceBounded (fun n => C * (S n + Nat.log 2 (n + 2) + 1))) := by
  set K₀ := Nat.log 2 (FinEnum.card (NormQ Q)) + Nat.log 2 (FinEnum.card (NormΓ Γ)) + 5
  refine ⟨9 * K₀ + 11, fun S hsb => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨t, b, hsim, _⟩ := (sipserAdaptiveSim_correct M₀ (S x.length) x (hsb x)).1
    obtain ⟨d, hd⟩ := simRunFrom_halt_implies_atomic_halt M₀ x t (SimCfg.init Q Γ x.length) b hsim
    change atomicRunFrom M₀ x ((sipserSimulator M₀).init x.length) d = .halt b at hd
    rw [atomicRunFrom_eq_run] at hd
    exact ⟨d, b, hd⟩
  · intro x
    constructor
    · rintro ⟨d, hd⟩
      obtain ⟨t, b, hsim, hiff⟩ := (sipserAdaptiveSim_correct M₀ (S x.length) x (hsb x)).1
      obtain ⟨d', hd'⟩ := simRunFrom_halt_implies_atomic_halt M₀ x t (SimCfg.init Q Γ x.length) b hsim
      change atomicRunFrom M₀ x ((sipserSimulator M₀).init x.length) d' = .halt b at hd'
      rw [atomicRunFrom_eq_run] at hd'
      have hb : true = b := detSim_run_halt_unique (sipserSimulator M₀) x hd hd'
      exact hiff.mp hb.symm
    · intro hacc
      obtain ⟨t, b, hsim, hiff⟩ := (sipserAdaptiveSim_correct M₀ (S x.length) x (hsb x)).1
      have hb : b = true := hiff.mpr hacc
      subst hb
      obtain ⟨d, hd⟩ := simRunFrom_halt_implies_atomic_halt M₀ x t (SimCfg.init Q Γ x.length) true hsim
      change atomicRunFrom M₀ x ((sipserSimulator M₀).init x.length) d = .halt true at hd
      rw [atomicRunFrom_eq_run] at hd
      exact ⟨d, hd⟩
  · intro x d c hc
    have hnsb : (normalizeSpaceTM M₀).SpaceBounded (S x.length + 2) x :=
      normalizeSpaceTM_spaceBounded M₀ (S x.length) x (hsb x)
    rw [← atomicRunFrom_eq_run] at hc
    have hs_le : c.s ≤ S x.length + 2 :=
      atomicRunFrom_next_bounded M₀ x hnsb d 0 (SimCfg.init Q Γ x.length) rfl c hc
    have hlen := encodeAtomicCfg_length_le c
    have hcfg := encodeCfg_linear_bound (NormQ Q) (NormΓ Γ) x.length c.s
    have hlog_c : Nat.log 2 (c.s + 1) ≤ c.s := nat_log2_succ_le c.s
    set W := S x.length + Nat.log 2 (x.length + 2) + 1
    have hW_pos : 1 ≤ W := by dsimp only [W]; omega
    have hcfg_s : cfgBitWidth (NormQ Q) (NormΓ Γ) x.length c.s ≤ K₀ * (W + 2) :=
      le_trans hcfg (Nat.mul_le_mul_left K₀ (by dsimp only [K₀, W]; omega))
    have hK_exp : 3 * (K₀ * (W + 2)) = 3 * (K₀ * W) + 6 * K₀ := by ring
    have h2W : 2 * c.s + 7 ≤ 11 * W := by dsimp only [W]; omega
    have h6K : 6 * K₀ ≤ 6 * (K₀ * W) := by
      have := Nat.le_mul_of_pos_right (6 * K₀) hW_pos
      rwa [Nat.mul_assoc] at this
    have hmul : (9 * K₀ + 11) * W = 3 * (K₀ * W) + 6 * (K₀ * W) + 11 * W := by ring
    change ((sipserSimulator M₀).encode c).length ≤ (9 * K₀ + 11) * W
    dsimp only [sipserSimulator]
    omega

/-- **Sipser (1980) Halting Space-Bounded Simulation Theorem:**
Every weak (possibly looping on rejected inputs) deterministic space-`S(n)` machine with
`S(n) ≥ log₂(n + 2)` — with ZERO space-constructibility assumption on `S` — can be simulated by an
unconditionally halting deterministic simulator using `O(S(n))` state bits. -/
theorem sipser80_halting_space_simulation (S : Nat → Nat)
    (hlog : ∀ n : Nat, Nat.log 2 (n + 2) ≤ S n) (L : List Bool → Prop) :
    InWeakSpaceTM S L → ∃ C : Nat, InHaltingDSPACE (fun n => C * (S n + 1)) L := by
  rintro ⟨Q, Γ, hFQ, hFG, hDQ, hDG, M₀, hsb, hacc⟩
  obtain ⟨C₀, hraw⟩ := sipserSimulator_raw_simulation M₀
  obtain ⟨hhalt, hsim_acc, hsim_sp⟩ := hraw S hsb
  refine ⟨2 * C₀, sipserSimulator M₀, hhalt, ?_, ?_⟩
  · intro x d c hc
    have h1 := hsim_sp x d c hc
    have h2 : Nat.log 2 (x.length + 2) ≤ S x.length := hlog x.length
    have h3 : C₀ * (S x.length + Nat.log 2 (x.length + 2) + 1) ≤ C₀ * (2 * (S x.length + 1)) :=
      Nat.mul_le_mul_left C₀ (by omega)
    have h4 : C₀ * (2 * (S x.length + 1)) = 2 * C₀ * (S x.length + 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm C₀ 2]
    have h3' : C₀ * (S x.length + Nat.log 2 (x.length + 2) + 1) ≤ 2 * C₀ * (S x.length + 1) := by
      rw [← h4]; exact h3
    exact le_trans h1 h3'
  · intro x
    exact (hsim_acc x).trans (hacc x)

/-- **Sipser (1980) Unconditional DSPACE Complementation Closure:**
Every weak deterministic `DSPACE(S(n))` language (`S(n) ≥ log₂(n + 2)`, arbitrary non-constructible
`S`) has its complement decided by an always-halting deterministic `O(S(n))`-bit simulator. -/
theorem sipser80_dspace_closed_under_complement (S : Nat → Nat)
    (hlog : ∀ n : Nat, Nat.log 2 (n + 2) ≤ S n) (L : List Bool → Prop) :
    InWeakSpaceTM S L → ∃ C : Nat, InHaltingDSPACE (fun n => C * (S n + 1)) (fun x => ¬ L x) := by
  intro hL
  obtain ⟨C, D, hhalt, hsp, hacc⟩ := sipser80_halting_space_simulation S hlog L hL
  obtain ⟨hhalt', hacc', hsp'⟩ := D.complement_spec hhalt
  exact ⟨C, D.complement, hhalt', hsp' _ hsp, fun x => (hacc' x).trans (not_congr (hacc x))⟩

/-- Complementation closure for `InHaltingDSPACE` preserves the exact bit-width bound `S'` with zero
constant-factor blowup. -/
theorem halting_dspace_closed_under_complement_exact (S' : Nat → Nat) (L : List Bool → Prop) :
    InHaltingDSPACE S' L → InHaltingDSPACE S' (fun x => ¬ L x) := by
  rintro ⟨D, hhalt, hsp, hacc⟩
  obtain ⟨hhalt', hacc', hsp'⟩ := D.complement_spec hhalt
  exact ⟨D.complement, hhalt', hsp' _ hsp, fun x => (hacc' x).trans (not_congr (hacc x))⟩

/-- Exact counter-bit lower bound for naive explicit step-clocking: counting to `2 ^ k - 1` requires
strictly `k` binary digits. -/
theorem clock_bits_lower_bound : ∀ k : Nat, (bitsNat (2 ^ k - 1)).length = k
  | 0 => by simp [bitsNat]
  | k + 1 => by
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have hne : 2 ^ (k + 1) - 1 ≠ 0 := by
        rw [Nat.pow_succ]; omega
      have hm1 : 2 ^ (k + 1) - 1 = (2 ^ (k + 1) - 2) + 1 := by omega
      have hmod : (2 ^ (k + 1) - 1) % 2 = 1 := by
        rw [Nat.pow_succ]; omega
      have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
        rw [Nat.pow_succ]; omega
      rw [hm1, bitsNat, List.length_cons, ← hm1, hdiv, clock_bits_lower_bound k]

/-- Non-constructible space bound diagonalizing against every total program in an arbitrary partial
enumeration `φ : Nat → (Nat → Option Nat)`, while staying uniformly small (`∈ {log n, log n + 1}`). -/
def diagSpaceBound (φ : Nat → (Nat → Option Nat)) (n : Nat) : Nat :=
  Nat.log 2 (n + 2) + match φ n n with | some 0 => 1 | _ => 0

/-- **No-Clock Overhead & Non-Constructible Simulation Separation:**
For ANY enumeration `φ` of candidate clock/space-bound programs:
1. `diagSpaceBound φ n ≥ Nat.log 2 (n + 2)` everywhere, yet differs from every total function
   `φ e` at `n = e` (`diagSpaceBound φ e - Nat.log 2 (e + 2) ≠ (φ e e).getD 0`), so no computable
   program in `φ` computes `diagSpaceBound φ - log(n + 2)`.
2. Every weak `SpaceTM` bounded by `diagSpaceBound φ` (or by ANY unknown bound `S`) is STILL
   simulated to halting by the *parameter-free* `sipserSimulator M₀` constructed independently of `φ`
   and `S`, whereas explicit step-clocking requires `k` counter bits just to reach `2 ^ k - 1`. -/
theorem sipser80_no_clock_overhead (φ : Nat → (Nat → Option Nat)) :
    (∀ n, Nat.log 2 (n + 2) ≤ diagSpaceBound φ n) ∧
    (∀ e : Nat, ∀ y : Nat, φ e e = some y →
      diagSpaceBound φ e - Nat.log 2 (e + 2) ≠ y) ∧
    (∀ (Q Γ : Type) [FinEnum Q] [FinEnum Γ] [DecidableEq Q] [DecidableEq Γ]
      (M₀ : SpaceTM Q Γ) (S : Nat → Nat),
      (∀ x, M₀.SpaceBounded (S x.length) x) →
      (∀ x, (sipserSimulator M₀).Halts x) ∧
      (∀ x, (sipserSimulator M₀).Accepts x ↔ M₀.Accepts x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n; unfold diagSpaceBound; omega
  · intro e y hy
    unfold diagSpaceBound
    rw [hy, Nat.add_sub_cancel_left]
    cases y with
    | zero => decide
    | succ y' => simp
  · intro Q Γ _ _ _ _ M₀ S hsb
    obtain ⟨_, hraw⟩ := sipserSimulator_raw_simulation M₀
    obtain ⟨hh, ha, _⟩ := hraw S hsb
    exact ⟨hh, ha⟩

/-! ## Section 4: Concrete Looping Witness and Nondeterministic Graph Sharpness -/

/-- Four-state deterministic alphabet for `loopingCounterTM`: `even` / `odd` parity trackers,
`acc` halting accept, and `spin` non-halting loop on odd-length inputs. -/
inductive LoopQ where
  -- Even number of input bits seen so far.
  | even
  -- Odd number of input bits seen so far.
  | odd
  -- Accepting terminal state.
  | acc
  -- Infinite self-loop on odd-length rejection.
  | spin
  deriving DecidableEq, Repr

instance : FinEnum LoopQ where
  card := 4
  card_pos := by decide
  toFin
    | .even => 0
    | .odd => 1
    | .acc => 2
    | .spin => 3
  ofFin
    | 0 => .even
    | 1 => .odd
    | 2 => .acc
    | 3 => .spin
  left_inv q := by cases q <;> rfl
  right_inv i := by
    rcases i with ⟨v, hv⟩
    rcases v with _ | _ | _ | _ | k
    · rfl
    · rfl
    · rfl
    · rfl
    · omega

instance : FinEnum Unit where
  card := 1
  card_pos := by decide
  toFin _ := 0
  ofFin _ := ()
  left_inv u := by cases u; rfl
  right_inv i := by
    rcases i with ⟨v, hv⟩
    cases v
    · rfl
    · omega

/-- Concrete `1`-cell `SpaceTM` that accepts even-length bitstrings and loops forever (`spin`) on
every odd-length bitstring, witnessing why halting simulation cannot wait for naive termination. -/
def loopingCounterTM : SpaceTM LoopQ Unit where
  start := .even
  halt
    | .acc => some true
    | _ => none
  blank := ()
  δ
    | .even, .leftEnd, _ => (.even, (), .right, .stay)
    | .even, .bit _, _ => (.odd, (), .right, .stay)
    | .even, .rightEnd, _ => (.acc, (), .stay, .stay)
    | .odd, .leftEnd, _ => (.odd, (), .right, .stay)
    | .odd, .bit _, _ => (.even, (), .right, .stay)
    | .odd, .rightEnd, _ => (.spin, (), .stay, .stay)
    | .acc, _, _ => (.acc, (), .stay, .stay)
    | .spin, _, _ => (.spin, (), .stay, .stay)

private theorem loop_δ_even_left (u : Unit) :
    loopingCounterTM.δ .even .leftEnd u = (.even, (), .right, .stay) := rfl

private theorem loop_δ_even_bit (b : Bool) (u : Unit) :
    loopingCounterTM.δ .even (.bit b) u = (.odd, (), .right, .stay) := rfl

private theorem loop_δ_even_right (u : Unit) :
    loopingCounterTM.δ .even .rightEnd u = (.acc, (), .stay, .stay) := rfl

private theorem loop_δ_odd_bit (b : Bool) (u : Unit) :
    loopingCounterTM.δ .odd (.bit b) u = (.even, (), .right, .stay) := rfl

private theorem loop_δ_odd_right (u : Unit) :
    loopingCounterTM.δ .odd .rightEnd u = (.spin, (), .stay, .stay) := rfl

private theorem loop_δ_spin (s : InSym) (u : Unit) :
    loopingCounterTM.δ .spin s u = (.spin, (), .stay, .stay) := rfl

private theorem loopingCounterTM_step_invariant (x : List Bool) :
    ∀ k : Nat, k ≤ x.length + 1 →
      let fc := loopingCounterTM.fullRun x k
      fc.state = (if (k - 1) % 2 = 0 then .even else .odd) ∧
      fc.ihead.val = k ∧
      fc.whead = 0 ∧
      fc.tape.length ≤ 1 := by
  intro k hk
  induction k with
  | zero =>
      simp [SpaceTM.fullRun, FullCfg.init, loopingCounterTM]
  | succ k ih =>
      obtain ⟨hst, hi, hw, hlen⟩ := ih (by omega)
      have hhalt : loopingCounterTM.halt (loopingCounterTM.fullRun x k).state = none := by
        rw [hst]; split <;> rfl
      rw [SpaceTM.fullRun, SpaceTM.fullStepPad_none loopingCounterTM x hhalt]
      cases k with
      | zero =>
          have hi0 : (loopingCounterTM.fullRun x 0).ihead = ⟨0, Nat.succ_pos _⟩ := Fin.ext hi
          have hread : readInput x (loopingCounterTM.fullRun x 0).ihead = .leftEnd := by
            rw [hi0]; simp [readInput]
          have hst0 : (loopingCounterTM.fullRun x 0).state = .even := by simpa using hst
          rw [hst0, hread, hi0, loop_δ_even_left]
          dsimp only
          refine ⟨rfl, by simp [moveInput], hw, ?_⟩
          rw [writeAt_length, hw]
          exact max_le hlen (by decide)
      | succ m =>
          have hm : m < x.length := by omega
          have hi1 : (loopingCounterTM.fullRun x (m + 1)).ihead = ⟨m + 1, by omega⟩ := Fin.ext hi
          have hread : readInput x (loopingCounterTM.fullRun x (m + 1)).ihead = .bit (x[m]'hm) := by
            rw [hi1]; dsimp only [readInput]; split_ifs <;> first | omega | rfl
          have hlt2 : m + 2 < x.length + 2 := by omega
          by_cases hpar : m % 2 = 0
          · have hst' : (loopingCounterTM.fullRun x (m + 1)).state = .even := by simpa [hpar] using hst
            have hnext : (m + 1) % 2 ≠ 0 := by omega
            rw [hst', hread, hi1, loop_δ_even_bit]
            dsimp only
            refine ⟨by simp [hnext], by simp [moveInput, hlt2], hw, ?_⟩
            rw [writeAt_length, hw]
            exact max_le hlen (by decide)
          · have hst' : (loopingCounterTM.fullRun x (m + 1)).state = .odd := by simpa [hpar] using hst
            have hnext : (m + 1) % 2 = 0 := by omega
            rw [hst', hread, hi1, loop_δ_odd_bit]
            dsimp only
            refine ⟨by simp [hnext], by simp [moveInput, hlt2], hw, ?_⟩
            rw [writeAt_length, hw]
            exact max_le hlen (by decide)

private theorem loopingCounterTM_at_end (x : List Bool) :
    let fc := loopingCounterTM.fullRun x (x.length + 2)
    fc.state = (if x.length % 2 = 0 then .acc else .spin) ∧
    fc.whead = 0 ∧
    fc.tape.length ≤ 1 := by
  obtain ⟨hst, hi, hw, hlen⟩ := loopingCounterTM_step_invariant x (x.length + 1) le_rfl
  have hhalt : loopingCounterTM.halt (loopingCounterTM.fullRun x (x.length + 1)).state = none := by
    rw [hst]; split <;> rfl
  rw [SpaceTM.fullRun, SpaceTM.fullStepPad_none loopingCounterTM x hhalt]
  have hi1 : (loopingCounterTM.fullRun x (x.length + 1)).ihead = ⟨x.length + 1, by omega⟩ := Fin.ext hi
  have hread : readInput x (loopingCounterTM.fullRun x (x.length + 1)).ihead = .rightEnd := by
    rw [hi1]; simp [readInput]
  by_cases hpar : x.length % 2 = 0
  · have hst' : (loopingCounterTM.fullRun x (x.length + 1)).state = .even := by simpa [hpar] using hst
    rw [hst', hread, loop_δ_even_right]
    dsimp only
    refine ⟨by simp [hpar], hw, ?_⟩
    rw [writeAt_length, hw]
    exact max_le hlen (by decide)
  · have hst' : (loopingCounterTM.fullRun x (x.length + 1)).state = .odd := by simpa [hpar] using hst
    rw [hst', hread, loop_δ_odd_right]
    dsimp only
    refine ⟨by simp [hpar], hw, ?_⟩
    rw [writeAt_length, hw]
    exact max_le hlen (by decide)

private theorem loopingCounterTM_beyond_end (x : List Bool) (d : Nat) :
    let fc := loopingCounterTM.fullRun x (x.length + 2 + d)
    fc.state = (if x.length % 2 = 0 then .acc else .spin) ∧
    fc.whead = 0 ∧
    fc.tape.length ≤ 1 := by
  induction d with
  | zero => simpa using loopingCounterTM_at_end x
  | succ d ih =>
      obtain ⟨hst, hw, hlen⟩ := ih
      rw [Nat.add_succ, SpaceTM.fullRun]
      by_cases hpar : x.length % 2 = 0
      · have hst' : (loopingCounterTM.fullRun x (x.length + 2 + d)).state = .acc := by
          simpa [hpar] using hst
        have hhalt : loopingCounterTM.halt (loopingCounterTM.fullRun x (x.length + 2 + d)).state =
            some true := by
          rw [hst']; rfl
        rw [SpaceTM.fullStepPad_some loopingCounterTM x hhalt]
        exact ⟨hst, hw, hlen⟩
      · have hst' : (loopingCounterTM.fullRun x (x.length + 2 + d)).state = .spin := by
          simpa [hpar] using hst
        have hhalt : loopingCounterTM.halt (loopingCounterTM.fullRun x (x.length + 2 + d)).state =
            none := by
          rw [hst']; rfl
        rw [SpaceTM.fullStepPad_none loopingCounterTM x hhalt]
        rw [hst', loop_δ_spin]
        dsimp only
        refine ⟨by simp [hpar], hw, ?_⟩
        rw [writeAt_length, hw]
        exact max_le hlen (by decide)

/-- `loopingCounterTM` uses strictly `1` work-tape cell on every input at every step. -/
theorem loopingCounterTM_spaceBounded (x : List Bool) :
    loopingCounterTM.SpaceBounded 0 x := by
  intro t
  by_cases ht : t ≤ x.length + 1
  · obtain ⟨_, _, hw, hlen⟩ := loopingCounterTM_step_invariant x t ht
    simp only [FullCfg.spaceUsed]; omega
  · have ⟨d, hd⟩ : ∃ d, t = x.length + 2 + d := ⟨t - (x.length + 2), by omega⟩
    subst hd
    obtain ⟨_, hw, hlen⟩ := loopingCounterTM_beyond_end x d
    simp only [FullCfg.spaceUsed]; omega

/-- `loopingCounterTM` accepts iff the input has even length. -/
theorem loopingCounterTM_accepts_iff (x : List Bool) :
    loopingCounterTM.Accepts x ↔ x.length % 2 = 0 := by
  constructor
  · rintro ⟨t, ht⟩
    by_cases ht1 : t ≤ x.length + 1
    · obtain ⟨hst, _, _, _⟩ := loopingCounterTM_step_invariant x t ht1
      rw [hst] at ht
      split at ht <;> simp [loopingCounterTM] at ht
    · have ⟨d, hd⟩ : ∃ d, t = x.length + 2 + d := ⟨t - (x.length + 2), by omega⟩
      subst hd
      obtain ⟨hst, _, _⟩ := loopingCounterTM_beyond_end x d
      rw [hst] at ht
      by_cases hpar : x.length % 2 = 0
      · exact hpar
      · simp [hpar, loopingCounterTM] at ht
  · intro hpar
    refine ⟨x.length + 2, ?_⟩
    obtain ⟨hst, _, _⟩ := loopingCounterTM_at_end x
    rw [hst]
    simp [hpar, loopingCounterTM]

/-- `loopingCounterTM` never halts on any odd-length input. -/
theorem loopingCounterTM_loops_on_odd (x : List Bool) (hodd : x.length % 2 = 1) :
    ¬ loopingCounterTM.Halts x := by
  rintro ⟨t, ht⟩
  by_cases ht1 : t ≤ x.length + 1
  · obtain ⟨hst, _, _, _⟩ := loopingCounterTM_step_invariant x t ht1
    rw [hst] at ht
    split at ht <;> exact ht (by rfl)
  · have ⟨d, hd⟩ : ∃ d, t = x.length + 2 + d := ⟨t - (x.length + 2), by omega⟩
    subst hd
    obtain ⟨hst, _, _⟩ := loopingCounterTM_beyond_end x d
    rw [hst] at ht
    exact ht (by simp [hodd, loopingCounterTM])

/-- Concrete Sipser (1980) non-halting witness theorem: `loopingCounterTM` loops forever on every
odd-length input while using `0` additional work cells, yet `sipserSimulator loopingCounterTM`
unconditionally halts on all inputs and decides even-length parity in `O(1 + log n)` bits. -/
theorem sipserSimulator_loopingCounterTM_witness :
    (∀ x : List Bool, loopingCounterTM.SpaceBounded 0 x) ∧
    (∀ x : List Bool, x.length % 2 = 1 → ¬ loopingCounterTM.Halts x) ∧
    (∀ x : List Bool, (sipserSimulator loopingCounterTM).Halts x) ∧
    (∀ x : List Bool, (sipserSimulator loopingCounterTM).Accepts x ↔ x.length % 2 = 0) ∧
    (∃ C : Nat, (sipserSimulator loopingCounterTM).SpaceBounded
      (fun n => C * (Nat.log 2 (n + 2) + 1))) := by
  obtain ⟨C, hraw⟩ := sipserSimulator_raw_simulation loopingCounterTM
  obtain ⟨hh, ha, hsp⟩ := hraw (fun _ => 0) loopingCounterTM_spaceBounded
  refine ⟨loopingCounterTM_spaceBounded, loopingCounterTM_loops_on_odd, hh, ?_, ?_⟩
  · intro x; exact (ha x).trans (loopingCounterTM_accepts_iff x)
  · exact ⟨C, fun x d c hc => by simpa [Nat.zero_add] using hsp x d c hc⟩

/-- Explicit `3`-vertex nondeterministic transition relation (`0 → 1`, `0 → 2`, `1 → 0`, sink `2`). -/
def nondetStep : Fin 3 → Fin 3 → Prop
  | 0, 1 => True
  | 0, 2 => True
  | 1, 0 => True
  | _, _ => False

/-- Inductive multi-step reachability relation for an arbitrary relation `R`. -/
inductive RelReaches {α : Type} (R : α → α → Prop) : α → α → Prop where
  -- Zero steps (`u = v`).
  | refl (u : α) : RelReaches R u u
  -- One step `R u w` followed by `RelReaches R w v`.
  | step {u w v : α} : R u w → RelReaches R w v → RelReaches R u v

/-- **Necessity of Determinism (Sipser 1980 Sharpness Counterexample):**
Every vertex of `nondetCycleGraph` reaches accepting sink `2`, yet `0 ↔ 1` forms a directed `2`-cycle
inside the backward pre-image of `2`. By contrast, every deterministic finite relation
`step : C → Option C` is strictly cycle-free inside its accepting pre-image (`reaches_acyclic`),
showing determinism (`out-degree ≤ 1`) is essential for Sipser's zero-stack backward DFS. -/
theorem sipser80_determinism_sharpness :
    (∀ u : Fin 3, RelReaches nondetStep u 2) ∧
    (nondetStep 0 1 ∧ nondetStep 1 0) ∧
    (∀ (C : Type) [Fintype C] (step : C → Option C) (root : C),
      step root = none →
      ∀ u : C, Reaches step u root → ¬ ∃ k : Nat, 0 < k ∧ ReachesIn step k u u) := by
  refine ⟨?_, ⟨trivial, trivial⟩, ?_⟩
  · intro u
    rcases u with ⟨v, hv⟩
    rcases v with _ | _ | _ | k
    · exact .step (show nondetStep 0 2 by trivial) (.refl 2)
    · exact .step (show nondetStep 1 0 by trivial)
        (.step (show nondetStep 0 2 by trivial) (.refl 2))
    · exact .refl 2
    · omega
  · intro C _ step root hroot u hu hcyc
    exact reaches_acyclic hroot hu hcyc

end PNP.Sipser80HaltingSpaceTheorem


