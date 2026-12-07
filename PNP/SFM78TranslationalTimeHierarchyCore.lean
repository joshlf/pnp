/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SFM78NondetMachineAndPaddingCore

/-!
# Seiferas–Fischer–Meyer (1978) Nondeterministic Time Hierarchy & Translational Padding

This module proves the flagship theorems of:

> Joel I. Seiferas, Michael J. Fischer, and Albert R. Meyer,
> *"Separating Nondeterministic Time Complexity Classes"*,
> *Journal of the ACM* **25**(1):146–167 (January 1978), `doi:10.1145/322047.322061`.

## Main Results

1. **Flagship Theorem 1 — Tight Nondeterministic Time Hierarchy (`sfm78_nondet_time_hierarchy`):**
   - Defines the translational little-o growth condition `TranslationalLittleO t₁ t₂`:
     `∀ C, ∃ N₀, ∀ n ≥ N₀, C * t₁ (n + 1) ≤ t₂ n`.
   - Proves the translational band-chain contradiction lemma (`sfm78_band_contradiction`): any
     machine `M_e ∈ InNTIME t₁` agreeing with `sfmDiagLang cp c_clk` across a band `[a_k, b_k]`
     with `unmixFst k = e` and `a_k - 1 ≥ N₀` forces the impossible cycle
     `M_e(1^{a_k}) ↔ M_e(1^{a_k + 1}) ↔ ... ↔ M_e(1^{b_k}) ↔ ¬ M_e(1^{a_k})`.
   - Establishes `sfmDiagLang cp c_clk ∈ InNTIME t₂` and `sfmDiagLang cp c_clk ∉ InNTIME t₁`
     for every time-constructible `t₂` with `TranslationalLittleO t₁ t₂` (and full strict
     inclusion `InNTIME t₁ ⊊ InNTIME t₂` whenever `t₁` is nondecreasing).
2. **Concrete Hierarchy Instantiations (`Section 2`):**
   - All polynomial exponents: `∀ k ≥ 1, NTIME((n + 2)^k) ⊊ NTIME((n + 2)^(k + 1))`.
   - Linear-to-quasilinear: `NTIME(n + 2) ⊊ NTIME((n + 2) * (Nat.log 2 (n + 2) + 1))`.
   - Linear-to-fractional power (`n^{1 + 2^{-d}}` for all `d`):
     `NTIME(n + 2) ⊊ NTIME((n + 2) * (iterSqrt d (n + 2) + 1))`.
   - Linear-exponential ladder: `∀ c ≥ 1, NTIME(2^(c * n)) ⊊ NTIME(2^((c + 1) * n))`,
     including `NTIME(2^n) ⊊ NTIME(2^(2 * n))`.
   - Unconditional separation **`NP ⊊ NEXP`** (`InNP ⊆ InNEXP ∧ ∃ L, InNEXP L ∧ ¬ InNP L`,
     and `InNP ≠ InNEXP`) via the `2^n` vs `2^(2 * n)` translational boundary.
3. **Flagship Theorem 2 — Translational Padding & Upward Collapse (`sfm78_translational_padding`,
   `sfm78_poly_exp_hierarchies`):**
   - Proves `padLang_inNTIME` (via `.unpadExec`) and `unpad_inNTIME` (via `.padExec`).
   - Proves **SFM78 Translational Padding (`sfm78_translational_padding`):** for any
     time-constructible padding `p` and `f, g` with `n + 1 ≤ f n, g n`,
     `(∀ L, InNTIME f L ↔ InNTIME g L) → (∀ L, InNTIME (f ∘ p) L ↔ InNTIME (g ∘ p) L)`.
   - Packages the complete polynomial/exponential hierarchies, `NP ⊊ NEXP`, and translational
     padding into `sfm78_poly_exp_hierarchies`.
-/

set_option autoImplicit false

namespace PNP.SFM78

/-! ## Section 1: Translational Little-o and Flagship Theorem 1 (`sfm78_nondet_time_hierarchy`) -/

/-- Seiferas–Fischer–Meyer translational growth condition `t₁(n + 1) = o(t₂(n))`: for every
linear multiplier `C`, `C * t₁(n + 1) ≤ t₂(n)` holds for all sufficiently large `n`. -/
def TranslationalLittleO (t1 t2 : ℕ → ℕ) : Prop :=
  ∀ C : ℕ, ∃ N0 : ℕ, ∀ n ≥ N0, C * t1 (n + 1) ≤ t2 n

/-- Nondecreasing bound predicate: `a ≤ b → t a ≤ t b`. -/
def IsMonotoneBound (t : ℕ → ℕ) : Prop :=
  ∀ a b : ℕ, a ≤ b → t a ≤ t b

/-- Sum of `f i` for `i < N`, used to bound finite prefixes without importing `BigOperators`. -/
def prefixSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | N + 1 => prefixSum f N + f N

/-- Every element `i < N` satisfies `f i ≤ prefixSum f N`. -/
theorem le_prefixSum (f : ℕ → ℕ) {i N : ℕ} (hi : i < N) : f i ≤ prefixSum f N := by
  induction N with
  | zero => omega
  | succ m ih =>
    simp only [prefixSum]
    by_cases hlt : i < m
    · have := ih hlt; omega
    · have heq : i = m := by omega
      subst heq; omega

/-- If `t₁` is nondecreasing, `1 ≤ t₂ n` for all `n`, and `TranslationalLittleO t₁ t₂`, then
`t₁` is big-O dominated by `t₂`: `∃ M > 0, ∀ n, t₁ n ≤ M * t₂ n`. -/
theorem translationalLittleO_dom_of_mono {t1 t2 : ℕ → ℕ}
    (hmono : IsMonotoneBound t1) (ht2 : ∀ n, 1 ≤ t2 n)
    (ho : TranslationalLittleO t1 t2) :
    ∃ M : ℕ, 0 < M ∧ ∀ n, t1 n ≤ M * t2 n := by
  obtain ⟨N0, hN0⟩ := ho 1
  refine ⟨prefixSum t1 N0 + 1, by omega, fun n => ?_⟩
  by_cases hlt : n < N0
  · have h1 : t1 n ≤ prefixSum t1 N0 := le_prefixSum t1 hlt
    have h2 : prefixSum t1 N0 + 1 ≤ (prefixSum t1 N0 + 1) * t2 n :=
      Nat.le_mul_of_pos_right _ (ht2 n)
    omega
  · have hge : N0 ≤ n := by omega
    have h1 : t1 n ≤ t1 (n + 1) := hmono n (n + 1) (by omega)
    have h2 : t1 (n + 1) ≤ t2 n := by simpa using hN0 n hge
    have h3 : t2 n ≤ (prefixSum t1 N0 + 1) * t2 n := Nat.le_mul_of_pos_left _ (by omega)
    omega

/-- **Translational Chain Induction Lemma:** If a Boolean predicate `P : ℕ → Bool` satisfies
`P m = P (m + 1)` for every interior index `a ≤ m < b`, then `P a = P b`. -/
theorem chain_eq_of_step_eq (P : ℕ → Bool) {a b : ℕ} (hle : a ≤ b)
    (hstep : ∀ m, a ≤ m → m < b → P m = P (m + 1)) :
    P a = P b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega) (fun m hm1 hm2 => hstep m hm1 (by omega))
    have hlast := hstep (a + k) (by omega) (by omega)
    simpa [Nat.add_assoc] using hprev.trans hlast

/-- **Interior Translational Simulation Equation:** On any interior position `a_k ≤ m < b_k`
of band `k` (with machine code `e = unmixFst k`), if `c * t₁(m + 1) ≤ t₂(m) / (e + 1)` and
`decodeProg e` decides `L` in `InNTIME t₁` with constant `c`, then
`sfmDiagLang cp c_clk (unary m) = L (unary (m + 1))`. -/
theorem sfmDiagLang_interior_eq {cp : ClockProg} {c_clk : ℕ} {t1 t2 : ℕ → ℕ}
    (hclk : ValidClock cp c_clk t2) {L : Language} {p : NTProg} {c : ℕ}
    (hsound : ∀ x, Accepts p x → L x = true)
    (hcomp : ∀ x, L x = true → AcceptsIn p x (c * t1 x.length))
    {k m : ℕ} (hlo : bandStart cp k ≤ m) (hlt : m < bandEnd cp k)
    (he : unmixFst k = encodeProg p)
    (hbudget : ((encodeProg p + 1) * c) * t1 (m + 1) ≤ t2 m) :
    sfmDiagLang cp c_clk (unary m) = L (unary (m + 1)) := by
  have hm_pos : 1 ≤ m := Nat.le_trans (bandStart_pos cp k) hlo
  have hspec := findBandClocked_spec hclk hm_pos
  have hidx : (findBandClocked cp c_clk m).bandIdx = k :=
    findBandClocked_bandIdx_eq hclk hlo (Nat.le_of_lt hlt)
  have hend_false : (findBandClocked cp c_clk m).isEnd = false := by
    rw [hspec.2.2.2.1, hidx]
    simp [Nat.ne_of_lt hlt]
  have hdiv : c * t1 (m + 1) ≤ clockVal cp m / (encodeProg p + 1) := by
    rw [hclk.2.2.1 m]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
      calc c * t1 (m + 1) * (encodeProg p + 1)
          = (encodeProg p + 1) * c * t1 (m + 1) := by
            rw [Nat.mul_comm (c * t1 (m + 1)), ← Nat.mul_assoc]
        _ ≤ t2 m := hbudget)
  apply Bool.eq_iff_iff.mpr
  unfold sfmDiagLang
  simp only [unary_length, isUnaryWord_unary, Bool.not_true, Bool.false_or,
    show (m == 0) = false by simp [show m ≠ 0 by omega], Bool.false_eq_true, ↓reduceIte,
    hend_false, hidx, he, decodeProg_encodeProg]
  have hiff := acceptsIn_iff_any_wordsUpTo p (unary (m + 1)) (clockVal cp m / (encodeProg p + 1))
  rw [← hiff]
  exact inNTIME_acceptsIn_iff hsound hcomp (by simpa [unary_length] using hdiv)

/-- **Sparse Endpoint Complementation Equation:** At the right endpoint `b_k = bandEnd cp k`
of band `k` (with machine code `e = unmixFst k`), if `((e + 1) * c) * t₁(a_k) ≤ t₂(a_k - 1)`
and `decodeProg e` decides `L` in `InNTIME t₁` with constant `c`, then
`sfmDiagLang cp c_clk (unary b_k) = !L (unary a_k)`. -/
theorem sfmDiagLang_endpoint_eq {cp : ClockProg} {c_clk : ℕ} {t1 t2 : ℕ → ℕ}
    (hclk : ValidClock cp c_clk t2) {L : Language} {p : NTProg} {c : ℕ}
    (hsound : ∀ x, Accepts p x → L x = true)
    (hcomp : ∀ x, L x = true → AcceptsIn p x (c * t1 x.length))
    {k : ℕ} (he : unmixFst k = encodeProg p)
    (hbudget : ((encodeProg p + 1) * c) * t1 (bandStart cp k) ≤ t2 (bandStart cp k - 1)) :
    sfmDiagLang cp c_clk (unary (bandEnd cp k)) = !L (unary (bandStart cp k)) := by
  set a := bandStart cp k
  set b := bandEnd cp k
  have ha_pos : 1 ≤ a := bandStart_pos cp k
  have hab : a < b := bandStart_lt_bandEnd cp k
  have hb_pos : 1 ≤ b := by omega
  have hspec := findBandClocked_spec hclk hb_pos
  have hidx : (findBandClocked cp c_clk b).bandIdx = k :=
    findBandClocked_bandIdx_eq hclk (Nat.le_of_lt hab) (Nat.le_refl b)
  have hend_true : (findBandClocked cp c_clk b).isEnd = true := by
    rw [hspec.2.2.2.1, hidx]; simp [b]
  have hstart_eq : (findBandClocked cp c_clk b).bandStart = a := by
    rw [hspec.2.2.1, hidx]
  have hprev_eq : (findBandClocked cp c_clk b).prevClock = clockVal cp (a - 1) := by
    rw [hspec.2.2.2.2.1 hend_true, hidx]
  have hdiv : c * t1 a ≤ clockVal cp (a - 1) / (encodeProg p + 1) := by
    rw [hclk.2.2.1 (a - 1)]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
      calc c * t1 a * (encodeProg p + 1)
          = (encodeProg p + 1) * c * t1 a := by
            rw [Nat.mul_comm (c * t1 a), ← Nat.mul_assoc]
        _ ≤ t2 (a - 1) := hbudget)
  apply Bool.eq_iff_iff.mpr
  unfold sfmDiagLang
  simp only [unary_length, isUnaryWord_unary, Bool.not_true, Bool.false_or,
    show (b == 0) = false by simp [show b ≠ 0 by omega], Bool.false_eq_true, ↓reduceIte,
    hend_true, hidx, he, hstart_eq, hprev_eq, decodeProg_encodeProg, Bool.not_eq_true']
  have hiff := acceptsIn_iff_any_wordsUpTo p (unary a) (clockVal cp (a - 1) / (encodeProg p + 1))
  have hacc : AcceptsIn p (unary a) (clockVal cp (a - 1) / (encodeProg p + 1)) ↔ L (unary a) = true :=
    inNTIME_acceptsIn_iff hsound hcomp (by simpa [unary_length] using hdiv)
  constructor
  · intro hfalse
    have hnot : ¬ AcceptsIn p (unary a) (clockVal cp (a - 1) / (encodeProg p + 1)) := by
      rw [hiff]; simp [hfalse]
    cases hL : L (unary a) with
    | false => rfl
    | true => exact absurd (hacc.mpr hL) hnot
  · intro hLfalse
    by_contra hne
    have htrue : (wordsUpTo (clockVal cp (a - 1) / (encodeProg p + 1))).any
        (fun w' => evalOut p (unary a) w' (clockVal cp (a - 1) / (encodeProg p + 1)) == some true) =
        true := by
      cases hval : (wordsUpTo (clockVal cp (a - 1) / (encodeProg p + 1))).any
          (fun w' => evalOut p (unary a) w' (clockVal cp (a - 1) / (encodeProg p + 1)) == some true) with
      | false => exact absurd hval hne
      | true => rfl
    have hLtrue : L (unary a) = true := hacc.mp (hiff.mpr htrue)
    rw [hLfalse] at hLtrue
    cases hLtrue

/-- **SFM78 Band-Chain Diagonalization Contradiction (`sfm78_band_contradiction`):**
No language `L` decided in `InNTIME t₁` can coincide with `sfmDiagLang cp c_clk` on all
unary inputs whenever `ValidClock cp c_clk t₂` and `TranslationalLittleO t₁ t₂`. -/
theorem sfm78_band_contradiction {cp : ClockProg} {c_clk : ℕ} {t1 t2 : ℕ → ℕ}
    (hclk : ValidClock cp c_clk t2) (ho : TranslationalLittleO t1 t2) :
    ¬ InNTIME t1 (sfmDiagLang cp c_clk) := by
  rintro ⟨p, c, _, hsound, hcomp⟩
  let e := encodeProg p
  obtain ⟨N0, hN0⟩ := ho ((e + 1) * c)
  let k := mixNat e (N0 + 1)
  have he : unmixFst k = e := unmixFst_mixNat e (N0 + 1)
  have hk_ge : N0 + 1 ≤ k := le_mixNat_right e (N0 + 1)
  have ha_ge : N0 + 2 ≤ bandStart cp k := by
    have := succ_le_bandStart cp k; omega
  have hab : bandStart cp k < bandEnd cp k := bandStart_lt_bandEnd cp k
  -- Step 1: Interior translational shift chain `L(1^m) = L(1^(m+1))` across `[a_k, b_k)`.
  have hstep : ∀ m, bandStart cp k ≤ m → m < bandEnd cp k →
      sfmDiagLang cp c_clk (unary m) = sfmDiagLang cp c_clk (unary (m + 1)) := by
    intro m hm1 hm2
    exact sfmDiagLang_interior_eq hclk hsound hcomp hm1 hm2 he (hN0 m (by omega))
  -- Step 2: Collapse the entire band chain to `L(1^{a_k}) = L(1^{b_k})`.
  have hchain : sfmDiagLang cp c_clk (unary (bandStart cp k)) =
      sfmDiagLang cp c_clk (unary (bandEnd cp k)) :=
    chain_eq_of_step_eq (fun m => sfmDiagLang cp c_clk (unary m)) (Nat.le_of_lt hab) hstep
  -- Step 3: Sparse endpoint complementation gives `L(1^{b_k}) = !L(1^{a_k})`.
  have ha_sub_succ : (bandStart cp k - 1) + 1 = bandStart cp k := by omega
  have hbud_end : ((e + 1) * c) * t1 (bandStart cp k) ≤ t2 (bandStart cp k - 1) := by
    simpa [ha_sub_succ] using hN0 (bandStart cp k - 1) (by omega)
  have hend : sfmDiagLang cp c_clk (unary (bandEnd cp k)) =
      !sfmDiagLang cp c_clk (unary (bandStart cp k)) :=
    sfmDiagLang_endpoint_eq hclk hsound hcomp he hbud_end
  -- Step 4: Contradiction `b = !b`.
  rw [hchain] at hend
  cases hb : sfmDiagLang cp c_clk (unary (bandEnd cp k)) <;> simp [hb] at hend

/-- **Flagship Theorem 1 (Seiferas–Fischer–Meyer 1978 — Tight Nondeterministic Time Hierarchy):**
For any bounding functions `t₁, t₂ : ℕ → ℕ` with `TimeConstructible t₂` and
`TranslationalLittleO t₁ t₂` (`t₁(n + 1) = o(t₂(n))`), there exists an explicit
100%-computable language `L` separating `InNTIME t₂` from `InNTIME t₁`:
`InNTIME t₂ L ∧ ¬ InNTIME t₁ L`. -/
theorem sfm78_nondet_time_hierarchy {t1 t2 : ℕ → ℕ}
    (ht2 : TimeConstructible t2) (ho : TranslationalLittleO t1 t2) :
    ∃ L : Language, InNTIME t2 L ∧ ¬ InNTIME t1 L := by
  rcases ht2 with ⟨cp, c_clk, hclk⟩
  exact ⟨sfmDiagLang cp c_clk, sfmDiagLang_inNTIME hclk, sfm78_band_contradiction hclk ho⟩

/-- **Strict Inclusion Form (`sfm78_nondet_time_hierarchy_strict`):**
When `t₁` is additionally nondecreasing (`IsMonotoneBound t₁`), `InNTIME t₁` is a strict
subset of `InNTIME t₂`: every language in `InNTIME t₁` lies in `InNTIME t₂`, and there exists
a computable language in `InNTIME t₂ \ InNTIME t₁`. -/
theorem sfm78_nondet_time_hierarchy_strict {t1 t2 : ℕ → ℕ}
    (hmono : IsMonotoneBound t1) (ht2 : TimeConstructible t2) (ho : TranslationalLittleO t1 t2) :
    (∀ L : Language, InNTIME t1 L → InNTIME t2 L) ∧
    (∃ L : Language, InNTIME t2 L ∧ ¬ InNTIME t1 L) := by
  rcases ht2 with ⟨cp, c_clk, hclk⟩
  obtain ⟨M, hM, hdom⟩ := translationalLittleO_dom_of_mono hmono
    (fun n => by have := hclk.2.1 n; omega) ho
  exact ⟨fun _ hL => inNTIME_mono M hM hdom hL,
    ⟨sfmDiagLang cp c_clk, sfmDiagLang_inNTIME hclk, sfm78_band_contradiction hclk ho⟩⟩

/-! ## Section 2: Polynomial, Quasilinear, Fractional-Power, and Exponential Hierarchies + `NP ⊊ NEXP` -/

/-- Translational little-o between consecutive polynomial bounds `(n + 2)^k` and `(n + 2)^(k + 1)`. -/
theorem translationalLittleO_poly_succ (k : ℕ) :
    TranslationalLittleO (fun n => (n + 2) ^ k) (fun n => (n + 2) ^ (k + 1)) := by
  intro C
  refine ⟨C * 2 ^ k, fun n hn => ?_⟩
  have h1 : n + 1 + 2 ≤ 2 * (n + 2) := by omega
  have h2 : (n + 1 + 2) ^ k ≤ (2 * (n + 2)) ^ k := Nat.pow_le_pow_left h1 k
  calc
    C * (n + 1 + 2) ^ k ≤ C * (2 * (n + 2)) ^ k := Nat.mul_le_mul_left C h2
    _ = C * (2 ^ k * (n + 2) ^ k) := by rw [Nat.mul_pow]
    _ = (C * 2 ^ k) * (n + 2) ^ k := (Nat.mul_assoc C (2 ^ k) _).symm
    _ ≤ (n + 2) * (n + 2) ^ k := Nat.mul_le_mul_right _ (by omega)
    _ = (n + 2) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- **Polynomial Nondeterministic Time Hierarchy:**
For every `k ≥ 1`, `NTIME((n + 2)^k) ⊊ NTIME((n + 2)^(k + 1))`. -/
theorem sfm78_poly_hierarchy {k : ℕ} (hk : 1 ≤ k) :
    (∀ L : Language, InNTIME (fun n => (n + 2) ^ k) L →
      InNTIME (fun n => (n + 2) ^ (k + 1)) L) ∧
    (∃ L : Language, InNTIME (fun n => (n + 2) ^ (k + 1)) L ∧
      ¬ InNTIME (fun n => (n + 2) ^ k) L) :=
  sfm78_nondet_time_hierarchy_strict
    (fun _ _ hab => Nat.pow_le_pow_left (by omega) k)
    (timeConstructible_poly (by omega))
    (translationalLittleO_poly_succ k)

/-- Translational little-o from linear `n + 2` to quasilinear `(n + 2) * (log₂(n + 2) + 1)`. -/
theorem translationalLittleO_linear_quasilinear :
    TranslationalLittleO (fun n => n + 2) (fun n => (n + 2) * (Nat.log 2 (n + 2) + 1)) := by
  intro C
  refine ⟨2 ^ (2 * C), fun n hn => ?_⟩
  have hlog : 2 * C ≤ Nat.log 2 (n + 2) := by
    exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
  have h1 : C * (n + 1 + 2) ≤ (2 * C) * (n + 2) := by
    have : n + 1 + 2 ≤ 2 * (n + 2) := by omega
    calc C * (n + 1 + 2) ≤ C * (2 * (n + 2)) := Nat.mul_le_mul_left C this
      _ = (2 * C) * (n + 2) := by rw [← Nat.mul_assoc, Nat.mul_comm C 2]
  have h2 : (2 * C) * (n + 2) ≤ (Nat.log 2 (n + 2) + 1) * (n + 2) :=
    Nat.mul_le_mul_right (n + 2) (by omega)
  dsimp only
  rw [Nat.mul_comm (n + 2)]
  exact Nat.le_trans h1 h2

/-- **Linear-to-Quasilinear Nondeterministic Separation:**
`NTIME(n + 2) ⊊ NTIME((n + 2) * (Nat.log 2 (n + 2) + 1))`. -/
theorem sfm78_linear_to_quasilinear :
    (∀ L : Language, InNTIME (fun n => n + 2) L →
      InNTIME (fun n => (n + 2) * (Nat.log 2 (n + 2) + 1)) L) ∧
    (∃ L : Language, InNTIME (fun n => (n + 2) * (Nat.log 2 (n + 2) + 1)) L ∧
      ¬ InNTIME (fun n => n + 2) L) :=
  sfm78_nondet_time_hierarchy_strict
    (fun _ _ hab => by omega)
    timeConstructible_quasilinear_log
    translationalLittleO_linear_quasilinear

/-- Translational little-o from linear `n + 2` to fractional superlinear
`(n + 2) * (iterSqrt d (n + 2) + 1)` (growth `n^{1 + 2^{-d}}`) for every `d : ℕ`. -/
theorem translationalLittleO_linear_iterSqrt (d : ℕ) :
    TranslationalLittleO (fun n => n + 2) (fun n => (n + 2) * (iterSqrt d (n + 2) + 1)) := by
  intro C
  refine ⟨(2 * C) ^ (2 ^ d), fun n hn => ?_⟩
  have hiter : 2 * C ≤ iterSqrt d (n + 2) := by
    calc 2 * C = iterSqrt d ((2 * C) ^ (2 ^ d)) := (iterSqrt_pow_two_pow d (2 * C)).symm
      _ ≤ iterSqrt d (n + 2) := iterSqrt_mono d (by omega)
  have h1 : C * (n + 1 + 2) ≤ (2 * C) * (n + 2) := by
    have : n + 1 + 2 ≤ 2 * (n + 2) := by omega
    calc C * (n + 1 + 2) ≤ C * (2 * (n + 2)) := Nat.mul_le_mul_left C this
      _ = (2 * C) * (n + 2) := by rw [← Nat.mul_assoc, Nat.mul_comm C 2]
  have h2 : (2 * C) * (n + 2) ≤ (iterSqrt d (n + 2) + 1) * (n + 2) :=
    Nat.mul_le_mul_right (n + 2) (by omega)
  dsimp only
  rw [Nat.mul_comm (n + 2)]
  exact Nat.le_trans h1 h2

/-- **Linear-to-Arbitrarily-Small-Exponent Separation (`NTIME(n) ⊊ NTIME(n^{1 + 2^{-d}})`):**
For every `d : ℕ`, `NTIME(n + 2) ⊊ NTIME((n + 2) * (iterSqrt d (n + 2) + 1))`. -/
theorem sfm78_linear_to_fractional_pow (d : ℕ) :
    (∀ L : Language, InNTIME (fun n => n + 2) L →
      InNTIME (fun n => (n + 2) * (iterSqrt d (n + 2) + 1)) L) ∧
    (∃ L : Language, InNTIME (fun n => (n + 2) * (iterSqrt d (n + 2) + 1)) L ∧
      ¬ InNTIME (fun n => n + 2) L) :=
  sfm78_nondet_time_hierarchy_strict
    (fun _ _ hab => by omega)
    (timeConstructible_iterSqrt d)
    (translationalLittleO_linear_iterSqrt d)

/-- Translational little-o between linear-exponential bounds `2^(c * n)` and `2^((c + 1) * n)`. -/
theorem translationalLittleO_expLinear_succ (c : ℕ) :
    TranslationalLittleO (fun n => 2 ^ (c * n)) (fun n => 2 ^ ((c + 1) * n)) := by
  intro C
  refine ⟨C + c, fun n hn => ?_⟩
  have hC : C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
  calc
    C * 2 ^ (c * (n + 1)) ≤ 2 ^ C * 2 ^ (c * (n + 1)) := Nat.mul_le_mul_right _ hC
    _ = 2 ^ (C + c * (n + 1)) := (Nat.pow_add 2 C (c * (n + 1))).symm
    _ ≤ 2 ^ ((c + 1) * n) := by
      apply Nat.pow_le_pow_right (by omega)
      have h1 : c * (n + 1) = c * n + c := by rw [Nat.mul_add, Nat.mul_one]
      have h2 : (c + 1) * n = c * n + n := by rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Exponential Nondeterministic Time Hierarchy:**
For every `c ≥ 1`, `NTIME(2^(c * n)) ⊊ NTIME(2^((c + 1) * n))`. -/
theorem sfm78_exp_hierarchy {c : ℕ} (hc : 1 ≤ c) :
    (∀ L : Language, InNTIME (fun n => 2 ^ (c * n)) L →
      InNTIME (fun n => 2 ^ ((c + 1) * n)) L) ∧
    (∃ L : Language, InNTIME (fun n => 2 ^ ((c + 1) * n)) L ∧
      ¬ InNTIME (fun n => 2 ^ (c * n)) L) :=
  sfm78_nondet_time_hierarchy_strict
    (fun _ _ hab => Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left c hab))
    (timeConstructible_expLinear (by omega))
    (translationalLittleO_expLinear_succ c)

/-- Explicit `NTIME(2^n) ⊊ NTIME(2^(2 * n))` separation. -/
theorem sfm78_exp1_vs_exp2 :
    (∀ L : Language, InNTIME (fun n => 2 ^ n) L → InNTIME (fun n => 2 ^ (2 * n)) L) ∧
    (∃ L : Language, InNTIME (fun n => 2 ^ (2 * n)) L ∧ ¬ InNTIME (fun n => 2 ^ n) L) := by
  simpa only [Nat.one_mul] using sfm78_exp_hierarchy (c := 1) (by omega)

/-- Elementary domination lemma: every polynomial `(n + 2)^k` (`k ≥ 1`) is `O(2^n)`. -/
theorem poly_le_const_mul_two_pow {k : ℕ} (hk : 1 ≤ k) :
    ∃ M : ℕ, 0 < M ∧ ∀ n, (n + 2) ^ k ≤ M * 2 ^ n := by
  refine ⟨(8 * k) ^ k, Nat.pow_pos (by omega), fun n => ?_⟩
  have hq : n / k + 3 ≤ 8 * 2 ^ (n / k) := by
    have h1 : n / k < 2 ^ (n / k) := Nat.lt_two_pow_self
    have h2 : 1 ≤ 2 ^ (n / k) := Nat.pow_pos (by omega)
    omega
  have hbase : n + 2 ≤ (8 * k) * 2 ^ (n / k) := by
    have hdiv : n < k * (n / k + 1) := by
      have hmod := Nat.mod_lt n (show 0 < k by omega)
      have hdm := Nat.div_add_mod n k
      have : k * (n / k + 1) = k * (n / k) + k := by rw [Nat.mul_add, Nat.mul_one]
      omega
    have h1 : n + 2 ≤ k * (n / k + 3) := by
      have : k * (n / k + 3) = k * (n / k + 1) + 2 * k := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm 2 k]; omega
      omega
    calc
      n + 2 ≤ k * (n / k + 3) := h1
      _ ≤ k * (8 * 2 ^ (n / k)) := Nat.mul_le_mul_left k hq
      _ = (8 * k) * 2 ^ (n / k) := by rw [← Nat.mul_assoc, Nat.mul_comm k 8]
  calc
    (n + 2) ^ k ≤ ((8 * k) * 2 ^ (n / k)) ^ k := Nat.pow_le_pow_left hbase k
    _ = (8 * k) ^ k * (2 ^ (n / k)) ^ k := Nat.mul_pow _ _ k
    _ = (8 * k) ^ k * 2 ^ ((n / k) * k) := by rw [← Nat.pow_mul]
    _ ≤ (8 * k) ^ k * 2 ^ n := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by omega)
      rw [Nat.mul_comm]
      exact Nat.mul_div_le n k

/-- Every `NP` language lies inside `InNTIME (fun n => 2 ^ n)`. -/
theorem inNP_subset_inNTIME_two_pow {L : Language} (hL : InNP L) :
    InNTIME (fun n => 2 ^ n) L := by
  rcases hL with ⟨k, hk, hnt⟩
  obtain ⟨M, hM, hdom⟩ := poly_le_const_mul_two_pow hk
  exact inNTIME_mono M hM hdom hnt

/-- **Unconditional Separation `NP ⊊ NEXP` (via the `2^n` vs `2^(2 * n)` translational boundary):**
`InNP ⊆ InNEXP`, and there exists a computable language in `InNEXP \ InNP` (hence `InNP ≠ InNEXP`). -/
theorem sfm78_np_strict_subset_nexp :
    (∀ L : Language, InNP L → InNEXP L) ∧
    (∃ L : Language, InNEXP L ∧ ¬ InNP L) ∧
    (InNP ≠ InNEXP) := by
  obtain ⟨L, hL_in, hL_out⟩ := sfm78_exp1_vs_exp2.2
  have hL_nexp : InNEXP L := inNE_subset_inNEXP ⟨2, by omega, hL_in⟩
  have hL_not_np : ¬ InNP L := fun hnp => hL_out (inNP_subset_inNTIME_two_pow hnp)
  refine ⟨fun _ h => inNP_subset_inNEXP h, ⟨L, hL_nexp, hL_not_np⟩, ?_⟩
  intro heq
  have hnp : InNP L := by rw [heq]; exact hL_nexp
  exact hL_not_np hnp

/-! ## Section 3: Translational Padding Lemma & Flagship Theorem 2 -/

/-- Padding into the lower class: if `L ∈ InNTIME (f ∘ p)` and `p` is time-constructible with
`∀ m, m + 1 ≤ f m`, then the padded language `padLang p L` belongs to `InNTIME f`. -/
theorem padLang_inNTIME {f p : ℕ → ℕ} {cp : ClockProg} {c_p : ℕ}
    (hp : ValidClock cp c_p p) (hf : ∀ m, m + 1 ≤ f m) {L : Language}
    (hL : InNTIME (fun n => f (p n)) L) :
    InNTIME f (padLang p L) := by
  rcases hL with ⟨M, c_M, hc_M, hsound, hcomp⟩
  refine ⟨.unpadExec cp c_p M, c_p + c_M + 3, by omega, ?_, ?_⟩
  · -- Soundness: any accepted word `y` validly unpads to `u` with `L u = true`.
    intro y ⟨T, w, _, hout⟩
    unfold evalOut at hout
    cases T with
    | zero => unfold evalNT at hout; simp at hout
    | succ T' =>
      unfold evalNT at hout
      simp only [Nat.succ_ne_zero, ↓reduceDIte] at hout
      cases hsp : stripPad y with
      | none =>
        simp only [hsp] at hout
        split at hout <;> simp at hout
      | some u =>
        simp only [hsp] at hout
        cases hec : evalClockFuel cp u.length (c_p * y.length) with
        | none =>
          simp only [hec] at hout
          split at hout <;> simp at hout
        | some m =>
          simp only [hec] at hout
          split at hout
          · split at hout
            · rename_i hoh heqm
              have hm_eq : m = y.length := beq_iff_eq.mp heqm
              have hval_m : p u.length = m := by
                unfold evalClockFuel at hec
                split at hec
                · simp only [Option.some.injEq] at hec
                  rw [← hp.2.2.1 u.length, hec]
                · cases hec
              have hunpad : unpadWord p y = some u := by
                unfold unpadWord
                rw [hsp]
                dsimp only
                rw [hval_m, hm_eq]
                simp
              cases hM : evalNT M u w (T' - (y.length + clockCost cp u.length)) with
              | none => simp [hM] at hout
              | some r =>
                rcases r with ⟨b, s⟩
                simp [hM] at hout
                have haccM : Accepts M u := by
                  let Tsub := max w.length (T' - (y.length + clockCost cp u.length))
                  refine ⟨Tsub, w, Nat.le_max_left _ _, ?_⟩
                  unfold evalOut
                  rw [evalNT_mono M u w (Nat.le_max_right _ _) hM]
                  simp [hout]
                unfold padLang
                rw [hunpad]
                exact hsound u haccM
            · simp at hout
          · simp at hout
  · -- Completeness: every `y` with `padLang p L y = true` is accepted within `(c_p + c_M + 3) * f |y|`.
    intro y hy
    unfold padLang at hy
    cases hunp : unpadWord p y with
    | none => simp [hunp] at hy
    | some u =>
      simp only [hunp] at hy
      obtain ⟨_, hylen, _⟩ := unpadWord_sound hunp
      have hsp : stripPad y = some u := by
        unfold unpadWord at hunp
        cases h0 : stripPad y with
        | none => simp [h0] at hunp
        | some u0 =>
          simp only [h0] at hunp
          split at hunp
          · simp only [Option.some.injEq] at hunp; subst hunp; rfl
          · cases hunp
      obtain ⟨w, hw_len, hw_out⟩ := hcomp u hy
      have hcost_u : clockCost cp u.length ≤ c_p * y.length := by
        rw [hylen]; exact hp.2.2.2 u.length
      have hec : evalClockFuel cp u.length (c_p * y.length) = some y.length := by
        unfold evalClockFuel
        rw [ite_eq_left_iff.mpr (fun h => absurd hcost_u h), hp.2.2.1 u.length, ← hylen]
      have hfy : y.length + 1 ≤ f y.length := hf y.length
      have hoh_le : y.length + clockCost cp u.length + 1 + c_M * f y.length ≤
          (c_p + c_M + 3) * f y.length := by
        have h1 : c_p * y.length ≤ c_p * f y.length := Nat.mul_le_mul_left c_p (by omega)
        have h2 : (c_p + c_M + 3) * f y.length = c_p * f y.length + c_M * f y.length + 3 * f y.length := by
          rw [Nat.add_mul, Nat.add_mul]
        omega
      have hne_fuel : (c_p + c_M + 3) * f y.length ≠ 0 := by omega
      have hoh : y.length + clockCost cp u.length + 1 ≤ (c_p + c_M + 3) * f y.length := by omega
      have hsub_le : c_M * f (p u.length) ≤
          (c_p + c_M + 3) * f y.length - (y.length + clockCost cp u.length + 1) := by
        rw [← hylen]; omega
      have hw_le_total : w.length ≤ (c_p + c_M + 3) * f y.length := by
        dsimp only at hw_len
        rw [← hylen] at hw_len; omega
      refine ⟨w, hw_le_total, ?_⟩
      unfold evalOut at hw_out ⊢
      have hw_out' := evalOut_mono hsub_le hw_out
      unfold evalOut at hw_out'
      conv => lhs; unfold evalNT
      simp only [hne_fuel, ↓reduceDIte, hsp, hec]
      rw [dite_eq_left_iff.mpr (fun h => absurd hoh h)]
      simp only [beq_self_eq_true, ↓reduceIte]
      cases hM : evalNT M u w ((c_p + c_M + 3) * f y.length - (y.length + clockCost cp u.length + 1)) with
      | none => simp [hM] at hw_out'
      | some r => simp [hM] at hw_out' ⊢; exact hw_out'

/-- Unpadding back up: if `padLang p L ∈ InNTIME g` and `p` is time-constructible with
`∀ m, m + 1 ≤ g m`, then `L ∈ InNTIME (g ∘ p)`. -/
theorem unpad_inNTIME {g p : ℕ → ℕ} {cp : ClockProg} {c_p : ℕ}
    (hp : ValidClock cp c_p p) (hg : ∀ m, m + 1 ≤ g m) {L : Language}
    (hpad : InNTIME g (padLang p L)) :
    InNTIME (fun n => g (p n)) L := by
  rcases hpad with ⟨N, c_N, hc_N, hsound, hcomp⟩
  refine ⟨.padExec cp N, c_p + c_N + 3, by omega, ?_, ?_⟩
  · -- Soundness: acceptance of `.padExec cp N` on `x` yields acceptance of `N` on `padWord (p |x|) x`.
    intro x ⟨T, w, _, hout⟩
    unfold evalOut at hout
    cases T with
    | zero => unfold evalNT at hout; simp at hout
    | succ T' =>
      unfold evalNT at hout
      simp only [Nat.succ_ne_zero, ↓reduceDIte] at hout
      split at hout
      · split at hout
        · rename_i hoh hpad_ok
          cases hN : evalNT N (padWord (clockVal cp x.length) x) w
              (T' - (clockCost cp x.length + clockVal cp x.length)) with
          | none => simp [hN] at hout
          | some r =>
            rcases r with ⟨b, s⟩
            simp [hN] at hout
            have haccN : Accepts N (padWord (p x.length) x) := by
              let Tsub := max w.length (T' - (clockCost cp x.length + clockVal cp x.length))
              refine ⟨Tsub, w, Nat.le_max_left _ _, ?_⟩
              unfold evalOut
              rw [← hp.2.2.1 x.length, evalNT_mono N _ w (Nat.le_max_right _ _) hN]
              simp [hout]
            have hpl := hsound (padWord (p x.length) x) haccN
            rwa [padLang_padWord (hp.2.1 x.length)] at hpl
        · simp at hout
      · simp at hout
  · -- Completeness: `L x = true` yields acceptance of `.padExec cp N` within `(c_p + c_N + 3) * g (p |x|)`.
    intro x hx
    have hpx : padLang p L (padWord (p x.length) x) = true := by
      rwa [padLang_padWord (hp.2.1 x.length)]
    obtain ⟨w, hw_len, hw_out⟩ := hcomp (padWord (p x.length) x) hpx
    have hplen : (padWord (p x.length) x).length = p x.length := padWord_length (hp.2.1 x.length)
    rw [hplen] at hw_len hw_out
    have hcost_x : clockCost cp x.length ≤ c_p * p x.length := hp.2.2.2 x.length
    have hgpx : p x.length + 1 ≤ g (p x.length) := hg (p x.length)
    have hoh_le : clockCost cp x.length + clockVal cp x.length + 1 + c_N * g (p x.length) ≤
        (c_p + c_N + 3) * g (p x.length) := by
      rw [hp.2.2.1 x.length]
      have h1 : c_p * p x.length ≤ c_p * g (p x.length) := Nat.mul_le_mul_left c_p (by omega)
      have h2 : (c_p + c_N + 3) * g (p x.length) =
          c_p * g (p x.length) + c_N * g (p x.length) + 3 * g (p x.length) := by
        rw [Nat.add_mul, Nat.add_mul]
      omega
    have hne_fuel : (c_p + c_N + 3) * g (p x.length) ≠ 0 := by omega
    have hoh : clockCost cp x.length + clockVal cp x.length + 1 ≤
        (c_p + c_N + 3) * g (p x.length) := by omega
    have hsub_le : c_N * g (p x.length) ≤
        (c_p + c_N + 3) * g (p x.length) - (clockCost cp x.length + clockVal cp x.length + 1) := by
      omega
    have hw_le_total : w.length ≤ (c_p + c_N + 3) * g (p x.length) := by
      have : c_N * g (p x.length) ≤ (c_p + c_N + 3) * g (p x.length) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    refine ⟨w, hw_le_total, ?_⟩
    have hw_out' := evalOut_mono hsub_le hw_out
    unfold evalOut at hw_out' ⊢
    conv => lhs; unfold evalNT
    simp only [hne_fuel, ↓reduceDIte]
    rw [dite_eq_left_iff.mpr (fun h => absurd hoh h)]
    have hpad_ok : x.length + 1 ≤ clockVal cp x.length := by
      rw [hp.2.2.1 x.length]; exact hp.2.1 x.length
    rw [ite_eq_left_iff.mpr (fun h => absurd hpad_ok h)]
    rw [hp.2.2.1 x.length]
    cases hN : evalNT N (padWord (p x.length) x) w
        ((c_p + c_N + 3) * g (p x.length) - (clockCost cp x.length + p x.length + 1)) with
    | none => rw [hp.2.2.1 x.length] at hw_out'; simp [hN] at hw_out'
    | some r => rw [hp.2.2.1 x.length] at hw_out'; simp [hN] at hw_out' ⊢; exact hw_out'

/-- **One-Way Translational Padding Transfer (`sfm78_translational_padding_inclusion`):**
If `InNTIME f ⊆ InNTIME g` and `p` is time-constructible with `∀ m, m + 1 ≤ f m, g m`, then
`InNTIME (f ∘ p) ⊆ InNTIME (g ∘ p)`. -/
theorem sfm78_translational_padding_inclusion {f g p : ℕ → ℕ}
    (hp : TimeConstructible p) (hf : ∀ m, m + 1 ≤ f m) (hg : ∀ m, m + 1 ≤ g m)
    (hinc : ∀ L : Language, InNTIME f L → InNTIME g L) :
    ∀ L : Language, InNTIME (fun n => f (p n)) L → InNTIME (fun n => g (p n)) L := by
  rcases hp with ⟨cp, c_p, hclk⟩
  intro L hL
  exact unpad_inNTIME hclk hg (hinc (padLang p L) (padLang_inNTIME hclk hf hL))

/-- **SFM78 Translational Padding Lemma (`sfm78_translational_padding`):**
For any time-constructible padding `p` and bounds `f, g` satisfying `∀ m, m + 1 ≤ f m, g m`,
equality `InNTIME f = InNTIME g` translates upward to `InNTIME (f ∘ p) = InNTIME (g ∘ p)`. -/
theorem sfm78_translational_padding {f g p : ℕ → ℕ}
    (hp : TimeConstructible p) (hf : ∀ m, m + 1 ≤ f m) (hg : ∀ m, m + 1 ≤ g m)
    (heq : ∀ L : Language, InNTIME f L ↔ InNTIME g L) :
    ∀ L : Language, InNTIME (fun n => f (p n)) L ↔ InNTIME (fun n => g (p n)) L := by
  intro L
  constructor
  · exact sfm78_translational_padding_inclusion hp hf hg (fun A h => (heq A).mp h) L
  · exact sfm78_translational_padding_inclusion hp hg hf (fun A h => (heq A).mpr h) L

/-- Contrapositive downward-separation form of the Translational Padding Lemma:
if `NTIME(f ∘ p) ≠ NTIME(g ∘ p)`, then `NTIME(f) ≠ NTIME(g)`. -/
theorem sfm78_translational_downward_separation {f g p : ℕ → ℕ}
    (hp : TimeConstructible p) (hf : ∀ m, m + 1 ≤ f m) (hg : ∀ m, m + 1 ≤ g m)
    (hsep : ¬ (∀ L : Language, InNTIME (fun n => f (p n)) L ↔ InNTIME (fun n => g (p n)) L)) :
    ¬ (∀ L : Language, InNTIME f L ↔ InNTIME g L) :=
  fun heq => hsep (sfm78_translational_padding hp hf hg heq)

/-- **Flagship Theorem 2 (SFM78 Polynomial & Exponential Hierarchies + Translational Padding —
`sfm78_poly_exp_hierarchies`):**
Unites:
1. All polynomial exponent separations `∀ k ≥ 1, NTIME((n + 2)^k) ⊊ NTIME((n + 2)^(k + 1))`;
2. Linear-to-quasilinear and linear-to-`n^{1 + 2^{-d}}` separations;
3. Exponential ladder `∀ c ≥ 1, NTIME(2^(c * n)) ⊊ NTIME(2^((c + 1) * n))` and `NP ⊊ NEXP`;
4. The general SFM78 Translational Padding Lemma `NTIME(f) = NTIME(g) → NTIME(f ∘ p) = NTIME(g ∘ p)`. -/
theorem sfm78_poly_exp_hierarchies :
    -- (1) All polynomial exponents:
    (∀ k : ℕ, 1 ≤ k →
      (∀ L : Language, InNTIME (fun n => (n + 2) ^ k) L →
        InNTIME (fun n => (n + 2) ^ (k + 1)) L) ∧
      (∃ L : Language, InNTIME (fun n => (n + 2) ^ (k + 1)) L ∧
        ¬ InNTIME (fun n => (n + 2) ^ k) L)) ∧
    -- (2) Linear-to-quasilinear and linear-to-fractional power (`n^{1 + 2^{-d}}`):
    ((∃ L : Language, InNTIME (fun n => (n + 2) * (Nat.log 2 (n + 2) + 1)) L ∧
        ¬ InNTIME (fun n => n + 2) L) ∧
      (∀ d : ℕ, ∃ L : Language, InNTIME (fun n => (n + 2) * (iterSqrt d (n + 2) + 1)) L ∧
        ¬ InNTIME (fun n => n + 2) L)) ∧
    -- (3) Exponential ladder & `NP ⊊ NEXP`:
    ((∀ c : ℕ, 1 ≤ c →
        ∃ L : Language, InNTIME (fun n => 2 ^ ((c + 1) * n)) L ∧
          ¬ InNTIME (fun n => 2 ^ (c * n)) L) ∧
      (∀ L : Language, InNP L → InNEXP L) ∧
      (∃ L : Language, InNEXP L ∧ ¬ InNP L) ∧
      (InNP ≠ InNEXP)) ∧
    -- (4) Translational Padding Lemma:
    (∀ (f g p : ℕ → ℕ), TimeConstructible p →
      (∀ m, m + 1 ≤ f m) → (∀ m, m + 1 ≤ g m) →
      (∀ L : Language, InNTIME f L ↔ InNTIME g L) →
      (∀ L : Language, InNTIME (fun n => f (p n)) L ↔ InNTIME (fun n => g (p n)) L)) :=
  ⟨fun _ hk => sfm78_poly_hierarchy hk,
   ⟨sfm78_linear_to_quasilinear.2, fun d => (sfm78_linear_to_fractional_pow d).2⟩,
   ⟨fun _ hc => (sfm78_exp_hierarchy hc).2, sfm78_np_strict_subset_nexp.1,
    sfm78_np_strict_subset_nexp.2.1, sfm78_np_strict_subset_nexp.2.2⟩,
   fun _ _ _ hp hf hg heq => sfm78_translational_padding hp hf hg heq⟩

end PNP.SFM78
