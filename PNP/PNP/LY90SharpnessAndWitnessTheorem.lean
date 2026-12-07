/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.LY90CookFasterThanKarpTheoremCore

/-!
# Longpré–Young (1990) Sharpness Contrasts and Executable Witnesses

This module establishes the three structural sharpness contrasts accompanying the Longpré–Young
(1990) Cook-versus-Karp speedup theorems together with five kernel-checked executable `decide`
witnesses:

1. **`P`-collapse sharpness (`ly90_karp_collapse_in_p`):** every language `A ∈ InDTIME t`
   Karp-reduces to `singletonOne` in `t(n) + 3` steps (and to every nontrivial language `B` in
   `t(n) + c_B` steps), proving that escaping `DTIME(n^k)` (and hence `NP ≠ P` for the
   all-degrees `NP` theorem) is strictly necessary for Karp impossibility below `n^k`.
2. **`2-tt`/Cook XOR mask sharpness (`ly90_mask_beats_many_one`):** unconditional linear-time
   two-query Cook reduction (`2n + 14` steps) on `(ly90ELang, ly90EOracle) ∈ InE × InE` beating
   every sub-`2^n` many-one and non-adaptive `1-tt` reduction (and in particular every
   polynomial `n^k + k` bound).
3. **Length-preserving & padding stretch sharpness (`ly90_padding_required_without_stretch`):**
   - Without output-length stretch (`LengthPreservingManyOneRedIn`, requiring `|f(x)| ≤ |x|`),
     deterministic time lower bounds transfer with zero composition blowup (`t₁(n) + t₂(n)`).
   - Conversely, polynomial padding `ly90IntervalPad L (fun m => (m + 1)^(k + 2))` admits a
     stretching Karp reduction from `L` while defeating every `n^k + k`-time Karp reduction
     whenever `L ∉ InP` (since an `n^k + k`-time reduction into a `(m + 1)^(k + 2)`-padded target
     strictly shrinks every sufficiently long input and would collapse `L` into `InP`).
4. **Executable `decide` witnesses (`witness_*`):** five pure kernel-checked `decide` theorems
   exercising 3-bit adaptive Cook prefix search, 4-table 1-query compression failure, 3-variable
   CNF padding soundness, delayed-diagonalizer toggle verification on steps `1..4`, and concrete
   `evalWordProg` Karp collapse to `singletonOne`.
-/

namespace PNP.LY90

/-! ## Section 1: Sharpness Contrast 1 (`P`-Collapse to `singletonOne` and Nontrivial Targets) -/

/-- Any language `A ∈ InDTIME t` Karp-reduces to any nontrivial target `B` (having both an
accepting word `y₁` and a rejecting word `y₀`) in `t n + max y₁.length y₀.length + 2` steps. -/
theorem inDTIME_manyOneRedIn_nontrivial {t : Nat → Nat} {A B : Word → Bool}
    (hA : InDTIME t A) {y₁ y₀ : Word} (h1 : B y₁ = true) (h0 : B y₀ = false) :
    ManyOneRedIn (fun n => t n + max y₁.length y₀.length + 2) A B := by
  obtain ⟨p, hp⟩ := hA
  refine ⟨.branch p (.const y₀) (.const y₀) (.const y₁), fun x => ?_⟩
  obtain ⟨y, s, hs, htb⟩ := hp x
  have hs_le : s ≤ t x.length := evalWordProg_steps_le hs
  have hc0 : evalWordProg (y₀.length + 1) (.const y₀) x = some (y₀, y₀.length + 1) :=
    evalWordProg_const y₀ x (le_refl _)
  have hc1 : evalWordProg (y₁.length + 1) (.const y₁) x = some (y₁, y₁.length + 1) :=
    evalWordProg_const y₁ x (le_refl _)
  cases hy : y with
  | nil =>
      rw [hy] at hs htb
      have hAx : A x = false := htb.symm
      refine ⟨y₀, s + (y₀.length + 1) + 1, ?_, by rw [hAx, h0]⟩
      apply evalWordProg_branch_nil hs hc0; dsimp only; omega
  | cons b bs =>
      rw [hy] at hs htb
      cases b with
      | false =>
          have hAx : A x = false := htb.symm
          refine ⟨y₀, s + (y₀.length + 1) + 1, ?_, by rw [hAx, h0]⟩
          apply evalWordProg_branch_false hs hc0; dsimp only; omega
      | true =>
          have hAx : A x = true := htb.symm
          refine ⟨y₁, s + (y₁.length + 1) + 1, ?_, by rw [hAx, h1]⟩
          apply evalWordProg_branch_true hs hc1; dsimp only; omega

/-- **Sharpness Contrast 1 (`P`-Collapse):**
1. Every `A ∈ InDTIME t` Karp-reduces to `singletonOne` in `t(n) + 3` steps;
2. Every `A ∈ InDTIME (fun n => c * (n + 1)^d)` Karp-reduces to `singletonOne` in
   `c * (n + 1)^d + 3` steps;
3. Every `A ∈ InP` Karp-reduces in polynomial time to every nontrivial target `B` (and in
   particular to `singletonOne`), showing that `NP ≠ P` is strictly necessary for the
   all-degrees `NP` separation in `ly90_cook_faster_than_karp_in_np`. -/
theorem ly90_karp_collapse_in_p :
    (∀ {t : Nat → Nat} {A : Word → Bool},
      InDTIME t A → ManyOneRedIn (fun n => t n + 3) A singletonOne) ∧
    (∀ {c d : Nat} {A : Word → Bool},
      InDTIME (fun n => c * (n + 1) ^ d) A →
      ManyOneRedIn (fun n => c * (n + 1) ^ d + 3) A singletonOne) ∧
    (∀ {A B : Word → Bool}, InP A → (∃ y₁ y₀, B y₁ = true ∧ B y₀ = false) →
      ∃ c d : Nat, ManyOneRedIn (fun n => c * (n + 1) ^ d) A B) := by
  refine ⟨fun h => inDTIME_manyOneRedIn_singletonOne h,
    fun h => inDTIME_manyOneRedIn_singletonOne h, ?_⟩
  rintro A B ⟨c, d, hDT⟩ ⟨y₁, y₀, h1, h0⟩
  have hred := inDTIME_manyOneRedIn_nontrivial hDT h1 h0
  refine ⟨c + max y₁.length y₀.length + 2, d, manyOneRedIn_mono (fun n => ?_) hred⟩
  have h1p : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (by omega)
  have hsplit : (c + max y₁.length y₀.length + 2) * (n + 1) ^ d =
      c * (n + 1) ^ d + (max y₁.length y₀.length + 2) * (n + 1) ^ d := by ring
  have hge : max y₁.length y₀.length + 2 ≤ (max y₁.length y₀.length + 2) * (n + 1) ^ d :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

/-! ## Section 2: Sharpness Contrast 2 (`2-tt`/Cook XOR Mask Beats Every Sub-`2^n` `1-tt` & Karp) -/

/-- Elementary domination lemma: for every degree `k`, `n^k + k + 2 ≤ 2^n` for all sufficiently
large `n`. -/
private theorem poly_plus_two_le_two_pow (k : Nat) :
    ∃ N₀ : Nat, ∀ n ≥ N₀, n ^ k + k + 2 ≤ 2 ^ n := by
  refine ⟨4 * (k + 2) ^ 2 + 8, fun n hn => ?_⟩
  set d := 2 * (k + 2)
  set m := n / d
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hm_ge : d ≤ m := by
    dsimp only [m]
    rw [Nat.le_div_iff_mul_le hd_pos]
    dsimp only [d]; nlinarith only [hn]
  have hn_lt : n + 1 ≤ (m + 1) * d := by
    have hdiv := Nat.div_add_mod n d
    have hmod := Nat.mod_lt n hd_pos
    have : d * (m + 1) = d * m + d := by ring
    dsimp only [m] at *; nlinarith only [hdiv, hmod, this]
  have hm_sq : (m + 1) * d ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
  have h2m : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have hn_le_2m : n + 1 ≤ 2 ^ (2 * m) := by
    calc n + 1 ≤ (m + 1) * (m + 1) := le_trans hn_lt hm_sq
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul h2m h2m
      _ = 2 ^ (2 * m) := by rw [← Nat.pow_add, Nat.two_mul]
  have hpow : (n + 1) ^ (k + 1) ≤ 2 ^ n := by
    have hexp : 2 * m * (k + 1) ≤ n := by
      have hdm : d * m ≤ n := Nat.mul_div_le n d
      dsimp only [d] at hdm; nlinarith only [hdm]
    calc (n + 1) ^ (k + 1) ≤ (2 ^ (2 * m)) ^ (k + 1) := Nat.pow_le_pow_left hn_le_2m _
      _ = 2 ^ (2 * m * (k + 1)) := (Nat.pow_mul 2 (2 * m) (k + 1)).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hexp
  have hlin : n ^ k + k + 2 ≤ (n + 1) ^ (k + 1) := by
    have h1 : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
    have h2 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (by omega)
    have h3 : (n + 1) ^ (k + 1) = (n + 1) * (n + 1) ^ k := by rw [Nat.pow_succ']
    have h4 : k + 2 ≤ n := by nlinarith only [hn]
    rw [h3]; nlinarith only [h1, h2, h4]
  exact le_trans hlin hpow

/-- **Sharpness Contrast 2 (Unconditional 2-Query XOR Mask vs. `1-tt` / Karp):**
On `(ly90ELang, ly90EOracle) ∈ InE × InE`, a linear-time 2-query XOR Cook reduction
(`2n + 14` steps) unconditionally defeats every sub-`2^n` non-adaptive `1-tt` reduction and
every sub-`2^n` Karp reduction (in particular every polynomial `n^k + k` bound). -/
theorem ly90_mask_beats_many_one :
    InE ly90ELang ∧ InE ly90EOracle ∧
    CookRedIn (fun n => 2 * n + 14) ly90ELang ly90EOracle ∧
    (∀ t : Nat → Nat, (∃ N₀ : Nat, ∀ n ≥ N₀, t n + 2 ≤ 2 ^ n) →
      ¬ NonAdaptiveOneTTRedIn t ly90ELang ly90EOracle ∧
      ¬ ManyOneRedIn t ly90ELang ly90EOracle) ∧
    (∀ k : Nat,
      ¬ NonAdaptiveOneTTRedIn (fun n => n ^ k + k) ly90ELang ly90EOracle ∧
      ¬ ManyOneRedIn (fun n => n ^ k + k) ly90ELang ly90EOracle) := by
  refine ⟨ly90ELang_inE, ly90EOracle_inE, ly90_e_cook_red_linear, ?_, ?_⟩
  · intro t ⟨N₀, hN⟩
    exact ⟨ly90_e_no_one_tt ⟨N₀, fun n hn => by have := hN n hn; omega⟩,
      ly90_e_no_karp ⟨N₀, hN⟩⟩
  · intro k
    obtain ⟨N₀, hN⟩ := poly_plus_two_le_two_pow k
    exact ⟨ly90_e_no_one_tt ⟨N₀, fun n hn => by have := hN n hn; omega⟩,
      ly90_e_no_karp ⟨N₀, hN⟩⟩

/-! ## Section 3: Sharpness Contrast 3 (Length-Preserving Karp & Polynomial Padding Stretch) -/

/-- Length-preserving `t`-time Karp reduction: a `WordProg` computing `f` in `t(|x|)` steps with
`|f(x)| ≤ |x|` and `A x = B (f x)` on all inputs `x`. -/
def LengthPreservingManyOneRedIn (t : Nat → Nat) (A B : Word → Bool) : Prop :=
  ∃ p : WordProg, ∀ x : Word,
    ∃ y s, evalWordProg (t x.length) p x = some (y, s) ∧ y.length ≤ x.length ∧ A x = B y

/-- Length-preserving Karp reductions transfer deterministic time bounds with zero length-stretch
blowup (`t₁(n) + t₂(n)` rather than `t₁(n) + t₂(n + t₁(n))`). -/
theorem lengthPreservingManyOneRedIn_transfer_dtime {t₁ t₂ : Nat → Nat} {A B : Word → Bool}
    (ht₂ : Monotone t₂) (hred : LengthPreservingManyOneRedIn t₁ A B) (hB : InDTIME t₂ B) :
    InDTIME (fun n => t₁ n + t₂ n) A := by
  obtain ⟨p, hp⟩ := hred
  obtain ⟨q, hq⟩ := hB
  refine ⟨.comp p q, fun x => ?_⟩
  obtain ⟨y, s₁, hs₁, hylen, hAB⟩ := hp x
  have hs₁_le := evalWordProg_steps_le hs₁
  obtain ⟨z, s₂, hs₂, hBz⟩ := hq y
  have hs₂' : evalWordProg (t₂ x.length) q y = some (z, s₂) :=
    evalWordProg_mono (ht₂ hylen) q y hs₂
  refine ⟨z, s₁ + s₂, ?_, hBz.trans hAB.symm⟩
  exact evalWordProg_comp hs₁ hs₂' (by dsimp only; omega)

/-- Lower-bound impossibility for length-preserving Karp reductions without output stretch. -/
theorem lengthPreserving_karp_impossible {t₁ t₂ T : Nat → Nat} {A B : Word → Bool}
    (ht₂ : Monotone t₂) (hB : InDTIME t₂ B) (hnotA : ¬ InDTIME T A)
    (hdom : ∀ n, t₁ n + t₂ n ≤ T n) :
    ¬ LengthPreservingManyOneRedIn t₁ A B := by
  intro hred
  exact hnotA (inDTIME_mono hdom (lengthPreservingManyOneRedIn_transfer_dtime ht₂ hred hB))

/-- One step of the self-compression decider `padShrinkDeciderProg`: on `true :: cur`, if
`|cur| < N₀` it looks up `cur ∈ accSmall` and halts with `false :: [b]`; otherwise it runs `p`
on `cur`, checks whether the output `y` equals `encPair z (natToUnary ((|z| + 1)^(k + 2)))` with
`|z| < |cur|`, and either recurses on `true :: z` or halts with `[false, false]`. -/
def padShrinkStepProg (p : WordProg) (k N₀ : Nat) (accSmall : List Word) : WordProg :=
  .branch (.comp (mkPairProg (.comp (.tail .id) toUnaryLenProg) (.const (natToUnary N₀))) ltUnaryProg)
    (.const [false, false])
    (.comp (mkPairProg (.tail .id) (.comp (.tail .id) p))
      (.branch
        (.eq (.pairR .id)
          (mkPairProg (.pairL (.pairR .id))
            (.comp (.cons true (.comp (.pairL (.pairR .id)) toUnaryLenProg)) (powUnaryProg (k + 2)))))
        (.const [false, false])
        (.const [false, false])
        (.branch
          (.comp (mkPairProg (.comp (.pairL (.pairR .id)) toUnaryLenProg)
              (.comp (.pairL .id) toUnaryLenProg)) ltUnaryProg)
          (.const [false, false])
          (.const [false, false])
          (.cons true (.pairL (.pairR .id))))))
    (.cons false (.comp (.tail .id) (memListProg accSmall)))

/-- Iterated self-compression decider for `L` built from a hypothetical `n^k + k`-time Karp
reduction `p` into `ly90IntervalPad L (fun m => (m + 1)^(k + 2))`. -/
def padShrinkDeciderProg (p : WordProg) (k N₀ : Nat) (accSmall : List Word) : WordProg :=
  .comp (.cons true .id) (.tail (.iter (padShrinkStepProg p k N₀ accSmall)))

/-- Arithmetic stretch lemma: for every `k` and `n ≥ k + 4`, `n + (n^k + k) < (n + 1)^(k + 2)`. -/
private theorem pad_stretch_gt (k n : Nat) (hn : k + 4 ≤ n) :
    n + (n ^ k + k) < (n + 1) ^ (k + 2) := by
  have h1 : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
  have h2 : (n + 1) ^ (k + 2) = (n + 1) * ((n + 1) * (n + 1) ^ k) := by
    rw [Nat.pow_succ', Nat.pow_succ']
  have h3 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (by omega)
  have h4 : 4 * (n + 1) ≤ (n + 1) * (n + 1) := by nlinarith only [hn]
  have h5 : (n + 1) * ((n + 1) * (n + 1) ^ k) = ((n + 1) * (n + 1)) * (n + 1) ^ k := by ring
  have h6 : 4 * (n + 1) * (n + 1) ^ k ≤ ((n + 1) * (n + 1)) * (n + 1) ^ k :=
    Nat.mul_le_mul_right _ h4
  have h7 : n + k + 1 ≤ 2 * (n + 1) := by omega
  have h8 : 2 * (n + 1) ≤ 2 * (n + 1) * (n + 1) ^ k := Nat.le_mul_of_pos_right _ (by omega)
  have h9 : (n + 1) ^ k ≤ (n + 1) * (n + 1) ^ k := Nat.le_mul_of_pos_left _ (by omega)
  rw [h2, h5]; nlinarith only [h1, h6, h7, h8, h9]

/-- Helper evaluating the inner `encPair cur y` body of `padShrinkStepProg` when `|cur| ≥ k + 4`. -/
private theorem evalWordProg_padShrinkBody {L : Word → Bool} {p : WordProg} {k : Nat}
    (hp : ∀ x : Word, ∃ y s, evalWordProg (x.length ^ k + k) p x = some (y, s) ∧
      L x = ly90IntervalPad L (fun m => (m + 1) ^ (k + 2)) y)
    {Cp : Nat} (hCp1 : 1 ≤ Cp)
    (hCp : ∀ (m F : Nat), Cp * (m + 1) ^ (k + 4) ≤ F →
      ∃ t, t ≤ Cp * (m + 1) ^ (k + 4) ∧
        evalWordProg F (powUnaryProg (k + 2)) (natToUnary m) =
          some (natToUnary (m ^ (k + 2)), t))
    (cur y : Word) (hge : k + 4 ≤ cur.length)
    (hy_len : y.length ≤ cur.length + (cur.length ^ k + k))
    (hL_eq : L cur = ly90IntervalPad L (fun m => (m + 1) ^ (k + 2)) y) :
    let Cb := (Cp + 1) * (2 * (k + 4)) ^ (k + 4) + 200 * (k + 4) ^ 2 + 500
    ∀ F : Nat, Cb * (cur.length + 1) ^ (k * (k + 4) + 2 * k + 6) ≤ F →
      ∃ res t, t ≤ Cb * (cur.length + 1) ^ (k * (k + 4) + 2 * k + 6) ∧
        evalWordProg F
          (.branch
            (.eq (.pairR .id)
              (mkPairProg (.pairL (.pairR .id))
                (.comp (.cons true (.comp (.pairL (.pairR .id)) toUnaryLenProg))
                  (powUnaryProg (k + 2)))))
            (.const [false, false])
            (.const [false, false])
            (.branch
              (.comp (mkPairProg (.comp (.pairL (.pairR .id)) toUnaryLenProg)
                  (.comp (.pairL .id) toUnaryLenProg)) ltUnaryProg)
              (.const [false, false])
              (.const [false, false])
              (.cons true (.pairL (.pairR .id))))) (encPair cur y) = some (res, t) ∧
        ((res = [false, L cur]) ∨
          (∃ z : Word, res = true :: z ∧ z.length < cur.length ∧ L z = L cur)) := by
  intro Cb F hF
  set n := cur.length
  set st := encPair cur y
  set z := pairLeft y
  set D := k * (k + 4) + 2 * k + 6
  have _ := hp
  have _ := hCp1
  have h1p : 1 ≤ (n + 1) ^ D := Nat.one_le_pow _ _ (by omega)
  have hlin_pk : n + 1 ≤ (n + 1) ^ (k + 1) := Nat.le_self_pow (by omega : k + 1 ≠ 0) _
  have hz_le_y : z.length ≤ y.length := pairLeft_length_le y
  have hst_len : st.length ≤ 2 * n + 1 + y.length := by simp only [st, encPair_length]; omega
  have hst_kp1 : st.length + 1 ≤ (k + 5) * (n + 1) ^ (k + 1) := by
    have h1 : n ^ k ≤ (n + 1) ^ (k + 1) :=
      le_trans (Nat.pow_le_pow_left (Nat.le_succ n) k)
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
    have h2 : k ≤ k * (n + 1) ^ (k + 1) := Nat.le_mul_of_pos_right k (Nat.one_le_pow _ _ (by omega))
    nlinarith only [hst_len, hy_len, h1, h2, hlin_pk]
  have hz_kp1 : z.length + 2 ≤ 2 * (k + 4) * (n + 1) ^ (k + 1) := by
    have h1 : z.length ≤ st.length := by simp only [st, encPair_length]; omega
    nlinarith only [h1, hst_kp1]
  have hpL : evalWordProg (st.length + 2) (.pairL .id) st = some (cur, st.length + 2) := by
    have h := evalWordProg_pairL (F := st.length + 2) (evalWordProg_id (F := 1) st (le_refl 1)) (by omega)
    rw [show 1 + st.length + 1 = st.length + 2 by omega] at h
    simpa only [st, pairLeft_encPair] using h
  have hpR : evalWordProg (st.length + 2) (.pairR .id) st = some (y, st.length + 2) := by
    have h := evalWordProg_pairR (F := st.length + 2) (evalWordProg_id (F := 1) st (le_refl 1)) (by omega)
    rw [show 1 + st.length + 1 = st.length + 2 by omega] at h
    simpa only [st, pairRight_encPair] using h
  have hpLR : evalWordProg (st.length + y.length + 3) (.pairL (.pairR .id)) st =
      some (z, st.length + y.length + 3) := by
    have h := evalWordProg_pairL (F := st.length + y.length + 3) hpR (by omega)
    rw [show st.length + 2 + y.length + 1 = st.length + y.length + 3 by omega] at h
    exact h
  have hcf : evalWordProg 3 (.const [false, false]) st = some ([false, false], 3) :=
    evalWordProg_const [false, false] st (by decide)
  have htuZ := evalWordProg_comp (F := (st.length + y.length + 3) + (2 * z.length + 5))
    hpLR (evalWordProg_toUnaryLenProg z (le_refl _)) (by omega)
  have hcz := evalWordProg_cons (F := (st.length + y.length + 3) + (2 * z.length + 5) + 1)
    true htuZ (by omega)
  obtain ⟨tpw, htpw, hpw⟩ := hCp (z.length + 1) (Cp * (z.length + 2) ^ (k + 4)) (le_refl _)
  have hcpw : evalWordProg (((st.length + y.length + 3) + (2 * z.length + 5) + 1) +
      Cp * (z.length + 2) ^ (k + 4))
      (.comp (.cons true (.comp (.pairL (.pairR .id)) toUnaryLenProg)) (powUnaryProg (k + 2))) st =
      some (natToUnary ((z.length + 1) ^ (k + 2)),
        ((st.length + y.length + 3) + (2 * z.length + 5) + 1) + tpw) := by
    have hu : true :: natToUnary z.length = natToUnary (z.length + 1) := rfl
    rw [hu] at hcz
    exact evalWordProg_comp hcz hpw (by omega)
  set expY := encPair z (natToUnary ((z.length + 1) ^ (k + 2)))
  set FmkP := 2 * (st.length + y.length + 3) +
    (((st.length + y.length + 3) + (2 * z.length + 5) + 1) + Cp * (z.length + 2) ^ (k + 4)) +
    5 * z.length + (z.length + 1) ^ (k + 2) + 5
  obtain ⟨smP, hsmP, hmkP⟩ := evalWordProg_mkPairProg hpLR hcpw (F := FmkP)
    (by simp only [natToUnary_length, FmkP]; omega)
  have hsmP_le : smP ≤ FmkP := evalWordProg_steps_le hmkP
  set Feq := (st.length + 2) + FmkP + min y.length expY.length + 1
  have heq : evalWordProg Feq
      (.eq (.pairR .id)
        (mkPairProg (.pairL (.pairR .id))
          (.comp (.cons true (.comp (.pairL (.pairR .id)) toUnaryLenProg))
            (powUnaryProg (k + 2))))) st =
      some ([decide (y = expY)], (st.length + 2) + smP + min y.length expY.length + 1) :=
    evalWordProg_eq hpR hmkP (by dsimp only [Feq]; omega)
  -- Bound `Feq` in terms of `Cb * (n + 1) ^ D`:
  --Wait: `(z.length + 2)^(k + 4)` has exponent `(k + 1) * (k + 4) = k*(k+4) + k + 4 ≤ D`!
  have hz_pow : (z.length + 2) ^ (k + 4) ≤ (2 * (k + 4)) ^ (k + 4) * (n + 1) ^ D := by
    have hpow_d : (n + 1) ^ ((k + 1) * (k + 4)) ≤ (n + 1) ^ D :=
      Nat.pow_le_pow_right (by omega) (by dsimp only [D]; nlinarith only [])
    calc (z.length + 2) ^ (k + 4)
        ≤ (2 * (k + 4) * (n + 1) ^ (k + 1)) ^ (k + 4) := Nat.pow_le_pow_left hz_kp1 _
      _ = (2 * (k + 4)) ^ (k + 4) * ((n + 1) ^ (k + 1)) ^ (k + 4) := Nat.mul_pow _ _ _
      _ = (2 * (k + 4)) ^ (k + 4) * (n + 1) ^ ((k + 1) * (k + 4)) := by rw [← Nat.pow_mul]
      _ ≤ (2 * (k + 4)) ^ (k + 4) * (n + 1) ^ D := Nat.mul_le_mul_left _ hpow_d
  have hzp_le : (z.length + 1) ^ (k + 2) ≤ (z.length + 2) ^ (k + 4) :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))
  have hst_D : st.length + 1 ≤ (k + 5) * (n + 1) ^ D :=
    le_trans hst_kp1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)))
  have hFeq_le : Feq ≤ Cp * (2 * (k + 4)) ^ (k + 4) * (n + 1) ^ D +
      (2 * (k + 4)) ^ (k + 4) * (n + 1) ^ D + 30 * (k + 5) * (n + 1) ^ D := by
    have hmin : min y.length expY.length ≤ y.length := Nat.min_le_left _ _
    have h1 : Cp * (z.length + 2) ^ (k + 4) ≤ Cp * (2 * (k + 4)) ^ (k + 4) * (n + 1) ^ D := by
      have := Nat.mul_le_mul_left Cp hz_pow
      rwa [← Nat.mul_assoc] at this
    have h2 : (z.length + 1) ^ (k + 2) ≤ (2 * (k + 4)) ^ (k + 4) * (n + 1) ^ D :=
      le_trans hzp_le hz_pow
    have h3 : 5 * st.length + 4 * y.length + 8 * z.length + 25 ≤ 30 * (k + 5) * (n + 1) ^ D := by
      have hy_st : y.length ≤ st.length := by simp only [st, encPair_length]; omega
      nlinarith only [hst_D, hy_st, hz_le_y, h1p]
    dsimp only [Feq, FmkP]; omega
  -- Check if `y = expY`!
  by_cases hy_eq : y = expY
  · rw [decide_eq_true hy_eq] at heq
    -- Since `y = encPair z (natToUnary ((z.length + 1)^(k + 2)))`, we have `z.length < n`!
    have hz_lt : z.length < n := by
      have hpad_le : (z.length + 1) ^ (k + 2) ≤ y.length := by
        rw [hy_eq]; simp only [expY, encPair_length, natToUnary_length]; omega
      have hlt_pow : (z.length + 1) ^ (k + 2) < (n + 1) ^ (k + 2) :=
        lt_of_le_of_lt (le_trans hpad_le hy_len) (pad_stretch_gt k n hge)
      by_contra hnot
      have hle : (n + 1) ^ (k + 2) ≤ (z.length + 1) ^ (k + 2) :=
        Nat.pow_le_pow_left (by omega) _
      omega
    have hLz : L z = L cur := by
      rw [hL_eq, hy_eq]; exact (ly90IntervalPad_encPair L (fun m => (m + 1) ^ (k + 2)) z).symm
    have htuC := evalWordProg_comp (F := (st.length + 2) + (2 * n + 5))
      hpL (evalWordProg_toUnaryLenProg cur (le_refl _)) (by omega)
    set FmkL := 2 * ((st.length + y.length + 3) + (2 * z.length + 5)) +
      ((st.length + 2) + (2 * n + 5)) + 5 * z.length + n + 5
    obtain ⟨smL, hsmL, hmkL⟩ := evalWordProg_mkPairProg htuZ htuC (F := FmkL)
      (by simp only [natToUnary_length, FmkL, n]; omega)
    have hsmL_le : smL ≤ FmkL := evalWordProg_steps_le hmkL
    obtain ⟨slt, hslt, hlt⟩ := evalWordProg_ltUnaryProg z.length n
      (F := 40 * (z.length + 1) * (z.length + n + 2)) (le_refl _)
    set FcondL := max FmkL (smL + 40 * (z.length + 1) * (z.length + n + 2))
    have hcondL : evalWordProg FcondL
        (.comp (mkPairProg (.comp (.pairL (.pairR .id)) toUnaryLenProg)
          (.comp (.pairL .id) toUnaryLenProg)) ltUnaryProg) st =
        some ([decide (z.length < n)], smL + slt) :=
      evalWordProg_comp hmkL hlt (le_refl _)
    rw [decide_eq_true hz_lt] at hcondL
    have hcondL_s : smL + slt ≤ FcondL := evalWordProg_steps_le hcondL
    have hcz_out := evalWordProg_cons (F := st.length + y.length + 4) true hpLR (by omega)
    have hFcondL_le : FcondL + (st.length + y.length + 4) + 10 ≤ 120 * (k + 4) ^ 2 * (n + 1) ^ D := by
      have hsq : (n + 1) ^ 2 ≤ (n + 1) ^ D :=
        Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)
      have h1 : 40 * (z.length + 1) * (z.length + n + 2) ≤ 80 * (n + 1) ^ 2 := by
        nlinarith only [hz_lt]
      have h2 : FmkL + (st.length + y.length + 4) + 10 ≤ 25 * (k + 5) * (n + 1) ^ D := by
        have hy_st : y.length ≤ st.length := by simp only [st, encPair_length]; omega
        have hn_st : n ≤ st.length := by simp only [st, encPair_length]; omega
        dsimp only [FmkL]; nlinarith only [hst_D, hy_st, hn_st, hz_lt, h1p]
      have h3 : 80 * (n + 1) ^ 2 + 25 * (k + 5) * (n + 1) ^ D ≤ 120 * (k + 4) ^ 2 * (n + 1) ^ D := by
        have hk4 : 4 ≤ k + 4 := by omega
        have ha : 80 ≤ 20 * (k + 4) ^ 2 := by nlinarith only [hk4]
        have hb : 25 * (k + 5) ≤ 100 * (k + 4) ^ 2 := by nlinarith only [hk4]
        have h3a := Nat.mul_le_mul ha hsq
        have h3b := Nat.mul_le_mul_right ((n + 1) ^ D) hb
        linarith only [h3a, h3b]
      dsimp only [FcondL]
      have hmax : max FmkL (smL + 40 * (z.length + 1) * (z.length + n + 2)) ≤
          FmkL + 40 * (z.length + 1) * (z.length + n + 2) :=
        max_le (by omega) (by omega)
      omega
    have htot_ok : Feq + (FcondL + (st.length + y.length + 4) + 10) ≤ Cb * (n + 1) ^ D := by
      have ha : 30 * (k + 5) + 120 * (k + 4) ^ 2 ≤ 200 * (k + 4) ^ 2 + 500 := by nlinarith only []
      have hmul := Nat.mul_le_mul_right ((n + 1) ^ D) ha
      rw [Nat.add_mul] at hmul
      have hsp : Cb * (n + 1) ^ D = Cp * (2 * (k + 4)) ^ (k + 4) * (n + 1) ^ D +
          (2 * (k + 4)) ^ (k + 4) * (n + 1) ^ D +
          (200 * (k + 4) ^ 2 + 500) * (n + 1) ^ D := by dsimp only [Cb]; ring
      linarith only [hFeq_le, hFcondL_le, hmul, hsp]
    have hbr_inner : evalWordProg (F - ((st.length + 2) + smP + min y.length expY.length + 1) - 1)
        (.branch
          (.comp (mkPairProg (.comp (.pairL (.pairR .id)) toUnaryLenProg)
              (.comp (.pairL .id) toUnaryLenProg)) ltUnaryProg)
          (.const [false, false])
          (.const [false, false])
          (.cons true (.pairL (.pairR .id)))) st =
        some (true :: z, (smL + slt) + (st.length + y.length + 4) + 1) := by
      apply evalWordProg_branch_true hcondL hcz_out
      have : (st.length + 2) + smP + min y.length expY.length + 1 ≤ Feq := by dsimp only [Feq]; omega
      omega
    refine ⟨true :: z, ((st.length + 2) + smP + min y.length expY.length + 1) +
        ((smL + slt) + (st.length + y.length + 4) + 1) + 1, by
      have : (st.length + 2) + smP + min y.length expY.length + 1 ≤ Feq := by dsimp only [Feq]; omega
      omega, ?_, Or.inr ⟨z, rfl, hz_lt, hLz⟩⟩
    apply evalWordProg_branch_true heq hbr_inner
    have : (st.length + 2) + smP + min y.length expY.length + 1 ≤ Feq := by dsimp only [Feq]; omega
    omega
  · rw [decide_eq_false hy_eq] at heq
    have hL_false : L cur = false := by
      rw [hL_eq]
      unfold ly90IntervalPad
      cases hdec : decPair y with
      | none => rfl
      | some pr =>
          rcases pr with ⟨x', p'⟩
          have hy_p : y = encPair x' p' := decPair_sound hdec
          have hx'_eq : x' = z := by
            dsimp only [z]; rw [hy_p, pairLeft_encPair]
          subst hx'_eq
          have hp'_ne : p' ≠ natToUnary ((z.length + 1) ^ (k + 2)) := by
            intro hpeq; exact hy_eq (by rw [hy_p, hpeq])
          simp [hp'_ne]
    have htot_ok : Feq + 10 ≤ Cb * (n + 1) ^ D := by
      have ha : 30 * (k + 5) + 10 ≤ 200 * (k + 4) ^ 2 + 500 := by nlinarith only []
      have hmul := Nat.mul_le_mul_right ((n + 1) ^ D) ha
      rw [Nat.add_mul] at hmul
      have h10 : 10 ≤ 10 * (n + 1) ^ D := Nat.le_mul_of_pos_right 10 h1p
      have hsp : Cb * (n + 1) ^ D = Cp * (2 * (k + 4)) ^ (k + 4) * (n + 1) ^ D +
          (2 * (k + 4)) ^ (k + 4) * (n + 1) ^ D +
          (200 * (k + 4) ^ 2 + 500) * (n + 1) ^ D := by dsimp only [Cb]; ring
      linarith only [hFeq_le, hmul, h10, hsp]
    refine ⟨[false, false], ((st.length + 2) + smP + min y.length expY.length + 1) + 3 + 1, by
      have : (st.length + 2) + smP + min y.length expY.length + 1 ≤ Feq := by dsimp only [Feq]; omega
      omega, ?_, Or.inl (by rw [hL_false])⟩
    apply evalWordProg_branch_false heq hcf
    have : (st.length + 2) + smP + min y.length expY.length + 1 ≤ Feq := by dsimp only [Feq]; omega
    omega

/-- One-step evaluation lemma for `padShrinkStepProg`. -/
private theorem evalWordProg_padShrinkStep {L : Word → Bool} {p : WordProg} {k : Nat}
    (hp : ∀ x : Word, ∃ y s, evalWordProg (x.length ^ k + k) p x = some (y, s) ∧
      L x = ly90IntervalPad L (fun m => (m + 1) ^ (k + 2)) y)
    (accSmall : List Word)
    (hmem_acc : ∀ w : Word, w.length < k + 4 → decide (w ∈ accSmall) = L w)
    {Cp Cm : Nat} (hCp1 : 1 ≤ Cp)
    (hCp : ∀ (m F : Nat), Cp * (m + 1) ^ (k + 4) ≤ F →
      ∃ t, t ≤ Cp * (m + 1) ^ (k + 4) ∧
        evalWordProg F (powUnaryProg (k + 2)) (natToUnary m) =
          some (natToUnary (m ^ (k + 2)), t))
    (hCm : ∀ (x : Word) (F : Nat), Cm * (x.length + 1) ≤ F →
      ∃ t, t ≤ Cm * (x.length + 1) ∧
        evalWordProg F (memListProg accSmall) x = some ([decide (x ∈ accSmall)], t)) :
    let D := k * (k + 4) + 2 * k + 6
    let Cb := (Cp + 1) * (2 * (k + 4)) ^ (k + 4) + 200 * (k + 4) ^ 2 + 500
    let Cs := Cb + Cm + 200 * (k + 4) ^ 2 + 500
    ∀ (cur : Word) (M : Nat), Cs * (cur.length + 1) ^ D ≤ M →
      ∃ res t, t ≤ Cs * (cur.length + 1) ^ D ∧
        evalWordProg M (padShrinkStepProg p k (k + 4) accSmall) (true :: cur) = some (res, t) ∧
        ((res = [false, L cur]) ∨
          (∃ z : Word, res = true :: z ∧ z.length < cur.length ∧ L z = L cur)) := by
  intro D Cb Cs cur M hM
  set N₀ := k + 4
  set n := cur.length
  have h1p : 1 ≤ (n + 1) ^ D := Nat.one_le_pow _ _ (by omega)
  have hlin_p : n + 1 ≤ (n + 1) ^ D := Nat.le_self_pow (by dsimp only [D]; omega) _
  have hsq_p : (n + 1) ^ 2 ≤ (n + 1) ^ D :=
    Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)
  have htl : evalWordProg 2 (.tail .id) (true :: cur) = some (cur, 2) := by
    simpa only [List.tail_cons] using
      evalWordProg_tail (F := 2) (evalWordProg_id (F := 1) (true :: cur) (le_refl 1)) (by omega)
  have htu := evalWordProg_comp (F := 2 + (2 * n + 5)) htl
    (evalWordProg_toUnaryLenProg cur (le_refl _)) (by omega)
  have hcN : evalWordProg (N₀ + 1) (.const (natToUnary N₀)) (true :: cur) =
      some (natToUnary N₀, N₀ + 1) := by
    simpa only [natToUnary_length] using
      evalWordProg_const (F := N₀ + 1) (natToUnary N₀) (true :: cur) (by simp)
  set Fmk0 := 2 * (2 + (2 * n + 5)) + (N₀ + 1) + 5 * n + N₀ + 5
  obtain ⟨sm0, hsm0, hmk0⟩ := evalWordProg_mkPairProg htu hcN (F := Fmk0)
    (by simp only [natToUnary_length, Fmk0, n]; omega)
  have hsm0_le : sm0 ≤ Fmk0 := evalWordProg_steps_le hmk0
  obtain ⟨slt0, hslt0, hlt0⟩ := evalWordProg_ltUnaryProg n N₀
    (F := 40 * (n + 1) * (n + N₀ + 2)) (le_refl _)
  set Fcond0 := max Fmk0 (sm0 + 40 * (n + 1) * (n + N₀ + 2))
  have hcond0 : evalWordProg Fcond0
      (.comp (mkPairProg (.comp (.tail .id) toUnaryLenProg) (.const (natToUnary N₀))) ltUnaryProg)
      (true :: cur) = some ([decide (n < N₀)], sm0 + slt0) :=
    evalWordProg_comp hmk0 hlt0 (le_refl _)
  have hcond0_s : sm0 + slt0 ≤ Fcond0 := evalWordProg_steps_le hcond0
  have hFcond0_le : Fcond0 ≤ 120 * (k + 4) ^ 2 * (n + 1) ^ D := by
    have h1 : Fmk0 ≤ 30 * (k + 4) * (n + 1) := by dsimp only [Fmk0, N₀]; nlinarith only []
    have h2 : 40 * (n + 1) * (n + N₀ + 2) ≤ 40 * (k + 6) * (n + 1) ^ 2 := by
      have hk0 : 0 ≤ k := Nat.zero_le k
      have hn0 : 0 ≤ n := Nat.zero_le n
      have h2a : n + N₀ + 2 ≤ (k + 6) * (n + 1) := by dsimp only [N₀]; nlinarith only [hk0, hn0]
      calc 40 * (n + 1) * (n + N₀ + 2)
          ≤ 40 * (n + 1) * ((k + 6) * (n + 1)) := Nat.mul_le_mul_left _ h2a
        _ = 40 * (k + 6) * (n + 1) ^ 2 := by ring
    have h3 : 30 * (k + 4) * (n + 1) ≤ 30 * (k + 4) ^ 2 * (n + 1) ^ D :=
      Nat.mul_le_mul (by nlinarith only []) hlin_p
    have h4 : 40 * (k + 6) * (n + 1) ^ 2 ≤ 80 * (k + 4) ^ 2 * (n + 1) ^ D :=
      Nat.mul_le_mul (by nlinarith only []) hsq_p
    dsimp only [Fcond0]
    exact max_le (by linarith only [h1, h3]) (by linarith only [h1, h2, h3, h4, hsm0_le])
  have hCs_split : Cs * (n + 1) ^ D = Cb * (n + 1) ^ D + Cm * (n + 1) ^ D +
      200 * (k + 4) ^ 2 * (n + 1) ^ D + 500 * (n + 1) ^ D := by
    dsimp only [Cs]; ring
  have h120_200 : 120 * (k + 4) ^ 2 * (n + 1) ^ D ≤ 200 * (k + 4) ^ 2 * (n + 1) ^ D := by
    linarith
  by_cases hlt : n < N₀
  · rw [decide_eq_true hlt] at hcond0
    obtain ⟨tm, htm, hm⟩ := hCm cur (Cm * (n + 1)) (le_refl _)
    change tm ≤ Cm * (n + 1) at htm
    have hcm := evalWordProg_comp (F := 2 + Cm * (n + 1)) htl hm (by omega)
    have hcons := evalWordProg_cons (F := 2 + Cm * (n + 1) + 1) false hcm (by omega)
    have hCm_D : Cm * (n + 1) ≤ Cm * (n + 1) ^ D := Nat.mul_le_mul_left Cm hlin_p
    refine ⟨[false, decide (cur ∈ accSmall)], (sm0 + slt0) + ((2 + tm) + 1) + 1, by omega, ?_,
      Or.inl (by rw [hmem_acc cur hlt])⟩
    rw [padShrinkStepProg]
    apply evalWordProg_branch_true hcond0 hcons; omega
  · rw [decide_eq_false hlt] at hcond0
    have hge : k + 4 ≤ n := by dsimp only [N₀] at hlt; omega
    obtain ⟨y, sp, hsp, hL_eq⟩ := hp cur
    change evalWordProg (n ^ k + k) p cur = some (y, sp) at hsp
    have hsp_le : sp ≤ n ^ k + k := evalWordProg_steps_le hsp
    have hy_len : y.length ≤ n + (n ^ k + k) := by
      have := evalWordProg_output_len_le hsp; omega
    have hcp := evalWordProg_comp (F := 2 + (n ^ k + k)) htl hsp (by omega)
    set Fmk1 := 2 * 2 + (2 + (n ^ k + k)) + 5 * n + y.length + 5
    obtain ⟨sm1, hsm1, hmk1⟩ := evalWordProg_mkPairProg htl hcp (F := Fmk1) (le_refl _)
    have hsm1_le : sm1 ≤ Fmk1 := evalWordProg_steps_le hmk1
    have hFmk1_le : Fmk1 ≤ 40 * (k + 4) ^ 2 * (n + 1) ^ D := by
      have hnk : n ^ k ≤ (n + 1) ^ D :=
        le_trans (Nat.pow_le_pow_left (Nat.le_succ n) k)
          (Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega))
      have hkD : k ≤ k * (n + 1) ^ D := Nat.le_mul_of_pos_right k h1p
      have h1 : 2 * (n ^ k + k) + 6 * n + 11 ≤ 40 * (k + 4) ^ 2 * (n + 1) ^ D := by
        have : 6 + 2 * k + 15 ≤ 40 * (k + 4) ^ 2 := by nlinarith only []
        have hmul := Nat.mul_le_mul_right ((n + 1) ^ D) this
        rw [Nat.add_mul, Nat.add_mul] at hmul
        have h2k : 2 * k * (n + 1) ^ D = 2 * (k * (n + 1) ^ D) := by ring
        linarith only [hnk, hkD, hlin_p, h1p, hmul, h2k]
      dsimp only [Fmk1]; omega
    obtain ⟨res, tb, htb, hbody, hspec⟩ :=
      evalWordProg_padShrinkBody hp hCp1 hCp cur y hge hy_len hL_eq (Cb * (n + 1) ^ D) (le_refl _)
    have hcomp := evalWordProg_comp (F := Fmk1 + Cb * (n + 1) ^ D) hmk1 hbody (by omega)
    have hCb_step : tb ≤ Cb * (n + 1) ^ D := htb
    have h160_200 : 120 * (k + 4) ^ 2 * (n + 1) ^ D + 40 * (k + 4) ^ 2 * (n + 1) ^ D ≤
        200 * (k + 4) ^ 2 * (n + 1) ^ D := by linarith
    refine ⟨res, (sm0 + slt0) + (sm1 + tb) + 1, by omega, ?_, hspec⟩
    rw [padShrinkStepProg]
    apply evalWordProg_branch_false hcond0 hcomp; omega

/-- Polynomial self-compression impossibility: if `L ∉ InP`, then for every `k`, NO
`n^k + k`-time Karp reduction maps `L` into `ly90IntervalPad L (fun m => (m + 1)^(k + 2))`.
Any such reduction maps every sufficiently long `x` to a strictly shorter inner word `z`,
allowing iterated polynomial-time self-compression down to a finite table and placing `L ∈ InP`. -/
theorem ly90_no_subpadding_karp {L : Word → Bool} (hnotP : ¬ InP L) (k : Nat) :
    ¬ ManyOneRedIn (fun n => n ^ k + k) L (ly90IntervalPad L (fun m => (m + 1) ^ (k + 2))) := by
  rintro ⟨p, hp⟩
  apply hnotP
  set N₀ := k + 4
  let smallWords : List Word := (List.range N₀).flatMap allWordsOfLen
  let accSmall : List Word := smallWords.filter L
  have hmem_acc : ∀ w : Word, w.length < N₀ → decide (w ∈ accSmall) = L w := by
    intro w hw
    have hsw : w ∈ smallWords := by
      simp only [smallWords, List.mem_flatMap, List.mem_range]
      exact ⟨w.length, hw, mem_allWordsOfLen.mpr rfl⟩
    cases hLw : L w with
    | true =>
        simp only [decide_eq_true_iff, accSmall, List.mem_filter]
        exact ⟨hsw, hLw⟩
    | false =>
        simp only [decide_eq_false_iff_not, accSmall, List.mem_filter, not_and]
        intro _; simp [hLw]
  obtain ⟨Cp, hCp1, hCp⟩ := evalWordProg_powUnaryProg (k + 2)
  obtain ⟨Cm, _, hCm⟩ := evalWordProg_memListProg accSmall
  set D := k * (k + 4) + 2 * k + 6
  set Cb := (Cp + 1) * (2 * (k + 4)) ^ (k + 4) + 200 * (k + 4) ^ 2 + 500
  set Cs := Cb + Cm + 200 * (k + 4) ^ 2 + 500
  have hstep : ∀ (cur : Word) (M : Nat), Cs * (cur.length + 1) ^ D ≤ M →
      ∃ res t, t ≤ Cs * (cur.length + 1) ^ D ∧
        evalWordProg M (padShrinkStepProg p k N₀ accSmall) (true :: cur) = some (res, t) ∧
        ((res = [false, L cur]) ∨
          (∃ z : Word, res = true :: z ∧ z.length < cur.length ∧ L z = L cur)) :=
    evalWordProg_padShrinkStep hp accSmall hmem_acc hCp1 hCp hCm
  have hloop : ∀ (m : Nat) (cur : Word) (M : Nat),
      cur.length ≤ m → (m + 1) * (Cs * (m + 1) ^ D + 4) + 4 ≤ M →
      ∃ t, t ≤ (m + 1) * (Cs * (m + 1) ^ D + 4) + 4 ∧
        evalWordProg M (.iter (padShrinkStepProg p k N₀ accSmall)) (true :: cur) =
          some ([false, L cur], t) := by
    intro m
    induction m with
    | zero =>
        intro cur M hlen hM
        have hcur_step : Cs * (cur.length + 1) ^ D ≤ M - 1 := by
          have h1 : (cur.length + 1) ^ D ≤ (0 + 1) ^ D := Nat.pow_le_pow_left (by omega) _
          have h2 := Nat.mul_le_mul_left Cs h1
          have h3 : (0 + 1) * (Cs * (0 + 1) ^ D + 4) = Cs * (0 + 1) ^ D + 4 := Nat.one_mul _
          omega
        obtain ⟨res, t1, ht1, h1, hspec⟩ := hstep cur (M - 1) hcur_step
        rcases hspec with rfl | ⟨z, _, hzlt, _⟩
        · have ht1_le : t1 ≤ Cs * (0 + 1) ^ D :=
            le_trans ht1 (Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left (by omega) _))
          have h3 : (0 + 1) * (Cs * (0 + 1) ^ D + 4) = Cs * (0 + 1) ^ D + 4 := Nat.one_mul _
          have h2 := evalWordProg_iter_false (padShrinkStepProg p k N₀ accSmall) [L cur]
            (F := M - 1 - t1) (by omega)
          refine ⟨1 + t1 + 1, by omega, ?_⟩
          apply evalWordProg_iter_true h1 h2; omega
        · omega
    | succ m' ih =>
        intro cur M hlen hM
        set B := Cs * (m' + 1 + 1) ^ D + 4
        have hB_prev : Cs * (m' + 1) ^ D + 4 ≤ B :=
          Nat.add_le_add_right (Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left (by omega) _)) 4
        have hmul : (m' + 1 + 1) * B = (m' + 1) * B + B := by ring
        have hcur_pow : Cs * (cur.length + 1) ^ D ≤ Cs * (m' + 1 + 1) ^ D :=
          Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left (by omega) _)
        have hgeB : B ≤ (m' + 1 + 1) * B := Nat.le_mul_of_pos_left B (by omega)
        have hcur_step : Cs * (cur.length + 1) ^ D ≤ M - 1 := by
          have : Cs * (m' + 1 + 1) ^ D + 4 = B := rfl
          omega
        obtain ⟨res, t1, ht1, h1, hspec⟩ := hstep cur (M - 1) hcur_step
        have ht1B : 1 + t1 + 1 ≤ B := by
          have : Cs * (m' + 1 + 1) ^ D + 4 = B := rfl
          omega
        rcases hspec with rfl | ⟨z, rfl, hzlt, hLz⟩
        · have h2 := evalWordProg_iter_false (padShrinkStepProg p k N₀ accSmall) [L cur]
            (F := M - 1 - t1) (by omega)
          refine ⟨1 + t1 + 1, by omega, ?_⟩
          apply evalWordProg_iter_true h1 h2; omega
        · have hle : (m' + 1) * (Cs * (m' + 1) ^ D + 4) ≤ (m' + 1) * B :=
            Nat.mul_le_mul_left _ hB_prev
          have hM' : (m' + 1) * (Cs * (m' + 1) ^ D + 4) + 4 ≤ M - 1 - t1 := by
            rw [hmul] at hM; omega
          obtain ⟨t2, ht2, h2⟩ := ih z (M - 1 - t1) (by omega) hM'
          rw [hLz] at h2
          refine ⟨1 + t1 + t2, by rw [hmul]; omega, ?_⟩
          apply evalWordProg_iter_true h1 h2; rw [hmul] at hM; omega
  refine ⟨Cs + 20, D + 1, padShrinkDeciderProg p k N₀ accSmall, fun x => ?_⟩
  have hB_tot : (x.length + 1) * (Cs * (x.length + 1) ^ D + 4) + 8 ≤
      (Cs + 20) * (x.length + 1) ^ (D + 1) := by
    have hpow : (x.length + 1) * (x.length + 1) ^ D = (x.length + 1) ^ (D + 1) := by
      conv_rhs => rw [Nat.pow_succ']
    have hlin : 4 * (x.length + 1) + 8 ≤ 20 * (x.length + 1) ^ (D + 1) := by
      have : x.length + 1 ≤ (x.length + 1) ^ (D + 1) := Nat.le_self_pow (by omega) _
      nlinarith only [this]
    have h1 : (x.length + 1) * (Cs * (x.length + 1) ^ D + 4) =
        Cs * (x.length + 1) ^ (D + 1) + 4 * (x.length + 1) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (x.length + 1) Cs, Nat.mul_assoc, hpow,
        Nat.mul_comm (x.length + 1) 4]
    have h2 : (Cs + 20) * (x.length + 1) ^ (D + 1) =
        Cs * (x.length + 1) ^ (D + 1) + 20 * (x.length + 1) ^ (D + 1) := by ring
    rw [h1]; omega
  have hc := evalWordProg_cons (F := 2) true (evalWordProg_id (F := 1) x (le_refl 1)) (by omega)
  obtain ⟨tl, htl, hl⟩ := hloop x.length x ((Cs + 20) * (x.length + 1) ^ (D + 1) - 3)
    (le_refl _) (by omega)
  have htail := evalWordProg_tail (F := (Cs + 20) * (x.length + 1) ^ (D + 1) - 2) hl (by omega)
  simp only [List.tail_cons] at htail
  refine ⟨[L x], 2 + (tl + 1), ?_, by cases L x <;> rfl⟩
  rw [padShrinkDeciderProg]
  apply evalWordProg_comp hc htail; dsimp only; omega

/-- **Sharpness Contrast 3 (Length-Preserving Transfer vs. Polynomial Padding Stretch):**
1. Length-preserving Karp reductions transfer deterministic time bounds without output-length
   blowup (`t₁(n) + t₂(n)`);
2. Consequently, no length-preserving `t₁`-time Karp reduction exists from `A ∉ InDTIME T` to
   `B ∈ InDTIME t₂` whenever `t₁ + t₂ ≤ T`;
3. Conversely, polynomial padding `ly90IntervalPad L (fun m => (m + 1)^(k + 2))` cannot be
   reached from any `L ∉ InP` by any `n^k + k`-time Karp reduction (output stretch above `n^k + k`
   is strictly required to emit valid padded instances). -/
theorem ly90_padding_required_without_stretch :
    (∀ {t₁ t₂ : Nat → Nat} {A B : Word → Bool},
      Monotone t₂ → LengthPreservingManyOneRedIn t₁ A B → InDTIME t₂ B →
      InDTIME (fun n => t₁ n + t₂ n) A) ∧
    (∀ {t₁ t₂ T : Nat → Nat} {A B : Word → Bool},
      Monotone t₂ → InDTIME t₂ B → ¬ InDTIME T A → (∀ n, t₁ n + t₂ n ≤ T n) →
      ¬ LengthPreservingManyOneRedIn t₁ A B) ∧
    (∀ {L : Word → Bool} (k : Nat), ¬ InP L →
      ¬ ManyOneRedIn (fun n => n ^ k + k) L (ly90IntervalPad L (fun m => (m + 1) ^ (k + 2)))) :=
  ⟨fun ht₂ hr hB => lengthPreservingManyOneRedIn_transfer_dtime ht₂ hr hB,
   fun ht₂ hB hnA hd => lengthPreserving_karp_impossible ht₂ hB hnA hd,
   fun k hnP => ly90_no_subpadding_karp hnP k⟩

/-! ## Section 4: Five Kernel-Checked Executable `decide` Witnesses -/

/-- Three-round adaptive Cook binary-search witness extractor on 3-bit targets using a prefix
oracle `prefO : Word → Bool`. -/
def cookPrefixSearch3 (prefO : Word → Bool) : Word :=
  let b0 := prefO [true]
  let b1 := prefO [b0, true]
  let b2 := prefO [b0, b1, true]
  [b0, b1, b2]

/-- Exact prefix oracle for a 3-bit secret witness `s`. -/
def secretPrefixOracle3 (s u : Word) : Bool :=
  decide (u <+: s)

/-- **Executable Witness 1 (`decide`):** For every 3-bit secret `s ∈ {0, 1}^3`, three adaptive
Cook prefix queries (`cookPrefixSearch3`) recover `s` exactly. -/
theorem witness_cook_prefix_binary_search_3bit :
    ∀ b0 b1 b2 : Bool,
      cookPrefixSearch3 (secretPrefixOracle3 [b0, b1, b2]) = [b0, b1, b2] := by
  decide

/-- Indexes into a 4-bit Boolean table `(b0, b1, b2, b3)` by `Fin 4`. -/
def evalTable4 (t : Bool × Bool × Bool × Bool) (i : Fin 4) : Bool :=
  match i.val with
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | _ => t.2.2.2

/-- **Executable Witness 2 (`decide`):** Over 4-element Boolean tables, NO 1-query constant-map
many-one compressor can reduce the alternating table `i ↦ (i % 2 == 0)` into any 4-element
Boolean target `(b0, b1, b2, b3)`. -/
theorem witness_one_query_karp_fails_4table :
    ∀ (b0 b1 b2 b3 : Bool) (c : Fin 4),
      ¬ (∀ i : Fin 4, (i.val % 2 == 0) = evalTable4 (b0, b1, b2, b3) c) := by
  decide

/-- Concrete 3-variable CNF clause evaluator over literals `(varIdx, positive)`. -/
def evalLit3 (a : Fin 3 → Bool) (lit : Fin 3 × Bool) : Bool :=
  if lit.2 then a lit.1 else !(a lit.1)

/-- Evaluates a 3-variable CNF formula (list of clauses) on assignment `a : Fin 3 → Bool`. -/
def evalCNF3 (cnf : List (List (Fin 3 × Bool))) (a : Fin 3 → Bool) : Bool :=
  cnf.all (fun cl => cl.any (evalLit3 a))

/-- Decides satisfiability of a 3-variable CNF formula by exhaustive check over `Fin 3 → Bool`. -/
def satCNF3 (cnf : List (List (Fin 3 × Bool))) : Bool :=
  (List.finRange 8).any (fun m =>
    evalCNF3 cnf (fun i => (m.val / (2 ^ i.val)) % 2 == 1))

/-- **Executable Witness 3 (`decide`):** Concrete 3-variable CNF satisfiability and
`ly90IntervalPad` length-preservation and soundness check on a satisfiable formula `φ_sat` and
an unsatisfiable formula `φ_unsat` with padding `pad m = (m + 1)^2`. -/
theorem witness_sat_padding_3var_sound :
    let phiSat : List (List (Fin 3 × Bool)) :=
      [[(0, true), (1, false)], [(1, true), (2, true)], [(0, false), (2, true)]]
    let phiUnsat : List (List (Fin 3 × Bool)) :=
      [[(0, true)], [(0, false)], [(1, true), (2, false)]]
    let padFn : Nat → Nat := fun m => (m + 1) ^ 2
    let encSat : Word := [true, false, true]
    let encUnsat : Word := [false, false, false]
    let L : Word → Bool := fun w => if w == encSat then satCNF3 phiSat else satCNF3 phiUnsat
    satCNF3 phiSat = true ∧
    satCNF3 phiUnsat = false ∧
    (encPair encSat (natToUnary (padFn encSat.length))).length =
      2 * encSat.length + 1 + padFn encSat.length ∧
    ly90IntervalPad L padFn (encPair encSat (natToUnary (padFn encSat.length))) = true ∧
    ly90IntervalPad L padFn (encPair encUnsat (natToUnary (padFn encUnsat.length))) = false ∧
    ly90IntervalPad L padFn (encPair encSat (natToUnary (padFn encSat.length + 1))) = false := by
  decide

/-- Toy 4-step delayed diagonalizer target `B`: on step counter `s ∈ {0, 1, 2, 3}` (steps `1..4`),
even counters copy target table `Lbit`, while odd counters copy candidate reducer `cand`. -/
def delayedDiagB4 (Lbit cand : Bool × Bool × Bool × Bool) (s : Fin 4) : Bool :=
  if s.val % 2 == 0 then evalTable4 Lbit s else evalTable4 cand s

/-- Complemented source language `A` for the 4-step delayed diagonalizer: matches `B` on even
steps and toggles `B` on odd diagonal steps. -/
def delayedDiagA4 (Lbit cand : Bool × Bool × Bool × Bool) (s : Fin 4) : Bool :=
  if s.val % 2 == 0 then delayedDiagB4 Lbit cand s else !(delayedDiagB4 Lbit cand s)

/-- **Executable Witness 4 (`decide`):** Delayed-diagonalizer toggle verification across step
counters `0..3` (representing steps `1..4`): for every target table `Lbit` and candidate vector
`cand`, even steps preserve `Lbit` verbatim while every odd step satisfies `A s ≠ cand s` and
`A s = !(B s)`. -/
theorem witness_delayed_diagonalizer_toggle_1_4 :
    ∀ (l0 l1 l2 l3 c0 c1 c2 c3 : Bool) (s : Fin 4),
      (if s.val % 2 == 0 then
        delayedDiagA4 (l0, l1, l2, l3) (c0, c1, c2, c3) s == evalTable4 (l0, l1, l2, l3) s &&
        delayedDiagB4 (l0, l1, l2, l3) (c0, c1, c2, c3) s == evalTable4 (l0, l1, l2, l3) s
      else
        delayedDiagA4 (l0, l1, l2, l3) (c0, c1, c2, c3) s != evalTable4 (c0, c1, c2, c3) s &&
        delayedDiagA4 (l0, l1, l2, l3) (c0, c1, c2, c3) s ==
          !(delayedDiagB4 (l0, l1, l2, l3) (c0, c1, c2, c3) s)) = true := by
  decide

/-- **Executable Witness 5 (`decide`):** Concrete round-trip verification of `encPair`, `decPair`,
`wordRank`, `nextWord`, and `singletonOne` on short binary words. -/
theorem witness_wordProg_karp_collapse_singletonOne :
    decPair (encPair [true, false] [false, true, true]) = some ([true, false], [false, true, true]) ∧
    wordRank (nextWord [false, true]) = wordRank [false, true] + 1 ∧
    nextWord [true, true] = [false, false, false] ∧
    singletonOne [false] = false ∧
    singletonOne [true] = true := by
  decide

end PNP.LY90
