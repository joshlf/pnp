/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TardosBUVDPFingerprintingCore

/-!
# Multi-Column Approximate-DP Fingerprinting (`BUV '14/'18`), Adaptive SQ `IFC`, & `NC⁰_4` Hardness (`UV '11`)

This module extends `PNP.TardosBUVDPFingerprintingCore` in two directions:

1. **Multi-Column Tardos Lower Bound, `padCodebook`, & Adaptive SQ `IFC` (Section 1):**
   - Multi-column product expectation `colProdExpect` over `d` independent Tardos columns,
     rational AM-GM / Cauchy–Schwarz (`colProdExpect_cauchy_schwarz`, `colAlgExpect_cauchy_schwarz`),
     single-user row-exchange invariance (`colProdExpect_swap_row`), and bounded `L¹` score norm
     (`colProdExpect_bitScore_abs_le ≤ 2`).
   - Full multi-column approximate-DP lower bound `tardos_dp_sample_lower_bound` (`d ≤ 4096 * n^2 * E^2`
     whenever `δ * (128 * n) ≤ 1`), padding reduction `padCodebook` (`buv_dp_marginal_sample_lower_bound`:
     `d ≤ 4194304 * E^2 * max 1 (α * N)^2`, i.e., `N = Ω(√d / (α * E))`, Bun–Ullman–Vadhan
     *STOC '14* / *SICOMP* '18), and adaptive statistical-query Interactive Fingerprinting Codes
     `AdaptiveSQCurator` / `hu_su_adaptive_sq_lower_bound` (Hardt–Ullman *FOCS '14*, Steinke–Ullman
     *ITA '16*), explicitly partitioned from stateless SQ (`VStat.lean`).
2. **`BLR '13` vs. `UV '11` (`NC⁰_4` Local PRG/OWF → `AC⁰_1` `2`-Way Marginal Hardness, Section 2):**
   - `TwoWayQuery` (`AC⁰_1` conjunctions) and constructive exponential-mechanism synthetic-data
     existence `blr_dp_synthetic_data_existence` (Blum–Ligett–Roth *J. ACM* '13, `(E^2, 0)`-DP
     with `(2 ^ D) ^ m` enumeration).
   - Degree-`4`-to-`2` quadratic lifting `encodeNC04Row` for arbitrary `NC⁰_4` verification/PRG
     circuits `C : NC0Circuit 4 d_in m_out`: `2`-way marginal accuracy `≤ α` forces row validity
     (`uv11_twoWay_forces_nc04_validity`), turning any `(E, δ)`-DP `2`-way marginal sanitizer
     into a fresh witness/signature forger (`uv11_dp_synth_implies_nc04_forgery`, Ullman–Vadhan
     *TCC '11*, conditional on `NC⁰` OWF/PRG `DNRRV '09` rather than `P ≠ NP` or `TFNP`), bridged
     to `PNP.GLWGVToNC0AvoidCore.glwRank2BilinearNC04` via choice-free `decide` witness
     `quad4_twoWay_encoded_decide`.

## Attribution & Prior Art

- Credits `https://github.com/cslib-community/cslib-frontier` (`Privacy/DifferentialPrivacy/*`,
  `StatisticalQuery/VStat.lean`) for pure-DP packing, reconstruction, and stateless VStat bounds.
- References Tardos (*J. ACM* '08, `doi:10.1145/1346330.1346335`), Bun–Ullman–Vadhan (*STOC '14*
  `doi:10.1145/2591796.2591877`, *SICOMP* '18 `doi:10.1137/15M1033587`), Hardt–Ullman (*FOCS '14*
  `doi:10.1109/FOCS.2014.55`), Steinke–Ullman (`arXiv:1410.1228`, `doi:10.1109/ita.2016.7888199`),
  Blum–Ligett–Roth (*J. ACM* '13, `doi:10.1145/2450142.2450148`), Applebaum–Ishai–Kushilevitz /
  `DNRRV '09` (`doi:10.1145/1536414.1536467`), and Ullman–Vadhan (*TCC '11*,
  `doi:10.1007/978-3-642-19571-6_24`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.UV11NC0SyntheticDataHardnessCore

open PNP
open PNP.ResXorLinearAlgebraCore
open PNP.GLWGVToNC0AvoidCore
open PNP.AC0ParityLowerBound
open PNP.TardosBUVDPFingerprintingCore

/-! ## Section 1: Multi-Column Approximate-DP Lower Bound & Adaptive SQ `IFC` -/

/-- Monadic bind on finite probability distributions `FinDist`. -/
def finDistBind {α β : Type} (D : FinDist α) (f : α → FinDist β) : FinDist β where
  weights := D.weights.flatMap fun p => (f p.1).weights.map fun q => (q.1, p.2 * q.2)
  nonneg := by
    intro r hr
    obtain ⟨p, hp, q, hq, rfl⟩ := by simpa only [List.mem_flatMap, List.mem_map] using hr
    exact mul_nonneg (D.nonneg p hp) ((f p.1).nonneg q hq)
  sum_eq_one := by
    rw [ratSum_flatMap]
    have hinner : ∀ p : α × ℚ,
        ratSum ((f p.1).weights.map fun q => (q.1, p.2 * q.2)) Prod.snd = p.2 := fun p => by
      rw [ratSum_map]; dsimp only; rw [← ratSum_mul_left, (f p.1).sum_eq_one, mul_one]
    rw [ratSum_congr fun p _ => hinner p, D.sum_eq_one]

/-- Pushforward map `finDistMap g D` on finite distributions. -/
def finDistMap {α β : Type} (g : α → β) (D : FinDist α) : FinDist β where
  weights := D.weights.map fun p => (g p.1, p.2)
  nonneg := by
    intro r hr; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr; exact D.nonneg p hp
  sum_eq_one := by rw [ratSum_map]; exact D.sum_eq_one

/-- Expectation under `finDistMap g D` pulls `g` back into the observable. -/
@[simp] theorem finDistExpect_map {α β : Type} (D : FinDist α) (g : α → β) (X : β → ℚ) :
    (finDistMap g D).expect X = D.expect (fun a => X (g a)) := by
  dsimp only [FinDist.expect, finDistMap]; rw [ratSum_map]

/-- Probability of `E` under `finDistMap g D` pulls back to `E ∘ g`. -/
@[simp] theorem finDistProb_map {α β : Type} (D : FinDist α) (g : α → β) (E : β → Bool) :
    (finDistMap g D).prob E = D.prob (fun a => E (g a)) := by
  dsimp only [FinDist.prob]; rw [finDistExpect_map]

/-- Expectation under `finDistBind D f` decomposes as nested expectation. -/
theorem finDistExpect_bind {α β : Type} (D : FinDist α) (f : α → FinDist β) (X : β → ℚ) :
    (finDistBind D f).expect X = D.expect (fun a => (f a).expect X) := by
  dsimp only [FinDist.expect, finDistBind]
  rw [ratSum_flatMap]
  refine ratSum_congr fun p _ => ?_
  rw [ratSum_map, ratSum_mul_left]
  exact ratSum_congr fun q _ => by ring

/-- Probability of `E` under `finDistBind D f` averages `(f a).prob E`. -/
theorem finDistProb_bind {α β : Type} (D : FinDist α) (f : α → FinDist β) (E : β → Bool) :
    (finDistBind D f).prob E = D.expect (fun a => (f a).prob E) := by
  dsimp only [FinDist.prob]; exact finDistExpect_bind D f _

/-- Probability of any event lies in `[0, 1]`. -/
theorem finDistProb_bounds {α : Type} (D : FinDist α) (E : α → Bool) :
    0 ≤ D.prob E ∧ D.prob E ≤ 1 := by
  have h0 : D.expect (fun _ => (0 : ℚ)) ≤ D.expect (fun a => if E a then 1 else 0) :=
    D.expect_le_expect fun p _ => by split <;> norm_num
  have h1 : D.expect (fun a => if E a then 1 else 0) ≤ D.expect (fun _ => (1 : ℚ)) :=
    D.expect_le_expect fun p _ => by split <;> norm_num
  simp only [FinDist.expect_const] at h0 h1
  exact ⟨h0, h1⟩

/-- Union bound over a list of Boolean predicates on `FinDist`. -/
theorem finDistProb_any_le {α β : Type} (D : FinDist α) (l : List β) (P : β → α → Bool) :
    D.prob (fun a => l.any (fun b => P b a)) ≤ ratSum l (fun b => D.prob (P b)) := by
  dsimp only [FinDist.prob, FinDist.expect]
  have hpt : ∀ a : α, (if l.any (fun b => P b a) then (1 : ℚ) else 0) ≤
      ratSum l (fun b => if P b a then (1 : ℚ) else 0) := fun a => by
    induction l with
    | nil => simp
    | cons b l ih =>
        simp only [List.any_cons, ratSum_cons]
        have hnn : 0 ≤ ratSum l (fun c => if P c a then (1 : ℚ) else 0) :=
          ratSum_nonneg fun _ _ => by split <;> norm_num
        by_cases hpb : P b a = true <;> by_cases ha : l.any (fun c => P c a) = true <;>
          simp only [hpb, ha, Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true] at ih ⊢ <;>
          linarith
  calc ratSum D.weights (fun p => p.2 * if l.any (fun b => P b p.1) then 1 else 0)
      ≤ ratSum D.weights (fun p => p.2 * ratSum l (fun b => if P b p.1 then (1 : ℚ) else 0)) :=
        ratSum_le_ratSum fun p hp => mul_le_mul_of_nonneg_left (hpt p.1) (D.nonneg p hp)
    _ = ratSum D.weights (fun p => ratSum l (fun b => p.2 * if P b p.1 then (1 : ℚ) else 0)) :=
        ratSum_congr fun p _ => ratSum_mul_left l p.2 _
    _ = ratSum l (fun b => ratSum D.weights (fun p => p.2 * if P b p.1 then 1 else 0)) :=
        ratSum_comm D.weights l _

/-- Post-processing under deterministic map `g` preserves `(E, δ)`-DP. -/
theorem isApproxDPPair_map {α β : Type} {D₁ D₂ : FinDist α} {E δ : ℚ}
    (hdp : IsApproxDPPair D₁ D₂ E δ) (g : α → β) :
    IsApproxDPPair (finDistMap g D₁) (finDistMap g D₂) E δ := fun P => by
  rw [finDistProb_map, finDistProb_map]; exact hdp _

/-- Post-processing under randomized Markov kernel `f` preserves `(E, δ)`-DP. -/
theorem isApproxDPPair_bind {α β : Type} {D₁ D₂ : FinDist α} {E δ : ℚ}
    (hdp : IsApproxDPPair D₁ D₂ E δ) (f : α → FinDist β) :
    IsApproxDPPair (finDistBind D₁ f) (finDistBind D₂ f) E δ := fun P => by
  rw [finDistProb_bind, finDistProb_bind]
  simpa only [mul_one] using dp_bounded_expect_le D₁ D₂ E δ 1 zero_le_one hdp
    (fun a => (f a).prob P) (fun a _ => finDistProb_bounds (f a) P)

/-- Ceiling of a rational `q : ℚ` as a natural number (`0` when `q ≤ 0`). -/
def ratCeil (q : ℚ) : Nat :=
  if q ≤ 0 then 0 else (q.num.toNat + q.den - 1) / q.den

/-- `ratCeil q` upper-bounds `q`, and is strictly below `q + 1` whenever `0 ≤ q`. -/
theorem ratCeil_spec (q : ℚ) (hq : 0 ≤ q) :
    q ≤ (ratCeil q : ℚ) ∧ (ratCeil q : ℚ) < q + 1 := by
  by_cases hq0 : q ≤ 0
  · have heq : q = 0 := le_antisymm hq0 hq
    subst heq; simp [ratCeil]
  · have hq_pos : 0 < q := lt_of_not_ge hq0
    have hc_eq : ratCeil q = (q.num.toNat + q.den - 1) / q.den := by
      dsimp only [ratCeil]; simp only [hq0, ↓reduceIte]
    have hnum_pos : (0 : Int) < q.num := Rat.num_pos.mpr hq_pos
    have hden_pos : 0 < q.den := q.den_pos
    have hnum_eq : (q.num.toNat : Int) = q.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
    have hq_eq : q = (q.num.toNat : ℚ) / (q.den : ℚ) := by
      have hc : (q.num : ℚ) = (q.num.toNat : ℚ) := by exact_mod_cast hnum_eq.symm
      calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        _ = (q.num.toNat : ℚ) / (q.den : ℚ) := by rw [hc]
    have hdiv_ge : q.num.toNat ≤ ((q.num.toNat + q.den - 1) / q.den) * q.den := by
      have hmod := Nat.div_add_mod (q.num.toNat + q.den - 1) q.den
      have hlt : (q.num.toNat + q.den - 1) % q.den ≤ q.den - 1 :=
        Nat.le_pred_of_lt (Nat.mod_lt _ hden_pos)
      rw [Nat.mul_comm] at hmod; omega
    have hdiv_lt : ((q.num.toNat + q.den - 1) / q.den) * q.den < q.num.toNat + q.den := by
      have hle := Nat.div_mul_le_self (q.num.toNat + q.den - 1) q.den; omega
    have hden_q : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hden_pos
    have hge_q : (q.num.toNat : ℚ) ≤ (((q.num.toNat + q.den - 1) / q.den : Nat) : ℚ) * (q.den : ℚ) := by
      exact_mod_cast hdiv_ge
    have hlt_q : (((q.num.toNat + q.den - 1) / q.den : Nat) : ℚ) * (q.den : ℚ) <
        (q.num.toNat : ℚ) + (q.den : ℚ) := by exact_mod_cast hdiv_lt
    rw [hc_eq]
    constructor
    · calc q = (q.num.toNat : ℚ) / (q.den : ℚ) := hq_eq
        _ ≤ (((q.num.toNat + q.den - 1) / q.den : Nat) : ℚ) := (div_le_iff₀ hden_q).mpr hge_q
    · calc (((q.num.toNat + q.den - 1) / q.den : Nat) : ℚ)
          < ((q.num.toNat : ℚ) + (q.den : ℚ)) / (q.den : ℚ) := (lt_div_iff₀ hden_q).mpr hlt_q
        _ = (q.num.toNat : ℚ) / (q.den : ℚ) + 1 := div_add_same (ne_of_gt hden_q)
        _ = q + 1 := by rw [← hq_eq]

/-- If `q ≤ (N : ℚ)` and `0 ≤ q`, then `ratCeil q ≤ N`. -/
theorem ratCeil_le_nat {q : ℚ} {N : Nat} (hq : 0 ≤ q) (hle : q ≤ (N : ℚ)) : ratCeil q ≤ N := by
  have hlt := (ratCeil_spec q hq).2
  have hnat : ratCeil q < N + 1 := by exact_mod_cast (by push_cast; linarith :
    ((ratCeil q : Nat) : ℚ) < ((N + 1 : Nat) : ℚ))
  omega

/-- Prepend element `a` to finite vector `f : Fin d → α`. -/
def consFin {α : Type} {d : Nat} (a : α) (f : Fin d → α) : Fin (d + 1) → α :=
  Fin.cases a f

@[simp] private theorem consFin_zero {α : Type} {d : Nat} (a : α) (f : Fin d → α) :
    consFin a f 0 = a := rfl

@[simp] private theorem consFin_succ {α : Type} {d : Nat} (a : α) (f : Fin d → α) (j : Fin d) :
    consFin a f j.succ = f j := rfl

private theorem consFin_eta {α : Type} {d : Nat} (f : Fin (d + 1) → α) :
    consFin (f 0) (fun j => f j.succ) = f := by
  funext i; cases i using Fin.cases <;> rfl

/-- Replace coordinate `i` of column `x : F2Vec n` with Boolean value `b`. -/
def replaceBit {n : Nat} (i : Fin n) (x : F2Vec n) (b : Bool) : F2Vec n :=
  fun k => if k = i then b else x k

/-- Replace row `i : Fin n` across all `d` columns `X : Fin d → F2Vec n` with `b : Fin d → Bool`. -/
def replaceRow {n d : Nat} (X : Fin d → F2Vec n) (i : Fin n) (b : Fin d → Bool) :
    Fin d → F2Vec n :=
  fun j => replaceBit i (X j) (b j)

/-- Replace column `j : Fin d` of `X` with `x`. -/
def replaceCol {α : Type} {d : Nat} (j : Fin d) (X : Fin d → α) (x : α) : Fin d → α :=
  fun k => if k = j then x else X k

/-- Two `n`-user, `d`-column datasets `X, X'` are adjacent at user `i` if all other users agree. -/
def AdjacentAt {n d : Nat} (i : Fin n) (X X' : Fin d → F2Vec n) : Prop :=
  ∀ (j : Fin d) (k : Fin n), k ≠ i → X j k = X' j k

/-- `replaceRow X i b` is always adjacent to `X` at user `i`. -/
theorem adjacentAt_replaceRow {n d : Nat} (X : Fin d → F2Vec n) (i : Fin n) (b : Fin d → Bool) :
    AdjacentAt i X (replaceRow X i b) := by
  intro j k hki; simp [replaceRow, replaceBit, hki]

/-- A column-indexed mechanism `M` is `(E, δ)`-differentially private across single-user changes
if replacing any user row `i : Fin n` preserves output probabilities within `(E, δ)`. -/
def IsApproxDP {n d : Nat} {Out : Type} (M : (Fin d → F2Vec n) → FinDist Out) (E δ : ℚ) : Prop :=
  ∀ (i : Fin n) (X X' : Fin d → F2Vec n), AdjacentAt i X X' → IsApproxDPPair (M X) (M X') E δ

/-- Exact rational product expectation over `d` independent Tardos grid points and `Bern(p)^n`
columns `(tardosGridDist n L × Bern(p)^n)^d`. -/
def colProdExpect (n L : Nat) : (d : Nat) →
    ((Fin d → TardosPt n L) → (Fin d → F2Vec n) → ℚ) → ℚ
  | 0, F => F Fin.elim0 Fin.elim0
  | d + 1, F =>
      ratSum (tardosPts n L) fun pt =>
        tardosPtWeight n L pt *
          ratSum (allF2Vecs n) fun x =>
            bernWeight (tardosPtProb n L pt) x *
              colProdExpect n L d fun pts' xs' =>
                F (consFin pt pts') (consFin x xs')

/-- Product expectation over `d` independent Bernoulli bits `(b' j ~ Bern(p j))`. -/
def bernBitExpect (n L : Nat) : (d : Nat) →
    (Fin d → TardosPt n L) → ((Fin d → Bool) → ℚ) → ℚ
  | 0, _, F => F Fin.elim0
  | d + 1, pts, F =>
      let p := tardosPtProb n L (pts 0)
      p * bernBitExpect n L d (fun j => pts j.succ) (fun b' => F (consFin true b')) +
        (1 - p) * bernBitExpect n L d (fun j => pts j.succ) (fun b' => F (consFin false b'))

private theorem tardosPtProb_bounds {n L : Nat} (hn : 1 ≤ n) (pt : TardosPt n L) :
    0 < tardosPtProb n L pt ∧ tardosPtProb n L pt < 1 := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  cases pt with
  | center j =>
      have hj : (j.val : ℚ) < 4096 * (n : ℚ) := by exact_mod_cast j.isLt
      have hnn : 0 ≤ (j.val : ℚ) * (1 / (8192 * (n : ℚ))) := by positivity
      have hup : (j.val : ℚ) * (1 / (8192 * (n : ℚ))) < 1 / 2 := by
        calc (j.val : ℚ) * (1 / (8192 * (n : ℚ)))
            < (4096 * (n : ℚ)) * (1 / (8192 * (n : ℚ))) := by gcongr
          _ = 1 / 2 := by field_simp [ne_of_gt hn_pos]; norm_num
      dsimp only [tardosPtProb, tardosCenterA]; exact ⟨by linarith, by linarith⟩
  | tail side m j =>
      have hj : (j.val : ℚ) < 4096 * (n : ℚ) := by exact_mod_cast j.isLt
      have h4pos : (0 : ℚ) < (4 ^ (m.val + 2) : ℚ) := by positivity
      have ha₀ : 0 < tardosLeftTailA n m.val j.val := by
        dsimp only [tardosLeftTailA]; positivity
      have ha₁ : tardosLeftTailA n m.val j.val ≤ 1 / (4 ^ (m.val + 1) : ℚ) := by
        dsimp only [tardosLeftTailA]
        calc 1 / (4 ^ (m.val + 2) : ℚ) + (j.val : ℚ) * (3 / ((4096 * (n : ℚ)) * 4 ^ (m.val + 2)))
            ≤ 1 / (4 ^ (m.val + 2) : ℚ) +
                (4096 * (n : ℚ)) * (3 / ((4096 * (n : ℚ)) * 4 ^ (m.val + 2))) := by gcongr
          _ = 1 / (4 ^ (m.val + 1) : ℚ) := by
              rw [pow_succ (4 : ℚ)]; field_simp [ne_of_gt hn_pos, ne_of_gt h4pos]; ring
      have h14 : 1 / (4 ^ (m.val + 1) : ℚ) ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one
        (by norm_num) (by exact_mod_cast Nat.le_self_pow (by omega : m.val + 1 ≠ 0) 4)
      cases side <;> dsimp only [tardosPtProb] <;> constructor <;> linarith

private theorem tardosPtWeight_nonneg {n L : Nat} (hL : 1 ≤ L) (pt : TardosPt n L) :
    0 ≤ tardosPtWeight n L pt := by
  have htm := (tardosTotalMass_bounds hL).1
  refine div_nonneg ?_ (by linarith); cases pt <;> dsimp [tardosPtMass] <;> positivity

private theorem tardosPtWeight_sum_eq_one {n L : Nat} (hn : 1 ≤ n) (hL : 1 ≤ L) :
    ratSum (tardosPts n L) (tardosPtWeight n L) = 1 := by
  simpa [ratSum_map, tardosGridDist] using (tardosGridDist n L hn hL).sum_eq_one

private theorem ratSum_tardosBern_const {n L : Nat} (hn : 1 ≤ n) (hL : 1 ≤ L) (c : ℚ) :
    ratSum (tardosPts n L) (fun pt => tardosPtWeight n L pt *
      ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x * c)) = c := by
  have h1 : ∀ pt, ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x * c) = c := fun pt => by
    rw [← ratSum_mul_right, bernWeight_sum_eq_one, one_mul]
  rw [ratSum_congr fun pt _ => congrArg (tardosPtWeight n L pt * ·) (h1 pt),
    ← ratSum_mul_right, tardosPtWeight_sum_eq_one hn hL, one_mul]

/-- Constant expectation under `colProdExpect` equals the constant. -/
theorem colProdExpect_const {n L : Nat} (hn : 1 ≤ n) (hL : 1 ≤ L) (d : Nat) (c : ℚ) :
    colProdExpect n L d (fun _ _ => c) = c := by
  induction d with
  | zero => rfl
  | succ d ih =>
      dsimp only [colProdExpect]
      rw [ratSum_congr fun pt _ => congrArg (tardosPtWeight n L pt * ·)
        (ratSum_congr fun x _ => congrArg (bernWeight (tardosPtProb n L pt) x * ·) ih)]
      exact ratSum_tardosBern_const hn hL c

/-- Extensionality for `colProdExpect`. -/
theorem colProdExpect_congr (n L d : Nat)
    {F G : (Fin d → TardosPt n L) → (Fin d → F2Vec n) → ℚ}
    (h : ∀ pts xs, F pts xs = G pts xs) :
    colProdExpect n L d F = colProdExpect n L d G := by
  induction d with
  | zero => exact h Fin.elim0 Fin.elim0
  | succ d ih =>
      dsimp only [colProdExpect]
      refine ratSum_congr fun pt _ => congrArg _ (ratSum_congr fun x _ => congrArg _ ?_)
      exact ih fun pts' xs' => h _ _

/-- Additivity of `colProdExpect`. -/
theorem colProdExpect_add (n L d : Nat)
    (F G : (Fin d → TardosPt n L) → (Fin d → F2Vec n) → ℚ) :
    colProdExpect n L d (fun pts xs => F pts xs + G pts xs) =
      colProdExpect n L d F + colProdExpect n L d G := by
  induction d with
  | zero => rfl
  | succ d ih =>
      dsimp only [colProdExpect]
      have h1 : ∀ pt x, colProdExpect n L d
            (fun pts' xs' => F (consFin pt pts') (consFin x xs') + G (consFin pt pts') (consFin x xs')) =
          colProdExpect n L d (fun pts' xs' => F (consFin pt pts') (consFin x xs')) +
            colProdExpect n L d (fun pts' xs' => G (consFin pt pts') (consFin x xs')) :=
        fun pt x => ih _ _
      simp_rw [h1, mul_add, ratSum_add, mul_add]
      exact ratSum_add _ _ _

/-- Scalar multiplication pulls out of `colProdExpect`. -/
theorem colProdExpect_smul (n L d : Nat) (c : ℚ)
    (F : (Fin d → TardosPt n L) → (Fin d → F2Vec n) → ℚ) :
    colProdExpect n L d (fun pts xs => c * F pts xs) = c * colProdExpect n L d F := by
  induction d with
  | zero => rfl
  | succ d ih =>
      dsimp only [colProdExpect]
      have h1 : ∀ pt x, colProdExpect n L d (fun pts' xs' => c * F (consFin pt pts') (consFin x xs')) =
          c * colProdExpect n L d (fun pts' xs' => F (consFin pt pts') (consFin x xs')) :=
        fun pt x => ih _
      have h2 : ∀ pt : TardosPt n L,
          ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x *
            (c * colProdExpect n L d (fun pts' xs' => F (consFin pt pts') (consFin x xs')))) =
          c * ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x *
            colProdExpect n L d (fun pts' xs' => F (consFin pt pts') (consFin x xs'))) := fun pt => by
        rw [ratSum_mul_left]; exact ratSum_congr fun x _ => by ring
      rw [ratSum_congr fun pt _ => congrArg (tardosPtWeight n L pt * ·)
        ((ratSum_congr fun x _ => congrArg (bernWeight _ x * ·) (h1 pt x)).trans (h2 pt))]
      rw [ratSum_mul_left]; exact ratSum_congr fun pt _ => by ring

/-- Linearity of `colProdExpect` across `ratSum l`. -/
theorem colProdExpect_ratSum {α : Type} (n L d : Nat) (l : List α)
    (F : α → (Fin d → TardosPt n L) → (Fin d → F2Vec n) → ℚ) :
    colProdExpect n L d (fun pts xs => ratSum l (fun a => F a pts xs)) =
      ratSum l (fun a => colProdExpect n L d (F a)) := by
  induction l with
  | nil =>
      simp only [ratSum_nil]
      have h0 : (fun (_ : Fin d → TardosPt n L) (_ : Fin d → F2Vec n) => (0 : ℚ)) =
          fun _ _ => 0 * (1 : ℚ) := funext fun _ => funext fun _ => by ring
      rw [h0, colProdExpect_smul]; ring
  | cons a l ih =>
      simp only [ratSum_cons]
      rw [colProdExpect_add, ih]

/-- Pointwise monotonicity for `colProdExpect`. -/
theorem colProdExpect_le_expect {n L : Nat} (hn : 1 ≤ n) (hL : 1 ≤ L) (d : Nat)
    {F G : (Fin d → TardosPt n L) → (Fin d → F2Vec n) → ℚ}
    (h : ∀ pts xs, F pts xs ≤ G pts xs) :
    colProdExpect n L d F ≤ colProdExpect n L d G := by
  induction d with
  | zero => exact h Fin.elim0 Fin.elim0
  | succ d ih =>
      dsimp only [colProdExpect]
      refine ratSum_le_ratSum fun pt _ => mul_le_mul_of_nonneg_left
        (ratSum_le_ratSum fun x _ => mul_le_mul_of_nonneg_left
          (ih fun pts' xs' => h _ _)
          (bernWeight_nonneg (le_of_lt (tardosPtProb_bounds hn pt).1)
            (le_of_lt (tardosPtProb_bounds hn pt).2) x))
        (tardosPtWeight_nonneg hL pt)

/-- Non-negativity for `colProdExpect`. -/
theorem colProdExpect_nonneg {n L : Nat} (hn : 1 ≤ n) (hL : 1 ≤ L) (d : Nat)
    {F : (Fin d → TardosPt n L) → (Fin d → F2Vec n) → ℚ}
    (h : ∀ pts xs, 0 ≤ F pts xs) :
    0 ≤ colProdExpect n L d F := by
  have h0 : colProdExpect n L d (fun _ _ => 0) = 0 := by
    have hz : (fun (_ : Fin d → TardosPt n L) (_ : Fin d → F2Vec n) => (0 : ℚ)) =
        fun _ _ => 0 * (1 : ℚ) := funext fun _ => funext fun _ => by ring
    rw [hz, colProdExpect_smul]; ring
  rw [← h0]; exact colProdExpect_le_expect hn hL d h

/-- Triangle inequality `|colProdExpect F| ≤ colProdExpect |F|`. -/
theorem abs_colProdExpect_le {n L : Nat} (hn : 1 ≤ n) (hL : 1 ≤ L) (d : Nat)
    (F : (Fin d → TardosPt n L) → (Fin d → F2Vec n) → ℚ) :
    |colProdExpect n L d F| ≤ colProdExpect n L d (fun pts xs => |F pts xs|) := by
  have h1 : colProdExpect n L d F ≤ colProdExpect n L d (fun pts xs => |F pts xs|) :=
    colProdExpect_le_expect hn hL d fun pts xs => le_abs_self _
  have h2 : -colProdExpect n L d F ≤ colProdExpect n L d (fun pts xs => |F pts xs|) := by
    have hneg : -colProdExpect n L d F = colProdExpect n L d (fun pts xs => -F pts xs) := by
      simpa using (colProdExpect_smul n L d (-1) F).symm
    rw [hneg]; exact colProdExpect_le_expect hn hL d fun pts xs => neg_le_abs _
  exact abs_le.mpr ⟨by linarith, h1⟩

private theorem am_gm_rat (r u v : ℚ) (hr : 0 < r) : 2 * |u * v| ≤ r * u ^ 2 + v ^ 2 / r := by
  have hsq : 0 ≤ (r * |u| - |v|) ^ 2 / r := div_nonneg (sq_nonneg _) (le_of_lt hr)
  have heq : (r * |u| - |v|) ^ 2 / r = r * u ^ 2 + v ^ 2 / r - 2 * |u * v| := by
    rw [abs_mul]; field_simp [ne_of_gt hr]; rw [← sq_abs u, ← sq_abs v]; ring
  linarith

private theorem sq_le_mul_of_am_gm {A B C : ℚ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : ∀ r : ℚ, 0 < r → 2 * |A| ≤ r * B + C / r) : A ^ 2 ≤ B * C := by
  by_cases hA0 : A = 0
  · subst hA0; simpa using mul_nonneg hB hC
  · have hA_pos : 0 < |A| := abs_pos.mpr hA0
    by_cases hB0 : B = 0
    · subst hB0
      have hr : 0 < (C + 1) / |A| := div_pos (by linarith) hA_pos
      have hlt := h ((C + 1) / |A|) hr
      have hc : C / ((C + 1) / |A|) = (C / (C + 1)) * |A| := by
        field_simp [ne_of_gt hA_pos, show C + 1 ≠ 0 from by linarith]
      rw [mul_zero, zero_add, hc] at hlt
      have hc1 : C / (C + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      have hmul : (C / (C + 1)) * |A| ≤ 1 * |A| := mul_le_mul_of_nonneg_right hc1 (le_of_lt hA_pos)
      linarith
    · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hr : 0 < |A| / B := div_pos hA_pos hB_pos
      have hbd := h (|A| / B) hr
      have h1 : (|A| / B) * B = |A| := div_mul_cancel₀ _ (ne_of_gt hB_pos)
      have h2 : C / (|A| / B) = (B * C) / |A| := by
        field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos]
      rw [h1, h2] at hbd
      have hle : |A| ≤ (B * C) / |A| := by linarith
      rw [le_div_iff₀ hA_pos, ← sq, sq_abs] at hle
      exact hle

/-- Joint expectation over Tardos columns `(pts, xs)` followed by randomized mechanism `M xs`. -/
def colAlgExpect (n L d : Nat) {Out : Type} (M : (Fin d → F2Vec n) → FinDist Out)
    (H : (Fin d → TardosPt n L) → (Fin d → F2Vec n) → Out → ℚ) : ℚ :=
  colProdExpect n L d (fun pts xs => (M xs).expect (H pts xs))

/-- Joint Cauchy–Schwarz inequality for `colAlgExpect`: `(𝔼[F * G])^2 ≤ 𝔼[F^2] * 𝔼[G^2]`. -/
theorem colAlgExpect_cauchy_schwarz {n L : Nat} (hn : 1 ≤ n) (hL : 1 ≤ L) (d : Nat)
    {Out : Type} (M : (Fin d → F2Vec n) → FinDist Out)
    (F G : (Fin d → TardosPt n L) → (Fin d → F2Vec n) → Out → ℚ) :
    (colAlgExpect n L d M (fun pts xs y => F pts xs y * G pts xs y)) ^ 2 ≤
      colAlgExpect n L d M (fun pts xs y => F pts xs y ^ 2) *
        colAlgExpect n L d M (fun pts xs y => G pts xs y ^ 2) := by
  have hB : 0 ≤ colAlgExpect n L d M (fun pts xs y => F pts xs y ^ 2) :=
    colProdExpect_nonneg hn hL d fun pts xs =>
      ratSum_nonneg fun p hp => mul_nonneg ((M xs).nonneg p hp) (sq_nonneg _)
  have hC : 0 ≤ colAlgExpect n L d M (fun pts xs y => G pts xs y ^ 2) :=
    colProdExpect_nonneg hn hL d fun pts xs =>
      ratSum_nonneg fun p hp => mul_nonneg ((M xs).nonneg p hp) (sq_nonneg _)
  refine sq_le_mul_of_am_gm hB hC fun r hr => ?_
  have hpt : ∀ pts xs,
      2 * |(M xs).expect (fun y => F pts xs y * G pts xs y)| ≤
        r * (M xs).expect (fun y => F pts xs y ^ 2) +
          (M xs).expect (fun y => G pts xs y ^ 2) / r := fun pts xs => by
    have h0 : |(M xs).expect (fun y => F pts xs y * G pts xs y)| ≤
        (M xs).expect (fun y => |F pts xs y * G pts xs y|) := by
      dsimp only [FinDist.expect]
      refine le_trans (abs_ratSum_le _ _) (ratSum_le_ratSum fun p hp => ?_)
      rw [abs_mul, abs_of_nonneg ((M xs).nonneg p hp)]
    have h1 : 2 * (M xs).expect (fun y => |F pts xs y * G pts xs y|) ≤
        (M xs).expect (fun y => r * F pts xs y ^ 2 + G pts xs y ^ 2 / r) := by
      rw [← (M xs).expect_smul]
      exact (M xs).expect_le_expect fun p _ => am_gm_rat r _ _ hr
    have h2 : (M xs).expect (fun y => r * F pts xs y ^ 2 + G pts xs y ^ 2 / r) =
        r * (M xs).expect (fun y => F pts xs y ^ 2) +
          (M xs).expect (fun y => G pts xs y ^ 2) / r := by
      have hd : (fun y => r * F pts xs y ^ 2 + G pts xs y ^ 2 / r) =
          fun y => r * F pts xs y ^ 2 + r⁻¹ * G pts xs y ^ 2 := funext fun y => by ring
      rw [hd, (M xs).expect_add, (M xs).expect_smul, (M xs).expect_smul, div_eq_mul_inv, mul_comm _ r⁻¹]
    linarith
  have hsum : colProdExpect n L d (fun pts xs =>
        2 * |(M xs).expect (fun y => F pts xs y * G pts xs y)|) ≤
      colProdExpect n L d (fun pts xs =>
        r * (M xs).expect (fun y => F pts xs y ^ 2) +
          (M xs).expect (fun y => G pts xs y ^ 2) / r) :=
    colProdExpect_le_expect hn hL d hpt
  rw [colProdExpect_smul] at hsum
  have hrhs : colProdExpect n L d (fun pts xs =>
        r * (M xs).expect (fun y => F pts xs y ^ 2) +
          (M xs).expect (fun y => G pts xs y ^ 2) / r) =
      r * colAlgExpect n L d M (fun pts xs y => F pts xs y ^ 2) +
        colAlgExpect n L d M (fun pts xs y => G pts xs y ^ 2) / r := by
    have hd : (fun pts xs => r * (M xs).expect (fun y => F pts xs y ^ 2) +
          (M xs).expect (fun y => G pts xs y ^ 2) / r) =
        fun pts xs => r * (M xs).expect (fun y => F pts xs y ^ 2) +
          r⁻¹ * (M xs).expect (fun y => G pts xs y ^ 2) := funext fun _ => funext fun _ => by ring
    rw [hd, colProdExpect_add, colProdExpect_smul, colProdExpect_smul, div_eq_mul_inv, mul_comm _ r⁻¹]; rfl
  rw [hrhs] at hsum
  have habs := abs_colProdExpect_le hn hL d (fun pts xs => (M xs).expect (fun y => F pts xs y * G pts xs y))
  dsimp only [colAlgExpect] at hsum ⊢
  linarith

private theorem bernBitExpect_const {n L : Nat} (d : Nat) (pts : Fin d → TardosPt n L) (c : ℚ) :
    bernBitExpect n L d pts (fun _ => c) = c := by
  induction d with
  | zero => rfl
  | succ d ih =>
      dsimp only [bernBitExpect]
      rw [ih (fun j => pts j.succ)]
      ring

private theorem bernBitExpect_add (n L d : Nat) (pts : Fin d → TardosPt n L)
    (F G : (Fin d → Bool) → ℚ) :
    bernBitExpect n L d pts (fun b => F b + G b) =
      bernBitExpect n L d pts F + bernBitExpect n L d pts G := by
  induction d with
  | zero => rfl
  | succ d ih =>
      dsimp only [bernBitExpect]
      rw [ih _ (fun b' => F (consFin true b')) (fun b' => G (consFin true b')),
        ih _ (fun b' => F (consFin false b')) (fun b' => G (consFin false b'))]
      ring

private theorem bernBitExpect_smul (n L d : Nat) (pts : Fin d → TardosPt n L) (c : ℚ)
    (F : (Fin d → Bool) → ℚ) :
    bernBitExpect n L d pts (fun b => c * F b) = c * bernBitExpect n L d pts F := by
  induction d with
  | zero => rfl
  | succ d ih =>
      dsimp only [bernBitExpect]
      rw [ih _ (fun b' => F (consFin true b')), ih _ (fun b' => F (consFin false b'))]
      ring

private theorem bernBitExpect_le_expect {n L : Nat} (hn : 1 ≤ n) (d : Nat)
    (pts : Fin d → TardosPt n L) {F G : (Fin d → Bool) → ℚ}
    (h : ∀ b, F b ≤ G b) :
    bernBitExpect n L d pts F ≤ bernBitExpect n L d pts G := by
  induction d with
  | zero => exact h Fin.elim0
  | succ d ih =>
      dsimp only [bernBitExpect]
      have hp := tardosPtProb_bounds hn (pts 0)
      exact add_le_add
        (mul_le_mul_of_nonneg_left (ih _ (fun b' => h (consFin true b'))) (le_of_lt hp.1))
        (mul_le_mul_of_nonneg_left (ih _ (fun b' => h (consFin false b')))
          (sub_nonneg.mpr (le_of_lt hp.2)))

private theorem bernBitExpect_sq_le {n L : Nat} (hn : 1 ≤ n) (d : Nat)
    (pts : Fin d → TardosPt n L) (F : (Fin d → Bool) → ℚ) :
    (bernBitExpect n L d pts F) ^ 2 ≤ bernBitExpect n L d pts (fun b => F b ^ 2) := by
  have hnn : 0 ≤ bernBitExpect n L d pts (fun b => F b ^ 2) := by
    have h0 : bernBitExpect n L d pts (fun _ => 0) = 0 := bernBitExpect_const d pts 0
    rw [← h0]; exact bernBitExpect_le_expect hn d pts fun _ => sq_nonneg _
  suffices h : (bernBitExpect n L d pts F) ^ 2 ≤ bernBitExpect n L d pts (fun b => F b ^ 2) * 1 by
    simpa only [mul_one] using h
  refine sq_le_mul_of_am_gm hnn zero_le_one fun r hr => ?_
  have h1 : 2 * |bernBitExpect n L d pts F| ≤
      bernBitExpect n L d pts (fun b => 2 * |F b|) := by
    have ha : bernBitExpect n L d pts F ≤ bernBitExpect n L d pts (fun b => |F b|) :=
      bernBitExpect_le_expect hn d pts fun b => le_abs_self _
    have hb : -bernBitExpect n L d pts F ≤ bernBitExpect n L d pts (fun b => |F b|) := by
      have hneg : -bernBitExpect n L d pts F = bernBitExpect n L d pts (fun b => -F b) := by
        simpa using (bernBitExpect_smul n L d pts (-1) F).symm
      rw [hneg]; exact bernBitExpect_le_expect hn d pts fun b => neg_le_abs _
    rw [bernBitExpect_smul]; linarith [abs_le.mpr ⟨by linarith, ha⟩]
  have h2 : bernBitExpect n L d pts (fun b => 2 * |F b|) ≤
      bernBitExpect n L d pts (fun b => r * F b ^ 2 + 1 / r) :=
    bernBitExpect_le_expect hn d pts fun b => by
      simpa [mul_one, one_pow] using am_gm_rat r (F b) 1 hr
  have h3 : bernBitExpect n L d pts (fun b => r * F b ^ 2 + 1 / r) =
      r * bernBitExpect n L d pts (fun b => F b ^ 2) + 1 / r := by
    rw [bernBitExpect_add, bernBitExpect_smul, bernBitExpect_const]
  linarith

private theorem ratSum_allF2Vecs_replaceSwap :
    ∀ (n : Nat) (p : ℚ) (i : Fin n) (F : F2Vec n → Bool → ℚ),
      ratSum (allF2Vecs n) (fun x => bernWeight p x * (p * F x true + (1 - p) * F x false)) =
        ratSum (allF2Vecs n) (fun x => bernWeight p x *
          (p * F (replaceBit i x true) (x i) + (1 - p) * F (replaceBit i x false) (x i)))
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, p, i, F => by
      cases i using Fin.cases with
      | zero =>
          rw [ratSum_allF2Vecs_succ, ratSum_allF2Vecs_succ]
          have hbit : ∀ b : Bool, (fun x' : F2Vec n => replaceBit 0 (Fin.cases b x') true) =
              fun x' => Fin.cases true x' := fun b => by
            funext x'; funext k; cases k using Fin.cases <;> simp [replaceBit]
          have hbitF : ∀ b : Bool, (fun x' : F2Vec n => replaceBit 0 (Fin.cases b x') false) =
              fun x' => Fin.cases false x' := fun b => by
            funext x'; funext k; cases k using Fin.cases <;> simp [replaceBit]
          have hL : ratSum (allF2Vecs n) (fun x' => bernWeight p (Fin.cases false x') *
                (p * F (Fin.cases false x') true + (1 - p) * F (Fin.cases false x') false)) +
              ratSum (allF2Vecs n) (fun x' => bernWeight p (Fin.cases true x') *
                (p * F (Fin.cases true x') true + (1 - p) * F (Fin.cases true x') false)) =
              ratSum (allF2Vecs n) (fun x' => bernWeight p x' *
                ((1 - p) * (p * F (Fin.cases false x') true + (1 - p) * F (Fin.cases false x') false) +
                 p * (p * F (Fin.cases true x') true + (1 - p) * F (Fin.cases true x') false))) := by
            rw [← ratSum_add]; exact ratSum_congr fun x' _ => by
              rw [bernWeight_cases p false x', bernWeight_cases p true x']
              simp only [Bool.false_eq_true, ↓reduceIte]; ring
          have hR : ratSum (allF2Vecs n) (fun x' => bernWeight p (Fin.cases false x') *
                (p * F (replaceBit 0 (Fin.cases false x') true) false +
                 (1 - p) * F (replaceBit 0 (Fin.cases false x') false) false)) +
              ratSum (allF2Vecs n) (fun x' => bernWeight p (Fin.cases true x') *
                (p * F (replaceBit 0 (Fin.cases true x') true) true +
                 (1 - p) * F (replaceBit 0 (Fin.cases true x') false) true)) =
              ratSum (allF2Vecs n) (fun x' => bernWeight p x' *
                ((1 - p) * (p * F (Fin.cases true x') false + (1 - p) * F (Fin.cases false x') false) +
                 p * (p * F (Fin.cases true x') true + (1 - p) * F (Fin.cases false x') true))) := by
            rw [← ratSum_add]; exact ratSum_congr fun x' _ => by
              rw [bernWeight_cases p false x', bernWeight_cases p true x',
                congrFun (hbit false) x', congrFun (hbitF false) x',
                congrFun (hbit true) x', congrFun (hbitF true) x']
              simp only [Bool.false_eq_true, ↓reduceIte]; ring
          simpa only [Fin.cases_zero] using hL.trans (by
            rw [hR]; exact ratSum_congr fun x' _ => by ring)
      | succ j =>
          rw [ratSum_allF2Vecs_succ, ratSum_allF2Vecs_succ]
          have hs : ∀ b : Bool,
              ratSum (allF2Vecs n) (fun x' => bernWeight p (Fin.cases b x') *
                (p * F (Fin.cases b x') true + (1 - p) * F (Fin.cases b x') false)) =
              ratSum (allF2Vecs n) (fun x' => bernWeight p (Fin.cases b x') *
                (p * F (replaceBit j.succ (Fin.cases b x') true) (x' j) +
                 (1 - p) * F (replaceBit j.succ (Fin.cases b x') false) (x' j))) := fun b => by
            have hrep : ∀ c : Bool, ∀ x' : F2Vec n,
                replaceBit j.succ (Fin.cases b x') c = Fin.cases b (replaceBit j x' c) := fun c x' => by
              funext k; cases k using Fin.cases with
              | zero => simp [replaceBit, (Fin.succ_ne_zero j).symm]
              | succ _ => simp [replaceBit]
            have h1 : ratSum (allF2Vecs n) (fun x' => bernWeight p (Fin.cases b x') *
                  (p * F (Fin.cases b x') true + (1 - p) * F (Fin.cases b x') false)) =
                (if b then p else 1 - p) * ratSum (allF2Vecs n) (fun x' => bernWeight p x' *
                  (p * F (Fin.cases b x') true + (1 - p) * F (Fin.cases b x') false)) := by
              rw [ratSum_mul_left]; exact ratSum_congr fun x' _ => by rw [bernWeight_cases]; ring
            have h2 : ratSum (allF2Vecs n) (fun x' => bernWeight p (Fin.cases b x') *
                  (p * F (replaceBit j.succ (Fin.cases b x') true) (x' j) +
                   (1 - p) * F (replaceBit j.succ (Fin.cases b x') false) (x' j))) =
                (if b then p else 1 - p) * ratSum (allF2Vecs n) (fun x' => bernWeight p x' *
                  (p * F (Fin.cases b (replaceBit j x' true)) (x' j) +
                   (1 - p) * F (Fin.cases b (replaceBit j x' false)) (x' j))) := by
              rw [ratSum_mul_left]; exact ratSum_congr fun x' _ => by
                rw [bernWeight_cases, hrep true x', hrep false x']; ring
            rw [h1, h2, ratSum_allF2Vecs_replaceSwap n p j (fun x' c => F (Fin.cases b x') c)]
          simp only [Fin.cases_succ]
          rw [hs false, hs true]

/-- Single-user row exchange invariance: swapping user `i`'s actual bits `(fun j => xs j i)` with
fresh independent Bernoulli bits `b'` leaves the joint `(colProdExpect, bernBitExpect)` invariant. -/
theorem colProdExpect_swap_row (n L : Nat) :
    ∀ (d : Nat) (i : Fin n)
      (H : (Fin d → TardosPt n L) → (Fin d → F2Vec n) → (Fin d → Bool) → ℚ),
      colProdExpect n L d (fun pts xs => bernBitExpect n L d pts (fun b' => H pts xs b')) =
      colProdExpect n L d (fun pts xs =>
        bernBitExpect n L d pts (fun b' => H pts (replaceRow xs i b') (fun j => xs j i)))
  | 0, _, H => by
      dsimp only [colProdExpect, bernBitExpect]
      congr 1 <;> funext j <;> exact Fin.elim0 j
  | d + 1, i, H => by
      dsimp only [colProdExpect]
      refine ratSum_congr fun pt _ => congrArg (tardosPtWeight n L pt * ·) ?_
      have hih : ∀ (x : F2Vec n) (b : Bool),
          colProdExpect n L d (fun pts' xs' =>
            bernBitExpect n L d pts' (fun b'' =>
              H (consFin pt pts') (consFin x xs') (consFin b b''))) =
          colProdExpect n L d (fun pts' xs' =>
            bernBitExpect n L d pts' (fun b'' =>
              H (consFin pt pts') (consFin x (replaceRow xs' i b''))
                (consFin b (fun j => xs' j i)))) := fun x b => by
        have hstep := colProdExpect_swap_row n L d i
          (fun pts' xs' b'' => H (consFin pt pts') (consFin x xs') (consFin b b''))
        refine hstep.trans (colProdExpect_congr n L d fun pts' xs' => ?_)
        rfl
      have hL : ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x *
            colProdExpect n L d (fun pts' xs' =>
              bernBitExpect n L (d + 1) (consFin pt pts') (fun b' =>
                H (consFin pt pts') (consFin x xs') b'))) =
          ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x *
            (tardosPtProb n L pt *
              colProdExpect n L d (fun pts' xs' => bernBitExpect n L d pts' (fun b'' =>
                H (consFin pt pts') (consFin x (replaceRow xs' i b''))
                  (consFin true (fun j => xs' j i)))) +
             (1 - tardosPtProb n L pt) *
              colProdExpect n L d (fun pts' xs' => bernBitExpect n L d pts' (fun b'' =>
                H (consFin pt pts') (consFin x (replaceRow xs' i b''))
                  (consFin false (fun j => xs' j i)))))) := by
        refine ratSum_congr fun x _ => congrArg (bernWeight _ x * ·) ?_
        have hb : colProdExpect n L d (fun pts' xs' =>
              bernBitExpect n L (d + 1) (consFin pt pts') (fun b' =>
                H (consFin pt pts') (consFin x xs') b')) =
            tardosPtProb n L pt * colProdExpect n L d (fun pts' xs' =>
              bernBitExpect n L d pts' (fun b'' =>
                H (consFin pt pts') (consFin x xs') (consFin true b''))) +
            (1 - tardosPtProb n L pt) * colProdExpect n L d (fun pts' xs' =>
              bernBitExpect n L d pts' (fun b'' =>
                H (consFin pt pts') (consFin x xs') (consFin false b''))) := by
          have hex : ∀ pts' xs',
              bernBitExpect n L (d + 1) (consFin pt pts')
                (fun b' => H (consFin pt pts') (consFin x xs') b') =
              tardosPtProb n L pt * bernBitExpect n L d pts' (fun b'' =>
                H (consFin pt pts') (consFin x xs') (consFin true b'')) +
              (1 - tardosPtProb n L pt) * bernBitExpect n L d pts' (fun b'' =>
                H (consFin pt pts') (consFin x xs') (consFin false b'')) := fun pts' xs' => by
            dsimp only [bernBitExpect, consFin_zero]; rfl
          rw [colProdExpect_congr n L d hex, colProdExpect_add,
            colProdExpect_smul, colProdExpect_smul]
        rw [hb, hih x true, hih x false]
      let K : F2Vec n → Bool → ℚ := fun x b =>
        colProdExpect n L d (fun pts' xs' => bernBitExpect n L d pts' (fun b'' =>
          H (consFin pt pts') (consFin x (replaceRow xs' i b''))
            (consFin b (fun j => xs' j i))))
      have hswap := ratSum_allF2Vecs_replaceSwap n (tardosPtProb n L pt) i K
      rw [hL, hswap]
      refine ratSum_congr fun x _ => congrArg (bernWeight _ x * ·) ?_
      dsimp only [K]
      have hsplit : ∀ (b : Bool),
          (fun pts' xs' => bernBitExpect n L d pts' (fun b'' =>
            H (consFin pt pts') (consFin (replaceBit i x b) (replaceRow xs' i b''))
              (consFin (x i) (fun j => xs' j i)))) =
          fun pts' xs' => bernBitExpect n L d pts' (fun b'' =>
            H (consFin pt pts') (replaceRow (consFin x xs') i (consFin b b''))
              (fun j => consFin x xs' j i)) := fun b => by
        funext pts' xs'; congr 1; funext b''
        have hr : replaceRow (consFin x xs') i (consFin b b'') =
            consFin (replaceBit i x b) (replaceRow xs' i b'') := by
          funext j; cases j using Fin.cases <;> rfl
        have hxi : (fun j : Fin (d + 1) => consFin x xs' j i) =
            consFin (x i) (fun j => xs' j i) := by
          funext j; cases j using Fin.cases <;> rfl
        rw [hr, hxi]
      rw [hsplit true, hsplit false, ← colProdExpect_smul, ← colProdExpect_smul, ← colProdExpect_add]
      refine colProdExpect_congr n L d fun pts' xs' => ?_
      dsimp only [bernBitExpect, consFin_zero]; rfl

private theorem colProdExpect_ratSum_comm {α : Type} (n L : Nat) :
    ∀ (d : Nat) (l : List α)
      (F : α → (Fin d → TardosPt n L) → (Fin d → F2Vec n) → ℚ),
      colProdExpect n L d (fun pts xs => ratSum l (fun a => F a pts xs)) =
        ratSum l (fun a => colProdExpect n L d (F a)) :=
  fun d l F => colProdExpect_ratSum n L d l F

/-- Marginal single-column pull-out: replacing coordinate `j` in `colProdExpect` with an
independent draw from `(tardosGridDist n L × Bern(p)^n)` leaves the expectation unchanged. -/
theorem colProdExpect_pull_col {n L : Nat} (hn : 1 ≤ n) (hL : 1 ≤ L) :
    ∀ (d : Nat) (j : Fin d) (F : (Fin d → TardosPt n L) → (Fin d → F2Vec n) → ℚ),
      colProdExpect n L d F =
        colProdExpect n L d (fun pts xs =>
          ratSum (tardosPts n L) fun pt => tardosPtWeight n L pt *
            ratSum (allF2Vecs n) fun x => bernWeight (tardosPtProb n L pt) x *
              F (replaceCol j pts pt) (replaceCol j xs x))
  | 0, j, _ => Fin.elim0 j
  | d + 1, j, F => by
      cases j using Fin.cases with
      | zero =>
          dsimp only [colProdExpect]
          have hrep : ∀ (pt : TardosPt n L) (pts' : Fin d → TardosPt n L) (pt₀ : TardosPt n L),
              replaceCol (0 : Fin (d + 1)) (consFin pt pts') pt₀ = consFin pt₀ pts' := fun _ _ _ => by
            funext j'; cases j' using Fin.cases <;> simp [replaceCol]
          have hrepX : ∀ (x : F2Vec n) (xs' : Fin d → F2Vec n) (x₀ : F2Vec n),
              replaceCol (0 : Fin (d + 1)) (consFin x xs') x₀ = consFin x₀ xs' := fun _ _ _ => by
            funext j'; cases j' using Fin.cases <;> simp [replaceCol]
          have hrhs : colProdExpect n L (d + 1) (fun pts xs =>
                ratSum (tardosPts n L) fun pt₀ => tardosPtWeight n L pt₀ *
                  ratSum (allF2Vecs n) fun x₀ => bernWeight (tardosPtProb n L pt₀) x₀ *
                    F (replaceCol 0 pts pt₀) (replaceCol 0 xs x₀)) =
              ratSum (tardosPts n L) fun pt₀ => tardosPtWeight n L pt₀ *
                ratSum (allF2Vecs n) fun x₀ => bernWeight (tardosPtProb n L pt₀) x₀ *
                  colProdExpect n L d (fun pts' xs' => F (consFin pt₀ pts') (consFin x₀ xs')) := by
            dsimp only [colProdExpect]
            have hpt0 : ∀ pt x,
                colProdExpect n L d (fun pts' xs' =>
                  ratSum (tardosPts n L) fun pt₀ => tardosPtWeight n L pt₀ *
                    ratSum (allF2Vecs n) fun x₀ => bernWeight (tardosPtProb n L pt₀) x₀ *
                      F (replaceCol 0 (consFin pt pts') pt₀) (replaceCol 0 (consFin x xs') x₀)) =
                ratSum (tardosPts n L) fun pt₀ => tardosPtWeight n L pt₀ *
                  ratSum (allF2Vecs n) fun x₀ => bernWeight (tardosPtProb n L pt₀) x₀ *
                    colProdExpect n L d (fun pts' xs' => F (consFin pt₀ pts') (consFin x₀ xs')) :=
              fun pt x => by
                rw [colProdExpect_ratSum]
                refine ratSum_congr fun pt₀ _ => ?_
                rw [colProdExpect_smul, colProdExpect_ratSum]
                refine congrArg (tardosPtWeight n L pt₀ * ·) (ratSum_congr fun x₀ _ => ?_)
                rw [colProdExpect_smul]
                refine congrArg (bernWeight (tardosPtProb n L pt₀) x₀ * ·)
                  (colProdExpect_congr n L d fun pts' xs' => ?_)
                rw [hrep pt pts' pt₀, hrepX x xs' x₀]
            rw [ratSum_congr fun pt _ => congrArg _ (ratSum_congr fun x _ => congrArg _ (hpt0 pt x))]
            exact ratSum_tardosBern_const hn hL _
          exact hrhs.symm
      | succ j' =>
          dsimp only [colProdExpect]
          refine ratSum_congr fun pt _ => congrArg _ (ratSum_congr fun x _ => congrArg _ ?_)
          have hih := colProdExpect_pull_col hn hL d j'
            (fun pts' xs' => F (consFin pt pts') (consFin x xs'))
          refine hih.trans (colProdExpect_congr n L d fun pts' xs' => ?_)
          refine ratSum_congr fun pt₀ _ => congrArg _ (ratSum_congr fun x₀ _ => congrArg _ ?_)
          have hr1 : consFin pt (replaceCol j' pts' pt₀) = replaceCol j'.succ (consFin pt pts') pt₀ := by
            funext k; cases k using Fin.cases with
            | zero => simp [replaceCol, (Fin.succ_ne_zero j').symm]
            | succ _ => simp [replaceCol]
          have hr2 : consFin x (replaceCol j' xs' x₀) = replaceCol j'.succ (consFin x xs') x₀ := by
            funext k; cases k using Fin.cases with
            | zero => simp [replaceCol, (Fin.succ_ne_zero j').symm]
            | succ _ => simp [replaceCol]
          rw [hr1, hr2]

/-- Single-coordinate marginal reduction in `colProdExpect`. -/
theorem colProdExpect_coord {n L : Nat} (hn : 1 ≤ n) (hL : 1 ≤ L) :
    ∀ (d : Nat) (j : Fin d) (g : TardosPt n L → F2Vec n → ℚ),
      colProdExpect n L d (fun pts xs => g (pts j) (xs j)) =
        ratSum (tardosPts n L) (fun pt => tardosPtWeight n L pt *
          ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x * g pt x))
  | 0, j, _ => Fin.elim0 j
  | d + 1, j, g => by
      cases j using Fin.cases with
      | zero =>
          dsimp only [colProdExpect, consFin_zero]
          refine ratSum_congr fun pt _ => congrArg _ (ratSum_congr fun x _ => congrArg _ ?_)
          exact colProdExpect_const hn hL d (g pt x)
      | succ j' =>
          dsimp only [colProdExpect, consFin_succ]
          rw [ratSum_congr fun pt _ => congrArg _ (ratSum_congr fun x _ => congrArg _
            (colProdExpect_coord hn hL d j' g))]
          exact ratSum_tardosBern_const hn hL _

private theorem bernCol_bitCentered_abs_expect (n : Nat) {p : ℚ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (i : Fin n) :
    ratSum (allF2Vecs n) (fun x => bernWeight p x * |bitCentered p (x i)|) = 2 * p * (1 - p) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      rw [ratSum_allF2Vecs_succ]
      cases i using Fin.cases with
      | zero =>
          have hb : ∀ b : Bool,
              ratSum (allF2Vecs n) (fun x => bernWeight p x * |bitCentered p b|) = |bitCentered p b| :=
            fun b => by rw [← ratSum_mul_right, bernWeight_sum_eq_one, one_mul]
          have h1p : |bitCentered p true| = 1 - p := by
            simp only [bitCentered, ↓reduceIte]; exact abs_of_nonneg (sub_nonneg.mpr hp₁)
          have h0p : |bitCentered p false| = p := by
            simp only [bitCentered, Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg]
            exact abs_of_nonneg hp₀
          have hf : ratSum (allF2Vecs n) (fun x => bernWeight p (Fin.cases false x) *
                |bitCentered p false|) = (1 - p) * p := by
            calc ratSum (allF2Vecs n) (fun x => bernWeight p (Fin.cases false x) * |bitCentered p false|)
                = ratSum (allF2Vecs n) (fun x => (1 - p) * (bernWeight p x * |bitCentered p false|)) :=
                  ratSum_congr fun x _ => by
                    rw [bernWeight_cases]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
              _ = (1 - p) * ratSum (allF2Vecs n) (fun x => bernWeight p x * |bitCentered p false|) :=
                  (ratSum_mul_left _ _ _).symm
              _ = (1 - p) * p := by rw [hb, h0p]
          have ht : ratSum (allF2Vecs n) (fun x => bernWeight p (Fin.cases true x) *
                |bitCentered p true|) = p * (1 - p) := by
            calc ratSum (allF2Vecs n) (fun x => bernWeight p (Fin.cases true x) * |bitCentered p true|)
                = ratSum (allF2Vecs n) (fun x => p * (bernWeight p x * |bitCentered p true|)) :=
                  ratSum_congr fun x _ => by
                    rw [bernWeight_cases]; simp only [↓reduceIte]; ring
              _ = p * ratSum (allF2Vecs n) (fun x => bernWeight p x * |bitCentered p true|) :=
                  (ratSum_mul_left _ _ _).symm
              _ = p * (1 - p) := by rw [hb, h1p]
          dsimp only [Fin.cases_zero]; rw [hf, ht]; ring
      | succ j =>
          dsimp only [Fin.cases_succ]
          have hstep : ∀ b : Bool,
              ratSum (allF2Vecs n) (fun x => bernWeight p (Fin.cases b x) * |bitCentered p (x j)|) =
              (if b then p else 1 - p) * (2 * p * (1 - p)) := fun b => by
            calc ratSum (allF2Vecs n) (fun x => bernWeight p (Fin.cases b x) * |bitCentered p (x j)|)
                = (if b then p else 1 - p) *
                    ratSum (allF2Vecs n) (fun x => bernWeight p x * |bitCentered p (x j)|) := by
                  rw [ratSum_mul_left]; exact ratSum_congr fun x _ => by rw [bernWeight_cases]; ring
              _ = (if b then p else 1 - p) * (2 * p * (1 - p)) := by rw [ih j]
          rw [hstep false, hstep true]; simp only [Bool.false_eq_true, ↓reduceIte]; ring

private theorem tardosBitScore_abs_expect_eq {n L : Nat} (hn : 1 ≤ n) (hL : 1 ≤ L)
    (pt : TardosPt n L) (i : Fin n) :
    tardosPtWeight n L pt *
      ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x * |tardosBitScore n L pt (x i)|) =
      2 * tardosPtStep n L pt := by
  have hp := tardosPtProb_bounds hn pt
  have h1p : 0 < 1 - tardosPtProb n L pt := sub_pos.mpr hp.2
  have htm := (tardosTotalMass_bounds hL).1
  have htm_ne : tardosTotalMass L ≠ 0 := by linarith
  have hq_pos : 0 < tardosPtMass n L pt := by cases pt <;> dsimp [tardosPtMass] <;> positivity
  have hh_nn : 0 ≤ tardosPtStep n L pt := by cases pt <;> dsimp [tardosPtStep] <;> positivity
  have hscale_nn : 0 ≤ tardosTotalMass L * (tardosPtStep n L pt /
      (tardosPtMass n L pt * tardosPtProb n L pt * (1 - tardosPtProb n L pt))) := by
    refine mul_nonneg (by linarith) (div_nonneg hh_nn (mul_nonneg (mul_nonneg (le_of_lt hq_pos)
      (le_of_lt hp.1)) (le_of_lt h1p)))
  have hexp : ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x *
        |tardosBitScore n L pt (x i)|) =
      (tardosTotalMass L * (tardosPtStep n L pt /
        (tardosPtMass n L pt * tardosPtProb n L pt * (1 - tardosPtProb n L pt)))) *
        (2 * tardosPtProb n L pt * (1 - tardosPtProb n L pt)) := by
    have hpt : ∀ x : F2Vec n, bernWeight (tardosPtProb n L pt) x * |tardosBitScore n L pt (x i)| =
        (tardosTotalMass L * (tardosPtStep n L pt /
          (tardosPtMass n L pt * tardosPtProb n L pt * (1 - tardosPtProb n L pt)))) *
          (bernWeight (tardosPtProb n L pt) x * |bitCentered (tardosPtProb n L pt) (x i)|) := fun x => by
      dsimp only [tardosBitScore]; rw [abs_mul, abs_of_nonneg hscale_nn]; ring
    rw [ratSum_congr fun x _ => hpt x, ← ratSum_mul_left,
      bernCol_bitCentered_abs_expect n (le_of_lt hp.1) (le_of_lt hp.2) i]
  rw [hexp]
  dsimp only [tardosPtWeight]
  field_simp [htm_ne, ne_of_gt hq_pos, ne_of_gt hp.1, ne_of_gt h1p]

private theorem tardosPtStep_sum_le_one {n L : Nat} (hn : 1 ≤ n) :
    ratSum (tardosPts n L) (tardosPtStep n L) ≤ 1 := by
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [tardosPts]; rw [ratSum_append, ratSum_map, ratSum_flatMap]
  have hc : ratSum (List.finRange (4096 * n)) (fun j => tardosPtStep n L (.center j)) = 1 / 2 := by
    have h0 : (fun j : Fin (4096 * n) => tardosPtStep n L (.center j)) =
        fun _ => 1 / (8192 * (n : ℚ)) := rfl
    rw [h0, ratSum_const, List.length_finRange]; push_cast; field_simp [hn_ne]; ring
  have ht_m : ∀ m : Fin L,
      ratSum ((List.finRange (4096 * n)).map (TardosPt.tail false m) ++
        (List.finRange (4096 * n)).map (TardosPt.tail true m)) (tardosPtStep n L) =
      (3 / 2 : ℚ) / (4 ^ (m.val + 1) : ℚ) := fun m => by
    rw [ratSum_append, ratSum_map, ratSum_map]
    have h1 : ∀ side, ratSum (List.finRange (4096 * n)) (fun j => tardosPtStep n L (.tail side m j)) =
        (3 / 4 : ℚ) / (4 ^ (m.val + 1) : ℚ) := fun side => by
      have h0 : (fun j : Fin (4096 * n) => tardosPtStep n L (.tail side m j)) =
          fun _ => 3 / ((4096 * (n : ℚ)) * 4 ^ (m.val + 2)) := rfl
      rw [h0, ratSum_const, List.length_finRange]; push_cast
      rw [pow_succ (4 : ℚ)]
      have h4ne : (4 : ℚ) ^ (m.val + 1) ≠ 0 := by positivity
      field_simp [hn_ne, h4ne]
    rw [h1 false, h1 true]; ring
  have hgeo : ∀ K : Nat, ratSum (List.finRange K)
      (fun m : Fin K => (3 / 2 : ℚ) / (4 ^ (m.val + 1) : ℚ)) ≤ 1 / 2 := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
        rw [ratSum_finRange_succ]
        have hs : ratSum (List.finRange K)
              (fun m : Fin K => (3 / 2 : ℚ) / (4 ^ (m.succ.val + 1) : ℚ)) =
            (1 / 4 : ℚ) * ratSum (List.finRange K)
              (fun m : Fin K => (3 / 2 : ℚ) / (4 ^ (m.val + 1) : ℚ)) := by
          rw [ratSum_mul_left]; exact ratSum_congr fun m _ => by
            rw [Fin.val_succ, show m.val + 1 + 1 = (m.val + 1) + 1 from rfl, pow_succ (4 : ℚ)]; ring
        rw [Fin.val_zero, hs]; norm_num at *; linarith
  rw [hc, ratSum_congr fun m _ => ht_m m]; linarith [hgeo L]

/-- Every coordinate's `L¹` Tardos bit-score norm has expectation at most `2`. -/
theorem colProdExpect_bitScore_abs_le {n L : Nat} (hn : 1 ≤ n) (hL : 1 ≤ L) (d : Nat)
    (j : Fin d) (i : Fin n) :
    colProdExpect n L d (fun pts xs => |tardosBitScore n L (pts j) (xs j i)|) ≤ 2 := by
  rw [colProdExpect_coord hn hL d j (fun pt x => |tardosBitScore n L pt (x i)|)]
  rw [ratSum_congr fun pt _ => tardosBitScore_abs_expect_eq hn hL pt i, ← ratSum_mul_left]
  linarith [tardosPtStep_sum_le_one hn (L := L)]

private theorem tardosBitScore_bit_mean_zero (n L : Nat) (hn : 1 ≤ n) (pt : TardosPt n L) :
    tardosPtProb n L pt * tardosBitScore n L pt true +
      (1 - tardosPtProb n L pt) * tardosBitScore n L pt false = 0 := by
  have hp := tardosPtProb_bounds hn pt
  dsimp only [tardosBitScore, bitCentered]; simp only [↓reduceIte, Bool.false_eq_true]; ring

private theorem tardosBitScore_bit_sq_eq (n L : Nat) (pt : TardosPt n L) (i : Fin n) :
    tardosPtProb n L pt * tardosBitScore n L pt true ^ 2 +
      (1 - tardosPtProb n L pt) * tardosBitScore n L pt false ^ 2 =
    ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x * tardosBitScore n L pt (x i) ^ 2) := by
  have h1 : ∀ (k : Nat) (p : ℚ) (g : Bool → ℚ) (i : Fin k),
      ratSum (allF2Vecs k) (fun x => bernWeight p x * g (x i)) = p * g true + (1 - p) * g false := by
    intro k; induction k with
    | zero => intro p g i; exact Fin.elim0 i
    | succ k ih =>
        intro p g i; rw [ratSum_allF2Vecs_succ]
        cases i using Fin.cases with
        | zero =>
            have hb : ∀ b : Bool, ratSum (allF2Vecs k) (fun x => bernWeight p (Fin.cases b x) * g b) =
                (if b then p else 1 - p) * g b := fun b => by
              calc ratSum (allF2Vecs k) (fun x => bernWeight p (Fin.cases b x) * g b)
                  = ratSum (allF2Vecs k) (fun x => bernWeight p x * ((if b then p else 1 - p) * g b)) :=
                    ratSum_congr fun x _ => by rw [bernWeight_cases]; ring
                _ = ((if b then p else 1 - p) * g b) * ratSum (allF2Vecs k) (bernWeight p) := by
                    rw [ratSum_mul_left]; exact ratSum_congr fun x _ => by ring
                _ = (if b then p else 1 - p) * g b := by rw [bernWeight_sum_eq_one, mul_one]
            dsimp only [Fin.cases_zero]; rw [hb false, hb true]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
        | succ j =>
            dsimp only [Fin.cases_succ]
            have hb : ∀ b : Bool,
                ratSum (allF2Vecs k) (fun x => bernWeight p (Fin.cases b x) * g (x j)) =
                  (if b then p else 1 - p) * (p * g true + (1 - p) * g false) := fun b => by
              calc ratSum (allF2Vecs k) (fun x => bernWeight p (Fin.cases b x) * g (x j))
                  = (if b then p else 1 - p) * ratSum (allF2Vecs k) (fun x => bernWeight p x * g (x j)) := by
                    rw [ratSum_mul_left]; exact ratSum_congr fun x _ => by rw [bernWeight_cases]; ring
                _ = (if b then p else 1 - p) * (p * g true + (1 - p) * g false) := by rw [ih p g j]
            rw [hb false, hb true]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  exact (h1 n (tardosPtProb n L pt) (fun b => tardosBitScore n L pt b ^ 2) i).symm

private theorem bernBitExpect_scoreSum_sq_le {n L : Nat} (hn : 1 ≤ n) :
    ∀ (d : Nat) (pts : Fin d → TardosPt n L) (y : Fin d → ℚ),
      (∀ j, 0 ≤ y j ∧ y j ≤ 1) →
      bernBitExpect n L d pts (fun b' =>
        (ratSum (List.finRange d) fun j => tardosBitScore n L (pts j) (b' j) * y j) ^ 2) ≤
      ratSum (List.finRange d) (fun j =>
        tardosPtProb n L (pts j) * tardosBitScore n L (pts j) true ^ 2 +
          (1 - tardosPtProb n L (pts j)) * tardosBitScore n L (pts j) false ^ 2)
  | 0, _, _, _ => by simp [bernBitExpect]
  | d + 1, pts, y, hy => by
      have hp := tardosPtProb_bounds hn (pts 0)
      have hy0_sq : y 0 ^ 2 ≤ 1 := by
        have h := hy 0; nlinarith [h.1, h.2]
      have hsub : ∀ b : Bool, ∀ b' : Fin d → Bool,
          ratSum (List.finRange (d + 1))
            (fun j => tardosBitScore n L (pts j) (consFin b b' j) * y j) =
          tardosBitScore n L (pts 0) b * y 0 +
            ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j.succ) (b' j) * y j.succ) :=
        fun b b' => by rw [ratSum_finRange_succ]; rfl
      have hexp : ∀ b : Bool,
          bernBitExpect n L d (fun j => pts j.succ) (fun b' =>
            (ratSum (List.finRange (d + 1))
              (fun j => tardosBitScore n L (pts j) (consFin b b' j) * y j)) ^ 2) =
          (tardosBitScore n L (pts 0) b * y 0) ^ 2 +
            2 * (tardosBitScore n L (pts 0) b * y 0) *
              bernBitExpect n L d (fun j => pts j.succ) (fun b' =>
                ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j.succ) (b' j) * y j.succ)) +
            bernBitExpect n L d (fun j => pts j.succ) (fun b' =>
              (ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j.succ) (b' j) * y j.succ)) ^ 2) :=
        fun b => by
          have hpt : ∀ b',
              (ratSum (List.finRange (d + 1))
                (fun j => tardosBitScore n L (pts j) (consFin b b' j) * y j)) ^ 2 =
              (tardosBitScore n L (pts 0) b * y 0) ^ 2 +
                2 * (tardosBitScore n L (pts 0) b * y 0) *
                  ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j.succ) (b' j) * y j.succ) +
                (ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j.succ) (b' j) * y j.succ)) ^ 2 :=
            fun b' => by rw [hsub b b']; ring
          have h1 : ∀ f g h : (Fin d → Bool) → ℚ,
              bernBitExpect n L d (fun j => pts j.succ) (fun x => f x + g x + h x) =
              bernBitExpect n L d (fun j => pts j.succ) f +
              bernBitExpect n L d (fun j => pts j.succ) g +
              bernBitExpect n L d (fun j => pts j.succ) h := fun f g h => by
            rw [bernBitExpect_add, bernBitExpect_add]
          rw [show (fun b' => (ratSum (List.finRange (d + 1)) _) ^ 2) = _ from funext hpt,
            h1, bernBitExpect_const, bernBitExpect_smul]
      dsimp only [bernBitExpect]
      rw [hexp true, hexp false]
      have hcross : tardosPtProb n L (pts 0) * (2 * (tardosBitScore n L (pts 0) true * y 0) *
            bernBitExpect n L d (fun j => pts j.succ) (fun b' =>
              ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j.succ) (b' j) * y j.succ))) +
          (1 - tardosPtProb n L (pts 0)) * (2 * (tardosBitScore n L (pts 0) false * y 0) *
            bernBitExpect n L d (fun j => pts j.succ) (fun b' =>
              ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j.succ) (b' j) * y j.succ))) = 0 := by
        have hz := tardosBitScore_bit_mean_zero n L hn (pts 0)
        calc _ = 2 * y 0 * bernBitExpect n L d (fun j => pts j.succ) (fun b' =>
                ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j.succ) (b' j) * y j.succ)) *
              (tardosPtProb n L (pts 0) * tardosBitScore n L (pts 0) true +
                (1 - tardosPtProb n L (pts 0)) * tardosBitScore n L (pts 0) false) := by ring
          _ = 0 := by rw [hz, mul_zero]
      have h0_bd : tardosPtProb n L (pts 0) * (tardosBitScore n L (pts 0) true * y 0) ^ 2 +
            (1 - tardosPtProb n L (pts 0)) * (tardosBitScore n L (pts 0) false * y 0) ^ 2 ≤
          tardosPtProb n L (pts 0) * tardosBitScore n L (pts 0) true ^ 2 +
            (1 - tardosPtProb n L (pts 0)) * tardosBitScore n L (pts 0) false ^ 2 := by
        have hnn : 0 ≤ tardosPtProb n L (pts 0) * tardosBitScore n L (pts 0) true ^ 2 +
            (1 - tardosPtProb n L (pts 0)) * tardosBitScore n L (pts 0) false ^ 2 :=
          add_nonneg (mul_nonneg (le_of_lt hp.1) (sq_nonneg _))
            (mul_nonneg (sub_nonneg.mpr (le_of_lt hp.2)) (sq_nonneg _))
        calc _ = y 0 ^ 2 * (tardosPtProb n L (pts 0) * tardosBitScore n L (pts 0) true ^ 2 +
              (1 - tardosPtProb n L (pts 0)) * tardosBitScore n L (pts 0) false ^ 2) := by ring
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hy0_sq hnn
          _ = _ := one_mul _
      have hih := bernBitExpect_scoreSum_sq_le hn d (fun j => pts j.succ) (fun j => y j.succ)
        (fun j => hy j.succ)
      rw [ratSum_finRange_succ]
      have hsum_tail : tardosPtProb n L (pts 0) * bernBitExpect n L d (fun j => pts j.succ) (fun b' =>
              (ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j.succ) (b' j) * y j.succ)) ^ 2) +
            (1 - tardosPtProb n L (pts 0)) * bernBitExpect n L d (fun j => pts j.succ) (fun b' =>
              (ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j.succ) (b' j) * y j.succ)) ^ 2) =
          bernBitExpect n L d (fun j => pts j.succ) (fun b' =>
            (ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j.succ) (b' j) * y j.succ)) ^ 2) := by
        ring
      have hcomb : ∀ u₁ v₁ u₂ v₂ w : ℚ,
          tardosPtProb n L (pts 0) * (u₁ + v₁ + w) + (1 - tardosPtProb n L (pts 0)) * (u₂ + v₂ + w) =
          (tardosPtProb n L (pts 0) * u₁ + (1 - tardosPtProb n L (pts 0)) * u₂) +
            (tardosPtProb n L (pts 0) * v₁ + (1 - tardosPtProb n L (pts 0)) * v₂) +
            (tardosPtProb n L (pts 0) * w + (1 - tardosPtProb n L (pts 0)) * w) :=
        fun _ _ _ _ _ => by ring
      rw [hcomb, hcross, add_zero, hsum_tail]
      exact add_le_add h0_bd hih

/-- **Multi-Column Tardos Approximate-DP Sample Lower Bound (`tardos_dp_sample_lower_bound`,
Tardos '08 + Bun–Ullman–Vadhan '14/'18):**
For any `n ≥ 1`, `L ≥ 1` with `8 * n ≤ 4 ^ L`, `d ≥ 1`, privacy parameters `E ≥ 1` and
`δ * (128 * n) ≤ 1`, and any `(E, δ)`-DP mechanism `M` outputting `[0, 1]^d` vectors whose
expected Tardos correlation over `d` columns is at least `d / 2`, we have `d ≤ 4096 * n^2 * E^2`. -/
theorem tardos_dp_sample_lower_bound (n L d : Nat) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (_hL_pow : 8 * n ≤ 4 ^ L) (hd : 1 ≤ d) (E δ : ℚ) (hE : 1 ≤ E)
    (hδn : δ * (128 * (n : ℚ)) ≤ 1)
    (M : (Fin d → F2Vec n) → FinDist (Fin d → ℚ))
    (hM_bd : ∀ X p, p ∈ (M X).weights → ∀ j : Fin d, 0 ≤ p.1 j ∧ p.1 j ≤ 1)
    (hdp : IsApproxDP M E δ)
    (hcorr : (d : ℚ) / 2 ≤ colProdExpect n L d (fun pts xs =>
      ratSum (List.finRange d) (fun j =>
        tardosColScore n L (pts j) (xs j) * (M xs).expect (fun y => y j)))) :
    (d : ℚ) ≤ 4096 * (n : ℚ) ^ 2 * E ^ 2 := by
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have huser : ∀ i : Fin n,
      colProdExpect n L d (fun pts xs =>
        (M xs).expect (fun y =>
          ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j) (xs j i) * y j))) ≤
      E * colProdExpect n L d (fun pts xs =>
        (M xs).expect (fun y =>
          bernBitExpect n L d pts (fun b' =>
            max 0 (ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j) (b' j) * y j))))) +
        2 * δ * (d : ℚ) := fun i => by
    let S : (Fin d → TardosPt n L) → (Fin d → F2Vec n) → (Fin d → ℚ) → ℚ := fun pts xs y =>
      ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j) (xs j i) * y j)
    let Tcap : (Fin d → TardosPt n L) → (Fin d → F2Vec n) → ℚ := fun pts xs =>
      ratSum (List.finRange d) (fun j => |tardosBitScore n L (pts j) (xs j i)|)
    have hpt_dp : ∀ pts xs b',
        (M xs).expect (fun y => S pts xs y) ≤
          E * (M (replaceRow xs i b')).expect (fun y => max 0 (S pts xs y)) + δ * Tcap pts xs :=
      fun pts xs b' => by
        have hT0 : 0 ≤ Tcap pts xs :=
          ratSum_nonneg fun j _ => abs_nonneg _
        have hφ_bd : ∀ y ∈ (M xs).weights.map Prod.fst ++ (M (replaceRow xs i b')).weights.map Prod.fst,
            0 ≤ max 0 (S pts xs y) ∧ max 0 (S pts xs y) ≤ Tcap pts xs := fun y hy => by
          have hy_bd : ∀ j : Fin d, 0 ≤ y j ∧ y j ≤ 1 := by
            rcases List.mem_append.mp hy with h1 | h2
            · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1; exact hM_bd xs p hp
            · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2; exact hM_bd (replaceRow xs i b') p hp
          refine ⟨le_max_left _ _, max_le hT0 ?_⟩
          refine le_trans (le_abs_self _) (le_trans (abs_ratSum_le _ _) (ratSum_le_ratSum fun j _ => ?_))
          rw [abs_mul, abs_of_nonneg (hy_bd j).1]
          exact mul_le_of_le_one_right (abs_nonneg _) (hy_bd j).2
        have hdp_pair := dp_bounded_expect_le (M xs) (M (replaceRow xs i b')) E δ (Tcap pts xs)
          hT0 (hdp i xs (replaceRow xs i b') (adjacentAt_replaceRow xs i b'))
          (fun y => max 0 (S pts xs y)) hφ_bd
        have hle_pos : (M xs).expect (fun y => S pts xs y) ≤
            (M xs).expect (fun y => max 0 (S pts xs y)) :=
          (M xs).expect_le_expect fun p _ => le_max_right _ _
        exact le_trans hle_pos hdp_pair
    have havg : colProdExpect n L d (fun pts xs =>
          bernBitExpect n L d pts (fun _ => (M xs).expect (fun y => S pts xs y))) ≤
        colProdExpect n L d (fun pts xs =>
          bernBitExpect n L d pts (fun b' =>
            E * (M (replaceRow xs i b')).expect (fun y => max 0 (S pts xs y)) +
              δ * Tcap pts xs)) :=
      colProdExpect_le_expect hn hL d fun pts xs =>
        bernBitExpect_le_expect hn d pts fun b' => hpt_dp pts xs b'
    have hL_eq : colProdExpect n L d (fun pts xs =>
          bernBitExpect n L d pts (fun _ => (M xs).expect (fun y => S pts xs y))) =
        colProdExpect n L d (fun pts xs => (M xs).expect (fun y => S pts xs y)) :=
      colProdExpect_congr n L d fun pts xs => bernBitExpect_const d pts _
    have hR1 : colProdExpect n L d (fun pts xs =>
          bernBitExpect n L d pts (fun b' =>
            E * (M (replaceRow xs i b')).expect (fun y => max 0 (S pts xs y)) +
              δ * Tcap pts xs)) =
        E * colProdExpect n L d (fun pts xs =>
          bernBitExpect n L d pts (fun b' =>
            (M (replaceRow xs i b')).expect (fun y => max 0 (S pts xs y)))) +
        δ * colProdExpect n L d Tcap := by
      have hexp : ∀ pts xs,
          bernBitExpect n L d pts (fun b' =>
            E * (M (replaceRow xs i b')).expect (fun y => max 0 (S pts xs y)) + δ * Tcap pts xs) =
          E * bernBitExpect n L d pts (fun b' =>
            (M (replaceRow xs i b')).expect (fun y => max 0 (S pts xs y))) + δ * Tcap pts xs :=
        fun pts xs => by
          rw [bernBitExpect_add, bernBitExpect_smul, bernBitExpect_const]
      rw [colProdExpect_congr n L d hexp, colProdExpect_add, colProdExpect_smul, colProdExpect_smul]
    have hswap : colProdExpect n L d (fun pts xs =>
          bernBitExpect n L d pts (fun b' =>
            (M (replaceRow xs i b')).expect (fun y => max 0 (S pts xs y)))) =
        colProdExpect n L d (fun pts xs =>
          (M xs).expect (fun y =>
            bernBitExpect n L d pts (fun b' =>
              max 0 (ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j) (b' j) * y j))))) := by
      have hsw := colProdExpect_swap_row n L d i
        (fun pts xs b' => (M xs).expect (fun y =>
          max 0 (ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j) (b' j) * y j))))
      have hpull : ∀ pts xs,
          bernBitExpect n L d pts (fun b' =>
            (M xs).expect (fun y =>
              max 0 (ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j) (b' j) * y j)))) =
          (M xs).expect (fun y =>
            bernBitExpect n L d pts (fun b' =>
              max 0 (ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j) (b' j) * y j)))) :=
        fun pts xs => by
          have hex : ∀ (k : Nat) (pts' : Fin k → TardosPt n L)
              (F : (Fin k → Bool) → (Fin d → ℚ) → ℚ),
              bernBitExpect n L k pts' (fun b => (M xs).expect (F b)) =
                (M xs).expect (fun y => bernBitExpect n L k pts' (fun b => F b y)) := by
            intro k; induction k with
            | zero => intro _ _; rfl
            | succ k ihk =>
                intro pts' F
                dsimp only [bernBitExpect]
                rw [ihk _ (fun b' y => F (consFin true b') y),
                  ihk _ (fun b' y => F (consFin false b') y),
                  ← (M xs).expect_smul, ← (M xs).expect_smul, ← (M xs).expect_add]
          exact hex d pts _
      refine hsw.symm.trans (colProdExpect_congr n L d fun pts xs => hpull pts xs)
    have hTcap_bd : colProdExpect n L d Tcap ≤ 2 * (d : ℚ) := by
      dsimp only [Tcap]; rw [colProdExpect_ratSum]
      calc ratSum (List.finRange d) (fun j =>
            colProdExpect n L d (fun pts xs => |tardosBitScore n L (pts j) (xs j i)|))
          ≤ ratSum (List.finRange d) (fun _ => (2 : ℚ)) :=
            ratSum_le_ratSum fun j _ => colProdExpect_bitScore_abs_le hn hL d j i
        _ = 2 * (d : ℚ) := by rw [ratSum_const, List.length_finRange]; ring
    have hδ0 : 0 ≤ δ :=
      isApproxDPPair_delta_nonneg (hdp i (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => rfl))
    rw [hL_eq, hR1, hswap] at havg
    have hmulδ : δ * colProdExpect n L d Tcap ≤ 2 * δ * (d : ℚ) := by
      calc δ * colProdExpect n L d Tcap ≤ δ * (2 * (d : ℚ)) := mul_le_mul_of_nonneg_left hTcap_bd hδ0
        _ = 2 * δ * (d : ℚ) := by ring
    linarith
  have hvar : colAlgExpect n L d M (fun pts _ y =>
      (bernBitExpect n L d pts (fun b' =>
        max 0 (ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j) (b' j) * y j)))) ^ 2) ≤
      24 * (d : ℚ) := by
    have hpt1 : ∀ pts xs,
        (M xs).expect (fun y =>
          (bernBitExpect n L d pts (fun b' =>
            max 0 (ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j) (b' j) * y j)))) ^ 2) ≤
        (M xs).expect (fun y =>
          bernBitExpect n L d pts (fun b' =>
            (ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j) (b' j) * y j)) ^ 2)) :=
      fun pts xs => (M xs).expect_le_expect fun p hp => by
        refine le_trans (bernBitExpect_sq_le hn d pts _)
          (bernBitExpect_le_expect hn d pts fun b' => ?_)
        by_cases hpos : 0 ≤ ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j) (b' j) * p.1 j)
        · simp [max_eq_right hpos]
        · simp [max_eq_left (le_of_not_ge hpos), sq_nonneg]
    have hpt2 : ∀ pts xs,
        (M xs).expect (fun y =>
          bernBitExpect n L d pts (fun b' =>
            (ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j) (b' j) * y j)) ^ 2)) ≤
        ratSum (List.finRange d) (fun j =>
          tardosPtProb n L (pts j) * tardosBitScore n L (pts j) true ^ 2 +
            (1 - tardosPtProb n L (pts j)) * tardosBitScore n L (pts j) false ^ 2) :=
      fun pts xs => by
        calc (M xs).expect _ ≤ (M xs).expect (fun _ => ratSum (List.finRange d) (fun j =>
              tardosPtProb n L (pts j) * tardosBitScore n L (pts j) true ^ 2 +
                (1 - tardosPtProb n L (pts j)) * tardosBitScore n L (pts j) false ^ 2)) :=
            (M xs).expect_le_expect fun p hp => bernBitExpect_scoreSum_sq_le hn d pts p.1 (hM_bd xs p hp)
          _ = _ := (M xs).expect_const _
    have hcomb : colAlgExpect n L d M (fun pts _ y =>
          (bernBitExpect n L d pts (fun b' =>
            max 0 (ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j) (b' j) * y j)))) ^ 2) ≤
        colProdExpect n L d (fun pts _ => ratSum (List.finRange d) (fun j =>
          tardosPtProb n L (pts j) * tardosBitScore n L (pts j) true ^ 2 +
            (1 - tardosPtProb n L (pts j)) * tardosBitScore n L (pts j) false ^ 2)) :=
      colProdExpect_le_expect hn hL d fun pts xs => le_trans (hpt1 pts xs) (hpt2 pts xs)
    refine le_trans hcomb ?_
    rw [colProdExpect_ratSum]
    have hcoord_var : ∀ j : Fin d,
        colProdExpect n L d (fun pts _ =>
          tardosPtProb n L (pts j) * tardosBitScore n L (pts j) true ^ 2 +
            (1 - tardosPtProb n L (pts j)) * tardosBitScore n L (pts j) false ^ 2) ≤ 24 := fun j => by
      let i0 : Fin n := ⟨0, hn⟩
      rw [colProdExpect_congr n L d (fun pts xs => tardosBitScore_bit_sq_eq n L (pts j) i0)]
      have hcoord := colProdExpect_coord hn hL d j
        (fun pt _ => ratSum (allF2Vecs n) (fun x =>
          bernWeight (tardosPtProb n L pt) x * tardosBitScore n L pt (x i0) ^ 2))
      rw [hcoord]
      have hdrop : ratSum (tardosPts n L) (fun pt => tardosPtWeight n L pt *
            ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x *
              ratSum (allF2Vecs n) (fun x' => bernWeight (tardosPtProb n L pt) x' *
                tardosBitScore n L pt (x' i0) ^ 2))) =
          ratSum (tardosPts n L) (fun pt => tardosPtWeight n L pt *
            ratSum (allF2Vecs n) (fun x' => bernWeight (tardosPtProb n L pt) x' *
              tardosBitScore n L pt (x' i0) ^ 2)) := by
        refine ratSum_congr fun pt _ => congrArg (tardosPtWeight n L pt * ·) ?_
        rw [← ratSum_mul_right, bernWeight_sum_eq_one, one_mul]
      rw [hdrop]
      exact tardos_variance_le n L hn hL i0
    calc ratSum (List.finRange d) _ ≤ ratSum (List.finRange d) (fun _ => (24 : ℚ)) :=
          ratSum_le_ratSum fun j _ => hcoord_var j
      _ = 24 * (d : ℚ) := by rw [ratSum_const, List.length_finRange]; ring
  have hsingle_cs : (colAlgExpect n L d M (fun pts _ y =>
        bernBitExpect n L d pts (fun b' =>
          max 0 (ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j) (b' j) * y j))))) ^ 2 ≤
      24 * (d : ℚ) := by
    have hcs := colAlgExpect_cauchy_schwarz hn hL d M
      (fun pts _ y => bernBitExpect n L d pts (fun b' =>
        max 0 (ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j) (b' j) * y j))))
      (fun _ _ _ => 1)
    have h1 : colAlgExpect n L d M (fun _ _ _ => (1 : ℚ) ^ 2) = 1 := by
      dsimp only [colAlgExpect]; simp only [one_pow]
      rw [colProdExpect_congr n L d fun _ xs => (M xs).expect_const 1,
        colProdExpect_const hn hL d 1]
    simp only [mul_one] at hcs
    rw [h1, mul_one] at hcs
    exact le_trans hcs hvar
  have hsum_users : (d : ℚ) / 2 ≤ ratSum (List.finRange n) (fun i =>
      colProdExpect n L d (fun pts xs =>
        (M xs).expect (fun y =>
          ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j) (xs j i) * y j)))) := by
    have hcol : ∀ (pts : Fin d → TardosPt n L) (xs : Fin d → F2Vec n),
        ratSum (List.finRange d) (fun j =>
          tardosColScore n L (pts j) (xs j) * (M xs).expect (fun y => y j)) =
        ratSum (List.finRange n) (fun i =>
          (M xs).expect (fun y =>
            ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j) (xs j i) * y j))) :=
      fun pts xs => by
        dsimp only [tardosColScore]
        have h1 : ratSum (List.finRange d) (fun j =>
              ratSum (List.finRange n) (fun i => tardosBitScore n L (pts j) (xs j i)) *
                (M xs).expect (fun y => y j)) =
            ratSum (List.finRange n) (fun i =>
              ratSum (List.finRange d) (fun j =>
                tardosBitScore n L (pts j) (xs j i) * (M xs).expect (fun y => y j))) := by
          rw [ratSum_congr fun j _ => ratSum_mul_right _ _ _]
          exact ratSum_comm (List.finRange d) (List.finRange n) _
        rw [h1]
        refine ratSum_congr fun i _ => ?_
        rw [ratSum_congr fun j _ => ((M xs).expect_smul (tardosBitScore n L (pts j) (xs j i))
          (fun y => y j)).symm]
        have hex : ∀ (l : List (Fin d)) (g : Fin d → (Fin d → ℚ) → ℚ),
            ratSum l (fun j => (M xs).expect (g j)) = (M xs).expect (fun y => ratSum l (fun j => g j y)) := by
          intro l g; induction l with
          | nil => simp [(M xs).expect_const]
          | cons j l ih => simp only [ratSum_cons, ih, ← (M xs).expect_add]
        exact hex (List.finRange d) _
    rw [colProdExpect_congr n L d hcol, colProdExpect_ratSum] at hcorr
    exact hcorr
  let A : ℚ := colAlgExpect n L d M (fun pts _ y =>
    bernBitExpect n L d pts (fun b' =>
      max 0 (ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j) (b' j) * y j))))
  have hA_nn : 0 ≤ A := colProdExpect_nonneg hn hL d fun pts xs =>
    ratSum_nonneg fun p hp => mul_nonneg ((M xs).nonneg p hp) (by
      have h0 : (0 : ℚ) = bernBitExpect n L d pts (fun _ => 0) :=
        (bernBitExpect_const d pts 0).symm
      calc (0 : ℚ) = bernBitExpect n L d pts (fun _ => 0) := h0
        _ ≤ bernBitExpect n L d pts (fun b' =>
            max 0 (ratSum (List.finRange d) (fun j => tardosBitScore n L (pts j) (b' j) * p.1 j))) :=
          bernBitExpect_le_expect hn d pts fun _ => le_max_left _ _)
  have hsum_rhs : ratSum (List.finRange n) (fun _ : Fin n => E * A + 2 * δ * (d : ℚ)) =
      (n : ℚ) * E * A + 2 * (n : ℚ) * δ * (d : ℚ) := by
    rw [ratSum_const, List.length_finRange]; ring
  have htot : (d : ℚ) / 2 ≤ (n : ℚ) * E * A + 2 * (n : ℚ) * δ * (d : ℚ) := by
    refine le_trans hsum_users (le_trans (ratSum_le_ratSum fun i _ => huser i) ?_)
    dsimp only [A, colAlgExpect] at hsum_rhs
    exact le_of_eq hsum_rhs
  have hδ_term : 2 * (n : ℚ) * δ * (d : ℚ) ≤ (d : ℚ) / 64 := by
    have h128 : 2 * (n : ℚ) * δ ≤ 1 / 64 := by linarith
    calc 2 * (n : ℚ) * δ * (d : ℚ) ≤ (1 / 64) * (d : ℚ) :=
          mul_le_mul_of_nonneg_right h128 (le_of_lt hd_pos)
      _ = (d : ℚ) / 64 := by ring
  have hcore : (31 / 64 : ℚ) * (d : ℚ) ≤ (n : ℚ) * E * A := by linarith
  have hcore_sq : ((31 / 64 : ℚ) * (d : ℚ)) ^ 2 ≤ ((n : ℚ) * E * A) ^ 2 := by
    have hnn : 0 ≤ (31 / 64 : ℚ) * (d : ℚ) := by positivity
    nlinarith
  have hrhs_sq : ((n : ℚ) * E * A) ^ 2 ≤ (n : ℚ) ^ 2 * E ^ 2 * (24 * (d : ℚ)) := by
    calc ((n : ℚ) * E * A) ^ 2 = ((n : ℚ) ^ 2 * E ^ 2) * A ^ 2 := by ring
      _ ≤ ((n : ℚ) ^ 2 * E ^ 2) * (24 * (d : ℚ)) :=
          mul_le_mul_of_nonneg_left hsingle_cs (by positivity)
  have hfinal : ((31 / 64 : ℚ) * (d : ℚ)) ^ 2 ≤ (n : ℚ) ^ 2 * E ^ 2 * (24 * (d : ℚ)) :=
    le_trans hcore_sq hrhs_sq
  have hcoef : (24 * (d : ℚ) * (64 * 64) / (31 * 31) : ℚ) ≤ 4096 * (d : ℚ) := by
    nlinarith [hd_pos]
  nlinarith [hd_pos, sq_nonneg ((n : ℚ) * E)]

/-- Marking-condition specialization of `tardos_dp_sample_lower_bound`: any `(E, δ)`-DP
mechanism `M : (Fin d → F2Vec n) → FinDist (Fin d → ℚ)` with outputs in `[0, 1]^d` separating
`X j = 1^n` from `X j = 0^n` by `≥ 7 / 8` in expectation obeys `d ≤ 4096 * n^2 * E^2`. -/
theorem tardos_dp_sample_lower_bound_marking (n L d : Nat) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hL_pow : 8 * n ≤ 4 ^ L) (hd : 1 ≤ d) (E δ : ℚ) (hE : 1 ≤ E)
    (hδn : δ * (128 * (n : ℚ)) ≤ 1)
    (M : (Fin d → F2Vec n) → FinDist (Fin d → ℚ))
    (hM_bd : ∀ X p, p ∈ (M X).weights → ∀ j : Fin d, 0 ≤ p.1 j ∧ p.1 j ≤ 1)
    (hdp : IsApproxDP M E δ)
    (hmark : ∀ (j : Fin d) (X : Fin d → F2Vec n),
      7 / 8 ≤ (M (replaceCol j X (fun _ => true))).expect (fun y => y j) -
        (M (replaceCol j X (fun _ => false))).expect (fun y => y j)) :
    (d : ℚ) ≤ 4096 * (n : ℚ) ^ 2 * E ^ 2 := by
  refine tardos_dp_sample_lower_bound n L d hn hL hL_pow hd E δ hE hδn M hM_bd hdp ?_
  rw [colProdExpect_ratSum]
  have hcol_ge : ∀ j : Fin d, (1 / 2 : ℚ) ≤ colProdExpect n L d (fun pts xs =>
      tardosColScore n L (pts j) (xs j) * (M xs).expect (fun y => y j)) := fun j => by
    rw [colProdExpect_pull_col hn hL d j]
    have hpt : ∀ (pts : Fin d → TardosPt n L) (xs : Fin d → F2Vec n),
        (1 / 2 : ℚ) ≤ ratSum (tardosPts n L) fun pt => tardosPtWeight n L pt *
          ratSum (allF2Vecs n) fun x => bernWeight (tardosPtProb n L pt) x *
            (tardosColScore n L ((replaceCol j pts pt) j) ((replaceCol j xs x) j) *
              (M (replaceCol j xs x)).expect (fun y => y j)) := fun pts xs => by
      let f : F2Vec n → ℚ := fun x => (M (replaceCol j xs x)).expect (fun y => y j)
      have hf : ∀ x, |f x| ≤ 1 := fun x => by
        have h0 : 0 ≤ f x := ratSum_nonneg fun p hp => mul_nonneg ((M _).nonneg p hp) (hM_bd _ p hp j).1
        have h1 : f x ≤ 1 := by
          calc (M _).expect (fun y => y j) ≤ (M _).expect (fun _ => 1) :=
                (M _).expect_le_expect fun p hp => (hM_bd _ p hp j).2
            _ = 1 := (M _).expect_const 1
        exact abs_le.mpr ⟨by linarith, h1⟩
      have happrox := tardos_single_column_expectation_approx n L hn hL hL_pow f hf
      have hdiff := hmark j xs
      have hcongr : ratSum (tardosPts n L) (fun pt => tardosPtWeight n L pt *
            ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x *
              (tardosColScore n L ((replaceCol j pts pt) j) ((replaceCol j xs x) j) *
                (M (replaceCol j xs x)).expect (fun y => y j)))) =
          ratSum (tardosPts n L) (fun pt => tardosPtWeight n L pt *
            ratSum (allF2Vecs n) (fun x => bernWeight (tardosPtProb n L pt) x *
              (tardosColScore n L pt x * f x))) := by
        refine ratSum_congr fun pt _ => congrArg _ (ratSum_congr fun x _ => congrArg _ ?_)
        simp [replaceCol, f]
      rw [hcongr]
      linarith
    have hconst := colProdExpect_const hn hL d (1 / 2)
    rw [← hconst]
    exact colProdExpect_le_expect hn hL d hpt
  calc (d : ℚ) / 2 = ratSum (List.finRange d) (fun _ => (1 / 2 : ℚ)) := by
        rw [ratSum_const, List.length_finRange]; ring
    _ ≤ ratSum (List.finRange d) _ := ratSum_le_ratSum fun j _ => hcol_ge j

/-- Zero-padding embedding `padCodebook n N d` appending `N - n` dummy all-zero rows. -/
def padCodebook (n N d : Nat) (_hn : n ≤ N) (X : Fin d → F2Vec n) : Fin d → F2Vec N :=
  fun j k => if hk : k.val < n then X j ⟨k.val, hk⟩ else false

/-- `1`-way column marginal mean `wt(x) / N` on an `N`-row Boolean column. -/
def colMean {N : Nat} (x : F2Vec N) : ℚ :=
  (hammingWeight x : ℚ) / (N : ℚ)

/-- Clamp any rational to `[0, 1]`. -/
def clamp01 (q : ℚ) : ℚ :=
  min 1 (max 0 q)

private theorem clamp01_bounds (q : ℚ) : 0 ≤ clamp01 q ∧ clamp01 q ≤ 1 := by
  dsimp only [clamp01]; exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem padCodebook_adjacent {n N d : Nat} (hn : n ≤ N) (i : Fin n)
    {X X' : Fin d → F2Vec n} (hadj : AdjacentAt i X X') :
    AdjacentAt ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩ (padCodebook n N d hn X) (padCodebook n N d hn X') := by
  intro j k hki
  dsimp only [padCodebook]
  by_cases hkn : k.val < n
  · simp only [hkn, ↓reduceDIte]
    exact hadj j ⟨k.val, hkn⟩ fun he => hki (Fin.ext (by simpa using congrArg Fin.val he))
  · simp only [hkn, ↓reduceDIte]

private theorem padCodebook_zero_colMean {n N d : Nat} (hn : n ≤ N) (j : Fin d)
    (X : Fin d → F2Vec n) :
    colMean (padCodebook n N d hn (replaceCol j X (fun _ => false)) j) = 0 := by
  have hwt : hammingWeight (padCodebook n N d hn (replaceCol j X (fun _ => false)) j) = 0 := by
    rw [hammingWeight_eq_zero_iff]; funext k
    simp only [padCodebook, replaceCol, ↓reduceIte, f2Zero]
    split <;> rfl
  simp [colMean, hwt]

private theorem filter_finRange_lt_length {n N : Nat} (hn : n ≤ N) :
    ((List.finRange N).filter (fun k : Fin N => decide (k.val < n))).length = n := by
  have hperm : ((List.finRange N).filter (fun k : Fin N => decide (k.val < n))).Perm
      ((List.finRange n).map fun k : Fin n => (⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩ : Fin N)) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange N).filter _)
      ((List.nodup_finRange n).map fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))).mpr
      fun k => ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
    exact ⟨fun hk => ⟨⟨k.val, hk⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.isLt⟩
  rw [hperm.length_eq, List.length_map, List.length_finRange]

private theorem padCodebook_one_colMean {n N d : Nat} (hn : n ≤ N) (j : Fin d)
    (X : Fin d → F2Vec n) :
    colMean (padCodebook n N d hn (replaceCol j X (fun _ => true)) j) = (n : ℚ) / (N : ℚ) := by
  have hwt : hammingWeight (padCodebook n N d hn (replaceCol j X (fun _ => true)) j) = n := by
    have hpred : (fun k : Fin N => padCodebook n N d hn (replaceCol j X (fun _ => true)) j k) =
        fun k : Fin N => decide (k.val < n) := by
      funext k; dsimp only [padCodebook, replaceCol]; simp only [↓reduceIte]
      split <;> simp_all
    dsimp only [hammingWeight]; rw [hpred]
    exact filter_finRange_lt_length hn
  simp [colMean, hwt]

private theorem four_pow_ge_8n (n : Nat) : ∃ L : Nat, 1 ≤ L ∧ 8 * n ≤ 4 ^ L := by
  refine ⟨n + 2, by omega, ?_⟩
  induction n with
  | zero => norm_num
  | succ m ih =>
      rw [show m + 1 + 2 = (m + 2) + 1 from rfl, pow_succ]
      have hge16 : 16 ≤ 4 ^ (m + 2) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 2 ≤ m + 2)
      omega

/-- Core padded-codebook DP sample lower bound (`BUV '14/'18`): if an `(E, δ)`-DP 1-way marginal
estimator `M` on `N` rows achieves expected coordinate error `≤ α` with `16 * α * N ≤ n` on
`n`-padded databases (`n ≤ N`, `δ * (128 * n) ≤ 1`), then `d ≤ 4096 * n^2 * E^2`. -/
theorem buv_padded_dp_lower_bound (n N d : Nat) (hn : 1 ≤ n) (hnN : n ≤ N) (hd : 1 ≤ d)
    (E δ α : ℚ) (hE : 1 ≤ E) (hδn : δ * (128 * (n : ℚ)) ≤ 1)
    (_hα : 0 ≤ α) (hαN : 16 * α * (N : ℚ) ≤ (n : ℚ))
    (M : (Fin d → F2Vec N) → FinDist (Fin d → ℚ))
    (hdp : IsApproxDP M E δ)
    (hacc : ∀ (X : Fin d → F2Vec n) (j : Fin d),
      |(M (padCodebook n N d hnN X)).expect (fun y => clamp01 (y j * (N : ℚ) / (n : ℚ))) -
        colMean (padCodebook n N d hnN X j) * (N : ℚ) / (n : ℚ)| ≤ α * (N : ℚ) / (n : ℚ)) :
    (d : ℚ) ≤ 4096 * (n : ℚ) ^ 2 * E ^ 2 := by
  obtain ⟨L, hL, hL_pow⟩ := four_pow_ge_8n n
  let M' : (Fin d → F2Vec n) → FinDist (Fin d → ℚ) := fun X =>
    finDistMap (fun y j => clamp01 (y j * (N : ℚ) / (n : ℚ))) (M (padCodebook n N d hnN X))
  have hM'_bd : ∀ X p, p ∈ (M' X).weights → ∀ j : Fin d, 0 ≤ p.1 j ∧ p.1 j ≤ 1 := by
    intro X p hp j; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; exact clamp01_bounds _
  have hM'_dp : IsApproxDP M' E δ := fun i X X' hadj =>
    isApproxDPPair_map (hdp ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnN⟩
      (padCodebook n N d hnN X) (padCodebook n N d hnN X') (padCodebook_adjacent hnN i hadj)) _
  have hN_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast Nat.lt_of_lt_of_le hn hnN
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hα_frac : α * (N : ℚ) / (n : ℚ) ≤ 1 / 16 := by
    rw [div_le_iff₀ hn_pos]; linarith
  have hmark : ∀ (j : Fin d) (X : Fin d → F2Vec n),
      7 / 8 ≤ (M' (replaceCol j X (fun _ => true))).expect (fun y => y j) -
        (M' (replaceCol j X (fun _ => false))).expect (fun y => y j) := fun j X => by
    dsimp only [M']; rw [finDistExpect_map, finDistExpect_map]
    have h0 := hacc (replaceCol j X (fun _ => false)) j
    have h1 := hacc (replaceCol j X (fun _ => true)) j
    rw [padCodebook_zero_colMean hnN j X, zero_mul, zero_div] at h0
    rw [padCodebook_one_colMean hnN j X, show ((n : ℚ) / (N : ℚ)) * (N : ℚ) / (n : ℚ) = 1 from by
      field_simp [ne_of_gt hn_pos, ne_of_gt hN_pos]] at h1
    linarith [(abs_le.mp h0).2, (abs_le.mp h1).1]
  exact tardos_dp_sample_lower_bound_marking n L d hn hL hL_pow hd E δ hE hδn M' hM'_bd hM'_dp hmark

/-- **BUV (`STOC '14` / `SICOMP '18`) `Ω(√d / (α E))` Marginal Sample Lower Bound
(`buv_dp_marginal_sample_lower_bound`):**
Every `(E, δ)`-DP estimator for `d` 1-way marginals achieving worst-case `L¹` expectation error
`≤ α` (`0 ≤ α ≤ 1 / 16`, `δ * (128 * N) ≤ 1`) on `N`-row databases obeys
`d ≤ 4194304 * E^2 * max 1 (α * N)^2` (so `N = Ω(√d / (α * E))`). -/
theorem buv_dp_marginal_sample_lower_bound (N d : Nat) (hN : 1 ≤ N) (hd : 1 ≤ d)
    (E δ α : ℚ) (hE : 1 ≤ E) (hδN : δ * (128 * (N : ℚ)) ≤ 1)
    (hα0 : 0 ≤ α) (hα16 : α ≤ 1 / 16)
    (M : (Fin d → F2Vec N) → FinDist (Fin d → ℚ))
    (hdp : IsApproxDP M E δ)
    (hacc : ∀ (Z : Fin d → F2Vec N) (j : Fin d),
      (M Z).expect (fun y => |clamp01 (y j) - colMean (Z j)|) ≤ α) :
    (d : ℚ) ≤ 4194304 * E ^ 2 * max 1 (α * (N : ℚ)) ^ 2 := by
  have hN_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  let q := 16 * α * (N : ℚ)
  let n := min N (max 1 (ratCeil q))
  have hq0 : 0 ≤ q := mul_nonneg (mul_nonneg (by norm_num) hα0) (le_of_lt hN_pos)
  have hqN : q ≤ (N : ℚ) := by
    dsimp only [q]
    calc 16 * α * (N : ℚ) ≤ 16 * (1 / 16) * (N : ℚ) := by gcongr
      _ = (N : ℚ) := by ring
  have hceil_leN : ratCeil q ≤ N := ratCeil_le_nat hq0 hqN
  have hn_eq : n = max 1 (ratCeil q) := by dsimp [n]; omega
  have hn1 : 1 ≤ n := by rw [hn_eq]; omega
  have hnN : n ≤ N := by dsimp [n]; omega
  have hδ0 : 0 ≤ δ :=
    isApproxDPPair_delta_nonneg (hdp ⟨0, hN⟩ (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => rfl))
  have hδn : δ * (128 * (n : ℚ)) ≤ 1 := by
    have hn_le_q : (n : ℚ) ≤ (N : ℚ) := by exact_mod_cast hnN
    calc δ * (128 * (n : ℚ)) ≤ δ * (128 * (N : ℚ)) := by
          gcongr
      _ ≤ 1 := hδN
  have hαn : 16 * α * (N : ℚ) ≤ (n : ℚ) := by
    have h1 := (ratCeil_spec q hq0).1
    have h2 : (ratCeil q : ℚ) ≤ (n : ℚ) := by
      have hc_le : ratCeil q ≤ n := by rw [hn_eq]; omega
      exact_mod_cast hc_le
    exact le_trans h1 h2
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn1
  have hpad_acc : ∀ (X : Fin d → F2Vec n) (j : Fin d),
      |(M (padCodebook n N d hnN X)).expect (fun y => clamp01 (y j * (N : ℚ) / (n : ℚ))) -
        colMean (padCodebook n N d hnN X j) * (N : ℚ) / (n : ℚ)| ≤ α * (N : ℚ) / (n : ℚ) := by
    intro X j
    let Z := padCodebook n N d hnN X
    have hmean_bound : 0 ≤ colMean (Z j) ∧ colMean (Z j) ≤ (n : ℚ) / (N : ℚ) := by
      have hwt_le : hammingWeight (Z j) ≤ n := by
        have hsub : ∀ k : Fin N, Z j k = true → k.val < n := fun k hk => by
          dsimp only [Z, padCodebook] at hk
          by_contra hnot; simp [hnot] at hk
        have hlen : ((List.finRange N).filter (Z j)).length ≤
            ((List.finRange N).filter (fun k : Fin N => decide (k.val < n))).length := by
          have hs : ∀ k : Fin N, Z j k = true → decide (k.val < n) = true :=
            fun k hk => decide_eq_true (hsub k hk)
          have hsub_l : ∀ (l : List (Fin N)),
              (l.filter (Z j)).length ≤ (l.filter (fun k => decide (k.val < n))).length := by
            intro l; induction l with
            | nil => simp
            | cons a l ihl =>
                simp only [List.filter_cons]
                cases h1 : Z j a <;> cases h2 : decide (a.val < n)
                · exact ihl
                · simp; omega
                · exact absurd (hs a h1) (by simp [h2])
                · simp; omega
          exact hsub_l (List.finRange N)
        exact le_trans hlen (le_of_eq (filter_finRange_lt_length hnN))
      dsimp only [colMean]
      refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos),
        div_le_div_of_nonneg_right (by exact_mod_cast hwt_le) (le_of_lt hN_pos)⟩
    have hmean_scaled : 0 ≤ colMean (Z j) * (N : ℚ) / (n : ℚ) ∧
        colMean (Z j) * (N : ℚ) / (n : ℚ) ≤ 1 := by
      refine ⟨div_nonneg (mul_nonneg hmean_bound.1 (le_of_lt hN_pos)) (le_of_lt hn_pos), ?_⟩
      rw [div_le_one hn_pos]
      calc colMean (Z j) * (N : ℚ) ≤ ((n : ℚ) / (N : ℚ)) * (N : ℚ) :=
            mul_le_mul_of_nonneg_right hmean_bound.2 (le_of_lt hN_pos)
        _ = (n : ℚ) := div_mul_cancel₀ _ (ne_of_gt hN_pos)
    have hscale : (N : ℚ) / (n : ℚ) ≥ 0 := div_nonneg (le_of_lt hN_pos) (le_of_lt hn_pos)
    have hstep : ∀ y : Fin d → ℚ,
        |clamp01 (y j * (N : ℚ) / (n : ℚ)) - colMean (Z j) * (N : ℚ) / (n : ℚ)| ≤
          |clamp01 (y j) - colMean (Z j)| * ((N : ℚ) / (n : ℚ)) := fun y => by
      have h1 : ∀ u : ℚ, clamp01 (u * (N : ℚ) / (n : ℚ)) =
          clamp01 (clamp01 u * (N : ℚ) / (n : ℚ)) := fun u => by
        dsimp only [clamp01]
        have hfac : 1 ≤ (N : ℚ) / (n : ℚ) := by
          rw [le_div_iff₀ hn_pos, one_mul]; exact_mod_cast hnN
        by_cases hu0 : u ≤ 0
        · have huN : u * (N : ℚ) / (n : ℚ) ≤ 0 := by
            rw [mul_div_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hu0 hscale
          simp [max_eq_left hu0, max_eq_left huN, zero_mul, zero_div]
        · have hu0' : 0 ≤ u := le_of_not_ge hu0
          by_cases hu1 : 1 ≤ u
          · have hbig : 1 ≤ u * (N : ℚ) / (n : ℚ) := by
              calc (1 : ℚ) ≤ (N : ℚ) / (n : ℚ) := hfac
                _ = 1 * ((N : ℚ) / (n : ℚ)) := (one_mul _).symm
                _ ≤ u * ((N : ℚ) / (n : ℚ)) := mul_le_mul_of_nonneg_right hu1 hscale
                _ = u * (N : ℚ) / (n : ℚ) := by ring
            rw [max_eq_right hu0', min_eq_left hu1,
              max_eq_right (le_trans zero_le_one hbig), min_eq_left hbig, one_mul,
              max_eq_right (le_trans zero_le_one hfac), min_eq_left hfac]
          · simp [max_eq_right hu0', min_eq_right (le_of_not_ge hu1)]
      have hlip : ∀ a b : ℚ, 0 ≤ b → b ≤ 1 → |clamp01 a - b| ≤ |a - b| := fun a b hb0 hb1 => by
        dsimp only [clamp01]
        by_cases ha0 : a ≤ 0
        · rw [max_eq_left ha0, min_eq_right zero_le_one,
            abs_of_nonpos (by linarith : 0 - b ≤ 0), abs_of_nonpos (by linarith : a - b ≤ 0)]
          linarith
        · have ha0' : 0 ≤ a := le_of_not_ge ha0
          by_cases ha1 : 1 ≤ a
          · rw [max_eq_right ha0', min_eq_left ha1,
              abs_of_nonneg (by linarith : 0 ≤ 1 - b), abs_of_nonneg (by linarith : 0 ≤ a - b)]
            linarith
          · simp [max_eq_right ha0', min_eq_right (le_of_not_ge ha1)]
      have hlip2 := hlip (clamp01 (y j) * (N : ℚ) / (n : ℚ)) (colMean (Z j) * (N : ℚ) / (n : ℚ))
        hmean_scaled.1 hmean_scaled.2
      rw [← h1 (y j)] at hlip2
      calc |clamp01 (y j * (N : ℚ) / (n : ℚ)) - colMean (Z j) * (N : ℚ) / (n : ℚ)|
          ≤ |clamp01 (y j) * (N : ℚ) / (n : ℚ) - colMean (Z j) * (N : ℚ) / (n : ℚ)| := hlip2
        _ = |(clamp01 (y j) - colMean (Z j)) * ((N : ℚ) / (n : ℚ))| := by ring_nf
        _ = |clamp01 (y j) - colMean (Z j)| * ((N : ℚ) / (n : ℚ)) := by
            rw [abs_mul, abs_of_nonneg hscale]
    have hexp_lip :
        |(M Z).expect (fun y => clamp01 (y j * (N : ℚ) / (n : ℚ))) - colMean (Z j) * (N : ℚ) / (n : ℚ)| ≤
          (M Z).expect (fun y => |clamp01 (y j) - colMean (Z j)|) * ((N : ℚ) / (n : ℚ)) := by
      have hdiff : (M Z).expect (fun y => clamp01 (y j * (N : ℚ) / (n : ℚ))) -
            colMean (Z j) * (N : ℚ) / (n : ℚ) =
          (M Z).expect (fun y => clamp01 (y j * (N : ℚ) / (n : ℚ)) - colMean (Z j) * (N : ℚ) / (n : ℚ)) := by
        have hlin : (M Z).expect (fun y => clamp01 (y j * (N : ℚ) / (n : ℚ)) +
              (-(colMean (Z j) * (N : ℚ) / (n : ℚ)))) =
            (M Z).expect (fun y => clamp01 (y j * (N : ℚ) / (n : ℚ))) +
              (M Z).expect (fun _ => -(colMean (Z j) * (N : ℚ) / (n : ℚ))) :=
          (M Z).expect_add _ _
        rw [(M Z).expect_const] at hlin
        simpa [sub_eq_add_neg] using hlin.symm
      have habs_exp :
          |(M Z).expect (fun y => clamp01 (y j * (N : ℚ) / (n : ℚ)) - colMean (Z j) * (N : ℚ) / (n : ℚ))| ≤
          (M Z).expect (fun y => |clamp01 (y j * (N : ℚ) / (n : ℚ)) - colMean (Z j) * (N : ℚ) / (n : ℚ)|) := by
        dsimp only [FinDist.expect]
        refine le_trans (abs_ratSum_le _ _) (ratSum_le_ratSum fun p hp => ?_)
        rw [abs_mul, abs_of_nonneg ((M Z).nonneg p hp)]
      have hmono : (M Z).expect (fun y =>
            |clamp01 (y j * (N : ℚ) / (n : ℚ)) - colMean (Z j) * (N : ℚ) / (n : ℚ)|) ≤
          (M Z).expect (fun y => |clamp01 (y j) - colMean (Z j)| * ((N : ℚ) / (n : ℚ))) :=
        (M Z).expect_le_expect fun p _ => hstep p.1
      have hsmul : (M Z).expect (fun y => |clamp01 (y j) - colMean (Z j)| * ((N : ℚ) / (n : ℚ))) =
          (M Z).expect (fun y => |clamp01 (y j) - colMean (Z j)|) * ((N : ℚ) / (n : ℚ)) := by
        dsimp only [FinDist.expect]
        rw [ratSum_mul_right]
        exact ratSum_congr fun p _ => by ring
      rw [hdiff]; linarith
    calc |(M Z).expect (fun y => clamp01 (y j * (N : ℚ) / (n : ℚ))) - colMean (Z j) * (N : ℚ) / (n : ℚ)|
        ≤ (M Z).expect (fun y => |clamp01 (y j) - colMean (Z j)|) * ((N : ℚ) / (n : ℚ)) := hexp_lip
      _ ≤ α * ((N : ℚ) / (n : ℚ)) := mul_le_mul_of_nonneg_right (hacc Z j) hscale
      _ = α * (N : ℚ) / (n : ℚ) := by ring
  have hbase := buv_padded_dp_lower_bound n N d hn1 hnN hd E δ α hE hδn hα0 hαn M hdp hpad_acc
  have hn_le_max : (n : ℚ) ≤ 32 * max 1 (α * (N : ℚ)) := by
    by_cases hq1 : q ≤ 1
    · have hc1 : ratCeil q ≤ 1 := ratCeil_le_nat hq0 hq1
      have hn1_eq : n = 1 := by rw [hn_eq]; omega
      rw [hn1_eq]
      calc (1 : ℚ) = 1 * 1 := by ring
        _ ≤ 32 * max 1 (α * (N : ℚ)) := by
            apply mul_le_mul (by norm_num) (le_max_left _ _) zero_le_one (by norm_num)
    · have h1q : 1 < q := lt_of_not_ge hq1
      have hceil_lt : (ratCeil q : ℚ) < q + 1 := (ratCeil_spec q hq0).2
      have hc1 : 1 ≤ ratCeil q := by
        have : (1 : ℚ) ≤ (ratCeil q : ℚ) := le_trans (le_of_lt h1q) (ratCeil_spec q hq0).1
        exact_mod_cast this
      have hn_ceil : n = ratCeil q := by rw [hn_eq]; omega
      rw [hn_ceil]
      calc (ratCeil q : ℚ) ≤ q + 1 := le_of_lt hceil_lt
        _ ≤ q + q := by linarith
        _ = 32 * (α * (N : ℚ)) := by dsimp [q]; ring
        _ ≤ 32 * max 1 (α * (N : ℚ)) := by gcongr; exact le_max_right _ _
  have hnsq : (n : ℚ) ^ 2 ≤ 1024 * max 1 (α * (N : ℚ)) ^ 2 := by
    have hnn : 0 ≤ (n : ℚ) := Nat.cast_nonneg n
    calc (n : ℚ) ^ 2 ≤ (32 * max 1 (α * (N : ℚ))) ^ 2 := by nlinarith
      _ = 1024 * max 1 (α * (N : ℚ)) ^ 2 := by ring
  calc (d : ℚ) ≤ 4096 * (n : ℚ) ^ 2 * E ^ 2 := hbase
    _ ≤ 4096 * (1024 * max 1 (α * (N : ℚ)) ^ 2) * E ^ 2 := by
        gcongr
    _ = 4194304 * E ^ 2 * max 1 (α * (N : ℚ)) ^ 2 := by ring

/-- Bounded statistical query over `d`-bit records (`|q r| ≤ 1`). -/
abbrev SQQuery (d : Nat) := F2Vec d → ℚ

/-- Empirical average `(1 / n) * ∑ᵢ q(Z i)` on an `n`-row database `Z : Fin n → F2Vec d`. -/
def empiricalSQ {n d : Nat} (Z : Fin n → F2Vec d) (q : SQQuery d) : ℚ :=
  (ratSum (List.finRange n) fun i => q (Z i)) / (n : ℚ)

/-- Adaptive `k`-round statistical-query analyst choosing bounded queries `|q| ≤ 1` from
the previous-round transcript prefix `Fin j → ℚ`. Disjoint from stateless `VStat` queries. -/
structure AdaptiveSQAnalyst (d k : Nat) where
  -- Query chosen at round `j` given transcript prefix `Fin j → ℚ`.
  query : (j : Fin k) → (Fin j → ℚ) → SQQuery d
  -- Uniform `[-1, 1]` range bound on every adaptive query.
  bounded : ∀ j hist r, |query j hist r| ≤ 1

/-- Stateful randomized adaptive SQ curator returning a `ℚ` response distribution at round `j`. -/
structure AdaptiveSQCurator (n d k : Nat) where
  -- Single-round response mechanism conditioned on transcript prefix `Fin j → ℚ` and query.
  respond : (j : Fin k) → (Fin j → ℚ) → SQQuery d → (Fin n → F2Vec d) → FinDist ℚ

/-- Execute the first `r ≤ k` adaptive SQ rounds of `C` against analyst `A` on `Z`. -/
def runAdaptiveSQPrefix {n d k : Nat} (C : AdaptiveSQCurator n d k)
    (A : AdaptiveSQAnalyst d k) (Z : Fin n → F2Vec d) :
    (r : Nat) → r ≤ k → FinDist (Fin r → ℚ)
  | 0, _ => FinDist.pure Fin.elim0
  | r + 1, hr =>
      finDistBind (runAdaptiveSQPrefix C A Z r (by omega)) fun hist =>
        let jr : Fin k := ⟨r, hr⟩
        finDistMap (fun a (i : Fin (r + 1)) =>
          if h : i.val < r then hist ⟨i.val, h⟩ else a)
          (C.respond jr hist (A.query jr hist) Z)

/-- Full `k`-round interactive adaptive SQ transcript distribution `runAdaptiveSQ C A Z`. -/
def runAdaptiveSQ {n d k : Nat} (C : AdaptiveSQCurator n d k)
    (A : AdaptiveSQAnalyst d k) (Z : Fin n → F2Vec d) : FinDist (Fin k → ℚ) :=
  runAdaptiveSQPrefix C A Z k (Nat.le_refl k)

/-- Row-wise dataset adjacency: `Z, Z' : Fin n → F2Vec d` agree on all rows `r ≠ i`. -/
def AdjacentRowsAt {n d : Nat} (i : Fin n) (Z Z' : Fin n → F2Vec d) : Prop :=
  ∀ r : Fin n, r ≠ i → Z r = Z' r

/-- Row-wise `(E, δ)`-differential privacy for mechanisms consuming row-major `n × D` tables. -/
def IsRowApproxDP {n D : Nat} {β : Type} (M : (Fin n → F2Vec D) → FinDist β) (E δ : ℚ) : Prop :=
  ∀ (i : Fin n) (X X' : Fin n → F2Vec D), AdjacentRowsAt i X X' → IsApproxDPPair (M X) (M X') E δ

/-- Transpose column-major `X : Fin d → F2Vec n` to row-major `Fin n → F2Vec d`. -/
def transposeCols {n d : Nat} (X : Fin d → F2Vec n) : Fin n → F2Vec d :=
  fun i j => X j i

private theorem adjacentAt_transposeCols {n d : Nat} {i : Fin n} {X X' : Fin d → F2Vec n}
    (h : AdjacentAt i X X') : AdjacentRowsAt i (transposeCols X) (transposeCols X') :=
  fun r hr => funext fun j => h j r hr

/-- Full-transcript `(E, δ)`-differential privacy for adaptive SQ curators (`HU '14`, `SU '15`). -/
def IsAdaptiveTranscriptDP {n d k : Nat} (C : AdaptiveSQCurator n d k) (E δ : ℚ) : Prop :=
  ∀ (A : AdaptiveSQAnalyst d k), IsRowApproxDP (runAdaptiveSQ C A) E δ

/-- Expected `L¹` per-round accuracy `≤ α` for an adaptive SQ curator across every round `j`. -/
def IsAdaptiveCuratorAccurate {n d k : Nat} (C : AdaptiveSQCurator n d k) (α : ℚ) : Prop :=
  ∀ (A : AdaptiveSQAnalyst d k) (Z : Fin n → F2Vec d) (j : Fin k),
    (runAdaptiveSQ C A Z).expect (fun ans =>
      |clamp01 (ans j) -
        empiricalSQ Z (A.query j (fun t => ans ⟨t.val, Nat.lt_trans t.isLt j.isLt⟩))|) ≤ α

/-- Canonical `k`-round adaptive coordinate-marginal analyst (`coordSQAnalyst k`). -/
def coordSQAnalyst (k : Nat) : AdaptiveSQAnalyst k k where
  query := fun j _ r => if r j then 1 else 0
  bounded := fun _ _ _ => by split <;> norm_num

private theorem ratSum_indicator_eq_hammingWeight (n : Nat) (x : F2Vec n) :
    ratSum (List.finRange n) (fun i => if x i then (1 : ℚ) else 0) = (hammingWeight x : ℚ) := by
  induction n with
  | zero => simp [hammingWeight]
  | succ n ih =>
      have hfin : (Fin.cases (x 0) (fun i => x i.succ) : F2Vec (n + 1)) = x := by
        funext i; cases i using Fin.cases <;> rfl
      have hcases := hammingWeight_cases (x 0) (fun i => x i.succ)
      rw [hfin] at hcases
      rw [ratSum_finRange_succ, ih (fun i => x i.succ), hcases, Nat.cast_add]
      cases x 0 <;> simp

/-- **Hardt–Ullman (`FOCS '14`) & Steinke–Ullman (`ITA '16`) Adaptive SQ Lower Bound
(`hu_su_adaptive_sq_lower_bound`):**
Every `(E, δ)`-DP adaptive SQ curator answering `k` adaptive statistical queries over `n`-row
`d`-dimensional datasets to `L¹` expected accuracy `≤ α` (`0 ≤ α ≤ 1 / 16`, `δ * (128 * n) ≤ 1`,
`k ≤ d`) satisfies `k ≤ 4194304 * E^2 * max 1 (α * n)^2`. -/
theorem hu_su_adaptive_sq_lower_bound (n k : Nat) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (E δ α : ℚ) (hE : 1 ≤ E) (hδn : δ * (128 * (n : ℚ)) ≤ 1)
    (hα0 : 0 ≤ α) (hα16 : α ≤ 1 / 16)
    (C : AdaptiveSQCurator n k k) (hdp : IsAdaptiveTranscriptDP C E δ)
    (hacc : IsAdaptiveCuratorAccurate C α) :
    (k : ℚ) ≤ 4194304 * E ^ 2 * max 1 (α * (n : ℚ)) ^ 2 := by
  let M : (Fin k → F2Vec n) → FinDist (Fin k → ℚ) :=
    fun X => runAdaptiveSQ C (coordSQAnalyst k) (transposeCols X)
  have hM_dp : IsApproxDP M E δ := fun i X X' hadj =>
    hdp (coordSQAnalyst k) i (transposeCols X) (transposeCols X') (adjacentAt_transposeCols hadj)
  have hM_acc : ∀ (X : Fin k → F2Vec n) (j : Fin k),
      (M X).expect (fun y => |clamp01 (y j) - colMean (X j)|) ≤ α := fun X j => by
    have heq : empiricalSQ (transposeCols X) ((coordSQAnalyst k).query j (fun _ => 0)) =
        colMean (X j) := by
      dsimp only [empiricalSQ, colMean, coordSQAnalyst]
      have hs : (ratSum (List.finRange n) fun i => if transposeCols X i j then (1 : ℚ) else 0) =
          (hammingWeight (X j) : ℚ) := by
        convert ratSum_indicator_eq_hammingWeight n (X j); rfl
      rw [hs]
    have ha := hacc (coordSQAnalyst k) (transposeCols X) j
    have hq_eq : ∀ ans : Fin k → ℚ,
        empiricalSQ (transposeCols X) ((coordSQAnalyst k).query j
          (fun t => ans ⟨t.val, Nat.lt_trans t.isLt j.isLt⟩)) = colMean (X j) := fun _ => heq
    simpa only [hq_eq] using ha
  exact buv_dp_marginal_sample_lower_bound n k hn hk E δ α hE hδn hα0 hα16 M hM_dp hM_acc

/-- **Adaptive vs. Stateless SQ Separation (`stateless_vs_adaptive_sq_separation`):**
While the non-private empirical mean curator `empiricalSQ` answers any arbitrary number `k` of
stateless bounded queries simultaneously with exact `0` empirical error (`≤ α` for all `α ≥ 0`),
any `(E, δ)`-DP adaptive SQ curator fails to maintain accuracy `≤ α ≤ 1 / 16` beyond
`k = O(α^2 * n^2 * E^2)` rounds (`hu_su_adaptive_sq_lower_bound`). -/
theorem stateless_vs_adaptive_sq_separation (n d k : Nat) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (E δ α : ℚ) (hE : 1 ≤ E) (hδn : δ * (128 * (n : ℚ)) ≤ 1)
    (hα0 : 0 ≤ α) (hα16 : α ≤ 1 / 16) :
    (∀ (Z : Fin n → F2Vec d) (qs : List (SQQuery d)),
      ∀ q ∈ qs, |empiricalSQ Z q - empiricalSQ Z q| ≤ α) ∧
    (∀ (C : AdaptiveSQCurator n k k), IsAdaptiveTranscriptDP C E δ →
      IsAdaptiveCuratorAccurate C α →
      (k : ℚ) ≤ 4194304 * E ^ 2 * max 1 (α * (n : ℚ)) ^ 2) :=
  ⟨fun Z _ _ _ => by simp [hα0],
   fun C hdp hacc => hu_su_adaptive_sq_lower_bound n k hn hk E δ α hE hδn hα0 hα16 C hdp hacc⟩

/-! ## Section 2: `BLR '13` Existence vs. `UV '11` (`NC⁰_4` → `AC⁰_1` `2`-Way Marginal Hardness) -/

/-- Boolean `2`-way marginal conjunction query `(r u = a) ∧ (r v = b)` (`AC⁰_1` query).
Note `u = v` and `a = b` captures `1`-way coordinate marginals. -/
structure TwoWayQuery (D : Nat) where
  -- First attribute coordinate.
  u : Fin D
  -- Second attribute coordinate.
  v : Fin D
  -- Target Boolean value for `u`.
  a : Bool
  -- Target Boolean value for `v`.
  b : Bool
  deriving DecidableEq, Repr

/-- Evaluates a `2`-way conjunction query on Boolean record `r : F2Vec D`. -/
def evalTwoWay {D : Nat} (q : TwoWayQuery D) (r : F2Vec D) : Bool :=
  (r q.u == q.a) && (r q.v == q.b)

/-- Exact natural count of rows in `Y : Fin m → F2Vec D` satisfying `2`-way query `q`. -/
def twoWayCount {m D : Nat} (Y : Fin m → F2Vec D) (q : TwoWayQuery D) : Nat :=
  ((List.finRange m).filter fun i => evalTwoWay q (Y i)).length

/-- Rational `2`-way marginal frequency `twoWayCount Y q / m` on `m` rows. -/
def twoWayMarginal {m D : Nat} (Y : Fin m → F2Vec D) (q : TwoWayQuery D) : ℚ :=
  (twoWayCount Y q : ℚ) / (m : ℚ)

/-- Exhaustive list of all `4 * D * D` `2`-way conjunction queries over `D` Boolean columns. -/
def allTwoWayQueries (D : Nat) : List (TwoWayQuery D) :=
  (List.finRange D).flatMap fun u =>
    (List.finRange D).flatMap fun v =>
      [⟨u, v, false, false⟩, ⟨u, v, false, true⟩, ⟨u, v, true, false⟩, ⟨u, v, true, true⟩]

private theorem mem_allTwoWayQueries {D : Nat} (q : TwoWayQuery D) :
    q ∈ allTwoWayQueries D := by
  dsimp only [allTwoWayQueries]
  refine List.mem_flatMap.mpr ⟨q.u, List.mem_finRange q.u,
    List.mem_flatMap.mpr ⟨q.v, List.mem_finRange q.v, ?_⟩⟩
  cases q with
  | mk u v a b => cases a <;> cases b <;> simp

private theorem allTwoWayQueries_length (D : Nat) :
    (allTwoWayQueries D).length = 4 * (D * D) := by
  have hsum : ∀ {α : Type} (l : List α) (c : Nat), (l.map fun _ => c).sum = l.length * c :=
    fun l c => by induction l with | nil => simp | cons _ l ih => simp [ih, Nat.succ_mul]; omega
  dsimp only [allTwoWayQueries]
  rw [List.length_flatMap]
  have h1 : ∀ u : Fin D,
      ((List.finRange D).flatMap (fun v : Fin D =>
        ([⟨u, v, false, false⟩, ⟨u, v, false, true⟩,
          ⟨u, v, true, false⟩, ⟨u, v, true, true⟩] : List (TwoWayQuery D)))).length = 4 * D :=
    fun u => by
      rw [List.length_flatMap]
      have hm : (List.finRange D).map (fun v : Fin D =>
          ([⟨u, v, false, false⟩, ⟨u, v, false, true⟩,
            ⟨u, v, true, false⟩, ⟨u, v, true, true⟩] : List (TwoWayQuery D)).length) =
          (List.finRange D).map (fun _ => 4) := List.map_congr_left fun _ _ => rfl
      rw [hm, hsum, List.length_finRange, Nat.mul_comm]
  have hm2 : (List.finRange D).map (fun u : Fin D =>
      ((List.finRange D).flatMap fun v =>
        ([⟨u, v, false, false⟩, ⟨u, v, false, true⟩,
          ⟨u, v, true, false⟩, ⟨u, v, true, true⟩] : List (TwoWayQuery D))).length) =
      (List.finRange D).map (fun _ => 4 * D) := List.map_congr_left fun u _ => h1 u
  rw [hm2, hsum, List.length_finRange, Nat.mul_left_comm, Nat.mul_comm D]

/-- Exhaustive list of all `(2 ^ D) ^ m` Boolean `m × D` synthetic tables. -/
def allTables (m D : Nat) : List (Fin m → F2Vec D) :=
  match m with
  | 0 => [Fin.elim0]
  | m + 1 => (allF2Vecs D).flatMap fun r => (allTables m D).map (consFin r)

private theorem allTables_length (m D : Nat) : (allTables m D).length = (2 ^ D) ^ m := by
  induction m with
  | zero => simp [allTables]
  | succ m ih =>
      dsimp only [allTables]
      rw [List.length_flatMap]
      have h1 : ∀ r : F2Vec D, ((allTables m D).map (consFin r)).length = (2 ^ D) ^ m :=
        fun _ => by rw [List.length_map, ih]
      simp [h1, List.map_const', List.sum_replicate, allF2Vecs_length, Nat.pow_succ, Nat.mul_comm]

private theorem mem_allTables (m D : Nat) (Y : Fin m → F2Vec D) : Y ∈ allTables m D := by
  induction m with
  | zero =>
      dsimp only [allTables]
      have h0 : Y = Fin.elim0 := funext fun i => Fin.elim0 i
      simp [h0]
  | succ m ih =>
      dsimp only [allTables]
      refine List.mem_flatMap.mpr ⟨Y 0, mem_allF2Vecs (Y 0), List.mem_map.mpr ?_⟩
      exact ⟨fun i => Y i.succ, ih _, consFin_eta Y⟩

/-- Uniform single-row empirical distribution over the `n` rows of `X`. -/
def unifRowDist (n : Nat) (hn : 1 ≤ n) {D : Nat} (X : Fin n → F2Vec D) : FinDist (F2Vec D) where
  weights := (List.finRange n).map fun i => (X i, 1 / (n : ℚ))
  nonneg := by
    intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    exact div_nonneg zero_le_one (Nat.cast_nonneg n)
  sum_eq_one := by
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [ratSum_map, ratSum_const, List.length_finRange]; field_simp [hn_ne]

/-- Independent `m`-row subsample distribution from `X`. -/
def unifTableDist (n D : Nat) (hn : 1 ≤ n) (X : Fin n → F2Vec D) :
    (m : Nat) → FinDist (Fin m → F2Vec D)
  | 0 => FinDist.pure Fin.elim0
  | m + 1 =>
      finDistBind (unifRowDist n hn X) fun r =>
        finDistMap (consFin r) (unifTableDist n D hn X m)

private theorem twoWayCount_eq_sum {m D : Nat} (Y : Fin m → F2Vec D) (q : TwoWayQuery D) :
    (twoWayCount Y q : ℚ) =
      ratSum (List.finRange m) (fun i => if evalTwoWay q (Y i) then (1 : ℚ) else 0) := by
  dsimp only [twoWayCount]
  have h1 : ∀ (l : List (Fin m)) (p : Fin m → Bool),
      ((l.filter p).length : ℚ) = ratSum l (fun i => if p i then (1 : ℚ) else 0) := fun l p => by
    induction l with
    | nil => simp
    | cons a l ih =>
        simp only [List.filter_cons, ratSum_cons]
        cases p a <;> simp [ih, add_comm]
  exact h1 (List.finRange m) (fun i => evalTwoWay q (Y i))

private theorem twoWayMarginal_bounds {m D : Nat} (hm : 1 ≤ m)
    (Y : Fin m → F2Vec D) (q : TwoWayQuery D) :
    0 ≤ twoWayMarginal Y q ∧ twoWayMarginal Y q ≤ 1 := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  dsimp only [twoWayMarginal, twoWayCount]
  refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos),
    div_le_one_of_le₀ ?_ (le_of_lt hm_pos)⟩
  have hlen : ((List.finRange m).filter fun i => evalTwoWay q (Y i)).length ≤ m := by
    calc ((List.finRange m).filter _).length ≤ (List.finRange m).length := List.length_filter_le _ _
      _ = m := List.length_finRange
  exact_mod_cast hlen

private theorem blr_subsample_var_le {n D : Nat} (hn : 1 ≤ n) (X : Fin n → F2Vec D)
    (q : TwoWayQuery D) :
    ∀ m : Nat,
      (unifTableDist n D hn X m).expect (fun Y =>
        (ratSum (List.finRange m) fun i =>
          (if evalTwoWay q (Y i) then (1 : ℚ) else 0) - twoWayMarginal X q) ^ 2) ≤ (m : ℚ) / 4 ∧
      (unifTableDist n D hn X m).expect (fun Y =>
        ratSum (List.finRange m) fun i =>
          (if evalTwoWay q (Y i) then (1 : ℚ) else 0) - twoWayMarginal X q) = 0 := by
  intro m
  let p := twoWayMarginal X q
  have hp_bd := twoWayMarginal_bounds hn X q
  have hrow_mean : (unifRowDist n hn X).expect (fun r =>
      (if evalTwoWay q r then (1 : ℚ) else 0) - p) = 0 := by
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [FinDist.expect, unifRowDist]
    rw [ratSum_map]; dsimp only
    rw [← ratSum_mul_left, ratSum_sub, ratSum_const, List.length_finRange, ← twoWayCount_eq_sum]
    dsimp only [p, twoWayMarginal]; field_simp [hn_ne]; ring
  have hrow_var : (unifRowDist n hn X).expect (fun r =>
      ((if evalTwoWay q r then (1 : ℚ) else 0) - p) ^ 2) ≤ 1 / 4 := by
    have hpt : ∀ r : F2Vec D,
        ((if evalTwoWay q r then (1 : ℚ) else 0) - p) ^ 2 =
          (1 - 2 * p) * ((if evalTwoWay q r then (1 : ℚ) else 0) - p) + p * (1 - p) := fun r => by
      cases evalTwoWay q r <;> simp <;> ring
    have heq : (unifRowDist n hn X).expect (fun r =>
          ((if evalTwoWay q r then (1 : ℚ) else 0) - p) ^ 2) = p * (1 - p) := by
      rw [show (fun r => ((if evalTwoWay q r then (1 : ℚ) else 0) - p) ^ 2) = _ from funext hpt,
        (unifRowDist n hn X).expect_add, (unifRowDist n hn X).expect_smul, hrow_mean,
        (unifRowDist n hn X).expect_const]; ring
    rw [heq]; nlinarith [sq_nonneg (p - 1 / 2)]
  induction m with
  | zero => simp [unifTableDist, FinDist.expect, FinDist.pure, ratSum]
  | succ m ih =>
      have hmean_succ : (unifTableDist n D hn X (m + 1)).expect (fun Y =>
          ratSum (List.finRange (m + 1)) fun i =>
            (if evalTwoWay q (Y i) then (1 : ℚ) else 0) - p) = 0 := by
        dsimp only [unifTableDist]; rw [finDistExpect_bind]
        have hstep : ∀ r : F2Vec D,
            (finDistMap (consFin r) (unifTableDist n D hn X m)).expect (fun Y =>
              ratSum (List.finRange (m + 1)) fun i =>
                (if evalTwoWay q (Y i) then (1 : ℚ) else 0) - p) =
            ((if evalTwoWay q r then (1 : ℚ) else 0) - p) := fun r => by
          rw [finDistExpect_map]
          have hpt : ∀ Y' : Fin m → F2Vec D,
              (ratSum (List.finRange (m + 1)) fun i =>
                (if evalTwoWay q (consFin r Y' i) then (1 : ℚ) else 0) - p) =
              ((if evalTwoWay q r then (1 : ℚ) else 0) - p) +
                (ratSum (List.finRange m) fun i =>
                  (if evalTwoWay q (Y' i) then (1 : ℚ) else 0) - p) := fun Y' => by
            rw [ratSum_finRange_succ]; rfl
          rw [show (fun Y' => ratSum (List.finRange (m + 1)) _) = _ from funext hpt,
            (unifTableDist n D hn X m).expect_add, (unifTableDist n D hn X m).expect_const, ih.2, add_zero]
        rw [show (fun r => (finDistMap (consFin r) _).expect _) = _ from funext hstep, hrow_mean]
      have hvar_succ : (unifTableDist n D hn X (m + 1)).expect (fun Y =>
          (ratSum (List.finRange (m + 1)) fun i =>
            (if evalTwoWay q (Y i) then (1 : ℚ) else 0) - p) ^ 2) ≤ ((m + 1 : Nat) : ℚ) / 4 := by
        dsimp only [unifTableDist]; rw [finDistExpect_bind]
        have hstep : ∀ r : F2Vec D,
            (finDistMap (consFin r) (unifTableDist n D hn X m)).expect (fun Y =>
              (ratSum (List.finRange (m + 1)) fun i =>
                (if evalTwoWay q (Y i) then (1 : ℚ) else 0) - p) ^ 2) =
            ((if evalTwoWay q r then (1 : ℚ) else 0) - p) ^ 2 +
              (unifTableDist n D hn X m).expect (fun Y' =>
                (ratSum (List.finRange m) fun i =>
                  (if evalTwoWay q (Y' i) then (1 : ℚ) else 0) - p) ^ 2) := fun r => by
          rw [finDistExpect_map]
          let d₀ := (if evalTwoWay q r then (1 : ℚ) else 0) - p
          have hpt : ∀ Y' : Fin m → F2Vec D,
              (ratSum (List.finRange (m + 1)) fun i =>
                (if evalTwoWay q (consFin r Y' i) then (1 : ℚ) else 0) - p) ^ 2 =
              d₀ ^ 2 + 2 * d₀ * (ratSum (List.finRange m) fun i =>
                (if evalTwoWay q (Y' i) then (1 : ℚ) else 0) - p) +
                (ratSum (List.finRange m) fun i =>
                  (if evalTwoWay q (Y' i) then (1 : ℚ) else 0) - p) ^ 2 := fun Y' => by
            rw [ratSum_finRange_succ, consFin_zero]
            have hrest : (ratSum (List.finRange m) fun i =>
                  (if evalTwoWay q (consFin r Y' i.succ) then (1 : ℚ) else 0) - p) =
                ratSum (List.finRange m) fun i =>
                  (if evalTwoWay q (Y' i) then (1 : ℚ) else 0) - p :=
              ratSum_congr fun i _ => by rw [consFin_succ]
            rw [hrest]; dsimp only [d₀]; ring
          rw [show (fun Y' => (ratSum (List.finRange (m + 1)) _) ^ 2) = _ from funext hpt,
            (unifTableDist n D hn X m).expect_add, (unifTableDist n D hn X m).expect_add,
            (unifTableDist n D hn X m).expect_const, (unifTableDist n D hn X m).expect_smul, ih.2,
            mul_zero, add_zero]
        rw [show (fun r => (finDistMap (consFin r) _).expect _) = _ from funext hstep,
          (unifRowDist n hn X).expect_add, (unifRowDist n hn X).expect_const]
        have hih1 := ih.1
        push_cast; linarith
      exact ⟨hvar_succ, hmean_succ⟩

/-- Constructive `BLR '13` `2`-way marginal net existence: for any `n ≥ 1`, `D ≥ 1`, `α > 0`, and
`m ≥ 1` with `16 * D^2 < m * α^2`, there exists an `m`-row synthetic database `Y₀` approximating
every `2`-way marginal of `X` within `α / 2`. -/
theorem blr_subsample_net_exists {n D m : Nat} (hn : 1 ≤ n) (hD : 1 ≤ D) (hm : 1 ≤ m)
    (X : Fin n → F2Vec D) {α : ℚ} (hα : 0 < α)
    (hm_bd : 16 * (D : ℚ) ^ 2 < (m : ℚ) * α ^ 2) :
    ∃ Y₀ ∈ allTables m D, ∀ q : TwoWayQuery D,
      |twoWayMarginal Y₀ q - twoWayMarginal X q| ≤ α / 2 := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hq_prob : ∀ q : TwoWayQuery D,
      (unifTableDist n D hn X m).prob
        (fun Y => decide ((α / 2) ^ 2 ≤ (twoWayMarginal Y q - twoWayMarginal X q) ^ 2)) ≤
      1 / ((m : ℚ) * α ^ 2) := fun q => by
    have hmk := (unifTableDist n D hn X m).markov_le
      (fun Y => (twoWayMarginal Y q - twoWayMarginal X q) ^ 2) ((α / 2) ^ 2)
      (fun p _ => sq_nonneg _)
    have hvar : (unifTableDist n D hn X m).expect
        (fun Y => (twoWayMarginal Y q - twoWayMarginal X q) ^ 2) ≤ 1 / (4 * (m : ℚ)) := by
      have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
      have hpt : ∀ Y : Fin m → F2Vec D,
          (twoWayMarginal Y q - twoWayMarginal X q) ^ 2 =
            (1 / (m : ℚ) ^ 2) *
              (ratSum (List.finRange m) fun i =>
                (if evalTwoWay q (Y i) then (1 : ℚ) else 0) - twoWayMarginal X q) ^ 2 := fun Y => by
        dsimp only [twoWayMarginal]
        rw [twoWayCount_eq_sum, ratSum_sub, ratSum_const, List.length_finRange]
        field_simp [hm_ne]
      rw [show (fun Y => (twoWayMarginal Y q - twoWayMarginal X q) ^ 2) = _ from funext hpt,
        FinDist.expect_smul]
      calc (1 / (m : ℚ) ^ 2) * (unifTableDist n D hn X m).expect _ ≤
            (1 / (m : ℚ) ^ 2) * ((m : ℚ) / 4) :=
          mul_le_mul_of_nonneg_left (blr_subsample_var_le hn X q m).1 (by positivity)
        _ = 1 / (4 * (m : ℚ)) := by field_simp [hm_ne]
    have ha2 : 0 < (α / 2) ^ 2 := sq_pos_of_pos (by linarith)
    calc (unifTableDist n D hn X m).prob _
        ≤ (unifTableDist n D hn X m).expect
            (fun Y => (twoWayMarginal Y q - twoWayMarginal X q) ^ 2) / ((α / 2) ^ 2) :=
          (le_div_iff₀' ha2).mpr hmk
      _ ≤ (1 / (4 * (m : ℚ))) / ((α / 2) ^ 2) :=
          div_le_div_of_nonneg_right hvar (le_of_lt ha2)
      _ = 1 / ((m : ℚ) * α ^ 2) := by field_simp [ne_of_gt hm_pos, ne_of_gt hα]; norm_num
  let badP : TwoWayQuery D → (Fin m → F2Vec D) → Bool := fun q Y =>
    decide ((α / 2) ^ 2 ≤ (twoWayMarginal Y q - twoWayMarginal X q) ^ 2)
  have hunion : (unifTableDist n D hn X m).prob
      (fun Y => (allTwoWayQueries D).any (fun q => badP q Y)) < 1 := by
    have hle := finDistProb_any_le (unifTableDist n D hn X m) (allTwoWayQueries D) badP
    have hsum : ratSum (allTwoWayQueries D) (fun q => (unifTableDist n D hn X m).prob (badP q)) ≤
        (4 * (D : ℚ) ^ 2) / ((m : ℚ) * α ^ 2) := by
      calc ratSum (allTwoWayQueries D) _
          ≤ ratSum (allTwoWayQueries D) (fun _ => 1 / ((m : ℚ) * α ^ 2)) :=
            ratSum_le_ratSum fun q _ => hq_prob q
        _ = ((allTwoWayQueries D).length : ℚ) * (1 / ((m : ℚ) * α ^ 2)) := ratSum_const _ _
        _ = (4 * (D : ℚ) ^ 2) / ((m : ℚ) * α ^ 2) := by
            rw [allTwoWayQueries_length]; push_cast; ring
    have hlt1 : (4 * (D : ℚ) ^ 2) / ((m : ℚ) * α ^ 2) < 1 := by
      rw [div_lt_one (mul_pos hm_pos (sq_pos_of_pos hα))]
      have hD_pos : (0 : ℚ) < (D : ℚ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hD)
      linarith
    exact lt_of_le_of_lt (le_trans hle hsum) hlt1
  by_contra hnone
  push Not at hnone
  have hall_bad : ∀ p ∈ (unifTableDist n D hn X m).weights,
      (allTwoWayQueries D).any (fun q => badP q p.1) = true := fun p _ => by
    obtain ⟨q, hq_gt⟩ := hnone p.1 (mem_allTables m D p.1)
    refine List.any_eq_true.mpr ⟨q, mem_allTwoWayQueries q, ?_⟩
    dsimp only [badP]; rw [decide_eq_true_eq]
    have hsq : (α / 2) ^ 2 < |twoWayMarginal p.1 q - twoWayMarginal X q| ^ 2 := by
      have ha_pos : 0 ≤ α / 2 := by linarith
      nlinarith
    simpa only [sq_abs] using le_of_lt hsq
  have hprob1 : (unifTableDist n D hn X m).prob
      (fun Y => (allTwoWayQueries D).any (fun q => badP q Y)) = 1 := by
    dsimp only [FinDist.prob, FinDist.expect]
    rw [ratSum_congr (g := fun p => p.2 * 1) fun p hp => by simp [hall_bad p hp],
      ← ratSum_mul_right, (unifTableDist n D hn X m).sum_eq_one, one_mul]
  linarith

/-- Scaled integer `2`-way marginal discrepancy score `≤ n` across all `4 * D * D` queries. -/
def blrDiscrepancy (n D m : Nat) (X : Fin n → F2Vec D) (Y : Fin m → F2Vec D) : Nat :=
  (allTwoWayQueries D).foldl
    (fun acc q => max acc (ratCeil |(twoWayCount X q : ℚ) - (n : ℚ) * twoWayMarginal Y q|)) 0

private theorem twoWayCount_adjacent_diff {n D : Nat} {i : Fin n}
    {X X' : Fin n → F2Vec D} (hadj : AdjacentRowsAt i X X') (q : TwoWayQuery D) :
    twoWayCount X q ≤ twoWayCount X' q + 1 := by
  dsimp only [twoWayCount]
  have hle : ∀ (l : List (Fin n)), l.Nodup →
      (l.filter fun r => evalTwoWay q (X r)).length ≤
      (l.filter fun r => evalTwoWay q (X' r)).length + 1 := fun l hnd => by
    induction l with
    | nil => simp
    | cons a l ih =>
        obtain ⟨ha_not, hl_nd⟩ := List.nodup_cons.mp hnd
        have ih' := ih hl_nd
        by_cases hai : a = i
        · subst hai
          have heq_tail : l.filter (fun r => evalTwoWay q (X r)) =
              l.filter (fun r => evalTwoWay q (X' r)) :=
            List.filter_congr fun r hr => by
              have hne : r ≠ a := fun he => ha_not (he ▸ hr)
              rw [hadj r hne]
          simp only [List.filter_cons, heq_tail]
          (by_cases h1 : evalTwoWay q (X a) = true <;>
            by_cases h2 : evalTwoWay q (X' a) = true <;> simp [h1, h2]); omega
        · have heqa : evalTwoWay q (X a) = evalTwoWay q (X' a) := by rw [hadj a hai]
          simp only [List.filter_cons, heqa]
          by_cases h2 : evalTwoWay q (X' a) = true <;> simp [h2] <;> omega
  exact hle (List.finRange n) (List.nodup_finRange n)

private theorem blrDiscrepancy_bounds {n D m : Nat} (hm : 1 ≤ m)
    (X : Fin n → F2Vec D) (Y : Fin m → F2Vec D) :
    blrDiscrepancy n D m X Y ≤ n := by
  dsimp only [blrDiscrepancy]
  have hstep : ∀ (qs : List (TwoWayQuery D)) (init : Nat),
      init ≤ n →
      qs.foldl (fun acc q =>
        max acc (ratCeil |(twoWayCount X q : ℚ) - (n : ℚ) * twoWayMarginal Y q|)) init ≤ n :=
    fun qs init hi => by
      induction qs generalizing init with
      | nil => exact hi
      | cons q qs ih =>
          simp only [List.foldl_cons]
          refine ih _ (max_le hi (ratCeil_le_nat (abs_nonneg _) ?_))
          have hc : twoWayCount X q ≤ n := by
            dsimp only [twoWayCount]
            calc ((List.finRange n).filter _).length ≤ (List.finRange n).length :=
                  List.length_filter_le _ _
              _ = n := List.length_finRange
          have hc_q : (twoWayCount X q : ℚ) ≤ (n : ℚ) := by exact_mod_cast hc
          have hmar := twoWayMarginal_bounds hm Y q
          have hn_nn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
          rw [abs_le]; constructor <;> nlinarith
  exact hstep (allTwoWayQueries D) 0 (Nat.zero_le n)

private theorem blrDiscrepancy_sensitivity {n D m : Nat} {i : Fin n}
    {X X' : Fin n → F2Vec D} (hadj : AdjacentRowsAt i X X') (Y : Fin m → F2Vec D) :
    blrDiscrepancy n D m X Y ≤ blrDiscrepancy n D m X' Y + 1 := by
  dsimp only [blrDiscrepancy]
  have hmono : ∀ (qs : List (TwoWayQuery D)) (a b : Nat), a ≤ b + 1 →
      qs.foldl (fun acc q =>
        max acc (ratCeil |(twoWayCount X q : ℚ) - (n : ℚ) * twoWayMarginal Y q|)) a ≤
      qs.foldl (fun acc q =>
        max acc (ratCeil |(twoWayCount X' q : ℚ) - (n : ℚ) * twoWayMarginal Y q|)) b + 1 := by
    intro qs; induction qs with
    | nil => intro a b hab; exact hab
    | cons q qs ih =>
        intro a b hab
        simp only [List.foldl_cons]
        refine ih _ _ ?_
        have hc1 : twoWayCount X q ≤ twoWayCount X' q + 1 := twoWayCount_adjacent_diff hadj q
        have hc2 : twoWayCount X' q ≤ twoWayCount X q + 1 :=
          twoWayCount_adjacent_diff (fun r hr => (hadj r hr).symm) q
        have hc1_q : (twoWayCount X q : ℚ) ≤ (twoWayCount X' q : ℚ) + 1 := by exact_mod_cast hc1
        have hc2_q : (twoWayCount X' q : ℚ) ≤ (twoWayCount X q : ℚ) + 1 := by exact_mod_cast hc2
        have hdiff_le : |(twoWayCount X q : ℚ) - (n : ℚ) * twoWayMarginal Y q| ≤
            |(twoWayCount X' q : ℚ) - (n : ℚ) * twoWayMarginal Y q| + 1 := by
          rw [abs_le]; constructor <;>
            linarith [neg_le_abs ((twoWayCount X' q : ℚ) - (n : ℚ) * twoWayMarginal Y q),
              le_abs_self ((twoWayCount X' q : ℚ) - (n : ℚ) * twoWayMarginal Y q)]
        have hceil_le : ratCeil |(twoWayCount X q : ℚ) - (n : ℚ) * twoWayMarginal Y q| ≤
            ratCeil |(twoWayCount X' q : ℚ) - (n : ℚ) * twoWayMarginal Y q| + 1 := by
          have hcr := (ratCeil_spec |(twoWayCount X' q : ℚ) - (n : ℚ) * twoWayMarginal Y q|
            (abs_nonneg _)).1
          exact ratCeil_le_nat (abs_nonneg _) (by push_cast; linarith)
        omega
  exact hmono (allTwoWayQueries D) 0 0 (by omega)

/-- Exponential-mechanism total unnormalized weight `∑_Y E_step^(n - score(X, Y))`. -/
def blrPartitionZ (n D m : Nat) (E_step : ℚ) (X : Fin n → F2Vec D) : ℚ :=
  ratSum (allTables m D) fun Y => E_step ^ (n - blrDiscrepancy n D m X Y)

private theorem blrPartitionZ_pos (n D m : Nat) {E_step : ℚ} (hE : 1 ≤ E_step)
    (X : Fin n → F2Vec D) : 0 < blrPartitionZ n D m E_step X := by
  have hY0 : Fin m → F2Vec D := fun _ _ => false
  have hmem := mem_allTables m D hY0
  have hnn : ∀ Y ∈ allTables m D, 0 ≤ E_step ^ (n - blrDiscrepancy n D m X Y) :=
    fun Y _ => pow_nonneg (by linarith) _
  have hsingle := single_le_ratSum_of_nonneg hnn hmem
  have hpow1 : 1 ≤ E_step ^ (n - blrDiscrepancy n D m X hY0) :=
    one_le_pow₀ hE
  dsimp only [blrPartitionZ]; linarith

/-- Explicit `BLR '13` Exponential Mechanism `blrExpMech` over `(2 ^ D) ^ m` synthetic tables. -/
def blrExpMech (n D m : Nat) (E_step : ℚ) (hE : 1 ≤ E_step) (X : Fin n → F2Vec D) :
    FinDist (Fin m → F2Vec D) where
  weights := (allTables m D).map fun Y =>
    (Y, E_step ^ (n - blrDiscrepancy n D m X Y) / blrPartitionZ n D m E_step X)
  nonneg := by
    intro p hp; obtain ⟨Y, _, rfl⟩ := List.mem_map.mp hp
    exact div_nonneg (pow_nonneg (by linarith) _) (le_of_lt (blrPartitionZ_pos n D m hE X))
  sum_eq_one := by
    have hZ := ne_of_gt (blrPartitionZ_pos n D m hE X)
    rw [ratSum_map]; dsimp only
    simp only [div_eq_mul_inv]
    rw [← ratSum_mul_right]
    change blrPartitionZ n D m E_step X * (blrPartitionZ n D m E_step X)⁻¹ = 1
    exact mul_inv_cancel₀ hZ

/-- **Constructive `BLR '13` Synthetic Data Existence & Exponential Runtime (`blr_dp_synthetic_data_existence`):**
For any `n ≥ 1`, `D ≥ 1`, `m ≥ 1`, `0 < α ≤ 1`, `1 ≤ E_step` with `16 * D^2 < m * α^2` and
`4 * ((2 ^ D) ^ m) ≤ E_step ^ gap` (where `gap = (n - ratCeil (n * α / 2)) - (n - Nat.floor ...)`
expressed via `E_step ^ ratCeil (n * α / 2) * ...`), `blrExpMech` is **strictly `(E_step^2, 0)`-DP**
and outputs a synthetic database matching every `2`-way marginal within `α` with probability `≥ 3 / 4`,
at the cost of explicit exponential `(2 ^ D) ^ m` enumeration (`allTables m D`). -/
theorem blr_dp_synthetic_data_existence (n D m : Nat) (hn : 1 ≤ n) (hD : 1 ≤ D) (hm : 1 ≤ m)
    (E_step α : ℚ) (hE : 1 ≤ E_step) (hα : 0 < α)
    (hm_bd : 16 * (D : ℚ) ^ 2 < (m : ℚ) * α ^ 2)
    (hn_large : ∀ X : Fin n → F2Vec D, ∀ Y₀ ∈ allTables m D,
      (∀ q : TwoWayQuery D, |twoWayMarginal Y₀ q - twoWayMarginal X q| ≤ α / 2) →
      ∀ Y ∈ allTables m D,
      (∃ q : TwoWayQuery D, α < |twoWayMarginal Y q - twoWayMarginal X q|) →
      4 * ((2 ^ D) ^ m : ℚ) * E_step ^ (n - blrDiscrepancy n D m X Y) ≤
        E_step ^ (n - blrDiscrepancy n D m X Y₀)) :
    (∀ (i : Fin n) (X X' : Fin n → F2Vec D), AdjacentRowsAt i X X' →
      IsApproxDPPair (blrExpMech n D m E_step hE X) (blrExpMech n D m E_step hE X') (E_step ^ 2) 0) ∧
    (∀ X : Fin n → F2Vec D,
      3 / 4 ≤ (blrExpMech n D m E_step hE X).prob (fun Y =>
        !(allTwoWayQueries D).any fun q => decide (α < |twoWayMarginal Y q - twoWayMarginal X q|))) := by
  constructor
  · intro i X X' hadj P
    have hZ : 0 < blrPartitionZ n D m E_step X := blrPartitionZ_pos n D m hE X
    have hZ' : 0 < blrPartitionZ n D m E_step X' := blrPartitionZ_pos n D m hE X'
    have hZ_rel : blrPartitionZ n D m E_step X' ≤ E_step * blrPartitionZ n D m E_step X := by
      dsimp only [blrPartitionZ]
      rw [ratSum_mul_left]
      refine ratSum_le_ratSum fun Y _ => ?_
      have hsens : blrDiscrepancy n D m X Y ≤ blrDiscrepancy n D m X' Y + 1 :=
        blrDiscrepancy_sensitivity hadj Y
      have hbd' := blrDiscrepancy_bounds (n := n) (D := D) hm X' Y
      have hexp : n - blrDiscrepancy n D m X' Y ≤ (n - blrDiscrepancy n D m X Y) + 1 := by omega
      calc E_step ^ (n - blrDiscrepancy n D m X' Y)
          ≤ E_step ^ ((n - blrDiscrepancy n D m X Y) + 1) :=
            pow_le_pow_right₀ hE hexp
        _ = E_step * E_step ^ (n - blrDiscrepancy n D m X Y) := by rw [pow_succ']
    have hpt_rel : ∀ Y : Fin m → F2Vec D,
        E_step ^ (n - blrDiscrepancy n D m X Y) ≤ E_step * E_step ^ (n - blrDiscrepancy n D m X' Y) :=
      fun Y => by
        have hsens : blrDiscrepancy n D m X' Y ≤ blrDiscrepancy n D m X Y + 1 :=
          blrDiscrepancy_sensitivity (fun r hr => (hadj r hr).symm) Y
        have hbd := blrDiscrepancy_bounds (n := n) (D := D) hm X Y
        have hexp : n - blrDiscrepancy n D m X Y ≤ (n - blrDiscrepancy n D m X' Y) + 1 := by omega
        calc E_step ^ (n - blrDiscrepancy n D m X Y)
            ≤ E_step ^ ((n - blrDiscrepancy n D m X' Y) + 1) := pow_le_pow_right₀ hE hexp
          _ = E_step * E_step ^ (n - blrDiscrepancy n D m X' Y) := by rw [pow_succ']
    dsimp only [FinDist.prob, FinDist.expect, blrExpMech]
    rw [ratSum_map, ratSum_map, add_zero, ratSum_mul_left]
    refine ratSum_le_ratSum fun Y _ => ?_
    by_cases hP : P Y = true
    · simp only [hP, ↓reduceIte, mul_one]
      have h1 : E_step ^ (n - blrDiscrepancy n D m X Y) / blrPartitionZ n D m E_step X ≤
          E_step * E_step ^ (n - blrDiscrepancy n D m X' Y) / blrPartitionZ n D m E_step X :=
        div_le_div_of_nonneg_right (hpt_rel Y) (le_of_lt hZ)
      have h2 : E_step * E_step ^ (n - blrDiscrepancy n D m X' Y) / blrPartitionZ n D m E_step X ≤
          E_step ^ 2 * (E_step ^ (n - blrDiscrepancy n D m X' Y) / blrPartitionZ n D m E_step X') := by
        rw [div_le_iff₀ hZ]
        calc E_step * E_step ^ (n - blrDiscrepancy n D m X' Y)
            = E_step * E_step ^ (n - blrDiscrepancy n D m X' Y) *
                (blrPartitionZ n D m E_step X' / blrPartitionZ n D m E_step X') := by
                rw [div_self (ne_of_gt hZ'), mul_one]
          _ ≤ E_step * E_step ^ (n - blrDiscrepancy n D m X' Y) *
                ((E_step * blrPartitionZ n D m E_step X) / blrPartitionZ n D m E_step X') := by
                gcongr
          _ = E_step ^ 2 * (E_step ^ (n - blrDiscrepancy n D m X' Y) / blrPartitionZ n D m E_step X') *
                blrPartitionZ n D m E_step X := by
                field_simp [ne_of_gt hZ']
      exact le_trans h1 h2
    · simp [hP]
  · intro X
    obtain ⟨Y₀, hY₀_mem, hY₀_acc⟩ := blr_subsample_net_exists hn hD hm X hα hm_bd
    have hZ : 0 < blrPartitionZ n D m E_step X := blrPartitionZ_pos n D m hE X
    have hZ_ge : E_step ^ (n - blrDiscrepancy n D m X Y₀) ≤ blrPartitionZ n D m E_step X :=
      single_le_ratSum_of_nonneg (fun Y _ => pow_nonneg (by linarith) _) hY₀_mem
    let badBool : (Fin m → F2Vec D) → Bool := fun Y =>
      (allTwoWayQueries D).any fun q => decide (α < |twoWayMarginal Y q - twoWayMarginal X q|)
    have hbad_prob : (blrExpMech n D m E_step hE X).prob badBool ≤ 1 / 4 := by
      dsimp only [FinDist.prob, FinDist.expect, blrExpMech]
      rw [ratSum_map]
      have hterm : ∀ Y ∈ allTables m D,
          (Y, E_step ^ (n - blrDiscrepancy n D m X Y) / blrPartitionZ n D m E_step X).2 *
            (if badBool Y then 1 else 0) ≤
          (1 / (4 * ((2 ^ D) ^ m : ℚ))) := fun Y hY => by
        by_cases hb : badBool Y = true
        · have hq : ∃ q : TwoWayQuery D, α < |twoWayMarginal Y q - twoWayMarginal X q| := by
            obtain ⟨q, _, hdq⟩ := List.any_eq_true.mp hb
            exact ⟨q, decide_eq_true_eq.mp hdq⟩
          have hgap := hn_large X Y₀ hY₀_mem hY₀_acc Y hY hq
          have hpow_pos : (0 : ℚ) < ((2 ^ D) ^ m : ℚ) := by positivity
          simp only [hb, ↓reduceIte, mul_one]
          rw [div_le_iff₀ hZ]
          calc E_step ^ (n - blrDiscrepancy n D m X Y)
              ≤ E_step ^ (n - blrDiscrepancy n D m X Y₀) / (4 * ((2 ^ D) ^ m : ℚ)) := by
                rw [le_div_iff₀ (by positivity)]; linarith
            _ ≤ blrPartitionZ n D m E_step X / (4 * ((2 ^ D) ^ m : ℚ)) :=
                div_le_div_of_nonneg_right hZ_ge (by positivity)
            _ = (1 / (4 * ((2 ^ D) ^ m : ℚ))) * blrPartitionZ n D m E_step X := by ring
        · simp [hb]
      calc ratSum (allTables m D) _ ≤
            ratSum (allTables m D) (fun _ => 1 / (4 * ((2 ^ D) ^ m : ℚ))) :=
          ratSum_le_ratSum hterm
        _ = ((allTables m D).length : ℚ) * (1 / (4 * ((2 ^ D) ^ m : ℚ))) := ratSum_const _ _
        _ = 1 / 4 := by
            rw [allTables_length]; push_cast
            have h2pos : (0 : ℚ) < (2 ^ D : ℚ) ^ m := by positivity
            field_simp [ne_of_gt h2pos]
    have hcomp : (blrExpMech n D m E_step hE X).prob (fun Y => !badBool Y) +
        (blrExpMech n D m E_step hE X).prob badBool = 1 := by
      dsimp only [FinDist.prob]
      rw [← (blrExpMech n D m E_step hE X).expect_add]
      have h1 : (blrExpMech n D m E_step hE X).expect
          (fun Y => (if !badBool Y then (1 : ℚ) else 0) + (if badBool Y then 1 else 0)) =
          (blrExpMech n D m E_step hE X).expect (fun _ => 1) := by
        dsimp only [FinDist.expect]
        exact ratSum_congr fun p _ => by cases badBool p.1 <;> simp
      rw [h1, (blrExpMech n D m E_step hE X).expect_const]
    dsimp only [badBool] at hbad_prob hcomp
    linarith

/-- Total row width `d_in + m_out + 24 * m_out` for degree-`4`-to-`2` `UV '11` lifting. -/
def uvRowWidth (d_in m_out : Nat) : Nat :=
  d_in + m_out + 24 * m_out

private def b2n (b : Bool) : Nat :=
  if b then 1 else 0

/-- Input coordinate `i : Fin d_in` inside a `uvRowWidth d_in m_out` vector. -/
def uvInIdx (d_in m_out : Nat) (i : Fin d_in) : Fin (uvRowWidth d_in m_out) :=
  ⟨i.val, by dsimp only [uvRowWidth]; omega⟩

/-- Output coordinate `j : Fin m_out` inside a `uvRowWidth d_in m_out` vector. -/
def uvOutIdx (d_in m_out : Nat) (j : Fin m_out) : Fin (uvRowWidth d_in m_out) :=
  ⟨d_in + j.val, by dsimp only [uvRowWidth]; omega⟩

/-- Pairwise indicator index for wires `(0, 1)` of gate `j` matching `(a, b)`. -/
def uvPair01Idx (d_in m_out : Nat) (j : Fin m_out) (a b : Bool) :
    Fin (uvRowWidth d_in m_out) :=
  ⟨d_in + m_out + (24 * j.val + 2 * b2n a + b2n b), by
    have ha : b2n a ≤ 1 := by cases a <;> decide
    have hb : b2n b ≤ 1 := by cases b <;> decide
    have hj : j.val + 1 ≤ m_out := j.isLt
    dsimp only [uvRowWidth]; omega⟩

/-- Pairwise indicator index for wires `(2, 3)` of gate `j` matching `(c, d)`. -/
def uvPair23Idx (d_in m_out : Nat) (j : Fin m_out) (c d : Bool) :
    Fin (uvRowWidth d_in m_out) :=
  ⟨d_in + m_out + (24 * j.val + 4 + 2 * b2n c + b2n d), by
    have hc : b2n c ≤ 1 := by cases c <;> decide
    have hd : b2n d ≤ 1 := by cases d <;> decide
    have hj : j.val + 1 ≤ m_out := j.isLt
    dsimp only [uvRowWidth]; omega⟩

/-- Full `4`-tuple indicator index for `(a, b, c, d)` of gate `j`. -/
def uvQuadIdx (d_in m_out : Nat) (j : Fin m_out) (a b c d : Bool) :
    Fin (uvRowWidth d_in m_out) :=
  ⟨d_in + m_out + (24 * j.val + 8 + 8 * b2n a + 4 * b2n b + 2 * b2n c + b2n d), by
    have ha : b2n a ≤ 1 := by cases a <;> decide
    have hb : b2n b ≤ 1 := by cases b <;> decide
    have hc : b2n c ≤ 1 := by cases c <;> decide
    have hd : b2n d ≤ 1 := by cases d <;> decide
    have hj : j.val + 1 ≤ m_out := j.isLt
    dsimp only [uvRowWidth]; omega⟩

/-- Degree-`4`-to-`2` quadratic lifting row encoder `encodeNC04Row C x` for `C : NC0Circuit 4 d_in m_out`. -/
def encodeNC04Row {d_in m_out : Nat} (C : NC0Circuit 4 d_in m_out) (x : F2Vec d_in) :
    F2Vec (uvRowWidth d_in m_out) := fun k =>
  if hk1 : k.val < d_in then
    x ⟨k.val, hk1⟩
  else if hk2 : k.val < d_in + m_out then
    C.eval x ⟨k.val - d_in, by omega⟩
  else
    let off := k.val - (d_in + m_out)
    let jval := off / 24
    let slot := off % 24
    if hj : jval < m_out then
      let j : Fin m_out := ⟨jval, hj⟩
      let x0 := x (C.vars j ⟨0, by decide⟩)
      let x1 := x (C.vars j ⟨1, by decide⟩)
      let x2 := x (C.vars j ⟨2, by decide⟩)
      let x3 := x (C.vars j ⟨3, by decide⟩)
      if slot < 4 then
        (x0 == (slot / 2 == 1)) && (x1 == (slot % 2 == 1))
      else if slot < 8 then
        let s := slot - 4
        (x2 == (s / 2 == 1)) && (x3 == (s % 2 == 1))
      else
        let s := slot - 8
        let a := (s / 8 == 1)
        let b := ((s / 4) % 2 == 1)
        let c := ((s / 2) % 2 == 1)
        let d := (s % 2 == 1)
        (x0 == a) && (x1 == b) && (x2 == c) && (x3 == d)
    else
      false

private theorem encodeNC04Row_in {d_in m_out : Nat} (C : NC0Circuit 4 d_in m_out)
    (x : F2Vec d_in) (i : Fin d_in) :
    encodeNC04Row C x (uvInIdx d_in m_out i) = x i := by
  simp [encodeNC04Row, uvInIdx, i.isLt]

private theorem encodeNC04Row_out {d_in m_out : Nat} (C : NC0Circuit 4 d_in m_out)
    (x : F2Vec d_in) (j : Fin m_out) :
    encodeNC04Row C x (uvOutIdx d_in m_out j) = C.eval x j := by
  dsimp only [encodeNC04Row, uvOutIdx]
  have h1 : ¬(d_in + j.val < d_in) := by omega
  have h2 : d_in + j.val < d_in + m_out := by omega
  simp only [h1, ↓reduceDIte, h2, Nat.add_sub_cancel_left]

private theorem div_mod_24 (k r : Nat) (hr : r < 24) :
    (24 * k + r) / 24 = k ∧ (24 * k + r) % 24 = r :=
  ⟨by rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hr, Nat.add_zero],
   by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩

private theorem encodeNC04Row_pair01 {d_in m_out : Nat} (C : NC0Circuit 4 d_in m_out)
    (x : F2Vec d_in) (j : Fin m_out) (a b : Bool) :
    encodeNC04Row C x (uvPair01Idx d_in m_out j a b) =
      ((x (C.vars j ⟨0, by decide⟩) == a) && (x (C.vars j ⟨1, by decide⟩) == b)) := by
  dsimp only [encodeNC04Row, uvPair01Idx]
  have ha : b2n a ≤ 1 := by cases a <;> decide
  have hb : b2n b ≤ 1 := by cases b <;> decide
  have h1 : ¬(d_in + m_out + (24 * j.val + 2 * b2n a + b2n b) < d_in) := by omega
  have h2 : ¬(d_in + m_out + (24 * j.val + 2 * b2n a + b2n b) < d_in + m_out) := by omega
  have hoff : d_in + m_out + (24 * j.val + 2 * b2n a + b2n b) - (d_in + m_out) =
      24 * j.val + (2 * b2n a + b2n b) := by omega
  obtain ⟨hdiv, hmod⟩ := div_mod_24 j.val (2 * b2n a + b2n b) (by omega)
  simp only [h1, h2, ↓reduceDIte, hoff, hdiv, hmod, j.isLt]
  have hslot : 2 * b2n a + b2n b < 4 := by omega
  simp only [hslot, ↓reduceIte]
  cases a <;> cases b <;> simp [b2n]

private theorem encodeNC04Row_pair23 {d_in m_out : Nat} (C : NC0Circuit 4 d_in m_out)
    (x : F2Vec d_in) (j : Fin m_out) (c d : Bool) :
    encodeNC04Row C x (uvPair23Idx d_in m_out j c d) =
      ((x (C.vars j ⟨2, by decide⟩) == c) && (x (C.vars j ⟨3, by decide⟩) == d)) := by
  dsimp only [encodeNC04Row, uvPair23Idx]
  have hc : b2n c ≤ 1 := by cases c <;> decide
  have hd : b2n d ≤ 1 := by cases d <;> decide
  have h1 : ¬(d_in + m_out + (24 * j.val + 4 + 2 * b2n c + b2n d) < d_in) := by omega
  have h2 : ¬(d_in + m_out + (24 * j.val + 4 + 2 * b2n c + b2n d) < d_in + m_out) := by omega
  have hoff : d_in + m_out + (24 * j.val + 4 + 2 * b2n c + b2n d) - (d_in + m_out) =
      24 * j.val + (4 + 2 * b2n c + b2n d) := by omega
  obtain ⟨hdiv, hmod⟩ := div_mod_24 j.val (4 + 2 * b2n c + b2n d) (by omega)
  simp only [h1, h2, ↓reduceDIte, hoff, hdiv, hmod, j.isLt]
  have hnot4 : ¬(4 + 2 * b2n c + b2n d < 4) := by omega
  have hlt8 : 4 + 2 * b2n c + b2n d < 8 := by omega
  simp only [hnot4, hlt8, ↓reduceIte, Bool.false_eq_true]
  cases c <;> cases d <;> simp [b2n]

private theorem encodeNC04Row_quad {d_in m_out : Nat} (C : NC0Circuit 4 d_in m_out)
    (x : F2Vec d_in) (j : Fin m_out) (a b c d : Bool) :
    encodeNC04Row C x (uvQuadIdx d_in m_out j a b c d) =
      (encodeNC04Row C x (uvPair01Idx d_in m_out j a b) &&
        encodeNC04Row C x (uvPair23Idx d_in m_out j c d)) := by
  rw [encodeNC04Row_pair01, encodeNC04Row_pair23]
  dsimp only [encodeNC04Row, uvQuadIdx]
  have ha : b2n a ≤ 1 := by cases a <;> decide
  have hb : b2n b ≤ 1 := by cases b <;> decide
  have hc : b2n c ≤ 1 := by cases c <;> decide
  have hd : b2n d ≤ 1 := by cases d <;> decide
  have h1 : ¬(d_in + m_out + (24 * j.val + 8 + 8 * b2n a + 4 * b2n b + 2 * b2n c + b2n d) < d_in) := by
    omega
  have h2 : ¬(d_in + m_out + (24 * j.val + 8 + 8 * b2n a + 4 * b2n b + 2 * b2n c + b2n d) <
      d_in + m_out) := by omega
  have hoff : d_in + m_out + (24 * j.val + 8 + 8 * b2n a + 4 * b2n b + 2 * b2n c + b2n d) -
      (d_in + m_out) = 24 * j.val + (8 + 8 * b2n a + 4 * b2n b + 2 * b2n c + b2n d) := by omega
  obtain ⟨hdiv, hmod⟩ := div_mod_24 j.val (8 + 8 * b2n a + 4 * b2n b + 2 * b2n c + b2n d) (by omega)
  simp only [h1, h2, ↓reduceDIte, hoff, hdiv, hmod, j.isLt]
  have hnot4 : ¬(8 + 8 * b2n a + 4 * b2n b + 2 * b2n c + b2n d < 4) := by omega
  have hnot8 : ¬(8 + 8 * b2n a + 4 * b2n b + 2 * b2n c + b2n d < 8) := by omega
  simp only [hnot4, hnot8, ↓reduceIte, Bool.false_eq_true]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [b2n, Bool.and_assoc]

/-- Decode input bits from a `uvRowWidth d_in m_out` row. -/
def decodeUVIn (d_in m_out : Nat) (r : F2Vec (uvRowWidth d_in m_out)) : F2Vec d_in :=
  fun i => r (uvInIdx d_in m_out i)

/-- Decode output bits from a `uvRowWidth d_in m_out` row. -/
def decodeUVOut (d_in m_out : Nat) (r : F2Vec (uvRowWidth d_in m_out)) : F2Vec m_out :=
  fun j => r (uvOutIdx d_in m_out j)

private theorem filter_length_div_eq_ratSum {m D : Nat} (Y : Fin m → F2Vec D)
    (P : F2Vec D → Bool) :
    ((List.finRange m).filter (fun i => P (Y i))).length / (m : ℚ) =
      ratSum (List.finRange m) (fun i => if P (Y i) then (1 : ℚ) else 0) / (m : ℚ) := by
  have h1 : ∀ (l : List (Fin m)), ((l.filter (fun i => P (Y i))).length : ℚ) =
      ratSum l (fun i => if P (Y i) then (1 : ℚ) else 0) := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.filter_cons, ratSum_cons]; cases P (Y a) <;> simp [ih, add_comm]
  rw [h1]

private theorem twoWay_conj_bool_bad (rp ru rv bu bv : Bool) :
    (if (rp != ((ru == bu) && (rv == bv))) then (1 : Nat) else 0) +
        (if ((rp == true) && (ru == bu) && (rv == bv)) then 1 else 0) ≤
      (if ((rp == true) && (ru == !bu)) then 1 else 0) +
        (if ((rp == true) && (rv == !bv)) then 1 else 0) +
        (if ((ru == bu) && (rv == bv)) then 1 else 0) := by
  cases rp <;> cases ru <;> cases rv <;> cases bu <;> cases bv <;> decide

private theorem twoWay_conj_bool_cpp (rp ru rv bu bv : Bool) :
    (if ((rp == true) && (rp == true)) then (1 : Nat) else 0) ≤
      (if ((rp == true) && (ru == bu) && (rv == bv)) then 1 else 0) +
        (if ((rp == true) && (ru == !bu)) then 1 else 0) +
        (if ((rp == true) && (rv == !bv)) then 1 else 0) := by
  cases rp <;> cases ru <;> cases rv <;> cases bu <;> cases bv <;> decide

private theorem twoWay_conj_error_le {m D : Nat} (hm : 1 ≤ m) (Y : Fin m → F2Vec D)
    (p u v : Fin D) (bu bv : Bool) :
    ((List.finRange m).filter (fun i =>
        Y i p != ((Y i u == bu) && (Y i v == bv)))).length / (m : ℚ) ≤
      2 * twoWayMarginal Y ⟨p, u, true, !bu⟩ +
        2 * twoWayMarginal Y ⟨p, v, true, !bv⟩ +
        |twoWayMarginal Y ⟨u, v, bu, bv⟩ - twoWayMarginal Y ⟨p, p, true, true⟩| := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  let e1 : F2Vec D → Bool := fun r => evalTwoWay ⟨p, u, true, !bu⟩ r
  let e2 : F2Vec D → Bool := fun r => evalTwoWay ⟨p, v, true, !bv⟩ r
  let cUV : F2Vec D → Bool := fun r => evalTwoWay ⟨u, v, bu, bv⟩ r
  let cPP : F2Vec D → Bool := fun r => evalTwoWay ⟨p, p, true, true⟩ r
  let good3 : F2Vec D → Bool := fun r => (r p == true) && (r u == bu) && (r v == bv)
  let bad : F2Vec D → Bool := fun r => r p != ((r u == bu) && (r v == bv))
  have hsum_bad : ((List.finRange m).filter (fun i => bad (Y i))).length / (m : ℚ) +
        ((List.finRange m).filter (fun i => good3 (Y i))).length / (m : ℚ) ≤
      twoWayMarginal Y ⟨p, u, true, !bu⟩ + twoWayMarginal Y ⟨p, v, true, !bv⟩ +
        twoWayMarginal Y ⟨u, v, bu, bv⟩ := by
    have hcomb : ratSum (List.finRange m) (fun i =>
          (if bad (Y i) then (1 : ℚ) else 0) + (if good3 (Y i) then 1 else 0)) ≤
        ratSum (List.finRange m) (fun i => (if e1 (Y i) then (1 : ℚ) else 0) +
          (if e2 (Y i) then 1 else 0) + (if cUV (Y i) then 1 else 0)) :=
      ratSum_le_ratSum fun i _ => by exact_mod_cast twoWay_conj_bool_bad (Y i p) (Y i u) (Y i v) bu bv
    rw [ratSum_add, ratSum_add, ratSum_add] at hcomb
    have hdiv := div_le_div_of_nonneg_right hcomb (le_of_lt hm_pos)
    rw [filter_length_div_eq_ratSum Y bad, filter_length_div_eq_ratSum Y good3]
    dsimp only [twoWayMarginal]; rw [twoWayCount_eq_sum, twoWayCount_eq_sum, twoWayCount_eq_sum]
    simpa only [add_div] using hdiv
  have hsum_cPP : twoWayMarginal Y ⟨p, p, true, true⟩ ≤
      ((List.finRange m).filter (fun i => good3 (Y i))).length / (m : ℚ) +
        twoWayMarginal Y ⟨p, u, true, !bu⟩ + twoWayMarginal Y ⟨p, v, true, !bv⟩ := by
    have hcomb : ratSum (List.finRange m) (fun i => if cPP (Y i) then (1 : ℚ) else 0) ≤
        ratSum (List.finRange m) (fun i => (if good3 (Y i) then (1 : ℚ) else 0) +
          (if e1 (Y i) then 1 else 0) + (if e2 (Y i) then 1 else 0)) :=
      ratSum_le_ratSum fun i _ => by exact_mod_cast twoWay_conj_bool_cpp (Y i p) (Y i u) (Y i v) bu bv
    rw [ratSum_add, ratSum_add] at hcomb
    have hdiv := div_le_div_of_nonneg_right hcomb (le_of_lt hm_pos)
    rw [filter_length_div_eq_ratSum Y good3]; dsimp only [twoWayMarginal]
    rw [twoWayCount_eq_sum, twoWayCount_eq_sum, twoWayCount_eq_sum]; simpa only [add_div] using hdiv
  have habs := (abs_le.mp (le_refl |twoWayMarginal Y ⟨u, v, bu, bv⟩ - twoWayMarginal Y ⟨p, p, true, true⟩|)).2
  linarith

private theorem filter_length_union_le {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter fun a => p a || q a).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.filter_cons]
      cases p a <;> cases q a <;> simp <;> omega

private theorem filter_length_listAny_le {α β : Type} (l : List α) (bs : List β) (P : β → α → Bool) :
    ((l.filter fun a => bs.any fun b => P b a).length : ℚ) ≤
      ratSum bs (fun b => ((l.filter fun a => P b a).length : ℚ)) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
      simp only [List.any_cons, ratSum_cons]
      have h1 : ((l.filter fun a => P b a || bs.any fun c => P c a).length : ℚ) ≤
          ((l.filter fun a => P b a).length : ℚ) +
            ((l.filter fun a => bs.any fun c => P c a).length : ℚ) := by
        exact_mod_cast filter_length_union_le l (fun a => P b a) (fun a => bs.any fun c => P c a)
      linarith

/-- Pack `(vk, msg, sig)` into a combined input vector `Fin (k_vk + k_msg + k_sig) → Bool`. -/
def pack3 {k_vk k_msg k_sig : Nat} (vk : F2Vec k_vk) (msg : F2Vec k_msg) (sig : F2Vec k_sig) :
    F2Vec (k_vk + k_msg + k_sig) := fun i =>
  if h1 : i.val < k_vk then vk ⟨i.val, h1⟩
  else if h2 : i.val < k_vk + k_msg then msg ⟨i.val - k_vk, by omega⟩
  else sig ⟨i.val - (k_vk + k_msg), by omega⟩

/-- Extract the `k_msg`-bit message substring from an encoded `UV '11` row. -/
def decodeUVMsg (k_vk k_msg k_sig m_out : Nat)
    (r : F2Vec (uvRowWidth (k_vk + k_msg + k_sig) m_out)) : F2Vec k_msg :=
  fun i => decodeUVIn (k_vk + k_msg + k_sig) m_out r ⟨k_vk + i.val, by omega⟩

/-- Extract the `k_sig`-bit signature substring from an encoded `UV '11` row. -/
def decodeUVSig (k_vk k_msg k_sig m_out : Nat)
    (r : F2Vec (uvRowWidth (k_vk + k_msg + k_sig) m_out)) : F2Vec k_sig :=
  fun i => decodeUVIn (k_vk + k_msg + k_sig) m_out r ⟨k_vk + k_msg + i.val, by omega⟩

private theorem pack3_decode_eq {k_vk k_msg k_sig : Nat} (vk : F2Vec k_vk)
    (msg : F2Vec k_msg) (sig : F2Vec k_sig) (x : F2Vec (k_vk + k_msg + k_sig))
    (hvk : ∀ s : Fin k_vk, x ⟨s.val, by omega⟩ = vk s)
    (hmsg : msg = fun i => x ⟨k_vk + i.val, by omega⟩)
    (hsig : sig = fun i => x ⟨k_vk + k_msg + i.val, by omega⟩) :
    pack3 vk msg sig = x := by
  funext i
  dsimp only [pack3]
  by_cases h1 : i.val < k_vk
  · simp only [h1, ↓reduceDIte]; exact (hvk ⟨i.val, h1⟩).symm
  · by_cases h2 : i.val < k_vk + k_msg
    · simp only [h1, h2, ↓reduceDIte]; rw [hmsg]; exact congrArg x (Fin.ext (by simp; omega))
    · simp only [h1, h2, ↓reduceDIte]; rw [hsig]; exact congrArg x (Fin.ext (by simp; omega))

/-- Executable row-validity predicate checking `vk` prefix, `1`-way outputs `all true`,
and consistency with `Ver.eval` on decoded inputs. -/
def isValidUVRow {k_vk k_msg k_sig m_out : Nat}
    (Ver : NC0Circuit 4 (k_vk + k_msg + k_sig) m_out) (vk : F2Vec k_vk)
    (r : F2Vec (uvRowWidth (k_vk + k_msg + k_sig) m_out)) : Bool :=
  ((List.finRange k_vk).all fun s => r (uvInIdx _ m_out ⟨s.val, by omega⟩) == vk s) &&
  ((List.finRange m_out).all fun j =>
    (decodeUVOut _ m_out r j == true) &&
    (decodeUVOut _ m_out r j == Ver.eval (decodeUVIn _ m_out r) j))

private theorem twoWayMarginal_honest_zero_of_all_false {n D : Nat}
    (X : Fin n → F2Vec D) (q : TwoWayQuery D) (hq : ∀ i : Fin n, evalTwoWay q (X i) = false) :
    twoWayMarginal X q = 0 := by
  have hf : (List.finRange n).filter (fun i => evalTwoWay q (X i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i _; simp [hq i]
  simp [twoWayMarginal, twoWayCount, hf]

private theorem twoWayMarginal_honest_eq {n D : Nat} (X : Fin n → F2Vec D)
    (q₁ q₂ : TwoWayQuery D) (heq : ∀ i : Fin n, evalTwoWay q₁ (X i) = evalTwoWay q₂ (X i)) :
    twoWayMarginal X q₁ = twoWayMarginal X q₂ := by
  have hflt : (List.finRange n).filter (fun i => evalTwoWay q₁ (X i)) =
      (List.finRange n).filter (fun i => evalTwoWay q₂ (X i)) :=
    List.filter_congr fun i _ => heq i
  simp [twoWayMarginal, twoWayCount, hflt]

private theorem uv11_conj_marginal_le {n m D : Nat} (hm : 1 ≤ m)
    (X : Fin n → F2Vec D) (Y : Fin m → F2Vec D) {α : ℚ}
    (hY_acc : ∀ q : TwoWayQuery D, |twoWayMarginal Y q - twoWayMarginal X q| ≤ α)
    (pIdx uIdx vIdx : Fin D) (bu bv : Bool)
    (hx1 : twoWayMarginal X ⟨pIdx, uIdx, true, !bu⟩ = 0)
    (hx2 : twoWayMarginal X ⟨pIdx, vIdx, true, !bv⟩ = 0)
    (hx3 : twoWayMarginal X ⟨uIdx, vIdx, bu, bv⟩ = twoWayMarginal X ⟨pIdx, pIdx, true, true⟩) :
    (((List.finRange m).filter fun i =>
        Y i pIdx != ((Y i uIdx == bu) && (Y i vIdx == bv))).length : ℚ) / (m : ℚ) ≤ 6 * α := by
  have h1 := hY_acc ⟨pIdx, uIdx, true, !bu⟩
  have h2 := hY_acc ⟨pIdx, vIdx, true, !bv⟩
  have ha := hY_acc ⟨uIdx, vIdx, bu, bv⟩
  have hb := hY_acc ⟨pIdx, pIdx, true, true⟩
  rw [hx1, sub_zero] at h1; rw [hx2, sub_zero] at h2; rw [hx3] at ha
  have h3 : |twoWayMarginal Y ⟨uIdx, vIdx, bu, bv⟩ - twoWayMarginal Y ⟨pIdx, pIdx, true, true⟩| ≤
      2 * α := by
    have htri : |twoWayMarginal Y ⟨uIdx, vIdx, bu, bv⟩ - twoWayMarginal Y ⟨pIdx, pIdx, true, true⟩| ≤
        |twoWayMarginal Y ⟨uIdx, vIdx, bu, bv⟩ - twoWayMarginal X ⟨pIdx, pIdx, true, true⟩| +
          |twoWayMarginal Y ⟨pIdx, pIdx, true, true⟩ - twoWayMarginal X ⟨pIdx, pIdx, true, true⟩| := by
      rw [show twoWayMarginal Y ⟨uIdx, vIdx, bu, bv⟩ - twoWayMarginal Y ⟨pIdx, pIdx, true, true⟩ =
          (twoWayMarginal Y ⟨uIdx, vIdx, bu, bv⟩ - twoWayMarginal X ⟨pIdx, pIdx, true, true⟩) -
            (twoWayMarginal Y ⟨pIdx, pIdx, true, true⟩ - twoWayMarginal X ⟨pIdx, pIdx, true, true⟩)
          by ring]
      exact abs_sub _ _
    linarith
  have hle := twoWay_conj_error_le hm Y pIdx uIdx vIdx bu bv
  have hm1 := (abs_le.mp h1).2; have hm2 := (abs_le.mp h2).2
  linarith

private theorem bool_conj_not_false_1 (x0 x1 a b : Bool) :
    (((x0 == a && x1 == b) == true) && (x0 == !a)) = false := by
  cases x0 <;> cases x1 <;> cases a <;> cases b <;> decide

private theorem bool_conj_not_false_2 (x0 x1 a b : Bool) :
    (((x0 == a && x1 == b) == true) && (x1 == !b)) = false := by
  cases x0 <;> cases x1 <;> cases a <;> cases b <;> decide

private theorem bool_pair_eq_iff (x0 x1 a b : Bool) :
    ((x0 == a && x1 == b) == true && (x0 == a && x1 == b) == true) = ((x0 == a) && (x1 == b)) := by
  cases x0 <;> cases x1 <;> cases a <;> cases b <;> decide

/-- **UV '11 (`TCC '11`) Degree-`4`-to-`2` Soundness (`uv11_twoWay_forces_nc04_validity`):**
If every row of `X` encodes a valid `(vk, msgᵢ, sigᵢ)` tuple via `encodeNC04Row Ver`, and `Y`
approximates every `2`-way marginal of `X` within `α ≥ 0`, then at most
`(k_vk + 161 * m_out) * α` fraction of `Y`'s rows can fail `isValidUVRow Ver vk`. -/
theorem uv11_twoWay_forces_nc04_validity {n m k_vk k_msg k_sig m_out : Nat}
    (_hn : 1 ≤ n) (hm : 1 ≤ m) (Ver : NC0Circuit 4 (k_vk + k_msg + k_sig) m_out)
    (vk : F2Vec k_vk) (X : Fin n → F2Vec (uvRowWidth (k_vk + k_msg + k_sig) m_out))
    (Y : Fin m → F2Vec (uvRowWidth (k_vk + k_msg + k_sig) m_out)) {α : ℚ} (_hα : 0 ≤ α)
    (hX_honest : ∀ i : Fin n, ∃ x : F2Vec (k_vk + k_msg + k_sig),
      (∀ s : Fin k_vk, x ⟨s.val, by omega⟩ = vk s) ∧
      (Ver.eval x = fun _ => true) ∧
      X i = encodeNC04Row Ver x)
    (hY_acc : ∀ q : TwoWayQuery (uvRowWidth (k_vk + k_msg + k_sig) m_out),
      |twoWayMarginal Y q - twoWayMarginal X q| ≤ α) :
    (((List.finRange m).filter (fun i => !isValidUVRow Ver vk (Y i))).length : ℚ) / (m : ℚ) ≤
      ((k_vk : ℚ) + 161 * (m_out : ℚ)) * α := by
  let D := uvRowWidth (k_vk + k_msg + k_sig) m_out
  let d_in := k_vk + k_msg + k_sig
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  let keyBad : Fin k_vk → F2Vec D → Bool := fun s r =>
    r (uvInIdx d_in m_out ⟨s.val, by omega⟩) != vk s
  let outBad : Fin m_out → F2Vec D → Bool := fun j r =>
    decodeUVOut d_in m_out r j == false
  let pair01Bad : Fin m_out → (Bool × Bool) → F2Vec D → Bool := fun j ⟨a, b⟩ r =>
    r (uvPair01Idx d_in m_out j a b) !=
      ((r (uvInIdx d_in m_out (Ver.vars j ⟨0, by decide⟩)) == a) &&
       (r (uvInIdx d_in m_out (Ver.vars j ⟨1, by decide⟩)) == b))
  let pair23Bad : Fin m_out → (Bool × Bool) → F2Vec D → Bool := fun j ⟨c, d⟩ r =>
    r (uvPair23Idx d_in m_out j c d) !=
      ((r (uvInIdx d_in m_out (Ver.vars j ⟨2, by decide⟩)) == c) &&
       (r (uvInIdx d_in m_out (Ver.vars j ⟨3, by decide⟩)) == d))
  let quadBad : Fin m_out → (Bool × Bool × Bool × Bool) → F2Vec D → Bool := fun j ⟨a, b, c, d⟩ r =>
    r (uvQuadIdx d_in m_out j a b c d) !=
      (r (uvPair01Idx d_in m_out j a b) && r (uvPair23Idx d_in m_out j c d))
  let gateBad : Fin m_out → (Bool × Bool × Bool × Bool) → F2Vec D → Bool := fun j ⟨a, b, c, d⟩ r =>
    (r (uvOutIdx d_in m_out j) != Ver.gate j (fun t =>
      if t.val = 0 then a else if t.val = 1 then b else if t.val = 2 then c else d)) &&
    r (uvQuadIdx d_in m_out j a b c d)
  let b2 : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]
  let b4 : List (Bool × Bool × Bool × Bool) :=
    b2.flatMap fun p => b2.map fun q => (p.1, p.2, q.1, q.2)
  have hb4_mem : ∀ a b c d : Bool, (a, b, c, d) ∈ b4 := fun a b c d => by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have hb2_mem : ∀ a b : Bool, (a, b) ∈ b2 := fun a b => by cases a <;> cases b <;> decide
  have hrow_cover : ∀ r : F2Vec D, (!isValidUVRow Ver vk r) = true →
      ((List.finRange k_vk).any fun s => keyBad s r) = true ∨
      ((List.finRange m_out).any fun j =>
        outBad j r || b2.any (fun p => pair01Bad j p r) ||
        b2.any (fun p => pair23Bad j p r) ||
        b4.any (fun q => quadBad j q r) || b4.any (fun q => gateBad j q r)) = true := by
    intro r hnv
    by_contra hnone
    push Not at hnone
    have hkey : ∀ s : Fin k_vk, r (uvInIdx d_in m_out ⟨s.val, by omega⟩) = vk s := fun s => by
      have hn1 : ((List.finRange k_vk).any fun s => keyBad s r) = false :=
        Bool.eq_false_iff.mpr hnone.1
      have h1 := List.any_eq_false.mp hn1 s (List.mem_finRange s)
      simpa [keyBad] using h1
    have hout_all : ∀ j : Fin m_out,
        decodeUVOut d_in m_out r j = true ∧
        decodeUVOut d_in m_out r j = Ver.eval (decodeUVIn d_in m_out r) j := fun j => by
      have hn2 : ((List.finRange m_out).any _) = false := Bool.eq_false_iff.mpr hnone.2
      have hj : ((((outBad j r || b2.any fun p => pair01Bad j p r) ||
            b2.any fun p => pair23Bad j p r) ||
            b4.any fun q => quadBad j q r) || (b4.any fun q => gateBad j q r)) = false :=
        Bool.eq_false_iff.mpr (List.any_eq_false.mp hn2 j (List.mem_finRange j))
      rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff,
        Bool.or_eq_false_iff] at hj
      have hout1 : decodeUVOut d_in m_out r j = true := by
        cases hc : decodeUVOut d_in m_out r j
        · exfalso; have h := hj.1.1.1.1; simp [outBad, hc] at h
        · rfl
      let a := decodeUVIn d_in m_out r (Ver.vars j ⟨0, by decide⟩)
      let b := decodeUVIn d_in m_out r (Ver.vars j ⟨1, by decide⟩)
      let c := decodeUVIn d_in m_out r (Ver.vars j ⟨2, by decide⟩)
      let d := decodeUVIn d_in m_out r (Ver.vars j ⟨3, by decide⟩)
      have hp01 : r (uvPair01Idx d_in m_out j a b) = true := by
        have h := List.any_eq_false.mp hj.1.1.1.2 (a, b) (hb2_mem a b)
        simp [pair01Bad, a, b, decodeUVIn] at h; exact h
      have hp23 : r (uvPair23Idx d_in m_out j c d) = true := by
        have h := List.any_eq_false.mp hj.1.1.2 (c, d) (hb2_mem c d)
        simp [pair23Bad, c, d, decodeUVIn] at h; exact h
      have hq4 : r (uvQuadIdx d_in m_out j a b c d) = true := by
        have h := List.any_eq_false.mp hj.1.2 (a, b, c, d) (hb4_mem a b c d)
        simp [quadBad, hp01, hp23] at h; exact h
      have hgate := Bool.eq_false_iff.mpr (List.any_eq_false.mp hj.2 (a, b, c, d) (hb4_mem a b c d))
      simp only [gateBad, hq4, Bool.and_true, bne_eq_false_iff_eq] at hgate
      have hev : (fun t : Fin 4 =>
          if t.val = 0 then a else if t.val = 1 then b else if t.val = 2 then c else d) =
          fun t => decodeUVIn d_in m_out r (Ver.vars j t) := by
        funext t; fin_cases t <;> rfl
      exact ⟨hout1, by dsimp only [decodeUVOut, NC0Circuit.eval]; rw [← hev]; exact hgate⟩
    have hval : isValidUVRow Ver vk r = true := by
      dsimp only [isValidUVRow]; rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
      exact ⟨fun s _ => beq_iff_eq.mpr (hkey s),
        fun j _ => by rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]; exact hout_all j⟩
    simp [hval] at hnv
  have hkey_bd : ∀ s : Fin k_vk,
      (((List.finRange m).filter fun i => keyBad s (Y i)).length : ℚ) / (m : ℚ) ≤ α := fun s => by
    let q : TwoWayQuery D := ⟨uvInIdx d_in m_out ⟨s.val, by omega⟩,
      uvInIdx d_in m_out ⟨s.val, by omega⟩, !(vk s), !(vk s)⟩
    have h0 : twoWayMarginal X q = 0 := twoWayMarginal_honest_zero_of_all_false X q fun i => by
      obtain ⟨x, hxvk, _, hXi⟩ := hX_honest i
      rw [hXi]; dsimp only [evalTwoWay, q, d_in]; rw [encodeNC04Row_in, hxvk s]
      cases vk s <;> decide
    have hflt : (List.finRange m).filter (fun i => keyBad s (Y i)) =
        (List.finRange m).filter (fun i => evalTwoWay q (Y i)) :=
      List.filter_congr fun i _ => by
        dsimp only [keyBad, evalTwoWay, q]; cases Y i _ <;> cases vk s <;> decide
    rw [hflt]; change twoWayMarginal Y q ≤ α
    have ha := hY_acc q; rw [h0, sub_zero] at ha; exact (abs_le.mp ha).2
  have hout_bd : ∀ j : Fin m_out,
      (((List.finRange m).filter fun i => outBad j (Y i)).length : ℚ) / (m : ℚ) ≤ α := fun j => by
    let q : TwoWayQuery D := ⟨uvOutIdx d_in m_out j, uvOutIdx d_in m_out j, false, false⟩
    have h0 : twoWayMarginal X q = 0 := twoWayMarginal_honest_zero_of_all_false X q fun i => by
      obtain ⟨x, _, hxeval, hXi⟩ := hX_honest i
      rw [hXi]; dsimp only [evalTwoWay, q, d_in]; rw [encodeNC04Row_out, hxeval]; simp
    have hflt : (List.finRange m).filter (fun i => outBad j (Y i)) =
        (List.finRange m).filter (fun i => evalTwoWay q (Y i)) :=
      List.filter_congr fun i _ => by
        dsimp only [outBad, evalTwoWay, decodeUVOut, q]; cases Y i _ <;> decide
    rw [hflt]; change twoWayMarginal Y q ≤ α
    have ha := hY_acc q; rw [h0, sub_zero] at ha; exact (abs_le.mp ha).2
  have hp01_bd : ∀ j p,
      (((List.finRange m).filter fun i => pair01Bad j p (Y i)).length : ℚ) / (m : ℚ) ≤ 6 * α :=
    fun j ⟨a, b⟩ => uv11_conj_marginal_le hm X Y hY_acc (uvPair01Idx d_in m_out j a b)
      (uvInIdx d_in m_out (Ver.vars j ⟨0, by decide⟩)) (uvInIdx d_in m_out (Ver.vars j ⟨1, by decide⟩)) a b
      (twoWayMarginal_honest_zero_of_all_false X _ fun i => by
        obtain ⟨x, _, _, hXi⟩ := hX_honest i; rw [hXi]; dsimp only [evalTwoWay, d_in]
        rw [encodeNC04Row_pair01, encodeNC04Row_in]; exact bool_conj_not_false_1 _ _ a b)
      (twoWayMarginal_honest_zero_of_all_false X _ fun i => by
        obtain ⟨x, _, _, hXi⟩ := hX_honest i; rw [hXi]; dsimp only [evalTwoWay, d_in]
        rw [encodeNC04Row_pair01, encodeNC04Row_in]; exact bool_conj_not_false_2 _ _ a b)
      (twoWayMarginal_honest_eq X _ _ fun i => by
        obtain ⟨x, _, _, hXi⟩ := hX_honest i; rw [hXi]; dsimp only [evalTwoWay, d_in]
        rw [encodeNC04Row_pair01, encodeNC04Row_in, encodeNC04Row_in]
        exact (bool_pair_eq_iff _ _ a b).symm)
  have hp23_bd : ∀ j p,
      (((List.finRange m).filter fun i => pair23Bad j p (Y i)).length : ℚ) / (m : ℚ) ≤ 6 * α :=
    fun j ⟨c, d⟩ => uv11_conj_marginal_le hm X Y hY_acc (uvPair23Idx d_in m_out j c d)
      (uvInIdx d_in m_out (Ver.vars j ⟨2, by decide⟩)) (uvInIdx d_in m_out (Ver.vars j ⟨3, by decide⟩)) c d
      (twoWayMarginal_honest_zero_of_all_false X _ fun i => by
        obtain ⟨x, _, _, hXi⟩ := hX_honest i; rw [hXi]; dsimp only [evalTwoWay, d_in]
        rw [encodeNC04Row_pair23, encodeNC04Row_in]; exact bool_conj_not_false_1 _ _ c d)
      (twoWayMarginal_honest_zero_of_all_false X _ fun i => by
        obtain ⟨x, _, _, hXi⟩ := hX_honest i; rw [hXi]; dsimp only [evalTwoWay, d_in]
        rw [encodeNC04Row_pair23, encodeNC04Row_in]; exact bool_conj_not_false_2 _ _ c d)
      (twoWayMarginal_honest_eq X _ _ fun i => by
        obtain ⟨x, _, _, hXi⟩ := hX_honest i; rw [hXi]; dsimp only [evalTwoWay, d_in]
        rw [encodeNC04Row_pair23, encodeNC04Row_in, encodeNC04Row_in]
        exact (bool_pair_eq_iff _ _ c d).symm)
  have hq4_bd : ∀ j q4,
      (((List.finRange m).filter fun i => quadBad j q4 (Y i)).length : ℚ) / (m : ℚ) ≤ 6 * α :=
    fun j ⟨a, b, c, d⟩ => by
      have hu := uv11_conj_marginal_le hm X Y hY_acc
        (uvQuadIdx d_in m_out j a b c d) (uvPair01Idx d_in m_out j a b) (uvPair23Idx d_in m_out j c d)
        true true
        (twoWayMarginal_honest_zero_of_all_false X _ fun i => by
          obtain ⟨x, _, _, hXi⟩ := hX_honest i; rw [hXi]; dsimp only [evalTwoWay, d_in]
          rw [encodeNC04Row_quad]
          cases encodeNC04Row Ver x (uvPair01Idx d_in m_out j a b) <;>
            cases encodeNC04Row Ver x (uvPair23Idx d_in m_out j c d) <;> decide)
        (twoWayMarginal_honest_zero_of_all_false X _ fun i => by
          obtain ⟨x, _, _, hXi⟩ := hX_honest i; rw [hXi]; dsimp only [evalTwoWay, d_in]
          rw [encodeNC04Row_quad]
          cases encodeNC04Row Ver x (uvPair01Idx d_in m_out j a b) <;>
            cases encodeNC04Row Ver x (uvPair23Idx d_in m_out j c d) <;> decide)
        (twoWayMarginal_honest_eq X _ _ fun i => by
          obtain ⟨x, _, _, hXi⟩ := hX_honest i; rw [hXi]; dsimp only [evalTwoWay, d_in]
          rw [encodeNC04Row_quad]
          cases encodeNC04Row Ver x (uvPair01Idx d_in m_out j a b) <;>
            cases encodeNC04Row Ver x (uvPair23Idx d_in m_out j c d) <;> decide)
      have hflt : (List.finRange m).filter (fun i => quadBad j (a, b, c, d) (Y i)) =
          (List.finRange m).filter (fun i =>
            Y i (uvQuadIdx d_in m_out j a b c d) !=
              ((Y i (uvPair01Idx d_in m_out j a b) == true) &&
               (Y i (uvPair23Idx d_in m_out j c d) == true))) :=
        List.filter_congr fun i _ => by
          dsimp only [quadBad]
          cases Y i (uvQuadIdx d_in m_out j a b c d) <;>
            cases Y i (uvPair01Idx d_in m_out j a b) <;>
            cases Y i (uvPair23Idx d_in m_out j c d) <;> decide
      rw [hflt]; exact hu
  have hgate_bd : ∀ j q4,
      (((List.finRange m).filter fun i => gateBad j q4 (Y i)).length : ℚ) / (m : ℚ) ≤ α :=
    fun j ⟨a, b, c, d⟩ => by
      let bExp := Ver.gate j fun t =>
        if t.val = 0 then a else if t.val = 1 then b else if t.val = 2 then c else d
      let q : TwoWayQuery D := ⟨uvOutIdx d_in m_out j, uvQuadIdx d_in m_out j a b c d, !bExp, true⟩
      have h0 : twoWayMarginal X q = 0 := twoWayMarginal_honest_zero_of_all_false X q fun i => by
        obtain ⟨x, _, _, hXi⟩ := hX_honest i
        rw [hXi]; dsimp only [evalTwoWay, q, d_in]
        rw [encodeNC04Row_out, encodeNC04Row_quad, encodeNC04Row_pair01, encodeNC04Row_pair23]
        by_cases h0 : x (Ver.vars j ⟨0, by decide⟩) = a
        · by_cases h1 : x (Ver.vars j ⟨1, by decide⟩) = b
          · by_cases h2 : x (Ver.vars j ⟨2, by decide⟩) = c
            · by_cases h3 : x (Ver.vars j ⟨3, by decide⟩) = d
              · have hv : (fun t : Fin 4 => x (Ver.vars j t)) =
                    fun t => if t.val = 0 then a else if t.val = 1 then b else if t.val = 2 then c else d := by
                  funext t; fin_cases t; exact h0; exact h1; exact h2; exact h3
                have hev_b : Ver.eval x j = bExp := by dsimp only [NC0Circuit.eval, bExp]; rw [hv]
                have hne : (Ver.eval x j == !bExp) = false := by rw [hev_b]; cases bExp <;> decide
                simp [hne]
              · rw [beq_false_of_ne h3]; simp
            · rw [beq_false_of_ne h2]; simp
          · rw [beq_false_of_ne h1]; simp
        · rw [beq_false_of_ne h0]; simp
      have hflt : (List.finRange m).filter (fun i => gateBad j (a, b, c, d) (Y i)) =
          (List.finRange m).filter (fun i => evalTwoWay q (Y i)) :=
        List.filter_congr fun i _ => by
          dsimp only [gateBad, evalTwoWay, q, bExp]
          cases Y i (uvOutIdx d_in m_out j) <;> cases Y i (uvQuadIdx d_in m_out j a b c d) <;>
            cases Ver.gate j _ <;> decide
      rw [hflt]; change twoWayMarginal Y q ≤ α
      have ha := hY_acc q; rw [h0, sub_zero] at ha; exact (abs_le.mp ha).2
  let rowBadJ : Fin m_out → F2Vec D → Bool := fun j r =>
    outBad j r || b2.any (fun p => pair01Bad j p r) || b2.any (fun p => pair23Bad j p r) ||
    b4.any (fun q => quadBad j q r) || b4.any (fun q => gateBad j q r)
  let anyRowBad : F2Vec D → Bool := fun r =>
    ((List.finRange k_vk).any fun s => keyBad s r) || ((List.finRange m_out).any fun j => rowBadJ j r)
  have hflt_sub : ((List.finRange m).filter fun i => !isValidUVRow Ver vk (Y i)).length ≤
      ((List.finRange m).filter fun i => anyRowBad (Y i)).length := by
    have h1 : ∀ l : List (Fin m), (∀ i, (!isValidUVRow Ver vk (Y i)) = true → anyRowBad (Y i) = true) →
        (l.filter fun i => !isValidUVRow Ver vk (Y i)).length ≤
        (l.filter fun i => anyRowBad (Y i)).length := fun l himp => by
      induction l with
      | nil => simp
      | cons a l ih =>
          simp only [List.filter_cons]
          by_cases hL : (!isValidUVRow Ver vk (Y a)) = true
          · simp only [hL, himp a hL, ↓reduceIte, List.length_cons]; omega
          · simp only [hL, Bool.false_eq_true, ↓reduceIte]
            by_cases hR : anyRowBad (Y a) = true <;> simp [hR] <;> omega
    exact h1 (List.finRange m) fun i hi => Bool.or_eq_true_iff.mpr (hrow_cover (Y i) hi)
  have hr_any : ∀ {β : Type} (bs : List β) (P : β → F2Vec D → Bool) (c : ℚ),
      (∀ b, (((List.finRange m).filter fun i => P b (Y i)).length : ℚ) / (m : ℚ) ≤ c) →
      (((List.finRange m).filter fun i => bs.any fun b => P b (Y i)).length : ℚ) / (m : ℚ) ≤
        (bs.length : ℚ) * c := fun bs P c hbc => by
    have l1 := filter_length_listAny_le (List.finRange m) bs (fun b i => P b (Y i))
    have hdiv := div_le_div_of_nonneg_right l1 (le_of_lt hm_pos)
    simp only [div_eq_mul_inv, ratSum_mul_right] at hdiv ⊢
    calc _ ≤ ratSum bs (fun _ => c) := le_trans hdiv (ratSum_le_ratSum fun b _ => by
          simpa [div_eq_mul_inv] using hbc b)
      _ = (bs.length : ℚ) * c := ratSum_const _ _
  have hrowJ_bd : ∀ j : Fin m_out,
      (((List.finRange m).filter fun i => rowBadJ j (Y i)).length : ℚ) / (m : ℚ) ≤ 161 * α := fun j => by
    have u1 := filter_length_union_le (List.finRange m)
      (fun i => outBad j (Y i) || b2.any (fun p => pair01Bad j p (Y i)) ||
        b2.any (fun p => pair23Bad j p (Y i)) || b4.any (fun q => quadBad j q (Y i)))
      (fun i => b4.any fun q => gateBad j q (Y i))
    have u2 := filter_length_union_le (List.finRange m)
      (fun i => outBad j (Y i) || b2.any (fun p => pair01Bad j p (Y i)) || b2.any (fun p => pair23Bad j p (Y i)))
      (fun i => b4.any fun q => quadBad j q (Y i))
    have u3 := filter_length_union_le (List.finRange m)
      (fun i => outBad j (Y i) || b2.any (fun p => pair01Bad j p (Y i)))
      (fun i => b2.any fun p => pair23Bad j p (Y i))
    have u4 := filter_length_union_le (List.finRange m)
      (fun i => outBad j (Y i)) (fun i => b2.any fun p => pair01Bad j p (Y i))
    have hlen_nat : ((List.finRange m).filter fun i => rowBadJ j (Y i)).length ≤
        ((List.finRange m).filter fun i => outBad j (Y i)).length +
        ((List.finRange m).filter fun i => b2.any fun p => pair01Bad j p (Y i)).length +
        ((List.finRange m).filter fun i => b2.any fun p => pair23Bad j p (Y i)).length +
        ((List.finRange m).filter fun i => b4.any fun q => quadBad j q (Y i)).length +
        ((List.finRange m).filter fun i => b4.any fun q => gateBad j q (Y i)).length := by
      dsimp only [rowBadJ]; omega
    have hdiv_nat := div_le_div_of_nonneg_right
      (Nat.cast_le (α := ℚ).mpr hlen_nat) (le_of_lt hm_pos)
    simp only [Nat.cast_add, add_div] at hdiv_nat
    have p1 := hr_any b2 (pair01Bad j) (6 * α) (hp01_bd j)
    have p2 := hr_any b2 (pair23Bad j) (6 * α) (hp23_bd j)
    have q1 := hr_any b4 (quadBad j) (6 * α) (hq4_bd j)
    have g1 := hr_any b4 (gateBad j) α (hgate_bd j)
    have hb2_len : (b2.length : ℚ) = 4 := rfl
    have hb4_len : (b4.length : ℚ) = 16 := rfl
    rw [hb2_len] at p1 p2; rw [hb4_len] at q1 g1
    linarith [hout_bd j]
  have hu := filter_length_union_le (List.finRange m)
    (fun i => (List.finRange k_vk).any fun s => keyBad s (Y i))
    (fun i => (List.finRange m_out).any fun j => rowBadJ j (Y i))
  have hdiv_any := div_le_div_of_nonneg_right
    (Nat.cast_le (α := ℚ).mpr (le_trans hflt_sub hu)) (le_of_lt hm_pos)
  rw [Nat.cast_add, add_div] at hdiv_any
  have hk_sum := hr_any (List.finRange k_vk) keyBad α hkey_bd
  have hm_sum := hr_any (List.finRange m_out) rowBadJ (161 * α) hrowJ_bd
  simp only [List.length_finRange] at hk_sum hm_sum
  linarith

/-- Uniform distribution over `allF2Vecs k_msg`. -/
def unifF2Dist (k : Nat) : FinDist (F2Vec k) where
  weights := (allF2Vecs k).map fun v => (v, 1 / (2 ^ k : ℚ))
  nonneg := by
    intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    exact div_nonneg zero_le_one (by positivity)
  sum_eq_one := by
    have hpos : (2 ^ k : ℚ) ≠ 0 := by positivity
    rw [ratSum_map, ratSum_const, allF2Vecs_length]; push_cast; field_simp [hpos]

/-- Joint `n`-row sampler returning `(ms : Fin n → F2Vec k_msg, X : Fin n → F2Vec D)`
by drawing `ms i` uniformly from `F2Vec k_msg` and sampling `sig_i ~ validPair (ms i)`. -/
def uvDatasetSampler {k_vk k_msg k_sig m_out : Nat}
    (Ver : NC0Circuit 4 (k_vk + k_msg + k_sig) m_out) (vk : F2Vec k_vk)
    (validPair : F2Vec k_msg → FinDist (F2Vec k_sig)) :
    (n : Nat) → FinDist ((Fin n → F2Vec k_msg) × (Fin n → F2Vec (uvRowWidth (k_vk + k_msg + k_sig) m_out)))
  | 0 => FinDist.pure (Fin.elim0, Fin.elim0)
  | n + 1 =>
      finDistBind (unifF2Dist k_msg) fun msg =>
        finDistBind (validPair msg) fun sig =>
          finDistMap (fun p => (consFin msg p.1, consFin (encodeNC04Row Ver (pack3 vk msg sig)) p.2))
            (uvDatasetSampler Ver vk validPair n)

private theorem expect_fubini {α β : Type} (D₁ : FinDist α) (D₂ : FinDist β) (f : α → β → ℚ) :
    D₁.expect (fun a => D₂.expect (fun b => f a b)) =
      D₂.expect (fun b => D₁.expect (fun a => f a b)) := by
  dsimp only [FinDist.expect]
  rw [ratSum_congr fun p _ => ratSum_mul_left _ _ _, ratSum_comm]
  refine ratSum_congr fun q _ => ?_
  rw [ratSum_mul_left]; exact ratSum_congr fun p _ => by ring

private theorem replaceCol_consFin_zero {α : Type} {n : Nat} (a a' : α) (f : Fin n → α) :
    replaceCol (0 : Fin (n + 1)) (consFin a f) a' = consFin a' f := by
  funext j; cases j using Fin.cases <;> simp [replaceCol]

private theorem replaceCol_consFin_succ {α : Type} {n : Nat} (i : Fin n) (a a' : α) (f : Fin n → α) :
    consFin a (replaceCol i f a') = replaceCol i.succ (consFin a f) a' := by
  funext j; cases j using Fin.cases with
  | zero => simp [replaceCol, (Fin.succ_ne_zero i).symm]
  | succ _ => simp [replaceCol]

private theorem uvDatasetSampler_pull_row {k_vk k_msg k_sig m_out : Nat}
    (Ver : NC0Circuit 4 (k_vk + k_msg + k_sig) m_out) (vk : F2Vec k_vk)
    (validPair : F2Vec k_msg → FinDist (F2Vec k_sig)) :
    ∀ (n : Nat) (i : Fin n)
      (F : (Fin n → F2Vec k_msg) → (Fin n → F2Vec (uvRowWidth (k_vk + k_msg + k_sig) m_out)) → ℚ),
      (uvDatasetSampler Ver vk validPair n).expect (fun p => F p.1 p.2) =
      (uvDatasetSampler Ver vk validPair n).expect (fun p =>
        (unifF2Dist k_msg).expect (fun msg' =>
          (validPair msg').expect (fun sig' =>
            F (replaceCol i p.1 msg')
              (replaceCol i p.2 (encodeNC04Row Ver (pack3 vk msg' sig'))))))
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, F => by
      cases i using Fin.cases with
      | zero =>
          let D0 := uvDatasetSampler Ver vk validPair n
          let target := (unifF2Dist k_msg).expect (fun msg' =>
            (validPair msg').expect (fun sig' =>
              D0.expect (fun p =>
                F (consFin msg' p.1) (consFin (encodeNC04Row Ver (pack3 vk msg' sig')) p.2))))
          have hL : (uvDatasetSampler Ver vk validPair (n + 1)).expect (fun p => F p.1 p.2) = target := by
            dsimp only [uvDatasetSampler]; rw [finDistExpect_bind]
            refine ratSum_congr fun qm _ => congrArg (qm.2 * ·) ?_
            dsimp only; rw [finDistExpect_bind]
            exact ratSum_congr fun qs _ => congrArg (qs.2 * ·) (by dsimp only; rw [finDistExpect_map])
          have hconst_in : ∀ msg₀ sig₀,
              (finDistMap (fun p => (consFin msg₀ p.1,
                consFin (encodeNC04Row Ver (pack3 vk msg₀ sig₀)) p.2)) D0).expect (fun p =>
                  (unifF2Dist k_msg).expect (fun msg' => (validPair msg').expect (fun sig' =>
                    F (replaceCol 0 p.1 msg')
                      (replaceCol 0 p.2 (encodeNC04Row Ver (pack3 vk msg' sig')))))) = target :=
            fun msg₀ sig₀ => by
              rw [finDistExpect_map]
              have hpt : ∀ p : (Fin n → F2Vec k_msg) ×
                    (Fin n → F2Vec (uvRowWidth (k_vk + k_msg + k_sig) m_out)),
                  (unifF2Dist k_msg).expect (fun msg' => (validPair msg').expect (fun sig' =>
                    F (replaceCol 0 (consFin msg₀ p.1) msg')
                      (replaceCol 0 (consFin (encodeNC04Row Ver (pack3 vk msg₀ sig₀)) p.2)
                        (encodeNC04Row Ver (pack3 vk msg' sig'))))) =
                  (unifF2Dist k_msg).expect (fun msg' => (validPair msg').expect (fun sig' =>
                    F (consFin msg' p.1) (consFin (encodeNC04Row Ver (pack3 vk msg' sig')) p.2))) :=
                fun p => by simp only [replaceCol_consFin_zero]
              rw [show (fun p => (unifF2Dist k_msg).expect _) = _ from funext hpt,
                expect_fubini D0 (unifF2Dist k_msg)]
              refine ratSum_congr fun qm _ => congrArg (qm.2 * ·) ?_
              exact expect_fubini D0 (validPair qm.1) _
          have hR : (uvDatasetSampler Ver vk validPair (n + 1)).expect (fun p =>
                (unifF2Dist k_msg).expect (fun msg' => (validPair msg').expect (fun sig' =>
                  F (replaceCol 0 p.1 msg')
                    (replaceCol 0 p.2 (encodeNC04Row Ver (pack3 vk msg' sig')))))) = target := by
            dsimp only [uvDatasetSampler]; rw [finDistExpect_bind]
            have h1 : ∀ msg₀, (finDistBind (validPair msg₀) fun sig₀ =>
                  finDistMap (fun p => (consFin msg₀ p.1,
                    consFin (encodeNC04Row Ver (pack3 vk msg₀ sig₀)) p.2)) D0).expect _ = target :=
              fun msg₀ => by
                rw [finDistExpect_bind]
                rw [show (fun sig₀ => (finDistMap _ _).expect _) = fun _ => target from
                  funext (hconst_in msg₀)]
                exact (validPair msg₀).expect_const _
            rw [show (fun msg₀ => (finDistBind _ _).expect _) = fun _ => target from funext h1]
            exact (unifF2Dist k_msg).expect_const _
          exact hL.trans hR.symm
      | succ i' =>
          dsimp only [uvDatasetSampler]; rw [finDistExpect_bind, finDistExpect_bind]
          refine ratSum_congr fun qm _ => congrArg (qm.2 * ·) ?_
          dsimp only; rw [finDistExpect_bind, finDistExpect_bind]
          refine ratSum_congr fun qs _ => congrArg (qs.2 * ·) ?_
          dsimp only; rw [finDistExpect_map, finDistExpect_map]
          have hih := uvDatasetSampler_pull_row Ver vk validPair n i'
            (fun ms xs => F (consFin qm.1 ms) (consFin (encodeNC04Row Ver (pack3 vk qm.1 qs.1)) xs))
          refine hih.trans ?_; dsimp only [FinDist.expect]
          refine ratSum_congr fun qp _ => congrArg (qp.2 * ·)
            (ratSum_congr fun qm' _ => congrArg (qm'.2 * ·)
              (ratSum_congr fun qs' _ => congrArg (qs'.2 * ·) ?_))
          rw [replaceCol_consFin_succ, replaceCol_consFin_succ]

private theorem ratSum_indicator_singleton_le {α : Type} [DecidableEq α] (c : ℚ) (hc : 0 ≤ c)
    (target : α) : ∀ l : List α, l.Nodup →
    ratSum l (fun v => if target = v then c else 0) ≤ c
  | [], _ => by simp [hc]
  | a :: l, hnd => by
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
      simp only [ratSum_cons]
      by_cases he : target = a
      · subst he
        have hzero : ratSum l (fun v => if target = v then c else 0) = 0 := by
          rw [ratSum_congr (g := fun _ => 0) fun v hv => by
            have hne : target ≠ v := fun h => ha (h ▸ hv)
            simp [hne], ratSum_const, mul_zero]
        simp [hzero]
      · have hhe : (if target = a then c else 0) = 0 := by simp [he]
        rw [hhe, zero_add]
        exact ratSum_indicator_singleton_le c hc target l hl

/-- **Ullman–Vadhan (`TCC '11`) DP `2`-Way Marginal Forgery Reduction
(`uv11_dp_synth_implies_nc04_forgery`):**
Suppose `Ver : NC0Circuit 4 (k_vk + k_msg + k_sig) m_out` (`k_msg ≥ 1`), `vk : F2Vec k_vk`,
and `validPair` samples valid `(msg, sig)` pairs passing `Ver.eval`. Then ANY `(E, δ)`-DP
`2`-way marginal sanitizer `M` producing `m_syn ≥ 1` synthetic rows within `α` (`2 * (k_vk + 161 * m_out) * α ≤ 1`)
with failure probability `≤ γ_acc` outputs a **fresh valid `NC⁰_4` witness/forgery** `(msg*, sig*)`
with `∀ i, msg* ≠ ms i` and `Ver.eval (pack3 vk msg* sig*) = fun _ => true` with probability at least
`1 - γ_acc - n * (E * m_syn / 2^k_msg + δ)` (strictly conditional on `NC⁰` OWF/signature/PRG hardness
[`DNRRV '09`], NOT `P ≠ NP` or `TFNP`). -/
theorem uv11_dp_synth_implies_nc04_forgery {n m_syn k_vk k_msg k_sig m_out : Nat}
    (hn : 1 ≤ n) (hm : 1 ≤ m_syn) (_hk_msg : 1 ≤ k_msg)
    (Ver : NC0Circuit 4 (k_vk + k_msg + k_sig) m_out) (vk : F2Vec k_vk)
    (validPair : F2Vec k_msg → FinDist (F2Vec k_sig))
    (hvalid : ∀ msg p, p ∈ (validPair msg).weights →
      Ver.eval (pack3 vk msg p.1) = fun _ => true)
    (E δ α γ_acc : ℚ) (_hE : 1 ≤ E) (hα : 0 ≤ α)
    (hα_tight : 2 * ((k_vk : ℚ) + 161 * (m_out : ℚ)) * α ≤ 1)
    (M : (Fin n → F2Vec (uvRowWidth (k_vk + k_msg + k_sig) m_out)) →
      FinDist (Fin m_syn → F2Vec (uvRowWidth (k_vk + k_msg + k_sig) m_out)))
    (hdp : IsRowApproxDP M E δ)
    (hacc : ∀ X, (∀ i : Fin n, ∃ x : F2Vec (k_vk + k_msg + k_sig),
      (∀ s : Fin k_vk, x ⟨s.val, by omega⟩ = vk s) ∧ (Ver.eval x = fun _ => true) ∧
      X i = encodeNC04Row Ver x) →
      (M X).prob (fun Y => (allTwoWayQueries (uvRowWidth (k_vk + k_msg + k_sig) m_out)).any
        fun q => decide (α < |twoWayMarginal Y q - twoWayMarginal X q|)) ≤ γ_acc) :
    let samp := uvDatasetSampler Ver vk validPair n
    1 - γ_acc - (n : ℚ) * (E * (m_syn : ℚ) / (2 ^ k_msg : ℚ) + δ) ≤
      (finDistBind samp fun p => finDistMap (fun Y => (p.1, Y)) (M p.2)).prob (fun pair =>
        decide (∃ r : Fin m_syn,
          (∀ i : Fin n, decodeUVMsg k_vk k_msg k_sig m_out (pair.2 r) ≠ pair.1 i) ∧
          Ver.eval (pack3 vk (decodeUVMsg k_vk k_msg k_sig m_out (pair.2 r))
            (decodeUVSig k_vk k_msg k_sig m_out (pair.2 r))) = fun _ => true)) := by
  intro samp
  let D := uvRowWidth (k_vk + k_msg + k_sig) m_out
  let badHit : Fin n → (Fin n → F2Vec k_msg) → (Fin m_syn → F2Vec D) → Bool :=
    fun i ms Y => (List.finRange m_syn).any fun r =>
      decide (decodeUVMsg k_vk k_msg k_sig m_out (Y r) = ms i)
  let badAcc : (Fin n → F2Vec D) → (Fin m_syn → F2Vec D) → Bool := fun X Y =>
    (allTwoWayQueries D).any fun q => decide (α < |twoWayMarginal Y q - twoWayMarginal X q|)
  let joint := finDistBind samp fun p => finDistMap (fun Y => (p.1, Y)) (M p.2)
  have hvalid_row : ∀ (X : Fin n → F2Vec D) (Y : Fin m_syn → F2Vec D),
      (∀ i : Fin n, ∃ x : F2Vec (k_vk + k_msg + k_sig),
        (∀ s : Fin k_vk, x ⟨s.val, by omega⟩ = vk s) ∧ (Ver.eval x = fun _ => true) ∧
        X i = encodeNC04Row Ver x) →
      badAcc X Y = false →
      ∃ r : Fin m_syn, isValidUVRow Ver vk (Y r) = true := by
    intro X Y hX hb
    have hY_acc : ∀ q : TwoWayQuery D, |twoWayMarginal Y q - twoWayMarginal X q| ≤ α := fun q => by
      by_contra hgt
      have ht : badAcc X Y = true :=
        List.any_eq_true.mpr ⟨q, mem_allTwoWayQueries q, decide_eq_true (lt_of_not_ge hgt)⟩
      rw [ht] at hb; cases hb
    have hfrac := uv11_twoWay_forces_nc04_validity hn hm Ver vk X Y hα hX hY_acc
    have hm_pos : (0 : ℚ) < (m_syn : ℚ) := by exact_mod_cast hm
    have hle12 : (((List.finRange m_syn).filter (fun r => !isValidUVRow Ver vk (Y r))).length : ℚ) /
        (m_syn : ℚ) ≤ 1 / 2 := by linarith
    rw [div_le_iff₀ hm_pos] at hle12
    have hlt_m : ((List.finRange m_syn).filter (fun r => !isValidUVRow Ver vk (Y r))).length <
        m_syn := by
      exact_mod_cast (by linarith : (((List.finRange m_syn).filter
        (fun r => !isValidUVRow Ver vk (Y r))).length : ℚ) < (m_syn : ℚ))
    by_contra hnone
    push Not at hnone
    have hall : (List.finRange m_syn).filter (fun r => !isValidUVRow Ver vk (Y r)) =
        List.finRange m_syn :=
      List.filter_eq_self.mpr fun r _ => by
        cases hv : isValidUVRow Ver vk (Y r)
        · rfl
        · exact absurd hv (hnone r)
    rw [hall, List.length_finRange] at hlt_m
    exact Nat.lt_irrefl m_syn hlt_m
  have hvalid_eval : ∀ r : F2Vec D, isValidUVRow Ver vk r = true →
      Ver.eval (pack3 vk (decodeUVMsg k_vk k_msg k_sig m_out r)
        (decodeUVSig k_vk k_msg k_sig m_out r)) = fun _ => true := by
    intro r hr
    dsimp only [isValidUVRow] at hr
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hr
    have hpack : pack3 vk (decodeUVMsg k_vk k_msg k_sig m_out r)
        (decodeUVSig k_vk k_msg k_sig m_out r) = decodeUVIn (k_vk + k_msg + k_sig) m_out r :=
      pack3_decode_eq vk _ _ _ (fun s => beq_iff_eq.mp (hr.1 s (List.mem_finRange s))) rfl rfl
    rw [hpack]; funext j
    have hj := hr.2 j (List.mem_finRange j)
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hj
    rw [← hj.2, hj.1]
  have hsamp_honest : ∀ p ∈ samp.weights, ∀ i : Fin n,
      ∃ x : F2Vec (k_vk + k_msg + k_sig),
        (∀ s : Fin k_vk, x ⟨s.val, by omega⟩ = vk s) ∧ (Ver.eval x = fun _ => true) ∧
        p.1.2 i = encodeNC04Row Ver x := by
    have hrec : ∀ (k : Nat) (p : ((Fin k → F2Vec k_msg) × (Fin k → F2Vec D)) × ℚ),
        p ∈ (uvDatasetSampler Ver vk validPair k).weights → ∀ i : Fin k,
          ∃ x : F2Vec (k_vk + k_msg + k_sig),
            (∀ s : Fin k_vk, x ⟨s.val, by omega⟩ = vk s) ∧ (Ver.eval x = fun _ => true) ∧
            p.1.2 i = encodeNC04Row Ver x := by
      intro k; induction k with
      | zero => intro _ _ i; exact Fin.elim0 i
      | succ k ih =>
          intro p hp i
          dsimp only [uvDatasetSampler, finDistBind, finDistMap] at hp
          obtain ⟨qm, _, hp1⟩ := List.mem_flatMap.mp hp
          obtain ⟨p1, hp1', rfl⟩ := List.mem_map.mp hp1
          obtain ⟨qs, hqs, hp2⟩ := List.mem_flatMap.mp hp1'
          obtain ⟨p2, hp2', rfl⟩ := List.mem_map.mp hp2
          obtain ⟨qp, hqp, hEq⟩ := List.mem_map.mp hp2'
          rw [← hEq]
          cases i using Fin.cases with
          | zero => refine ⟨pack3 vk qm.1 qs.1, fun s => by simp [pack3, s.isLt], hvalid qm.1 qs hqs, rfl⟩
          | succ i' => exact ih qp hqp i'
    exact fun p hp i => hrec n p hp i
  have hacc_tot : (finDistBind samp fun p => finDistMap (fun Y => (p.1, p.2, Y)) (M p.2)).prob
      (fun t => badAcc t.2.1 t.2.2) ≤ γ_acc := by
    rw [finDistProb_bind]
    have hpt : ∀ p ∈ samp.weights,
        (finDistMap (fun Y => (p.1.1, p.1.2, Y)) (M p.1.2)).prob
          (fun t => badAcc t.2.1 t.2.2) ≤ γ_acc := fun p hp => by
      rw [finDistProb_map]
      exact hacc p.1.2 (hsamp_honest p hp)
    calc samp.expect (fun p => (finDistMap (fun Y => (p.1, p.2, Y)) (M p.2)).prob _) ≤
          samp.expect (fun _ => γ_acc) := samp.expect_le_expect hpt
      _ = γ_acc := samp.expect_const _
  have hhit_i : ∀ i : Fin n,
      joint.prob (fun pair => badHit i pair.1 pair.2) ≤ E * (m_syn : ℚ) / (2 ^ k_msg : ℚ) + δ :=
    fun i => by
      dsimp only [joint]; rw [finDistProb_bind]
      have h1 : samp.expect (fun p => (finDistMap (fun Y => (p.1, Y)) (M p.2)).prob
            (fun pair => badHit i pair.1 pair.2)) =
          samp.expect (fun p => (M p.2).prob (fun Y => badHit i p.1 Y)) := by
        dsimp only [FinDist.expect]
        exact ratSum_congr fun q _ => congrArg (q.2 * ·)
          (finDistProb_map (M q.1.2) (fun Y => (q.1.1, Y)) (fun pair => badHit i pair.1 pair.2))
      rw [h1, uvDatasetSampler_pull_row Ver vk validPair n i
        (fun ms X => (M X).prob (fun Y => badHit i ms Y))]
      have hdp_row : ∀ (ms : Fin n → F2Vec k_msg) (X : Fin n → F2Vec D)
          (msg' : F2Vec k_msg) (sig' : F2Vec k_sig),
          (M (replaceCol i X (encodeNC04Row Ver (pack3 vk msg' sig')))).prob
            (fun Y => badHit i (replaceCol i ms msg') Y) ≤
          E * (M X).prob (fun Y => badHit i (replaceCol i ms msg') Y) + δ := fun ms X msg' sig' =>
        hdp i (replaceCol i X (encodeNC04Row Ver (pack3 vk msg' sig'))) X
          (fun r hr => by simp [replaceCol, hr]) _
      have hstep1 : samp.expect (fun p => (unifF2Dist k_msg).expect (fun msg' =>
            (validPair msg').expect (fun sig' =>
              (M (replaceCol i p.2 (encodeNC04Row Ver (pack3 vk msg' sig')))).prob
                (fun Y => badHit i (replaceCol i p.1 msg') Y)))) ≤
          samp.expect (fun p => (unifF2Dist k_msg).expect (fun msg' =>
            (validPair msg').expect (fun _ =>
              E * (M p.2).prob (fun Y => badHit i (replaceCol i p.1 msg') Y) + δ))) :=
        samp.expect_le_expect fun p _ => (unifF2Dist k_msg).expect_le_expect fun qm _ =>
          (validPair qm.1).expect_le_expect fun qs _ => hdp_row p.1.1 p.1.2 qm.1 qs.1
      have hstep2 : ∀ p : (Fin n → F2Vec k_msg) × (Fin n → F2Vec D),
          (unifF2Dist k_msg).expect (fun msg' => (validPair msg').expect (fun _ =>
            E * (M p.2).prob (fun Y => badHit i (replaceCol i p.1 msg') Y) + δ)) =
          E * (M p.2).expect (fun Y =>
            (unifF2Dist k_msg).prob (fun msg' => badHit i (replaceCol i p.1 msg') Y)) + δ := fun p => by
        have hv : ∀ msg', (validPair msg').expect (fun _ =>
            E * (M p.2).prob (fun Y => badHit i (replaceCol i p.1 msg') Y) + δ) =
            E * (M p.2).prob (fun Y => badHit i (replaceCol i p.1 msg') Y) + δ :=
          fun msg' => (validPair msg').expect_const _
        rw [show (fun msg' => (validPair msg').expect _) = _ from funext hv,
          (unifF2Dist k_msg).expect_add, (unifF2Dist k_msg).expect_const, (unifF2Dist k_msg).expect_smul]
        dsimp only [FinDist.prob]; rw [expect_fubini (unifF2Dist k_msg) (M p.2)]
      have hhit_unif : ∀ (ms : Fin n → F2Vec k_msg) (Y : Fin m_syn → F2Vec D),
          (unifF2Dist k_msg).prob (fun msg' => badHit i (replaceCol i ms msg') Y) ≤
            (m_syn : ℚ) / (2 ^ k_msg : ℚ) := fun ms Y => by
        have hbad_eq : (fun msg' : F2Vec k_msg => badHit i (replaceCol i ms msg') Y) =
            fun msg' => (List.finRange m_syn).any fun r =>
              decide (decodeUVMsg k_vk k_msg k_sig m_out (Y r) = msg') := by
          funext msg'; simp [badHit, replaceCol]
        rw [hbad_eq]
        have hu := finDistProb_any_le (unifF2Dist k_msg) (List.finRange m_syn)
          (fun r msg' => decide (decodeUVMsg k_vk k_msg k_sig m_out (Y r) = msg'))
        have hr_bd : ∀ r : Fin m_syn,
            (unifF2Dist k_msg).prob (fun msg' => decide (decodeUVMsg k_vk k_msg k_sig m_out (Y r) = msg')) ≤
              1 / (2 ^ k_msg : ℚ) := fun r => by
          dsimp only [FinDist.prob, FinDist.expect, unifF2Dist]; rw [ratSum_map]
          have hcon : ratSum (allF2Vecs k_msg) (fun v =>
                (v, 1 / (2 ^ k_msg : ℚ)).2 * (if decide (decodeUVMsg k_vk k_msg k_sig m_out (Y r) = v)
                  then (1 : ℚ) else 0)) =
              ratSum (allF2Vecs k_msg) (fun v =>
                if decodeUVMsg k_vk k_msg k_sig m_out (Y r) = v then (1 / (2 ^ k_msg : ℚ)) else 0) :=
            ratSum_congr fun v _ => by
              dsimp only; by_cases h : decodeUVMsg k_vk k_msg k_sig m_out (Y r) = v <;> simp [h]
          rw [hcon]
          exact ratSum_indicator_singleton_le (1 / (2 ^ k_msg : ℚ)) (by positivity)
            (decodeUVMsg k_vk k_msg k_sig m_out (Y r)) (allF2Vecs k_msg) (allF2Vecs_nodup k_msg)
        calc (unifF2Dist k_msg).prob _ ≤ ratSum (List.finRange m_syn) (fun _ => 1 / (2 ^ k_msg : ℚ)) :=
              le_trans hu (ratSum_le_ratSum fun r _ => hr_bd r)
          _ = (m_syn : ℚ) / (2 ^ k_msg : ℚ) := by rw [ratSum_const, List.length_finRange]; ring
      have htot_i : samp.expect (fun p => (unifF2Dist k_msg).expect (fun msg' =>
            (validPair msg').expect (fun _ =>
              E * (M p.2).prob (fun Y => badHit i (replaceCol i p.1 msg') Y) + δ))) ≤
          E * (m_syn : ℚ) / (2 ^ k_msg : ℚ) + δ := by
        rw [show (fun p => (unifF2Dist k_msg).expect _) = _ from funext hstep2]
        have hE0 : 0 ≤ E := by linarith
        have hpt : ∀ p ∈ samp.weights,
            E * (M p.1.2).expect (fun Y =>
              (unifF2Dist k_msg).prob (fun msg' => badHit i (replaceCol i p.1.1 msg') Y)) + δ ≤
            E * (m_syn : ℚ) / (2 ^ k_msg : ℚ) + δ := fun p _ => by
          have hexp : (M p.1.2).expect (fun Y =>
              (unifF2Dist k_msg).prob (fun msg' => badHit i (replaceCol i p.1.1 msg') Y)) ≤
              (m_syn : ℚ) / (2 ^ k_msg : ℚ) := by
            calc (M p.1.2).expect _ ≤ (M p.1.2).expect (fun _ => (m_syn : ℚ) / (2 ^ k_msg : ℚ)) :=
                  (M p.1.2).expect_le_expect fun q _ => hhit_unif p.1.1 q.1
              _ = _ := (M p.1.2).expect_const _
          calc E * _ + δ ≤ E * ((m_syn : ℚ) / (2 ^ k_msg : ℚ)) + δ := by gcongr
            _ = E * (m_syn : ℚ) / (2 ^ k_msg : ℚ) + δ := by ring
        calc samp.expect _ ≤ samp.expect (fun _ => E * (m_syn : ℚ) / (2 ^ k_msg : ℚ) + δ) :=
              samp.expect_le_expect hpt
          _ = _ := samp.expect_const _
      exact le_trans hstep1 htot_i
  let goodBool : (Fin n → F2Vec k_msg) × (Fin m_syn → F2Vec D) → Bool := fun pair =>
    decide (∃ r : Fin m_syn,
      (∀ i : Fin n, decodeUVMsg k_vk k_msg k_sig m_out (pair.2 r) ≠ pair.1 i) ∧
      Ver.eval (pack3 vk (decodeUVMsg k_vk k_msg k_sig m_out (pair.2 r))
        (decodeUVSig k_vk k_msg k_sig m_out (pair.2 r))) = fun _ => true)
  let anyHit : (Fin n → F2Vec k_msg) × (Fin m_syn → F2Vec D) → Bool := fun pair =>
    (List.finRange n).any fun i => badHit i pair.1 pair.2
  let D3 := finDistBind samp fun p => finDistMap (fun Y => (p.1, p.2, Y)) (M p.2)
  have hcover : D3.prob (fun t => !goodBool (t.1, t.2.2)) ≤
      D3.prob (fun t => badAcc t.2.1 t.2.2) + joint.prob anyHit := by
    have hD3 : D3.prob (fun t => badAcc t.2.1 t.2.2 || anyHit (t.1, t.2.2)) ≤
        D3.prob (fun t => badAcc t.2.1 t.2.2) + D3.prob (fun t => anyHit (t.1, t.2.2)) := by
      have hu : ∀ a : (Fin n → F2Vec k_msg) × (Fin n → F2Vec D) × (Fin m_syn → F2Vec D),
          (if (badAcc a.2.1 a.2.2 || anyHit (a.1, a.2.2)) = true then (1 : ℚ) else 0) ≤
          (if badAcc a.2.1 a.2.2 then 1 else 0) + (if anyHit (a.1, a.2.2) then 1 else 0) :=
        fun a => by cases badAcc a.2.1 a.2.2 <;> cases anyHit (a.1, a.2.2) <;> norm_num
      dsimp only [FinDist.prob]; rw [← D3.expect_add]; exact D3.expect_le_expect fun p _ => hu p.1
    have hany_eq : D3.prob (fun t => anyHit (t.1, t.2.2)) = joint.prob anyHit := by
      dsimp only [D3, joint]; rw [finDistProb_bind, finDistProb_bind]
      exact ratSum_congr fun q _ => congrArg (q.2 * ·)
        (by dsimp only; rw [finDistProb_map, finDistProb_map])
    have hpt : D3.prob (fun t => !goodBool (t.1, t.2.2)) ≤
        D3.prob (fun t => badAcc t.2.1 t.2.2 || anyHit (t.1, t.2.2)) := by
      apply D3.expect_le_expect
      rintro ⟨⟨ms, X, Y⟩, w⟩ hmem
      by_cases hng : (!goodBool (ms, Y)) = true
      · simp only [hng, ↓reduceIte]
        by_cases hba : badAcc X Y = true
        · simp [hba]
        · have hba_f : badAcc X Y = false := Bool.eq_false_iff.mpr hba
          have hX : ∀ i : Fin n, ∃ x, (∀ s : Fin k_vk, x ⟨s.val, by omega⟩ = vk s) ∧
              (Ver.eval x = fun _ => true) ∧ X i = encodeNC04Row Ver x := by
            dsimp only [D3, finDistBind, finDistMap] at hmem
            obtain ⟨p, hp, hmem2⟩ := List.mem_flatMap.mp hmem
            obtain ⟨Y', hY', hEq⟩ := List.mem_map.mp hmem2
            obtain ⟨Y0, _, hY0⟩ := List.mem_map.mp hY'
            have hXeq : X = p.1.2 := ((congrArg (fun q => q.1.2.1) hY0).trans
              (congrArg (fun q => q.1.2.1) hEq)).symm
            rw [hXeq]; exact hsamp_honest p hp
          obtain ⟨r, hr_val⟩ := hvalid_row X Y hX hba_f
          have hit_r : anyHit (ms, Y) = true := by
            by_contra hnh
            have hno : ∀ i : Fin n, decodeUVMsg k_vk k_msg k_sig m_out (Y r) ≠ ms i := fun i heq =>
              hnh (List.any_eq_true.mpr ⟨i, List.mem_finRange i,
                List.any_eq_true.mpr ⟨r, List.mem_finRange r, decide_eq_true heq⟩⟩)
            have hg : goodBool (ms, Y) = true := decide_eq_true ⟨r, hno, hvalid_eval (Y r) hr_val⟩
            rw [hg] at hng; simp at hng
          simp [hit_r]
      · have hng_f : (!goodBool (ms, Y)) = false := Bool.eq_false_iff.mpr hng
        simp only [hng_f, Bool.false_eq_true, ↓reduceIte]
        by_cases hb1 : (badAcc X Y || anyHit (ms, Y)) = true <;> simp [hb1]
    rw [← hany_eq]; exact le_trans hpt hD3
  have hany_bd : joint.prob anyHit ≤ (n : ℚ) * (E * (m_syn : ℚ) / (2 ^ k_msg : ℚ) + δ) := by
    have hu := finDistProb_any_le joint (List.finRange n) (fun i pair => badHit i pair.1 pair.2)
    calc joint.prob anyHit ≤ ratSum (List.finRange n) (fun i => joint.prob (fun pair => badHit i pair.1 pair.2)) := hu
      _ ≤ ratSum (List.finRange n) (fun _ => E * (m_syn : ℚ) / (2 ^ k_msg : ℚ) + δ) :=
          ratSum_le_ratSum fun i _ => hhit_i i
      _ = (n : ℚ) * (E * (m_syn : ℚ) / (2 ^ k_msg : ℚ) + δ) := by
          rw [ratSum_const, List.length_finRange]
  have hcomp : joint.prob goodBool + D3.prob (fun t => !goodBool (t.1, t.2.2)) = 1 := by
    have heq : D3.prob (fun t => !goodBool (t.1, t.2.2)) = joint.prob (fun pair => !goodBool pair) := by
      dsimp only [D3, joint]; rw [finDistProb_bind, finDistProb_bind]
      exact ratSum_congr fun q _ => congrArg (q.2 * ·)
        (by dsimp only; rw [finDistProb_map, finDistProb_map])
    rw [heq]; dsimp only [FinDist.prob]; rw [← joint.expect_add]
    have h1 : joint.expect (fun pair => (if goodBool pair then (1 : ℚ) else 0) +
          (if !goodBool pair then 1 else 0)) = joint.expect (fun _ => 1) := by
      dsimp only [FinDist.expect]; exact ratSum_congr fun p _ => by cases goodBool p.1 <;> simp
    rw [h1, joint.expect_const]
  linarith

/-- **UV '11 Assumption & Complexity-Class Guardrail (`uv11_conditional_guardrail`):**
Documents and packages why `UV '11` synthetic-data hardness is strictly conditional on
cryptographic one-way functions / locally-computable `NC⁰_4` PRGs (`DNRRV '09`), NOT `P ≠ NP`
or `TFNP`: any `(E, δ)`-DP `2`-way marginal sanitizer either fails row validity or violates
unforgeability of `Ver`. -/
theorem uv11_conditional_guardrail :
    ∀ {n m_syn k_vk k_msg k_sig m_out : Nat},
      1 ≤ n → 1 ≤ m_syn → 1 ≤ k_msg →
      ∀ (Ver : NC0Circuit 4 (k_vk + k_msg + k_sig) m_out) (vk : F2Vec k_vk)
      (validPair : F2Vec k_msg → FinDist (F2Vec k_sig)),
      (∀ msg p, p ∈ (validPair msg).weights → Ver.eval (pack3 vk msg p.1) = fun _ => true) →
      ∀ (E δ α γ_acc : ℚ), 1 ≤ E → 0 ≤ α →
      2 * ((k_vk : ℚ) + 161 * (m_out : ℚ)) * α ≤ 1 →
      ∀ (M : (Fin n → F2Vec (uvRowWidth (k_vk + k_msg + k_sig) m_out)) →
        FinDist (Fin m_syn → F2Vec (uvRowWidth (k_vk + k_msg + k_sig) m_out))),
      IsRowApproxDP M E δ →
      (∀ X, (∀ i : Fin n, ∃ x : F2Vec (k_vk + k_msg + k_sig),
        (∀ s : Fin k_vk, x ⟨s.val, by omega⟩ = vk s) ∧ (Ver.eval x = fun _ => true) ∧
        X i = encodeNC04Row Ver x) →
        (M X).prob (fun Y => (allTwoWayQueries (uvRowWidth (k_vk + k_msg + k_sig) m_out)).any
          fun q => decide (α < |twoWayMarginal Y q - twoWayMarginal X q|)) ≤ γ_acc) →
      1 - γ_acc - (n : ℚ) * (E * (m_syn : ℚ) / (2 ^ k_msg : ℚ) + δ) ≤
        (finDistBind (uvDatasetSampler Ver vk validPair n) fun p =>
          finDistMap (fun Y => (p.1, Y)) (M p.2)).prob (fun pair =>
          decide (∃ r : Fin m_syn,
            (∀ i : Fin n, decodeUVMsg k_vk k_msg k_sig m_out (pair.2 r) ≠ pair.1 i) ∧
            Ver.eval (pack3 vk (decodeUVMsg k_vk k_msg k_sig m_out (pair.2 r))
              (decodeUVSig k_vk k_msg k_sig m_out (pair.2 r))) = fun _ => true)) :=
  fun hn hm hk Ver vk vp hv E δ α γ hE hα ht M hdp hacc =>
    uv11_dp_synth_implies_nc04_forgery hn hm hk Ver vk vp hv E δ α γ hE hα ht M hdp hacc

/-- Embeds `glwRank2BilinearNC04 p q hq` into zero-key `UV` verification arity `0 + 2 * (p + q) + 0`. -/
def glwBilinearUVCircuit (p q : Nat) (hq : 1 ≤ q) :
    NC0Circuit 4 (0 + 2 * (p + q) + 0) (p * q) where
  vars j t := ⟨((glwRank2BilinearNC04 p q hq).vars j t).val, by omega⟩
  gate := (glwRank2BilinearNC04 p q hq).gate

/-- **Live `GLWGVToNC0AvoidCore` `NC⁰_4` Bridge (`uv11_glw_nc04_bridge`):**
Instantiates `encodeNC04Row` on `glwBilinearUVCircuit p q hq` (`GLWGVToNC0AvoidCore.glwRank2BilinearNC04`,
`quad4Gate`): every synthetic row-set `Y` matching `2`-way marginals within `α` enforces
`glwRank2BilinearNC04` evaluation except on at most `161 * (p * q) * α` fraction of rows. -/
theorem uv11_glw_nc04_bridge (n m p q : Nat) (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (X : Fin n → F2Vec (uvRowWidth (0 + 2 * (p + q) + 0) (p * q)))
    (Y : Fin m → F2Vec (uvRowWidth (0 + 2 * (p + q) + 0) (p * q))) {α : ℚ} (hα : 0 ≤ α)
    (hX : ∀ i : Fin n, ∃ x : F2Vec (0 + 2 * (p + q) + 0),
      ((glwRank2BilinearNC04 p q hq).eval (fun t => x ⟨t.val, by omega⟩) = fun _ => true) ∧
      X i = encodeNC04Row (glwBilinearUVCircuit p q hq) x)
    (hY : ∀ qry : TwoWayQuery (uvRowWidth (0 + 2 * (p + q) + 0) (p * q)),
      |twoWayMarginal Y qry - twoWayMarginal X qry| ≤ α) :
    (((List.finRange m).filter (fun i =>
      !isValidUVRow (glwBilinearUVCircuit p q hq) Fin.elim0 (Y i))).length : ℚ) / (m : ℚ) ≤
      161 * ((p * q : Nat) : ℚ) * α := by
  have h1 := uv11_twoWay_forces_nc04_validity (k_vk := 0) (k_msg := 2 * (p + q)) (k_sig := 0)
    hn hm (glwBilinearUVCircuit p q hq) Fin.elim0 X Y hα
    (fun i => let ⟨x, hx1, hx2⟩ := hX i; ⟨x, fun s => Fin.elim0 s, hx1, hx2⟩) hY
  simpa using h1

/-- Concrete `NC⁰_4` `quad4Gate` circuit on `4` input bits (`1` output gate). -/
def quad4SingletonCircuit : NC0Circuit 4 4 1 where
  vars := fun _ t => t
  gate := fun _ b => quad4Gate b

/-- Choice-free `decide` witness verifying that for all `16` Boolean inputs `b₀..b₃`,
`encodeNC04Row quad4SingletonCircuit` satisfies `2`-way marginal consistency and computes `quad4Gate`. -/
theorem quad4_twoWay_encoded_decide :
    ∀ b0 b1 b2 b3 : Bool,
      let x : F2Vec 4 := fun t =>
        if t.val == 0 then b0 else if t.val == 1 then b1 else if t.val == 2 then b2 else b3
      let r := encodeNC04Row quad4SingletonCircuit x
      let j0 : Fin 1 := ⟨0, by decide⟩
      (r (uvOutIdx 4 1 j0) == quad4Gate x) &&
      (r (uvPair01Idx 4 1 j0 b0 b1) == true) &&
      (r (uvPair23Idx 4 1 j0 b2 b3) == true) &&
      (r (uvQuadIdx 4 1 j0 b0 b1 b2 b3) == true) = true := by
  decide

end PNP.UV11NC0SyntheticDataHardnessCore
