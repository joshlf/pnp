/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Schoning83LowHighHierarchyCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Schöning (1983): `BPP ∩ NP ⊆ L_2`, Low–High Disjointness, Collapse, & Join Closure

This module continues the formalization of Uwe Schöning, *"A low and a high hierarchy within
`NP`"*, *Journal of Computer and System Sciences* **27**(1):14–28 (August 1983),
`doi:10.1016/0022-0000(83)90027-2`, building directly on the concrete clocked oracle-machine
foundations of `PNP.Schoning83LowHighHierarchyCore`.

## Main Results

1. **Polynomial-Hierarchy Collapse & Low–High Disjointness (Section 1, Flagship 1):**
   - `inSigmaP_collapse_above` and `phCollapsesTo_iff_step`: upward collapse propagation
     `Σ_{k+1}^P = Σ_k^P ↔ PH = Σ_k^P`.
   - `schoning83_low_high_disjoint_iff`: for every `k ≥ 0`,
     `(∃ A, LowLevel k A ∧ HighLevel k A) ↔ PHCollapsesTo k`
     (equivalently `∀ L, InSigmaP (k + 1) emptyOracle L ↔ InSigmaP k emptyOracle L`).
   - `schoning83_lh_hh_disjoint_iff_ph_infinite`:
     `(¬ ∃ A, LowHierarchy A ∧ HighHierarchy A) ↔ PHInfinite`.
   - `schoning83_np_complete_in_coNP_collapses_ph`: `HighLevel 0 A → InCoNP A → PHCollapsesTo 1`.
2. **`Σ_2^{P,A}` Quantifier Normal Form (Section 2):**
   - `inSigmaP_two_iff_exists_forall`: exact bidirectional equivalence between `InSigmaP 2 A L`
     and `∃ y (|y| ≤ wy(|x|)), ∀ z (|z| ≤ wz(|x|)), V^A(x, y, z) = true` for a uniformly
     polynomial-time clocked `OracleProg` verifier `V`, using the query-table verifier
     `tableAllEntriesOkProg` / `tableScan_entry_verified` from
     `PNP.Schoning83LowHighHierarchyCore`.
3. **Concrete Finite-Coin `BPP`, Pure-`ℕ` Majority Amplification, & Lautemann Covering
   (Section 3, Flagship 2):**
   - `InBPP`: concrete oracle-free uniformly polynomial-time clocked `OracleProg` with two-sided
     finite-coin error bound `3 * badCoins ≤ 2 ^ m`.
   - `bpp_majority_amplification`: pure-`ℕ` Chernoff counting via weight `2 ^ bad(f)` proving
     `9 ^ k * badTuples ≤ 8 ^ k * (2 ^ m) ^ (2 * k)` and `2 ^ s * badTuples ≤ (2 ^ m) ^ (12 * s)`.
   - `lautemann_exists_shifts` and `lautemann_no_cover`: exact `Finset` XOR-shift covering
     bounds `2 ^ R * |Bad|^R < (2 ^ R)^R` and `R * |Err| < 2 ^ R`.
   - `inSigmaP_two_of_bpp_oracle` and `schoning83_bpp_inter_np_subset_L2`: unconditional proof
     that `InBPP A → InNP A → LowLevel 2 A` (`BPP ∩ NP ⊆ L_2`).
   - `schoning83_np_complete_in_bpp_collapses_ph`: `HighLevel 0 A → InBPP A → PHCollapsesTo 2`.
4. **Closure Under Disjoint Union / Join `A ⊕ B` (Section 4, Flagship 3):**
   - Unconditional closure of `P^A`, `NP^A`, `co-NP^A`, `BPP`, `L_0`, `L_1`, `L_k ⊕ L_0` (`k ≥ 0`),
     `L_k ⊕ L_1` (`k ≥ 1`), `BPP ∩ NP ⊆ L_2`, and `H_k` (`A ∈ H_k ∧ B ∈ NP → A ⊕ B ∈ H_k` for all
     `k ≥ 0`) under `disjointUnionLang`, together with downward projections
     `A ⊕ B ∈ L_k → A ∈ L_k ∧ B ∈ L_k` and relativized join lowness.
   - **Honest scope note on `k ≥ 2` join closure:** General closure `A, B ∈ L_k → A ⊕ B ∈ L_k`
     for arbitrary `k ≥ 2` is relativization-sensitive and not unconditionally provable without
     additional assumptions (cf. Hemaspaandra–Jiang–Rothe–Watanabe 1998); accordingly, we prove
     all unconditionally valid join-closure cases (`H_k` for all `k`, `L_0`, `L_1`, `L_k ⊕ L_0`,
     `L_k ⊕ L_1` for `k ≥ 1`, `BPP ∩ NP ⊆ L_2`, and relativized lowness) rather than postulating
     an unprovable general `k ≥ 2` closure hypothesis.
-/

set_option autoImplicit false

namespace PNP.Schoning83

/-! ## Section 1: Polynomial-Hierarchy Collapse & Low–High Disjointness (§2–§3) -/

/-- The unrelativized polynomial hierarchy collapses to level `k`: `PH ⊆ Σ_k^P`. -/
def PHCollapsesTo (k : Nat) : Prop :=
  ∀ L : Lang, InPH L → InSigmaP k emptyOracle L

/-- The polynomial hierarchy collapses to some finite level `k`. -/
def PHCollapses : Prop :=
  ∃ k : Nat, PHCollapsesTo k

/-- The polynomial hierarchy is strictly infinite: every level `k` is properly contained in
level `k + 1`. -/
def PHInfinite : Prop :=
  ∀ k : Nat, ∃ L : Lang, InSigmaP (k + 1) emptyOracle L ∧ ¬ InSigmaP k emptyOracle L

/-- Upward collapse propagation: if `Σ_{k+1}^{P,A} ⊆ Σ_k^{P,A}`, then `Σ_{k+d}^{P,A} ⊆ Σ_k^{P,A}`
for all `d : Nat`. -/
theorem inSigmaP_collapse_above {k : Nat} {A : Oracle}
    (hstep : ∀ L : Lang, InSigmaP (k + 1) A L → InSigmaP k A L) :
    ∀ (d : Nat) (L : Lang), InSigmaP (k + d) A L → InSigmaP k A L
  | 0, _, hL => hL
  | d + 1, L, ⟨B, hB, hLB⟩ =>
    hstep L ⟨B, inSigmaP_collapse_above hstep d B hB, hLB⟩

/-- Full collapse characterization: `PH = Σ_k^P` holds iff `Σ_{k+1}^P ⊆ Σ_k^P`. -/
theorem phCollapsesTo_iff_step (k : Nat) :
    PHCollapsesTo k ↔ (∀ L : Lang, InSigmaP (k + 1) emptyOracle L → InSigmaP k emptyOracle L) := by
  constructor
  · intro hcol L hL
    exact hcol L ⟨k + 1, hL⟩
  · intro hstep L ⟨j, hLj⟩
    by_cases hj : j ≤ k
    · exact inSigmaP_mono_le hj hLj
    · have hk : k + (j - k) = j := by omega
      rw [← hk] at hLj
      exact inSigmaP_collapse_above hstep (j - k) L hLj

/-- Equivalent bidirectional characterization: `PH = Σ_k^P` iff `Σ_{k+1}^P = Σ_k^P`. -/
theorem phCollapsesTo_iff_eq (k : Nat) :
    PHCollapsesTo k ↔ (∀ L : Lang, InSigmaP (k + 1) emptyOracle L ↔ InSigmaP k emptyOracle L) := by
  rw [phCollapsesTo_iff_step]
  exact ⟨fun h L => ⟨h L, inSigmaP_mono⟩, fun h L => (h L).mp⟩

/-- Collapse monotonicity: if `PH` collapses to `k₁` and `k₁ ≤ k₂`, it collapses to `k₂`. -/
theorem phCollapsesTo_mono {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) (h : PHCollapsesTo k₁) :
    PHCollapsesTo k₂ :=
  fun L hL => inSigmaP_mono_le hk (h L hL)

/-- `PHInfinite` is the exact logical negation of `PHCollapses`. -/
theorem phInfinite_iff_not_phCollapses : PHInfinite ↔ ¬ PHCollapses := by
  constructor
  · rintro hinf ⟨k, hcol⟩
    obtain ⟨L, hL1, hLk⟩ := hinf k
    exact hLk ((phCollapsesTo_iff_step k).mp hcol L hL1)
  · intro hnot k
    by_contra hall
    push Not at hall
    exact hnot ⟨k, (phCollapsesTo_iff_step k).mpr hall⟩

/-- **Flagship Theorem 1 (Schöning 1983, Theorem 3.1 / Low–High Disjointness Criterion):**
For every level `k ≥ 0`, the intersection `L_k ∩ H_k` is nonempty if and only if the polynomial
hierarchy collapses to `Σ_k^P` (equivalently `Σ_{k+1}^P = Σ_k^P`). -/
theorem schoning83_low_high_disjoint_iff (k : Nat) :
    (∃ A : Lang, LowLevel k A ∧ HighLevel k A) ↔ PHCollapsesTo k := by
  rw [phCollapsesTo_iff_step]
  constructor
  · rintro ⟨A, hLow, hHigh⟩ L hL
    exact hLow.2 L (hHigh.2 L hL)
  · intro hstep
    refine ⟨emptyOracle, ⟨inPOracle_sub_inNPOracle (inPOracle_emptyOracle emptyOracle), fun _ h => h⟩,
      ⟨inPOracle_sub_inNPOracle (inPOracle_emptyOracle emptyOracle), fun L hL => hstep L hL⟩⟩

/-- Level-equality form of Flagship Theorem 1:
`(∃ A, LowLevel k A ∧ HighLevel k A) ↔ (∀ L, Σ_{k+1}^P L ↔ Σ_k^P L)`. -/
theorem schoning83_low_high_disjoint_iff_level_eq (k : Nat) :
    (∃ A : Lang, LowLevel k A ∧ HighLevel k A) ↔
      (∀ L : Lang, InSigmaP (k + 1) emptyOracle L ↔ InSigmaP k emptyOracle L) :=
  (schoning83_low_high_disjoint_iff k).trans (phCollapsesTo_iff_eq k)

/-- **Global Disjointness Criterion (Schöning 1983):**
The Low Hierarchy `LH = ⋃_k L_k` and the High Hierarchy `HH = ⋃_k H_k` are disjoint if and only if
the polynomial hierarchy is strictly infinite (`∀ k, Σ_k^P ≠ Σ_{k+1}^P`). -/
theorem schoning83_lh_hh_disjoint_iff_ph_infinite :
    (¬ ∃ A : Lang, LowHierarchy A ∧ HighHierarchy A) ↔ PHInfinite := by
  rw [phInfinite_iff_not_phCollapses]
  constructor
  · rintro hdisj ⟨k, hcol⟩
    obtain ⟨A, hL, hH⟩ := (schoning83_low_high_disjoint_iff k).mpr hcol
    exact hdisj ⟨A, ⟨k, hL⟩, ⟨k, hH⟩⟩
  · rintro hnot ⟨A, ⟨i, hLi⟩, ⟨j, hHj⟩⟩
    let k := max i j
    have hLk : LowLevel k A := lowLevel_mono_le (Nat.le_max_left i j) hLi
    have hHk : HighLevel k A := highLevel_mono_le (Nat.le_max_right i j) hHj
    exact hnot ⟨k, (schoning83_low_high_disjoint_iff k).mp ⟨A, hLk, hHk⟩⟩

/-- **Corollary (NP-Complete Language in `co-NP` Collapses `PH = NP`):**
If any `≤_T^p`-complete language `A ∈ H_0` for `NP` lies in `co-NP`, then `A ∈ L_1 ∩ H_1`,
collapsing the polynomial hierarchy to `Σ_1^P = NP`. -/
theorem schoning83_np_complete_in_coNP_collapses_ph {A : Lang}
    (hH0 : HighLevel 0 A) (hCoNP : InCoNP A) :
    PHCollapsesTo 1 := by
  have hL1 : LowLevel 1 A := (lowLevel_one_iff_np_inter_coNP A).mpr ⟨hH0.1, hCoNP⟩
  have hH1 : HighLevel 1 A := highLevel_mono hH0
  exact (schoning83_low_high_disjoint_iff 1).mp ⟨A, hL1, hH1⟩

/-! ## Section 2: `Σ_2^{P,A}` Quantifier Normal Form -/

/-- Helper: uniform polynomial clocking for `.xorWord p q`. -/
theorem uniformPolyClocked_xorWord {p q : OracleProg} {tp tq : PolyBound}
    (hp : UniformPolyClocked p tp) (hq : UniformPolyClocked q tq) :
    UniformPolyClocked (.xorWord p q) ((tp.scale 2).add ((tq.scale 2).add (PolyBound.const 1))) := by
  intro O x
  simp only [runProg]
  have h1 := hp O x; have h2 := hq O x
  have hl1 := Nat.le_trans (runProg_val_length_le_steps O p x) h1
  have hl2 := Nat.le_trans (runProg_val_length_le_steps O q x) h2
  have ha1 := (tp.scale 2).eval_add_le ((tq.scale 2).add (PolyBound.const 1)) x.length
  have ha2 := (tq.scale 2).eval_add_le (PolyBound.const 1) x.length
  rw [PolyBound.eval_scale] at ha1 ha2; rw [PolyBound.eval_const] at ha2; omega

/-- Helper: uniform polynomial clocking for `.takeLen p q`. -/
theorem uniformPolyClocked_takeLen {p q : OracleProg} {tp tq : PolyBound}
    (hp : UniformPolyClocked p tp) (hq : UniformPolyClocked q tq) :
    UniformPolyClocked (.takeLen p q) ((tp.scale 2).add ((tq.scale 2).add (PolyBound.const 1))) := by
  intro O x
  simp only [runProg]
  have h1 := hp O x; have h2 := hq O x
  have hl1 := Nat.le_trans (runProg_val_length_le_steps O p x) h1
  have hl2 := Nat.le_trans (runProg_val_length_le_steps O q x) h2
  have ha1 := (tp.scale 2).eval_add_le ((tq.scale 2).add (PolyBound.const 1)) x.length
  have ha2 := (tq.scale 2).eval_add_le (PolyBound.const 1) x.length
  rw [PolyBound.eval_scale] at ha1 ha2; rw [PolyBound.eval_const] at ha2; omega

/-- Helper: uniform polynomial clocking for `.dropLen p q`. -/
theorem uniformPolyClocked_dropLen {p q : OracleProg} {tp tq : PolyBound}
    (hp : UniformPolyClocked p tp) (hq : UniformPolyClocked q tq) :
    UniformPolyClocked (.dropLen p q) ((tp.scale 2).add ((tq.scale 2).add (PolyBound.const 1))) := by
  intro O x
  simp only [runProg]
  have h1 := hp O x; have h2 := hq O x
  have hl1 := Nat.le_trans (runProg_val_length_le_steps O p x) h1
  have hl2 := Nat.le_trans (runProg_val_length_le_steps O q x) h2
  have ha1 := (tp.scale 2).eval_add_le ((tq.scale 2).add (PolyBound.const 1)) x.length
  have ha2 := (tq.scale 2).eval_add_le (PolyBound.const 1) x.length
  rw [PolyBound.eval_scale] at ha1 ha2; rw [PolyBound.eval_const] at ha2; omega

/-- Helper: uniform polynomial clocking for `.cons b p`. -/
theorem uniformPolyClocked_cons (b : Bool) {p : OracleProg} {tp : PolyBound}
    (hp : UniformPolyClocked p tp) :
    UniformPolyClocked (.cons b p) (tp.add (PolyBound.const 1)) := by
  intro O x
  simp only [runProg]
  have h1 := hp O x
  have ha := tp.eval_add_le (PolyBound.const 1) x.length
  rw [PolyBound.eval_const] at ha; omega

/-- Helper: uniform polynomial clocking for `.head p`. -/
theorem uniformPolyClocked_head {p : OracleProg} {tp : PolyBound}
    (hp : UniformPolyClocked p tp) :
    UniformPolyClocked (.head p) (tp.add (PolyBound.const 1)) := by
  intro O x
  simp only [runProg]
  have h1 := hp O x
  have ha := tp.eval_add_le (PolyBound.const 1) x.length
  rw [PolyBound.eval_const] at ha; omega

/-- Helper: uniform polynomial clocking for `.tail p`. -/
theorem uniformPolyClocked_tail {p : OracleProg} {tp : PolyBound}
    (hp : UniformPolyClocked p tp) :
    UniformPolyClocked (.tail p) (tp.add (PolyBound.const 1)) := by
  intro O x
  simp only [runProg]
  have h1 := hp O x
  have ha := tp.eval_add_le (PolyBound.const 1) x.length
  rw [PolyBound.eval_const] at ha; omega

/-- Helper: if `(q, b, u)` is in `entries`, `lookupTableSpec entries q` is `some`. -/
private theorem lookupTableSpec_isSome_mem :
    ∀ {entries : List (Word × Bool × Word)} {q : Word} {b : Bool} {u : Word},
      (q, b, u) ∈ entries → (lookupTableSpec entries q).isSome = true
  | [], _, _, _, h => by cases h
  | (q', b', u') :: rest, q, b, u, h => by
    simp only [lookupTableSpec]
    by_cases hq : q' = q
    · simp [hq]
    · simp only [hq, ↓reduceIte]
      rcases List.mem_cons.mp h with hhead | htail
      · injection hhead with h1; exact absurd h1.symm hq
      · exact lookupTableSpec_isSome_mem htail

/-- Helper: if all entries in `entries` agree with `B`, any lookup result equals `B q`. -/
private theorem lookupTableSpec_val_of_all {B : Oracle} :
    ∀ {entries : List (Word × Bool × Word)} {q : Word} {b : Bool},
      (∀ e ∈ entries, e.2.1 = B e.1) → lookupTableSpec entries q = some b → b = B q
  | [], _, _, _, h => by simp [lookupTableSpec] at h
  | (q', b', u') :: rest, q, b, hall, h => by
    simp only [lookupTableSpec] at h
    by_cases hq : q' = q
    · subst hq
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact hall (q', b', u') List.mem_cons_self
    · simp only [hq, ↓reduceIte] at h
      exact lookupTableSpec_val_of_all (fun e he => hall e (List.mem_cons_of_mem _ he)) h

/-- **Exact `Σ_2^{P,A}` Quantifier Normal Form:**
A language `L` lies in `Σ_2^{P,A}` if and only if there exist a uniformly polynomial-time clocked
`OracleProg` verifier `V` and polynomial witness bounds `wy, wz` such that
`L x = true ↔ ∃ y (|y| ≤ wy(|x|)), ∀ z (|z| ≤ wz(|x|)), V^A(x, y, z) = true`. -/
theorem inSigmaP_two_iff_exists_forall (A L : Lang) :
    InSigmaP 2 A L ↔
      ∃ (V : OracleProg) (tV wy wz : PolyBound),
        UniformPolyClocked V tV ∧
        ∀ x : Word,
          L x = true ↔
            ∃ y : Word, y.length ≤ wy.eval x.length ∧
              ∀ z : Word, z.length ≤ wz.eval x.length →
                wordToBool (runProg A V (pairWord x (pairWord y z))).val = true := by
  constructor
  · rintro ⟨B, hB1, hLB⟩
    have hBnp : InNPOracle A B := (inSigmaP_one_iff A B).mp hB1
    rcases hBnp with ⟨vB, tB, wbB, htB, hvB⟩
    rcases hLB with ⟨vL, tL, wbL, htL, hvL⟩
    obtain ⟨TuB, hTuB⟩ := uniformPolyClocked_polyUnary wbB
    obtain ⟨TuL, hTuL⟩ := uniformPolyClocked_polyUnary wbL
    obtain ⟨Tlkp, hTlkp⟩ := uniformPolyClocked_tableLookup
    obtain ⟨Thas, hThas⟩ := uniformPolyClocked_tableHasKey
    -- Entry predicate on `pairWord z (encodeTableEntry q a u)`:
    -- if `a = true`, verify `|u| ≤ wbB(|q|) ∧ vB^A(q, u) = true`;
    -- if `a = false`, verify `|z| ≤ wbB(|q|) → vB^A(q, z) = false`.
    let zCtx : OracleProg := .fst .id
    let eP : OracleProg := .snd .id
    let qP : OracleProg := .fst eP
    let aP : OracleProg := .fst (.snd eP)
    let uP : OracleProg := .snd (.snd eP)
    let posCheck : OracleProg :=
      .andB (.lenLe uP (.comp (polyUnaryProg wbB) qP)) (.comp vB (OracleProg.pair qP uP))
    let negCheck : OracleProg :=
      OracleProg.orB (.notB (.lenLe zCtx (.comp (polyUnaryProg wbB) qP)))
        (.notB (.comp vB (OracleProg.pair qP zCtx)))
    let entryPred : OracleProg := .ite aP posCheck negCheck
    have hzCtx := uniformPolyClocked_fst_id
    have heP := uniformPolyClocked_snd_id
    have hqP := uniformPolyClocked_fst heP
    have haP := uniformPolyClocked_fst (uniformPolyClocked_snd heP)
    have huP := uniformPolyClocked_snd (uniformPolyClocked_snd heP)
    have hentryPred : ∃ Tep, UniformPolyClocked entryPred Tep :=
      ⟨_, uniformPolyClocked_ite haP
        (uniformPolyClocked_andB
          (uniformPolyClocked_lenLe huP (uniformPolyClocked_comp hTuB hqP))
          (uniformPolyClocked_comp htB (uniformPolyClocked_pair hqP huP)))
        (uniformPolyClocked_orB
          (uniformPolyClocked_notB (uniformPolyClocked_lenLe hzCtx (uniformPolyClocked_comp hTuB hqP)))
          (uniformPolyClocked_notB (uniformPolyClocked_comp htB (uniformPolyClocked_pair hqP hzCtx))))⟩
    rcases hentryPred with ⟨Tep, hTep⟩
    obtain ⟨Tall, hTall⟩ := uniformPolyClocked_tableAllEntriesOk hTep
    -- Input to `V` is `pairWord x (pairWord y z)` where `y = pairWord w T`.
    let xP : OracleProg := .fst .id
    let yzP : OracleProg := .snd .id
    let yP : OracleProg := .fst yzP
    let zP : OracleProg := .snd yzP
    let wP : OracleProg := .fst yP
    let tArgP : OracleProg := .snd yP
    let xwP : OracleProg := OracleProg.pair xP wP
    have hxP := uniformPolyClocked_fst_id
    have hyzP := uniformPolyClocked_snd_id
    have hyP := uniformPolyClocked_fst hyzP
    have hzP := uniformPolyClocked_snd hyzP
    have hwP := uniformPolyClocked_fst hyP
    have hTP := uniformPolyClocked_snd hyP
    have hxwP := uniformPolyClocked_pair hxP hwP
    have hbit : ∀ O inp arg,
        (runProg O tableLookupProg (pairWord (runProg O tArgP inp).val arg)).val =
          [inducedOracle O tableLookupProg (runProg O tArgP inp).val arg] := by
      intro O inp arg; simp [tableLookupProg, inducedOracle]
    obtain ⟨Tinl, hTinl⟩ := uniformPolyClocked_inlineOracleCtx htL hTlkp hTP hxwP hbit
    obtain ⟨Tqok, hTqok⟩ := uniformPolyClocked_allQueriesOkCtx htL hTlkp hThas hTP hxwP hbit
    let V : OracleProg :=
      .andB (.lenLe wP (.comp (polyUnaryProg wbL) xP))
        (.andB (.comp (tableAllEntriesOkProg entryPred) (OracleProg.pair zP tArgP))
          (.andB (.comp (allQueriesOkCtx tableLookupProg tableHasKeyProg vL)
              (OracleProg.pair tArgP xwP))
            (.comp (inlineOracleCtx tableLookupProg vL) (OracleProg.pair tArgP xwP))))
    have hV_clk : ∃ Tv, UniformPolyClocked V Tv :=
      ⟨_, uniformPolyClocked_andB
        (uniformPolyClocked_lenLe hwP (uniformPolyClocked_comp hTuL hxP))
        (uniformPolyClocked_andB
          (uniformPolyClocked_comp hTall (uniformPolyClocked_pair hzP hTP))
          (uniformPolyClocked_andB hTqok hTinl))⟩
    rcases hV_clk with ⟨Tv, hTv⟩
    let xwLenB : PolyBound := (PolyBound.lin.scale 2).add (wbL.add (PolyBound.const 2))
    let stepLB : PolyBound := tL.comp xwLenB
    let certB : PolyBound := wbB.comp stepLB
    let entryB : PolyBound := (stepLB.scale 2).add (certB.add (PolyBound.const 6))
    let tableB : PolyBound := stepLB.mul ((entryB.scale 2).add (PolyBound.const 2))
    let wy : PolyBound := (wbL.scale 2).add (tableB.add (PolyBound.const 2))
    let wz : PolyBound := certB
    refine ⟨V, Tv, wy, wz, hTv, fun x => ?_⟩
    rw [hvL x]
    constructor
    · rintro ⟨w, hw, hacc⟩
      let qs := (runProg B vL (pairWord x w)).queries
      have hcert : ∀ q : Word, ∃ u : Word,
          u.length ≤ wbB.eval q.length ∧
          (B q = true → wordToBool (runProg A vB (pairWord q u)).val = true) := by
        intro q
        cases hBq : B q with
        | true =>
          obtain ⟨u, hu, hok⟩ := (hvB q).mp hBq
          exact ⟨u, hu, fun _ => hok⟩
        | false =>
          exact ⟨[], Nat.zero_le _, fun h => absurd h (by decide)⟩
      choose certOf hcert_len hcert_ok using hcert
      let entries : List (Word × Bool × Word) := qs.map fun q => (q, B q, certOf q)
      let T := encodeTable entries
      have hxw_len : (pairWord x w).length ≤ xwLenB.eval x.length := by
        rw [pairWord_length]
        have h1 := (PolyBound.lin.scale 2).eval_add_le (wbL.add (PolyBound.const 2)) x.length
        have h2 := wbL.eval_add_le (PolyBound.const 2) x.length
        rw [PolyBound.eval_scale, PolyBound.eval_lin] at h1; rw [PolyBound.eval_const] at h2
        dsimp only [xwLenB]; omega
      have hsteps_le : (runProg B vL (pairWord x w)).steps ≤ stepLB.eval x.length :=
        Nat.le_trans (htL B _) (Nat.le_trans (tL.mono hxw_len) (tL.eval_comp_le xwLenB x.length))
      have hT_len : T.length ≤ tableB.eval x.length := by
        have hpack := packList_length_le (entryB.eval x.length)
          (entries.map fun e => encodeTableEntry e.1 e.2.1 e.2.2) (fun item hitem => by
            rcases List.mem_map.mp hitem with ⟨e, he, rfl⟩
            rcases List.mem_map.mp he with ⟨q, hq, rfl⟩
            have hql : q.length ≤ stepLB.eval x.length :=
              Nat.le_trans (runProg_query_length_le_steps B vL (pairWord x w) hq) hsteps_le
            have hul : (certOf q).length ≤ certB.eval x.length :=
              Nat.le_trans (hcert_len q)
                (Nat.le_trans (wbB.mono hql) (wbB.eval_comp_le stepLB x.length))
            simp only [encodeTableEntry, pairWord_length, List.length_singleton]
            have h1 := (stepLB.scale 2).eval_add_le (certB.add (PolyBound.const 6)) x.length
            have h2 := certB.eval_add_le (PolyBound.const 6) x.length
            rw [PolyBound.eval_scale] at h1; rw [PolyBound.eval_const] at h2
            dsimp only [entryB]; omega)
        have hlen_e : (entries.map fun e => encodeTableEntry e.1 e.2.1 e.2.2).length ≤
            stepLB.eval x.length := by
          simp only [List.length_map, entries]
          exact Nat.le_trans (runProg_queries_length_le_steps B vL (pairWord x w)) hsteps_le
        have hmul : (entries.map fun e => encodeTableEntry e.1 e.2.1 e.2.2).length *
            (2 * entryB.eval x.length + 2) ≤ tableB.eval x.length := by
          rw [show tableB.eval x.length = stepLB.eval x.length *
              ((entryB.scale 2).add (PolyBound.const 2)).eval x.length from PolyBound.eval_mul ..]
          have h1 := (entryB.scale 2).eval_add_le (PolyBound.const 2) x.length
          rw [PolyBound.eval_scale, PolyBound.eval_const] at h1
          exact Nat.mul_le_mul hlen_e h1
        exact Nat.le_trans hpack hmul
      refine ⟨pairWord w T, ?_, fun z _ => ?_⟩
      · rw [pairWord_length]
        have h1 := (wbL.scale 2).eval_add_le (tableB.add (PolyBound.const 2)) x.length
        have h2 := tableB.eval_add_le (PolyBound.const 2) x.length
        rw [PolyBound.eval_scale] at h1; rw [PolyBound.eval_const] at h2
        dsimp only [wy]; omega
      · have hind : inducedOracle A tableLookupProg T = tableOracle entries := by
          funext key; simp [inducedOracle, T, runProg_tableLookup_val]
        have hagree : ∀ q ∈ qs, B q = tableOracle entries q := by
          intro q hq
          have hmem : (q, B q, certOf q) ∈ entries := List.mem_map.mpr ⟨q, hq, rfl⟩
          have hsome := lookupTableSpec_isSome_mem hmem
          cases hlkp : lookupTableSpec entries q with
          | none => simp [hlkp] at hsome
          | some b =>
            have hall : ∀ e ∈ entries, e.2.1 = B e.1 := by
              intro e he; rcases List.mem_map.mp he with ⟨q', _, rfl⟩; rfl
            have hb := lookupTableSpec_val_of_all hall hlkp
            simp [tableOracle, hlkp, hb]
        have hcongr : runProg B vL (pairWord x w) = runProg (tableOracle entries) vL (pairWord x w) :=
          runProg_oracle_congr B (tableOracle entries) vL (pairWord x w) hagree
        have hbitT : ∀ key, (runProg A tableLookupProg (pairWord T key)).val =
            [inducedOracle A tableLookupProg T key] := fun key => by
          simp [tableLookupProg, inducedOracle]
        have hall_ent : entries.all (fun e =>
            wordToBool (runProg A entryPred (pairWord z (encodeTableEntry e.1 e.2.1 e.2.2))).val) = true := by
          rw [List.all_eq_true]
          intro e he
          rcases List.mem_map.mp he with ⟨q, _, rfl⟩
          cases hBq : B q with
          | true =>
            have hok := hcert_ok q hBq
            have hlen := hcert_len q
            simp [entryPred, posCheck, eP, qP, aP, uP, encodeTableEntry, runProg, runProg_pair_val,
              runProg_polyUnary_length, hlen, hok]
          | false =>
            simp only [entryPred, negCheck, zCtx, eP, qP, aP, encodeTableEntry, runProg,
              runProg_pair_val, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton,
              Bool.false_eq_true, ↓reduceIte, runProg_orB_val, runProg_polyUnary_length,
              Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le]
            by_cases hzl : z.length ≤ wbB.eval q.length
            · right
              cases hvb : wordToBool (runProg A vB (pairWord q z)).val with
              | false => rfl
              | true =>
                have hBt : B q = true := (hvB q).mpr ⟨z, hzl, hvb⟩
                rw [hBq] at hBt; cases hBt
            · left; omega
        have hall_q : (runProg (tableOracle entries) vL (pairWord x w)).queries.all
            (fun q => wordToBool (runProg A tableHasKeyProg (pairWord T q)).val) = true := by
          rw [← hcongr, List.all_eq_true]
          intro q hq
          rw [show T = encodeTable entries from rfl, runProg_tableHasKey_val, wordToBool_singleton]
          exact lookupTableSpec_isSome_mem (List.mem_map.mpr ⟨q, hq, rfl⟩)
        simp only [V, runProg, runProg_pair_val, xP, yzP, yP, zP, wP, tArgP, xwP, fstWord_pairWord,
          sndWord_pairWord, runProg_polyUnary_length, hw, decide_true, wordToBool_singleton,
          Bool.true_and]
        rw [show T = encodeTable entries from rfl, runProg_tableAllEntriesOk_val, hall_ent]
        rw [show encodeTable entries = T from rfl,
          runProg_allQueriesOkCtx_val A tableLookupProg tableHasKeyProg T hbitT vL (pairWord x w),
          runProg_inlineOracleCtx_val A tableLookupProg T hbitT vL (pairWord x w), hind, hall_q,
          ← hcongr]
        simpa using hacc
    · rintro ⟨y, _, hallz⟩
      let w := fstWord y
      let T := sndWord y
      have hbitT : ∀ key, (runProg A tableLookupProg (pairWord T key)).val =
          [inducedOracle A tableLookupProg T key] := fun key => by
        simp [tableLookupProg, inducedOracle]
      have hparse : ∀ z, z.length ≤ wz.eval x.length →
          w.length ≤ wbL.eval x.length ∧
          wordToBool (runProg A (tableAllEntriesOkProg entryPred) (pairWord z T)).val = true ∧
          (runProg (inducedOracle A tableLookupProg T) vL (pairWord x w)).queries.all
            (fun q => wordToBool (runProg A tableHasKeyProg (pairWord T q)).val) = true ∧
          wordToBool (runProg (inducedOracle A tableLookupProg T) vL (pairWord x w)).val = true := by
        intro z hz
        have hacc := hallz z hz
        simp only [V, runProg, runProg_pair_val, xP, yzP, yP, zP, wP, tArgP, xwP, fstWord_pairWord,
          sndWord_pairWord, runProg_polyUnary_length, wordToBool_singleton, Bool.and_eq_true,
          decide_eq_true_eq] at hacc
        rcases hacc with ⟨hw, hallT, hqok, hval⟩
        rw [runProg_allQueriesOkCtx_val A tableLookupProg tableHasKeyProg T hbitT vL (pairWord x w),
          wordToBool_singleton] at hqok
        rw [runProg_inlineOracleCtx_val A tableLookupProg T hbitT vL (pairWord x w)] at hval
        exact ⟨hw, hallT, hqok, hval⟩
      obtain ⟨hw, hall0, hqok, hval⟩ := hparse [] (Nat.zero_le _)
      rw [List.all_eq_true] at hqok
      have hxw_len : (pairWord x w).length ≤ xwLenB.eval x.length := by
        rw [pairWord_length]
        have h1 := (PolyBound.lin.scale 2).eval_add_le (wbL.add (PolyBound.const 2)) x.length
        have h2 := wbL.eval_add_le (PolyBound.const 2) x.length
        rw [PolyBound.eval_scale, PolyBound.eval_lin] at h1; rw [PolyBound.eval_const] at h2
        dsimp only [xwLenB]; omega
      have hsteps_le : (runProg (inducedOracle A tableLookupProg T) vL (pairWord x w)).steps ≤
          stepLB.eval x.length :=
        Nat.le_trans (htL _ _) (Nat.le_trans (tL.mono hxw_len) (tL.eval_comp_le xwLenB x.length))
      have hagree : ∀ q ∈ (runProg (inducedOracle A tableLookupProg T) vL (pairWord x w)).queries,
          inducedOracle A tableLookupProg T q = B q := by
        intro q hq
        have hfound := hqok q hq
        simp only [tableHasKeyProg, tableScanProg, runProg_normalizeBoolProg_val, runProg,
          runProg_pair_val, fstWord_pairWord, wordToBool_singleton] at hfound
        cases hans : inducedOracle A tableLookupProg T q with
        | true =>
          simp only [tableAllEntriesOkProg, runProg_normalizeBoolProg_val, runProg,
            runProg_pair_val, sndWord_pairWord, wordToBool_singleton] at hall0
          obtain ⟨e, he_key, he_ans, he_ok⟩ :=
            tableScan_entry_verified A entryPred [] T q T.length T hall0 hfound
          have he_ans' : wordToBool (fstWord (sndWord e)) = true := by
            rw [he_ans]
            simpa [inducedOracle, tableLookupProg, tableScanProg, runProg, runProg_pair_val] using hans
          simp only [entryPred, posCheck, eP, qP, aP, uP, runProg, runProg_pair_val,
            sndWord_pairWord, runProg_polyUnary_length, he_key, he_ans', ↓reduceIte,
            wordToBool_singleton, Bool.and_eq_true, decide_eq_true_eq] at he_ok
          exact ((hvB q).mpr ⟨sndWord (sndWord e), he_ok.1, he_ok.2⟩).symm
        | false =>
          have hql : q.length ≤ stepLB.eval x.length :=
            Nat.le_trans (runProg_query_length_le_steps _ vL (pairWord x w) hq) hsteps_le
          cases hBq : B q with
          | false => rfl
          | true =>
            obtain ⟨u, hu_len, hu_ok⟩ := (hvB q).mp hBq
            have hu_wz : u.length ≤ wz.eval x.length :=
              Nat.le_trans hu_len (Nat.le_trans (wbB.mono hql) (wbB.eval_comp_le stepLB x.length))
            have hallu := (hparse u hu_wz).2.1
            simp only [tableAllEntriesOkProg, runProg_normalizeBoolProg_val, runProg,
              runProg_pair_val, sndWord_pairWord, wordToBool_singleton] at hallu
            obtain ⟨e, he_key, he_ans, he_ok⟩ :=
              tableScan_entry_verified A entryPred u T q T.length T hallu hfound
            have he_ans' : wordToBool (fstWord (sndWord e)) = false := by
              rw [he_ans]
              simpa [inducedOracle, tableLookupProg, tableScanProg, runProg, runProg_pair_val] using hans
            simp only [entryPred, negCheck, zCtx, eP, qP, aP, runProg, runProg_pair_val,
              fstWord_pairWord, sndWord_pairWord, runProg_polyUnary_length, he_key, he_ans',
              Bool.false_eq_true, ↓reduceIte, runProg_orB_val, wordToBool_singleton,
              Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at he_ok
            rcases he_ok with hbad | hbad
            · exact absurd hu_len hbad
            · rw [hu_ok] at hbad; cases hbad
      have hcongr := runProg_oracle_congr (inducedOracle A tableLookupProg T) B vL (pairWord x w) hagree
      rw [hcongr] at hval
      exact ⟨w, hw, hval⟩
  · rintro ⟨V, tV, wy, wz, htV, hV⟩
    obtain ⟨TuZ, hTuZ⟩ := uniformPolyClocked_polyUnary wz
    obtain ⟨TuY, hTuY⟩ := uniformPolyClocked_polyUnary wy
    let B : Lang := fun u =>
      @decide (∃ z : Word, z.length ≤ wz.eval (fstWord u).length ∧
        wordToBool (runProg A V (pairWord (fstWord u) (pairWord (sndWord u) z))).val = false)
        (Classical.propDecidable _)
    have hB : InNPOracle A B := by
      let uP : OracleProg := .fst .id
      let zP : OracleProg := .snd .id
      let xP : OracleProg := .fst uP
      let yP : OracleProg := .snd uP
      let vB : OracleProg :=
        .andB (.lenLe zP (.comp (polyUnaryProg wz) xP))
          (.notB (.comp V (OracleProg.pair xP (OracleProg.pair yP zP))))
      have huP := uniformPolyClocked_fst_id
      have hzP := uniformPolyClocked_snd_id
      have hxP := uniformPolyClocked_fst huP
      have hyP := uniformPolyClocked_snd huP
      have hvB := uniformPolyClocked_andB
        (uniformPolyClocked_lenLe hzP (uniformPolyClocked_comp hTuZ hxP))
        (uniformPolyClocked_notB (uniformPolyClocked_comp htV
          (uniformPolyClocked_pair hxP (uniformPolyClocked_pair hyP hzP))))
      refine ⟨vB, _, wz, hvB, fun u => ?_⟩
      simp only [B, decide_eq_true_eq]
      constructor
      · rintro ⟨z, hz, hfalse⟩
        refine ⟨z, Nat.le_trans hz (wz.mono (fstWord_length_le u)), ?_⟩
        simp [vB, uP, zP, xP, yP, runProg, runProg_pair_val, runProg_polyUnary_length, hz, hfalse]
      · rintro ⟨z, _, hacc⟩
        simp only [vB, uP, zP, xP, yP, runProg, runProg_pair_val, fstWord_pairWord,
          sndWord_pairWord, runProg_polyUnary_length, wordToBool_singleton, Bool.and_eq_true,
          decide_eq_true_eq, Bool.not_eq_true'] at hacc
        exact ⟨z, hacc.1, hacc.2⟩
    have hLB : InNPOracle B L := by
      let vL : OracleProg := .notB (.query .id)
      have hvL : UniformPolyClocked vL ((PolyBound.lin.scale 2).add (PolyBound.const 3)) := by
        intro O inp
        simp only [vL, runProg]
        have h := (PolyBound.lin.scale 2).eval_add_le (PolyBound.const 3) inp.length
        rw [PolyBound.eval_scale, PolyBound.eval_lin, PolyBound.eval_const] at h; omega
      refine ⟨vL, _, wy, hvL, fun x => ?_⟩
      rw [hV x]
      constructor
      · rintro ⟨y, hy, hall⟩
        refine ⟨y, hy, ?_⟩
        simp only [vL, runProg, wordToBool_singleton, Bool.not_eq_true', B,
          decide_eq_false_iff_not, fstWord_pairWord, sndWord_pairWord]
        rintro ⟨z, hz, hfalse⟩
        have ht := hall z hz
        rw [ht] at hfalse; cases hfalse
      · rintro ⟨y, hy, hacc⟩
        simp only [vL, runProg, wordToBool_singleton, Bool.not_eq_true', B,
          decide_eq_false_iff_not, fstWord_pairWord, sndWord_pairWord] at hacc
        refine ⟨y, hy, fun z hz => ?_⟩
        cases hv : wordToBool (runProg A V (pairWord x (pairWord y z))).val with
        | true => rfl
        | false => exact absurd ⟨z, hz, hv⟩ hacc
    exact ⟨B, (inSigmaP_one_iff A B).mpr hB, hLB⟩

/-! ## Section 3: Finite-Coin `BPP`, Pure-`ℕ` Majority Amplification, & `BPP ∩ NP ⊆ L_2` -/

/-- **Concrete Finite-Coin `BPP`:**
A language `L` lies in `BPP` if there exist an oracle-free uniformly polynomial-time clocked
`OracleProg` `p` and coin-length polynomial `rp` such that on every input `x`, at most `1/3` of
the `2 ^ (rp.eval |x|)` random coin strings cause `p(x, r)` to disagree with `L x`
(expressed in pure `ℕ` as `3 * badCoins ≤ 2 ^ m`). -/
def InBPP (L : Lang) : Prop :=
  ∃ (p : OracleProg) (tp rp : PolyBound),
    p.isOracleFree = true ∧
    UniformPolyClocked p tp ∧
    ∀ x : Word,
      3 * ((Finset.univ : Finset (Fin (rp.eval x.length) → Bool)).filter
        fun r => wordToBool (runProg emptyOracle p (pairWord x (List.ofFn r))).val ≠ L x).card ≤
        2 ^ (rp.eval x.length)

/-- Pointwise bitwise XOR on fixed-length bit functions `Fin R → Bool`. -/
def xorFn {R : Nat} (u t : Fin R → Bool) : Fin R → Bool :=
  fun i => xor (u i) (t i)

/-- `xorFn` is commutative. -/
theorem xorFn_comm {R : Nat} (u t : Fin R → Bool) : xorFn u t = xorFn t u := by
  funext i; exact Bool.xor_comm (u i) (t i)

/-- `xorFn` is right-involutive. -/
theorem xorFn_involutive {R : Nat} (u t : Fin R → Bool) : xorFn (xorFn u t) t = u := by
  funext i; unfold xorFn; cases u i <;> cases t i <;> rfl

/-- `xorFn` is left-involutive. -/
theorem xorFn_involutive_left {R : Nat} (u t : Fin R → Bool) : xorFn u (xorFn u t) = t := by
  funext i; unfold xorFn; cases u i <;> cases t i <;> rfl

/-- Bitwise `xorWord` on `List.ofFn` agrees with `xorFn`. -/
theorem xorWord_ofFn : ∀ {R : Nat} (u t : Fin R → Bool),
    xorWord (List.ofFn u) (List.ofFn t) = List.ofFn (xorFn u t)
  | 0, _, _ => rfl
  | R + 1, u, t => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    simp only [xorWord, xorFn]
    congr 1
    exact xorWord_ofFn (fun i => u i.succ) (fun i => t i.succ)

/-- Every word `w` of exact length `R` equals `List.ofFn f` for some `f : Fin R → Bool`. -/
theorem exists_ofFn_of_length_eq {R : Nat} {w : Word} (hw : w.length = R) :
    ∃ f : Fin R → Bool, w = List.ofFn f := by
  refine ⟨fun i => w[i.val]'(by omega), ?_⟩
  apply List.ext_getElem
  · simp [hw]
  · intro i hi1 hi2; simp

/-- Explicit splitting equivalence `(α × (Fin T → α)) ≃ (Fin (T + 1) → α)`. -/
private def consFunEquiv (α : Type*) (T : Nat) : (α × (Fin T → α)) ≃ (Fin (T + 1) → α) where
  toFun p := Fin.cases p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by
    rcases p with ⟨a, g⟩
    ext <;> simp
  right_inv f := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp

/-- Cardinality of `(Fin T → α)` filtered by pointwise membership in `S : Finset α` equals
`S.card ^ T`. -/
theorem card_all_mem_pow {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    ∀ T : Nat, (Finset.univ.filter (fun g : Fin T → α => ∀ i : Fin T, g i ∈ S)).card = S.card ^ T
  | 0 => by
    have h : (Finset.univ.filter (fun g : Fin 0 → α => ∀ i : Fin 0, g i ∈ S)) = Finset.univ := by
      ext g; simp
    rw [h, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, pow_zero]
  | T + 1 => by
    let e := consFunEquiv α T
    have hbij : (Finset.univ.filter (fun g : Fin (T + 1) → α => ∀ i, g i ∈ S)).card =
        (Finset.univ.filter (fun p : α × (Fin T → α) => p.1 ∈ S ∧ ∀ i, p.2 i ∈ S)).card := by
      apply Finset.card_bij (fun g _ => e.symm g)
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        exact ⟨hg 0, fun i => hg i.succ⟩
      · intro g₁ _ g₂ _ heq
        exact e.symm.injective heq
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e p, ?_, e.symm_apply_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        refine Fin.cases ?_ ?_ i
        · exact hp.1
        · intro j; exact hp.2 j
    rw [hbij]
    have hprod : (Finset.univ.filter (fun p : α × (Fin T → α) => p.1 ∈ S ∧ ∀ i, p.2 i ∈ S)) =
        S ×ˢ (Finset.univ.filter (fun g : Fin T → α => ∀ i, g i ∈ S)) := by
      ext ⟨a, g⟩; simp
    rw [hprod, Finset.card_product, card_all_mem_pow S T, pow_succ']

/-- Exact pure-`ℕ` Chernoff moment identity: for any finite type `α` and bad subset `B`,
`∑ f : Fin T → α, 2 ^ |{i | f i ∈ B}| = (Fintype.card α + B.card) ^ T`. -/
theorem sum_two_pow_bad {α : Type*} [Fintype α] [DecidableEq α] (B : Finset α) :
    ∀ T : Nat,
      (∑ f : Fin T → α, 2 ^ (Finset.univ.filter (fun i : Fin T => f i ∈ B)).card) =
        (Fintype.card α + B.card) ^ T
  | 0 => by
    have huniv : (Finset.univ : Finset (Fin 0 → α)) = {Fin.elim0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
    rw [huniv, Finset.sum_singleton, pow_zero]
    simp
  | T + 1 => by
    let e := consFunEquiv α T
    have hrew : (∑ f : Fin (T + 1) → α,
          2 ^ (Finset.univ.filter (fun i : Fin (T + 1) => f i ∈ B)).card) =
        ∑ p : α × (Fin T → α),
          (if p.1 ∈ B then 2 else 1) *
            2 ^ (Finset.univ.filter (fun i : Fin T => p.2 i ∈ B)).card := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hcard : (Finset.univ.filter (fun i : Fin (T + 1) => e p i ∈ B)).card =
          (if p.1 ∈ B then 1 else 0) +
            (Finset.univ.filter (fun i : Fin T => p.2 i ∈ B)).card := by
        have h1 : (Finset.univ.filter (fun i : Fin (T + 1) => e p i ∈ B)).card =
            ∑ i : Fin (T + 1), if e p i ∈ B then 1 else 0 := by
          simp [Finset.sum_boole]
        have h2 : (Finset.univ.filter (fun i : Fin T => p.2 i ∈ B)).card =
            ∑ i : Fin T, if p.2 i ∈ B then 1 else 0 := by
          simp [Finset.sum_boole]
        rw [h1, h2, Fin.sum_univ_succ]
        rfl
      rw [hcard, pow_add]
      split_ifs <;> simp
    rw [hrew, Fintype.sum_prod_type]
    have hfac : ∀ a : α,
        (∑ g : Fin T → α, (if a ∈ B then 2 else 1) *
          2 ^ (Finset.univ.filter (fun i : Fin T => g i ∈ B)).card) =
        (if a ∈ B then 2 else 1) * (Fintype.card α + B.card) ^ T := by
      intro a
      rw [← Finset.mul_sum, sum_two_pow_bad B T]
    simp_rw [hfac, ← Finset.sum_mul]
    have hbase : (∑ a : α, if a ∈ B then (2 : Nat) else 1) = Fintype.card α + B.card := by
      have hsplit : (∑ a : α, if a ∈ B then (2 : Nat) else 1) =
          (∑ a : α, 1) + (∑ a : α, if a ∈ B then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> rfl
      rw [hsplit]
      simp
    rw [hbase, pow_succ']

/-- **Pure-`ℕ` `BPP` Majority Amplification (`9^k * badTuples ≤ 8^k * N^{2k}`):**
If a single trial errs on `B` with `3 * B.card ≤ Fintype.card α`, then in `2 * k` independent
trials the number of tuples hitting `B` at least `k` times satisfies
`9 ^ k * badTuples ≤ 8 ^ k * (Fintype.card α) ^ (2 * k)`. -/
theorem bpp_majority_amplification {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (hB : 3 * B.card ≤ Fintype.card α) (k : Nat) :
    9 ^ k *
      (Finset.univ.filter (fun f : Fin (2 * k) → α =>
        k ≤ (Finset.univ.filter (fun i : Fin (2 * k) => f i ∈ B)).card)).card ≤
      8 ^ k * (Fintype.card α) ^ (2 * k) := by
  let N := Fintype.card α
  let BadT := Finset.univ.filter (fun f : Fin (2 * k) → α =>
    k ≤ (Finset.univ.filter (fun i : Fin (2 * k) => f i ∈ B)).card)
  have h1 : 2 ^ k * BadT.card ≤
      ∑ f ∈ BadT, 2 ^ (Finset.univ.filter (fun i : Fin (2 * k) => f i ∈ B)).card := by
    calc 2 ^ k * BadT.card
        = ∑ _f ∈ BadT, 2 ^ k := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ f ∈ BadT, 2 ^ (Finset.univ.filter (fun i : Fin (2 * k) => f i ∈ B)).card := by
          refine Finset.sum_le_sum fun f hf => ?_
          simp only [BadT, Finset.mem_filter, Finset.mem_univ, true_and] at hf
          exact Nat.pow_le_pow_right (by omega) hf
  have h2 : ∑ f ∈ BadT, 2 ^ (Finset.univ.filter (fun i : Fin (2 * k) => f i ∈ B)).card ≤
      (N + B.card) ^ (2 * k) := by
    rw [← sum_two_pow_bad B (2 * k)]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have h3 : 3 * (N + B.card) ≤ 4 * N := by omega
  have h4 : (3 * (N + B.card)) ^ (2 * k) ≤ (4 * N) ^ (2 * k) := Nat.pow_le_pow_left h3 (2 * k)
  have h5 : (3 * (N + B.card)) ^ (2 * k) = 9 ^ k * (N + B.card) ^ (2 * k) := by
    rw [mul_pow, pow_mul]; norm_num
  have h6 : (4 * N) ^ (2 * k) = 2 ^ k * (8 ^ k * N ^ (2 * k)) := by
    rw [mul_pow, pow_mul, ← mul_assoc, ← mul_pow]; norm_num
  have h7 : 2 ^ k * (9 ^ k * BadT.card) ≤ 2 ^ k * (8 ^ k * N ^ (2 * k)) := by
    calc 2 ^ k * (9 ^ k * BadT.card)
        = 9 ^ k * (2 ^ k * BadT.card) := by ring
      _ ≤ 9 ^ k * (N + B.card) ^ (2 * k) := Nat.mul_le_mul_left _ (Nat.le_trans h1 h2)
      _ = (3 * (N + B.card)) ^ (2 * k) := h5.symm
      _ ≤ (4 * N) ^ (2 * k) := h4
      _ = 2 ^ k * (8 ^ k * N ^ (2 * k)) := h6
  exact Nat.le_of_mul_le_mul_left h7 (Nat.two_pow_pos k)

/-- Exponential error suppression: taking `T = 12 * s` (`k = 6 * s`) trials reduces error below
`2 ^ (-s)` in pure `ℕ`: `2 ^ s * badTuples ≤ N ^ (12 * s)`. -/
theorem bpp_amplification_exp {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (hB : 3 * B.card ≤ Fintype.card α) (s : Nat) :
    2 ^ s *
      (Finset.univ.filter (fun f : Fin (12 * s) → α =>
        6 * s ≤ (Finset.univ.filter (fun i : Fin (12 * s) => f i ∈ B)).card)).card ≤
      (Fintype.card α) ^ (12 * s) := by
  have hamp := bpp_majority_amplification B hB (6 * s)
  have h12 : 12 * s = 2 * (6 * s) := by omega
  have hcardEq : (Finset.univ.filter (fun f : Fin (12 * s) → α =>
        6 * s ≤ (Finset.univ.filter (fun i : Fin (12 * s) => f i ∈ B)).card)).card =
      (Finset.univ.filter (fun f : Fin (2 * (6 * s)) → α =>
        6 * s ≤ (Finset.univ.filter (fun i : Fin (2 * (6 * s)) => f i ∈ B)).card)).card := by
    let e := Equiv.arrowCongr (finCongr h12) (Equiv.refl α)
    apply Finset.card_bij (fun f _ => e f)
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have hc : (Finset.univ.filter (fun i : Fin (2 * (6 * s)) => e f i ∈ B)).card =
          (Finset.univ.filter (fun i : Fin (12 * s) => f i ∈ B)).card := by
        apply Finset.card_bij (fun i _ => (finCongr h12).symm i)
        · intro i hi; simpa [e, Equiv.arrowCongr] using hi
        · intro i₁ _ i₂ _ h; exact (finCongr h12).symm.injective h
        · intro j hj
          exact ⟨finCongr h12 j, by simpa [e, Equiv.arrowCongr] using hj,
            (finCongr h12).symm_apply_apply j⟩
      omega
    · intro f₁ _ f₂ _ h; exact e.injective h
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨e.symm g, ?_, e.apply_symm_apply g⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hc : (Finset.univ.filter (fun i : Fin (12 * s) => e.symm g i ∈ B)).card =
          (Finset.univ.filter (fun i : Fin (2 * (6 * s)) => g i ∈ B)).card := by
        apply Finset.card_bij (fun i _ => finCongr h12 i)
        · intro i hi; simpa [e, Equiv.arrowCongr] using hi
        · intro i₁ _ i₂ _ h; exact (finCongr h12).injective h
        · intro j hj
          exact ⟨(finCongr h12).symm j, by simpa [e, Equiv.arrowCongr] using hj,
            (finCongr h12).apply_symm_apply j⟩
      omega
  have hamp' : 9 ^ (6 * s) *
      (Finset.univ.filter (fun f : Fin (12 * s) → α =>
        6 * s ≤ (Finset.univ.filter (fun i : Fin (12 * s) => f i ∈ B)).card)).card ≤
      8 ^ (6 * s) * (Fintype.card α) ^ (12 * s) := by
    rw [hcardEq, h12]; exact hamp
  have h289 : 2 ^ s * 8 ^ (6 * s) ≤ 9 ^ (6 * s) := by
    rw [show 8 ^ (6 * s) = (8 ^ 6) ^ s from pow_mul 8 6 s,
      show 9 ^ (6 * s) = (9 ^ 6) ^ s from pow_mul 9 6 s, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) s
  have hmul : 9 ^ (6 * s) *
      (2 ^ s * (Finset.univ.filter (fun f : Fin (12 * s) → α =>
        6 * s ≤ (Finset.univ.filter (fun i : Fin (12 * s) => f i ∈ B)).card)).card) ≤
      9 ^ (6 * s) * (Fintype.card α) ^ (12 * s) := by
    calc 9 ^ (6 * s) * (2 ^ s * _)
        = 2 ^ s * (9 ^ (6 * s) * _) := by ring
      _ ≤ 2 ^ s * (8 ^ (6 * s) * (Fintype.card α) ^ (12 * s)) := Nat.mul_le_mul_left _ hamp'
      _ = (2 ^ s * 8 ^ (6 * s)) * (Fintype.card α) ^ (12 * s) := by ring
      _ ≤ 9 ^ (6 * s) * (Fintype.card α) ^ (12 * s) := Nat.mul_le_mul_right _ h289
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega))

/-- **Lautemann XOR-Shift Existence (Completeness):**
If `R ≥ 1` and `4 * Bad.card ≤ 2 ^ R`, then `2 ^ R * Bad.card ^ R < (2 ^ R) ^ R` and there exist
`R` XOR-shifts `t : Fin R → (Fin R → Bool)` covering every `u ∈ {0, 1}^R` with some
`u ⊕ t_i ∉ Bad`. -/
theorem lautemann_exists_shifts {R : Nat} (hR : 1 ≤ R) (Bad : Finset (Fin R → Bool))
    (hBad : 4 * Bad.card ≤ 2 ^ R) :
    ∃ t : Fin R → (Fin R → Bool), ∀ u : Fin R → Bool, ∃ i : Fin R, xorFn u (t i) ∉ Bad := by
  let Failing : Finset (Fin R → (Fin R → Bool)) :=
    Finset.univ.filter (fun t => ∃ u : Fin R → Bool, ∀ i : Fin R, xorFn u (t i) ∈ Bad)
  let FailAt (u : Fin R → Bool) : Finset (Fin R → (Fin R → Bool)) :=
    Finset.univ.filter (fun t => ∀ i : Fin R, xorFn u (t i) ∈ Bad)
  have hsub : Failing ⊆ Finset.univ.biUnion FailAt := by
    intro t ht
    simp only [Failing, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨u, hu⟩
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, by simp [FailAt, hu]⟩
  have hcard_u : ∀ u : Fin R → Bool, (FailAt u).card = Bad.card ^ R := by
    intro u
    have hbij : (FailAt u).card =
        (Finset.univ.filter (fun g : Fin R → (Fin R → Bool) => ∀ i, g i ∈ Bad)).card := by
      apply Finset.card_bij (fun t _ i => xorFn u (t i))
      · intro t ht
        simp only [FailAt, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ht
      · intro t₁ _ t₂ _ heq
        funext i
        have hi := congrFun heq i
        have := congrArg (xorFn u) hi
        simpa [xorFn_involutive_left] using this
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        refine ⟨fun i => xorFn u (g i), ?_, ?_⟩
        · simp only [FailAt, Finset.mem_filter, Finset.mem_univ, true_and]
          intro i; simpa [xorFn_involutive_left] using hg i
        · funext i; exact xorFn_involutive_left u (g i)
    rw [hbij, card_all_mem_pow Bad R]
  have hle : Failing.card ≤ 2 ^ R * Bad.card ^ R := by
    calc Failing.card
        ≤ (Finset.univ.biUnion FailAt).card := Finset.card_le_card hsub
      _ ≤ ∑ u : Fin R → Bool, (FailAt u).card := Finset.card_biUnion_le
      _ = ∑ _u : Fin R → Bool, Bad.card ^ R := Finset.sum_congr rfl fun u _ => hcard_u u
      _ = 2 ^ R * Bad.card ^ R := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, smul_eq_mul]
  have hlt : 2 ^ R * Bad.card ^ R < (2 ^ R) ^ R := by
    by_cases h0 : Bad.card = 0
    · rw [h0, zero_pow (by omega), Nat.mul_zero]
      exact Nat.pow_pos (Nat.two_pow_pos R)
    · have hpos : 0 < Bad.card ^ R := Nat.pow_pos (Nat.pos_of_ne_zero h0)
      have h24 : 2 ^ R < 4 ^ R := Nat.pow_lt_pow_left (by omega) (by omega)
      calc 2 ^ R * Bad.card ^ R
          < 4 ^ R * Bad.card ^ R := Nat.mul_lt_mul_of_pos_right h24 hpos
        _ = (4 * Bad.card) ^ R := (mul_pow 4 Bad.card R).symm
        _ ≤ (2 ^ R) ^ R := Nat.pow_le_pow_left hBad R
  have hlt_univ : Failing.card < (Finset.univ : Finset (Fin R → (Fin R → Bool))).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.lt_of_le_of_lt hle hlt
  have hne : (Finset.univ \ Failing).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub' : (Finset.univ : Finset (Fin R → (Fin R → Bool))) ⊆ Failing :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub'
    omega
  obtain ⟨t, ht⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Failing, Finset.mem_filter, not_exists,
    not_forall] at ht
  exact ⟨t, ht⟩

/-- **Lautemann Non-Covering (Soundness):**
If `R * Err.card < 2 ^ R`, then for ANY `R` XOR-shifts `t : Fin R → (Fin R → Bool)`, there exists
`u ∈ {0, 1}^R` such that `u ⊕ t_i ∉ Err` for every `i : Fin R`. -/
theorem lautemann_no_cover {R : Nat} (Err : Finset (Fin R → Bool))
    (hErr : R * Err.card < 2 ^ R) (t : Fin R → (Fin R → Bool)) :
    ∃ u : Fin R → Bool, ∀ i : Fin R, xorFn u (t i) ∉ Err := by
  let Covered : Finset (Fin R → Bool) :=
    Finset.univ.filter (fun u => ∃ i : Fin R, xorFn u (t i) ∈ Err)
  let CovAt (i : Fin R) : Finset (Fin R → Bool) :=
    Finset.univ.filter (fun u => xorFn u (t i) ∈ Err)
  have hsub : Covered ⊆ Finset.univ.biUnion CovAt := by
    intro u hu
    simp only [Covered, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [CovAt, hi]⟩
  have hcard_i : ∀ i : Fin R, (CovAt i).card = Err.card := by
    intro i
    apply Finset.card_bij (fun u _ => xorFn u (t i))
    · intro u hu; simp only [CovAt, Finset.mem_filter, Finset.mem_univ, true_and] at hu; exact hu
    · intro u₁ _ u₂ _ heq
      have := congrArg (fun v => xorFn v (t i)) heq
      simpa [xorFn_involutive] using this
    · intro v hv
      exact ⟨xorFn v (t i), by simp [CovAt, xorFn_involutive, hv], xorFn_involutive v (t i)⟩
  have hle : Covered.card ≤ R * Err.card := by
    calc Covered.card
        ≤ (Finset.univ.biUnion CovAt).card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin R, (CovAt i).card := Finset.card_biUnion_le
      _ = ∑ _i : Fin R, Err.card := Finset.sum_congr rfl fun i _ => hcard_i i
      _ = R * Err.card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hlt_univ : Covered.card < (Finset.univ : Finset (Fin R → Bool)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.lt_of_le_of_lt hle hErr
  have hne : (Finset.univ \ Covered).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨u, hu⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Covered, Finset.mem_filter,
    not_exists] at hu
  exact ⟨u, hu⟩

/-- Union bound over a finite list of predicates, scaled by `S`. -/
theorem mul_card_filter_exists_mem_list {α β : Type*} [Fintype α] [DecidableEq α]
    (P : β → α → Prop) [∀ b a, Decidable (P b a)] (S B : Nat) :
    ∀ (L : List β), (∀ b ∈ L, S * (Finset.univ.filter (P b)).card ≤ B) →
      S * (Finset.univ.filter (fun a => ∃ b ∈ L, P b a)).card ≤ L.length * B
  | [], _ => by simp
  | b :: bs, hall => by
    have hsub : Finset.univ.filter (fun a => ∃ x ∈ b :: bs, P x a) ⊆
        Finset.univ.filter (P b) ∪ Finset.univ.filter (fun a => ∃ x ∈ bs, P x a) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
        Finset.mem_union] at ha ⊢
      rcases ha with ⟨x, rfl | hx, hP⟩
      · exact Or.inl hP
      · exact Or.inr ⟨x, hx, hP⟩
    have hcard := Nat.le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hb := hall b List.mem_cons_self
    have hbs := mul_card_filter_exists_mem_list P S B bs
      (fun x hx => hall x (List.mem_cons_of_mem b hx))
    simp only [List.length_cons]
    have hmul : S * (Finset.univ.filter (fun a => ∃ x ∈ b :: bs, P x a)).card ≤
        S * (Finset.univ.filter (P b)).card +
        S * (Finset.univ.filter (fun a => ∃ x ∈ bs, P x a)).card := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left S hcard
    have hsucc : (bs.length + 1) * B = B + bs.length * B := by ring
    omega

/-- Prefix-projection counting lemma: if `m ≤ M`, extending an `m`-bit predicate to `M`-bit strings
by taking the first `m` bits multiplies the filtered cardinality by `2 ^ (M - m)`. -/
theorem card_filter_prefix {m M : Nat} (hm : m ≤ M) (P : Word → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun r : Fin M → Bool => P ((List.ofFn r).take m))).card =
      (Finset.univ.filter (fun r : Fin m → Bool => P (List.ofFn r))).card * 2 ^ (M - m) := by
  let joinFn : (Fin m → Bool) × (Fin (M - m) → Bool) → (Fin M → Bool) :=
    fun p i => if h : i.val < m then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - m, by omega⟩
  let splitFn : (Fin M → Bool) → (Fin m → Bool) × (Fin (M - m) → Bool) :=
    fun r => (fun i => r ⟨i.val, by omega⟩, fun j => r ⟨m + j.val, by omega⟩)
  have htake : ∀ p : (Fin m → Bool) × (Fin (M - m) → Bool),
      (List.ofFn (joinFn p)).take m = List.ofFn p.1 := by
    intro p
    apply List.ext_getElem
    · simp [hm]
    · intro i hi1 hi2
      simp only [List.getElem_take, List.getElem_ofFn, joinFn]
      have him : i < m := by simpa [hm] using hi1
      simp [him]
  have hleft : ∀ p, splitFn (joinFn p) = p := by
    intro ⟨a, b⟩
    ext i
    · simp [splitFn, joinFn, i.isLt]
    · simp [splitFn, joinFn]
  have hright : ∀ r, joinFn (splitFn r) = r := by
    intro r
    funext i
    simp only [joinFn, splitFn]
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; dsimp; omega
  have hbij : (Finset.univ.filter (fun r : Fin M → Bool => P ((List.ofFn r).take m))).card =
      ((Finset.univ.filter (fun a : Fin m → Bool => P (List.ofFn a))) ×ˢ
        (Finset.univ : Finset (Fin (M - m) → Bool))).card := by
    apply Finset.card_bij (fun r _ => splitFn r)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true] at hr ⊢
      have heq : (List.ofFn r).take m = List.ofFn (splitFn r).1 := by
        conv_lhs => rw [← hright r]
        exact htake (splitFn r)
      rwa [← heq]
    · intro r₁ _ r₂ _ heq
      rw [← hright r₁, ← hright r₂, heq]
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
      refine ⟨joinFn p, ?_, hleft p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, htake]
      exact hp
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-- Explicit bijection between `T` independent `m`-bit strings and a single `(T * m)`-bit string
(for `0 < m`). -/
def splitCoinsEquiv (T m : Nat) (hm : 0 < m) :
    (Fin T → (Fin m → Bool)) ≃ (Fin (T * m) → Bool) where
  toFun f p :=
    f ⟨p.val / m, Nat.div_lt_of_lt_mul (Nat.mul_comm T m ▸ p.isLt)⟩
      ⟨p.val % m, Nat.mod_lt _ hm⟩
  invFun u i j :=
    u ⟨i.val * m + j.val, by
      have hi : i.val + 1 ≤ T := i.isLt
      have h1 : (i.val + 1) * m ≤ T * m := Nat.mul_le_mul_right m hi
      have h2 : (i.val + 1) * m = i.val * m + m := Nat.succ_mul i.val m
      omega⟩
  left_inv f := by
    funext i j
    have hdiv : (i.val * m + j.val) / m = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    have hmod : (i.val * m + j.val) % m = j.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    simp [hdiv, hmod]
  right_inv u := by
    funext p
    have hdm : p.val / m * m + p.val % m = p.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod p.val m
    simp [hdm]

/-- Taking the first `m` bits of `List.ofFn (splitCoinsEquiv (T + 1) m hm f)` yields
`List.ofFn (f 0)`. -/
theorem take_ofFn_splitCoinsEquiv (T m : Nat) (hm : 0 < m)
    (f : Fin (T + 1) → (Fin m → Bool)) :
    (List.ofFn (splitCoinsEquiv (T + 1) m hm f)).take m = List.ofFn (f 0) := by
  have hmle : m ≤ (T + 1) * m := by
    rw [Nat.succ_mul]; exact Nat.le_add_left m (T * m)
  apply List.ext_getElem
  · simp [hmle]
  · intro i hi1 hi2
    have him : i < m := by simpa [hmle] using hi1
    simp only [List.getElem_take, List.getElem_ofFn, splitCoinsEquiv, Equiv.coe_fn_mk]
    have hdiv : i / m = 0 := Nat.div_eq_of_lt him
    have hmod : i % m = i := Nat.mod_eq_of_lt him
    simp [hdiv, hmod]

/-- Dropping the first `m` bits of `List.ofFn (splitCoinsEquiv (T + 1) m hm f)` yields
`List.ofFn (splitCoinsEquiv T m hm (fun i => f i.succ))`. -/
theorem drop_ofFn_splitCoinsEquiv (T m : Nat) (hm : 0 < m)
    (f : Fin (T + 1) → (Fin m → Bool)) :
    (List.ofFn (splitCoinsEquiv (T + 1) m hm f)).drop m =
      List.ofFn (splitCoinsEquiv T m hm (fun i => f i.succ)) := by
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_ofFn, Nat.succ_mul]
    omega
  · intro i hi1 hi2
    simp only [List.getElem_drop, List.getElem_ofFn, splitCoinsEquiv, Equiv.coe_fn_mk]
    have hdiv : (m + i) / m = i / m + 1 := by
      rw [Nat.add_comm, Nat.add_div_right _ hm]
    have hmod : (m + i) % m = i % m := by
      rw [Nat.add_comm, Nat.add_mod_right]
    simp [hdiv, hmod, Fin.succ]

/-- All binary words of exact length `n`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- `wordsOfLen n` has length `2 ^ n`. -/
theorem wordsOfLen_length : ∀ n, (wordsOfLen n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [wordsOfLen, List.length_append, List.length_map, wordsOfLen_length n, pow_succ]
    omega

/-- Membership in `wordsOfLen n` is exact length equality `w.length = n`. -/
theorem mem_wordsOfLen_iff : ∀ {n : Nat} {w : Word}, w ∈ wordsOfLen n ↔ w.length = n
  | 0, w => by cases w <;> simp [wordsOfLen]
  | n + 1, w => by
    cases w with
    | nil => simp [wordsOfLen]
    | cons b bs =>
      cases b <;> simp [wordsOfLen, mem_wordsOfLen_iff]

/-- All binary words of length `≤ n`. -/
def wordsUpTo : Nat → List Word
  | 0 => [[]]
  | n + 1 => wordsOfLen (n + 1) ++ wordsUpTo n

/-- `wordsUpTo n` has strictly fewer than `2 ^ (n + 1)` elements. -/
theorem wordsUpTo_length_lt : ∀ n, (wordsUpTo n).length < 2 ^ (n + 1)
  | 0 => by decide
  | n + 1 => by
    simp only [wordsUpTo, List.length_append, wordsOfLen_length]
    have ih := wordsUpTo_length_lt n
    rw [pow_succ (2 : Nat) (n + 1)]
    omega

/-- Membership in `wordsUpTo n` is exact length bound `w.length ≤ n`. -/
theorem mem_wordsUpTo_iff : ∀ {n : Nat} {w : Word}, w ∈ wordsUpTo n ↔ w.length ≤ n
  | 0, w => by cases w <;> simp [wordsUpTo]
  | n + 1, w => by
    simp only [wordsUpTo, List.mem_append, mem_wordsOfLen_iff, mem_wordsUpTo_iff]
    omega

/-- Single iteration step of the amplified `BPP` oracle `ampOracleProg`:
given `pairWord (pairWord (pairWord x r) q) (pairWord (pairWord tCnt fCnt) rem)`, pops one block
of length `mMax(|x|)` from `rem`, takes its `rp(|q|)`-bit prefix, runs the base `BPP` program `p`
on `(q, coin)`, and increments unary `tCnt` or `fCnt`. -/
def ampStepProg (p : OracleProg) (rp mMaxPoly : PolyBound) : OracleProg :=
  let inp : OracleProg := .fst .id
  let ctx : OracleProg := .fst inp
  let xP : OracleProg := .fst ctx
  let qP : OracleProg := .snd inp
  let acc : OracleProg := .snd .id
  let cnts : OracleProg := .fst acc
  let tCnt : OracleProg := .fst cnts
  let fCnt : OracleProg := .snd cnts
  let rem : OracleProg := .snd acc
  let mMaxP : OracleProg := .comp (polyUnaryProg mMaxPoly) xP
  let mqP : OracleProg := .comp (polyUnaryProg rp) qP
  let blk : OracleProg := .takeLen mMaxP rem
  let rem' : OracleProg := .dropLen mMaxP rem
  let coin : OracleProg := .takeLen mqP blk
  let bit : OracleProg := .comp p (OracleProg.pair qP coin)
  let newCnts : OracleProg :=
    .ite bit (OracleProg.pair (.cons true tCnt) fCnt) (OracleProg.pair tCnt (.cons true fCnt))
  OracleProg.pair newCnts rem'

/-- Amplified `BPP` oracle program taking `pairWord (pairWord x r) q`: runs `T(|x|)` independent
trials of `p` using consecutive `mMax(|x|)`-bit blocks of `r`, and outputs strict majority
`[decide (fCnt.length < tCnt.length)]`. -/
def ampOracleProg (p : OracleProg) (rp mMaxPoly tPoly : PolyBound) : OracleProg :=
  let xP : OracleProg := .fst (.fst .id)
  let rP : OracleProg := .snd (.fst .id)
  let loopRes : OracleProg :=
    .iter (.comp (polyUnaryProg tPoly) xP)
      (OracleProg.pair (OracleProg.pair (.const []) (.const [])) rP)
      (ampStepProg p rp mMaxPoly)
  .notB (.lenLe (.fst (.fst loopRes)) (.snd (.fst loopRes)))

/-- If `p` is oracle-free, `ampOracleProg p rp mMaxPoly tPoly` is oracle-free. -/
theorem ampOracleProg_isOracleFree {p : OracleProg} (hp : p.isOracleFree = true)
    (rp mMaxPoly tPoly : PolyBound) :
    (ampOracleProg p rp mMaxPoly tPoly).isOracleFree = true := by
  simp [ampOracleProg, ampStepProg, OracleProg.isOracleFree, OracleProg.isOracleFree_pair,
    polyUnaryProg_isOracleFree, hp]

/-- Exact accumulator-invariant semantics of `ampStepProg` over `T` blocks on arbitrary `rem`. -/
private theorem runIter_ampStep_spec (O : Oracle) (p : OracleProg) (rp mMaxPoly : PolyBound)
    (hp : p.isOracleFree = true) (x r q : Word) :
    ∀ (T : Nat) (tCnt fCnt rem : Word),
      ∃ t' f' rem' : Word,
        (runProg.runIter O (ampStepProg p rp mMaxPoly) (pairWord (pairWord x r) q) T
          (pairWord (pairWord tCnt fCnt) rem)).val = pairWord (pairWord t' f') rem' ∧
        t'.length + f'.length = tCnt.length + fCnt.length + T ∧
        rem'.length ≤ rem.length
  | 0, tCnt, fCnt, rem => ⟨tCnt, fCnt, rem, by simp [runProg.runIter], by omega, Nat.le_refl _⟩
  | T + 1, tCnt, fCnt, rem => by
    let inp := pairWord (pairWord x r) q
    let mMax := mMaxPoly.eval x.length
    let mq := rp.eval q.length
    let coin := (rem.take mMax).take mq
    let b := wordToBool (runProg emptyOracle p (pairWord q coin)).val
    have hstep : (runProg O (ampStepProg p rp mMaxPoly)
        (pairWord inp (pairWord (pairWord tCnt fCnt) rem))).val =
        pairWord (pairWord (if b then true :: tCnt else tCnt) (if b then fCnt else true :: fCnt))
          (rem.drop mMax) := by
      have hpeq : runProg O p (pairWord q coin) = runProg emptyOracle p (pairWord q coin) :=
        runProg_oracleFree_eq O emptyOracle p hp _
      simp only [ampStepProg, inp, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
        runProg_polyUnary_length]
      rw [hpeq]
      cases hb : wordToBool (runProg emptyOracle p (pairWord q coin)).val <;>
        simp [b, mMax, mq, coin, hb]
    rw [runProg.runIter, hstep]
    obtain ⟨t', f', rem', hval, hsum, hrem⟩ :=
      runIter_ampStep_spec O p rp mMaxPoly hp x r q T
        (if b then true :: tCnt else tCnt) (if b then fCnt else true :: fCnt) (rem.drop mMax)
    refine ⟨t', f', rem', hval, ?_, Nat.le_trans hrem (by simp)⟩
    cases hb : b <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, List.length_cons] at hsum <;> omega

/-- Exact block-by-block counting semantics of `ampStepProg` on `List.ofFn (splitCoinsEquiv T m hm f)`:
counts exactly how many `i : Fin T` make `p(q, (List.ofFn (f i)).take mq) = true`. -/
private theorem runIter_ampStep_counts (O : Oracle) (p : OracleProg) (rp mMaxPoly : PolyBound)
    (hp : p.isOracleFree = true) (x r q : Word) (hm : 0 < mMaxPoly.eval x.length) :
    ∀ (T : Nat) (f : Fin T → (Fin (mMaxPoly.eval x.length) → Bool)) (tCnt fCnt : Word),
      let res := (runProg.runIter O (ampStepProg p rp mMaxPoly) (pairWord (pairWord x r) q) T
        (pairWord (pairWord tCnt fCnt)
          (List.ofFn (splitCoinsEquiv T (mMaxPoly.eval x.length) hm f)))).val
      (fstWord (fstWord res)).length =
        tCnt.length +
          (Finset.univ.filter (fun i : Fin T =>
            wordToBool (runProg emptyOracle p
              (pairWord q ((List.ofFn (f i)).take (rp.eval q.length)))).val = true)).card ∧
      (sndWord (fstWord res)).length =
        fCnt.length +
          (Finset.univ.filter (fun i : Fin T =>
            wordToBool (runProg emptyOracle p
              (pairWord q ((List.ofFn (f i)).take (rp.eval q.length)))).val = false)).card
  | 0, f, tCnt, fCnt => by
    simp [runProg.runIter]
  | T + 1, f, tCnt, fCnt => by
    let inp := pairWord (pairWord x r) q
    let mMax := mMaxPoly.eval x.length
    let mq := rp.eval q.length
    let w := List.ofFn (splitCoinsEquiv (T + 1) mMax hm f)
    have htake : w.take mMax = List.ofFn (f 0) := take_ofFn_splitCoinsEquiv T mMax hm f
    have hdrop : w.drop mMax = List.ofFn (splitCoinsEquiv T mMax hm (fun i => f i.succ)) :=
      drop_ofFn_splitCoinsEquiv T mMax hm f
    let b := wordToBool (runProg emptyOracle p (pairWord q ((List.ofFn (f 0)).take mq))).val
    have hpeq : runProg O p (pairWord q ((w.take mMax).take mq)) =
        runProg emptyOracle p (pairWord q ((List.ofFn (f 0)).take mq)) := by
      rw [htake]; exact runProg_oracleFree_eq O emptyOracle p hp _
    have hstep : (runProg O (ampStepProg p rp mMaxPoly)
        (pairWord inp (pairWord (pairWord tCnt fCnt) w))).val =
        pairWord (pairWord (if b then true :: tCnt else tCnt) (if b then fCnt else true :: fCnt))
          (List.ofFn (splitCoinsEquiv T mMax hm (fun i => f i.succ))) := by
      simp only [ampStepProg, inp, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
        runProg_polyUnary_length]
      rw [hpeq, hdrop]
      cases hb : wordToBool (runProg emptyOracle p (pairWord q ((List.ofFn (f 0)).take mq))).val <;>
        simp [b, mMax, mq, hb]
    have hih := runIter_ampStep_counts O p rp mMaxPoly hp x r q hm T (fun i => f i.succ)
      (if b then true :: tCnt else tCnt) (if b then fCnt else true :: fCnt)
    have hcntT : (Finset.univ.filter (fun i : Fin (T + 1) =>
          wordToBool (runProg emptyOracle p
            (pairWord q ((List.ofFn (f i)).take mq))).val = true)).card =
        (if b = true then 1 else 0) +
          (Finset.univ.filter (fun i : Fin T =>
            wordToBool (runProg emptyOracle p
              (pairWord q ((List.ofFn (f i.succ)).take mq))).val = true)).card := by
      simp only [Finset.card_filter, Fin.sum_univ_succ]; rfl
    have hcntF : (Finset.univ.filter (fun i : Fin (T + 1) =>
          wordToBool (runProg emptyOracle p
            (pairWord q ((List.ofFn (f i)).take mq))).val = false)).card =
        (if b = false then 1 else 0) +
          (Finset.univ.filter (fun i : Fin T =>
            wordToBool (runProg emptyOracle p
              (pairWord q ((List.ofFn (f i.succ)).take mq))).val = false)).card := by
      simp only [Finset.card_filter, Fin.sum_univ_succ]; rfl
    change (fstWord (fstWord (runProg.runIter O (ampStepProg p rp mMaxPoly) inp (T + 1)
          (pairWord (pairWord tCnt fCnt) w)).val)).length = _ ∧
        (sndWord (fstWord (runProg.runIter O (ampStepProg p rp mMaxPoly) inp (T + 1)
          (pairWord (pairWord tCnt fCnt) w)).val)).length = _
    rw [runProg.runIter, hstep]
    rcases hih with ⟨hihT, hihF⟩
    dsimp only [inp, mMax, mq] at hcntT hcntF hihT hihF ⊢
    rw [hcntT, hcntF]
    cases hb : b <;>
      simp only [hb, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, List.length_cons] at hihT hihF ⊢ <;>
      exact ⟨by omega, by omega⟩

/-- `ampOracleProg` is uniformly polynomial-time clocked. -/
theorem uniformPolyClocked_ampOracleProg {p : OracleProg} {tp : PolyBound}
    (htp : UniformPolyClocked p tp)
    (rp mMaxPoly tPoly : PolyBound) :
    ∃ T : PolyBound, UniformPolyClocked (ampOracleProg p rp mMaxPoly tPoly) T := by
  obtain ⟨Tum, hTum⟩ := uniformPolyClocked_polyUnary mMaxPoly
  obtain ⟨Tur, hTur⟩ := uniformPolyClocked_polyUnary rp
  obtain ⟨Tut, hTut⟩ := uniformPolyClocked_polyUnary tPoly
  have hstep : ∃ Ts, UniformPolyClocked (ampStepProg p rp mMaxPoly) Ts := by
    have hinp := uniformPolyClocked_fst_id
    have hctx := uniformPolyClocked_fst hinp
    have hxP := uniformPolyClocked_fst hctx
    have hqP := uniformPolyClocked_snd hinp
    have hacc := uniformPolyClocked_snd_id
    have hcnts := uniformPolyClocked_fst hacc
    have htCnt := uniformPolyClocked_fst hcnts
    have hfCnt := uniformPolyClocked_snd hcnts
    have hrem := uniformPolyClocked_snd hacc
    have hmMaxP := uniformPolyClocked_comp hTum hxP
    have hmqP := uniformPolyClocked_comp hTur hqP
    have hblk := uniformPolyClocked_takeLen hmMaxP hrem
    have hrem' := uniformPolyClocked_dropLen hmMaxP hrem
    have hcoin := uniformPolyClocked_takeLen hmqP hblk
    have hbit := uniformPolyClocked_comp htp (uniformPolyClocked_pair hqP hcoin)
    have hnew := uniformPolyClocked_ite hbit
      (uniformPolyClocked_pair (uniformPolyClocked_cons true htCnt) hfCnt)
      (uniformPolyClocked_pair htCnt (uniformPolyClocked_cons true hfCnt))
    exact ⟨_, uniformPolyClocked_pair hnew hrem'⟩
  rcases hstep with ⟨Ts, hTs⟩
  let xP : OracleProg := .fst (.fst .id)
  let rP : OracleProg := .snd (.fst .id)
  have hxP := uniformPolyClocked_fst uniformPolyClocked_fst_id
  have hrP := uniformPolyClocked_snd uniformPolyClocked_fst_id
  have hb := uniformPolyClocked_comp hTut hxP
  have hi := uniformPolyClocked_pair
    (uniformPolyClocked_pair (uniformPolyClocked_const []) (uniformPolyClocked_const [])) hrP
  let accBound : PolyBound := (tPoly.scale 4).add (PolyBound.lin.add (PolyBound.const 6))
  have hinv : ∀ (O : Oracle) (inp : Word) (k : Nat),
      k ≤ (runProg O (.comp (polyUnaryProg tPoly) xP) inp).val.length →
      (runProg.runIter O (ampStepProg p rp mMaxPoly) inp k
        (runProg O (OracleProg.pair (OracleProg.pair (.const []) (.const [])) rP) inp).val).val.length ≤
        accBound.eval inp.length := by
    intro O inp k hk
    simp only [xP, runProg, runProg_polyUnary_length] at hk
    have hinp_eq : inp = pairWord (pairWord (fstWord (fstWord inp)) (sndWord (fstWord inp)))
        (sndWord inp) ∨ True := Or.inr trivial
    -- Prove length invariant directly on arbitrary `inp` by induction on `k`.
    have hgen : ∀ j (tCnt fCnt rem : Word),
        ∃ t' f' rem' : Word,
          (runProg.runIter O (ampStepProg p rp mMaxPoly) inp j
            (pairWord (pairWord tCnt fCnt) rem)).val = pairWord (pairWord t' f') rem' ∧
          t'.length + f'.length = tCnt.length + fCnt.length + j ∧
          rem'.length ≤ rem.length := by
      intro j
      induction j with
      | zero => intro tCnt fCnt rem; exact ⟨tCnt, fCnt, rem, by simp [runProg.runIter], by omega, Nat.le_refl _⟩
      | succ j ih =>
        intro tCnt fCnt rem
        let b := wordToBool (runProg O p (pairWord (sndWord inp)
          ((rem.take (mMaxPoly.eval (fstWord (fstWord inp)).length)).take
            (rp.eval (sndWord inp).length)))).val
        have hst : (runProg O (ampStepProg p rp mMaxPoly)
            (pairWord inp (pairWord (pairWord tCnt fCnt) rem))).val =
            pairWord (pairWord (if b then true :: tCnt else tCnt)
              (if b then fCnt else true :: fCnt))
              (rem.drop (mMaxPoly.eval (fstWord (fstWord inp)).length)) := by
          simp only [ampStepProg, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
            runProg_polyUnary_length]
          cases hb' : wordToBool (runProg O p (pairWord (sndWord inp)
              ((rem.take (mMaxPoly.eval (fstWord (fstWord inp)).length)).take
                (rp.eval (sndWord inp).length)))).val <;>
            simp [b, hb']
        rw [runProg.runIter, hst]
        obtain ⟨t', f', rem', hval, hsum, hrem⟩ := ih _ _ _
        refine ⟨t', f', rem', hval, ?_, Nat.le_trans hrem (by simp)⟩
        cases hb : b <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, List.length_cons] at hsum <;> omega
    simp only [runProg_pair_val, runProg, rP]
    obtain ⟨t', f', rem', hval, hsum, hrem⟩ := hgen k [] [] (sndWord (fstWord inp))
    rw [hval]
    simp only [pairWord_length, List.length_nil] at hsum ⊢
    have hxlen : (fstWord (fstWord inp)).length ≤ inp.length :=
      Nat.le_trans (fstWord_length_le _) (fstWord_length_le _)
    have hrlen : (sndWord (fstWord inp)).length ≤ inp.length :=
      Nat.le_trans (sndWord_length_le _) (fstWord_length_le _)
    have htk : k ≤ tPoly.eval inp.length := Nat.le_trans hk (tPoly.mono hxlen)
    have h1 := (tPoly.scale 4).eval_add_le (PolyBound.lin.add (PolyBound.const 6)) inp.length
    have h2 := PolyBound.lin.eval_add_le (PolyBound.const 6) inp.length
    rw [PolyBound.eval_scale] at h1; rw [PolyBound.eval_lin, PolyBound.eval_const] at h2
    dsimp only [accBound]; omega
  obtain ⟨Titer, hTiter⟩ := uniformPolyClocked_iter_bounded hb hi hTs hinv
  exact ⟨_, uniformPolyClocked_notB
    (uniformPolyClocked_lenLe (uniformPolyClocked_fst (uniformPolyClocked_fst hTiter))
      (uniformPolyClocked_snd (uniformPolyClocked_fst hTiter)))⟩

/-- Per-query error bound for `ampOracleProg`: for any `BPP` machine `(p, rp)` for `A`, any input
`x`, any `s`, and any query `q` with `rp.eval q.length ≤ mMaxPoly.eval x.length` (where
`0 < mMaxPoly.eval x.length` and `tPoly.eval x.length = 12 * s`), at most `2 ^ R / 2 ^ s` random
strings `r : Fin R → Bool` (with `R = 12 * s * mMaxPoly.eval x.length`) cause `ampOracleProg` to
disagree with `A q`. -/
theorem ampOracleProg_error_bound {A : Lang} {p : OracleProg} {rp mMaxPoly tPoly : PolyBound}
    (hp : p.isOracleFree = true)
    (hbpp : ∀ q : Word,
      let m := rp.eval q.length
      3 * ((Finset.univ : Finset (Fin m → Bool)).filter
        fun r => wordToBool (runProg emptyOracle p (pairWord q (List.ofFn r))).val ≠ A q).card ≤
        2 ^ m)
    (x q : Word) (s : Nat)
    (hm : 0 < mMaxPoly.eval x.length)
    (hmq : rp.eval q.length ≤ mMaxPoly.eval x.length)
    (ht : tPoly.eval x.length = 12 * s) :
    let mMax := mMaxPoly.eval x.length
    let R := 12 * s * mMax
    2 ^ s * ((Finset.univ : Finset (Fin R → Bool)).filter
      fun r => inducedOracle emptyOracle (ampOracleProg p rp mMaxPoly tPoly)
        (pairWord x (List.ofFn r)) q ≠ A q).card ≤ 2 ^ R := by
  intro mMax R
  let B : Finset (Fin mMax → Bool) :=
    Finset.univ.filter (fun blk =>
      wordToBool (runProg emptyOracle p (pairWord q ((List.ofFn blk).take (rp.eval q.length)))).val ≠ A q)
  have hB : 3 * B.card ≤ Fintype.card (Fin mMax → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpref := card_filter_prefix hmq
      (fun w => wordToBool (runProg emptyOracle p (pairWord q w)).val ≠ A q)
    change 3 * (Finset.univ.filter (fun r : Fin mMax → Bool =>
      wordToBool (runProg emptyOracle p (pairWord q ((List.ofFn r).take (rp.eval q.length)))).val ≠
        A q)).card ≤ 2 ^ mMax
    rw [hpref]
    have hq := hbpp q
    have hmul : 3 * ((Finset.univ.filter (fun r : Fin (rp.eval q.length) → Bool =>
        wordToBool (runProg emptyOracle p (pairWord q (List.ofFn r))).val ≠ A q)).card *
        2 ^ (mMax - rp.eval q.length)) =
        (3 * (Finset.univ.filter (fun r : Fin (rp.eval q.length) → Bool =>
          wordToBool (runProg emptyOracle p (pairWord q (List.ofFn r))).val ≠ A q)).card) *
        2 ^ (mMax - rp.eval q.length) := by ring
    rw [hmul]
    calc _ ≤ 2 ^ rp.eval q.length * 2 ^ (mMax - rp.eval q.length) :=
          Nat.mul_le_mul_right _ hq
      _ = 2 ^ mMax := by rw [← pow_add, Nat.add_sub_of_le hmq]
  have hamp := bpp_amplification_exp B hB s
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul,
    show mMax * (12 * s) = R from Nat.mul_comm mMax (12 * s)] at hamp
  let e := splitCoinsEquiv (12 * s) mMax hm
  have hsub : ((Finset.univ : Finset (Fin R → Bool)).filter
      fun r => inducedOracle emptyOracle (ampOracleProg p rp mMaxPoly tPoly)
        (pairWord x (List.ofFn r)) q ≠ A q).card ≤
      (Finset.univ.filter (fun f : Fin (12 * s) → (Fin mMax → Bool) =>
        6 * s ≤ (Finset.univ.filter (fun i : Fin (12 * s) => f i ∈ B)).card)).card := by
    have hbij : ((Finset.univ : Finset (Fin R → Bool)).filter
        fun r => inducedOracle emptyOracle (ampOracleProg p rp mMaxPoly tPoly)
          (pairWord x (List.ofFn r)) q ≠ A q).card =
        (Finset.univ.filter (fun f : Fin (12 * s) → (Fin mMax → Bool) =>
          inducedOracle emptyOracle (ampOracleProg p rp mMaxPoly tPoly)
            (pairWord x (List.ofFn (e f))) q ≠ A q)).card := by
      apply Finset.card_bij (fun r _ => e.symm r)
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hr ⊢
        exact hr
      · intro r₁ _ r₂ _ heq; exact e.symm.injective heq
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        exact ⟨e f, by simp [hf], e.symm_apply_apply f⟩
    rw [hbij]
    apply Finset.card_le_card
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    have hcnts := runIter_ampStep_counts emptyOracle p rp mMaxPoly hp x (List.ofFn (e f)) q hm
      (12 * s) f [] []
    have hval : inducedOracle emptyOracle (ampOracleProg p rp mMaxPoly tPoly)
        (pairWord x (List.ofFn (e f))) q =
        decide ((Finset.univ.filter (fun i : Fin (12 * s) =>
          wordToBool (runProg emptyOracle p
            (pairWord q ((List.ofFn (f i)).take (rp.eval q.length)))).val = false)).card <
          (Finset.univ.filter (fun i : Fin (12 * s) =>
            wordToBool (runProg emptyOracle p
              (pairWord q ((List.ofFn (f i)).take (rp.eval q.length)))).val = true)).card) := by
      simp only [inducedOracle, ampOracleProg, runProg, runProg_pair_val, fstWord_pairWord,
        sndWord_pairWord, runProg_polyUnary_length, ht, wordToBool_singleton]
      rw [hcnts.1, hcnts.2]
      simp only [List.length_nil, Nat.zero_add]
      cases hlt : decide ((Finset.univ.filter (fun i : Fin (12 * s) =>
          wordToBool (runProg emptyOracle p
            (pairWord q ((List.ofFn (f i)).take (rp.eval q.length)))).val = false)).card <
          (Finset.univ.filter (fun i : Fin (12 * s) =>
            wordToBool (runProg emptyOracle p
              (pairWord q ((List.ofFn (f i)).take (rp.eval q.length)))).val = true)).card) with
      | true =>
        simp only [decide_eq_true_eq] at hlt
        simp [Nat.not_le_of_lt hlt]
      | false =>
        simp only [decide_eq_false_iff_not, Nat.not_lt] at hlt
        simp [hlt]
    rw [hval] at hf
    have hsum : (Finset.univ.filter (fun i : Fin (12 * s) =>
          wordToBool (runProg emptyOracle p
            (pairWord q ((List.ofFn (f i)).take (rp.eval q.length)))).val = true)).card +
        (Finset.univ.filter (fun i : Fin (12 * s) =>
          wordToBool (runProg emptyOracle p
            (pairWord q ((List.ofFn (f i)).take (rp.eval q.length)))).val = false)).card =
        12 * s := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun i : Fin (12 * s) =>
            wordToBool (runProg emptyOracle p
              (pairWord q ((List.ofFn (f i)).take (rp.eval q.length)))).val = true))
          (Finset.univ.filter (fun i : Fin (12 * s) =>
            wordToBool (runProg emptyOracle p
              (pairWord q ((List.ofFn (f i)).take (rp.eval q.length)))).val = false)) := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
      have hunion :
          (Finset.univ.filter (fun i : Fin (12 * s) =>
            wordToBool (runProg emptyOracle p
              (pairWord q ((List.ofFn (f i)).take (rp.eval q.length)))).val = true)) ∪
          (Finset.univ.filter (fun i : Fin (12 * s) =>
            wordToBool (runProg emptyOracle p
              (pairWord q ((List.ofFn (f i)).take (rp.eval q.length)))).val = false)) =
          Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases wordToBool (runProg emptyOracle p
          (pairWord q ((List.ofFn (f i)).take (rp.eval q.length)))).val <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    cases hAq : A q with
    | true =>
      have hbadEq : (Finset.univ.filter (fun i : Fin (12 * s) => f i ∈ B)).card =
          (Finset.univ.filter (fun i : Fin (12 * s) =>
            wordToBool (runProg emptyOracle p
              (pairWord q ((List.ofFn (f i)).take (rp.eval q.length)))).val = false)).card := by
        congr 1; ext i; simp [B, hAq]
      rw [hAq, ne_eq, decide_eq_true_eq] at hf
      rw [hbadEq]; omega
    | false =>
      have hbadEq : (Finset.univ.filter (fun i : Fin (12 * s) => f i ∈ B)).card =
          (Finset.univ.filter (fun i : Fin (12 * s) =>
            wordToBool (runProg emptyOracle p
              (pairWord q ((List.ofFn (f i)).take (rp.eval q.length)))).val = true)).card := by
        congr 1; ext i; simp [B, hAq]
      rw [hAq, ne_eq, decide_eq_false_iff_not, not_not] at hf
      rw [hbadEq]; omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ hsub) hamp

/-- Lautemann shift-testing loop step: given `pairWord inp (pairWord [found] remShifts)`, where
`inp = pairWord x (pairWord (pairWord y T_shifts) (pairWord z u))`, pops one `R(|x|)`-bit shift
`t_i` from `remShifts`, evaluates `simV` on `pairWord (pairWord x (u ⊕ t_i)) (pairWord x (pairWord y z))`,
and updates `found := found || ok_i`. -/
def lautemannStepProg (simV : OracleProg) (rPoly : PolyBound) : OracleProg :=
  let inp : OracleProg := .fst .id
  let xP : OracleProg := .fst inp
  let yzP : OracleProg := .snd inp
  let yP : OracleProg := .fst (.fst yzP)
  let zP : OracleProg := .fst (.snd yzP)
  let uP : OracleProg := .snd (.snd yzP)
  let acc : OracleProg := .snd .id
  let foundP : OracleProg := .fst acc
  let remP : OracleProg := .snd acc
  let rLenP : OracleProg := .comp (polyUnaryProg rPoly) xP
  let tiP : OracleProg := .takeLen rLenP remP
  let rem' : OracleProg := .dropLen rLenP remP
  let shiftedP : OracleProg := .xorWord uP tiP
  let ctxP : OracleProg := OracleProg.pair xP shiftedP
  let argP : OracleProg := OracleProg.pair xP (OracleProg.pair yP zP)
  let okP : OracleProg := .comp simV (OracleProg.pair ctxP argP)
  OracleProg.pair (OracleProg.orB foundP okP) rem'

/-- Exact semantics of `lautemannStepProg` over `K` shifts: when `rem = List.ofFn (splitCoinsEquiv K R hR t)`,
the final `found` bit equals `found0 || ∃ i : Fin K, simV((x, u ⊕ t_i), (x, (y, z))) = true`. -/
private theorem runIter_lautemannStep_val (simV : OracleProg) (rPoly : PolyBound)
    (x y T_shifts z : Word) {R : Nat} (hR : 0 < R) (hrEq : rPoly.eval x.length = R)
    (u : Fin R → Bool) :
    ∀ (K : Nat) (t : Fin K → (Fin R → Bool)) (found0 : Bool),
      wordToBool (fstWord (runProg.runIter emptyOracle (lautemannStepProg simV rPoly)
        (pairWord x (pairWord (pairWord y T_shifts) (pairWord z (List.ofFn u)))) K
        (pairWord [found0] (List.ofFn (splitCoinsEquiv K R hR t)))).val) = true ↔
        found0 = true ∨
          ∃ i : Fin K,
            wordToBool (runProg emptyOracle simV
              (pairWord (pairWord x (List.ofFn (xorFn u (t i))))
                (pairWord x (pairWord y z)))).val = true
  | 0, _, found0 => by
    simp [runProg.runIter]
  | K + 1, t, found0 => by
    let inp := pairWord x (pairWord (pairWord y T_shifts) (pairWord z (List.ofFn u)))
    let w := List.ofFn (splitCoinsEquiv (K + 1) R hR t)
    have htake : w.take R = List.ofFn (t 0) := take_ofFn_splitCoinsEquiv K R hR t
    have hdrop : w.drop R = List.ofFn (splitCoinsEquiv K R hR (fun i => t i.succ)) :=
      drop_ofFn_splitCoinsEquiv K R hR t
    let ok0 := wordToBool (runProg emptyOracle simV
      (pairWord (pairWord x (List.ofFn (xorFn u (t 0)))) (pairWord x (pairWord y z)))).val
    have hstep : (runProg emptyOracle (lautemannStepProg simV rPoly)
        (pairWord inp (pairWord [found0] w))).val =
        pairWord [found0 || ok0] (List.ofFn (splitCoinsEquiv K R hR (fun i => t i.succ))) := by
      simp only [lautemannStepProg, inp, runProg, runProg_pair_val, runProg_orB_val,
        fstWord_pairWord, sndWord_pairWord, runProg_polyUnary_length, hrEq, htake, hdrop,
        xorWord_ofFn, wordToBool_singleton]
      rfl
    change wordToBool (fstWord (runProg.runIter emptyOracle (lautemannStepProg simV rPoly) inp
      (K + 1) (pairWord [found0] w)).val) = true ↔ _
    rw [runProg.runIter, hstep]
    have hih := runIter_lautemannStep_val simV rPoly x y T_shifts z hR hrEq u K
      (fun i => t i.succ) (found0 || ok0)
    rw [hih]
    simp only [Bool.or_eq_true]
    constructor
    · rintro ((hf | h0) | ⟨i, hi⟩)
      · exact Or.inl hf
      · exact Or.inr ⟨0, h0⟩
      · exact Or.inr ⟨i.succ, hi⟩
    · rintro (hf | ⟨i, hi⟩)
      · exact Or.inl (Or.inl hf)
      · refine Fin.cases ?_ ?_ i hi
        · intro h0; exact Or.inl (Or.inr h0)
        · intro j hj; exact Or.inr ⟨j, hj⟩

/-- Length invariant for `lautemannStepProg` on arbitrary inputs (even malformed shift strings). -/
private theorem runIter_lautemannStep_len (O : Oracle) (simV : OracleProg) (rPoly : PolyBound)
    (inp : Word) :
    ∀ (K : Nat) (b : Bool) (rem : Word),
      ∃ b' : Bool, ∃ rem' : Word,
        (runProg.runIter O (lautemannStepProg simV rPoly) inp K (pairWord [b] rem)).val =
          pairWord [b'] rem' ∧ rem'.length ≤ rem.length
  | 0, b, rem => ⟨b, rem, by simp [runProg.runIter], Nat.le_refl _⟩
  | K + 1, b, rem => by
    let ok := wordToBool (runProg O simV (pairWord
      (pairWord (fstWord inp) (xorWord (sndWord (sndWord (sndWord inp)))
        (rem.take (rPoly.eval (fstWord inp).length))))
      (pairWord (fstWord inp) (pairWord (fstWord (fstWord (sndWord inp)))
        (fstWord (sndWord (sndWord inp))))))).val
    have hstep : (runProg O (lautemannStepProg simV rPoly) (pairWord inp (pairWord [b] rem))).val =
        pairWord [b || ok] (rem.drop (rPoly.eval (fstWord inp).length)) := by
      simp [lautemannStepProg, runProg, runProg_pair_val, runProg_orB_val, runProg_polyUnary_length,
        ok]
    rw [runProg.runIter, hstep]
    obtain ⟨b', rem', hval, hrem⟩ :=
      runIter_lautemannStep_len O simV rPoly inp K (b || ok)
        (rem.drop (rPoly.eval (fstWord inp).length))
    exact ⟨b', rem', hval, Nat.le_trans hrem (by simp)⟩

/-- Helper arithmetic lemma: `2 ^ (wz + 3) * Q ≤ 2 ^ (4 * (wz + Q + mMax + 10))`. -/
private theorem lautemann_completeness_arith (wz Q mMax : Nat) :
    4 * 2 ^ (wz + 1) * Q ≤ 2 ^ (4 * (wz + Q + mMax + 10)) := by
  have hQ : Q < 2 ^ Q := Nat.lt_two_pow_self
  have h1 : 4 * 2 ^ (wz + 1) * Q = 2 ^ (wz + 3) * Q := by
    have : (4 : Nat) * 2 ^ (wz + 1) = 2 ^ (wz + 3) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← pow_add, show 2 + (wz + 1) = wz + 3 by omega]
    rw [this]
  rw [h1]
  calc 2 ^ (wz + 3) * Q
      ≤ 2 ^ (wz + 3) * 2 ^ Q := Nat.mul_le_mul_left _ (Nat.le_of_lt hQ)
    _ = 2 ^ (wz + 3 + Q) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (4 * (wz + Q + mMax + 10)) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Helper arithmetic lemma: `12 * (4 * a) * mMax * Q < 2 ^ (4 * a)` for
`a = wz + Q + mMax + 10`. -/
private theorem lautemann_soundness_arith (wz Q mMax : Nat) :
    let a := wz + Q + mMax + 10
    12 * (4 * a) * mMax * Q < 2 ^ (4 * a) := by
  intro a
  have ha1 : 48 < 2 ^ a :=
    Nat.lt_of_lt_of_le (by decide : 48 < 2 ^ 6) (Nat.pow_le_pow_right (by omega) (by omega))
  have ha2 : a < 2 ^ a := Nat.lt_two_pow_self
  have ha3 : mMax < 2 ^ a := Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  have ha4 : Q < 2 ^ a := Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  have hmul : 12 * (4 * a) * mMax * Q = 48 * a * mMax * Q := by ring
  rw [hmul]
  have hpow : 2 ^ (4 * a) = 2 ^ a * 2 ^ a * 2 ^ a * 2 ^ a := by
    rw [← pow_add, ← pow_add, ← pow_add, show a + a + a + a = 4 * a by omega]
  rw [hpow]
  have h12 : 48 * a < 2 ^ a * 2 ^ a :=
    Nat.mul_lt_mul_of_lt_of_le ha1 (Nat.le_of_lt ha2) (Nat.two_pow_pos a)
  have h123 : 48 * a * mMax < 2 ^ a * 2 ^ a * 2 ^ a :=
    Nat.mul_lt_mul_of_lt_of_le h12 (Nat.le_of_lt ha3) (Nat.two_pow_pos a)
  exact Nat.mul_lt_mul_of_lt_of_le h123 (Nat.le_of_lt ha4) (Nat.two_pow_pos a)

/-- **Core BPP-Oracle Elimination (`Σ_2^{P,BPP} ⊆ Σ_2^P`):**
For every language `A ∈ BPP` (even without assuming `A ∈ NP`), every language `L ∈ Σ_2^{P,A}`
belongs to unrelativized `Σ_2^P`. -/
theorem inSigmaP_two_of_bpp_oracle {A L : Lang} (hBPP : InBPP A) (hL : InSigmaP 2 A L) :
    InSigmaP 2 emptyOracle L := by
  rcases hBPP with ⟨p, tp, rp, hpFree, htp, hbpp⟩
  obtain ⟨V, tV, wy, wz, htV, hV⟩ := (inSigmaP_two_iff_exists_forall A L).mp hL
  -- Polynomial bounds for queries, coin length, amplification count, and Lautemann block size.
  let yzLenB : PolyBound := (wy.scale 2).add (wz.add (PolyBound.const 2))
  let vArgB : PolyBound := (PolyBound.lin.scale 2).add (yzLenB.add (PolyBound.const 2))
  let qPoly : PolyBound := tV.comp vArgB
  let mMaxPoly : PolyBound := (rp.comp qPoly).add (PolyBound.const 1)
  let aPoly : PolyBound := wz.add (qPoly.add (mMaxPoly.add (PolyBound.const 10)))
  let sPoly : PolyBound := aPoly.scale 4
  let tPoly : PolyBound := sPoly.scale 12
  let rPoly : PolyBound := tPoly.mul mMaxPoly
  let rSqPoly : PolyBound := rPoly.mul rPoly
  -- Amplified oracle program and its inlining into `V`.
  let ampP : OracleProg := ampOracleProg p rp mMaxPoly tPoly
  obtain ⟨Tamp, hTamp⟩ := uniformPolyClocked_ampOracleProg htp rp mMaxPoly tPoly
  let simV : OracleProg := inlineOracleCtx ampP V
  obtain ⟨TuY, hTuY⟩ := uniformPolyClocked_polyUnary wy
  obtain ⟨TuZ, hTuZ⟩ := uniformPolyClocked_polyUnary wz
  obtain ⟨TuR, hTuR⟩ := uniformPolyClocked_polyUnary rPoly
  obtain ⟨TuRSq, hTuRSq⟩ := uniformPolyClocked_polyUnary rSqPoly
  -- Build `lautemannStepProg simV rPoly` clocking using `uniformPolyClocked_inlineOracleCtx`.
  have hstepClk : ∃ Tst, UniformPolyClocked (lautemannStepProg simV rPoly) Tst := by
    let inpP : OracleProg := .fst .id
    let xP : OracleProg := .fst inpP
    let yzP : OracleProg := .snd inpP
    let yP : OracleProg := .fst (.fst yzP)
    let zP : OracleProg := .fst (.snd yzP)
    let uP : OracleProg := .snd (.snd yzP)
    let accP : OracleProg := .snd .id
    let foundP : OracleProg := .fst accP
    let remP : OracleProg := .snd accP
    let rLenP : OracleProg := .comp (polyUnaryProg rPoly) xP
    let tiP : OracleProg := .takeLen rLenP remP
    let rem' : OracleProg := .dropLen rLenP remP
    let shiftedP : OracleProg := .xorWord uP tiP
    let ctxP : OracleProg := OracleProg.pair xP shiftedP
    let argP : OracleProg := OracleProg.pair xP (OracleProg.pair yP zP)
    have hinp := uniformPolyClocked_fst_id
    have hxP := uniformPolyClocked_fst hinp
    have hyzP := uniformPolyClocked_snd hinp
    have hyP := uniformPolyClocked_fst (uniformPolyClocked_fst hyzP)
    have hzP := uniformPolyClocked_fst (uniformPolyClocked_snd hyzP)
    have huP := uniformPolyClocked_snd (uniformPolyClocked_snd hyzP)
    have hacc := uniformPolyClocked_snd_id
    have hfound := uniformPolyClocked_fst hacc
    have hrem := uniformPolyClocked_snd hacc
    have hrLen := uniformPolyClocked_comp hTuR hxP
    have hti := uniformPolyClocked_takeLen hrLen hrem
    have hrem' := uniformPolyClocked_dropLen hrLen hrem
    have hsh := uniformPolyClocked_xorWord huP hti
    have hctx := uniformPolyClocked_pair hxP hsh
    have harg := uniformPolyClocked_pair hxP (uniformPolyClocked_pair hyP hzP)
    have hbitStep : ∀ (O : Oracle) (w arg : Word),
        (runProg O ampP (pairWord (runProg O ctxP w).val arg)).val =
          [inducedOracle O ampP (runProg O ctxP w).val arg] := by
      intro O w arg; simp [ampP, ampOracleProg, inducedOracle, runProg]
    obtain ⟨Tok, hTok⟩ := uniformPolyClocked_inlineOracleCtx htV hTamp hctx harg hbitStep
    exact ⟨_, uniformPolyClocked_pair (uniformPolyClocked_orB hfound hTok) hrem'⟩
  rcases hstepClk with ⟨Tst, hTst⟩
  -- Build the outer verifier `Vnew` on `pairWord x (pairWord Y Z)` where
  -- `Y = pairWord y T_shifts` and `Z = pairWord z u`.
  let xP : OracleProg := .fst .id
  let yzP : OracleProg := .snd .id
  let yP : OracleProg := .fst (.fst yzP)
  let tShP : OracleProg := .snd (.fst yzP)
  let zP : OracleProg := .fst (.snd yzP)
  let uP : OracleProg := .snd (.snd yzP)
  let eqLen (a b : OracleProg) : OracleProg := .andB (.lenLe a b) (.lenLe b a)
  let rLenP : OracleProg := .comp (polyUnaryProg rPoly) xP
  let rSqLenP : OracleProg := .comp (polyUnaryProg rSqPoly) xP
  let loopProg : OracleProg :=
    .iter rLenP (OracleProg.pair (.const [false]) tShP) (lautemannStepProg simV rPoly)
  let validY : OracleProg :=
    .andB (.lenLe yP (.comp (polyUnaryProg wy) xP)) (eqLen tShP rSqLenP)
  let validZ : OracleProg :=
    .andB (.lenLe zP (.comp (polyUnaryProg wz) xP)) (eqLen uP rLenP)
  let Vnew : OracleProg :=
    .andB validY (.ite validZ (.fst loopProg) (.const [true]))
  have hxP := uniformPolyClocked_fst_id
  have hyzP := uniformPolyClocked_snd_id
  have hyP := uniformPolyClocked_fst (uniformPolyClocked_fst hyzP)
  have htShP := uniformPolyClocked_snd (uniformPolyClocked_fst hyzP)
  have hzP := uniformPolyClocked_fst (uniformPolyClocked_snd hyzP)
  have huP := uniformPolyClocked_snd (uniformPolyClocked_snd hyzP)
  have hrLenP := uniformPolyClocked_comp hTuR hxP
  have hrSqLenP := uniformPolyClocked_comp hTuRSq hxP
  have hloop : ∃ Tlp, UniformPolyClocked loopProg Tlp := by
    have hi := uniformPolyClocked_pair (uniformPolyClocked_const [false]) htShP
    let accB : PolyBound := PolyBound.lin.add (PolyBound.const 4)
    refine uniformPolyClocked_iter_bounded hrLenP hi hTst (accBound := accB) (fun O inp k _ => ?_)
    simp only [runProg_pair_val, runProg, tShP, yzP]
    obtain ⟨b', rem', hval, hrem⟩ :=
      runIter_lautemannStep_len O simV rPoly inp k false (sndWord (fstWord (sndWord inp)))
    rw [hval, pairWord_length, List.length_singleton]
    have htl : (sndWord (fstWord (sndWord inp))).length ≤ inp.length :=
      Nat.le_trans (sndWord_length_le _) (Nat.le_trans (fstWord_length_le _) (sndWord_length_le _))
    have ha := PolyBound.lin.eval_add_le (PolyBound.const 4) inp.length
    rw [PolyBound.eval_lin, PolyBound.eval_const] at ha
    dsimp only [accB]; omega
  rcases hloop with ⟨Tlp, hTlp⟩
  have hVnew_clk : ∃ Tv, UniformPolyClocked Vnew Tv :=
    ⟨_, uniformPolyClocked_andB
      (uniformPolyClocked_andB
        (uniformPolyClocked_lenLe hyP (uniformPolyClocked_comp hTuY hxP))
        (uniformPolyClocked_andB (uniformPolyClocked_lenLe htShP hrSqLenP)
          (uniformPolyClocked_lenLe hrSqLenP htShP)))
      (uniformPolyClocked_ite
        (uniformPolyClocked_andB
          (uniformPolyClocked_lenLe hzP (uniformPolyClocked_comp hTuZ hxP))
          (uniformPolyClocked_andB (uniformPolyClocked_lenLe huP hrLenP)
            (uniformPolyClocked_lenLe hrLenP huP)))
        (uniformPolyClocked_fst hTlp)
        (uniformPolyClocked_const [true]))⟩
  rcases hVnew_clk with ⟨Tv, hTv⟩
  let wyNew : PolyBound := (wy.scale 2).add (rSqPoly.add (PolyBound.const 2))
  let wzNew : PolyBound := (wz.scale 2).add (rPoly.add (PolyBound.const 2))
  -- Apply backward direction of `inSigmaP_two_iff_exists_forall` with `emptyOracle`.
  refine (inSigmaP_two_iff_exists_forall emptyOracle L).mpr ⟨Vnew, Tv, wyNew, wzNew, hTv, fun x => ?_⟩
  rw [hV x]
  let n := x.length
  let Q := qPoly.eval n
  let mMax := mMaxPoly.eval n
  let a := aPoly.eval n
  let s := sPoly.eval n
  let T := tPoly.eval n
  let R := rPoly.eval n
  have hmMax_pos : 0 < mMax := by
    have h := (rp.comp qPoly).eval_add_le (PolyBound.const 1) n
    rw [PolyBound.eval_const] at h; dsimp only [mMax, mMaxPoly]; omega
  have hT_eq : T = 12 * s := by simp [T, tPoly, s, PolyBound.eval_scale]
  have hR_eq : R = 12 * s * mMax := by
    simp only [R, rPoly, PolyBound.eval_mul, mMax]
    rw [show tPoly.eval n = T from rfl, hT_eq]
  have hs_eq : s = 4 * a := by simp [s, sPoly, a, PolyBound.eval_scale]
  have ha_ge : wz.eval n + Q + mMax + 10 ≤ a := by
    have h1 := wz.eval_add_le (qPoly.add (mMaxPoly.add (PolyBound.const 10))) n
    have h2 := qPoly.eval_add_le (mMaxPoly.add (PolyBound.const 10)) n
    have h3 := mMaxPoly.eval_add_le (PolyBound.const 10) n
    rw [PolyBound.eval_const] at h3
    dsimp only [a, aPoly, Q, mMax]; omega
  have hR_pos : 1 ≤ R := by
    have : 1 ≤ s := by omega
    rw [hR_eq]; nlinarith
  have hRSq_eq : rSqPoly.eval n = R * R := by simp [rSqPoly, PolyBound.eval_mul, R]
  have hcard_R_eq : ∀ (P : Word → Prop) [DecidablePred P],
      ((Finset.univ : Finset (Fin R → Bool)).filter (fun r => P (List.ofFn r))).card =
      ((Finset.univ : Finset (Fin (12 * s * mMax) → Bool)).filter (fun r => P (List.ofFn r))).card := by
    intro P _
    let e := Equiv.arrowCongr (finCongr hR_eq) (Equiv.refl Bool)
    have hof : ∀ r : Fin R → Bool, List.ofFn (e r) = List.ofFn r := by
      intro r
      apply List.ext_getElem
      · simp [hR_eq]
      · intro i hi1 hi2; simp [e, Equiv.arrowCongr]
    apply Finset.card_bij (fun r _ => e r)
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hof] at hr ⊢; exact hr
    · intro r₁ _ r₂ _ h; exact e.injective h
    · intro g hg
      refine ⟨e.symm g, ?_, e.apply_symm_apply g⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      have h1 := hof (e.symm g)
      rw [Equiv.apply_symm_apply] at h1
      rwa [← h1]
  have hvSteps : ∀ (O : Oracle) (y z : Word), y.length ≤ wy.eval n → z.length ≤ wz.eval n →
      (runProg O V (pairWord x (pairWord y z))).steps ≤ Q := by
    intro O y z hy hz
    have hyz : (pairWord y z).length ≤ yzLenB.eval n := by
      rw [pairWord_length]
      have h1 := (wy.scale 2).eval_add_le (wz.add (PolyBound.const 2)) n
      have h2 := wz.eval_add_le (PolyBound.const 2) n
      rw [PolyBound.eval_scale] at h1; rw [PolyBound.eval_const] at h2
      dsimp only [yzLenB]; omega
    have harg : (pairWord x (pairWord y z)).length ≤ vArgB.eval n := by
      rw [pairWord_length]
      have h1 := (PolyBound.lin.scale 2).eval_add_le (yzLenB.add (PolyBound.const 2)) n
      have h2 := yzLenB.eval_add_le (PolyBound.const 2) n
      rw [PolyBound.eval_scale, PolyBound.eval_lin] at h1; rw [PolyBound.eval_const] at h2
      have hxlen : x.length = n := rfl
      dsimp only [vArgB]; omega
    exact Nat.le_trans (htV O _) (Nat.le_trans (tV.mono harg) (tV.eval_comp_le vArgB n))
  have hrp_le_mMax : ∀ q : Word, q.length ≤ Q → rp.eval q.length ≤ mMax := by
    intro q hq
    have h1 := Nat.le_trans (rp.mono hq) (rp.eval_comp_le qPoly n)
    have h2 := (rp.comp qPoly).eval_add_le (PolyBound.const 1) n
    rw [PolyBound.eval_const] at h2
    dsimp only [mMax, mMaxPoly]; omega
  have hsimV_val : ∀ (r y z : Word),
      (runProg emptyOracle simV (pairWord (pairWord x r) (pairWord x (pairWord y z)))).val =
        (runProg (inducedOracle emptyOracle ampP (pairWord x r)) V (pairWord x (pairWord y z))).val := by
    intro r y z
    exact runProg_inlineOracleCtx_val emptyOracle ampP (pairWord x r)
      (fun arg => by simp [ampP, ampOracleProg, inducedOracle, runProg]) V _
  constructor
  · -- Completeness: `∃ y, ∀ z, V^A(x, y, z) = true` → pick `R` Lautemann shifts.
    rintro ⟨y, hy, hallz⟩
    let Qall : List Word :=
      (wordsUpTo (wz.eval n)).flatMap (fun z => (runProg A V (pairWord x (pairWord y z))).queries)
    have hQall_len : Qall.length ≤ 2 ^ (wz.eval n + 1) * Q := by
      have hfm : ∀ (L : List Word),
          (L.flatMap (fun z => (runProg A V (pairWord x (pairWord y z))).queries)).length ≤
            L.length * Q ∨ ¬ (∀ z ∈ L, z.length ≤ wz.eval n) := by
        intro L
        by_cases hL : ∀ z ∈ L, z.length ≤ wz.eval n
        · left
          induction L with
          | nil => simp
          | cons z zs ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons]
            have hz := hL z List.mem_cons_self
            have hq1 : (runProg A V (pairWord x (pairWord y z))).queries.length ≤ Q :=
              Nat.le_trans (runProg_queries_length_le_steps A V _) (hvSteps A y z hy hz)
            have hq2 := ih (fun w hw => hL w (List.mem_cons_of_mem z hw))
            have hsucc : (zs.length + 1) * Q = Q + zs.length * Q := by ring
            omega
        · exact Or.inr hL
      have hall_up : ∀ z ∈ wordsUpTo (wz.eval n), z.length ≤ wz.eval n :=
        fun z hz => mem_wordsUpTo_iff.mp hz
      rcases hfm (wordsUpTo (wz.eval n)) with hle | hbad
      · exact Nat.le_trans hle (Nat.mul_le_mul_right Q (Nat.le_of_lt (wordsUpTo_length_lt _)))
      · exact absurd hall_up hbad
    have hQall_wlen : ∀ q ∈ Qall, q.length ≤ Q := by
      intro q hq
      rcases List.mem_flatMap.mp hq with ⟨z, hz, hqz⟩
      exact Nat.le_trans (runProg_query_length_le_steps A V _ hqz)
        (hvSteps A y z hy (mem_wordsUpTo_iff.mp hz))
    let Bad : Finset (Fin R → Bool) :=
      Finset.univ.filter (fun r => ∃ q ∈ Qall,
        inducedOracle emptyOracle ampP (pairWord x (List.ofFn r)) q ≠ A q)
    have hBad_bound : 2 ^ s * Bad.card ≤ Qall.length * 2 ^ R := by
      have hper : ∀ q ∈ Qall,
          2 ^ s * ((Finset.univ : Finset (Fin R → Bool)).filter (fun r =>
            inducedOracle emptyOracle ampP (pairWord x (List.ofFn r)) q ≠ A q)).card ≤ 2 ^ R := by
        intro q hq
        have h := ampOracleProg_error_bound hpFree hbpp x q s hmMax_pos
          (hrp_le_mMax q (hQall_wlen q hq)) hT_eq
        rw [hcard_R_eq (fun w => inducedOracle emptyOracle ampP (pairWord x w) q ≠ A q), hR_eq]
        exact h
      exact mul_card_filter_exists_mem_list
        (fun q (r : Fin R → Bool) =>
          inducedOracle emptyOracle ampP (pairWord x (List.ofFn r)) q ≠ A q)
        (2 ^ s) (2 ^ R) Qall hper
    have h4Bad : 4 * Bad.card ≤ 2 ^ R := by
      have harith : 4 * 2 ^ (wz.eval n + 1) * Q ≤ 2 ^ s := by
        rw [hs_eq]
        exact Nat.le_trans (lautemann_completeness_arith (wz.eval n) Q mMax)
          (Nat.pow_le_pow_right (by omega) (by omega))
      have hmul : 2 ^ s * (4 * Bad.card) ≤ 2 ^ s * 2 ^ R := by
        calc 2 ^ s * (4 * Bad.card)
            = 4 * (2 ^ s * Bad.card) := by ring
          _ ≤ 4 * (Qall.length * 2 ^ R) := Nat.mul_le_mul_left 4 hBad_bound
          _ ≤ 4 * (2 ^ (wz.eval n + 1) * Q * 2 ^ R) :=
              Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hQall_len)
          _ = (4 * 2 ^ (wz.eval n + 1) * Q) * 2 ^ R := by ring
          _ ≤ 2 ^ s * 2 ^ R := Nat.mul_le_mul_right _ harith
      exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos s)
    obtain ⟨t, ht⟩ := lautemann_exists_shifts hR_pos Bad h4Bad
    let T_shifts : Word := List.ofFn (splitCoinsEquiv R R hR_pos t)
    have hTsh_len : T_shifts.length = R * R := by simp [T_shifts]
    refine ⟨pairWord y T_shifts, ?_, fun Z _ => ?_⟩
    · rw [pairWord_length, hTsh_len, ← hRSq_eq]
      have hy' : y.length ≤ wy.eval n := hy
      have h1 := (wy.scale 2).eval_add_le (rSqPoly.add (PolyBound.const 2)) n
      have h2 := rSqPoly.eval_add_le (PolyBound.const 2) n
      rw [PolyBound.eval_scale] at h1; rw [PolyBound.eval_const] at h2
      change 2 * y.length + rSqPoly.eval n + 2 ≤
        ((wy.scale 2).add (rSqPoly.add (PolyBound.const 2))).eval n
      calc 2 * y.length + rSqPoly.eval n + 2
          ≤ 2 * wy.eval n + (rSqPoly.eval n + 2) := by omega
        _ ≤ 2 * wy.eval n + (rSqPoly.add (PolyBound.const 2)).eval n := Nat.add_le_add_left h2 _
        _ ≤ ((wy.scale 2).add (rSqPoly.add (PolyBound.const 2))).eval n := h1
    · let z := fstWord Z
      let u := sndWord Z
      have hxlen : x.length = n := rfl
      have hy' : y.length ≤ wy.eval n := hy
      have hvalidY_true : (decide (y.length ≤ wy.eval x.length) &&
          (decide (T_shifts.length ≤ rSqPoly.eval x.length) &&
            decide (rSqPoly.eval x.length ≤ T_shifts.length))) = true := by
        simp only [hxlen, hy', hTsh_len, hRSq_eq, le_refl, decide_true, Bool.and_true]
      simp only [Vnew, validY, validZ, eqLen, loopProg, xP, yzP, yP, tShP, zP, uP, rLenP, rSqLenP,
        runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord, runProg_polyUnary_length,
        wordToBool_singleton, hvalidY_true, Bool.true_and]
      by_cases hZok : z.length ≤ wz.eval n ∧ u.length = R
      · rcases hZok with ⟨hz, hu⟩
        have hcond : (decide ((fstWord Z).length ≤ wz.eval x.length) &&
            (decide ((sndWord Z).length ≤ rPoly.eval x.length) &&
              decide (rPoly.eval x.length ≤ (sndWord Z).length))) = true := by
          simp [z, u, hxlen, R, hz, hu]
        rw [hcond]; simp only [↓reduceIte]
        obtain ⟨ufn, hufn⟩ := exists_ofFn_of_length_eq hu
        have hstep := runIter_lautemannStep_val simV rPoly x y T_shifts z hR_pos rfl ufn R t false
        have hval_eq :
            wordToBool (fstWord (runProg.runIter emptyOracle (lautemannStepProg simV rPoly)
              (pairWord x (pairWord (pairWord y T_shifts) Z)) (rPoly.eval x.length)
              (pairWord [false] T_shifts)).val) =
            wordToBool (fstWord (runProg.runIter emptyOracle (lautemannStepProg simV rPoly)
              (pairWord x (pairWord (pairWord y T_shifts) (pairWord z (List.ofFn ufn)))) R
              (pairWord [false] T_shifts)).val) := by
          have hiter_eq : ∀ K acc,
              (runProg.runIter emptyOracle (lautemannStepProg simV rPoly)
                (pairWord x (pairWord (pairWord y T_shifts) Z)) K acc).val =
              (runProg.runIter emptyOracle (lautemannStepProg simV rPoly)
                (pairWord x (pairWord (pairWord y T_shifts) (pairWord z (List.ofFn ufn)))) K acc).val := by
            intro K
            induction K with
            | zero => intro acc; simp [runProg.runIter]
            | succ K ih =>
              intro acc
              rw [runProg.runIter, runProg.runIter]
              have hs1 : (runProg emptyOracle (lautemannStepProg simV rPoly)
                  (pairWord (pairWord x (pairWord (pairWord y T_shifts) Z)) acc)).val =
                (runProg emptyOracle (lautemannStepProg simV rPoly)
                  (pairWord (pairWord x (pairWord (pairWord y T_shifts)
                    (pairWord z (List.ofFn ufn)))) acc)).val := by
                simp only [lautemannStepProg, runProg, runProg_pair_val, runProg_orB_val,
                  fstWord_pairWord, sndWord_pairWord, runProg_polyUnary_length, z]
                rw [show sndWord Z = u from rfl, hufn]
              rw [hs1, ih]
          rw [show rPoly.eval x.length = R from rfl, hiter_eq]
        rw [hval_eq, hstep]
        right
        obtain ⟨i, hi⟩ := ht ufn
        refine ⟨i, ?_⟩
        rw [hsimV_val]
        simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hi
        have hagree : ∀ q ∈ (runProg A V (pairWord x (pairWord y z))).queries,
            A q = inducedOracle emptyOracle ampP
              (pairWord x (List.ofFn (xorFn ufn (t i)))) q := by
          intro q hq
          have hqMem : q ∈ Qall := List.mem_flatMap.mpr ⟨z, mem_wordsUpTo_iff.mpr hz, hq⟩
          have hne := hi q hqMem
          cases ha1 : inducedOracle emptyOracle ampP (pairWord x (List.ofFn (xorFn ufn (t i)))) q <;>
            cases ha2 : A q <;> simp_all
        have hcongr := runProg_oracle_congr A
          (inducedOracle emptyOracle ampP (pairWord x (List.ofFn (xorFn ufn (t i))))) V
          (pairWord x (pairWord y z)) hagree
        rw [← hcongr]
        exact hallz z hz
      · have hcond : (decide ((fstWord Z).length ≤ wz.eval x.length) &&
            (decide ((sndWord Z).length ≤ rPoly.eval x.length) &&
              decide (rPoly.eval x.length ≤ (sndWord Z).length))) = false := by
          change (decide (z.length ≤ wz.eval n) &&
            (decide (u.length ≤ R) && decide (R ≤ u.length))) = false
          by_cases hz : z.length ≤ wz.eval n
          · have hne : u.length ≠ R := fun h => hZok ⟨hz, h⟩
            cases h1 : decide (u.length ≤ R) <;> cases h2 : decide (R ≤ u.length) <;> simp_all
            omega
          · simp [hz]
        rw [hcond]; rfl
  · -- Soundness: `∃ Y, ∀ Z (|Z| ≤ wzNew(|x|)), Vnew(x, Y, Z) = true` → `∃ y, ∀ z, V^A(x, y, z) = true`.
    rintro ⟨Y, _, hallZ⟩
    let y := fstWord Y
    let T_shifts := sndWord Y
    have hxlen : x.length = n := rfl
    have hZ0 : (pairWord [] []).length ≤ wzNew.eval x.length := by
      simp only [pairWord_length, List.length_nil, hxlen]
      have h1 := (wz.scale 2).eval_add_le (rPoly.add (PolyBound.const 2)) n
      have h2 := rPoly.eval_add_le (PolyBound.const 2) n
      rw [PolyBound.eval_scale] at h1; rw [PolyBound.eval_const] at h2
      dsimp only [wzNew] at h1 h2 ⊢; omega
    have hvalidY := hallZ (pairWord [] []) hZ0
    simp only [Vnew, validY, eqLen, xP, yzP, yP, tShP, rSqLenP, runProg,
      fstWord_pairWord, sndWord_pairWord, runProg_polyUnary_length, wordToBool_singleton,
      Bool.and_eq_true, decide_eq_true_eq] at hvalidY
    have hy : y.length ≤ wy.eval n := hvalidY.1.1
    have hTsh_len : T_shifts.length = R * R := by
      have h1 : T_shifts.length ≤ rSqPoly.eval n := hvalidY.1.2.1
      have h2 : rSqPoly.eval n ≤ T_shifts.length := hvalidY.1.2.2
      omega
    obtain ⟨tFlat, htFlat⟩ := exists_ofFn_of_length_eq hTsh_len
    let t : Fin R → (Fin R → Bool) := (splitCoinsEquiv R R hR_pos).symm tFlat
    have hTsh_eq : T_shifts = List.ofFn (splitCoinsEquiv R R hR_pos t) := by
      rw [htFlat, Equiv.apply_symm_apply]
    refine ⟨y, hy, fun z hz => ?_⟩
    by_contra hfalse
    have hVf : wordToBool (runProg A V (pairWord x (pairWord y z))).val = false := by
      cases hv : wordToBool (runProg A V (pairWord x (pairWord y z))).val
      · rfl
      · exact absurd hv hfalse
    let qz := (runProg A V (pairWord x (pairWord y z))).queries
    have hqz_len : qz.length ≤ Q :=
      Nat.le_trans (runProg_queries_length_le_steps A V _) (hvSteps A y z hy hz)
    have hqz_wlen : ∀ q ∈ qz, q.length ≤ Q := fun q hq =>
      Nat.le_trans (runProg_query_length_le_steps A V _ hq) (hvSteps A y z hy hz)
    let Err : Finset (Fin R → Bool) :=
      Finset.univ.filter (fun r => ∃ q ∈ qz,
        inducedOracle emptyOracle ampP (pairWord x (List.ofFn r)) q ≠ A q)
    have hErr_bound : 2 ^ s * Err.card ≤ qz.length * 2 ^ R := by
      have hper : ∀ q ∈ qz,
          2 ^ s * ((Finset.univ : Finset (Fin R → Bool)).filter (fun r =>
            inducedOracle emptyOracle ampP (pairWord x (List.ofFn r)) q ≠ A q)).card ≤ 2 ^ R := by
        intro q hq
        have h := ampOracleProg_error_bound hpFree hbpp x q s hmMax_pos
          (hrp_le_mMax q (hqz_wlen q hq)) hT_eq
        rw [hcard_R_eq (fun w => inducedOracle emptyOracle ampP (pairWord x w) q ≠ A q), hR_eq]
        exact h
      exact mul_card_filter_exists_mem_list
        (fun q (r : Fin R → Bool) =>
          inducedOracle emptyOracle ampP (pairWord x (List.ofFn r)) q ≠ A q)
        (2 ^ s) (2 ^ R) qz hper
    have hRErr : R * Err.card < 2 ^ R := by
      have harith : R * Q < 2 ^ s := by
        have h1 : 12 * (4 * a) * mMax * Q < 2 ^ (4 * a) := by
          have ha1 : 48 < 2 ^ a :=
            Nat.lt_of_lt_of_le (by decide : 48 < 2 ^ 6)
              (Nat.pow_le_pow_right (by omega) (by omega))
          have ha2 : a < 2 ^ a := Nat.lt_two_pow_self
          have ha3 : mMax < 2 ^ a := Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
          have ha4 : Q < 2 ^ a := Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
          have hmul : 12 * (4 * a) * mMax * Q = 48 * a * mMax * Q := by ring
          have hpow : 2 ^ (4 * a) = 2 ^ a * 2 ^ a * 2 ^ a * 2 ^ a := by
            rw [← pow_add, ← pow_add, ← pow_add, show a + a + a + a = 4 * a by omega]
          rw [hmul, hpow]
          have h12 := Nat.mul_lt_mul_of_lt_of_le ha1 (Nat.le_of_lt ha2) (Nat.two_pow_pos a)
          have h123 := Nat.mul_lt_mul_of_lt_of_le h12 (Nat.le_of_lt ha3) (Nat.two_pow_pos a)
          exact Nat.mul_lt_mul_of_lt_of_le h123 (Nat.le_of_lt ha4) (Nat.two_pow_pos a)
        rw [hR_eq, hs_eq]; exact h1
      have hmul : 2 ^ s * (R * Err.card) < 2 ^ s * 2 ^ R := by
        calc 2 ^ s * (R * Err.card)
            = R * (2 ^ s * Err.card) := by ring
          _ ≤ R * (qz.length * 2 ^ R) := Nat.mul_le_mul_left R hErr_bound
          _ ≤ R * (Q * 2 ^ R) := Nat.mul_le_mul_left R (Nat.mul_le_mul_right _ hqz_len)
          _ = (R * Q) * 2 ^ R := by ring
          _ < 2 ^ s * 2 ^ R := Nat.mul_lt_mul_of_pos_right harith (Nat.two_pow_pos R)
      exact Nat.lt_of_mul_lt_mul_left hmul
    obtain ⟨u, hu⟩ := lautemann_no_cover Err hRErr t
    let Zstar := pairWord z (List.ofFn u)
    have hZstar_len : Zstar.length ≤ wzNew.eval x.length := by
      simp only [Zstar, pairWord_length, List.length_ofFn, hxlen]
      have hz' : z.length ≤ wz.eval n := hz
      have h1 := (wz.scale 2).eval_add_le (rPoly.add (PolyBound.const 2)) n
      have h2 := rPoly.eval_add_le (PolyBound.const 2) n
      rw [PolyBound.eval_scale] at h1; rw [PolyBound.eval_const] at h2
      have hR' : R = rPoly.eval n := rfl
      dsimp only [wzNew] at h1 h2 ⊢; omega
    have hacc := hallZ Zstar hZstar_len
    have hvY_t : (decide ((fstWord Y).length ≤ wy.eval x.length) &&
        (decide ((sndWord Y).length ≤ rSqPoly.eval x.length) &&
          decide (rSqPoly.eval x.length ≤ (sndWord Y).length))) = true := by
      change (decide (y.length ≤ wy.eval n) &&
        (decide (T_shifts.length ≤ rSqPoly.eval n) &&
          decide (rSqPoly.eval n ≤ T_shifts.length))) = true
      simp only [hy, hTsh_len, hRSq_eq, le_refl, decide_true, Bool.and_true]
    have hvZ_t : (decide (z.length ≤ wz.eval x.length) &&
        (decide ((List.ofFn u).length ≤ rPoly.eval x.length) &&
          decide (rPoly.eval x.length ≤ (List.ofFn u).length))) = true := by
      have hz' : z.length ≤ wz.eval n := hz
      simp only [List.length_ofFn, hxlen, show rPoly.eval n = R from rfl, hz', le_refl,
        decide_true, Bool.and_true]
    simp only [Vnew, validY, validZ, eqLen, loopProg, xP, yzP, yP, tShP, zP, uP, rLenP, rSqLenP,
      Zstar, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
      runProg_polyUnary_length, wordToBool_singleton, hvY_t, hvZ_t, Bool.true_and, ↓reduceIte] at hacc
    have hiter_eq : ∀ K acc,
        (runProg.runIter emptyOracle (lautemannStepProg simV rPoly)
          (pairWord x (pairWord Y (pairWord z (List.ofFn u)))) K acc).val =
        (runProg.runIter emptyOracle (lautemannStepProg simV rPoly)
          (pairWord x (pairWord (pairWord y T_shifts) (pairWord z (List.ofFn u)))) K acc).val := by
      intro K
      induction K with
      | zero => intro acc; simp [runProg.runIter]
      | succ K ih =>
        intro acc
        rw [runProg.runIter, runProg.runIter]
        have hs1 : (runProg emptyOracle (lautemannStepProg simV rPoly)
            (pairWord (pairWord x (pairWord Y (pairWord z (List.ofFn u)))) acc)).val =
          (runProg emptyOracle (lautemannStepProg simV rPoly)
            (pairWord (pairWord x (pairWord (pairWord y T_shifts)
              (pairWord z (List.ofFn u)))) acc)).val := by
          simp only [lautemannStepProg, runProg, runProg_pair_val, runProg_orB_val,
            fstWord_pairWord, sndWord_pairWord, runProg_polyUnary_length, y, T_shifts]
        rw [hs1, ih]
    rw [show rPoly.eval x.length = R from rfl, hiter_eq] at hacc
    rw [show sndWord Y = List.ofFn (splitCoinsEquiv R R hR_pos t) from hTsh_eq] at hacc
    have hstep := (runIter_lautemannStep_val simV rPoly x y T_shifts z hR_pos rfl u R t false).mp hacc
    rcases hstep with hbot | ⟨i, hi⟩
    · cases hbot
    · rw [hsimV_val] at hi
      have hni := hu i
      simp only [Err, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hni
      have hagree : ∀ q ∈ qz,
          A q = inducedOracle emptyOracle ampP (pairWord x (List.ofFn (xorFn u (t i)))) q := by
        intro q hq
        have hne := hni q hq
        cases ha1 : inducedOracle emptyOracle ampP (pairWord x (List.ofFn (xorFn u (t i)))) q <;>
          cases ha2 : A q <;> simp_all
      have hcongr := runProg_oracle_congr A
        (inducedOracle emptyOracle ampP (pairWord x (List.ofFn (xorFn u (t i))))) V
        (pairWord x (pairWord y z)) hagree
      rw [← hcongr, hVf] at hi
      cases hi

/-- **Flagship Theorem 2 (Schöning 1983, `BPP ∩ NP ⊆ L_2`):**
Every language in `BPP ∩ NP` lies in level 2 of Schöning's Low Hierarchy (`Σ_2^{P,A} = Σ_2^P`). -/
theorem schoning83_bpp_inter_np_subset_L2 {A : Lang} (hBPP : InBPP A) (hNP : InNP A) :
    LowLevel 2 A :=
  ⟨hNP, fun _ hL => inSigmaP_two_of_bpp_oracle hBPP hL⟩

/-- **Corollary (NP-Complete Language in `BPP` Collapses `PH = Σ_2^P`):**
If any `≤_T^p`-complete language `A ∈ H_0` for `NP` lies in `BPP`, then `A ∈ L_2 ∩ H_2`,
collapsing the polynomial hierarchy to `Σ_2^P`. -/
theorem schoning83_np_complete_in_bpp_collapses_ph {A : Lang}
    (hH0 : HighLevel 0 A) (hBPP : InBPP A) :
    PHCollapsesTo 2 := by
  have hL2 : LowLevel 2 A := schoning83_bpp_inter_np_subset_L2 hBPP hH0.1
  have hH2 : HighLevel 2 A := highLevel_mono_le (by omega) hH0
  exact (schoning83_low_high_disjoint_iff 2).mp ⟨A, hL2, hH2⟩

/-- `P ⊆ BPP`: every deterministic polynomial-time language has zero error in `InBPP`. -/
theorem inP_sub_inBPP {L : Lang} (h : InP L) : InBPP L := by
  obtain ⟨p, tp, hpFree, htp, hval⟩ := (inP_iff_oracleFree L).mp h
  refine ⟨.comp p (.fst .id), _, PolyBound.const 0, by simp [OracleProg.isOracleFree, hpFree],
    uniformPolyClocked_comp htp uniformPolyClocked_fst_id, fun x => ?_⟩
  have hemp : ((Finset.univ : Finset (Fin ((PolyBound.const 0).eval x.length) → Bool)).filter
      fun r => wordToBool (runProg emptyOracle (.comp p (.fst .id))
        (pairWord x (List.ofFn r))).val ≠ L x) = ∅ := by
    ext r
    simp [runProg, hval]
  rw [hemp, Finset.card_empty]
  simp

/-- `BPP` is closed under complementation. -/
theorem inBPP_comp {L : Lang} (h : InBPP L) : InBPP (compLang L) := by
  rcases h with ⟨p, tp, rp, hpFree, htp, hbpp⟩
  refine ⟨.notB p, tp.add (PolyBound.const 1), rp, by simp [OracleProg.isOracleFree, hpFree],
    uniformPolyClocked_notB htp, fun x => ?_⟩
  have heq : ((Finset.univ : Finset (Fin (rp.eval x.length) → Bool)).filter
      fun r => wordToBool (runProg emptyOracle (.notB p) (pairWord x (List.ofFn r))).val ≠
        compLang L x) =
      ((Finset.univ : Finset (Fin (rp.eval x.length) → Bool)).filter
        fun r => wordToBool (runProg emptyOracle p (pairWord x (List.ofFn r))).val ≠ L x) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, runProg, wordToBool_singleton, compLang]
    cases wordToBool (runProg emptyOracle p (pairWord x (List.ofFn r))).val <;> cases L x <;> decide
  rw [heq]
  exact hbpp x

/-! ## Section 4: Closure Under Disjoint Union / Join `A ⊕ B` (Flagship 3) -/

/-- `P^A` is closed under disjoint union (join) `L₁ ⊕ L₂`. -/
theorem inPOracle_disjointUnion {A L₁ L₂ : Lang} (h₁ : InPOracle A L₁) (h₂ : InPOracle A L₂) :
    InPOracle A (disjointUnionLang L₁ L₂) := by
  rcases h₁ with ⟨p₁, t₁, ht₁, hv₁⟩
  rcases h₂ with ⟨p₂, t₂, ht₂, hv₂⟩
  let tailP : OracleProg := .tail .id
  have htail := uniformPolyClocked_tail uniformPolyClocked_id
  let prog : OracleProg :=
    .ite (.isNil .id) (.const [false])
      (.ite (.head .id) (.comp p₂ tailP) (.comp p₁ tailP))
  refine ⟨prog, _, uniformPolyClocked_ite (uniformPolyClocked_isNil uniformPolyClocked_id)
    (uniformPolyClocked_const [false])
    (uniformPolyClocked_ite (uniformPolyClocked_head uniformPolyClocked_id)
      (uniformPolyClocked_comp ht₂ htail) (uniformPolyClocked_comp ht₁ htail)), fun x => ?_⟩
  cases x with
  | nil => simp [prog, runProg, disjointUnionLang]
  | cons b bs => cases b <;> simp [prog, tailP, runProg, disjointUnionLang, hv₁, hv₂]

/-- `NP^A` is closed under disjoint union `L₁ ⊕ L₂`. -/
theorem inNPOracle_disjointUnion {A L₁ L₂ : Lang} (h₁ : InNPOracle A L₁) (h₂ : InNPOracle A L₂) :
    InNPOracle A (disjointUnionLang L₁ L₂) := by
  rcases h₁ with ⟨v₁, t₁, wb₁, ht₁, hv₁⟩
  rcases h₂ with ⟨v₂, t₂, wb₂, ht₂, hv₂⟩
  obtain ⟨Tu₁, hTu₁⟩ := uniformPolyClocked_polyUnary wb₁
  obtain ⟨Tu₂, hTu₂⟩ := uniformPolyClocked_polyUnary wb₂
  let tailFst : OracleProg := .tail (.fst .id)
  have htf := uniformPolyClocked_tail uniformPolyClocked_fst_id
  let argP : OracleProg := OracleProg.pair tailFst (.snd .id)
  have harg := uniformPolyClocked_pair htf uniformPolyClocked_snd_id
  let br₁ : OracleProg :=
    .andB (.lenLe (.snd .id) (.comp (polyUnaryProg wb₁) tailFst)) (.comp v₁ argP)
  let br₂ : OracleProg :=
    .andB (.lenLe (.snd .id) (.comp (polyUnaryProg wb₂) tailFst)) (.comp v₂ argP)
  let v : OracleProg :=
    .ite (.isNil (.fst .id)) (.const [false]) (.ite (.head (.fst .id)) br₂ br₁)
  have hbr₁ := uniformPolyClocked_andB
    (uniformPolyClocked_lenLe uniformPolyClocked_snd_id (uniformPolyClocked_comp hTu₁ htf))
    (uniformPolyClocked_comp ht₁ harg)
  have hbr₂ := uniformPolyClocked_andB
    (uniformPolyClocked_lenLe uniformPolyClocked_snd_id (uniformPolyClocked_comp hTu₂ htf))
    (uniformPolyClocked_comp ht₂ harg)
  refine ⟨v, _, wb₁.add wb₂, uniformPolyClocked_ite
    (uniformPolyClocked_isNil uniformPolyClocked_fst_id) (uniformPolyClocked_const [false])
    (uniformPolyClocked_ite (uniformPolyClocked_head uniformPolyClocked_fst_id) hbr₂ hbr₁),
    fun x => ?_⟩
  cases x with
  | nil => simp [v, runProg, disjointUnionLang]
  | cons b bs =>
    have hle : bs.length ≤ (b :: bs).length := by simp
    cases b with
    | false =>
      simp only [disjointUnionLang_left, hv₁ bs]
      constructor
      · rintro ⟨w, hw, hacc⟩
        have hw' : w.length ≤ (wb₁.add wb₂).eval (false :: bs).length := by
          have h1 := wb₁.mono hle; have h2 := wb₁.eval_add_le wb₂ (false :: bs).length; omega
        exact ⟨w, hw', by simp [v, br₁, argP, tailFst, runProg, runProg_pair_val,
          runProg_polyUnary_length, hw, hacc]⟩
      · rintro ⟨w, _, hacc⟩
        simp only [v, br₁, argP, tailFst, runProg, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
          List.tail_cons, runProg_pair_val, runProg_polyUnary_length, Bool.and_eq_true,
          decide_eq_true_eq] at hacc
        exact ⟨w, hacc.1, hacc.2⟩
    | true =>
      simp only [disjointUnionLang_right, hv₂ bs]
      constructor
      · rintro ⟨w, hw, hacc⟩
        have hw' : w.length ≤ (wb₁.add wb₂).eval (true :: bs).length := by
          have h1 := wb₂.mono hle; have h2 := wb₁.eval_add_le wb₂ (true :: bs).length; omega
        exact ⟨w, hw', by simp [v, br₂, argP, tailFst, runProg, runProg_pair_val,
          runProg_polyUnary_length, hw, hacc]⟩
      · rintro ⟨w, _, hacc⟩
        simp only [v, br₂, argP, tailFst, runProg, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
          List.tail_cons, runProg_pair_val, runProg_polyUnary_length, Bool.and_eq_true,
          decide_eq_true_eq] at hacc
        exact ⟨w, hacc.1, hacc.2⟩

/-- `co-NP^A` is closed under disjoint union `L₁ ⊕ L₂`. -/
theorem inCoNPOracle_disjointUnion {A L₁ L₂ : Lang}
    (h₁ : InCoNPOracle A L₁) (h₂ : InCoNPOracle A L₂) :
    InCoNPOracle A (disjointUnionLang L₁ L₂) := by
  rcases h₁ with ⟨v₁, t₁, wb₁, ht₁, hv₁⟩
  rcases h₂ with ⟨v₂, t₂, wb₂, ht₂, hv₂⟩
  obtain ⟨Tu₁, hTu₁⟩ := uniformPolyClocked_polyUnary wb₁
  obtain ⟨Tu₂, hTu₂⟩ := uniformPolyClocked_polyUnary wb₂
  let tailFst : OracleProg := .tail (.fst .id)
  have htf := uniformPolyClocked_tail uniformPolyClocked_fst_id
  let argP : OracleProg := OracleProg.pair tailFst (.snd .id)
  have harg := uniformPolyClocked_pair htf uniformPolyClocked_snd_id
  let br₁ : OracleProg :=
    .andB (.lenLe (.snd .id) (.comp (polyUnaryProg wb₁) tailFst)) (.comp v₁ argP)
  let br₂ : OracleProg :=
    .andB (.lenLe (.snd .id) (.comp (polyUnaryProg wb₂) tailFst)) (.comp v₂ argP)
  let v : OracleProg :=
    .ite (.isNil (.fst .id)) (.const [true]) (.ite (.head (.fst .id)) br₂ br₁)
  have hbr₁ := uniformPolyClocked_andB
    (uniformPolyClocked_lenLe uniformPolyClocked_snd_id (uniformPolyClocked_comp hTu₁ htf))
    (uniformPolyClocked_comp ht₁ harg)
  have hbr₂ := uniformPolyClocked_andB
    (uniformPolyClocked_lenLe uniformPolyClocked_snd_id (uniformPolyClocked_comp hTu₂ htf))
    (uniformPolyClocked_comp ht₂ harg)
  refine ⟨v, _, wb₁.add wb₂, uniformPolyClocked_ite
    (uniformPolyClocked_isNil uniformPolyClocked_fst_id) (uniformPolyClocked_const [true])
    (uniformPolyClocked_ite (uniformPolyClocked_head uniformPolyClocked_fst_id) hbr₂ hbr₁),
    fun x => ?_⟩
  cases x with
  | nil =>
    simp only [compLang, disjointUnionLang, Bool.not_false, true_iff]
    exact ⟨[], Nat.zero_le _, by simp [v, runProg]⟩
  | cons b bs =>
    have hle : bs.length ≤ (b :: bs).length := by simp
    cases b with
    | false =>
      have hcmp : compLang (disjointUnionLang L₁ L₂) (false :: bs) = compLang L₁ bs := rfl
      rw [hcmp, hv₁ bs]
      constructor
      · rintro ⟨w, hw, hacc⟩
        have hw' : w.length ≤ (wb₁.add wb₂).eval (false :: bs).length := by
          have h1 := wb₁.mono hle; have h2 := wb₁.eval_add_le wb₂ (false :: bs).length; omega
        exact ⟨w, hw', by simp [v, br₁, argP, tailFst, runProg, runProg_pair_val,
          runProg_polyUnary_length, hw, hacc]⟩
      · rintro ⟨w, _, hacc⟩
        simp only [v, br₁, argP, tailFst, runProg, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
          List.tail_cons, runProg_pair_val, runProg_polyUnary_length, Bool.and_eq_true,
          decide_eq_true_eq] at hacc
        exact ⟨w, hacc.1, hacc.2⟩
    | true =>
      have hcmp : compLang (disjointUnionLang L₁ L₂) (true :: bs) = compLang L₂ bs := rfl
      rw [hcmp, hv₂ bs]
      constructor
      · rintro ⟨w, hw, hacc⟩
        have hw' : w.length ≤ (wb₁.add wb₂).eval (true :: bs).length := by
          have h1 := wb₂.mono hle; have h2 := wb₁.eval_add_le wb₂ (true :: bs).length; omega
        exact ⟨w, hw', by simp [v, br₂, argP, tailFst, runProg, runProg_pair_val,
          runProg_polyUnary_length, hw, hacc]⟩
      · rintro ⟨w, _, hacc⟩
        simp only [v, br₂, argP, tailFst, runProg, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
          List.tail_cons, runProg_pair_val, runProg_polyUnary_length, Bool.and_eq_true,
          decide_eq_true_eq] at hacc
        exact ⟨w, hacc.1, hacc.2⟩

/-- Right-side `NP^A ∩ co-NP^A` oracle elimination from a join `A ⊕ B`:
if `B ∈ NP^A ∩ co-NP^A`, then `NP^{A ⊕ B} ⊆ NP^A`. -/
theorem inNPOracle_disjointUnion_elim_right {A B L : Lang}
    (hBnp : InNPOracle A B) (hBconp : InCoNPOracle A B) (hL : InNPOracle (disjointUnionLang A B) L) :
    InNPOracle A L := by
  have hAnp : InNPOracle A A := inPOracle_sub_inNPOracle (inPOracle_self A)
  have hAconp : InCoNPOracle A A := inPOracle_sub_inNPOracle (inPOracle_comp (inPOracle_self A))
  exact elim_np_coNP_oracle (inNPOracle_disjointUnion hAnp hBnp)
    (inCoNPOracle_disjointUnion hAconp hBconp) hL

/-- Level-`k ≥ 1` oracle elimination of a right-hand `NP^A ∩ co-NP^A` join partner:
`Σ_k^{P, A ⊕ B} ⊆ Σ_k^{P, A}` for every `k ≥ 1`. -/
theorem inSigmaP_disjointUnion_elim_right {A B : Lang}
    (hBnp : InNPOracle A B) (hBconp : InCoNPOracle A B) :
    ∀ k : Nat, 1 ≤ k → ∀ L : Lang, InSigmaP k (disjointUnionLang A B) L → InSigmaP k A L
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, L, hL =>
    (inSigmaP_one_iff A L).mpr
      (inNPOracle_disjointUnion_elim_right hBnp hBconp ((inSigmaP_one_iff _ L).mp hL))
  | k + 2, _, L, ⟨C, hC, hLC⟩ =>
    ⟨C, inSigmaP_disjointUnion_elim_right hBnp hBconp (k + 1) (by omega) C hC, hLC⟩

/-- `BPP` is closed under disjoint union `A ⊕ B`. -/
theorem inBPP_disjointUnion {A B : Lang} (hA : InBPP A) (hB : InBPP B) :
    InBPP (disjointUnionLang A B) := by
  rcases hA with ⟨pA, tA, rA, hAf, htA, hbA⟩
  rcases hB with ⟨pB, tB, rB, hBf, htB, hbB⟩
  obtain ⟨TuA, hTuA⟩ := uniformPolyClocked_polyUnary rA
  obtain ⟨TuB, hTuB⟩ := uniformPolyClocked_polyUnary rB
  let xP : OracleProg := .fst .id
  let rP : OracleProg := .snd .id
  let tailX : OracleProg := .tail xP
  let coinA : OracleProg := .takeLen (.comp (polyUnaryProg rA) tailX) rP
  let coinB : OracleProg := .takeLen (.comp (polyUnaryProg rB) tailX) rP
  let prog : OracleProg :=
    .ite (.isNil xP) (.const [false])
      (.ite (.head xP) (.comp pB (OracleProg.pair tailX coinB))
        (.comp pA (OracleProg.pair tailX coinA)))
  have hxP := uniformPolyClocked_fst_id
  have hrP := uniformPolyClocked_snd_id
  have htx := uniformPolyClocked_tail hxP
  have hcoinA := uniformPolyClocked_takeLen (uniformPolyClocked_comp hTuA htx) hrP
  have hcoinB := uniformPolyClocked_takeLen (uniformPolyClocked_comp hTuB htx) hrP
  have hprog_clk := uniformPolyClocked_ite (uniformPolyClocked_isNil hxP)
    (uniformPolyClocked_const [false])
    (uniformPolyClocked_ite (uniformPolyClocked_head hxP)
      (uniformPolyClocked_comp htB (uniformPolyClocked_pair htx hcoinB))
      (uniformPolyClocked_comp htA (uniformPolyClocked_pair htx hcoinA)))
  have hprog_free : prog.isOracleFree = true := by
    simp [prog, xP, rP, tailX, coinA, coinB, OracleProg.isOracleFree, OracleProg.isOracleFree_pair,
      polyUnaryProg_isOracleFree, hAf, hBf]
  refine ⟨prog, _, rA.add rB, hprog_free, hprog_clk, fun x => ?_⟩
  cases x with
  | nil =>
    have hemp : ((Finset.univ : Finset (Fin ((rA.add rB).eval ([] : Word).length) → Bool)).filter
        fun r => wordToBool (runProg emptyOracle prog (pairWord [] (List.ofFn r))).val ≠
          disjointUnionLang A B []) = ∅ := by
      ext r; simp [prog, xP, runProg, disjointUnionLang]
    rw [hemp, Finset.card_empty]; simp
  | cons b bs =>
    have hle : bs.length ≤ (b :: bs).length := by simp
    cases b with
    | false =>
      have hmA : rA.eval bs.length ≤ (rA.add rB).eval (false :: bs).length := by
        have h1 := rA.mono hle; have h2 := rA.eval_add_le rB (false :: bs).length; omega
      have hfilt : ((Finset.univ : Finset (Fin ((rA.add rB).eval (false :: bs).length) → Bool)).filter fun r =>
          wordToBool (runProg emptyOracle prog (pairWord (false :: bs) (List.ofFn r))).val ≠
            disjointUnionLang A B (false :: bs)) =
          ((Finset.univ : Finset (Fin ((rA.add rB).eval (false :: bs).length) → Bool)).filter fun r =>
            wordToBool (runProg emptyOracle pA
              (pairWord bs ((List.ofFn r).take (rA.eval bs.length)))).val ≠ A bs) := by
        ext r; simp [prog, xP, rP, tailX, coinA, runProg, runProg_pair_val,
          runProg_polyUnary_length, disjointUnionLang]
      rw [hfilt, card_filter_prefix hmA (fun w => wordToBool (runProg emptyOracle pA (pairWord bs w)).val ≠ A bs)]
      have hmul : 3 * ((Finset.univ.filter fun r : Fin (rA.eval bs.length) → Bool =>
          wordToBool (runProg emptyOracle pA (pairWord bs (List.ofFn r))).val ≠ A bs).card *
          2 ^ ((rA.add rB).eval (false :: bs).length - rA.eval bs.length)) =
          (3 * (Finset.univ.filter fun r : Fin (rA.eval bs.length) → Bool =>
            wordToBool (runProg emptyOracle pA (pairWord bs (List.ofFn r))).val ≠ A bs).card) *
          2 ^ ((rA.add rB).eval (false :: bs).length - rA.eval bs.length) := by ring
      rw [hmul]
      calc _ ≤ 2 ^ rA.eval bs.length * 2 ^ ((rA.add rB).eval (false :: bs).length - rA.eval bs.length) :=
            Nat.mul_le_mul_right _ (hbA bs)
        _ = 2 ^ (rA.add rB).eval (false :: bs).length := by rw [← pow_add, Nat.add_sub_of_le hmA]
    | true =>
      have hmB : rB.eval bs.length ≤ (rA.add rB).eval (true :: bs).length := by
        have h1 := rB.mono hle; have h2 := rA.eval_add_le rB (true :: bs).length; omega
      have hfilt : ((Finset.univ : Finset (Fin ((rA.add rB).eval (true :: bs).length) → Bool)).filter fun r =>
          wordToBool (runProg emptyOracle prog (pairWord (true :: bs) (List.ofFn r))).val ≠
            disjointUnionLang A B (true :: bs)) =
          ((Finset.univ : Finset (Fin ((rA.add rB).eval (true :: bs).length) → Bool)).filter fun r =>
            wordToBool (runProg emptyOracle pB
              (pairWord bs ((List.ofFn r).take (rB.eval bs.length)))).val ≠ B bs) := by
        ext r; simp [prog, xP, rP, tailX, coinB, runProg, runProg_pair_val,
          runProg_polyUnary_length, disjointUnionLang]
      rw [hfilt, card_filter_prefix hmB (fun w => wordToBool (runProg emptyOracle pB (pairWord bs w)).val ≠ B bs)]
      have hmul : 3 * ((Finset.univ.filter fun r : Fin (rB.eval bs.length) → Bool =>
          wordToBool (runProg emptyOracle pB (pairWord bs (List.ofFn r))).val ≠ B bs).card *
          2 ^ ((rA.add rB).eval (true :: bs).length - rB.eval bs.length)) =
          (3 * (Finset.univ.filter fun r : Fin (rB.eval bs.length) → Bool =>
            wordToBool (runProg emptyOracle pB (pairWord bs (List.ofFn r))).val ≠ B bs).card) *
          2 ^ ((rA.add rB).eval (true :: bs).length - rB.eval bs.length) := by ring
      rw [hmul]
      calc _ ≤ 2 ^ rB.eval bs.length * 2 ^ ((rA.add rB).eval (true :: bs).length - rB.eval bs.length) :=
            Nat.mul_le_mul_right _ (hbB bs)
        _ = 2 ^ (rA.add rB).eval (true :: bs).length := by rw [← pow_add, Nat.add_sub_of_le hmB]

/-- **Flagship Theorem 3a (`H_k` Closure Under Join with Any `NP` Partner):**
For every `k ≥ 0`, if `A ∈ H_k` and `B ∈ NP`, then `A ⊕ B ∈ H_k`. -/
theorem highLevel_disjointUnion_left {k : Nat} {A B : Lang}
    (hA : HighLevel k A) (hB : InNP B) :
    HighLevel k (disjointUnionLang A B) :=
  highLevel_upward_turing hA (inNPOracle_disjointUnion hA.1 hB) (polyTuringRed_left_disjointUnion A B)

/-- Symmetric `H_k` join closure: if `A ∈ NP` and `B ∈ H_k`, then `A ⊕ B ∈ H_k`. -/
theorem highLevel_disjointUnion_right {k : Nat} {A B : Lang}
    (hA : InNP A) (hB : HighLevel k B) :
    HighLevel k (disjointUnionLang A B) :=
  highLevel_upward_turing hB (inNPOracle_disjointUnion hA hB.1) (polyTuringRed_right_disjointUnion A B)

/-- `HH` is closed under join with any `NP` language. -/
theorem highHierarchy_disjointUnion_left {A B : Lang} (hA : HighHierarchy A) (hB : InNP B) :
    HighHierarchy (disjointUnionLang A B) := by
  rcases hA with ⟨k, hk⟩; exact ⟨k, highLevel_disjointUnion_left hk hB⟩

/-- Symmetric `HH` closure under join with any `NP` language. -/
theorem highHierarchy_disjointUnion_right {A B : Lang} (hA : InNP A) (hB : HighHierarchy B) :
    HighHierarchy (disjointUnionLang A B) := by
  rcases hB with ⟨k, hk⟩; exact ⟨k, highLevel_disjointUnion_right hA hk⟩

/-- **Flagship Theorem 3b (`L_0 = P` Join Closure):** `A, B ∈ L_0 → A ⊕ B ∈ L_0`. -/
theorem lowLevel_zero_disjointUnion {A B : Lang} (hA : LowLevel 0 A) (hB : LowLevel 0 B) :
    LowLevel 0 (disjointUnionLang A B) :=
  (lowLevel_zero_iff_inP _).mpr
    (inPOracle_disjointUnion ((lowLevel_zero_iff_inP A).mp hA) ((lowLevel_zero_iff_inP B).mp hB))

/-- **Flagship Theorem 3c (`L_1 = NP ∩ co-NP` Join Closure):** `A, B ∈ L_1 → A ⊕ B ∈ L_1`. -/
theorem lowLevel_one_disjointUnion {A B : Lang} (hA : LowLevel 1 A) (hB : LowLevel 1 B) :
    LowLevel 1 (disjointUnionLang A B) := by
  have hA' := (lowLevel_one_iff_np_inter_coNP A).mp hA
  have hB' := (lowLevel_one_iff_np_inter_coNP B).mp hB
  exact (lowLevel_one_iff_np_inter_coNP _).mpr
    ⟨inNPOracle_disjointUnion hA'.1 hB'.1, inCoNPOracle_disjointUnion hA'.2 hB'.2⟩

/-- **Flagship Theorem 3d (`L_k ⊕ L_0 ⊆ L_k` for all `k ≥ 0`):**
Joining any `A ∈ L_k` with a `P`-decidable partner `B ∈ L_0` stays inside `L_k`. -/
theorem lowLevel_disjointUnion_of_low0 {k : Nat} {A B : Lang}
    (hA : LowLevel k A) (hB : LowLevel 0 B) :
    LowLevel k (disjointUnionLang A B) := by
  have hBP : InP B := (lowLevel_zero_iff_inP B).mp hB
  have hBA : InPOracle A B := inPOracle_trans (inPOracle_emptyOracle A) hBP
  have hred : PolyTuringRed (disjointUnionLang A B) A :=
    inPOracle_disjointUnion (inPOracle_self A) hBA
  exact lowLevel_downward_turing (inNPOracle_disjointUnion hA.1 hB.1) hA hred

/-- **Flagship Theorem 3e (`L_k ⊕ L_1 ⊆ L_k` for all `k ≥ 1`):**
Joining any `A ∈ L_k` (`k ≥ 1`) with an `NP ∩ co-NP` partner `B ∈ L_1` stays inside `L_k`. -/
theorem lowLevel_disjointUnion_of_low1 {k : Nat} (hk : 1 ≤ k) {A B : Lang}
    (hA : LowLevel k A) (hB : LowLevel 1 B) :
    LowLevel k (disjointUnionLang A B) := by
  have hB' := (lowLevel_one_iff_np_inter_coNP B).mp hB
  have hBnpA : InNPOracle A B := inNPOracle_of_inPOracle (inPOracle_emptyOracle A) hB'.1
  have hBconpA : InCoNPOracle A B := inNPOracle_of_inPOracle (inPOracle_emptyOracle A) hB'.2
  refine ⟨inNPOracle_disjointUnion hA.1 hB.1, fun L hL => ?_⟩
  exact hA.2 L (inSigmaP_disjointUnion_elim_right hBnpA hBconpA k hk L hL)

/-- **Flagship Theorem 3f (`(BPP ∩ NP) ⊕ (BPP ∩ NP) ⊆ L_2`):**
The join of any two `BPP ∩ NP` languages remains in `BPP ∩ NP ⊆ L_2`. -/
theorem bpp_inter_np_disjointUnion_in_L2 {A B : Lang}
    (hAbpp : InBPP A) (hAnp : InNP A) (hBbpp : InBPP B) (hBnp : InNP B) :
    LowLevel 2 (disjointUnionLang A B) :=
  schoning83_bpp_inter_np_subset_L2 (inBPP_disjointUnion hAbpp hBbpp)
    (inNPOracle_disjointUnion hAnp hBnp)

/-- Relativized lowness criterion for `L_k` join closure at arbitrary level `k`:
if `A ∈ L_k`, `B ∈ NP`, and `B` is low relative to `A` at level `k` (`Σ_k^{P,A ⊕ B} ⊆ Σ_k^{P,A}`),
then `A ⊕ B ∈ L_k`. -/
theorem lowLevel_disjointUnion_of_rel_low {k : Nat} {A B : Lang}
    (hA : LowLevel k A) (hB : InNP B)
    (hrel : ∀ L : Lang, InSigmaP k (disjointUnionLang A B) L → InSigmaP k A L) :
    LowLevel k (disjointUnionLang A B) :=
  ⟨inNPOracle_disjointUnion hA.1 hB, fun L hL => hA.2 L (hrel L hL)⟩

/-- Downward join projection for `L_k` (all `k ≥ 0`): if `A ⊕ B ∈ L_k`, then `A ∈ L_k`. -/
theorem lowLevel_of_disjointUnion_left {k : Nat} {A B : Lang}
    (hAB : LowLevel k (disjointUnionLang A B)) (hA : InNP A) :
    LowLevel k A :=
  lowLevel_downward_turing hA hAB (polyTuringRed_left_disjointUnion A B)

/-- Downward join projection for `L_k` (all `k ≥ 0`): if `A ⊕ B ∈ L_k`, then `B ∈ L_k`. -/
theorem lowLevel_of_disjointUnion_right {k : Nat} {A B : Lang}
    (hAB : LowLevel k (disjointUnionLang A B)) (hB : InNP B) :
    LowLevel k B :=
  lowLevel_downward_turing hB hAB (polyTuringRed_right_disjointUnion A B)

end PNP.Schoning83
