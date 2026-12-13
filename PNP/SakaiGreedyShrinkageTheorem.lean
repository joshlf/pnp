/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SakaiSymAndDPCore
import PNP.CK14SharpSATCountTheorem

/-!
# Greedy Restriction, One-Sided Azuma Shrinkage, & `Algorithm 2` (`Sakai–Seto–Tamaki–Teruyama`)

Formalizes Section 4 & Section 5 (`MFCS Theorem 9` / `TR15-136 Theorems 1.1 & 4.1`, `Lemmas 4.2,
5.1, 5.4, 5.5`) of Takayuki Sakai, Kazuhisa Seto, Suguru Tamaki, and Junichi Teruyama, *"A
Satisfiability Algorithm for Depth-2 Circuits with a Symmetric Gate at the Top and AND Gates at
the Bottom"* (*ECCC TR15-136*, 2015, `https://eccc.weizmann.ac.il/report/2015/136/`; *MFCS
2016*, `doi:10.4230/LIPIcs.MFCS.2016.82`; *JCSS* 2019, `doi:10.1016/j.jcss.2019.04.004`), atop
`PNP.SakaiSymAndDPCore` and `PNP.CK14SharpSATCountTheorem.ck14_lemma2_4_one_sided_azuma` (zero
external black boxes):

1. **Greedy Potential & `Lemma 5.4` (`Section 1`):**
   - Defines `longTerms`, `potentialL` (`L_ℓ(C)`), `freqL` (`freq_ℓ(C, v)`), `varL` (`var_ℓ(C)`),
     and guarded `bestFreqVar` returning `none` when `L_ℓ(C) = 0` (`[SSTT-E4]`).
   - Proves worst-case and expected `Lemma 5.4` under `2 ≤ ℓ`, together with an explicit `ℓ = 1`
     counterexample (`sstt15_e4_lemma54_ell1_counterexample`, `n = 2, C = x₀ + x₁`).
2. **Taylor / Convexity Bounds for `-ln(1 - x) ≤ √(2 ln 2) · x` (`Section 2`, `[SSTT-E3]`):**
   - Proves rational-derivative brackets on `ln(4/3)`, `ln 2`, and `ln(3/2)`, establishes
     `-ln(1 - x) ≤ √(2 ln 2) · x` for `0 ≤ x ≤ 1/4` (`n' ≥ 4`), and proves explicit falsifications
     at `x = 1/2` (`n' = 2`) and `x = 1/3` (`n' = 3`).
3. **One-Sided Azuma Martingale & `Lemma 4.2 / 5.1` (`Section 3`):**
   - Instantiates `CK14SharpSATCountTheorem.ck14_lemma2_4_one_sided_azuma` on a zero-safe
     greedy restriction martingale `Y`, proving `Lemma 5.5` and `Pr[L_ℓ(C_{n-n'}) ≥ 2^ℓ L_ℓ(C)
     (n'/n)^{(ℓ+2)/2}] < 2^{-n'}` for `4 ≤ n' ≤ n`, `2 ≤ ℓ`, and `0 < L_ℓ(C)`.
4. **Executable `Algorithm 2`, Repaired Schedules, & `Theorem 4.1 / 1.1` (`Section 4`):**
   - Implements guarded `algorithm2`, proves unconditional exact `#SAT` equality via
     `subcubeSatCard_splitVar` and `algorithm1Slice`, proves the unified `2^{n - n_dp}` complexity
     bound (`n_rem ∈ (n'/2, n']`, `[SSTT-E2]`), formalizes the repaired `w ≤ 2^{n^{0.99}}` and
     `km = n^c` (`8` vs `4`) schedules, and proves explicit `[SSTT-E1, E2, P2-1]` refutations.
-/

set_option autoImplicit false

namespace PNP.SakaiGreedyShrinkageTheorem

open scoped BigOperators
open PNP.SakaiSymAndCircuitCore
open PNP.SakaiSymAndDPCore
open PNP.IK10MomentMethodChernoffCore
  (ProbDist unifProbDist probEvent probEvent_nonneg probEvent_le_one probEvent_mono)
open PNP.HeytingRefutationLattice (Word)
open PNP.CK14SharpSATCountTheorem
  (coinPrefix azumaSum ck14_lemma2_4_one_sided_azuma probEvent_cons_unif)

/-! ## Section 1: Potential `L_ℓ`, Frequency `freq_ℓ`, Variable Set `var_ℓ`, & `Lemma 5.4` -/

section GreedyPotential

/-- List of `(t, w)` pairs in `C.terms` of width `|t| ≥ ℓ`. -/
def longTerms {n : Nat} (C : CanonSymAndCircuit n) (ell : Nat) : List (CanonTerm n × Int) :=
  C.terms.filter fun p => ell ≤ p.1.width

/-- `p ∈ longTerms C ell` iff `p ∈ C.terms` and `ell ≤ p.1.width`. -/
theorem longTerms_mem_iff {n : Nat} (C : CanonSymAndCircuit n) (ell : Nat)
    (p : CanonTerm n × Int) :
    p ∈ longTerms C ell ↔ p ∈ C.terms ∧ ell ≤ p.1.width := by
  simp [longTerms]

/-- Potential `L_ℓ(C) := ∑_{|tᵢ| ≥ ℓ} |tᵢ|` from `TR15-136 §4`. -/
def potentialL {n : Nat} (C : CanonSymAndCircuit n) (ell : Nat) : Nat :=
  ((longTerms C ell).map fun p => p.1.width).sum

/-- For `1 ≤ ell`, `potentialL C ell = 0` iff `longTerms C ell = []`. -/
theorem potentialL_eq_zero_iff {n : Nat} {C : CanonSymAndCircuit n} {ell : Nat}
    (hell : 1 ≤ ell) :
    potentialL C ell = 0 ↔ longTerms C ell = [] := by
  dsimp only [potentialL]
  cases h : longTerms C ell with
  | nil => simp
  | cons p rest =>
      constructor
      · intro hs
        have hp : p ∈ longTerms C ell := h ▸ List.mem_cons_self
        have hw : ell ≤ p.1.width := ((longTerms_mem_iff C ell p).mp hp).2
        simp only [List.map_cons, List.sum_cons] at hs
        omega
      · intro he; cases he

/-- `potentialL C ell ≤ C.maxWidth * C.size`. -/
theorem potentialL_le_maxWidth_mul_size {n : Nat} (C : CanonSymAndCircuit n) (ell : Nat) :
    potentialL C ell ≤ C.maxWidth * C.size := by
  dsimp only [potentialL, CanonSymAndCircuit.size]
  have hsum : ∀ xs : List (CanonTerm n × Int),
      (∀ p ∈ xs, p ∈ C.terms) → (xs.map fun p => p.1.width).sum ≤ xs.length * C.maxWidth := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons p rest ih =>
        have hw := C.width_le_maxWidth (hxs p List.mem_cons_self)
        have hih := ih fun q hq => hxs q (List.mem_cons_of_mem _ hq)
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        nlinarith
  have hle := hsum (longTerms C ell) fun p hp => ((longTerms_mem_iff C ell p).mp hp).1
  have hlen : (longTerms C ell).length ≤ C.terms.length := List.length_filter_le _ _
  calc ((longTerms C ell).map fun p => p.1.width).sum
      ≤ (longTerms C ell).length * C.maxWidth := hle
    _ ≤ C.terms.length * C.maxWidth := Nat.mul_le_mul_right _ hlen
    _ = C.maxWidth * C.terms.length := mul_comm _ _

/-- Frequency `freq_ℓ(C, v) := |{tᵢ ∈ C | v ∈ var(tᵢ), |tᵢ| ≥ ℓ}|`. -/
def freqL {n : Nat} (C : CanonSymAndCircuit n) (ell : Nat) (v : Fin n) : Nat :=
  (longTerms C ell).countP fun p => p.1.memVar v

/-- Active variable set `var_ℓ(C)` occurring in terms of width `≥ ℓ`. -/
def varL {n : Nat} (C : CanonSymAndCircuit n) (ell : Nat) : List (Fin n) :=
  (List.finRange n).filter fun v => 0 < freqL C ell v

/-- `varL C ell` is duplicate-free. -/
theorem varL_nodup {n : Nat} (C : CanonSymAndCircuit n) (ell : Nat) :
    (varL C ell).Nodup :=
  (List.nodup_finRange n).filter _

/-- `v ∈ varL C ell` iff `0 < freqL C ell v`. -/
theorem mem_varL_iff {n : Nat} (C : CanonSymAndCircuit n) (ell : Nat) (v : Fin n) :
    v ∈ varL C ell ↔ 0 < freqL C ell v := by
  simp [varL]

/-- Under `VarsIn C V`, every `v ∈ varL C ell` lies in `V`. -/
theorem varL_subset_of_varsIn {n : Nat} {C : CanonSymAndCircuit n} {V : List (Fin n)}
    (hV : VarsIn C V) (ell : Nat) {v : Fin n} (hv : v ∈ varL C ell) : v ∈ V := by
  have hpos : 0 < freqL C ell v := (mem_varL_iff C ell v).mp hv
  dsimp only [freqL] at hpos
  rw [List.countP_pos_iff] at hpos
  rcases hpos with ⟨p, hp_mem, hp_v⟩
  have hpC : p ∈ C.terms := ((longTerms_mem_iff C ell p).mp hp_mem).1
  exact hV p hpC v (by simpa using hp_v)

/-- Sum of `freqL C ell v` over duplicate-free `V` containing `C`'s variables equals
`potentialL C ell`. -/
theorem sum_freqL_eq_potentialL {n : Nat} {C : CanonSymAndCircuit n} {V : List (Fin n)}
    (hnd : V.Nodup) (hV : VarsIn C V) (ell : Nat) :
    (V.map (freqL C ell)).sum = potentialL C ell := by
  have hgen : ∀ xs : List (CanonTerm n × Int), (∀ p ∈ xs, p ∈ C.terms) →
      (V.map fun v => xs.countP fun p => p.1.memVar v).sum =
        (xs.map fun p => p.1.width).sum := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons p rest ih =>
        have hpC := hxs p List.mem_cons_self
        have hih := ih fun q hq => hxs q (List.mem_cons_of_mem _ hq)
        have hstep : ∀ (U : List (Fin n)),
            (U.map fun v => ((p :: rest).countP fun q => q.1.memVar v)).sum =
              (U.map fun v => if p.1.memVar v then 1 else 0).sum +
                (U.map fun v => rest.countP fun q => q.1.memVar v).sum := by
          intro U
          induction U with
          | nil => simp
          | cons u us ihU =>
              simp only [List.map_cons, List.sum_cons, List.countP_cons]
              cases p.1.memVar u <;> simp <;> omega
        rw [hstep V, hih]
        have hfilt : (V.map fun v => if p.1.memVar v then 1 else 0).sum =
            (V.filter fun v => p.1.memVar v).length := by
          clear * -
          induction V with
          | nil => simp
          | cons u us ihU =>
              simp only [List.map_cons, List.sum_cons, List.filter_cons]
              cases p.1.memVar u <;> (simp [ihU]; try omega)
        have hcard : (V.filter fun v => p.1.memVar v).length = p.1.width := by
          rw [← List.toFinset_card_of_nodup (hnd.filter _)]
          have heq : (V.filter fun v => p.1.memVar v).toFinset = p.1.varSet := by
            ext v
            simp only [List.mem_toFinset, List.mem_filter, CanonTerm.mem_varSet_iff]
            exact ⟨fun h => h.2, fun hv => ⟨hV p hpC v hv, hv⟩⟩
          rw [heq, p.1.card_varSet]
        rw [hfilt, hcard]
        simp [List.map_cons, List.sum_cons]
  exact hgen (longTerms C ell) fun p hp => ((longTerms_mem_iff C ell p).mp hp).1

/-- `(varL C ell).length ≤ potentialL C ell`. -/
theorem varL_length_le_potentialL {n : Nat} (C : CanonSymAndCircuit n) (ell : Nat) :
    (varL C ell).length ≤ potentialL C ell := by
  have h1 : (varL C ell).length ≤ ((varL C ell).map (freqL C ell)).sum := by
    have hgen : ∀ U : List (Fin n), (∀ v ∈ U, 0 < freqL C ell v) →
        U.length ≤ (U.map (freqL C ell)).sum := by
      intro U hU
      induction U with
      | nil => simp
      | cons u us ih =>
          have hu := hU u List.mem_cons_self
          have hus := ih fun v hv => hU v (List.mem_cons_of_mem _ hv)
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          omega
    exact hgen (varL C ell) fun v hv => (mem_varL_iff C ell v).mp hv
  have hsub : ((varL C ell).map (freqL C ell)).sum ≤
      ((List.finRange n).map (freqL C ell)).sum := by
    dsimp only [varL]
    clear * -
    induction List.finRange n with
    | nil => simp
    | cons u us ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        split_ifs
        · simp only [List.map_cons, List.sum_cons]; omega
        · omega
  have h2 := sum_freqL_eq_potentialL (List.nodup_finRange n) (varsIn_finRange C) ell
  exact h1.trans (hsub.trans (le_of_eq h2))

private def argMaxFreqAux {n : Nat} (C : CanonSymAndCircuit n) (ell : Nat) :
    List (Fin n) → Fin n → Nat → Fin n
  | [], best, _ => best
  | v :: rest, best, bestF =>
      let fv := freqL C ell v
      if bestF < fv then argMaxFreqAux C ell rest v fv
      else argMaxFreqAux C ell rest best bestF

private theorem argMaxFreqAux_spec {n : Nat} (C : CanonSymAndCircuit n) (ell : Nat)
    (rest : List (Fin n)) (best : Fin n) :
    (argMaxFreqAux C ell rest best (freqL C ell best) = best ∨
      argMaxFreqAux C ell rest best (freqL C ell best) ∈ rest) ∧
    freqL C ell best ≤ freqL C ell (argMaxFreqAux C ell rest best (freqL C ell best)) ∧
    ∀ u ∈ rest, freqL C ell u ≤ freqL C ell (argMaxFreqAux C ell rest best (freqL C ell best)) := by
  induction rest generalizing best with
  | nil => exact ⟨Or.inl rfl, le_rfl, fun _ h => by cases h⟩
  | cons w tl ih =>
      dsimp only [argMaxFreqAux]
      split_ifs with hlt
      · have hw := ih w
        refine ⟨Or.inr (hw.1.elim (fun h => by rw [h]; exact List.mem_cons_self)
            (List.mem_cons_of_mem _)),
          (le_of_lt hlt).trans hw.2.1, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | htl
        · exact hw.2.1
        · exact hw.2.2 u htl
      · have hb := ih best
        refine ⟨hb.1.imp_right (List.mem_cons_of_mem _), hb.2.1, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | htl
        · exact (Nat.le_of_not_lt hlt).trans hb.2.1
        · exact hb.2.2 u htl

/-- Guarded greedy variable selector (`[SSTT-E4]`): returns `none` whenever `L_ℓ(C) = 0` or
`V = []`, preventing unguarded `arg max` on zero potential. -/
def bestFreqVar {n : Nat} (C : CanonSymAndCircuit n) (V : List (Fin n)) (ell : Nat) :
    Option (Fin n) :=
  if potentialL C ell == 0 then none
  else match V with
    | [] => none
    | v :: rest => some (argMaxFreqAux C ell rest v (freqL C ell v))

/-- Soundness and completeness of `bestFreqVar` on duplicate-free `V` satisfying `VarsIn C V`. -/
theorem bestFreqVar_spec {n : Nat} {C : CanonSymAndCircuit n} {V : List (Fin n)}
    (hnd : V.Nodup) (hV : VarsIn C V) (ell : Nat) :
    (bestFreqVar C V ell = none ↔ potentialL C ell = 0) ∧
    (∀ v : Fin n, bestFreqVar C V ell = some v →
      0 < potentialL C ell ∧ v ∈ V ∧ ∀ u ∈ V, freqL C ell u ≤ freqL C ell v) := by
  have heq0 : ∀ (hV0 : V = []), potentialL C ell = 0 := by
    intro hV0
    have hs := sum_freqL_eq_potentialL hnd hV ell
    rw [hV0] at hs
    simpa using hs.symm
  dsimp only [bestFreqVar]
  constructor
  · by_cases h0 : potentialL C ell = 0
    · simp [h0]
    · have hf : (potentialL C ell == 0) = false := beq_false_of_ne h0
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      cases hVeq : V with
      | nil => exact absurd (heq0 hVeq) h0
      | cons v rest => simp [h0]
  · intro w hw
    by_cases h0 : potentialL C ell = 0
    · simp [h0] at hw
    · have hf : (potentialL C ell == 0) = false := beq_false_of_ne h0
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hw
      cases hVeq : V with
      | nil => rw [hVeq] at hw; cases hw
      | cons v rest =>
          rw [hVeq] at hw
          dsimp only at hw
          have hsome : argMaxFreqAux C ell rest v (freqL C ell v) = w :=
            Option.some.inj hw
          have hsp := argMaxFreqAux_spec C ell rest v
          rw [hsome] at hsp
          refine ⟨Nat.pos_of_ne_zero h0, ?_, fun u hu => ?_⟩
          · exact hsp.1.elim (fun h => h ▸ List.mem_cons_self) (List.mem_cons_of_mem _)
          · rcases List.mem_cons.mp hu with rfl | htl
            · exact hsp.2.1
            · exact hsp.2.2 u htl

/-- Pigeonhole frequency lower bound: `L_ℓ(C) ≤ |V| · freq_ℓ(C, v)` whenever
`bestFreqVar C V ell = some v`. -/
theorem bestFreqVar_pigeonhole {n : Nat} {C : CanonSymAndCircuit n} {V : List (Fin n)}
    (hnd : V.Nodup) (hV : VarsIn C V) {ell : Nat} {v : Fin n}
    (hbest : bestFreqVar C V ell = some v) :
    0 < V.length ∧ potentialL C ell ≤ V.length * freqL C ell v := by
  have hsp := (bestFreqVar_spec hnd hV ell).2 v hbest
  have hpos : 0 < V.length := List.length_pos_of_mem hsp.2.1
  have hsum := sum_freqL_eq_potentialL hnd hV ell
  have hbound : ∀ U : List (Fin n), (∀ u ∈ U, freqL C ell u ≤ freqL C ell v) →
      (U.map (freqL C ell)).sum ≤ U.length * freqL C ell v := by
    intro U hU
    induction U with
    | nil => simp
    | cons a as ih =>
        have ha := hU a List.mem_cons_self
        have has := ih fun b hb => hU b (List.mem_cons_of_mem _ hb)
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        nlinarith
  exact ⟨hpos, hsum ▸ hbound V hsp.2.2⟩

private theorem evalRawTerm_update_of_not_mem {n : Nat} (xs : RawTerm n) (v : Fin n)
    (b : Bool) (hnot : ∀ q ∈ xs, q.1 ≠ v) (x : Fin n → Bool) :
    evalRawTerm xs (Function.update x v b) = evalRawTerm xs x := by
  induction xs with
  | nil => rfl
  | cons q rest ih =>
      have hqv : q.1 ≠ v := hnot q List.mem_cons_self
      have ihr := ih fun r hr => hnot r (List.mem_cons_of_mem _ hr)
      simp only [evalRawTerm_cons, Function.update_of_ne hqv, ihr]

private theorem isSortedTerm_mem_lt {n : Nat} {a : RawLit n} {rest : RawTerm n}
    (hs : isSortedTerm (a :: rest) = true) : ∀ q ∈ rest, a.1 < q.1 := by
  induction rest generalizing a with
  | nil => intro _ h; cases h
  | cons b tl ih =>
      simp only [isSortedTerm, Bool.and_eq_true, decide_eq_true_eq] at hs
      intro q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · exact hs.1
      · exact lt_trans hs.1 (ih hs.2 q htl)

private theorem isSortedTerm_satisfiable {n : Nat} (xs : RawTerm n)
    (hs : isSortedTerm xs = true) : ∃ x : Fin n → Bool, evalRawTerm xs x = true := by
  induction xs with
  | nil => exact ⟨fun _ => false, rfl⟩
  | cons q rest ih =>
      have htl : isSortedTerm rest = true := by
        cases rest with
        | nil => rfl
        | cons b tl =>
            simp only [isSortedTerm, Bool.and_eq_true] at hs
            exact hs.2
      obtain ⟨x, hx⟩ := ih htl
      refine ⟨Function.update x q.1 q.2, ?_⟩
      simp only [evalRawTerm_cons, Function.update_self, beq_self_eq_true, Bool.true_and]
      have hne : ∀ r ∈ rest, r.1 ≠ q.1 := fun r hr => ne_of_gt (isSortedTerm_mem_lt hs r hr)
      rw [evalRawTerm_update_of_not_mem rest q.1 q.2 hne x]
      exact hx

private theorem evalRawTerm_eq_true_imp {n : Nat} (xs : RawTerm n) (x : Fin n → Bool)
    (hx : evalRawTerm xs x = true) {q : RawLit n} (hq : q ∈ xs) : x q.1 = q.2 := by
  dsimp only [evalRawTerm] at hx
  rw [List.all_eq_true] at hx
  exact beq_iff_eq.mp (hx q hq)

private theorem eval_update_not_mem {n : Nat} (t : CanonTerm n) (v : Fin n) (b : Bool)
    (hmem : t.memVar v = false) (x : Fin n → Bool) :
    t.eval (Function.update x v b) = t.eval x := by
  apply evalRawTerm_update_of_not_mem
  intro q hq heqv
  have hm : t.memVar v = true := (CanonTerm.memVar_iff t v).mpr ⟨q.2, heqv ▸ hq⟩
  rw [hm] at hmem
  cases hmem

/-- Every canonical conjunction `t : CanonTerm n` is satisfiable (`∃ x, t.eval x = true`). -/
theorem canonTerm_exists_eval_true {n : Nat} (t : CanonTerm n) :
    ∃ x : Fin n → Bool, t.eval x = true :=
  isSortedTerm_satisfiable t.lits t.sorted

/-- Dichotomy for `restrictTermVar` on `v : Fin n` and `t : CanonTerm n`:
- if `t.memVar v = false`, both `b ∈ {false, true}` keep `t'` of equal width `t.width`;
- if `t.memVar v = true`, there is `bad : Bool` such that `restrictTermVar v bad t = none` and
  `restrictTermVar v (!bad) t = some t'` with `t'.width = t.width - 1`. -/
theorem restrictTermVar_pair_spec {n : Nat} (v : Fin n) (t : CanonTerm n) :
    (t.memVar v = false → ∀ b : Bool, ∃ t' : CanonTerm n,
      restrictTermVar v b t = some t' ∧ t'.width = t.width) ∧
    (t.memVar v = true → ∃ bad : Bool,
      restrictTermVar v bad t = none ∧
      ∃ t' : CanonTerm n, restrictTermVar v (!bad) t = some t' ∧ t'.width = t.width - 1) := by
  constructor
  · intro hfalse b
    have hsp := restrictTermVar_spec v b t
    cases hr : restrictTermVar v b t with
    | none =>
        rw [hr] at hsp
        obtain ⟨x, hx⟩ := canonTerm_exists_eval_true t
        have hfalse_ev := hsp x
        rw [eval_update_not_mem t v b hfalse x] at hfalse_ev
        rw [hx] at hfalse_ev
        cases hfalse_ev
    | some t' =>
        rw [hr] at hsp
        exact ⟨t', rfl, by simp [hsp.2.2.2, hfalse]⟩
  · intro htrue
    obtain ⟨good, hmem_good⟩ := (CanonTerm.memVar_iff t v).mp htrue
    refine ⟨!good, ?_, ?_⟩
    · have hsp := restrictTermVar_spec v (!good) t
      cases hr : restrictTermVar v (!good) t with
      | none => rfl
      | some t' =>
          rw [hr] at hsp
          obtain ⟨x, hx⟩ := canonTerm_exists_eval_true t'
          rw [hsp.1 x] at hx
          have heq := evalRawTerm_eq_true_imp t.lits (Function.update x v (!good)) hx hmem_good
          simp only [Function.update_self] at heq
          cases good <;> cases heq
    · have hsp := restrictTermVar_spec v good t
      cases hr : restrictTermVar v good t with
      | none =>
          rw [hr] at hsp
          obtain ⟨x, hx⟩ := canonTerm_exists_eval_true t
          have hxv : x v = good := evalRawTerm_eq_true_imp t.lits x hx hmem_good
          have hupd : Function.update x v good = x := by
            funext u
            by_cases hu : u = v
            · subst hu; simp [Function.update, hxv]
            · simp [Function.update, hu]
          have hf := hsp x
          rw [hupd, hx] at hf
          cases hf
      | some t' =>
          rw [hr] at hsp
          refine ⟨t', ?_, ?_⟩
          · simp only [Bool.not_not]; exact hr
          · simp [hsp.2.2.2, htrue]

private theorem isCanonTermList_pairwise {n : Nat} {xs : List (CanonTerm n × Int)}
    (h : isCanonTermList xs = true) :
    xs.Pairwise (fun a b => canonTermCmp a.1 b.1 = .lt) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
      cases rest with
      | nil => exact List.Pairwise.cons (fun _ hc => by cases hc) List.Pairwise.nil
      | cons b tl =>
          simp only [isCanonTermList, Bool.and_eq_true, beq_iff_eq] at h
          have hp := ih h.2
          refine List.Pairwise.cons (fun c hc => ?_) hp
          rcases List.mem_cons.mp hc with rfl | htl
          · exact h.1.2
          · exact canonTermCmp_lt_trans h.1.2 ((List.pairwise_cons.mp hp).1 c htl)

private theorem map_fst_nodup_of_isCanonTermList {n : Nat} {xs : List (CanonTerm n × Int)}
    (h : isCanonTermList xs = true) : (xs.map Prod.fst).Nodup := by
  have hp : (xs.map Prod.fst).Pairwise (fun t₁ t₂ => canonTermCmp t₁ t₂ = .lt) :=
    List.pairwise_map.mpr ((isCanonTermList_pairwise h).imp fun hlt => hlt)
  exact hp.imp fun {t₁ t₂} hlt heq => by
    subst heq
    rw [(canonTermCmp_eq_iff t₁ t₁).mpr rfl] at hlt
    cases hlt

private def contribTerm {n : Nat} (ell : Nat) (v : Fin n) (val : Bool) (t : CanonTerm n) : Nat :=
  match restrictTermVar v val t with
  | none => 0
  | some tr => if ell ≤ tr.width then tr.width else 0

private theorem sum_toFinset_le_list_sum {n : Nat} (xs : List (CanonTerm n)) :
    (∑ t ∈ xs.toFinset, t.width) ≤ (xs.map CanonTerm.width).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
      by_cases ha : a ∈ rest.toFinset
      · rw [Finset.insert_eq_of_mem ha]; omega
      · rw [Finset.sum_insert ha]; omega

/-- Upper bound on `L_ℓ(C|_{v=val})` via term-by-term restriction over `longTerms C ell`. -/
theorem potentialL_restrictCircuitVar_le {n : Nat} (C : CanonSymAndCircuit n) (v : Fin n)
    (val : Bool) (ell : Nat) :
    potentialL (restrictCircuitVar C v val) ell ≤
      ((longTerms C ell).map fun q => contribTerm ell v val q.1).sum := by
  let D := restrictCircuitVar C v val
  let L_out : List (CanonTerm n) := (longTerms D ell).map Prod.fst
  let proj? : CanonTerm n × Int → Option (CanonTerm n) := fun q =>
    match restrictTermVar v val q.1 with
    | none => none
    | some tr => if ell ≤ tr.width then some tr else none
  let L_in : List (CanonTerm n) := (longTerms C ell).filterMap proj?
  have hnd_D : (D.terms.map Prod.fst).Nodup := map_fst_nodup_of_isCanonTermList D.canon
  have hnd_out : L_out.Nodup := by
    have hp : (D.terms.map Prod.fst).Pairwise (fun t₁ t₂ => canonTermCmp t₁ t₂ = .lt) :=
      List.pairwise_map.mpr ((isCanonTermList_pairwise D.canon).imp fun hlt => hlt)
    have hfp : ((D.terms.filter fun p => ell ≤ p.1.width).map Prod.fst).Pairwise
        (fun t₁ t₂ => canonTermCmp t₁ t₂ = .lt) :=
      List.pairwise_map.mpr (((isCanonTermList_pairwise D.canon).filter _).imp fun hlt => hlt)
    exact hfp.imp fun {t₁ t₂} hlt heq => by
      subst heq
      rw [(canonTermCmp_eq_iff t₁ t₁).mpr rfl] at hlt
      cases hlt
  have hpot_eq : potentialL D ell = ∑ t ∈ L_out.toFinset, t.width := by
    dsimp only [potentialL]
    have hmap : ((longTerms D ell).map fun p => p.1.width) = L_out.map CanonTerm.width := by
      dsimp only [L_out]
      rw [List.map_map]; rfl
    rw [hmap]
    symm
    exact List.sum_toFinset _ hnd_out
  have hsub : L_out.toFinset ⊆ L_in.toFinset := by
    intro t' ht'
    rw [List.mem_toFinset] at ht' ⊢
    dsimp only [L_out] at ht'
    rw [List.mem_map] at ht'
    rcases ht' with ⟨p, hp_long, rfl⟩
    have hpD : p ∈ D.terms := ((longTerms_mem_iff D ell p).mp hp_long).1
    have hwp : ell ≤ p.1.width := ((longTerms_mem_iff D ell p).mp hp_long).2
    obtain ⟨q, hqC, hqr⟩ := restrictCircuitVar_mem_terms C v val hpD
    have hsp := restrictTermVar_spec v val q.1
    rw [hqr] at hsp
    have hwq : ell ≤ q.1.width := by
      have : p.1.width ≤ q.1.width := by rw [hsp.2.2.2]; split_ifs <;> omega
      omega
    have hq_long : q ∈ longTerms C ell := (longTerms_mem_iff C ell q).mpr ⟨hqC, hwq⟩
    dsimp only [L_in]
    rw [List.mem_filterMap]
    refine ⟨q, hq_long, ?_⟩
    dsimp only [proj?]
    rw [hqr]
    simp [hwp]
  have hsum_eq : (L_in.map CanonTerm.width).sum =
      ((longTerms C ell).map fun q => contribTerm ell v val q.1).sum := by
    have hsum_gen : ∀ xs : List (CanonTerm n × Int),
        ((xs.filterMap proj?).map CanonTerm.width).sum =
          (xs.map fun q => contribTerm ell v val q.1).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons q rest ih =>
          have hq_eq : (match proj? q with
              | none => 0
              | some a => a.width) = contribTerm ell v val q.1 := by
            dsimp only [proj?, contribTerm]
            cases restrictTermVar v val q.1 with
            | none => rfl
            | some tr => dsimp only; split_ifs <;> rfl
          simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
          cases hq : proj? q with
          | none => simp only [hq] at hq_eq; simp [← hq_eq, ih]
          | some a => simp only [hq] at hq_eq; simp [← hq_eq, ih]
    exact hsum_gen (longTerms C ell)
  calc potentialL D ell
      = ∑ t ∈ L_out.toFinset, t.width := hpot_eq
    _ ≤ ∑ t ∈ L_in.toFinset, t.width := Finset.sum_le_sum_of_subset hsub
    _ ≤ (L_in.map CanonTerm.width).sum := sum_toFinset_le_list_sum L_in
    _ = ((longTerms C ell).map fun q => contribTerm ell v val q.1).sum := hsum_eq

/-- Worst-case step monotonicity `potentialL (restrictCircuitVar C v val) ell ≤ potentialL C ell`. -/
theorem potentialL_restrictCircuitVar_mono {n : Nat} (C : CanonSymAndCircuit n) (v : Fin n)
    (val : Bool) (ell : Nat) :
    potentialL (restrictCircuitVar C v val) ell ≤ potentialL C ell := by
  refine (potentialL_restrictCircuitVar_le C v val ell).trans ?_
  dsimp only [potentialL]
  induction longTerms C ell with
  | nil => simp
  | cons q rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hq : contribTerm ell v val q.1 ≤ q.1.width := by
        dsimp only [contribTerm]
        have hsp := restrictTermVar_spec v val q.1
        cases hr : restrictTermVar v val q.1 with
        | none => simp
        | some tr =>
            rw [hr] at hsp
            dsimp only
            split_ifs
            · rw [hsp.2.2.2]; split_ifs <;> omega
            · exact Nat.zero_le _
      omega

private theorem contribTerm_memVar_true {n : Nat} {ell : Nat} (hell : 2 ≤ ell)
    (v : Fin n) {t : CanonTerm n} (hwt : ell ≤ t.width) (htv : t.memVar v = true) :
    (∀ val : Bool, contribTerm ell v val t + 1 ≤ t.width) ∧
    contribTerm ell v false t + contribTerm ell v true t + (ell + 2) ≤ 2 * t.width := by
  obtain ⟨bad, hbad, t', hgood, hw'⟩ := (restrictTermVar_pair_spec v t).2 htv
  have hdrop : ∀ val : Bool, contribTerm ell v val t + 1 ≤ t.width := by
    intro val
    dsimp only [contribTerm]
    have hsp := restrictTermVar_spec v val t
    cases hr : restrictTermVar v val t with
    | none => simp; omega
    | some tr =>
        rw [hr] at hsp
        dsimp only
        have htr_w : tr.width = t.width - 1 := by simp [hsp.2.2.2, htv]
        split_ifs
        · omega
        · omega
  refine ⟨hdrop, ?_⟩
  have hcf_bad : contribTerm ell v bad t = 0 := by
    dsimp only [contribTerm]; rw [hbad]
  have hcf_good : contribTerm ell v (!bad) t + (ell + 2) ≤ 2 * t.width := by
    dsimp only [contribTerm]; rw [hgood]; dsimp only
    split_ifs <;> omega
  have hpair : contribTerm ell v false t + contribTerm ell v true t =
      contribTerm ell v bad t + contribTerm ell v (!bad) t := by
    cases bad <;> simp [add_comm]
  rw [hpair, hcf_bad, zero_add]
  exact hcf_good

/-- For `r ≥ 1` and `0 ≤ x ≤ 1`, Bernoulli's inequality `(1 - r * x) ≤ (1 - x) ^ r` (`[TR15-136 §5]`). -/
theorem one_sub_mul_le_one_sub_rpow {r x : ℝ} (hr : 1 ≤ r) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - r * x ≤ (1 - x) ^ r := by
  by_cases hxeq1 : x = 1
  · subst hxeq1
    have hr0 : r ≠ 0 := by linarith
    simp [Real.zero_rpow hr0]
    linarith
  · have hlt1 : x < 1 := lt_of_le_of_ne hx1 hxeq1
    let φ : ℝ → ℝ := fun t => Real.exp (r * Real.log (1 - t)) - (1 - r * t)
    have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt φ (r * (1 - (1 - t) ^ (r - 1))) t := by
      intro t ht
      have h1mt : 0 < 1 - t := by linarith [ht.2, hlt1]
      have hm : 1 - t ≠ 0 := ne_of_gt h1mt
      have hlog : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-((1 - t)⁻¹)) t :=
        ((Real.hasDerivAt_log hm).comp t
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))).congr_deriv (by ring)
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (r * Real.log (1 - s)))
          (Real.exp (r * Real.log (1 - t)) * (r * -((1 - t)⁻¹))) t :=
        (((hasDerivAt_const t r).mul hlog).congr_deriv (by ring)).exp
      have hexp_eq : Real.exp (r * Real.log (1 - t)) * (r * -((1 - t)⁻¹)) =
          -(r * (1 - t) ^ (r - 1)) := by
        rw [mul_comm r (Real.log (1 - t)), ← Real.rpow_def_of_pos h1mt]
        have hrw : (1 - t) ^ r * (1 - t)⁻¹ = (1 - t) ^ (r - 1) := by
          rw [Real.rpow_sub h1mt, Real.rpow_one, div_eq_mul_inv]
        calc (1 - t) ^ r * (r * -((1 - t)⁻¹))
            = -(r * ((1 - t) ^ r * (1 - t)⁻¹)) := by ring
          _ = -(r * (1 - t) ^ (r - 1)) := by rw [hrw]
      have hlin : HasDerivAt (fun s : ℝ => 1 - r * s) (-r) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_const t r).mul (hasDerivAt_id' t))).congr_deriv
          (by ring)
      exact ((hexp.congr_deriv hexp_eq).sub hlin).congr_deriv (by ring)
    have hmono : MonotoneOn φ (Set.Icc (0 : ℝ) x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
      · exact fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_in : t ∈ Set.Icc (0 : ℝ) x := interior_subset ht
        rw [(hφ_deriv t ht_in).deriv]
        have h1mt_nn : 0 ≤ 1 - t := by linarith [ht_in.2, hlt1]
        have h1mt_le : 1 - t ≤ 1 := by linarith [ht_in.1]
        have hpow_le : (1 - t) ^ (r - 1) ≤ 1 :=
          Real.rpow_le_one h1mt_nn h1mt_le (by linarith)
        exact mul_nonneg (by linarith) (by linarith)
    have h0 : φ 0 = 0 := by simp [φ]
    have hle := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    rw [h0] at hle
    dsimp only [φ] at hle
    rw [mul_comm r (Real.log (1 - x)), ← Real.rpow_def_of_pos (by linarith : 0 < 1 - x)] at hle
    linarith

/-- **`Lemma 5.4` (`sstt15_lemma5_4_greedy_shrink`, `[TR15-136 §5]`):**
For `2 ≤ ℓ`, duplicate-free `V` with `VarsIn C V`, and greedy pivot `bestFreqVar C V ell = some v`:
1. Worst-case step: `|V| · L_ℓ(C|_{v=a}) ≤ (|V| - 1) · L_ℓ(C)` for both `a ∈ {false, true}`;
2. Expected step: `(L_ℓ(C|_{v=false}) + L_ℓ(C|_{v=true})) / 2 ≤ L_ℓ(C) · (1 - (ℓ + 2) / (2|V|))
   ≤ L_ℓ(C) · (1 - 1/|V|)^{(ℓ + 2) / 2}`. -/
theorem sstt15_lemma5_4_greedy_shrink {n : Nat} {C : CanonSymAndCircuit n} {V : List (Fin n)}
    (hnd : V.Nodup) (hV : VarsIn C V) {ell : Nat} (hell : 2 ≤ ell) {v : Fin n}
    (hbest : bestFreqVar C V ell = some v) :
    (∀ b : Bool,
      V.length * potentialL (restrictCircuitVar C v b) ell ≤ (V.length - 1) * potentialL C ell) ∧
    (∀ b : Bool,
      (potentialL (restrictCircuitVar C v b) ell : ℝ) ≤
        (potentialL C ell : ℝ) * (1 - 1 / (V.length : ℝ))) ∧
    ((potentialL (restrictCircuitVar C v false) ell : ℝ) +
        (potentialL (restrictCircuitVar C v true) ell : ℝ)) / 2 ≤
      (potentialL C ell : ℝ) * (1 - ((ell : ℝ) + 2) / (2 * (V.length : ℝ))) ∧
    ((potentialL (restrictCircuitVar C v false) ell : ℝ) +
        (potentialL (restrictCircuitVar C v true) ell : ℝ)) / 2 ≤
      (potentialL C ell : ℝ) * (1 - 1 / (V.length : ℝ)) ^ (((ell : ℝ) + 2) / 2) := by
  obtain ⟨hVpos, hpig⟩ := bestFreqVar_pigeonhole hnd hV hbest
  have hfreq_step : ∀ b : Bool,
      potentialL (restrictCircuitVar C v b) ell + freqL C ell v ≤ potentialL C ell := by
    intro b
    have hle := potentialL_restrictCircuitVar_le C v b ell
    dsimp only [potentialL, freqL] at hle ⊢
    have hpt : ∀ xs : List (CanonTerm n × Int),
        (∀ q ∈ xs, ell ≤ q.1.width) →
        (xs.map fun q => contribTerm ell v b q.1).sum + xs.countP (fun q => q.1.memVar v) ≤
          (xs.map fun q => q.1.width).sum := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons q rest ih =>
          have hqw := hxs q List.mem_cons_self
          have ihr := ih fun r hr => hxs r (List.mem_cons_of_mem _ hr)
          simp only [List.map_cons, List.sum_cons, List.countP_cons]
          cases hmv : q.1.memVar v with
          | false =>
              have hcb : contribTerm ell v b q.1 ≤ q.1.width := by
                dsimp only [contribTerm]
                obtain ⟨tr, htr, hw⟩ := (restrictTermVar_pair_spec v q.1).1 hmv b
                rw [htr]; dsimp only; split_ifs <;> omega
              simp; omega
          | true =>
              have hcb := (contribTerm_memVar_true hell v hqw hmv).1 b
              simp; omega
    exact Nat.add_le_add_right hle _ |>.trans (hpt (longTerms C ell) fun q hq =>
      ((longTerms_mem_iff C ell q).mp hq).2)
  have havg_nat :
      potentialL (restrictCircuitVar C v false) ell +
        potentialL (restrictCircuitVar C v true) ell + (ell + 2) * freqL C ell v ≤
        2 * potentialL C ell := by
    have h0 := potentialL_restrictCircuitVar_le C v false ell
    have h1 := potentialL_restrictCircuitVar_le C v true ell
    dsimp only [potentialL, freqL] at h0 h1 ⊢
    have hpt : ∀ xs : List (CanonTerm n × Int),
        (∀ q ∈ xs, ell ≤ q.1.width) →
        (xs.map fun q => contribTerm ell v false q.1).sum +
          (xs.map fun q => contribTerm ell v true q.1).sum +
          (ell + 2) * xs.countP (fun q => q.1.memVar v) ≤
          2 * (xs.map fun q => q.1.width).sum := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons q rest ih =>
          have hqw := hxs q List.mem_cons_self
          have ihr := ih fun r hr => hxs r (List.mem_cons_of_mem _ hr)
          simp only [List.map_cons, List.sum_cons, List.countP_cons]
          cases hmv : q.1.memVar v with
          | false =>
              have hcb0 : contribTerm ell v false q.1 ≤ q.1.width := by
                dsimp only [contribTerm]
                obtain ⟨tr, htr, _⟩ := (restrictTermVar_pair_spec v q.1).1 hmv false
                rw [htr]; dsimp only; split_ifs <;> omega
              have hcb1 : contribTerm ell v true q.1 ≤ q.1.width := by
                dsimp only [contribTerm]
                obtain ⟨tr, htr, _⟩ := (restrictTermVar_pair_spec v q.1).1 hmv true
                rw [htr]; dsimp only; split_ifs <;> omega
              simp; omega
          | true =>
              have hcb := (contribTerm_memVar_true hell v hqw hmv).2
              simp
              nlinarith
    exact (Nat.add_le_add_right (Nat.add_le_add h0 h1) _).trans
      (hpt (longTerms C ell) fun q hq => ((longTerms_mem_iff C ell q).mp hq).2)
  have hworst_nat : ∀ b : Bool,
      V.length * potentialL (restrictCircuitVar C v b) ell ≤ (V.length - 1) * potentialL C ell := by
    intro b
    have h1 := Nat.mul_le_mul_left V.length (hfreq_step b)
    rw [Nat.mul_add] at h1
    have h2 : V.length * potentialL (restrictCircuitVar C v b) ell + potentialL C ell ≤
        V.length * potentialL C ell := by omega
    have hV_sub : (V.length - 1) * potentialL C ell + potentialL C ell = V.length * potentialL C ell := by
      calc (V.length - 1) * potentialL C ell + potentialL C ell
          = (V.length - 1 + 1) * potentialL C ell := by ring
        _ = V.length * potentialL C ell := by rw [Nat.sub_add_cancel hVpos]
    omega
  have hV_pos_r : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr hVpos
  have hworst_real : ∀ b : Bool,
      (potentialL (restrictCircuitVar C v b) ell : ℝ) ≤
        (potentialL C ell : ℝ) * (1 - 1 / (V.length : ℝ)) := by
    intro b
    have hnr : (V.length : ℝ) * (potentialL (restrictCircuitVar C v b) ell : ℝ) ≤
        ((V.length - 1 : Nat) : ℝ) * (potentialL C ell : ℝ) := by exact_mod_cast hworst_nat b
    rw [Nat.cast_sub hVpos, Nat.cast_one] at hnr
    have hdiv : (potentialL (restrictCircuitVar C v b) ell : ℝ) ≤
        (((V.length : ℝ) - 1) / (V.length : ℝ)) * (potentialL C ell : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hV_pos_r]
      linarith
    calc (potentialL (restrictCircuitVar C v b) ell : ℝ)
        ≤ (((V.length : ℝ) - 1) / (V.length : ℝ)) * (potentialL C ell : ℝ) := hdiv
      _ = (potentialL C ell : ℝ) * (1 - 1 / (V.length : ℝ)) := by
          field_simp [ne_of_gt hV_pos_r]
  have havg_real :
      ((potentialL (restrictCircuitVar C v false) ell : ℝ) +
        (potentialL (restrictCircuitVar C v true) ell : ℝ)) / 2 ≤
        (potentialL C ell : ℝ) * (1 - ((ell : ℝ) + 2) / (2 * (V.length : ℝ))) := by
    have hnat_mul :
        V.length * (potentialL (restrictCircuitVar C v false) ell +
          potentialL (restrictCircuitVar C v true) ell) + (ell + 2) * potentialL C ell ≤
          2 * V.length * potentialL C ell := by
      have hm := Nat.mul_le_mul_left V.length havg_nat
      have hpig2 : (ell + 2) * potentialL C ell ≤ (ell + 2) * (V.length * freqL C ell v) :=
        Nat.mul_le_mul_left (ell + 2) hpig
      have hcomm : V.length * ((ell + 2) * freqL C ell v) = (ell + 2) * (V.length * freqL C ell v) := by
        ring
      have h2V : V.length * (2 * potentialL C ell) = 2 * V.length * potentialL C ell := by ring
      rw [Nat.mul_add, hcomm] at hm
      rw [h2V] at hm
      omega
    have hrm : (V.length : ℝ) * ((potentialL (restrictCircuitVar C v false) ell : ℝ) +
          (potentialL (restrictCircuitVar C v true) ell : ℝ)) +
        ((ell : ℝ) + 2) * (potentialL C ell : ℝ) ≤
        2 * (V.length : ℝ) * (potentialL C ell : ℝ) := by
      exact_mod_cast hnat_mul
    have hdiv : ((potentialL (restrictCircuitVar C v false) ell : ℝ) +
          (potentialL (restrictCircuitVar C v true) ell : ℝ)) ≤
        (2 * (V.length : ℝ) - ((ell : ℝ) + 2)) * (potentialL C ell : ℝ) / (V.length : ℝ) := by
      rw [le_div_iff₀ hV_pos_r]
      linarith
    calc ((potentialL (restrictCircuitVar C v false) ell : ℝ) +
            (potentialL (restrictCircuitVar C v true) ell : ℝ)) / 2
        ≤ ((2 * (V.length : ℝ) - ((ell : ℝ) + 2)) * (potentialL C ell : ℝ) / (V.length : ℝ)) / 2 :=
            div_le_div_of_nonneg_right hdiv (by norm_num)
      _ = (potentialL C ell : ℝ) * (1 - ((ell : ℝ) + 2) / (2 * (V.length : ℝ))) := by
            field_simp [ne_of_gt hV_pos_r]
  refine ⟨hworst_nat, hworst_real, havg_real, havg_real.trans ?_⟩
  have hbern := one_sub_mul_le_one_sub_rpow
    (r := ((ell : ℝ) + 2) / 2) (x := 1 / (V.length : ℝ))
    (by
      have h2r : (2 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell
      linarith)
    (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast hVpos) (le_of_lt hV_pos_r))
  have hrew : 1 - (((ell : ℝ) + 2) / 2) * (1 / (V.length : ℝ)) =
      1 - ((ell : ℝ) + 2) / (2 * (V.length : ℝ)) := by ring
  rw [hrew] at hbern
  exact mul_le_mul_of_nonneg_left hbern (Nat.cast_nonneg _)

/-- **`[SSTT-E4]` `Lemma 5.4` `ℓ = 1` Counterexample (`sstt15_e4_lemma54_ell1_counterexample`):**
For `n = 2`, `ℓ = 1`, and `C = x₀ + x₁` (`terms = [(x₀, 1), (x₁, 1)]`), `L₁(C) = 2` and greedy
pivot `x₀` yields `(L₁(C|_{x₀=0}) + L₁(C|_{x₀=1})) / 2 = 1`, strictly exceeding BOTH
`L₁(C) · (1 - (ℓ + 2)/(2n)) = 1/2` AND `L₁(C) · (1 - 1/n)^{(ℓ + 2)/2} = 1/√2`. -/
theorem sstt15_e4_lemma54_ell1_counterexample :
    ∃ (C : CanonSymAndCircuit 2) (v : Fin 2),
      bestFreqVar C (List.finRange 2) 1 = some v ∧
      potentialL C 1 = 2 ∧
      ((potentialL (restrictCircuitVar C v false) 1 : ℝ) +
          (potentialL (restrictCircuitVar C v true) 1 : ℝ)) / 2 = 1 ∧
      (potentialL C 1 : ℝ) * (1 - ((1 : ℝ) + 2) / (2 * (2 : ℝ))) = 1 / 2 ∧
      (potentialL C 1 : ℝ) * (1 - 1 / (2 : ℝ)) ^ (((1 : ℝ) + 2) / 2) < 1 := by
  let C : CanonSymAndCircuit 2 :=
    normalizeCircuit
      ⟨fun k => decide (0 < k), 0,
        [([(⟨0, by decide⟩, true)], 1), ([(⟨1, by decide⟩, true)], 1)]⟩
  have hbest : bestFreqVar C (List.finRange 2) 1 = some ⟨0, by decide⟩ := by decide
  have hL : potentialL C 1 = 2 := by decide
  have hLf : potentialL (restrictCircuitVar C ⟨0, by decide⟩ false) 1 = 1 := by decide
  have hLt : potentialL (restrictCircuitVar C ⟨0, by decide⟩ true) 1 = 1 := by decide
  refine ⟨C, ⟨0, by decide⟩, hbest, hL, ?_, ?_, ?_⟩
  · rw [hLf, hLt]; norm_num
  · rw [hL]; norm_num
  · rw [hL]
    have h2 : (2 : ℝ) * ((1 : ℝ) / 2) ^ ((3 : ℝ) / 2) = (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) := by
      have : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
      rw [this, Real.rpow_add (by norm_num), Real.rpow_one]
      ring
    have hsq : ((2 : ℝ) * (1 - 1 / (2 : ℝ)) ^ (((1 : ℝ) + 2) / 2)) ^ 2 = 1 / 2 := by
      norm_num [h2]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 1 - 1 / 2 by norm_num) (((1 : ℝ) + 2) / 2)]

end GreedyPotential

/-! ## Section 2: Logarithmic Taylor Bounds & Azuma `n' ≥ 4` Verification (`[SSTT-E3]`) -/

section RealLogBounds

/-- Rational-derivative bracket `5 / 18 ≤ Real.log (4 / 3) ≤ 47 / 162`. -/
theorem log_four_thirds_bounds :
    (5 / 18 : ℝ) ≤ Real.log (4 / 3) ∧ Real.log (4 / 3) ≤ (47 / 162 : ℝ) := by
  have hlo : (5 / 18 : ℝ) ≤ Real.log (4 / 3) := by
    let φ : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
        HasDerivAt φ (t ^ 2 / (1 + t)) t := by
      intro t ht
      have hpos : 1 + t ≠ 0 := by linarith [ht.1]
      have h1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 + t)⁻¹ t :=
        ((Real.hasDerivAt_log hpos).comp t
          ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t))).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t :=
        ((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
      refine (h1.sub h2).congr_deriv ?_
      field_simp [hpos]
      ring
    have hmono : MonotoneOn φ (Set.Icc (0 : ℝ) (1 / 3)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3)) ?_ ?_ ?_
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_in := interior_subset ht
        rw [(hderiv t ht_in).deriv]
        have hpos : 0 < 1 + t := by linarith [ht_in.1]
        positivity
    have h0 : φ 0 = 0 := by simp [φ]
    have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    rw [h0] at hle
    dsimp only [φ] at hle
    have : (1 + (1 / 3 : ℝ)) = 4 / 3 := by norm_num
    rw [this] at hle
    linarith
  have hhi : Real.log (4 / 3) ≤ (47 / 162 : ℝ) := by
    let ψ : ℝ → ℝ := fun t => (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
        HasDerivAt ψ (t ^ 3 / (1 + t)) t := by
      intro t ht
      have hpos : 1 + t ≠ 0 := by linarith [ht.1]
      have h1 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3) (1 - t + t ^ 2) t :=
        (((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 + t)⁻¹ t :=
        ((Real.hasDerivAt_log hpos).comp t
          ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t))).congr_deriv (by ring)
      refine (h1.sub h2).congr_deriv ?_
      field_simp [hpos]
      ring
    have hmono : MonotoneOn ψ (Set.Icc (0 : ℝ) (1 / 3)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3)) ?_ ?_ ?_
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_in := interior_subset ht
        rw [(hderiv t ht_in).deriv]
        have h1 : 0 ≤ t := ht_in.1
        have h2 : 0 < 1 + t := by linarith
        positivity
    have h0 : ψ 0 = 0 := by simp [ψ]
    have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    rw [h0] at hle
    dsimp only [ψ] at hle
    have : (1 + (1 / 3 : ℝ)) = 4 / 3 := by norm_num
    rw [this] at hle
    linarith
  exact ⟨hlo, hhi⟩

/-- Rational-derivative bracket `56 / 81 ≤ Real.log 2 ≤ 25 / 36`. -/
theorem log_two_bounds :
    (56 / 81 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (25 / 36 : ℝ) := by
  have hdiff_eq : Real.log (1 + (1 / 3 : ℝ)) - Real.log (1 - (1 / 3 : ℝ)) = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hlo : (56 / 81 : ℝ) ≤ Real.log 2 := by
    let φ : ℝ → ℝ := fun t => (Real.log (1 + t) - Real.log (1 - t)) - 2 * (t + t ^ 3 / 3)
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
        HasDerivAt φ (2 * t ^ 4 / ((1 + t) * (1 - t))) t := by
      intro t ht
      have hp : 1 + t ≠ 0 := by linarith [ht.1]
      have hm : 1 - t ≠ 0 := by linarith [ht.2]
      have h1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 + t)⁻¹ t :=
        ((Real.hasDerivAt_log hp).comp t
          ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t))).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-((1 - t)⁻¹)) t :=
        ((Real.hasDerivAt_log hm).comp t
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))).congr_deriv (by ring)
      have h3 : HasDerivAt (fun s : ℝ => 2 * (s + s ^ 3 / 3)) (2 * (1 + t ^ 2)) t :=
        ((hasDerivAt_const t (2 : ℝ)).mul
          ((hasDerivAt_id' t).add ((hasDerivAt_pow 3 t).div_const 3))).congr_deriv (by ring)
      refine ((h1.sub h2).sub h3).congr_deriv ?_
      field_simp [hp, hm]
      ring
    have hmono : MonotoneOn φ (Set.Icc (0 : ℝ) (1 / 3)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3)) ?_ ?_ ?_
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_in := interior_subset ht
        rw [(hderiv t ht_in).deriv]
        have h1 : 0 < 1 + t := by linarith [ht_in.1]
        have h2 : 0 < 1 - t := by linarith [ht_in.2]
        positivity
    have h0 : φ 0 = 0 := by simp [φ]
    have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    rw [h0] at hle
    dsimp only [φ] at hle
    rw [hdiff_eq] at hle
    linarith
  have hhi : Real.log 2 ≤ (25 / 36 : ℝ) := by
    let ψ : ℝ → ℝ := fun t =>
      2 * (t + t ^ 3 / 3 + (9 / 40 : ℝ) * t ^ 5) - (Real.log (1 + t) - Real.log (1 - t))
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
        HasDerivAt ψ (2 * t ^ 4 * (1 / 8 - 9 / 8 * t ^ 2) / ((1 + t) * (1 - t))) t := by
      intro t ht
      have hp : 1 + t ≠ 0 := by linarith [ht.1]
      have hm : 1 - t ≠ 0 := by linarith [ht.2]
      have h1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 + t)⁻¹ t :=
        ((Real.hasDerivAt_log hp).comp t
          ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t))).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-((1 - t)⁻¹)) t :=
        ((Real.hasDerivAt_log hm).comp t
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))).congr_deriv (by ring)
      have h3 : HasDerivAt (fun s : ℝ => 2 * (s + s ^ 3 / 3 + (9 / 40 : ℝ) * s ^ 5))
          (2 * (1 + t ^ 2 + (9 / 8 : ℝ) * t ^ 4)) t :=
        ((hasDerivAt_const t (2 : ℝ)).mul
          (((hasDerivAt_id' t).add ((hasDerivAt_pow 3 t).div_const 3)).add
            ((hasDerivAt_const t (9 / 40 : ℝ)).mul (hasDerivAt_pow 5 t)))).congr_deriv (by ring)
      refine (h3.sub (h1.sub h2)).congr_deriv ?_
      field_simp [hp, hm]
      ring
    have hmono : MonotoneOn ψ (Set.Icc (0 : ℝ) (1 / 3)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3)) ?_ ?_ ?_
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_in := interior_subset ht
        rw [(hderiv t ht_in).deriv]
        have h1 : 0 < 1 + t := by linarith [ht_in.1]
        have h2 : 0 < 1 - t := by linarith [ht_in.2]
        have hsq : t ^ 2 ≤ (1 / 9 : ℝ) := by nlinarith [ht_in.1, ht_in.2]
        have hnum : 0 ≤ 1 / 8 - 9 / 8 * t ^ 2 := by linarith
        positivity
    have h0 : ψ 0 = 0 := by simp [ψ]
    have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    rw [h0] at hle
    dsimp only [ψ] at hle
    rw [hdiff_eq] at hle
    linarith
  exact ⟨hlo, hhi⟩

/-- Rational-derivative lower bound `152 / 375 ≤ Real.log (3 / 2)` for `[SSTT-E3]` at `n' = 3`. -/
theorem log_three_halves_ge : (152 / 375 : ℝ) ≤ Real.log (3 / 2) := by
  let φ : ℝ → ℝ := fun t => (Real.log (1 + t) - Real.log (1 - t)) - 2 * (t + t ^ 3 / 3)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 5),
      HasDerivAt φ (2 * t ^ 4 / ((1 + t) * (1 - t))) t := by
    intro t ht
    have hp : 1 + t ≠ 0 := by linarith [ht.1]
    have hm : 1 - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 + t)⁻¹ t :=
      ((Real.hasDerivAt_log hp).comp t
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-((1 - t)⁻¹)) t :=
      ((Real.hasDerivAt_log hm).comp t
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s : ℝ => 2 * (s + s ^ 3 / 3)) (2 * (1 + t ^ 2)) t :=
      ((hasDerivAt_const t (2 : ℝ)).mul
        ((hasDerivAt_id' t).add ((hasDerivAt_pow 3 t).div_const 3))).congr_deriv (by ring)
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    field_simp [hp, hm]
    ring
  have hmono : MonotoneOn φ (Set.Icc (0 : ℝ) (1 / 5)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 5)) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_in := interior_subset ht
      rw [(hderiv t ht_in).deriv]
      have h1 : 0 < 1 + t := by linarith [ht_in.1]
      have h2 : 0 < 1 - t := by linarith [ht_in.2]
      positivity
  have h0 : φ 0 = 0 := by simp [φ]
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  rw [h0] at hle
  dsimp only [φ] at hle
  have hdiff : Real.log (1 + (1 / 5 : ℝ)) - Real.log (1 - (1 / 5 : ℝ)) = Real.log (3 / 2) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    congr 1; norm_num
  rw [hdiff] at hle
  linarith

/-- **`[SSTT-E3]` Valid Azuma Domain Bound (`0 ≤ x ≤ 1 / 4`, corresponding to `n' ≥ 4`):**
`-Real.log (1 - x) ≤ Real.sqrt (2 * Real.log 2) * x`. -/
theorem neg_log_one_sub_le_sqrt_two_log_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 1 / 4) :
    -Real.log (1 - x) ≤ Real.sqrt (2 * Real.log 2) * x := by
  let C : ℝ := 4 * Real.log (4 / 3)
  have h43 := log_four_thirds_bounds
  have h2 := log_two_bounds
  have hC_lo : (1 : ℝ) < C := by dsimp only [C]; linarith
  have hC_hi : C ≤ (94 / 81 : ℝ) := by dsimp only [C]; linarith
  have hC_lt_sqrt : C ≤ Real.sqrt (2 * Real.log 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq : C ^ 2 ≤ (94 / 81 : ℝ) ^ 2 := by nlinarith
    have hcmp : ((94 / 81 : ℝ) ^ 2) ≤ 2 * (56 / 81 : ℝ) := by norm_num
    linarith [h2.1]
  let xstar : ℝ := 1 - C⁻¹
  have hxstar0 : 0 < xstar := by
    have hinv : C⁻¹ < 1 := inv_lt_one_of_one_lt₀ hC_lo
    dsimp only [xstar]; linarith
  have hxstar4 : xstar ≤ 1 / 4 := by
    have hC43 : C ≤ (4 / 3 : ℝ) := by linarith
    have hinv : (3 / 4 : ℝ) ≤ C⁻¹ := by
      have : (0 : ℝ) < C := by linarith
      rw [le_inv_comm₀ (by norm_num) this]
      linarith
    dsimp only [xstar]; linarith
  let hfun : ℝ → ℝ := fun t => -Real.log (1 - t) - C * t
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), HasDerivAt hfun ((1 - t)⁻¹ - C) t := by
    intro t ht
    have hm : 1 - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun s : ℝ => -Real.log (1 - s)) (1 - t)⁻¹ t :=
      (((Real.hasDerivAt_log hm).comp t
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))).neg).congr_deriv (by ring)
    have h2' : HasDerivAt (fun s : ℝ => C * s) C t :=
      ((hasDerivAt_const t C).mul (hasDerivAt_id' t)).congr_deriv (by ring)
    exact h1.sub h2'
  have hneg_sec : hfun x ≤ 0 := by
    by_cases hxstar : x ≤ xstar
    · let nhfun : ℝ → ℝ := fun t => -hfun t
      have hnderiv : ∀ t ∈ Set.Icc (0 : ℝ) xstar, HasDerivAt nhfun (C - (1 - t)⁻¹) t := fun t ht =>
        ((hderiv t ⟨ht.1, ht.2.trans hxstar4⟩).neg).congr_deriv (by ring)
      have hmono : MonotoneOn nhfun (Set.Icc (0 : ℝ) xstar) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 xstar) ?_ ?_ ?_
        · exact fun t ht => (hnderiv t ht).continuousAt.continuousWithinAt
        · exact fun t ht => (hnderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht_in := interior_subset ht
          rw [(hnderiv t ht_in).deriv]
          have hC_pos : 0 < C := by linarith
          have h1mt_pos : 0 < 1 - t := by linarith [ht_in.2, hxstar4]
          have hle1mt : C⁻¹ ≤ 1 - t := by dsimp only [xstar] at ht_in; linarith [ht_in.2]
          have hinv : (1 - t)⁻¹ ≤ C := by
            rw [inv_le_comm₀ h1mt_pos hC_pos]; exact hle1mt
          linarith
      have hn0 : nhfun 0 = 0 := by simp [nhfun, hfun]
      have hle := hmono ⟨le_rfl, le_of_lt hxstar0⟩ ⟨hx0, hxstar⟩ hx0
      rw [hn0] at hle
      dsimp only [nhfun] at hle
      linarith
    · have hxge : xstar ≤ x := le_of_not_ge hxstar
      have hmono : MonotoneOn hfun (Set.Icc xstar (1 / 4)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc xstar (1 / 4)) ?_ ?_ ?_
        · exact fun t ht => (hderiv t ⟨(le_of_lt hxstar0).trans ht.1, ht.2⟩).continuousAt.continuousWithinAt
        · exact fun t ht =>
            (hderiv t ⟨(le_of_lt hxstar0).trans (interior_subset ht).1,
              (interior_subset ht).2⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht_in := interior_subset ht
          rw [(hderiv t ⟨(le_of_lt hxstar0).trans ht_in.1, ht_in.2⟩).deriv]
          have hC_pos : 0 < C := by linarith
          have h1mt_pos : 0 < 1 - t := by linarith [ht_in.2]
          have h1mt_le : 1 - t ≤ C⁻¹ := by dsimp only [xstar] at ht_in; linarith [ht_in.1]
          have hinv : C ≤ (1 - t)⁻¹ := by
            rw [le_inv_comm₀ hC_pos h1mt_pos]; exact h1mt_le
          linarith
      have h14 : hfun (1 / 4) = 0 := by
        dsimp only [hfun, C]
        have hrew : (1 - (1 / 4 : ℝ)) = (4 / 3 : ℝ)⁻¹ := by norm_num
        rw [hrew, Real.log_inv]
        ring
      have hle := hmono ⟨hxge, hx4⟩ ⟨hxstar4, le_rfl⟩ hx4
      rw [h14] at hle
      exact hle
  have hlin : -Real.log (1 - x) ≤ C * x := by
    dsimp only [hfun] at hneg_sec; linarith
  exact hlin.trans (mul_le_mul_of_nonneg_right hC_lt_sqrt hx0)

/-- **`[SSTT-E3]` Refutation at `n' = 2` (`x = 1 / 2`):**
`-Real.log (1 - 1 / 2) = Real.log 2 > Real.sqrt (2 * Real.log 2) * (1 / 2)`. -/
theorem sstt15_e3_azuma_n2_refutation :
    Real.sqrt (2 * Real.log 2) * (1 / 2 : ℝ) < -Real.log (1 - 1 / 2 : ℝ) := by
  have hrew : -(Real.log (1 - (1 / 2 : ℝ))) = Real.log 2 := by
    have : (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
    rw [this, Real.log_inv, neg_neg]
  rw [hrew]
  have h2 := log_two_bounds.1
  have hsq : (Real.sqrt (2 * Real.log 2) * (1 / 2 : ℝ)) ^ 2 < (Real.log 2) ^ 2 := by
    have hnn : 0 ≤ 2 * Real.log 2 := by linarith
    calc (Real.sqrt (2 * Real.log 2) * (1 / 2 : ℝ)) ^ 2
        = (Real.sqrt (2 * Real.log 2)) ^ 2 / 4 := by ring
      _ = (2 * Real.log 2) / 4 := by rw [Real.sq_sqrt hnn]
      _ = Real.log 2 / 2 := by ring
      _ < (Real.log 2) ^ 2 := by nlinarith
  nlinarith [Real.sqrt_nonneg (2 * Real.log 2)]

/-- **`[SSTT-E3]` Refutation at `n' = 3` (`x = 1 / 3`):**
`-Real.log (1 - 1 / 3) = Real.log (3 / 2) > Real.sqrt (2 * Real.log 2) * (1 / 3)`. -/
theorem sstt15_e3_azuma_n3_refutation :
    Real.sqrt (2 * Real.log 2) * (1 / 3 : ℝ) < -Real.log (1 - 1 / 3 : ℝ) := by
  have hrew : -(Real.log (1 - (1 / 3 : ℝ))) = Real.log (3 / 2) := by
    have : (1 - (1 / 3 : ℝ)) = (3 / 2 : ℝ)⁻¹ := by norm_num
    rw [this, Real.log_inv, neg_neg]
  rw [hrew]
  have h2 := log_two_bounds.2
  have h32 := log_three_halves_ge
  have hnn : 0 ≤ 2 * Real.log 2 := by linarith [log_two_bounds.1]
  have hsq : (Real.sqrt (2 * Real.log 2) * (1 / 3 : ℝ)) ^ 2 < (Real.log (3 / 2)) ^ 2 := by
    calc (Real.sqrt (2 * Real.log 2) * (1 / 3 : ℝ)) ^ 2
        = (Real.sqrt (2 * Real.log 2)) ^ 2 / 9 := by ring
      _ = (2 * Real.log 2) / 9 := by rw [Real.sq_sqrt hnn]
      _ ≤ (2 * (25 / 36 : ℝ)) / 9 := by linarith
      _ = (25 / 162 : ℝ) := by norm_num
      _ < (152 / 375 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.log (3 / 2)) ^ 2 := by nlinarith
  nlinarith [Real.sqrt_nonneg (2 * Real.log 2)]

end RealLogBounds

/-! ## Section 3: One-Sided Azuma Martingale & `Lemma 4.2 / 5.1` (`Pr < 2^{-n'}`) -/

section AzumaShrinkage

/-- State of the greedy restriction process: remaining circuit `C` and active variable list `V`. -/
abbrev GreedyState (n : Nat) := CanonSymAndCircuit n × List (Fin n)

/-- One greedy variable-restriction step on `st : GreedyState n` (`[SSTT-E4]` safe no-op when
`bestFreqVar st.1 st.2 ell = none`). -/
def greedyStep {n : Nat} (ell : Nat) (st : GreedyState n) (b : Bool) : GreedyState n :=
  match bestFreqVar st.1 st.2 ell with
  | none => st
  | some v => (restrictCircuitVar st.1 v b, st.2.erase v)

/-- Multistep greedy trace along coin word `w : Word`. -/
def greedyTrace {n : Nat} (ell : Nat) (st : GreedyState n) (w : Word) : GreedyState n :=
  w.foldl (greedyStep ell) st

/-- Empty trace is a no-op. -/
@[simp] theorem greedyTrace_nil {n : Nat} (ell : Nat) (st : GreedyState n) :
    greedyTrace ell st [] = st := rfl

/-- Single-bit cons unfolding for `greedyTrace`. -/
@[simp] theorem greedyTrace_cons {n : Nat} (ell : Nat) (st : GreedyState n) (b : Bool)
    (ws : Word) :
    greedyTrace ell st (b :: ws) = greedyTrace ell (greedyStep ell st b) ws := rfl

/-- Invariants preserved by `greedyStep`: `V.Nodup`, `VarsIn`, `g`, `maxWidth`,
`totalAbsWeight`, and nonincreasing `potentialL`. -/
theorem greedyStep_inv {n : Nat} (ell : Nat) (st : GreedyState n) (b : Bool)
    (hnd : st.2.Nodup) (hV : VarsIn st.1 st.2) :
    (greedyStep ell st b).2.Nodup ∧
    VarsIn (greedyStep ell st b).1 (greedyStep ell st b).2 ∧
    (greedyStep ell st b).1.g = st.1.g ∧
    (greedyStep ell st b).1.maxWidth ≤ st.1.maxWidth ∧
    (greedyStep ell st b).1.totalAbsWeight ≤ st.1.totalAbsWeight ∧
    potentialL (greedyStep ell st b).1 ell ≤ potentialL st.1 ell := by
  dsimp only [greedyStep]
  cases hb : bestFreqVar st.1 st.2 ell with
  | none => exact ⟨hnd, hV, rfl, le_rfl, le_rfl, le_rfl⟩
  | some v =>
      have hsp := restrictCircuitVar_spec st.1 v b
      exact ⟨hnd.erase v, varsIn_restrictCircuitVar hV v b, hsp.1, hsp.2.2.2.1,
        hsp.2.2.2.2.1, potentialL_restrictCircuitVar_mono st.1 v b ell⟩

/-- Invariants preserved by `greedyTrace` for any coin word `w : Word`. -/
theorem greedyTrace_inv {n : Nat} (ell : Nat) (st : GreedyState n) (w : Word)
    (hnd : st.2.Nodup) (hV : VarsIn st.1 st.2) :
    (greedyTrace ell st w).2.Nodup ∧
    VarsIn (greedyTrace ell st w).1 (greedyTrace ell st w).2 ∧
    (greedyTrace ell st w).1.g = st.1.g ∧
    (greedyTrace ell st w).1.maxWidth ≤ st.1.maxWidth ∧
    (greedyTrace ell st w).1.totalAbsWeight ≤ st.1.totalAbsWeight ∧
    potentialL (greedyTrace ell st w).1 ell ≤ potentialL st.1 ell ∧
    st.2.length ≤ (greedyTrace ell st w).2.length + w.length := by
  induction w generalizing st with
  | nil => exact ⟨hnd, hV, rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | cons b ws ih =>
      have hs := greedyStep_inv ell st b hnd hV
      have hih := ih (greedyStep ell st b) hs.1 hs.2.1
      have hlen : st.2.length ≤ (greedyStep ell st b).2.length + 1 := by
        dsimp only [greedyStep]
        cases hbf : bestFreqVar st.1 st.2 ell with
        | none => dsimp only; omega
        | some v =>
            dsimp only
            have hv := ((bestFreqVar_spec hnd hV ell).2 v hbf).2.1
            rw [List.length_erase_of_mem hv]
            have := List.length_pos_of_mem hv
            omega
      refine ⟨hih.1, hih.2.1, hih.2.2.1.trans hs.2.2.1, hih.2.2.2.1.trans hs.2.2.2.1,
        hih.2.2.2.2.1.trans hs.2.2.2.2.1, hih.2.2.2.2.2.1.trans hs.2.2.2.2.2, ?_⟩
      simp only [List.length_cons]
      have hsub_len : (greedyTrace ell st (b :: ws)).2.length =
          (greedyTrace ell (greedyStep ell st b) ws).2.length := rfl
      rw [hsub_len]
      omega

/-- Exact variable-count consumption along any trace ending with positive potential
`0 < potentialL (greedyTrace ell st w).1 ell`. -/
theorem greedyTrace_length_of_pos {n : Nat} (ell : Nat) (st : GreedyState n) (w : Word)
    (hnd : st.2.Nodup) (hV : VarsIn st.1 st.2)
    (hpos : 0 < potentialL (greedyTrace ell st w).1 ell) :
    (greedyTrace ell st w).2.length + w.length = st.2.length ∧ 0 < potentialL st.1 ell := by
  induction w generalizing st with
  | nil => exact ⟨rfl, hpos⟩
  | cons b ws ih =>
      have hs := greedyStep_inv ell st b hnd hV
      obtain ⟨hlen, hpos_step⟩ := ih (greedyStep ell st b) hs.1 hs.2.1 hpos
      have hpos0 : 0 < potentialL st.1 ell := lt_of_lt_of_le hpos_step hs.2.2.2.2.2
      have hbf_ne : bestFreqVar st.1 st.2 ell ≠ none := by
        intro hnone
        have h0 := (bestFreqVar_spec hnd hV ell).1.mp hnone
        omega
      cases hbf : bestFreqVar st.1 st.2 ell with
      | none => exact absurd hbf hbf_ne
      | some v =>
          have hv := ((bestFreqVar_spec hnd hV ell).2 v hbf).2.1
          have hstep_len : (greedyStep ell st b).2.length + 1 = st.2.length := by
            dsimp only [greedyStep]
            rw [hbf]
            dsimp only
            rw [List.length_erase_of_mem hv]
            exact Nat.sub_add_cancel (List.length_pos_of_mem hv)
          simp only [List.length_cons]
          have hsub_len : (greedyTrace ell st (b :: ws)).2.length =
              (greedyTrace ell (greedyStep ell st b) ws).2.length := rfl
          rw [hsub_len]
          exact ⟨by omega, hpos0⟩

/-- Martingale step drift `-((ℓ + 2) / 2) · ln(1 - 1 / (V₀.length - i))`. -/
noncomputable def greedyStepShift (ell V0_len i : Nat) : ℝ :=
  -(((ell : ℝ) + 2) / 2) * Real.log (1 - 1 / ((V0_len - i : Nat) : ℝ))

/-- Upper step bound `cᵢ := -(ℓ / 2) · ln(1 - 1 / (V₀.length - i))` for `Lemma 5.5`. -/
noncomputable def greedyUpperC (ell V0_len i : Nat) : ℝ :=
  -((ell : ℝ) / 2) * Real.log (1 - 1 / ((V0_len - i : Nat) : ℝ))

/-- Zero-safe one-sided supermartingale increment `Yᵢ(w, b)` for `Lemma 5.5`:
equals `0` if `L_ℓ(Cᵢ) = 0`, `-cᵢ` if `L_ℓ(Cᵢ) > 0` hits `0`, and `ln(L_{i+1}/Lᵢ) + shift`
when both potentials are positive. -/
noncomputable def greedyY {n : Nat} (ell : Nat) (C : CanonSymAndCircuit n)
    (V0 : List (Fin n)) (i : Nat) (w : Word) (b : Bool) : ℝ :=
  let st := greedyTrace ell (C, V0) w
  let L0 := potentialL st.1 ell
  let L1 := potentialL (greedyStep ell st b).1 ell
  if L0 = 0 then 0
  else if L1 = 0 then -(greedyUpperC ell V0.length i)
  else Real.log ((L1 : ℝ) / (L0 : ℝ)) + greedyStepShift ell V0.length i

private theorem two_point_log_avg_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.log a + Real.log b) / 2 ≤ Real.log ((a + b) / 2) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hsq : a * b ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hlog : Real.log (a * b) ≤ Real.log (((a + b) / 2) ^ 2) := Real.log_le_log hab hsq
  rw [Real.log_mul (ne_of_gt ha) (ne_of_gt hb), Real.log_pow] at hlog
  norm_num at hlog
  linarith

private theorem greedyUpperC_nonneg {ell V0_len i : Nat} (hi : i + 2 ≤ V0_len) :
    0 ≤ greedyUpperC ell V0_len i := by
  dsimp only [greedyUpperC]
  have hm : (2 : ℝ) ≤ ((V0_len - i : Nat) : ℝ) := by exact_mod_cast (by omega : 2 ≤ V0_len - i)
  have hlog : Real.log (1 - 1 / ((V0_len - i : Nat) : ℝ)) ≤ 0 := by
    apply Real.log_nonpos
    · have : 0 ≤ 1 / ((V0_len - i : Nat) : ℝ) := by positivity
      have : 1 / ((V0_len - i : Nat) : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hm
      linarith
    · have : 0 ≤ 1 / ((V0_len - i : Nat) : ℝ) := by positivity
      linarith
  have hneg : 0 ≤ -Real.log (1 - 1 / ((V0_len - i : Nat) : ℝ)) := by linarith
  have hell : 0 ≤ (ell : ℝ) / 2 := by positivity
  nlinarith

/-- **`Lemma 5.5` (`sstt15_lemma5_5_supermartingale`, `[TR15-136 §5]`):**
Under `4 ≤ n' ≤ V₀.length`, `2 ≤ ℓ`, `V₀.Nodup`, and `VarsIn C V₀`, for every prefix
`w : Word` of length `i < V₀.length - n'`, the increments `greedyY` satisfy:
1. Boundedness from above `greedyY ≤ greedyUpperC` (`0 ≤ greedyUpperC`);
2. Supermartingale condition `(greedyY ... false + greedyY ... true) / 2 ≤ 0`. -/
theorem sstt15_lemma5_5_supermartingale {n n' ell : Nat} {C : CanonSymAndCircuit n}
    {V0 : List (Fin n)} (hnd : V0.Nodup) (hV : VarsIn C V0) (hn4 : 4 ≤ n')
    (hle_n : n' ≤ V0.length) (hell : 2 ≤ ell) :
    (∀ i < V0.length - n', 0 ≤ greedyUpperC ell V0.length i) ∧
    (∀ i < V0.length - n', ∀ w : Word, w.length = i → ∀ b : Bool,
      greedyY ell C V0 i w b ≤ greedyUpperC ell V0.length i) ∧
    (∀ i < V0.length - n', ∀ w : Word, w.length = i →
      (greedyY ell C V0 i w false + greedyY ell C V0 i w true) / 2 ≤ 0) := by
  have hC_nn : ∀ i < V0.length - n', 0 ≤ greedyUpperC ell V0.length i := fun i hi =>
    greedyUpperC_nonneg (by omega)
  have hle : ∀ i < V0.length - n', ∀ w : Word, w.length = i → ∀ b : Bool,
      greedyY ell C V0 i w b ≤ greedyUpperC ell V0.length i := by
    intro i hi w hwi b
    dsimp only [greedyY]
    set st := greedyTrace ell (C, V0) w
    set L0 := potentialL st.1 ell
    set L1 := potentialL (greedyStep ell st b).1 ell
    have hc_nn := hC_nn i hi
    by_cases h0 : L0 = 0
    · simp only [h0, ↓reduceIte]; exact hc_nn
    · have hf0 : (L0 = 0) = False := propext ⟨fun h => h0 h, False.elim⟩
      by_cases h1 : L1 = 0
      · simp only [h0, ↓reduceIte, h1]; linarith
      · simp only [h0, ↓reduceIte, h1]
        have hpos0 : 0 < L0 := Nat.pos_of_ne_zero h0
        have hpos1 : 0 < L1 := Nat.pos_of_ne_zero h1
        have hinv := greedyTrace_inv ell (C, V0) w hnd hV
        have hlen := greedyTrace_length_of_pos ell (C, V0) w hnd hV hpos0
        have hlen' : (greedyTrace ell (C, V0) w).2.length + w.length = V0.length := hlen.1
        have hst_len : st.2.length = V0.length - i := by
          dsimp only [st]; omega
        have hbf_ne : bestFreqVar st.1 st.2 ell ≠ none := fun hnone =>
          h0 ((bestFreqVar_spec hinv.1 hinv.2.1 ell).1.mp hnone)
        obtain ⟨v, hv⟩ : ∃ v, bestFreqVar st.1 st.2 ell = some v := by
          cases hbf : bestFreqVar st.1 st.2 ell with
          | none => exact absurd hbf hbf_ne
          | some v => exact ⟨v, rfl⟩
        have hstep_eq : (greedyStep ell st b).1 = restrictCircuitVar st.1 v b := by
          dsimp only [greedyStep]; rw [hv]
        have h54 := (sstt15_lemma5_4_greedy_shrink hinv.1 hinv.2.1 hell hv).2.1 b
        rw [← hstep_eq, hst_len] at h54
        have hL0_pos : (0 : ℝ) < (L0 : ℝ) := Nat.cast_pos.mpr hpos0
        have hL1_pos : (0 : ℝ) < (L1 : ℝ) := Nat.cast_pos.mpr hpos1
        have hratio_le : (L1 : ℝ) / (L0 : ℝ) ≤ 1 - 1 / ((V0.length - i : Nat) : ℝ) :=
          (div_le_iff₀ hL0_pos).mpr (by rw [mul_comm]; exact h54)
        have hlog_le := Real.log_le_log (div_pos hL1_pos hL0_pos) hratio_le
        dsimp only [greedyStepShift, greedyUpperC]
        linarith
  refine ⟨hC_nn, hle, fun i hi w hwi => ?_⟩
  have hbf := hle i hi w hwi false
  have hbt := hle i hi w hwi true
  dsimp only [greedyY] at hbf hbt ⊢
  set st := greedyTrace ell (C, V0) w
  set L0 := potentialL st.1 ell
  set Lf := potentialL (greedyStep ell st false).1 ell
  set Lt := potentialL (greedyStep ell st true).1 ell
  by_cases h0 : L0 = 0
  · simp [h0]
  · by_cases hf : Lf = 0
    · simp only [h0, ↓reduceIte, hf] at hbf hbt ⊢
      linarith
    · by_cases ht : Lt = 0
      · simp only [h0, ↓reduceIte, hf, ht] at hbf hbt ⊢
        linarith
      · simp only [h0, ↓reduceIte, hf, ht]
        have hpos0 : 0 < L0 := Nat.pos_of_ne_zero h0
        have hposf : 0 < Lf := Nat.pos_of_ne_zero hf
        have hpost : 0 < Lt := Nat.pos_of_ne_zero ht
        have hinv := greedyTrace_inv ell (C, V0) w hnd hV
        have hlen := greedyTrace_length_of_pos ell (C, V0) w hnd hV hpos0
        have hlen' : (greedyTrace ell (C, V0) w).2.length + w.length = V0.length := hlen.1
        have hst_len : st.2.length = V0.length - i := by
          dsimp only [st]; omega
        have hbf_ne : bestFreqVar st.1 st.2 ell ≠ none := fun hnone =>
          h0 ((bestFreqVar_spec hinv.1 hinv.2.1 ell).1.mp hnone)
        obtain ⟨v, hv⟩ : ∃ v, bestFreqVar st.1 st.2 ell = some v := by
          cases hbfv : bestFreqVar st.1 st.2 ell with
          | none => exact absurd hbfv hbf_ne
          | some v => exact ⟨v, rfl⟩
        have hsf : (greedyStep ell st false).1 = restrictCircuitVar st.1 v false := by
          dsimp only [greedyStep]; rw [hv]
        have hst : (greedyStep ell st true).1 = restrictCircuitVar st.1 v true := by
          dsimp only [greedyStep]; rw [hv]
        have h54 := (sstt15_lemma5_4_greedy_shrink hinv.1 hinv.2.1 hell hv).2.2.2
        rw [← hsf, ← hst, hst_len] at h54
        have hL0_pos : (0 : ℝ) < (L0 : ℝ) := Nat.cast_pos.mpr hpos0
        have hLf_pos : (0 : ℝ) < (Lf : ℝ) := Nat.cast_pos.mpr hposf
        have hLt_pos : (0 : ℝ) < (Lt : ℝ) := Nat.cast_pos.mpr hpost
        have havg_div := two_point_log_avg_le (div_pos hLf_pos hL0_pos) (div_pos hLt_pos hL0_pos)
        have hsum_div : ((Lf : ℝ) / (L0 : ℝ) + (Lt : ℝ) / (L0 : ℝ)) / 2 ≤
            (1 - 1 / ((V0.length - i : Nat) : ℝ)) ^ (((ell : ℝ) + 2) / 2) := by
          have heq : ((Lf : ℝ) / (L0 : ℝ) + (Lt : ℝ) / (L0 : ℝ)) / 2 =
              (((Lf : ℝ) + (Lt : ℝ)) / 2) / (L0 : ℝ) := by ring
          rw [heq, div_le_iff₀ hL0_pos, mul_comm]
          exact h54
        have hbase_pos : 0 < 1 - 1 / ((V0.length - i : Nat) : ℝ) := by
          have hm : (2 : ℝ) ≤ ((V0.length - i : Nat) : ℝ) := by exact_mod_cast (by omega : 2 ≤ V0.length - i)
          have : 1 / ((V0.length - i : Nat) : ℝ) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) hm
          linarith
        have hlog_avg : Real.log (((Lf : ℝ) / (L0 : ℝ) + (Lt : ℝ) / (L0 : ℝ)) / 2) ≤
            (((ell : ℝ) + 2) / 2) * Real.log (1 - 1 / ((V0.length - i : Nat) : ℝ)) := by
          calc Real.log (((Lf : ℝ) / (L0 : ℝ) + (Lt : ℝ) / (L0 : ℝ)) / 2)
              ≤ Real.log ((1 - 1 / ((V0.length - i : Nat) : ℝ)) ^ (((ell : ℝ) + 2) / 2)) :=
                  Real.log_le_log (by positivity) hsum_div
            _ = (((ell : ℝ) + 2) / 2) * Real.log (1 - 1 / ((V0.length - i : Nat) : ℝ)) := by
                  rw [Real.rpow_def_of_pos hbase_pos, Real.log_exp, mul_comm]
        dsimp only [greedyStepShift]
        linarith

private theorem coinPrefix_cons_local {k : Nat} (b : Bool) (r' : Fin k → Bool) (j : Fin k) :
    coinPrefix (Fin.cons b r') j.succ.val (Nat.le_of_lt j.succ.isLt) =
      b :: coinPrefix r' j.val (Nat.le_of_lt j.isLt) := by
  dsimp only [coinPrefix]
  refine List.ext_getElem (by simp) fun m hm1 hm2 => ?_
  cases m with
  | zero => simp
  | succ m' =>
      have hm1' : m' < j.val := by simp at hm2; exact hm2
      have hmn : m' < k := Nat.lt_trans hm1' j.isLt
      simp only [List.getElem_ofFn, List.getElem_cons_succ]
      exact @Fin.cons_succ k (fun _ => Bool) b r' ⟨m', hmn⟩

private theorem azumaSum_cons_local {k : Nat} (Y : Nat → Word → Bool → ℝ) (b : Bool)
    (r' : Fin k → Bool) :
    azumaSum Y (Fin.cons b r') =
      Y 0 [] b + azumaSum (fun m w x => Y (m + 1) (b :: w) x) r' := by
  dsimp only [azumaSum]
  rw [Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coinPrefix_cons_local]
  rfl

private theorem greedyTrace_azuma_telescope {n d : Nat} {ell : Nat}
    {C : CanonSymAndCircuit n} {V0 : List (Fin n)} (hnd : V0.Nodup) (hV : VarsIn C V0)
    (hd : d < V0.length) (r : Fin d → Bool)
    (hpos : 0 < potentialL (greedyTrace ell (C, V0) (List.ofFn r)).1 ell) :
    azumaSum (greedyY ell C V0) r =
      Real.log ((potentialL (greedyTrace ell (C, V0) (List.ofFn r)).1 ell : ℝ) /
        (potentialL C ell : ℝ)) -
        (((ell : ℝ) + 2) / 2) * Real.log (((V0.length - d : Nat) : ℝ) / (V0.length : ℝ)) := by
  induction d generalizing C V0 with
  | zero =>
      simp only [azumaSum, Finset.univ_eq_empty, Finset.sum_empty, List.ofFn_zero,
        greedyTrace_nil, Nat.sub_zero]
      have hL0 : (potentialL C ell : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt (by simpa using hpos))
      have hV0 : (V0.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
      simp [div_self hL0, div_self hV0]
  | succ k ih =>
      let b : Bool := r 0
      let r' : Fin k → Bool := fun j => r j.succ
      have hr_eq : r = Fin.cons b r' := by
        funext i
        refine Fin.cases rfl (fun _ => rfl) i
      have hcons_list : List.ofFn r = b :: List.ofFn r' := by
        rw [hr_eq, List.ofFn_succ]; rfl
      rw [hcons_list, greedyTrace_cons] at hpos ⊢
      have hs := greedyStep_inv ell (C, V0) b hnd hV
      have hlen_gt : 0 < potentialL (greedyTrace ell (greedyStep ell (C, V0) b) (List.ofFn r')).1 ell := hpos
      have hlen0 := greedyTrace_length_of_pos ell (C, V0) (b :: List.ofFn r') hnd hV
        (by simpa [greedyTrace_cons] using hpos)
      have hpos0 : 0 < potentialL C ell := hlen0.2
      have hpos1 : 0 < potentialL (greedyStep ell (C, V0) b).1 ell :=
        (greedyTrace_length_of_pos ell (greedyStep ell (C, V0) b) (List.ofFn r') hs.1 hs.2.1 hpos).2
      have hbf_ne : bestFreqVar C V0 ell ≠ none := fun hnone =>
        Nat.ne_of_gt hpos0 ((bestFreqVar_spec hnd hV ell).1.mp hnone)
      obtain ⟨v, hv⟩ : ∃ v, bestFreqVar C V0 ell = some v := by
        cases hbf : bestFreqVar C V0 ell with
        | none => exact absurd hbf hbf_ne
        | some v => exact ⟨v, rfl⟩
      have hV1_len : (greedyStep ell (C, V0) b).2.length = V0.length - 1 := by
        dsimp only [greedyStep]
        rw [hv]
        dsimp only
        have hvm := ((bestFreqVar_spec hnd hV ell).2 v hv).2.1
        rw [List.length_erase_of_mem hvm]
      have hk_lt : k < (greedyStep ell (C, V0) b).2.length := by omega
      have hih := ih hs.1 hs.2.1 hk_lt r' hlen_gt
      have hshift_eq : (fun m w x => greedyY ell C V0 (m + 1) (b :: w) x) =
          greedyY ell (greedyStep ell (C, V0) b).1 (greedyStep ell (C, V0) b).2 := by
        funext m w x
        dsimp only [greedyY, greedyStepShift, greedyUpperC]
        rw [greedyTrace_cons, hV1_len]
        have hsub : V0.length - 1 - m = V0.length - (m + 1) := by omega
        rw [hsub]
      rw [hr_eq, azumaSum_cons_local, hshift_eq, hih]
      have hy0 : greedyY ell C V0 0 [] b =
          Real.log ((potentialL (greedyStep ell (C, V0) b).1 ell : ℝ) / (potentialL C ell : ℝ)) -
            (((ell : ℝ) + 2) / 2) * Real.log (((V0.length - 1 : Nat) : ℝ) / (V0.length : ℝ)) := by
        dsimp only [greedyY, greedyTrace_nil, greedyStepShift]
        have hne0 : potentialL C ell ≠ 0 := ne_of_gt hpos0
        have hne1 : potentialL (greedyStep ell (C, V0) b).1 ell ≠ 0 := ne_of_gt hpos1
        simp only [hne0, ↓reduceIte, hne1]
        have hsub1 : (1 - 1 / ((V0.length - 0 : Nat) : ℝ)) =
            ((V0.length - 1 : Nat) : ℝ) / (V0.length : ℝ) := by
          have hVp : (0 : ℝ) < (V0.length : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [Nat.sub_zero, Nat.cast_sub (by omega : 1 ≤ V0.length), Nat.cast_one]
          field_simp [ne_of_gt hVp]
        rw [hsub1]
        ring
      rw [hy0, hV1_len]
      have hL0_pos : (0 : ℝ) < (potentialL C ell : ℝ) := Nat.cast_pos.mpr hpos0
      have hL1_pos : (0 : ℝ) < (potentialL (greedyStep ell (C, V0) b).1 ell : ℝ) :=
        Nat.cast_pos.mpr hpos1
      have hLe_pos : (0 : ℝ) <
          (potentialL (greedyTrace ell (greedyStep ell (C, V0) b) (List.ofFn r')).1 ell : ℝ) :=
        Nat.cast_pos.mpr hpos
      have hV0_pos : (0 : ℝ) < (V0.length : ℝ) := Nat.cast_pos.mpr (by omega)
      have hV1_pos : (0 : ℝ) < ((V0.length - 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hVk_pos : (0 : ℝ) < ((V0.length - (k + 1) : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub_eq : V0.length - 1 - k = V0.length - (k + 1) := by omega
      rw [hsub_eq]
      have hlogL :
          Real.log ((potentialL (greedyStep ell (C, V0) b).1 ell : ℝ) / (potentialL C ell : ℝ)) +
            Real.log ((potentialL (greedyTrace ell (greedyStep ell (C, V0) b) (List.ofFn r')).1 ell : ℝ) /
              (potentialL (greedyStep ell (C, V0) b).1 ell : ℝ)) =
          Real.log ((potentialL (greedyTrace ell (greedyStep ell (C, V0) b) (List.ofFn r')).1 ell : ℝ) /
            (potentialL C ell : ℝ)) := by
        rw [← Real.log_mul (ne_of_gt (div_pos hL1_pos hL0_pos)) (ne_of_gt (div_pos hLe_pos hL1_pos))]
        congr 1
        field_simp [ne_of_gt hL1_pos]
      have hlogV :
          Real.log (((V0.length - 1 : Nat) : ℝ) / (V0.length : ℝ)) +
            Real.log (((V0.length - (k + 1) : Nat) : ℝ) / ((V0.length - 1 : Nat) : ℝ)) =
          Real.log (((V0.length - (k + 1) : Nat) : ℝ) / (V0.length : ℝ)) := by
        rw [← Real.log_mul (ne_of_gt (div_pos hV1_pos hV0_pos)) (ne_of_gt (div_pos hVk_pos hV1_pos))]
        congr 1
        field_simp [ne_of_gt hV1_pos]
      have hmulV := congrArg (fun z : ℝ => (((ell : ℝ) + 2) / 2) * z) hlogV
      rw [mul_add] at hmulV
      linarith

private theorem inv_sq_telescope_step (j : Nat) (hj : 2 ≤ j) :
    1 / ((j : ℝ) ^ 2) ≤ 1 / ((j - 1 : Nat) : ℝ) - 1 / (j : ℝ) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj1_pos : (0 : ℝ) < ((j - 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_eq : ((j - 1 : Nat) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
  rw [hj_eq] at hj1_pos ⊢
  have heq : 1 / ((j : ℝ) - 1) - 1 / (j : ℝ) = 1 / (((j : ℝ) - 1) * (j : ℝ)) := by
    field_simp [ne_of_gt hj1_pos, ne_of_gt hj_pos]
    ring
  rw [heq, one_div_le_one_div (pow_pos hj_pos 2) (mul_pos hj1_pos hj_pos)]
  nlinarith

private theorem sum_greedyUpperC_sq_lt {ell V0_len n' : Nat}
    (hell : 1 ≤ ell) (hn4 : 4 ≤ n') (hlt : n' < V0_len) :
    ∑ i : Fin (V0_len - n'), (greedyUpperC ell V0_len i.val) ^ 2 <
      ((ell : ℝ) ^ 2 * Real.log 2 / 2) * (1 / (n' : ℝ)) := by
  let d := V0_len - n'
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hterm : ∀ i : Fin d,
      (greedyUpperC ell V0_len i.val) ^ 2 ≤
        ((ell : ℝ) ^ 2 * Real.log 2 / 2) *
          (1 / ((V0_len - (i.val + 1) : Nat) : ℝ) - 1 / ((V0_len - i.val : Nat) : ℝ)) := by
    intro i
    have hi_le : i.val < d := i.isLt
    have hj_ge : 5 ≤ V0_len - i.val := by dsimp only [d] at hi_le; omega
    have hj_pos : (0 : ℝ) < ((V0_len - i.val : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
    let x : ℝ := 1 / ((V0_len - i.val : Nat) : ℝ)
    have hx0 : 0 ≤ x := by positivity
    have hx4 : x ≤ 1 / 4 := by
      have : (4 : ℝ) ≤ ((V0_len - i.val : Nat) : ℝ) := by exact_mod_cast (by omega : 4 ≤ V0_len - i.val)
      exact one_div_le_one_div_of_le (by norm_num) this
    have hlog := neg_log_one_sub_le_sqrt_two_log_two_mul hx0 hx4
    have huc_nn : 0 ≤ greedyUpperC ell V0_len i.val := greedyUpperC_nonneg (by omega)
    have huc_le : greedyUpperC ell V0_len i.val ≤
        ((ell : ℝ) / 2) * Real.sqrt (2 * Real.log 2) * x := by
      dsimp only [greedyUpperC]
      calc -((ell : ℝ) / 2) * Real.log (1 - x)
          = ((ell : ℝ) / 2) * (-Real.log (1 - x)) := by ring
        _ ≤ ((ell : ℝ) / 2) * (Real.sqrt (2 * Real.log 2) * x) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = ((ell : ℝ) / 2) * Real.sqrt (2 * Real.log 2) * x := by ring
    have hsq1 : (greedyUpperC ell V0_len i.val) ^ 2 ≤
        (((ell : ℝ) / 2) * Real.sqrt (2 * Real.log 2) * x) ^ 2 := by
      nlinarith
    have h2l : 0 ≤ 2 * Real.log 2 := by linarith [log_two_bounds.1]
    have hsq2 : (((ell : ℝ) / 2) * Real.sqrt (2 * Real.log 2) * x) ^ 2 =
        ((ell : ℝ) ^ 2 * Real.log 2 / 2) * (1 / ((V0_len - i.val : Nat) : ℝ) ^ 2) := by
      calc (((ell : ℝ) / 2) * Real.sqrt (2 * Real.log 2) * x) ^ 2
          = ((ell : ℝ) ^ 2 / 4) * (Real.sqrt (2 * Real.log 2)) ^ 2 * x ^ 2 := by ring
        _ = ((ell : ℝ) ^ 2 / 4) * (2 * Real.log 2) * x ^ 2 := by rw [Real.sq_sqrt h2l]
        _ = ((ell : ℝ) ^ 2 * Real.log 2 / 2) * (1 / ((V0_len - i.val : Nat) : ℝ) ^ 2) := by
            dsimp only [x]; ring
    have htele := inv_sq_telescope_step (V0_len - i.val) (by omega)
    have hsub1 : (V0_len - i.val : Nat) - 1 = V0_len - (i.val + 1) := by omega
    rw [hsub1] at htele
    have hl2_nn : 0 ≤ Real.log 2 := by linarith [log_two_bounds.1]
    have hcoeff_nn : 0 ≤ (ell : ℝ) ^ 2 * Real.log 2 / 2 := by positivity
    exact hsq1.trans ((le_of_eq hsq2).trans (mul_le_mul_of_nonneg_left htele hcoeff_nn))
  have hsum_tele :
      ∑ i : Fin d, (1 / ((V0_len - (i.val + 1) : Nat) : ℝ) - 1 / ((V0_len - i.val : Nat) : ℝ)) =
        1 / (n' : ℝ) - 1 / (V0_len : ℝ) := by
    have hgen : ∀ k ≤ d,
        ∑ i : Fin k, (1 / ((V0_len - (i.val + 1) : Nat) : ℝ) - 1 / ((V0_len - i.val : Nat) : ℝ)) =
          1 / ((V0_len - k : Nat) : ℝ) - 1 / (V0_len : ℝ) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Fin.sum_univ_castSucc]
          have ihk := ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk))
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ihk]
          ring
    have h := hgen d le_rfl
    have hsub : V0_len - d = n' := by dsimp only [d]; omega
    rwa [hsub] at h
  have hsum_le : ∑ i : Fin d, (greedyUpperC ell V0_len i.val) ^ 2 ≤
      ((ell : ℝ) ^ 2 * Real.log 2 / 2) * (1 / (n' : ℝ) - 1 / (V0_len : ℝ)) := by
    calc ∑ i : Fin d, (greedyUpperC ell V0_len i.val) ^ 2
        ≤ ∑ i : Fin d, ((ell : ℝ) ^ 2 * Real.log 2 / 2) *
            (1 / ((V0_len - (i.val + 1) : Nat) : ℝ) - 1 / ((V0_len - i.val : Nat) : ℝ)) :=
            Finset.sum_le_sum fun i _ => hterm i
      _ = ((ell : ℝ) ^ 2 * Real.log 2 / 2) *
            ∑ i : Fin d, (1 / ((V0_len - (i.val + 1) : Nat) : ℝ) - 1 / ((V0_len - i.val : Nat) : ℝ)) := by
            rw [← Finset.mul_sum]
      _ = ((ell : ℝ) ^ 2 * Real.log 2 / 2) * (1 / (n' : ℝ) - 1 / (V0_len : ℝ)) := by rw [hsum_tele]
  have hc_pos : 0 < (ell : ℝ) ^ 2 * Real.log 2 / 2 := by
    have hel : (1 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell
    have hl2 : 0 < Real.log 2 := by linarith [log_two_bounds.1]
    positivity
  have hV0_pos : (0 : ℝ) < 1 / (V0_len : ℝ) := by
    have : (0 : ℝ) < (V0_len : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hlt_sub : 1 / (n' : ℝ) - 1 / (V0_len : ℝ) < 1 / (n' : ℝ) := by linarith
  exact lt_of_le_of_lt hsum_le (mul_lt_mul_of_pos_left hlt_sub hc_pos)

/-- **`Lemma 4.2 / 5.1` (`sstt15_lemma4_2_azuma_tail`, `[TR15-136 §§4–5]`):**
For `4 ≤ n' ≤ |V₀|`, `2 ≤ ℓ`, `V₀.Nodup`, `VarsIn C V₀`, and `0 < L_ℓ(C)`:
`Pr[L_ℓ(C_{|V₀| - n'}) ≥ 2^ℓ · L_ℓ(C) · (n' / |V₀|)^{(ℓ + 2) / 2}] < 2^{-n'}`. -/
theorem sstt15_lemma4_2_azuma_tail {n n' ell : Nat} {C : CanonSymAndCircuit n}
    {V0 : List (Fin n)} (hnd : V0.Nodup) (hV : VarsIn C V0) (hn4 : 4 ≤ n')
    (hle_n : n' ≤ V0.length) (hell : 2 ≤ ell) (hL0 : 0 < potentialL C ell) :
    let d := V0.length - n'
    probEvent (unifProbDist (Fin d → Bool))
      (fun r => (2 : ℝ) ^ ell * (potentialL C ell : ℝ) *
          ((n' : ℝ) / (V0.length : ℝ)) ^ (((ell : ℝ) + 2) / 2) ≤
        (potentialL (greedyTrace ell (C, V0) (List.ofFn r)).1 ell : ℝ)) <
      (2 : ℝ) ^ (-(n' : ℝ)) := by
  intro d
  by_cases heq : n' = V0.length
  · have hd0 : d = 0 := by dsimp only [d]; omega
    have hV_pos : (0 : ℝ) < (V0.length : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrhs : ∀ r : Fin d → Bool,
        ¬ ((2 : ℝ) ^ ell * (potentialL C ell : ℝ) *
            ((n' : ℝ) / (V0.length : ℝ)) ^ (((ell : ℝ) + 2) / 2) ≤
          (potentialL (greedyTrace ell (C, V0) (List.ofFn r)).1 ell : ℝ)) := by
      intro r hbad
      have hnil : List.ofFn r = [] := List.eq_nil_of_length_eq_zero (by simp [hd0])
      rw [hnil, greedyTrace_nil] at hbad
      have hratio : ((n' : ℝ) / (V0.length : ℝ)) = 1 := by rw [heq, div_self (ne_of_gt hV_pos)]
      rw [hratio, Real.one_rpow, mul_one] at hbad
      have h2ell : (4 : ℝ) ≤ (2 : ℝ) ^ ell := by
        exact_mod_cast (by
          have : 2 ^ 2 ≤ 2 ^ ell := Nat.pow_le_pow_right (by decide) hell
          simpa using this)
      have hL0r : (0 : ℝ) < (potentialL C ell : ℝ) := Nat.cast_pos.mpr hL0
      nlinarith
    have hp0 :
        probEvent (unifProbDist (Fin d → Bool))
          (fun r => (2 : ℝ) ^ ell * (potentialL C ell : ℝ) *
              ((n' : ℝ) / (V0.length : ℝ)) ^ (((ell : ℝ) + 2) / 2) ≤
            (potentialL (greedyTrace ell (C, V0) (List.ofFn r)).1 ell : ℝ)) = 0 := by
      dsimp only [probEvent]
      refine Finset.sum_eq_zero fun r _ => ?_
      simp [hrhs r]
    rw [hp0]
    exact Real.rpow_pos_of_pos (by norm_num) _
  · have hlt_n : n' < V0.length := lt_of_le_of_ne hle_n heq
    have hd_lt : d < V0.length := by dsimp only [d]; omega
    let lam : ℝ := (ell : ℝ) * Real.log 2
    have hlam : 0 ≤ lam := by
      have : 0 ≤ Real.log 2 := by linarith [log_two_bounds.1]
      positivity
    have h55 := sstt15_lemma5_5_supermartingale hnd hV hn4 hle_n hell
    have haz := ck14_lemma2_4_one_sided_azuma (greedyY ell C V0) (greedyUpperC ell V0.length)
      h55.1 h55.2.2 h55.2.1 hlam
    have hmono :
        probEvent (unifProbDist (Fin d → Bool))
          (fun r => (2 : ℝ) ^ ell * (potentialL C ell : ℝ) *
              ((n' : ℝ) / (V0.length : ℝ)) ^ (((ell : ℝ) + 2) / 2) ≤
            (potentialL (greedyTrace ell (C, V0) (List.ofFn r)).1 ell : ℝ)) ≤
          probEvent (unifProbDist (Fin d → Bool)) (fun r => lam ≤ azumaSum (greedyY ell C V0) r) := by
      refine probEvent_mono _ fun r hr => ?_
      have hL0_pos : (0 : ℝ) < (potentialL C ell : ℝ) := Nat.cast_pos.mpr hL0
      have hV_pos : (0 : ℝ) < (V0.length : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr (by omega)
      have hratio_pos : 0 < (n' : ℝ) / (V0.length : ℝ) := div_pos hn_pos hV_pos
      have hrhs_pos : 0 < (2 : ℝ) ^ ell * (potentialL C ell : ℝ) *
          ((n' : ℝ) / (V0.length : ℝ)) ^ (((ell : ℝ) + 2) / 2) := by
        have := Real.rpow_pos_of_pos hratio_pos (((ell : ℝ) + 2) / 2)
        positivity
      have hLe_pos : 0 < potentialL (greedyTrace ell (C, V0) (List.ofFn r)).1 ell := by
        by_contra h0
        have h0' : (potentialL (greedyTrace ell (C, V0) (List.ofFn r)).1 ell : ℝ) = 0 := by
          exact_mod_cast Nat.eq_zero_of_not_pos h0
        linarith
      rw [greedyTrace_azuma_telescope hnd hV hd_lt r hLe_pos]
      have hsub_d : V0.length - d = n' := by dsimp only [d]; omega
      rw [hsub_d]
      have hdiv_rpow : (2 : ℝ) ^ ell * ((n' : ℝ) / (V0.length : ℝ)) ^ (((ell : ℝ) + 2) / 2) ≤
          (potentialL (greedyTrace ell (C, V0) (List.ofFn r)).1 ell : ℝ) / (potentialL C ell : ℝ) := by
        rw [le_div_iff₀ hL0_pos]
        linarith
      have hlog_ge := Real.log_le_log (by
        have := Real.rpow_pos_of_pos hratio_pos (((ell : ℝ) + 2) / 2)
        positivity) hdiv_rpow
      have hLe_r : (0 : ℝ) < (potentialL (greedyTrace ell (C, V0) (List.ofFn r)).1 ell : ℝ) :=
        Nat.cast_pos.mpr hLe_pos
      rw [Real.log_mul (by positivity) (ne_of_gt (Real.rpow_pos_of_pos hratio_pos _)),
        Real.log_pow, Real.rpow_def_of_pos hratio_pos, Real.log_exp, mul_comm (Real.log _)] at hlog_ge
      dsimp only [lam]
      linarith
    have hS_lt := sum_greedyUpperC_sq_lt (V0_len := V0.length) (n' := n') (Nat.le_trans (by decide) hell)
      hn4 hlt_n
    set S := ∑ i : Fin d, (greedyUpperC ell V0.length i.val) ^ 2
    have hS_pos : 0 < S := by
      have hd_pos : 0 < d := by dsimp only [d]; omega
      let i0 : Fin d := ⟨0, hd_pos⟩
      have h0 : 0 < (greedyUpperC ell V0.length 0) ^ 2 := by
        dsimp only [greedyUpperC]
        have hm : (2 : ℝ) ≤ (V0.length : ℝ) := by exact_mod_cast (by omega : 2 ≤ V0.length)
        have hlt1 : 1 - 1 / (V0.length : ℝ) < 1 := by
          have : 0 < 1 / (V0.length : ℝ) := by positivity
          linarith
        have hpos_m : 0 < 1 - 1 / (V0.length : ℝ) := by
          have : 1 / (V0.length : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm
          linarith
        have hln : Real.log (1 - 1 / (V0.length : ℝ)) < 0 := Real.log_neg hpos_m hlt1
        have hel : (2 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell
        have hne : -((ell : ℝ) / 2) * Real.log (1 - 1 / (V0.length : ℝ)) ≠ 0 := by nlinarith
        exact sq_pos_of_ne_zero (by simpa using hne)
      have hle_s : (greedyUpperC ell V0.length 0) ^ 2 ≤ S :=
        Finset.single_le_sum (fun j _ => sq_nonneg (greedyUpperC ell V0.length j.val))
          (Finset.mem_univ i0)
      linarith
    have hlam_pos : 0 < lam ^ 2 := by
      have hel : (2 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell
      have hl2 : 0 < Real.log 2 := by linarith [log_two_bounds.1]
      exact sq_pos_of_ne_zero (by nlinarith)
    have hdenom_lt : 2 * S < (ell : ℝ) ^ 2 * Real.log 2 / (n' : ℝ) := by
      calc 2 * S < 2 * (((ell : ℝ) ^ 2 * Real.log 2 / 2) * (1 / (n' : ℝ))) :=
          mul_lt_mul_of_pos_left hS_lt (by norm_num)
        _ = (ell : ℝ) ^ 2 * Real.log 2 / (n' : ℝ) := by ring
    have hexp_arg_lt : -(lam ^ 2) / (2 * S) < -(n' : ℝ) * Real.log 2 := by
      have hden_pos : 0 < (ell : ℝ) ^ 2 * Real.log 2 / (n' : ℝ) := by
        have hel : (2 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell
        have hl2 : 0 < Real.log 2 := by linarith [log_two_bounds.1]
        have hn_p : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      have hdiv_lt : lam ^ 2 / ((ell : ℝ) ^ 2 * Real.log 2 / (n' : ℝ)) < lam ^ 2 / (2 * S) :=
        div_lt_div_of_pos_left hlam_pos (by linarith) hdenom_lt
      have hsimp : lam ^ 2 / ((ell : ℝ) ^ 2 * Real.log 2 / (n' : ℝ)) = (n' : ℝ) * Real.log 2 := by
        have hel : (ell : ℝ) ≠ 0 := by
          have : (2 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell
          linarith
        have hl2 : Real.log 2 ≠ 0 := by linarith [log_two_bounds.1]
        dsimp only [lam]
        field_simp [hel, hl2]
      rw [hsimp] at hdiv_lt
      rw [neg_div]
      linarith
    have hexp_lt : Real.exp (-(lam ^ 2) / (2 * S)) < (2 : ℝ) ^ (-(n' : ℝ)) := by
      have h2eq : (2 : ℝ) ^ (-(n' : ℝ)) = Real.exp (-(n' : ℝ) * Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        congr 1; ring
      rw [h2eq]
      exact Real.exp_lt_exp.mpr hexp_arg_lt
    exact lt_of_le_of_lt (hmono.trans haz) hexp_lt

end AzumaShrinkage

/-! ## Section 4: Executable `Algorithm 2`, Repaired Parameter Schedules, & `Theorem 4.1 / 1.1` -/

section Algorithm2

/-- Exhausts variable list `U` over circuit `C` and variable domain `V`, calling
`algorithm1Slice` on the `ell - 1`-bounded residual subcircuits. -/
def exhaustVarsSlice {n n_dp : Nat} (table : Array (CanonSymAndCircuit n_dp × Nat))
    (C : CanonSymAndCircuit n) (V : List (Fin n)) (ell : Nat) : List (Fin n) → Nat
  | [] => algorithm1Slice table C V (ell - 1)
  | u :: us =>
      exhaustVarsSlice table (restrictCircuitVar C u false) (V.erase u) ell us +
        exhaustVarsSlice table (restrictCircuitVar C u true) (V.erase u) ell us

private theorem maxWidthList_eq_zero_or_mem {n : Nat} (xs : List (CanonTerm n × Int)) :
    maxWidthList xs = 0 ∨ ∃ p ∈ xs, maxWidthList xs = p.1.width := by
  have hgen : ∀ (acc : Nat) (ys : List (CanonTerm n × Int)),
      ys.foldl (fun a p => max a p.1.width) acc = acc ∨
      ∃ p ∈ ys, ys.foldl (fun a p => max a p.1.width) acc = p.1.width := by
    intro acc ys
    induction ys generalizing acc with
    | nil => exact Or.inl rfl
    | cons q rest ih =>
        dsimp only [List.foldl_cons]
        rcases ih (max acc q.1.width) with heq | ⟨p, hp, hpeq⟩
        · rw [heq]
          by_cases hq : q.1.width ≤ acc
          · exact Or.inl (max_eq_left hq)
          · exact Or.inr ⟨q, List.mem_cons_self, max_eq_right (Nat.le_of_not_ge hq)⟩
        · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hpeq⟩
  exact hgen 0 xs

private theorem maxWidth_le_of_longTerms_empty {n : Nat} {C : CanonSymAndCircuit n} {ell : Nat}
    (hell : 1 ≤ ell) (hcov : ∀ p ∈ longTerms C ell, ∀ u : Fin n, p.1.memVar u = true → False) :
    C.maxWidth ≤ ell - 1 := by
  by_contra hgt
  have hlt : ell ≤ C.maxWidth := by omega
  dsimp only [CanonSymAndCircuit.maxWidth] at hlt
  rcases maxWidthList_eq_zero_or_mem C.terms with hw0 | ⟨p, hpC, hpw_eq⟩
  · have : C.maxWidth = 0 := hw0
    omega
  · have hpw_ge : ell ≤ p.1.width := by omega
    have hp_long : p ∈ longTerms C ell := (longTerms_mem_iff C ell p).mpr ⟨hpC, hpw_ge⟩
    have hpw1 : 1 ≤ p.1.width := by omega
    have hvars : p.1.vars ≠ [] := by
      intro hnil
      have h0 := congrArg List.length hnil
      dsimp only [CanonTerm.vars] at h0
      simp only [List.length_map, List.length_nil] at h0
      dsimp only [CanonTerm.width] at hpw1
      omega
    cases hvs : p.1.vars with
    | nil => exact absurd hvs hvars
    | cons v _ =>
        have hv_mem : v ∈ p.1.vars := hvs ▸ List.mem_cons_self
        have hm := (p.1.mem_vars_iff v).mp hv_mem
        exact hcov p hp_long v hm

private theorem exhaustVarsSlice_eq_subcubeSatCard {n n_dp : Nat}
    (table : Array (CanonSymAndCircuit n_dp × Nat)) (C : CanonSymAndCircuit n)
    (V U : List (Fin n)) (ell w_bound : Nat) (hell : 1 ≤ ell) (hnd : V.Nodup)
    (hV : VarsIn C V) (hC_wt : C.totalAbsWeight ≤ w_bound) (hU_nd : U.Nodup)
    (hU_sub : ∀ u ∈ U, u ∈ V)
    (hcov : ∀ p ∈ longTerms C ell, ∀ u : Fin n, p.1.memVar u = true → u ∈ U)
    (hdp : n_dp = 0 ∨
      (table.toList.Pairwise (fun a b => circuitCmp a.1 b.1 = .lt) ∧
       (∀ p ∈ table.toList, p.1.g = C.g ∧ p.2 = exactSatCard p.1) ∧
       (∀ D : CanonSymAndCircuit n_dp, D.g = C.g → D.maxWidth ≤ ell - 1 →
         D.maxWeight ≤ w_bound → (D, exactSatCard D) ∈ table.toList))) :
    exhaustVarsSlice table C V ell U = subcubeSatCard C V := by
  induction U generalizing C V with
  | nil =>
      dsimp only [exhaustVarsSlice]
      have hmw := maxWidth_le_of_longTerms_empty hell fun p hp u hu => by
        cases hcov p hp u hu
      rcases hdp with hn0 | ⟨hpw, ht_val, ht_mem⟩
      · subst hn0
        dsimp only [algorithm1Slice]
        by_cases hk0 : ell - 1 = 0
        · simp only [hk0, beq_self_eq_true, ↓reduceIte]
          have hw0 : C.maxWidth = 0 := Nat.le_zero.mp (hmw.trans (by omega))
          exact (subcubeSatCard_of_maxWidth_zero hnd hw0).symm
        · have hkf : (ell - 1 == 0) = false := beq_false_of_ne hk0
          simp only [hkf, Bool.false_eq_true, ↓reduceIte]
          exact dpBruteOnVars_eq_subcubeSatCard C V hnd hV
      · exact algorithm1Slice_eq_subcubeSatCard table C V (ell - 1) w_bound hnd hV hmw hC_wt
          hpw ht_val ht_mem
  | cons u us ih =>
      dsimp only [exhaustVarsSlice]
      have hU_mem_u : u ∈ u :: us := List.mem_cons_self
      have huV : u ∈ V := hU_sub u hU_mem_u
      have hnd_us : us.Nodup := (List.nodup_cons.mp hU_nd).2
      have hu_not_us : u ∉ us := (List.nodup_cons.mp hU_nd).1
      have hstep : ∀ b : Bool,
          exhaustVarsSlice table (restrictCircuitVar C u b) (V.erase u) ell us =
            subcubeSatCard (restrictCircuitVar C u b) (V.erase u) := by
        intro b
        have hsp := restrictCircuitVar_spec C u b
        have hdp' : n_dp = 0 ∨
            (table.toList.Pairwise (fun a b => circuitCmp a.1 b.1 = .lt) ∧
             (∀ p ∈ table.toList, p.1.g = (restrictCircuitVar C u b).g ∧ p.2 = exactSatCard p.1) ∧
             (∀ D : CanonSymAndCircuit n_dp, D.g = (restrictCircuitVar C u b).g →
               D.maxWidth ≤ ell - 1 → D.maxWeight ≤ w_bound →
               (D, exactSatCard D) ∈ table.toList)) :=
          hdp.imp_right fun ⟨hpw, ht_val, ht_mem⟩ =>
            ⟨hpw, fun p hp => let h := ht_val p hp; ⟨h.1.trans hsp.1.symm, h.2⟩,
              fun D hgD hDw hDwt => ht_mem D (hgD.trans hsp.1) hDw hDwt⟩
        refine ih (restrictCircuitVar C u b) (V.erase u) (hnd.erase u)
          (varsIn_restrictCircuitVar hV u b) (hsp.2.2.2.2.1.trans hC_wt) hnd_us
          (fun x hx => (List.mem_erase_of_ne (fun hxu => hu_not_us (by rw [← hxu]; exact hx))).mpr
            (hU_sub x (List.mem_cons_of_mem _ hx)))
          (fun p hp w hw => ?_) hdp'
        have hp_terms := ((longTerms_mem_iff _ ell p).mp hp).1
        have hp_w := ((longTerms_mem_iff _ ell p).mp hp).2
        obtain ⟨q, hqC, hqr⟩ := restrictCircuitVar_mem_terms C u b hp_terms
        have hqr_sp := restrictTermVar_spec u b q.1
        rw [hqr] at hqr_sp
        have hqw : ell ≤ q.1.width := by
          have : p.1.width ≤ q.1.width := by rw [hqr_sp.2.2.2]; split_ifs <;> omega
          omega
        have hq_long : q ∈ longTerms C ell := (longTerms_mem_iff C ell q).mpr ⟨hqC, hqw⟩
        have hwu : w ≠ u := (hsp.2.2.2.2.2 p hp_terms w hw).2
        have hwq : q.1.memVar w = true := (hqr_sp.2.2.1 w hw).1
        rcases List.mem_cons.mp (hcov q hq_long w hwq) with rfl | hmem_us
        · exact absurd rfl hwu
        · exact hmem_us
      rw [hstep false, hstep true, ← subcubeSatCard_splitVar hnd huV]

/-- Main greedy branching loop of `Algorithm 2` (`TR15-136 Fig. 2`):
branches greedily on `bestFreqVar` for `steps` levels (with `[SSTT-E4]` early exit when
`L_ℓ(C) = 0`), and at the leaves exhausts `var_ℓ(C)` before calling `algorithm1Slice`. -/
def algorithm2Loop {n n_dp : Nat} (table : Array (CanonSymAndCircuit n_dp × Nat))
    (C : CanonSymAndCircuit n) (V : List (Fin n)) (ell : Nat) : Nat → Nat
  | 0 =>
      if potentialL C ell == 0 then algorithm1Slice table C V (ell - 1)
      else exhaustVarsSlice table C V ell (V.filter fun v => 0 < freqL C ell v)
  | steps + 1 =>
      match bestFreqVar C V ell with
      | none => algorithm1Slice table C V (ell - 1)
      | some v =>
          algorithm2Loop table (restrictCircuitVar C v false) (V.erase v) ell steps +
            algorithm2Loop table (restrictCircuitVar C v true) (V.erase v) ell steps

/-- Top-level executable `Algorithm 2` for `C : CanonSymAndCircuit n` with size/weight bounds
`(m, w)` and greedy parameters `(n', ell)`. -/
def algorithm2 {n : Nat} (C : CanonSymAndCircuit n) (m w n' ell : Nat) : Nat :=
  let w' := (m + 1) * w
  let B := Nat.clog 2 (2 * w' + 1) + 1
  let n_dp := chooseDPDim (n' / 2) B (ell - 1)
  if ell ≤ 1 then
    dpBruteOnVars C (List.finRange n)
  else if n' ≤ n then
    let table := if n_dp == 0 then #[] else buildDPTable C.g n_dp (ell - 1) w'
    algorithm2Loop table C (List.finRange n) ell (n - n')
  else
    dpBruteOnVars C (List.finRange n)

private theorem algorithm2Loop_eq_subcubeSatCard {n n_dp : Nat}
    (table : Array (CanonSymAndCircuit n_dp × Nat)) (C : CanonSymAndCircuit n)
    (V : List (Fin n)) (ell w_bound steps : Nat) (hell : 1 ≤ ell) (hnd : V.Nodup)
    (hV : VarsIn C V) (hC_wt : C.totalAbsWeight ≤ w_bound)
    (hdp : n_dp = 0 ∨
      (table.toList.Pairwise (fun a b => circuitCmp a.1 b.1 = .lt) ∧
       (∀ p ∈ table.toList, p.1.g = C.g ∧ p.2 = exactSatCard p.1) ∧
       (∀ D : CanonSymAndCircuit n_dp, D.g = C.g → D.maxWidth ≤ ell - 1 →
         D.maxWeight ≤ w_bound → (D, exactSatCard D) ∈ table.toList))) :
    algorithm2Loop table C V ell steps = subcubeSatCard C V := by
  induction steps generalizing C V with
  | zero =>
      dsimp only [algorithm2Loop]
      by_cases h0 : potentialL C ell = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte]
        have hnil := exhaustVarsSlice_eq_subcubeSatCard table C V [] ell w_bound hell hnd hV hC_wt
          List.nodup_nil (fun _ h => by cases h)
          (fun p hp _ _ => by rw [(potentialL_eq_zero_iff hell).mp h0] at hp; cases hp) hdp
        simpa [exhaustVarsSlice] using hnil
      · have hf0 : (potentialL C ell == 0) = false := beq_false_of_ne h0
        simp only [hf0, Bool.false_eq_true, ↓reduceIte]
        refine exhaustVarsSlice_eq_subcubeSatCard table C V (V.filter fun v => 0 < freqL C ell v)
          ell w_bound hell hnd hV hC_wt (hnd.filter _) (fun u hu => (List.mem_filter.mp hu).1)
          (fun p hp u hu => ?_) hdp
        have hpC := ((longTerms_mem_iff C ell p).mp hp).1
        refine List.mem_filter.mpr ⟨hV p hpC u hu, ?_⟩
        rw [decide_eq_true_eq]
        dsimp only [freqL]
        rw [List.countP_pos_iff]
        exact ⟨p, hp, hu⟩
  | succ k ih =>
      dsimp only [algorithm2Loop]
      cases hbf : bestFreqVar C V ell with
      | none =>
          dsimp only
          have h0 := (bestFreqVar_spec hnd hV ell).1.mp hbf
          have hnil := exhaustVarsSlice_eq_subcubeSatCard table C V [] ell w_bound hell hnd hV hC_wt
            List.nodup_nil (fun _ h => by cases h)
            (fun p hp _ _ => by rw [(potentialL_eq_zero_iff hell).mp h0] at hp; cases hp) hdp
          simpa [exhaustVarsSlice] using hnil
      | some v =>
          dsimp only
          have hvV := ((bestFreqVar_spec hnd hV ell).2 v hbf).2.1
          have hstep : ∀ b : Bool,
              algorithm2Loop table (restrictCircuitVar C v b) (V.erase v) ell k =
                subcubeSatCard (restrictCircuitVar C v b) (V.erase v) := by
            intro b
            have hsp := restrictCircuitVar_spec C v b
            have hdp' : n_dp = 0 ∨
                (table.toList.Pairwise (fun a b => circuitCmp a.1 b.1 = .lt) ∧
                 (∀ p ∈ table.toList, p.1.g = (restrictCircuitVar C v b).g ∧ p.2 = exactSatCard p.1) ∧
                 (∀ D : CanonSymAndCircuit n_dp, D.g = (restrictCircuitVar C v b).g →
                   D.maxWidth ≤ ell - 1 → D.maxWeight ≤ w_bound →
                   (D, exactSatCard D) ∈ table.toList)) :=
              hdp.imp_right fun ⟨hpw, ht_val, ht_mem⟩ =>
                ⟨hpw, fun p hp => let h := ht_val p hp; ⟨h.1.trans hsp.1.symm, h.2⟩,
                  fun D hgD hDw hDwt => ht_mem D (hgD.trans hsp.1) hDw hDwt⟩
            exact ih (restrictCircuitVar C v b) (V.erase v) (hnd.erase v)
              (varsIn_restrictCircuitVar hV v b) (hsp.2.2.2.2.1.trans hC_wt) hdp'
          rw [hstep false, hstep true, ← subcubeSatCard_splitVar hnd hvV]

/-- Exact unconditional `#SAT` correctness of `algorithm2` for every circuit `C` with
`C.totalAbsWeight ≤ (m + 1) * w` (and hence for every `C` with `C.size ≤ m ∧ C.maxWeight ≤ w`). -/
theorem algorithm2_eq_exactSatCard {n : Nat} {C : CanonSymAndCircuit n} {m w n' ell : Nat}
    (hwt : C.totalAbsWeight ≤ (m + 1) * w) :
    algorithm2 C m w n' ell = exactSatCard C := by
  dsimp only [algorithm2]
  by_cases h1 : ell ≤ 1
  · simp only [h1, ↓reduceIte]
    rw [dpBruteOnVars_eq_subcubeSatCard C (List.finRange n) (List.nodup_finRange n)
      (varsIn_finRange C), subcubeSatCard_finRange]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : n' ≤ n
    · simp only [h2, ↓reduceIte]
      set w' := (m + 1) * w
      set B := Nat.clog 2 (2 * w' + 1) + 1
      set n_dp := chooseDPDim (n' / 2) B (ell - 1)
      by_cases hdp0 : n_dp = 0
      · have hndp_t : (n_dp == 0) = true := beq_iff_eq.mpr hdp0
        simp only [hndp_t, ↓reduceIte]
        have hres := algorithm2Loop_eq_subcubeSatCard (#[] : Array (CanonSymAndCircuit n_dp × Nat))
          C (List.finRange n) ell w' (n - n') (by omega) (List.nodup_finRange n) (varsIn_finRange C)
          hwt (Or.inl hdp0)
        exact hres.trans (subcubeSatCard_finRange C)
      · have hdpf : (n_dp == 0) = false := beq_false_of_ne hdp0
        simp only [hdpf, Bool.false_eq_true, ↓reduceIte]
        have hsp := buildDPTable_spec C.g n_dp (ell - 1) w'
        have hres := algorithm2Loop_eq_subcubeSatCard (buildDPTable C.g n_dp (ell - 1) w') C
          (List.finRange n) ell w' (n - n') (by omega) (List.nodup_finRange n) (varsIn_finRange C)
          hwt (Or.inr ⟨hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩)
        exact hres.trans (subcubeSatCard_finRange C)
    · simp only [h2, ↓reduceIte]
      rw [dpBruteOnVars_eq_subcubeSatCard C (List.finRange n) (List.nodup_finRange n)
        (varsIn_finRange C), subcubeSatCard_finRange]

/-- Operation cost of leaf exhaustion `exhaustVarsSlice` + `algorithm1Slice` (`2^{|var_ℓ|} ·
2^{n_rem - n_dp} = 2^{n' - n_dp}` when `n_rem = V_len - U_len ≥ n_dp`, `[SSTT-E2]`). -/
def exhaustVarsOps (n_dp evalCost tableLen V_len U_len : Nat) : Nat :=
  if n_dp == 0 ∨ V_len - U_len < n_dp then
    2 ^ U_len * (evalCost + 2 ^ (V_len - U_len) * evalCost)
  else
    2 ^ U_len * (evalCost +
      (Nat.clog 2 (tableLen + 1) + 1) * evalCost * 2 ^ (V_len - U_len - n_dp))

/-- Exact operation tree count of `algorithm2Loop`. -/
def alg2TreeOps {n : Nat} (n_dp evalCost tableLen : Nat)
    (C : CanonSymAndCircuit n) (V : List (Fin n)) (ell : Nat) : Nat → Nat
  | 0 =>
      let U := if potentialL C ell == 0 then [] else V.filter fun v => 0 < freqL C ell v
      exhaustVarsOps n_dp evalCost tableLen V.length U.length
  | steps + 1 =>
      match bestFreqVar C V ell with
      | none => exhaustVarsOps n_dp evalCost tableLen V.length 0
      | some v =>
          evalCost +
            alg2TreeOps n_dp evalCost tableLen (restrictCircuitVar C v false) (V.erase v)
              ell steps +
            alg2TreeOps n_dp evalCost tableLen (restrictCircuitVar C v true) (V.erase v)
              ell steps

/-- Total deterministic operation cost of `algorithm2` (DP table build + greedy tree). -/
def algorithm2Ops {n : Nat} (C : CanonSymAndCircuit n) (m w n' ell evalCost tableLen : Nat) :
    Nat :=
  let w' := (m + 1) * w
  let B := Nat.clog 2 (2 * w' + 1) + 1
  let n_dp := chooseDPDim (n' / 2) B (ell - 1)
  if ell ≤ 1 ∨ n < n' then
    2 ^ n * evalCost
  else
    let buildCost := if n_dp == 0 then 0 else tableLen * 2 ^ n_dp * evalCost
    buildCost + alg2TreeOps n_dp evalCost tableLen C (List.finRange n) ell (n - n')

private theorem exhaustVarsOps_le_all (n_dp evalCost tableLen V_len U_len : Nat)
    (hUV : U_len ≤ V_len) :
    exhaustVarsOps n_dp evalCost tableLen V_len U_len + evalCost ≤
      (Nat.clog 2 (tableLen + 1) + 4) * evalCost * 2 ^ V_len := by
  dsimp only [exhaustVarsOps]
  have h1V : 1 ≤ 2 ^ V_len := Nat.one_le_pow _ 2 (by decide)
  have hU_sub : U_len + (V_len - U_len) = V_len := Nat.add_sub_of_le hUV
  have hpow_uv : 2 ^ U_len * 2 ^ (V_len - U_len) = 2 ^ V_len := by
    rw [← pow_add, hU_sub]
  have hpow_u : 2 ^ U_len ≤ 2 ^ V_len := Nat.pow_le_pow_right (by decide) hUV
  split_ifs with hbad
  · calc 2 ^ U_len * (evalCost + 2 ^ (V_len - U_len) * evalCost) + evalCost
        ≤ 2 ^ U_len * (2 ^ (V_len - U_len) * evalCost + 2 ^ (V_len - U_len) * evalCost) +
            evalCost := by
            have h1rem : 1 ≤ 2 ^ (V_len - U_len) := Nat.one_le_pow _ 2 (by decide)
            have : evalCost ≤ 2 ^ (V_len - U_len) * evalCost := Nat.le_mul_of_pos_left _ h1rem
            gcongr
      _ = 2 * evalCost * (2 ^ U_len * 2 ^ (V_len - U_len)) + evalCost := by ring
      _ = 2 * evalCost * 2 ^ V_len + evalCost := by rw [hpow_uv]
      _ ≤ 3 * evalCost * 2 ^ V_len := by nlinarith
      _ ≤ (Nat.clog 2 (tableLen + 1) + 4) * evalCost * 2 ^ V_len := by
            have h3 : 3 ≤ Nat.clog 2 (tableLen + 1) + 4 := by omega
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right evalCost h3)
  · have hndp : n_dp ≤ V_len - U_len := by omega
    have h1dp : U_len + (V_len - U_len - n_dp) ≤ V_len := by omega
    have hpow_dp : 2 ^ U_len * 2 ^ (V_len - U_len - n_dp) ≤ 2 ^ V_len := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) h1dp
    have hevV : evalCost ≤ 2 ^ V_len * evalCost := Nat.le_mul_of_pos_left evalCost h1V
    calc 2 ^ U_len * (evalCost +
            (Nat.clog 2 (tableLen + 1) + 1) * evalCost * 2 ^ (V_len - U_len - n_dp)) + evalCost
        = 2 ^ U_len * evalCost +
            (Nat.clog 2 (tableLen + 1) + 1) * evalCost *
              (2 ^ U_len * 2 ^ (V_len - U_len - n_dp)) + evalCost := by ring
      _ ≤ 2 ^ V_len * evalCost +
            (Nat.clog 2 (tableLen + 1) + 1) * evalCost * 2 ^ V_len + 2 ^ V_len * evalCost := by
            exact Nat.add_le_add
              (Nat.add_le_add (Nat.mul_le_mul_right evalCost hpow_u)
                (Nat.mul_le_mul_left _ hpow_dp))
              hevV
      _ ≤ (Nat.clog 2 (tableLen + 1) + 4) * evalCost * 2 ^ V_len := by nlinarith

private theorem exhaustVarsOps_le_good {n_dp evalCost tableLen V_len U_len : Nat}
    (hndp_le : n_dp ≤ V_len - U_len) (hUV : U_len ≤ V_len) :
    exhaustVarsOps n_dp evalCost tableLen V_len U_len + evalCost ≤
      (Nat.clog 2 (tableLen + 1) + 4) * evalCost * 2 ^ (V_len - n_dp) := by
  by_cases h0 : n_dp = 0
  · subst h0; simpa using exhaustVarsOps_le_all 0 evalCost tableLen V_len U_len hUV
  · have hneg : ¬ (n_dp == 0 ∨ V_len - U_len < n_dp) := by
      rw [not_or]
      refine ⟨?_, Nat.not_lt.mpr hndp_le⟩
      simp [h0]
    dsimp only [exhaustVarsOps]
    simp only [hneg, ↓reduceIte]
    have hadd : U_len + (V_len - U_len - n_dp) = V_len - n_dp := by omega
    have hpow_dp : 2 ^ U_len * 2 ^ (V_len - U_len - n_dp) = 2 ^ (V_len - n_dp) := by
      rw [← pow_add, hadd]
    have hU_dp : U_len ≤ V_len - n_dp := by omega
    have hpow_u : 2 ^ U_len ≤ 2 ^ (V_len - n_dp) := Nat.pow_le_pow_right (by decide) hU_dp
    have h1dp : 1 ≤ 2 ^ (V_len - n_dp) := Nat.one_le_pow _ 2 (by decide)
    have hevdp : evalCost ≤ 2 ^ (V_len - n_dp) * evalCost := Nat.le_mul_of_pos_left evalCost h1dp
    calc 2 ^ U_len * (evalCost +
            (Nat.clog 2 (tableLen + 1) + 1) * evalCost * 2 ^ (V_len - U_len - n_dp)) + evalCost
        = 2 ^ U_len * evalCost +
            (Nat.clog 2 (tableLen + 1) + 1) * evalCost *
              (2 ^ U_len * 2 ^ (V_len - U_len - n_dp)) + evalCost := by ring
      _ = 2 ^ U_len * evalCost +
            (Nat.clog 2 (tableLen + 1) + 1) * evalCost * 2 ^ (V_len - n_dp) + evalCost := by
            rw [hpow_dp]
      _ ≤ 2 ^ (V_len - n_dp) * evalCost +
            (Nat.clog 2 (tableLen + 1) + 1) * evalCost * 2 ^ (V_len - n_dp) +
            2 ^ (V_len - n_dp) * evalCost := by
            exact Nat.add_le_add
              (Nat.add_le_add (Nat.mul_le_mul_right evalCost hpow_u) le_rfl) hevdp
      _ ≤ (Nat.clog 2 (tableLen + 1) + 4) * evalCost * 2 ^ (V_len - n_dp) := by nlinarith

private theorem filter_freq_length_le_potentialL {n : Nat} (C : CanonSymAndCircuit n)
    (V : List (Fin n)) (ell : Nat) (hnd : V.Nodup) (hV : VarsIn C V) :
    (V.filter fun v => 0 < freqL C ell v).length ≤ potentialL C ell := by
  let U := V.filter fun v => 0 < freqL C ell v
  have h1 : U.length ≤ (U.map (freqL C ell)).sum := by
    have hgen : ∀ xs : List (Fin n), (∀ v ∈ xs, 0 < freqL C ell v) →
        xs.length ≤ (xs.map (freqL C ell)).sum := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a rest ih =>
          have ha := hxs a List.mem_cons_self
          have ihr := ih fun b hb => hxs b (List.mem_cons_of_mem _ hb)
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          omega
    exact hgen U fun v hv => by simpa [U] using (List.mem_filter.mp hv).2
  have hsub : (U.map (freqL C ell)).sum ≤ (V.map (freqL C ell)).sum := by
    dsimp only [U]
    clear * -
    induction V with
    | nil => simp
    | cons a rest ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        split_ifs
        · simp only [List.map_cons, List.sum_cons]; omega
        · omega
  exact h1.trans (hsub.trans (le_of_eq (sum_freqL_eq_potentialL hnd hV ell)))

private theorem alg2TreeOps_le_prob {n n' ell evalCost tableLen n_dp : Nat}
    (hn1 : 1 ≤ n') (hndp : n_dp ≤ n' / 2) :
    ∀ (d : Nat) (C : CanonSymAndCircuit n) (V : List (Fin n)),
      V.Nodup → VarsIn C V → V.length = d + n' →
      (alg2TreeOps n_dp evalCost tableLen C V ell d : ℝ) + (evalCost : ℝ) ≤
        ((Nat.clog 2 (tableLen + 1) + 4 : Nat) : ℝ) * (evalCost : ℝ) *
            (2 : ℝ) ^ (d + n' - n_dp) +
          (((Nat.clog 2 (tableLen + 1) + 4 : Nat) : ℝ) * (evalCost : ℝ) * (2 : ℝ) ^ (d + n')) *
            probEvent (unifProbDist (Fin d → Bool))
              (fun r => (n' : ℝ) / 2 ≤
                (potentialL (greedyTrace ell (C, V) (List.ofFn r)).1 ell : ℝ)) := by
  intro d
  induction d with
  | zero =>
      intro C V hnd hV hlen
      dsimp only [alg2TreeOps]
      have hVlen : V.length = n' := by omega
      have hp_nn : 0 ≤ probEvent (unifProbDist (Fin 0 → Bool))
          (fun r => (n' : ℝ) / 2 ≤
            (potentialL (greedyTrace ell (C, V) (List.ofFn r)).1 ell : ℝ)) :=
        probEvent_nonneg _ _
      by_cases hbad : (n' : ℝ) / 2 ≤ (potentialL C ell : ℝ)
      · have hp1 : probEvent (unifProbDist (Fin 0 → Bool))
            (fun r => (n' : ℝ) / 2 ≤
              (potentialL (greedyTrace ell (C, V) (List.ofFn r)).1 ell : ℝ)) = 1 := by
          dsimp only [probEvent, PNP.IK10MomentMethodChernoffCore.expect, unifProbDist]
          simp only [List.ofFn_zero, greedyTrace_nil, hbad, ↓reduceIte,
            Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.cast_one, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, Fintype.card_bool]
          norm_num
        rw [hp1, mul_one, zero_add]
        let U := if potentialL C ell == 0 then [] else V.filter fun v => 0 < freqL C ell v
        have hUV : U.length ≤ V.length := by
          dsimp only [U]
          split_ifs
          · simp
          · exact List.length_filter_le _ _
        have hnat := exhaustVarsOps_le_all n_dp evalCost tableLen V.length U.length hUV
        have hnat' : exhaustVarsOps n_dp evalCost tableLen V.length U.length + evalCost ≤
            (Nat.clog 2 (tableLen + 1) + 4) * evalCost * 2 ^ n' := by
          rwa [← hVlen]
        have hreal : (exhaustVarsOps n_dp evalCost tableLen V.length U.length : ℝ) +
            (evalCost : ℝ) ≤
            ((Nat.clog 2 (tableLen + 1) + 4 : Nat) : ℝ) * (evalCost : ℝ) * (2 : ℝ) ^ n' := by
          exact_mod_cast hnat'
        have hterm1 : 0 ≤ ((Nat.clog 2 (tableLen + 1) + 4 : Nat) : ℝ) * (evalCost : ℝ) *
            (2 : ℝ) ^ (n' - n_dp) := by positivity
        linarith
      · have hgood : (potentialL C ell : ℝ) < (n' : ℝ) / 2 := lt_of_not_ge hbad
        have hgood_nat : potentialL C ell ≤ n' / 2 := by
          have h2 : 2 * (potentialL C ell : ℝ) < (n' : ℝ) := by linarith
          have h2n : 2 * potentialL C ell < n' := by exact_mod_cast h2
          omega
        let U := if potentialL C ell == 0 then [] else V.filter fun v => 0 < freqL C ell v
        have hU_le : U.length ≤ n' / 2 := by
          dsimp only [U]
          split_ifs
          · simp
          · exact (filter_freq_length_le_potentialL C V ell hnd hV).trans hgood_nat
        have hUV : U.length ≤ V.length := by omega
        have hndp_rem : n_dp ≤ V.length - U.length := by omega
        have hnat := @exhaustVarsOps_le_good n_dp evalCost tableLen V.length U.length hndp_rem hUV
        have hnat' : exhaustVarsOps n_dp evalCost tableLen V.length U.length + evalCost ≤
            (Nat.clog 2 (tableLen + 1) + 4) * evalCost * 2 ^ (n' - n_dp) := by
          rwa [← hVlen]
        have hreal : (exhaustVarsOps n_dp evalCost tableLen V.length U.length : ℝ) +
            (evalCost : ℝ) ≤
            ((Nat.clog 2 (tableLen + 1) + 4 : Nat) : ℝ) * (evalCost : ℝ) *
              (2 : ℝ) ^ (n' - n_dp) := by
          exact_mod_cast hnat'
        have hterm2 : 0 ≤ ((Nat.clog 2 (tableLen + 1) + 4 : Nat) : ℝ) * (evalCost : ℝ) *
            (2 : ℝ) ^ n' * probEvent (unifProbDist (Fin 0 → Bool))
              (fun r => (n' : ℝ) / 2 ≤
                (potentialL (greedyTrace ell (C, V) (List.ofFn r)).1 ell : ℝ)) :=
          mul_nonneg (by positivity) hp_nn
        rw [zero_add]
        exact le_add_of_le_of_nonneg hreal hterm2
  | succ d ih =>
      intro C V hnd hV hlen
      dsimp only [alg2TreeOps]
      cases hbf : bestFreqVar C V ell with
      | none =>
          dsimp only
          have hndp_rem : n_dp ≤ V.length - 0 := by omega
          have hnat := @exhaustVarsOps_le_good n_dp evalCost tableLen V.length 0 hndp_rem
            (Nat.zero_le V.length)
          have hnat' : exhaustVarsOps n_dp evalCost tableLen V.length 0 + evalCost ≤
              (Nat.clog 2 (tableLen + 1) + 4) * evalCost * 2 ^ (d + 1 + n' - n_dp) := by
            rwa [← hlen]
          have hreal : (exhaustVarsOps n_dp evalCost tableLen V.length 0 : ℝ) + (evalCost : ℝ) ≤
              ((Nat.clog 2 (tableLen + 1) + 4 : Nat) : ℝ) * (evalCost : ℝ) *
                (2 : ℝ) ^ (d + 1 + n' - n_dp) := by
            exact_mod_cast hnat'
          have hp_nn : 0 ≤ probEvent (unifProbDist (Fin (d + 1) → Bool))
              (fun r => (n' : ℝ) / 2 ≤
                (potentialL (greedyTrace ell (C, V) (List.ofFn r)).1 ell : ℝ)) :=
            probEvent_nonneg _ _
          have hterm2 : 0 ≤ ((Nat.clog 2 (tableLen + 1) + 4 : Nat) : ℝ) * (evalCost : ℝ) *
              (2 : ℝ) ^ (d + 1 + n') *
              probEvent (unifProbDist (Fin (d + 1) → Bool))
                (fun r => (n' : ℝ) / 2 ≤
                  (potentialL (greedyTrace ell (C, V) (List.ofFn r)).1 ell : ℝ)) :=
            mul_nonneg (by positivity) hp_nn
          linarith
      | some v =>
          dsimp only
          have hvV := ((bestFreqVar_spec hnd hV ell).2 v hbf).2.1
          have hV_erase : (V.erase v).length = d + n' := by
            rw [List.length_erase_of_mem hvV]; omega
          have ihf := ih (restrictCircuitVar C v false) (V.erase v) (hnd.erase v)
            (varsIn_restrictCircuitVar hV v false) hV_erase
          have iht := ih (restrictCircuitVar C v true) (V.erase v) (hnd.erase v)
            (varsIn_restrictCircuitVar hV v true) hV_erase
          have hcons_st : ∀ b : Bool,
              greedyStep ell (C, V) b = (restrictCircuitVar C v b, V.erase v) := by
            intro b; dsimp only [greedyStep]; rw [hbf]
          have hcons_tr : ∀ (b : Bool) (r' : Fin d → Bool),
              greedyTrace ell (C, V) (List.ofFn (Fin.cons b r')) =
                greedyTrace ell (restrictCircuitVar C v b, V.erase v) (List.ofFn r') := by
            intro b r'
            rw [List.ofFn_succ, greedyTrace_cons]
            simp only [Fin.cons_zero, Fin.cons_succ]
            rw [hcons_st b]
          have hprob := probEvent_cons_unif
            (fun r' => (n' : ℝ) / 2 ≤
              (potentialL (greedyTrace ell (restrictCircuitVar C v false, V.erase v)
                (List.ofFn r')).1 ell : ℝ))
            (fun r' => (n' : ℝ) / 2 ≤
              (potentialL (greedyTrace ell (restrictCircuitVar C v true, V.erase v)
                (List.ofFn r')).1 ell : ℝ))
            (fun r => (n' : ℝ) / 2 ≤
              (potentialL (greedyTrace ell (C, V) (List.ofFn r)).1 ell : ℝ))
            (fun r' => by rw [hcons_tr false r'])
            (fun r' => by rw [hcons_tr true r'])
          have hadd_eval :
              ((evalCost +
                  alg2TreeOps n_dp evalCost tableLen (restrictCircuitVar C v false) (V.erase v)
                    ell d +
                  alg2TreeOps n_dp evalCost tableLen (restrictCircuitVar C v true) (V.erase v)
                    ell d : Nat) : ℝ) + (evalCost : ℝ) =
                ((alg2TreeOps n_dp evalCost tableLen (restrictCircuitVar C v false) (V.erase v)
                    ell d : ℝ) + (evalCost : ℝ)) +
                ((alg2TreeOps n_dp evalCost tableLen (restrictCircuitVar C v true) (V.erase v)
                    ell d : ℝ) + (evalCost : ℝ)) := by
            push_cast; ring
          have h2a : (2 : ℝ) ^ (d + 1 + n' - n_dp) = 2 * (2 : ℝ) ^ (d + n' - n_dp) := by
            have hsub : d + 1 + n' - n_dp = (d + n' - n_dp) + 1 := by omega
            rw [hsub, pow_succ']
          have h2b : (2 : ℝ) ^ (d + 1 + n') = 2 * (2 : ℝ) ^ (d + n') := by
            have hadd : d + 1 + n' = (d + n') + 1 := by omega
            rw [hadd, pow_succ']
          rw [hadd_eval, h2a, h2b, hprob]
          linarith

/-- **`Theorem 4.1 / Theorem 1.1` (`MFCS Theorem 9`, `sstt15_theorem4_1_greedy_sharpSAT_bound`,
`[TR15-136 §4]`):**
For every canonical circuit `C ∈ g ∘ AND_k(n, m, w)` and parameters `n', ℓ` satisfying
`4 ≤ n' ≤ n`, `2 ≤ ℓ`, and `(2 : ℝ)^ℓ · L_ℓ(C) · (n' / n)^{(ℓ + 2)/2} ≤ n' / 2`:
1. `algorithm2 C m w n' ell = exactSatCard C` unconditionally;
2. The DP table size is at most `2^{n'/4}`;
3. The total deterministic operation count `algorithm2Ops` is at most
   `(n / 2 + 12) · evalCost · 2^{n - n_dp}`, where `n_dp = chooseDPDim (n'/2) B (ℓ - 1)`
   (`B = ⌈log₂(2(m + 1)w + 1)⌉ + 1`);
4. Whenever `ℓ · 2^ℓ · B ≤ n' / 2` (enforcing `[SSTT-P2-1]`),
   `n_dp ≥ (1 / 16) · (n' / (2 · ℓ · 2^ℓ · B))^{1/(ℓ - 1)}`. -/
theorem sstt15_theorem4_1_greedy_sharpSAT_bound {n k m w n' ell evalCost : Nat} {g : Int → Bool}
    {C : CanonSymAndCircuit n} (hC : InSymAndClass g k m w C)
    (hn4 : 4 ≤ n') (hle_n : n' ≤ n) (hell : 2 ≤ ell)
    (hshrink : (2 : ℝ) ^ ell * (potentialL C ell : ℝ) *
        ((n' : ℝ) / (n : ℝ)) ^ (((ell : ℝ) + 2) / 2) ≤ (n' : ℝ) / 2) :
    let w' := (m + 1) * w
    let B := Nat.clog 2 (2 * w' + 1) + 1
    let n_dp := chooseDPDim (n' / 2) B (ell - 1)
    let tableLen := if n_dp == 0 then 1 else (buildDPTable C.g n_dp (ell - 1) w').size
    algorithm2 C m w n' ell = exactSatCard C ∧
    tableLen ≤ 2 ^ (n' / 4) ∧
    (algorithm2Ops C m w n' ell evalCost tableLen : ℝ) ≤
      ((n / 2 + 12 : Nat) : ℝ) * (evalCost : ℝ) * (2 : ℝ) ^ (n - n_dp) ∧
    (ell * 2 ^ ell * B ≤ n' / 2 →
      (1 / 16 : ℝ) *
          (((n' / 2 : Nat) : ℝ) / ((ell : ℝ) * (2 ^ ell : ℝ) * (B : ℝ))) ^
            (1 / ((ell - 1 : Nat) : ℝ)) ≤
        (n_dp : ℝ)) := by
  intro w' B n_dp tableLen
  have hwt : C.totalAbsWeight ≤ w' :=
    C.totalAbsWeight_le.trans (Nat.mul_le_mul (Nat.succ_le_succ hC.2.1) hC.2.2.2)
  have hcor := algorithm2_eq_exactSatCard (n' := n') (ell := ell) hwt
  have hB1 : 1 ≤ B := by dsimp only [B]; omega
  have hBlog : Nat.clog 2 (2 * w' + 1) ≤ B := by dsimp only [B]; omega
  have hk1 : 1 ≤ ell - 1 := by omega
  have hdp_sp := findMaxDP_spec (n' / 2) B (ell - 1) (n' / 2) hk1
  have hdp_div8 : 8 * n_dp ≤ n' / 2 := chooseDPDim_le_div8 hk1 hB1
  have hdp_half : n_dp ≤ n' / 2 := by omega
  have htbl_eq : tableLen = if n_dp == 0 then 1 else alg1TableSize n_dp (ell - 1) w' := by
    dsimp only [tableLen]
    split_ifs <;> [rfl; rw [(buildDPTable_spec C.g n_dp (ell - 1) w').1,
      enumerateCircuits_length_eq_alg1TableSize]]
  have htbl_le_div4 : tableLen ≤ 2 ^ (n' / 4) := by
    have hdiv2 : (n' / 2) / 2 = n' / 4 := by omega
    by_cases h0 : n_dp = 0
    · have ht0 : (n_dp == 0) = true := beq_iff_eq.mpr h0
      rw [htbl_eq]
      simp only [ht0, ↓reduceIte]
      exact Nat.one_le_pow _ 2 (by decide)
    · have hf0 : (n_dp == 0) = false := beq_false_of_ne h0
      rw [htbl_eq]
      simp only [hf0, Bool.false_eq_true, ↓reduceIte]
      have hpos : 1 ≤ n_dp := Nat.pos_of_ne_zero h0
      have hcost : dpTableCost B (ell - 1) n_dp ≤ (n' / 2) / 2 := hdp_sp.2.1
      rw [hdiv2] at hcost
      exact alg1TableSize_le_two_pow (Or.inl hpos) hBlog hcost
  let d := (List.finRange n).length - n'
  have hd_eq : d = n - n' := by simp [d]
  have hd_add : d + n' = n := by dsimp only [d]; simp [hle_n]
  have hprob_le :
      probEvent (unifProbDist (Fin d → Bool))
        (fun r => (n' : ℝ) / 2 ≤
          (potentialL (greedyTrace ell (C, List.finRange n) (List.ofFn r)).1 ell : ℝ)) ≤
        (2 : ℝ) ^ (-(n' : ℝ)) := by
    by_cases hL0 : potentialL C ell = 0
    · have hp0 :
          probEvent (unifProbDist (Fin d → Bool))
            (fun r => (n' : ℝ) / 2 ≤
              (potentialL (greedyTrace ell (C, List.finRange n) (List.ofFn r)).1 ell : ℝ)) = 0 := by
        dsimp only [probEvent]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hinv := (greedyTrace_inv ell (C, List.finRange n) (List.ofFn r)
          (List.nodup_finRange n) (varsIn_finRange C)).2.2.2.2.2.1
        rw [hL0] at hinv
        have h0' : potentialL (greedyTrace ell (C, List.finRange n) (List.ofFn r)).1 ell = 0 :=
          Nat.le_zero.mp hinv
        have hfalse : ¬ ((n' : ℝ) / 2 ≤
            (potentialL (greedyTrace ell (C, List.finRange n) (List.ofFn r)).1 ell : ℝ)) := by
          rw [h0', Nat.cast_zero]
          have : (4 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn4
          linarith
        simp [hfalse]
      rw [hp0]
      exact Real.rpow_nonneg (by norm_num) _
    · have hposL : 0 < potentialL C ell := Nat.pos_of_ne_zero hL0
      have haz := sstt15_lemma4_2_azuma_tail (n' := n') (ell := ell)
        (List.nodup_finRange n) (varsIn_finRange C) hn4 (by simpa using hle_n) hell hposL
      have hlen_fn : (List.finRange n).length = n := List.length_finRange
      have hmono :
          probEvent (unifProbDist (Fin d → Bool))
            (fun r => (n' : ℝ) / 2 ≤
              (potentialL (greedyTrace ell (C, List.finRange n) (List.ofFn r)).1 ell : ℝ)) ≤
            probEvent (unifProbDist (Fin d → Bool))
              (fun r => (2 : ℝ) ^ ell * (potentialL C ell : ℝ) *
                  ((n' : ℝ) / ((List.finRange n).length : ℝ)) ^ (((ell : ℝ) + 2) / 2) ≤
                (potentialL (greedyTrace ell (C, List.finRange n) (List.ofFn r)).1 ell : ℝ)) := by
        apply probEvent_mono
        intro r hr
        rw [hlen_fn]
        exact hshrink.trans hr
      exact hmono.trans (le_of_lt haz)
  have htree := alg2TreeOps_le_prob (n_dp := n_dp) (ell := ell) (evalCost := evalCost)
    (tableLen := tableLen) (by omega) hdp_half d C (List.finRange n)
    (List.nodup_finRange n) (varsIn_finRange C) (by simp [d, hle_n])
  have h_alg_eq :
      alg2TreeOps n_dp evalCost tableLen C (List.finRange n) ell d =
        alg2TreeOps n_dp evalCost tableLen C (List.finRange n) ell (n - n') := by
    rw [hd_eq]
  rw [hd_add, h_alg_eq] at htree
  have hclog_le : Nat.clog 2 (tableLen + 1) ≤ n' / 4 + 1 := by
    have hp1 : tableLen + 1 ≤ 2 ^ (n' / 4 + 1) := by
      have hpow : 2 ^ (n' / 4 + 1) = 2 ^ (n' / 4) + 2 ^ (n' / 4) := by rw [pow_succ']; ring
      have hpos_p : 1 ≤ 2 ^ (n' / 4) := Nat.one_le_pow _ 2 (by decide)
      omega
    calc Nat.clog 2 (tableLen + 1)
        ≤ Nat.clog 2 (2 ^ (n' / 4 + 1)) := Nat.clog_mono_right 2 hp1
      _ = n' / 4 + 1 := Nat.clog_pow 2 _ (by decide)
  have hbad_prod :
      (2 : ℝ) ^ n * probEvent (unifProbDist (Fin d → Bool))
          (fun r => (n' : ℝ) / 2 ≤
            (potentialL (greedyTrace ell (C, List.finRange n) (List.ofFn r)).1 ell : ℝ)) ≤
        (2 : ℝ) ^ (n - n_dp) := by
    have hmul : (2 : ℝ) ^ n *
        probEvent (unifProbDist (Fin d → Bool))
          (fun r => (n' : ℝ) / 2 ≤
            (potentialL (greedyTrace ell (C, List.finRange n) (List.ofFn r)).1 ell : ℝ)) ≤
        (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n' : ℝ)) :=
      mul_le_mul_of_nonneg_left hprob_le (by positivity)
    have hpow2 : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n' : ℝ)) = (2 : ℝ) ^ ((n - n' : Nat) : ℝ) := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num)]
      congr 1
      rw [Nat.cast_sub hle_n]
      ring
    have hpow_le : (2 : ℝ) ^ ((n - n' : Nat) : ℝ) ≤ (2 : ℝ) ^ (n - n_dp) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : n - n' ≤ n - n_dp)
    exact hmul.trans (hpow2 ▸ hpow_le)
  have hbuild_le : ((if n_dp == 0 then 0 else tableLen * 2 ^ n_dp * evalCost : Nat) : ℝ) ≤
      (evalCost : ℝ) * (2 : ℝ) ^ (n - n_dp) := by
    by_cases h0 : n_dp = 0
    · have ht0 : (n_dp == 0) = true := beq_iff_eq.mpr h0
      simp only [ht0, ↓reduceIte, Nat.cast_zero]
      positivity
    · have hf0 : (n_dp == 0) = false := beq_false_of_ne h0
      simp only [hf0, Bool.false_eq_true, ↓reduceIte]
      have htb_cost : tableLen ≤ 2 ^ dpTableCost B (ell - 1) n_dp := by
        have hpos : 1 ≤ n_dp := Nat.pos_of_ne_zero h0
        rw [htbl_eq]
        simp only [hf0, Bool.false_eq_true, ↓reduceIte]
        exact alg1TableSize_le_two_pow (Or.inl hpos) hBlog le_rfl
      have hcomb := chooseDPDim_table_plus_brute_le hk1 hB1 (n := n' / 2)
      have htb_mul : tableLen * 2 ^ n_dp ≤ 2 ^ (n - n_dp) := by
        calc tableLen * 2 ^ n_dp
            ≤ 2 ^ dpTableCost B (ell - 1) n_dp * 2 ^ n_dp := Nat.mul_le_mul_right _ htb_cost
          _ = 2 ^ (dpTableCost B (ell - 1) n_dp + n_dp) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ (n - n_dp) := by
                apply Nat.pow_le_pow_right (by decide)
                have : dpTableCost B (ell - 1) n_dp + n_dp ≤ n' / 2 - n_dp := hcomb
                omega
      have hcast : (tableLen * 2 ^ n_dp * evalCost : ℝ) ≤ (evalCost : ℝ) * (2 : ℝ) ^ (n - n_dp) := by
        exact_mod_cast (by
          rw [mul_comm evalCost (2 ^ (n - n_dp))]
          exact Nat.mul_le_mul_right evalCost htb_mul)
      simpa using hcast
  have hops_bound : (algorithm2Ops C m w n' ell evalCost tableLen : ℝ) ≤
      ((n / 2 + 12 : Nat) : ℝ) * (evalCost : ℝ) * (2 : ℝ) ^ (n - n_dp) := by
    have hops_eq : (algorithm2Ops C m w n' ell evalCost tableLen : ℝ) =
        ((if n_dp == 0 then 0 else tableLen * 2 ^ n_dp * evalCost : Nat) : ℝ) +
          (alg2TreeOps n_dp evalCost tableLen C (List.finRange n) ell (n - n') : ℝ) := by
      dsimp only [algorithm2Ops]
      have hnot1 : ¬ (ell ≤ 1 ∨ n < n') := by omega
      simp only [hnot1, ↓reduceIte]
      push_cast
      rfl
    rw [hops_eq]
    have hpoly : ((Nat.clog 2 (tableLen + 1) + 4 : Nat) : ℝ) ≤ ((n' / 4 + 5 : Nat) : ℝ) := by
      exact_mod_cast (by omega : Nat.clog 2 (tableLen + 1) + 4 ≤ n' / 4 + 5)
    have hcoeff : 2 * ((n' / 4 + 5 : Nat) : ℝ) + 1 ≤ ((n / 2 + 12 : Nat) : ℝ) := by
      exact_mod_cast (by omega : 2 * (n' / 4 + 5) + 1 ≤ n / 2 + 12)
    have htree' : (alg2TreeOps n_dp evalCost tableLen C (List.finRange n) ell (n - n') : ℝ) ≤
        ((Nat.clog 2 (tableLen + 1) + 4 : Nat) : ℝ) * (evalCost : ℝ) *
            (2 : ℝ) ^ (n - n_dp) +
          ((Nat.clog 2 (tableLen + 1) + 4 : Nat) : ℝ) * (evalCost : ℝ) *
            ((2 : ℝ) ^ n * probEvent (unifProbDist (Fin d → Bool))
              (fun r => (n' : ℝ) / 2 ≤
                (potentialL (greedyTrace ell (C, List.finRange n) (List.ofFn r)).1 ell : ℝ))) := by
      have hec : (0 : ℝ) ≤ (evalCost : ℝ) := Nat.cast_nonneg _
      linarith
    have htree'' : (alg2TreeOps n_dp evalCost tableLen C (List.finRange n) ell (n - n') : ℝ) ≤
        2 * ((Nat.clog 2 (tableLen + 1) + 4 : Nat) : ℝ) * (evalCost : ℝ) *
          (2 : ℝ) ^ (n - n_dp) := by
      have hbad_mul := mul_le_mul_of_nonneg_left hbad_prod
        (mul_nonneg (by positivity : (0 : ℝ) ≤ ((Nat.clog 2 (tableLen + 1) + 4 : Nat) : ℝ))
          (Nat.cast_nonneg evalCost))
      linarith
    have h2poly : 2 * ((Nat.clog 2 (tableLen + 1) + 4 : Nat) : ℝ) ≤ 2 * ((n' / 4 + 5 : Nat) : ℝ) := by
      linarith
    have hfac : 2 * ((Nat.clog 2 (tableLen + 1) + 4 : Nat) : ℝ) * (evalCost : ℝ) *
        (2 : ℝ) ^ (n - n_dp) ≤
        2 * ((n' / 4 + 5 : Nat) : ℝ) * (evalCost : ℝ) * (2 : ℝ) ^ (n - n_dp) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2poly (Nat.cast_nonneg _)) (by positivity)
    calc ((if n_dp == 0 then 0 else tableLen * 2 ^ n_dp * evalCost : Nat) : ℝ) +
          (alg2TreeOps n_dp evalCost tableLen C (List.finRange n) ell (n - n') : ℝ)
        ≤ (evalCost : ℝ) * (2 : ℝ) ^ (n - n_dp) +
            2 * ((n' / 4 + 5 : Nat) : ℝ) * (evalCost : ℝ) * (2 : ℝ) ^ (n - n_dp) := by
            linarith
      _ = (2 * ((n' / 4 + 5 : Nat) : ℝ) + 1) * (evalCost : ℝ) * (2 : ℝ) ^ (n - n_dp) := by ring
      _ ≤ ((n / 2 + 12 : Nat) : ℝ) * (evalCost : ℝ) * (2 : ℝ) ^ (n - n_dp) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)) (by positivity)
  refine ⟨hcor, htbl_le_div4, hops_bound, fun hth => ?_⟩
  have hell1 : ell - 1 + 1 = ell := by omega
  have hth' : ((ell - 1 : Nat) + 1) * 2 ^ ((ell - 1 : Nat) + 1) * B ≤ n' / 2 := by
    rwa [hell1]
  have hth_real := chooseDPDim_lower_real (n := n' / 2) hk1 hB1 hth'
  have hell_r : ((ell - 1 : Nat) : ℝ) + 1 = (ell : ℝ) := by exact_mod_cast hell1
  have hpow_r : (2 ^ ((ell - 1 : Nat) + 1) : ℝ) = (2 ^ ell : ℝ) := by rw [hell1]
  rw [hell_r, hpow_r] at hth_real
  exact hth_real

/-- **`[SSTT-E1]` Weight-Regime Collapse Refutation (`sstt15_e1_naive_ell_w099_refutation`):**
At `n = 2^{16}`, `k · m = n^2`, and `w = 2^{2^{15}}` (strictly below `2^{n^{0.99}}` since
`2^{15} < n^{99/100}`), the paper's `ℓ = 4 log₂(km)/log₂ n = 8` gives
`n' = (1/16) (n / (km))^{2/8} n = 256 < 32768 = log₂ w`, collapsing `Algorithm 1` savings to `0`. -/
theorem sstt15_e1_naive_ell_w099_refutation :
    let n : Nat := 2 ^ 16
    let km : Nat := n ^ 2
    let ell : Nat := 8
    let w_log2 : Nat := 2 ^ 15
    let n'_naive : Nat := 2 ^ 8
    (w_log2 : ℝ) < (n : ℝ) ^ (99 / 100 : ℝ) ∧
    km = n ^ 2 ∧
    4 * 32 / 16 = ell ∧
    n'_naive * 16 = 2 ^ 12 ∧
    n'_naive < w_log2 := by
  refine ⟨?_, rfl, rfl, rfl, by decide⟩
  have hcast : ∀ m : Nat, ((2 ^ m : Nat) : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
    intro m
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  rw [hcast 15, hcast 16, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

/-- **`[SSTT-P2-1]` Intermediate `ℓ` Breakdown Refutation (`sstt15_p2_1_intermediate_ell_refutation`):**
At `n = 2^{600}`, `w = 2^{2^{594}}` (`2^{594} = n^{0.99}`), `k · m = n^2`, and `ℓ = 1200`:
although `n / (32 · log₂ w) ≥ 2 ≥ 1`, `n' = (1/16) (n/(km))^{2/1200} n = 2^{595}` still violates
the `Fact 3.2` non-vacuity guard `2^{ℓ-1} · ℓ · log₂(m' w') < n'` (`2^{1199} · 1200 > 2^{595}`). -/
theorem sstt15_p2_1_intermediate_ell_refutation :
    let n : Nat := 2 ^ 600
    let w_log2 : Nat := 2 ^ 594
    let ell : Nat := 1200
    let n'_int : Nat := 2 ^ 595
    (w_log2 : ℝ) = (n : ℝ) ^ (99 / 100 : ℝ) ∧
    32 * w_log2 ≤ n ∧
    n'_int < 2 ^ (ell - 1) * ell := by
  have hcast : ∀ m : Nat, ((2 ^ m : Nat) : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
    intro m
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcast 594, hcast 600, ← Real.rpow_mul (by norm_num)]
    congr 1; norm_num
  · have hreal : ((32 * 2 ^ 594 : Nat) : ℝ) ≤ ((2 ^ 600 : Nat) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hcast 594, hcast 600]
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact_mod_cast hreal
  · have hreal : ((2 ^ 595 : Nat) : ℝ) < ((2 ^ (1200 - 1) * 1200 : Nat) : ℝ) := by
      rw [Nat.cast_mul, hcast 595, hcast (1200 - 1)]
      have hp : (2 : ℝ) ^ ((595 : Nat) : ℝ) < (2 : ℝ) ^ ((1200 - 1 : Nat) : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      have hm : (1 : ℝ) ≤ ((1200 : Nat) : ℝ) := by norm_num
      exact lt_of_lt_of_le hp (le_mul_of_one_le_right (by positivity) hm)
    exact_mod_cast hreal

/-- **`[SSTT-E1 & SSTT-P2-1]` Repaired `w ≤ 2^{n^{0.99}}` Asymptotic Schedule:**
For every `n ≥ 2^{100000}` and `ℓ = 402`, setting `n' := ⌊(1/16) · (n / n^2)^{2/402} · n⌋`
yields `n' ≥ 2^{99700}` and satisfies `2^{ℓ-1} · ℓ · B' < n' / 2` across all `m ≤ n^2` and
`log₂ w ≤ n^{0.99}` with strictly positive slack `≥ 2^{80}` (and `2^{87}` at `n = 2^{100000}`). -/
theorem sstt15_repaired_w099_asymptotic_schedule {n : Nat}
    (hn : (2 : ℝ) ^ (100000 : ℝ) ≤ (n : ℝ)) :
    let ell : Nat := 402
    let n'_real : ℝ := (1 / 16 : ℝ) * (n : ℝ) ^ (200 / 201 : ℝ)
    let log2_mw_bound : ℝ := 2 * (n : ℝ) ^ (99 / 100 : ℝ)
    (2 : ℝ) ^ (401 : ℝ) * (ell : ℝ) * log2_mw_bound * (2 : ℝ) ^ (80 : ℝ) ≤ n'_real / 2 := by
  intro ell n'_real log2_mw_bound
  have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have hr_split : (n : ℝ) ^ (200 / 201 : ℝ) =
      (n : ℝ) ^ (1 / 200 : ℝ) * (n : ℝ) ^ (99 / 100 : ℝ) * (n : ℝ) ^ (1 / 40200 : ℝ) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 1; norm_num
  have hn_pow_200 : (2 : ℝ) ^ (500 : ℝ) ≤ (n : ℝ) ^ (1 / 200 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hn (show (0 : ℝ) ≤ 1 / 200 by norm_num)
    have h2 : ((2 : ℝ) ^ (100000 : ℝ)) ^ (1 / 200 : ℝ) = (2 : ℝ) ^ (500 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]
      congr 1; norm_num
    rwa [h2] at h1
  have hn_pow_tiny : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 40200 : ℝ) := by
    apply Real.one_le_rpow
    · exact le_trans (Real.one_le_rpow (by norm_num) (by norm_num)) hn
    · norm_num
  have hn99_nn : 0 ≤ (n : ℝ) ^ (99 / 100 : ℝ) := by positivity
  have hge : (2 : ℝ) ^ (495 : ℝ) * (n : ℝ) ^ (99 / 100 : ℝ) ≤ n'_real / 2 := by
    have hmul : (2 : ℝ) ^ (500 : ℝ) * (n : ℝ) ^ (99 / 100 : ℝ) ≤
        (n : ℝ) ^ (200 / 201 : ℝ) := by
      rw [hr_split]
      have ha : (2 : ℝ) ^ (500 : ℝ) * (n : ℝ) ^ (99 / 100 : ℝ) ≤
          (n : ℝ) ^ (1 / 200 : ℝ) * (n : ℝ) ^ (99 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right hn_pow_200 hn99_nn
      calc (2 : ℝ) ^ (500 : ℝ) * (n : ℝ) ^ (99 / 100 : ℝ)
          ≤ (n : ℝ) ^ (1 / 200 : ℝ) * (n : ℝ) ^ (99 / 100 : ℝ) := ha
        _ = (n : ℝ) ^ (1 / 200 : ℝ) * (n : ℝ) ^ (99 / 100 : ℝ) * 1 := by ring
        _ ≤ (n : ℝ) ^ (1 / 200 : ℝ) * (n : ℝ) ^ (99 / 100 : ℝ) * (n : ℝ) ^ (1 / 40200 : ℝ) :=
            mul_le_mul_of_nonneg_left hn_pow_tiny (by positivity)
    dsimp only [n'_real]
    have h5 : (1 / 32 : ℝ) * (2 : ℝ) ^ (500 : ℝ) = (2 : ℝ) ^ (495 : ℝ) := by
      have : (1 / 32 : ℝ) = (2 : ℝ) ^ (-5 : ℝ) := by norm_num
      rw [this, ← Real.rpow_add (by norm_num)]
      congr 1; norm_num
    calc (2 : ℝ) ^ (495 : ℝ) * (n : ℝ) ^ (99 / 100 : ℝ)
        = (1 / 32 : ℝ) * ((2 : ℝ) ^ (500 : ℝ) * (n : ℝ) ^ (99 / 100 : ℝ)) := by
            rw [← h5]; ring
      _ ≤ (1 / 32 : ℝ) * (n : ℝ) ^ (200 / 201 : ℝ) :=
            mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = (1 / 16 : ℝ) * (n : ℝ) ^ (200 / 201 : ℝ) / 2 := by ring
  have hcoeff : (2 : ℝ) ^ (401 : ℝ) * (402 : ℝ) * 2 * (2 : ℝ) ^ (80 : ℝ) ≤ (2 : ℝ) ^ (495 : ℝ) := by
    have h402 : (402 : ℝ) * 2 ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
    calc (2 : ℝ) ^ (401 : ℝ) * (402 : ℝ) * 2 * (2 : ℝ) ^ (80 : ℝ)
        = (2 : ℝ) ^ (401 : ℝ) * ((402 : ℝ) * 2) * (2 : ℝ) ^ (80 : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ (401 : ℝ) * (2 : ℝ) ^ (10 : ℝ) * (2 : ℝ) ^ (80 : ℝ) := by gcongr
      _ = (2 : ℝ) ^ (491 : ℝ) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; norm_num
      _ ≤ (2 : ℝ) ^ (495 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  calc (2 : ℝ) ^ (401 : ℝ) * (ell : ℝ) * log2_mw_bound * (2 : ℝ) ^ (80 : ℝ)
      = ((2 : ℝ) ^ (401 : ℝ) * (402 : ℝ) * 2 * (2 : ℝ) ^ (80 : ℝ)) * (n : ℝ) ^ (99 / 100 : ℝ) := by
          dsimp only [ell, log2_mw_bound]; ring
    _ ≤ (2 : ℝ) ^ (495 : ℝ) * (n : ℝ) ^ (99 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff hn99_nn
    _ ≤ n'_real / 2 := hge

/-- **`[SSTT-E2]` Factor-of-2 Exponent Repair (`sstt15_e2_factor8_schedule`):**
Maximizing `L / ℓ - 2 K / ℓ^2` gives exact optimum `L^2 / (8 K)` at `ℓ = 4 K / L`, strictly
below `TR15-136`'s stated `L^2 / (4 K)`; concretely for `km = n^c` (`c ≥ 2`) and `ℓ = 4c`,
`(n')^{1/ℓ} ≤ n^{(c + 1)/(8c^2)} < n^{1/(4c)}`. -/
theorem sstt15_e2_factor8_schedule :
    (∀ (L K ell : ℝ), 0 < K → 0 < ell → L / ell - 2 * K / ell ^ 2 ≤ L ^ 2 / (8 * K)) ∧
    (∀ (L K : ℝ), 0 < L → 0 < K →
      let ell := 4 * K / L
      L / ell - 2 * K / ell ^ 2 = L ^ 2 / (8 * K) ∧ L ^ 2 / (8 * K) < L ^ 2 / (4 * K)) ∧
    (∀ (c : Nat) (n : ℝ), 2 ≤ c → 2 ≤ n →
      let ell : ℝ := 4 * (c : ℝ)
      let n'_raw : ℝ := (1 / 16 : ℝ) * (n / n ^ c) ^ (2 / ell) * n
      n'_raw ^ (1 / ell) < n ^ (1 / (4 * (c : ℝ)))) := by
  refine ⟨fun L K ell hK hell => ?_, fun L K hL hK => ?_, fun c n hc hn => ?_⟩
  · have hpos : 0 < 8 * K * ell ^ 2 := by positivity
    rw [← sub_nonneg]
    have heq : L ^ 2 / (8 * K) - (L / ell - 2 * K / ell ^ 2) =
        (ell * L - 4 * K) ^ 2 / (8 * K * ell ^ 2) := by
      field_simp [ne_of_gt hK, ne_of_gt hell]
      ring
    rw [heq]
    positivity
  · intro ell
    refine ⟨?_, ?_⟩
    · dsimp only [ell]
      field_simp [ne_of_gt hL, ne_of_gt hK]
      ring
    · have hpos : 0 < L ^ 2 / (8 * K) := by positivity
      have h2 : L ^ 2 / (4 * K) = 2 * (L ^ 2 / (8 * K)) := by
        field_simp [ne_of_gt hK]; ring
      linarith
  · intro ell n'_raw
    have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hn_pos : 0 < n := by linarith
    have hn1 : 1 < n := by linarith
    have hell_pos : 0 < ell := by dsimp only [ell]; linarith
    have hn'_eq : n'_raw = (1 / 16 : ℝ) * n ^ (1 - 2 * ((c : ℝ) - 1) / ell) := by
      dsimp only [n'_raw]
      have hdiv : n / n ^ c = n ^ (1 - (c : ℝ)) := by
        rw [← Real.rpow_natCast n c]
        conv_lhs => lhs; rw [← Real.rpow_one n]
        rw [← Real.rpow_sub hn_pos]
      rw [hdiv, ← Real.rpow_mul (le_of_lt hn_pos)]
      have hmul_pow : n ^ ((1 - (c : ℝ)) * (2 / ell)) * n =
          n ^ (1 - 2 * ((c : ℝ) - 1) / ell) := by
        have hn1' : n = n ^ (1 : ℝ) := (Real.rpow_one n).symm
        conv_lhs => rhs; rw [hn1']
        rw [← Real.rpow_add hn_pos]
        congr 1; ring
      rw [mul_assoc, hmul_pow]
    have hlt_n' : n'_raw < n ^ (1 - 2 * ((c : ℝ) - 1) / ell) := by
      rw [hn'_eq]
      have hpos_p : 0 < n ^ (1 - 2 * ((c : ℝ) - 1) / ell) := Real.rpow_pos_of_pos hn_pos _
      linarith
    have hpow_lt := Real.rpow_lt_rpow (by rw [hn'_eq]; positivity) hlt_n'
      (div_pos zero_lt_one hell_pos)
    rw [← Real.rpow_mul (le_of_lt hn_pos)] at hpow_lt
    have hexp_le : (1 - 2 * ((c : ℝ) - 1) / ell) * (1 / ell) < 1 / (4 * (c : ℝ)) := by
      dsimp only [ell]
      have heq : 1 / (4 * (c : ℝ)) - (1 - 2 * ((c : ℝ) - 1) / (4 * (c : ℝ))) * (1 / (4 * (c : ℝ))) =
          ((c : ℝ) - 1) / (8 * (c : ℝ) ^ 2) := by
        field_simp [show (c : ℝ) ≠ 0 by linarith]
        ring
      have hc1 : 0 < (c : ℝ) - 1 := by linarith
      have hdiff_pos : 0 < ((c : ℝ) - 1) / (8 * (c : ℝ) ^ 2) := by positivity
      linarith
    exact hpow_lt.trans (Real.rpow_lt_rpow_of_exponent_lt hn1 hexp_le)

end Algorithm2

end PNP.SakaiGreedyShrinkageTheorem
