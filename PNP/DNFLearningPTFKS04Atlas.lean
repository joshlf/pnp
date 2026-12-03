/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS04DNFLearningAndSharpnessTheorem
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.Depth3ThresholdCircuitCore
import PNP.ThresholdGateRestrictionCore

/-!
# Klivans–Servedio DNF Learning: Four-Pillar Atlas and Published Bridges

This capstone module collects the formalization of Adam R. Klivans and Rocco A. Servedio,
*"Learning DNF in time `2^{Õ(n^{1/3})}`"*, *Journal of Computer and System Sciences*
**68**(2):303–318, 2004 (`doi:10.1016/j.jcss.2003.07.007`), into four pillars and connects it
to the published threshold-circuit and `AC⁰` modules.

1. **`ChebyshevAndDecisionListPTF`**: decision lists of degree-`d` rules are degree-`d` PTFs,
   extended decision lists compose degrees additively, and bounded-width DNFs have PTFs of
   degree `O(√w log s)` via Chebyshev amplification.
2. **`DNFOneThirdPTFDegree`**: every `s`-term DNF on `n ≤ a³` variables has a PTF of degree at
   most `8a(⌊log₂ s⌋ + 1)`, i.e. `O(n^{1/3} log s)`, with the real-valued form
   `8 (n^{1/3} + 1)(log₂ s + 1)` and the polynomial-size form `O(n^{1/3} log n)`.
3. **`DistributionFreePACAndSharpnessLB`**: the VC dimension of degree-`d` PTFs is at most
   `N_d = ∑_{j ≤ d} C(n, j)`; the LP learner over the degree-`d` monomial features PAC-learns
   `s`-term DNFs from `(N_d (n + 1) + ln(1/δ))/ε` samples with `d = 8a(⌊log₂ s⌋ + 1)`; and the
   Minsky–Papert DNF on `4m³` variables needs PTF degree at least `m`, so the degree bound is
   tight up to the logarithmic factor.
4. **`PublishedThresholdAndAC0Bridges`**: published objects fall under the PTF framework.
   * `PNP.AC0ParityLowerBound`: literal-list DNFs convert to the partial-assignment DNFs used
     here without changing the function or increasing the number of terms
     (`ac0DNF_toDNF_eval`), so they inherit the `O(n^{1/3} log s)` bound
     (`ac0_dnf_ptf_degree`).
   * `PNP.ThresholdAndNaturalProofsFrontier`: every `LTFGate` is a degree-`1` PTF
     (`ltfGate_isPTF`).
   * `PNP.ThresholdGateRestrictionCore`: every arbitrary-weight threshold `Gate`, with the values
     of the earlier gates fixed, is a degree-`1` PTF of the circuit inputs
     (`gate_fire_isPTF`).
   * `PNP.Depth3ThresholdCircuitCore`: every majority-type middle gate over bottom `AND`s of
     fan-in at most `d` is a degree-`d` PTF (`midGate_isPTF`).
-/

set_option autoImplicit false

namespace PNP.DNFLearningPTFKS04Atlas

open scoped BigOperators
open PNP.SherstovApproxDegreeDualCore
open PNP.KS04ChebyshevAndDecisionListPTFCore
open PNP.KS04DNFPtFDegreeNOneThirdCore
open PNP.KS04DNFLearningAndSharpnessTheorem

/-! ## Section 1: Bridge to Literal-List DNFs (`PNP.AC0ParityLowerBound`) -/

/-- The partial assignment of a literal-list term: each variable takes the polarity of its first
occurrence. -/
def litTermToTerm {n : ℕ} (t : PNP.AC0ParityLowerBound.Term n) : Term n :=
  fun i => (t.find? fun l => decide (l.var = i)).map (·.pos)

/-- A literal-list term is consistent when no variable occurs with both polarities. -/
def litTermConsistent {n : ℕ} (t : PNP.AC0ParityLowerBound.Term n) : Prop :=
  ∀ l ∈ t, litTermToTerm t l.var = some l.pos

instance {n : ℕ} (t : PNP.AC0ParityLowerBound.Term n) : Decidable (litTermConsistent t) := by
  unfold litTermConsistent
  infer_instance

/-- Convert a literal-list DNF: drop inconsistent (unsatisfiable) terms and convert the rest. -/
def ac0DNFToDNF {n : ℕ} (f : PNP.AC0ParityLowerBound.DNF n) : DNF n :=
  (f.filter fun t => decide (litTermConsistent t)).map litTermToTerm

/-- A literal evaluates to true exactly when its variable has the literal's polarity. -/
theorem literal_eval_eq_true_iff {n : ℕ} (x : Fin n → Bool) (l : PNP.AC0ParityLowerBound.Literal n) :
    PNP.AC0ParityLowerBound.Literal.eval x l = true ↔ x l.var = l.pos := by
  unfold PNP.AC0ParityLowerBound.Literal.eval
  cases hp : l.pos <;> cases hx : x l.var <;> simp

/-- A literal-list term is true exactly when all its literals are true. -/
theorem ac0Term_eval_eq_true_iff {n : ℕ} (x : Fin n → Bool) (t : PNP.AC0ParityLowerBound.Term n) :
    PNP.AC0ParityLowerBound.Term.eval x t = true ↔ ∀ l ∈ t, x l.var = l.pos := by
  unfold PNP.AC0ParityLowerBound.Term.eval
  simp only [List.all_eq_true, literal_eval_eq_true_iff]

/-- A constrained variable of the converted term comes from an actual literal of the term. -/
theorem litTermToTerm_eq_some {n : ℕ} {t : PNP.AC0ParityLowerBound.Term n} {i : Fin n} {b : Bool}
    (h : litTermToTerm t i = some b) : ∃ l ∈ t, l.var = i ∧ l.pos = b := by
  unfold litTermToTerm at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨l, List.mem_of_find?_eq_some hl, by simpa using List.find?_some hl, rfl⟩

/-- Every variable occurring in the term is constrained by the converted term. -/
theorem litTermToTerm_isSome {n : ℕ} {t : PNP.AC0ParityLowerBound.Term n}
    {l : PNP.AC0ParityLowerBound.Literal n} (hl : l ∈ t) : (litTermToTerm t l.var).isSome := by
  unfold litTermToTerm
  rw [Option.isSome_map, List.find?_isSome]
  exact ⟨l, hl, by simp⟩

/-- If a literal-list term is true, its conversion is true. -/
theorem litTermToTerm_eval_of_ac0 {n : ℕ} {t : PNP.AC0ParityLowerBound.Term n}
    {x : Fin n → Bool} (h : PNP.AC0ParityLowerBound.Term.eval x t = true) :
    (litTermToTerm t).eval x = true := by
  rw [ac0Term_eval_eq_true_iff] at h
  simp only [Term.eval, decide_eq_true_eq]
  intro i b hib
  obtain ⟨l, hl, rfl, rfl⟩ := litTermToTerm_eq_some hib
  exact h l hl

/-- A true literal-list term is consistent. -/
theorem litTermConsistent_of_ac0 {n : ℕ} {t : PNP.AC0ParityLowerBound.Term n}
    {x : Fin n → Bool} (h : PNP.AC0ParityLowerBound.Term.eval x t = true) :
    litTermConsistent t := by
  rw [ac0Term_eval_eq_true_iff] at h
  intro l hl
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (litTermToTerm_isSome hl)
  obtain ⟨l', hl', hvar, hpos⟩ := litTermToTerm_eq_some hb
  rw [hb, ← hpos, ← h l' hl', hvar, h l hl]

/-- For a consistent term, truth of the conversion implies truth of the literal-list term. -/
theorem ac0_of_litTermToTerm_eval {n : ℕ} {t : PNP.AC0ParityLowerBound.Term n}
    (hc : litTermConsistent t) {x : Fin n → Bool} (h : (litTermToTerm t).eval x = true) :
    PNP.AC0ParityLowerBound.Term.eval x t = true := by
  rw [ac0Term_eval_eq_true_iff]
  simp only [Term.eval, decide_eq_true_eq] at h
  exact fun l hl => h l.var l.pos (hc l hl)

/-- **Conversion preserves the function (`ac0DNF_toDNF_eval`).** -/
theorem ac0DNF_toDNF_eval {n : ℕ} (f : PNP.AC0ParityLowerBound.DNF n) (x : Fin n → Bool) :
    (ac0DNFToDNF f).eval x = PNP.AC0ParityLowerBound.DNF.eval x f := by
  apply Bool.eq_iff_iff.mpr
  rw [DNF.eval_eq_true_iff]
  unfold PNP.AC0ParityLowerBound.DNF.eval ac0DNFToDNF
  simp only [List.any_eq_true, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨T, ⟨t, ⟨ht, hc⟩, rfl⟩, hT⟩
    exact ⟨t, ht, ac0_of_litTermToTerm_eval hc hT⟩
  · rintro ⟨t, ht, hT⟩
    exact ⟨litTermToTerm t, ⟨t, ⟨ht, litTermConsistent_of_ac0 hT⟩, rfl⟩,
      litTermToTerm_eval_of_ac0 hT⟩

/-- Conversion does not increase the number of terms. -/
theorem ac0DNF_toDNF_length {n : ℕ} (f : PNP.AC0ParityLowerBound.DNF n) :
    (ac0DNFToDNF f).length ≤ f.length := by
  unfold ac0DNFToDNF
  rw [List.length_map]
  exact List.length_filter_le _ _

/-- **Published DNFs inherit the Klivans–Servedio bound (`ac0_dnf_ptf_degree`).** Every
literal-list DNF of `PNP.AC0ParityLowerBound` over `n ≤ a³` variables (`a ≥ 1`) with at most `s`
terms has a PTF of degree at most `8a(⌊log₂ s⌋ + 1)`. -/
theorem ac0_dnf_ptf_degree {n s a : ℕ} (ha : 1 ≤ a) (hna : n ≤ a ^ 3)
    (f : PNP.AC0ParityLowerBound.DNF n) (hs : f.length ≤ s) :
    IsPTF (fun x => PNP.AC0ParityLowerBound.DNF.eval x f) (8 * a * (Nat.log 2 s + 1)) :=
  (ks04_dnf_ptf_degree_cube_root ha hna (ac0DNFToDNF f)
    ((ac0DNF_toDNF_length f).trans hs)).congr fun x => ac0DNF_toDNF_eval f x

/-! ## Section 2: Bridges to Published Threshold Gates -/

/-- `intSum` of `PNP.ThresholdAndNaturalProofsFrontier` is the list sum. -/
theorem intSum_cast {α : Type} (l : List α) (f : α → ℤ) :
    ((PNP.ThresholdAndNaturalProofsFrontier.intSum l f : ℤ) : ℝ) =
      (l.map fun a => (f a : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- An integer weighted sum `(∑ᵢ [xᵢ] wᵢ : ℝ)` over `finRange n` has degree `1`. -/
theorem weightedSum_mem {n : ℕ} (w : Fin n → ℤ) :
    (fun x : Fin n → Bool => ((PNP.ThresholdAndNaturalProofsFrontier.intSum (List.finRange n)
      (fun i => if x i then w i else 0) : ℤ) : ℝ)) ∈ polySubmodule n 1 := by
  have heq : (fun x : Fin n → Bool => ((PNP.ThresholdAndNaturalProofsFrontier.intSum
      (List.finRange n) (fun i => if x i then w i else 0) : ℤ) : ℝ)) =
      fun x => ((List.finRange n).map fun i => (w i : ℝ) * bit (x i)).sum := by
    funext x
    rw [intSum_cast]
    congr 1
    exact List.map_congr_left fun i _ => by cases x i <;> simp [bit]
  rw [heq]
  exact list_sum_mem _ (fun i x => (w i : ℝ) * bit (x i)) fun i _ => smul_mem' _ (var_mem i)

/-- **Linear threshold gates are degree-`1` PTFs (`ltfGate_isPTF`).** -/
theorem ltfGate_isPTF {n : ℕ} (g : PNP.ThresholdAndNaturalProofsFrontier.LTFGate n) :
    IsPTF g.eval 1 := by
  refine ⟨fun x => (g.weightedSum x : ℝ) - g.threshold + 1 / 2,
    add_mem' (sub_mem' (weightedSum_mem g.weights) (const_mem n 1 _)) (const_mem n 1 _),
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h : g.threshold ≤ g.weightedSum x := by
      simpa [PNP.ThresholdAndNaturalProofsFrontier.LTFGate.eval] using hx
    have h' : (g.threshold : ℝ) ≤ g.weightedSum x := by exact_mod_cast h
    show 0 < (g.weightedSum x : ℝ) - g.threshold + 1 / 2
    linarith
  · have h : g.weightedSum x + 1 ≤ g.threshold := by
      have : ¬ g.threshold ≤ g.weightedSum x := by
        simpa [PNP.ThresholdAndNaturalProofsFrontier.LTFGate.eval] using hx
      omega
    have h' : (g.weightedSum x : ℝ) + 1 ≤ g.threshold := by exact_mod_cast h
    show (g.weightedSum x : ℝ) - g.threshold + 1 / 2 < 0
    linarith

/-- The weighted sum of a published threshold gate, with earlier gate values fixed, has degree `1`
in the circuit inputs. -/
theorem wsum_mem {n : ℕ} (vals : List Bool) (ws : List (PNP.ThresholdGateRestrictionCore.Src n × ℤ)) :
    (fun x : Fin n → Bool => ((PNP.ThresholdGateRestrictionCore.wsum
      (PNP.ThresholdGateRestrictionCore.srcVal x vals) ws : ℤ) : ℝ)) ∈ polySubmodule n 1 := by
  induction ws with
  | nil => simpa using const_mem n 1 0
  | cons p ps ih =>
    obtain ⟨s, w⟩ := p
    cases s with
    | input i =>
      have heq : (fun x : Fin n → Bool => ((PNP.ThresholdGateRestrictionCore.wsum
          (PNP.ThresholdGateRestrictionCore.srcVal x vals)
          ((PNP.ThresholdGateRestrictionCore.Src.input i, w) :: ps) : ℤ) : ℝ)) =
          fun x => (w : ℝ) * bit (x i) + ((PNP.ThresholdGateRestrictionCore.wsum
            (PNP.ThresholdGateRestrictionCore.srcVal x vals) ps : ℤ) : ℝ) := by
        funext x
        cases hx : x i <;> simp [PNP.ThresholdGateRestrictionCore.srcVal, hx, bit]
      rw [heq]
      exact add_mem' (smul_mem' _ (var_mem i)) ih
    | gate j =>
      have heq : (fun x : Fin n → Bool => ((PNP.ThresholdGateRestrictionCore.wsum
          (PNP.ThresholdGateRestrictionCore.srcVal x vals)
          ((PNP.ThresholdGateRestrictionCore.Src.gate j, w) :: ps) : ℤ) : ℝ)) =
          fun x => ((if vals.getD j false then w else 0 : ℤ) : ℝ) +
            ((PNP.ThresholdGateRestrictionCore.wsum
              (PNP.ThresholdGateRestrictionCore.srcVal x vals) ps : ℤ) : ℝ) := by
        funext x
        simp [PNP.ThresholdGateRestrictionCore.srcVal]
      rw [heq]
      exact add_mem' (const_mem n 1 _) ih

/-- **Arbitrary-weight threshold gates are degree-`1` PTFs (`gate_fire_isPTF`).** For every
gate `g` of `PNP.ThresholdGateRestrictionCore` and every fixed list `vals` of earlier gate
values, `x ↦ g.fire (srcVal x vals)` is a degree-`1` PTF of the circuit inputs. -/
theorem gate_fire_isPTF {n : ℕ} (g : PNP.ThresholdGateRestrictionCore.Gate n) (vals : List Bool) :
    IsPTF (fun x => g.fire (PNP.ThresholdGateRestrictionCore.srcVal x vals)) 1 := by
  refine ⟨fun x => ((PNP.ThresholdGateRestrictionCore.wsum
      (PNP.ThresholdGateRestrictionCore.srcVal x vals) g.wires : ℤ) : ℝ) - g.thr + 1 / 2,
    add_mem' (sub_mem' (wsum_mem vals g.wires) (const_mem n 1 _)) (const_mem n 1 _),
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h : g.thr ≤ PNP.ThresholdGateRestrictionCore.wsum
        (PNP.ThresholdGateRestrictionCore.srcVal x vals) g.wires := by
      simpa [PNP.ThresholdGateRestrictionCore.Gate.fire] using hx
    have h' : (g.thr : ℝ) ≤ ((PNP.ThresholdGateRestrictionCore.wsum
        (PNP.ThresholdGateRestrictionCore.srcVal x vals) g.wires : ℤ) : ℝ) := by exact_mod_cast h
    show 0 < ((PNP.ThresholdGateRestrictionCore.wsum
      (PNP.ThresholdGateRestrictionCore.srcVal x vals) g.wires : ℤ) : ℝ) - g.thr + 1 / 2
    linarith
  · have h : PNP.ThresholdGateRestrictionCore.wsum
        (PNP.ThresholdGateRestrictionCore.srcVal x vals) g.wires + 1 ≤ g.thr := by
      have : ¬ g.thr ≤ PNP.ThresholdGateRestrictionCore.wsum
          (PNP.ThresholdGateRestrictionCore.srcVal x vals) g.wires := by
        simpa [PNP.ThresholdGateRestrictionCore.Gate.fire] using hx
      omega
    have h' : ((PNP.ThresholdGateRestrictionCore.wsum
        (PNP.ThresholdGateRestrictionCore.srcVal x vals) g.wires : ℤ) : ℝ) + 1 ≤ g.thr := by
      exact_mod_cast h
    show ((PNP.ThresholdGateRestrictionCore.wsum
      (PNP.ThresholdGateRestrictionCore.srcVal x vals) g.wires : ℤ) : ℝ) - g.thr + 1 / 2 < 0
    linarith

/-- The `{0,1}` value of a published literal: `[x v = pol]`. -/
def litBit {n : ℕ} (l : PNP.Depth3ThresholdCircuitCore.Lit (Fin n)) (x : Fin n → Bool) : ℝ :=
  if l.pol then bit (x l.var) else 1 - bit (x l.var)

/-- `litBit` is the indicator of the literal. -/
theorem litBit_eq {n : ℕ} (l : PNP.Depth3ThresholdCircuitCore.Lit (Fin n)) (x : Fin n → Bool) :
    litBit l x = bit (l.eval x) := by
  unfold litBit PNP.Depth3ThresholdCircuitCore.Lit.eval
  cases hp : l.pol <;> cases hx : x l.var <;> simp [bit]

/-- The indicator of a published bottom `AND` gate has degree at most its fan-in. -/
theorem andGate_bit_mem {n : ℕ} (A : PNP.Depth3ThresholdCircuitCore.AndGate (Fin n)) :
    (fun x => bit (A.eval x)) ∈ polySubmodule n A.length := by
  induction A with
  | nil =>
    have heq : (fun x : Fin n → Bool => bit (PNP.Depth3ThresholdCircuitCore.AndGate.eval
        ([] : PNP.Depth3ThresholdCircuitCore.AndGate (Fin n)) x)) = fun _ => (1 : ℝ) := by
      funext x; simp [PNP.Depth3ThresholdCircuitCore.AndGate.eval, bit]
    rw [heq]; exact const_mem n _ 1
  | cons l A ih =>
    have heq : (fun x => bit (PNP.Depth3ThresholdCircuitCore.AndGate.eval (l :: A) x)) =
        fun x => litBit l x * bit (PNP.Depth3ThresholdCircuitCore.AndGate.eval A x) := by
      funext x
      rw [litBit_eq]
      simp only [PNP.Depth3ThresholdCircuitCore.AndGate.eval, List.all_cons]
      cases l.eval x <;> cases A.all (fun l => l.eval x) <;> simp [bit]
    rw [heq, List.length_cons, Nat.add_comm]
    refine mul_mem' ?_ ih
    unfold litBit
    cases l.pol
    · exact sub_mem' (const_mem n 1 1) (var_mem l.var)
    · exact var_mem l.var

/-- **Majority-of-`AND`s gates are low-degree PTFs (`midGate_isPTF`).** A majority-type middle
gate of `PNP.Depth3ThresholdCircuitCore` whose bottom `AND` gates have fan-in at most `d` is a
degree-`d` PTF. -/
theorem midGate_isPTF {n d : ℕ} (g : PNP.Depth3ThresholdCircuitCore.MidGate (Fin n))
    (hmaj : g.IsMaj) (hd : ∀ i, (g.ands i).length ≤ d) : IsPTF g.eval d := by
  classical
  obtain ⟨t, ht⟩ := hmaj
  have hcount : ∀ x, (g.count x : ℝ) = ∑ i, bit ((g.ands i).eval x) := by
    intro x
    unfold PNP.Depth3ThresholdCircuitCore.MidGate.count
    rw [← Finset.sum_boole]
    exact Finset.sum_congr rfl fun i _ => by cases (g.ands i).eval x <;> simp [bit]
  refine ⟨fun x => ∑ i, bit ((g.ands i).eval x) - t + 1 / 2,
    add_mem' (sub_mem' (finset_sum_mem _ _ fun i _ =>
      polySubmodule_mono (hd i) (andGate_bit_mem (g.ands i))) (const_mem n d _)) (const_mem n d _),
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h : t ≤ g.count x := by
      simpa [PNP.Depth3ThresholdCircuitCore.MidGate.eval, ht] using hx
    have h' : (t : ℝ) ≤ g.count x := by exact_mod_cast h
    rw [hcount] at h'
    show 0 < ∑ i, bit ((g.ands i).eval x) - t + 1 / 2
    linarith
  · have h : g.count x + 1 ≤ t := by
      have : ¬ t ≤ g.count x := by
        simpa [PNP.Depth3ThresholdCircuitCore.MidGate.eval, ht] using hx
      omega
    have h' : (g.count x : ℝ) + 1 ≤ t := by exact_mod_cast h
    rw [hcount] at h'
    show ∑ i, bit ((g.ands i).eval x) - t + 1 / 2 < 0
    linarith

/-! ## Section 3: The Four Pillars -/

/-- **Pillar 1 (`ChebyshevAndDecisionListPTF`).** Decision lists of degree-`d` rules are
degree-`d` PTFs; extended decision lists with degree-`r` conditions and degree-`d` PTF outputs
are degree-`(r + d)` PTFs; DNFs with `s` terms of width `≤ w` have PTF degree
`2(⌊log₂ s⌋ + 1)(⌊√(2w)⌋ + 1)`; and `T_r(1 + δ) ≥ 1 + r² δ`. -/
def ChebyshevAndDecisionListPTF : Prop :=
  (∀ (n d : ℕ) (L : List (DLRule n)) (b : Bool),
      (∀ r ∈ L, (fun x => bit (r.cond x)) ∈ polySubmodule n d) →
        IsPTF (DecisionList.eval L b) d) ∧
    (∀ (n r d : ℕ) (L : List (XDLRule n)) (g : (Fin n → Bool) → Bool),
      (∀ R ∈ L, (fun x => bit (R.cond x)) ∈ polySubmodule n r) → (∀ R ∈ L, IsPTF R.out d) →
        IsPTF g d → IsPTF (XDecisionList.eval L g) (r + d)) ∧
    (∀ (n w s : ℕ) (f : DNF n), 1 ≤ w → f.WidthLe w → f.length ≤ s →
      IsPTF f.eval (2 * (Nat.log 2 s + 1) * (Nat.sqrt (2 * w) + 1))) ∧
    (∀ (δ : ℝ), 0 ≤ δ → ∀ r : ℕ, 1 + (r : ℝ) ^ 2 * δ ≤ (cheb r).eval (1 + δ))

/-- Pillar 1 holds. -/
theorem chebyshevAndDecisionListPTF : ChebyshevAndDecisionListPTF :=
  ⟨fun _ _ L b h => decisionList_to_ptf L b h,
    fun _ _ _ L g hc ho hg => extendedDecisionList_to_ptf L g hc ho hg,
    fun _ _ _ f hw hwidth hs => chebyshev_bounded_width_dnf_ptf f hw hwidth hs,
    fun _ hδ r => chebyshev_T_growth hδ r⟩

/-- **Pillar 2 (`DNFOneThirdPTFDegree`).** The Klivans–Servedio `O(n^{1/3} log s)` theorem in its
natural-number, real, and polynomial-size forms. -/
def DNFOneThirdPTFDegree : Prop :=
  (∀ (n s a : ℕ), 1 ≤ a → n ≤ a ^ 3 → ∀ f : DNF n, f.length ≤ s →
      IsPTF f.eval (8 * a * (Nat.log 2 s + 1))) ∧
    (∀ (n s : ℕ), 1 ≤ s → ∀ f : DNF n, f.length ≤ s → ∃ d : ℕ, IsPTF f.eval d ∧
      (d : ℝ) ≤ 8 * ((n : ℝ) ^ ((1 : ℝ) / 3) + 1) * (Real.logb 2 s + 1)) ∧
    (∀ (n s c a : ℕ), 1 ≤ n → 1 ≤ a → n ≤ a ^ 3 → s ≤ n ^ c → ∀ f : DNF n, f.length ≤ s →
      IsPTF f.eval (8 * a * (c * (Nat.log 2 n + 1) + 1)))

/-- Pillar 2 holds. -/
theorem dnfOneThirdPTFDegree : DNFOneThirdPTFDegree :=
  ⟨fun _ _ _ ha hna f hs => ks04_dnf_ptf_degree_cube_root ha hna f hs,
    fun _ _ hs1 f hs => ks04_dnf_ptf_degree_one_third hs1 f hs,
    fun _ _ _ _ hn ha hna hsc f hs => ks04_polysize_dnf_ptf_degree hn ha hna hsc f hs⟩

/-- **Pillar 3 (`DistributionFreePACAndSharpnessLB`).** `VC(PTF_d) ≤ N_d`, `N_d ≤ (n + 1)^d`,
the LP learner PAC-learns `s`-term DNFs from `(N_d (n + 1) + ln(1/δ))/ε` samples with
`d = 8a(⌊log₂ s⌋ + 1)`, and the Minsky–Papert DNF needs PTF degree `≥ m` while having one of
degree `≤ 16m(⌊log₂ m⌋ + 1)`. -/
def DistributionFreePACAndSharpnessLB : Prop :=
  (∀ n d : ℕ, ptfVCDim n d ≤ numFeatures n d) ∧
    (∀ n d : ℕ, numFeatures n d ≤ (n + 1) ^ d) ∧
    (∀ (n s a m : ℕ), 1 ≤ a → n ≤ a ^ 3 → ∀ f : DNF n, f.length ≤ s → ∀ (D : CubeDist n)
      (ε δ : ℝ), 0 < ε → 0 < δ →
      ((numFeatures n (8 * a * (Nat.log 2 s + 1)) : ℝ) * (n + 1) + Real.log (1 / δ)) / ε ≤ m →
      ∀ A : (Fin m → Fin n → Bool) → Finset (Fin n) → ℝ,
        (∀ S, LPFeasible (8 * a * (Nat.log 2 s + 1)) S (fun j => f.eval (S j)) (A S)) →
          sampleProb D m
            (fun S => ε < err D (lpHyp n (8 * a * (Nat.log 2 s + 1)) (A S)) f.eval) ≤ δ) ∧
    (∀ m : ℕ, 1 ≤ m → (∀ d, IsPTF (mpDNF m).eval d → m ≤ d) ∧
      IsPTF (mpDNF m).eval (16 * m * (Nat.log 2 m + 1)))

/-- Pillar 3 holds. -/
theorem distributionFreePACAndSharpnessLB : DistributionFreePACAndSharpnessLB := by
  unfold DistributionFreePACAndSharpnessLB
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n d
    exact ptfVCDim_le n d
  · intro n d
    exact numFeatures_le n d
  · intro n s a m ha hna f hs D ε δ hε hδ hm A hA
    exact (ks04_dnf_pac_learning ha hna f hs D hε hδ hm).2 A hA
  · intro m hm
    exact ⟨(ks04_sharpness hm).1, (ks04_sharpness hm).2.1⟩

/-- **Pillar 4 (`PublishedThresholdAndAC0Bridges`).** Published literal-list DNFs inherit the
`O(n^{1/3} log s)` bound; published `LTFGate`s and restricted threshold `Gate`s are degree-`1`
PTFs; published majority-of-`AND_d` gates are degree-`d` PTFs; and `IsPTF` coincides with the
published `HasThresholdDegLe`. -/
def PublishedThresholdAndAC0Bridges : Prop :=
  (∀ (n s a : ℕ), 1 ≤ a → n ≤ a ^ 3 → ∀ f : PNP.AC0ParityLowerBound.DNF n, f.length ≤ s →
      IsPTF (fun x => PNP.AC0ParityLowerBound.DNF.eval x f) (8 * a * (Nat.log 2 s + 1))) ∧
    (∀ (n : ℕ) (g : PNP.ThresholdAndNaturalProofsFrontier.LTFGate n), IsPTF g.eval 1) ∧
    (∀ (n : ℕ) (g : PNP.ThresholdGateRestrictionCore.Gate n) (vals : List Bool),
      IsPTF (fun x => g.fire (PNP.ThresholdGateRestrictionCore.srcVal x vals)) 1) ∧
    (∀ (n d : ℕ) (g : PNP.Depth3ThresholdCircuitCore.MidGate (Fin n)), g.IsMaj →
      (∀ i, (g.ands i).length ≤ d) → IsPTF g.eval d) ∧
    (∀ (n d : ℕ) (f : (Fin n → Bool) → Bool), IsPTF f d ↔ HasThresholdDegLe (sgnFn f) d)

/-- Pillar 4 holds. -/
theorem publishedThresholdAndAC0Bridges : PublishedThresholdAndAC0Bridges :=
  ⟨fun _ _ _ ha hna f hs => ac0_dnf_ptf_degree ha hna f hs,
    fun _ g => ltfGate_isPTF g,
    fun _ g vals => gate_fire_isPTF g vals,
    fun _ _ g hmaj hd => midGate_isPTF g hmaj hd,
    fun _ _ f => isPTF_iff_hasThresholdDegLe f⟩

/-- **The Klivans–Servedio atlas (`ks04_dnf_learning_atlas`).** All four pillars hold. -/
theorem ks04_dnf_learning_atlas :
    ChebyshevAndDecisionListPTF ∧ DNFOneThirdPTFDegree ∧ DistributionFreePACAndSharpnessLB ∧
      PublishedThresholdAndAC0Bridges :=
  ⟨chebyshevAndDecisionListPTF, dnfOneThirdPTFDegree, distributionFreePACAndSharpnessLB,
    publishedThresholdAndAC0Bridges⟩

end PNP.DNFLearningPTFKS04Atlas
