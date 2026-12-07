/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BunThalerAC0ApproxDegreeLB
import PNP.Depth3TC0AndPRFFrontier

/-!
# Bun–Thaler Approximate-Degree Dual Lower-Bound & Circuit Complexity Atlas

This atlas unifies the four pillars of the approximate-degree dual formalization and connects them
into the circuit-complexity, polynomial-method, and natural-proofs modules:

1. **Concrete Depth-2 `AC^0` & Unit-Weight `TC^0` Realizations of `AND_m ∘ OR_n`:**
   - Bridges `Word := List Bool` and `Assignment n := Fin n → Bool` via `wordToAssign` and
     `assignToWord`.
   - Constructs explicit well-formed depth-`≤ 2` circuits `andOrAC0Circuit N m n` (`AC0Circuit`)
     and `andOrTC0Circuit N m n` (`TC0Circuit`, `maxAbsWeight ≤ 1`) of linear gate count
     `m * n + m + 1`, proving exact agreement with `andOrBool m n (wordToAssign (m * n) x)`.
   - Exhibits the balanced language `balancedAndOrPrefix` (which restricts at every square
     length `N = n^2` to `AND_n ∘ OR_n`) in both `InAC0_3` (`depth ≤ 2`) and `InTC0` (`depth ≤ 2`,
     `maxAbsWeight ≤ 1`), while possessing approximate degree `Ω(n) = Ω(√N)`.
2. **Exact Bridges to `PARITY ∉ AC^0[3]`, `F_2` Exact Degree, & Depth-3 `TC^0` Natural Proofs:**
   - Proves exact word equivalence `parityWord x = parityBool n (wordToAssign n x)` on all
     `n`-bit words, contrasting `PARITY ∉ AC^0[3]` (`parity_separates_TC0_from_AC0_3`) against
     `balancedAndOrPrefix ∈ AC^0[3]` (`deg_{1/3} = Ω(√N)`).
   - Connects `andBool`/`orBool` to `WilliamsPolynomialMethod.andAll`/`orAll`, contrasting the
     exact `F_2` degree-`n` obstruction (`andAll_unique_degree_n`, `orAll_unique_degree_n`) with the
     quadratic real approximate-degree collapse `Θ(√n)` (`orBool_tight_theta_sqrt`).
   - Contrasts depth-2 `AC^0 ∩ TC^0` membership of `AND_n ∘ OR_n` with the sharp depth-3 `TC^0`
     Razborov–Rudich natural-proofs barrier (`no_natural_proof_against_depth3_tc0_under_prf`).
3. **Grand Synthesis Theorem (`bun_thaler_dual_approxDeg_grand_atlas`):**
   Packages LP strong duality (`approxDegGt_iff_exists_dual`), multiplicative dual block
   composition (`dualBlockCompose`), closed-form Lagrange duals (`explicitORDual`,
   `explicitANDDual`), tight `Θ(√n)` Chebyshev & Markov endpoint bounds, unconditional
   `deg_ε(AND_m ∘ OR_n) = Ω(√(m n))`, `PTF` vs. `approxDeg` polynomial separation, multi-level
   `DualChain` bounds, and all published circuit-complexity bridges.

## References

- Mark Bun and Justin Thaler (2015), *Dual lower bounds for approximate degree and
  Markov–Bernstein inequalities*, *Information and Computation* 243:2–25.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DualApproxDegreeBunThalerAtlas

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.AC0ParityLowerBound (AC0GateOp AC0Circuit ac0EvalGates ac0Depths ac0GateDepth
  parityWord parityWord_nil parityWord_cons parity_ac0_lower_bound)
open PNP.ThresholdAndNaturalProofsFrontier (TC0GateOp TC0Circuit tc0EvalGates tc0Depths
  tc0GateDepth ltfWireSum intSum intSum_nil intSum_cons InTC0 InAC0_3 parity_separates_TC0_from_AC0_3
  parityTC0Circuit)
open PNP.Depth3TC0AndPRFFrontier (TC0Depth3PRF UsefulAgainstDepth3TC0
  no_natural_proof_against_depth3_tc0_under_prf)
open PNP.WilliamsPolynomialMethod (F2Poly andAll orAll maskToWord maskToWord_length
  andAll_eq_word_all andAll_unique_degree_n orAll_unique_degree_n HasDegreeAtMost)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.NaturalProofsBarrier (TruthTableProperty ConstructiveProperty LargeDensity)
open PNP.BunThalerDualCompositionCore
open PNP.BunThalerAndOrDualConstruction
open PNP.BunThalerAC0ApproxDegreeLB

/-- Binary input word type `List Bool`, matching `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Explicit Depth-2 `AC^0` & Unit-Weight `TC^0` Realizations of `AND_m ∘ OR_n` -/

/-- Converts a `Word` into an `Assignment n` via zero-padded bit lookup. -/
def wordToAssign (n : Nat) (x : Word) : Assignment n :=
  fun i => PNP.OracleCircuit.lookup x i.val

/-- Converts an `Assignment n` into a `Word` of exact length `n`. -/
def assignToWord {n : Nat} (a : Assignment n) : Word :=
  (List.finRange n).map a

/-- `assignToWord a` always has length `n`. -/
theorem assignToWord_length {n : Nat} (a : Assignment n) :
    (assignToWord a).length = n := by
  simp [assignToWord]

/-- `wordToAssign n` is a left inverse to `assignToWord`. -/
theorem wordToAssign_assignToWord {n : Nat} (a : Assignment n) :
    wordToAssign n (assignToWord a) = a := by
  ext i
  dsimp only [wordToAssign, assignToWord, PNP.OracleCircuit.lookup]
  have hil : i.val < ((List.finRange n).map a).length := by simp
  rw [List.getElem?_eq_getElem hil, Option.getD_some, List.getElem_map, List.getElem_finRange]
  rfl

/-- Word-level `AND_m ∘ OR_n` predicate taking the first `m * n` bits via `wordToAssign`. -/
def andOrWord (m n : Nat) (x : Word) : Bool :=
  andOrBool m n (wordToAssign (m * n) x)

/-- Balanced word language evaluating `AND_k ∘ OR_k` on the first `k^2` bits where
`k = Nat.sqrt x.length`. -/
def balancedAndOrPrefix (x : Word) : Bool :=
  let k := Nat.sqrt x.length
  andOrWord k k x

private theorem nat_sqrt_mul_self (k : Nat) : Nat.sqrt (k * k) = k := by
  have hle : Nat.sqrt (k * k) * Nat.sqrt (k * k) ≤ k * k := Nat.sqrt_le (k * k)
  have hlt : k * k < (Nat.sqrt (k * k) + 1) * (Nat.sqrt (k * k) + 1) := by
    simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (k * k)
  have h1 : Nat.sqrt (k * k) ≤ k := by nlinarith
  have h2 : k < Nat.sqrt (k * k) + 1 := by nlinarith
  omega

/-- On every word of square length `n * n`, `balancedAndOrPrefix x = andOrWord n n x`. -/
theorem balancedAndOrPrefix_eq_square (n : Nat) {x : Word} (hx : x.length = n * n) :
    balancedAndOrPrefix x = andOrWord n n x := by
  dsimp only [balancedAndOrPrefix]
  rw [hx, nat_sqrt_mul_self n]

private theorem foldl_max_fun_le {α : Type} (l : List α) (f : α → Nat) (init d : Nat)
    (hi : init ≤ d) (hl : ∀ x ∈ l, f x ≤ d) :
    l.foldl (fun acc x => max acc (f x)) init ≤ d := by
  induction l generalizing init with
  | nil => exact hi
  | cons a l ih =>
      simp only [List.foldl_cons]
      exact ih _ (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩)
        (fun b hb => hl b (List.mem_cons_of_mem a hb))

private theorem ac0EvalGates_append (x : Word) (gs₁ gs₂ : List AC0GateOp) (prev : List Bool) :
    ac0EvalGates x (gs₁ ++ gs₂) prev = ac0EvalGates x gs₂ (ac0EvalGates x gs₁ prev) :=
  List.foldl_append

private theorem ac0EvalGates_length (x : Word) (gs : List AC0GateOp) (prev : List Bool) :
    (ac0EvalGates x gs prev).length = prev.length + gs.length := by
  unfold ac0EvalGates
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem ac0EvalGates_inputs (x : Word) (k : Nat) :
    ac0EvalGates x ((List.range k).map AC0GateOp.input) [] =
      (List.range k).map (PNP.OracleCircuit.lookup x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, ac0EvalGates_append, ih,
        List.map_append]
      rfl

private theorem ac0Depths_append (gs₁ gs₂ : List AC0GateOp) :
    ac0Depths (gs₁ ++ gs₂) = gs₂.foldl (fun ds g => ds ++ [ac0GateDepth ds g]) (ac0Depths gs₁) :=
  List.foldl_append

private theorem ac0Depths_length (gs : List AC0GateOp) : (ac0Depths gs).length = gs.length := by
  unfold ac0Depths
  suffices h : ∀ (l : List AC0GateOp) (ds : List Nat),
      (l.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds).length = ds.length + l.length by
    have h1 := h gs []
    rwa [List.length_nil, Nat.zero_add] at h1
  intro l
  induction l with
  | nil => intro ds; rfl
  | cons g gs ih =>
      intro ds
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem ac0Depths_inputs (k : Nat) :
    ac0Depths ((List.range k).map AC0GateOp.input) = List.replicate k 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, ac0Depths_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, ac0GateDepth, List.replicate_succ']

private theorem getElem_append3 {α : Type} (a b c : List α) (i : Nat)
    (hi : i < (a ++ b ++ c).length) :
    let abc := a ++ b ++ c
    (i < a.length → ∃ ha : i < a.length, abc[i]'hi = a[i]'ha) ∧
    (a.length ≤ i → i < a.length + b.length →
      ∃ hb : i - a.length < b.length, abc[i]'hi = b[i - a.length]'hb) ∧
    (a.length + b.length ≤ i →
      ∃ hc : i - (a.length + b.length) < c.length, abc[i]'hi = c[i - (a.length + b.length)]'hc) := by
  have hab : (a ++ b).length = a.length + b.length := List.length_append
  refine ⟨fun h => ⟨h, by rw [List.getElem_append_left (by omega), List.getElem_append_left h]⟩,
    fun h1 h2 => ⟨by omega, by rw [List.getElem_append_left (by omega), List.getElem_append_right h1]⟩,
    fun h1 => ⟨by simp only [List.length_append] at hi; omega, by
      rw [List.getElem_append_right (by rw [hab]; exact h1)]
      congr 1; rw [hab]⟩⟩

/-- Bottom `OR_n` gate list of `andOrAC0Circuit`: `m` unbounded-fan-in `orGate`s referencing
wires `(finProdFinEquiv (i, j)).val < m * n`. -/
def andOrBottomAC0Gates (m n : Nat) : List AC0GateOp :=
  (List.finRange m).map fun i : Fin m =>
    AC0GateOp.orGate ((List.finRange n).map fun j : Fin n => (finProdFinEquiv (i, j)).val)

/-- Explicit depth-`≤ 2`, linear-size `AC0Circuit` with `N` input variables computing `andOrWord m n`
whenever `m * n ≤ N`. -/
def andOrAC0Circuit (N m n : Nat) : AC0Circuit :=
  { varCount := N
    gates := (List.range (m * n)).map AC0GateOp.input ++
      andOrBottomAC0Gates m n ++
      [AC0GateOp.andGate ((List.range m).map fun i => m * n + i)]
    output := m * n + m }

private theorem andOrBottomAC0Gates_length (m n : Nat) :
    (andOrBottomAC0Gates m n).length = m := by
  simp [andOrBottomAC0Gates]

/-- `andOrAC0Circuit N m n` is well-formed whenever `m * n ≤ N`. -/
theorem andOrAC0Circuit_wellFormed (N m n : Nat) (hmn : m * n ≤ N) :
    (andOrAC0Circuit N m n).WellFormed := by
  refine ⟨by simp only [andOrAC0Circuit, List.length_append, List.length_map, List.length_range,
    andOrBottomAC0Gates_length, List.length_singleton]; omega, fun ⟨idx, hidx⟩ => ?_⟩
  unfold andOrAC0Circuit at hidx ⊢
  obtain ⟨h1, h2, h3⟩ := getElem_append3
    ((List.range (m * n)).map AC0GateOp.input)
    (andOrBottomAC0Gates m n)
    [AC0GateOp.andGate ((List.range m).map fun i => m * n + i)] idx hidx
  have hinp_len : ((List.range (m * n)).map AC0GateOp.input).length = m * n := by simp
  by_cases hin : idx < m * n
  · obtain ⟨_, hget⟩ := h1 (by rw [hinp_len]; exact hin)
    rw [hget]
    simp only [List.getElem_map, List.getElem_range, AC0GateOp.valid, decide_eq_true_eq]
    omega
  · by_cases hbot : idx < m * n + m
    · obtain ⟨hb, hget⟩ := h2 (by rw [hinp_len]; exact Nat.le_of_not_lt hin)
        (by rw [hinp_len, andOrBottomAC0Gates_length]; exact hbot)
      rw [hget]
      have hmem := List.getElem_mem hb
      dsimp only [andOrBottomAC0Gates] at hmem ⊢
      obtain ⟨i, _, heq⟩ := List.mem_map.mp hmem
      rw [← heq]
      simp only [AC0GateOp.valid, List.all_eq_true, List.mem_map, decide_eq_true_eq]
      rintro _ ⟨j, _, rfl⟩
      have hlt := (finProdFinEquiv (i, j)).isLt
      omega
    · obtain ⟨hc, hget⟩ := h3 (by rw [hinp_len, andOrBottomAC0Gates_length]; exact Nat.le_of_not_lt hbot)
      have hcz : idx - (((List.range (m * n)).map AC0GateOp.input).length +
          (andOrBottomAC0Gates m n).length) = 0 := by
        simp only [List.length_singleton] at hc
        omega
      rw [hget]
      simp only [hcz, List.getElem_cons_zero, AC0GateOp.valid, List.all_eq_true, List.mem_map,
        List.mem_range, decide_eq_true_eq]
      rintro _ ⟨i, hi, rfl⟩
      omega

private theorem ac0Depths_inputs_or_layer (k : Nat) (gs : List AC0GateOp)
    (hgs : ∀ g ∈ gs, ∃ srcs, g = AC0GateOp.orGate srcs ∧ ∀ s ∈ srcs, s < k) :
    ac0Depths ((List.range k).map AC0GateOp.input ++ gs) =
      List.replicate k 0 ++ List.replicate gs.length 1 := by
  induction gs using List.reverseRecOn with
  | nil => simp only [List.append_nil, List.length_nil, List.replicate_zero, ac0Depths_inputs]
  | append_singleton gs' g ih =>
      have ih' := ih fun g' hg' => hgs g' (List.mem_append_left _ hg')
      obtain ⟨srcs, rfl, hsrcs⟩ := hgs g (List.mem_append_right _ List.mem_cons_self)
      rw [← List.append_assoc, ac0Depths_append, ih']
      simp only [List.foldl_cons, List.foldl_nil, ac0GateDepth, List.length_append,
        List.length_singleton, List.replicate_succ', ← List.append_assoc]
      congr 2
      have hfold : srcs.foldl (fun acc s =>
          max acc ((List.replicate k 0 ++ List.replicate gs'.length 1).getD s 0)) 0 ≤ 0 :=
        foldl_max_fun_le srcs _ 0 0 (Nat.le_refl 0) fun s hs => by
          have hsk := hsrcs s hs
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [List.length_replicate]; exact hsk)]
          simp only [List.getElem?_replicate, hsk, ↓reduceIte, Option.getD_some, Nat.le_refl]
      omega

/-- `andOrAC0Circuit N m n` has threshold/alternation depth at most `2`. -/
theorem andOrAC0Circuit_depth_le (N m n : Nat) :
    (andOrAC0Circuit N m n).depth ≤ 2 := by
  let inputs := (List.range (m * n)).map AC0GateOp.input
  let bottom := andOrBottomAC0Gates m n
  let top := AC0GateOp.andGate ((List.range m).map fun i => m * n + i)
  have hpre : ac0Depths (inputs ++ bottom) =
      List.replicate (m * n) 0 ++ List.replicate bottom.length 1 := by
    refine ac0Depths_inputs_or_layer (m * n) bottom fun g hg => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    refine ⟨_, rfl, fun s hs => ?_⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
    exact (finProdFinEquiv (i, j)).isLt
  have hpre_le : ∀ d ∈ ac0Depths (inputs ++ bottom), d ≤ 1 := fun d hd => by
    rw [hpre] at hd
    rcases List.mem_append.mp hd with hm | hm
    · rw [List.eq_of_mem_replicate hm]; omega
    · rw [List.eq_of_mem_replicate hm]
  have htop_le : ac0GateDepth (ac0Depths (inputs ++ bottom)) top ≤ 2 := by
    dsimp only [top, ac0GateDepth]
    have hfold : ((List.range m).map fun i => m * n + i).foldl
        (fun acc s => max acc ((ac0Depths (inputs ++ bottom)).getD s 0)) 0 ≤ 1 :=
      foldl_max_fun_le _ _ 0 1 (Nat.zero_le 1) fun s hs => by
        rw [List.getD_eq_getElem?_getD]
        by_cases hlt : s < (ac0Depths (inputs ++ bottom)).length
        · rw [List.getElem?_eq_getElem hlt, Option.getD_some]
          exact hpre_le _ (List.getElem_mem hlt)
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
          omega
    omega
  unfold AC0Circuit.depth andOrAC0Circuit
  change (ac0Depths ((inputs ++ bottom) ++ [top])).foldl max 0 ≤ 2
  rw [ac0Depths_append, List.foldl_cons, List.foldl_nil, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  have h1 : (ac0Depths (inputs ++ bottom)).foldl max 0 ≤ 1 :=
    foldl_max_fun_le _ id 0 1 (Nat.zero_le 1) hpre_le
  exact Nat.max_le.mpr ⟨by omega, htop_le⟩

/-- Gate count of `andOrAC0Circuit N m n` is `m * n + m + 1`. -/
theorem andOrAC0Circuit_gates_length (N m n : Nat) :
    (andOrAC0Circuit N m n).gates.length = m * n + m + 1 := by
  simp [andOrAC0Circuit, andOrBottomAC0Gates_length]
  omega

private theorem ac0EvalGates_or_layer (x : Word) (gs₁ gs : List AC0GateOp)
    (hgs : ∀ g ∈ gs, ∃ srcs, g = AC0GateOp.orGate srcs ∧
      ∀ s ∈ srcs, s < (ac0EvalGates x gs₁ []).length) :
    ac0EvalGates x (gs₁ ++ gs) [] =
      ac0EvalGates x gs₁ [] ++ gs.map (fun g => g.eval x (ac0EvalGates x gs₁ [])) := by
  induction gs using List.reverseRecOn with
  | nil => simp only [List.append_nil, List.map_nil]
  | append_singleton gs' g ih =>
      have ih' := ih fun g' hg' => hgs g' (List.mem_append_left _ hg')
      obtain ⟨srcs, rfl, hsrcs⟩ := hgs g (List.mem_append_right _ List.mem_cons_self)
      rw [← List.append_assoc, ac0EvalGates_append, ih', List.map_append, List.map_cons,
        List.map_nil]
      have hany : srcs.any (PNP.OracleCircuit.lookup (ac0EvalGates x gs₁ [] ++
          gs'.map (fun g' => g'.eval x (ac0EvalGates x gs₁ [])))) =
          srcs.any (PNP.OracleCircuit.lookup (ac0EvalGates x gs₁ [])) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        exact exists_congr fun s => and_congr_right fun hs => by
          simp only [PNP.OracleCircuit.lookup, List.getElem?_append_left (hsrcs s hs)]
      have hev : (AC0GateOp.orGate srcs).eval x (ac0EvalGates x gs₁ [] ++
          gs'.map (fun g' => g'.eval x (ac0EvalGates x gs₁ []))) =
          (AC0GateOp.orGate srcs).eval x (ac0EvalGates x gs₁ []) := hany
      change _ ++ [AC0GateOp.eval _ _ _] = _
      rw [hev, List.append_assoc]

/-- `andOrAC0Circuit N m n` computes `andOrWord m n x` on every word `x`. -/
theorem andOrAC0Circuit_eval (N m n : Nat) (x : Word) :
    (andOrAC0Circuit N m n).eval x = andOrWord m n x := by
  let inputs := (List.range (m * n)).map AC0GateOp.input
  let bottom := andOrBottomAC0Gates m n
  let top := AC0GateOp.andGate ((List.range m).map fun i => m * n + i)
  let pre := ac0EvalGates x inputs []
  have hpre_eq : pre = (List.range (m * n)).map (PNP.OracleCircuit.lookup x) :=
    ac0EvalGates_inputs x (m * n)
  have hpre_len : pre.length = m * n := by
    rw [hpre_eq, List.length_map, List.length_range]
  have hbot : ∀ g ∈ bottom, ∃ srcs, g = AC0GateOp.orGate srcs ∧ ∀ s ∈ srcs, s < pre.length := by
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    refine ⟨_, rfl, fun s hs => ?_⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
    rw [hpre_len]
    exact (finProdFinEquiv (i, j)).isLt
  have hmid : ac0EvalGates x (inputs ++ bottom) [] = pre ++ bottom.map (fun g => g.eval x pre) :=
    ac0EvalGates_or_layer x inputs bottom hbot
  have hbot_val : ∀ (i : Fin m),
      (AC0GateOp.orGate ((List.finRange n).map fun j : Fin n =>
        (finProdFinEquiv (i, j)).val)).eval x pre =
        orBool n ((blockEquiv m n).symm (wordToAssign (m * n) x) i) := fun i => by
    dsimp only [AC0GateOp.eval, orBool]
    rw [List.any_map]
    congr 1
    funext j
    have hlt : (finProdFinEquiv (i, j)).val < m * n := (finProdFinEquiv (i, j)).isLt
    dsimp only [Function.comp_def, blockEquiv, wordToAssign, PNP.OracleCircuit.lookup]
    rw [hpre_eq, List.getElem?_map, List.getElem?_range hlt]
    simp [wordToAssign, PNP.OracleCircuit.lookup]
  have hbot_len : (bottom.map (fun g => g.eval x pre)).length = m := by
    rw [List.length_map, andOrBottomAC0Gates_length]
  have hfull : ac0EvalGates x (andOrAC0Circuit N m n).gates [] =
      (pre ++ bottom.map (fun g => g.eval x pre)) ++
        [top.eval x (pre ++ bottom.map (fun g => g.eval x pre))] := by
    dsimp only [andOrAC0Circuit]
    change ac0EvalGates x ((inputs ++ bottom) ++ [top]) [] = _
    rw [ac0EvalGates_append, hmid]
    rfl
  unfold AC0Circuit.eval
  rw [hfull]
  have hlen_prebot : (pre ++ bottom.map (fun g => g.eval x pre)).length = m * n + m := by
    rw [List.length_append, hpre_len, hbot_len]
  have htop_out : PNP.OracleCircuit.lookup
      ((pre ++ bottom.map (fun g => g.eval x pre)) ++
        [top.eval x (pre ++ bottom.map (fun g => g.eval x pre))]) (m * n + m) =
      top.eval x (pre ++ bottom.map (fun g => g.eval x pre)) := by
    unfold PNP.OracleCircuit.lookup
    rw [List.getElem?_append_right (by rw [hlen_prebot]), hlen_prebot, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  dsimp only [andOrAC0Circuit] at htop_out ⊢
  rw [htop_out]
  dsimp only [top, andOrWord, andOrBool, compBlock, andBool]
  change ((List.range m).map fun i => m * n + i).all
      (PNP.OracleCircuit.lookup (pre ++ bottom.map (fun g => g.eval x pre))) = _
  rw [List.all_map]
  have hall_range : (List.range m).all ((PNP.OracleCircuit.lookup
        (pre ++ bottom.map (fun g => g.eval x pre))) ∘ fun i => m * n + i) =
      (List.finRange m).all (fun i : Fin m =>
        PNP.OracleCircuit.lookup (pre ++ bottom.map (fun g => g.eval x pre)) (m * n + i.val)) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, List.all_eq_true]
    constructor
    · intro h i _
      exact h i.val (List.mem_range.mpr i.isLt)
    · intro h i hi
      have hilt := List.mem_range.mp hi
      exact h ⟨i, hilt⟩ (List.mem_finRange _)
  rw [hall_range]
  congr 1
  funext i
  have hlt : i.val < m := i.isLt
  have hget_bot : PNP.OracleCircuit.lookup (pre ++ bottom.map (fun g => g.eval x pre))
      (m * n + i.val) =
      orBool n ((blockEquiv m n).symm (wordToAssign (m * n) x) i) := by
    unfold PNP.OracleCircuit.lookup
    rw [List.getElem?_append_right (by rw [hpre_len]; omega), hpre_len, Nat.add_sub_cancel_left]
    dsimp only [bottom, andOrBottomAC0Gates]
    have hil : i.val < (List.map (fun g => g.eval x pre)
        (List.map (fun i : Fin m => AC0GateOp.orGate
          ((List.finRange n).map fun j : Fin n => (finProdFinEquiv (i, j)).val))
          (List.finRange m))).length := by
      simp [hlt]
    rw [List.getElem?_eq_getElem hil, Option.getD_some, List.getElem_map, List.getElem_map,
      List.getElem_finRange]
    exact hbot_val i
  exact hget_bot

/-- Balanced prefix `AC0Circuit` family for `balancedAndOrPrefix`. -/
def balancedAndOrAC0 (N : Nat) : AC0Circuit :=
  andOrAC0Circuit N (Nat.sqrt N) (Nat.sqrt N)

/-- **`balancedAndOrPrefix ∈ AC^0[3]` (`balancedAndOrPrefix_in_AC0_3`):**
an explicit depth-`≤ 2`, linear-size (`≤ 2 * N + 2`) `AC0Circuit` family computes
`balancedAndOrPrefix` on every input length `N`. -/
theorem balancedAndOrPrefix_in_AC0_3 : InAC0_3 balancedAndOrPrefix := by
  refine ⟨2, 2, 1, balancedAndOrAC0, ?_, ?_, ?_, ?_, ?_⟩
  · intro N
    exact andOrAC0Circuit_wellFormed N (Nat.sqrt N) (Nat.sqrt N) (Nat.sqrt_le N)
  · intro N; rfl
  · intro N
    exact andOrAC0Circuit_depth_le N (Nat.sqrt N) (Nat.sqrt N)
  · intro N
    dsimp only [balancedAndOrAC0]
    rw [andOrAC0Circuit_gates_length, Nat.pow_one]
    have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have hle : Nat.sqrt N ≤ N := by
      cases hk : Nat.sqrt N with
      | zero => omega
      | succ t =>
          have hpos : 1 ≤ t + 1 := Nat.succ_pos t
          have hmul : (t + 1) * 1 ≤ (t + 1) * (t + 1) := Nat.mul_le_mul_left (t + 1) hpos
          rw [← hk] at hmul
          omega
    omega
  · intro N x hx
    have hxlen : x.length = N := (mem_wordsOfLen_iff N x).mp hx
    dsimp only [balancedAndOrAC0, balancedAndOrPrefix]
    rw [andOrAC0Circuit_eval, hxlen]

/-- Bottom unit-weight threshold gate list for `AND_m ∘ OR_n`: `m` `OR_n` threshold gates
`(∑_{j} x_{i,j} ≥ 1)`. -/
def andOrBottomTC0Gates (m n : Nat) : List TC0GateOp :=
  (List.finRange m).map fun i : Fin m =>
    TC0GateOp.ltf
      ((List.finRange n).map fun j : Fin n => (finProdFinEquiv (i, j)).val)
      (List.replicate n (1 : Int))
      1

/-- Explicit depth-`≤ 2`, linear-size, unit-weight `TC0Circuit` computing `andOrWord m n`. -/
def andOrTC0Circuit (N m n : Nat) : TC0Circuit :=
  { varCount := N
    gates := (List.range (m * n)).map TC0GateOp.input ++
      andOrBottomTC0Gates m n ++
      [TC0GateOp.ltf ((List.range m).map fun i => m * n + i)
        (List.replicate m (1 : Int)) (m : Int)]
    output := m * n + m }

private theorem andOrBottomTC0Gates_length (m n : Nat) :
    (andOrBottomTC0Gates m n).length = m := by
  simp [andOrBottomTC0Gates]

/-- `andOrTC0Circuit N m n` is well-formed whenever `m * n ≤ N`. -/
theorem andOrTC0Circuit_wellFormed (N m n : Nat) (hmn : m * n ≤ N) :
    (andOrTC0Circuit N m n).WellFormed := by
  refine ⟨by simp only [andOrTC0Circuit, List.length_append, List.length_map, List.length_range,
    andOrBottomTC0Gates_length, List.length_singleton]; omega, fun ⟨idx, hidx⟩ => ?_⟩
  unfold andOrTC0Circuit at hidx ⊢
  obtain ⟨h1, h2, h3⟩ := getElem_append3
    ((List.range (m * n)).map TC0GateOp.input)
    (andOrBottomTC0Gates m n)
    [TC0GateOp.ltf ((List.range m).map fun i => m * n + i) (List.replicate m (1 : Int)) (m : Int)]
    idx hidx
  have hinp_len : ((List.range (m * n)).map TC0GateOp.input).length = m * n := by simp
  by_cases hin : idx < m * n
  · obtain ⟨_, hget⟩ := h1 (by rw [hinp_len]; exact hin)
    rw [hget]
    simp only [List.getElem_map, List.getElem_range, TC0GateOp.valid, decide_eq_true_eq]
    omega
  · by_cases hbot : idx < m * n + m
    · obtain ⟨hb, hget⟩ := h2 (by rw [hinp_len]; exact Nat.le_of_not_lt hin)
        (by rw [hinp_len, andOrBottomTC0Gates_length]; exact hbot)
      rw [hget]
      have hmem := List.getElem_mem hb
      dsimp only [andOrBottomTC0Gates] at hmem ⊢
      obtain ⟨i, _, heq⟩ := List.mem_map.mp hmem
      rw [← heq]
      simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true, List.mem_map,
        List.length_map, List.length_finRange, List.length_replicate, decide_eq_true_eq, true_and]
      exact fun _ ⟨j, _, hj⟩ => by rw [← hj]; have := (finProdFinEquiv (i, j)).isLt; omega
    · obtain ⟨hc, hget⟩ := h3 (by rw [hinp_len, andOrBottomTC0Gates_length]; exact Nat.le_of_not_lt hbot)
      have hcz : idx - (((List.range (m * n)).map TC0GateOp.input).length +
          (andOrBottomTC0Gates m n).length) = 0 := by
        simp only [List.length_singleton] at hc
        omega
      rw [hget]
      simp only [hcz, List.getElem_cons_zero]
      simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true,
        List.mem_map, List.mem_range, List.length_map, List.length_range, List.length_replicate,
        decide_eq_true_eq, true_and]
      exact fun _ ⟨i, hi, hi_eq⟩ => by rw [← hi_eq]; omega

private theorem tc0Depths_append (gs₁ gs₂ : List TC0GateOp) :
    tc0Depths (gs₁ ++ gs₂) = gs₂.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) (tc0Depths gs₁) :=
  List.foldl_append

private theorem tc0Depths_inputs (k : Nat) :
    tc0Depths ((List.range k).map TC0GateOp.input) = List.replicate k 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, tc0Depths_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, tc0GateDepth, List.replicate_succ']

private theorem tc0Depths_inputs_ltf_layer (k : Nat) (gs : List TC0GateOp)
    (hgs : ∀ g ∈ gs, ∃ srcs ws th, g = TC0GateOp.ltf srcs ws th ∧ ∀ s ∈ srcs, s < k) :
    tc0Depths ((List.range k).map TC0GateOp.input ++ gs) =
      List.replicate k 0 ++ List.replicate gs.length 1 := by
  induction gs using List.reverseRecOn with
  | nil => simp only [List.append_nil, List.length_nil, List.replicate_zero, tc0Depths_inputs]
  | append_singleton gs' g ih =>
      have ih' := ih fun g' hg' => hgs g' (List.mem_append_left _ hg')
      obtain ⟨srcs, ws, th, rfl, hsrcs⟩ := hgs g (List.mem_append_right _ List.mem_cons_self)
      rw [← List.append_assoc, tc0Depths_append, ih']
      simp only [List.foldl_cons, List.foldl_nil, tc0GateDepth, List.length_append,
        List.length_singleton, List.replicate_succ', ← List.append_assoc]
      congr 2
      have hfold : srcs.foldl (fun acc s =>
          max acc ((List.replicate k 0 ++ List.replicate gs'.length 1).getD s 0)) 0 ≤ 0 :=
        foldl_max_fun_le srcs _ 0 0 (Nat.le_refl 0) fun s hs => by
          have hsk := hsrcs s hs
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [List.length_replicate]; exact hsk)]
          simp only [List.getElem?_replicate, hsk, ↓reduceIte, Option.getD_some, Nat.le_refl]
      omega

/-- `andOrTC0Circuit N m n` has threshold depth at most `2`. -/
theorem andOrTC0Circuit_depth_le (N m n : Nat) :
    (andOrTC0Circuit N m n).depth ≤ 2 := by
  let inputs := (List.range (m * n)).map TC0GateOp.input
  let bottom := andOrBottomTC0Gates m n
  let top := TC0GateOp.ltf ((List.range m).map fun i => m * n + i)
    (List.replicate m (1 : Int)) (m : Int)
  have hpre : tc0Depths (inputs ++ bottom) =
      List.replicate (m * n) 0 ++ List.replicate bottom.length 1 := by
    refine tc0Depths_inputs_ltf_layer (m * n) bottom fun g hg => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    refine ⟨_, _, _, rfl, fun s hs => ?_⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
    exact (finProdFinEquiv (i, j)).isLt
  have hpre_le : ∀ d ∈ tc0Depths (inputs ++ bottom), d ≤ 1 := fun d hd => by
    rw [hpre] at hd
    rcases List.mem_append.mp hd with hm | hm
    · rw [List.eq_of_mem_replicate hm]; omega
    · rw [List.eq_of_mem_replicate hm]
  have htop_le : tc0GateDepth (tc0Depths (inputs ++ bottom)) top ≤ 2 := by
    dsimp only [top, tc0GateDepth]
    have hfold : ((List.range m).map fun i => m * n + i).foldl
        (fun acc s => max acc ((tc0Depths (inputs ++ bottom)).getD s 0)) 0 ≤ 1 :=
      foldl_max_fun_le _ _ 0 1 (Nat.zero_le 1) fun s hs => by
        rw [List.getD_eq_getElem?_getD]
        by_cases hlt : s < (tc0Depths (inputs ++ bottom)).length
        · rw [List.getElem?_eq_getElem hlt, Option.getD_some]
          exact hpre_le _ (List.getElem_mem hlt)
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
          omega
    omega
  unfold TC0Circuit.depth andOrTC0Circuit
  change (tc0Depths ((inputs ++ bottom) ++ [top])).foldl max 0 ≤ 2
  rw [tc0Depths_append, List.foldl_cons, List.foldl_nil, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  have h1 : (tc0Depths (inputs ++ bottom)).foldl max 0 ≤ 1 :=
    foldl_max_fun_le _ id 0 1 (Nat.zero_le 1) hpre_le
  exact Nat.max_le.mpr ⟨by omega, htop_le⟩

/-- `andOrTC0Circuit N m n` uses only unit weights (`maxAbsWeight ≤ 1`). -/
theorem andOrTC0Circuit_maxAbsWeight_le (N m n : Nat) :
    (andOrTC0Circuit N m n).maxAbsWeight ≤ 1 := by
  suffices h : ∀ (gs : List TC0GateOp) (init : Nat), init ≤ 1 →
      (∀ g ∈ gs, ∀ srcs ws th, g = .ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ 1) →
      gs.foldl (fun acc g => match g with
        | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0)
        | _ => acc) init ≤ 1 by
    apply h (andOrTC0Circuit N m n).gates 0 (Nat.zero_le 1)
    intro g hg srcs ws th hltf w hw
    simp only [andOrTC0Circuit, List.mem_append, List.mem_singleton] at hg
    rcases hg with (hm | hg) | h
    · obtain ⟨_, _, h'⟩ := List.mem_map.mp hm
      rw [← h'] at hltf
      cases hltf
    · obtain ⟨_, _, h'⟩ := List.mem_map.mp hg
      rw [← h'] at hltf
      cases hltf
      simp only [List.mem_replicate] at hw
      rw [hw.2]
      decide
    · rw [h] at hltf
      cases hltf
      simp only [List.mem_replicate] at hw
      rw [hw.2]
      decide
  intro gs
  induction gs with
  | nil => intro init hi _; exact hi
  | cons g _ ih =>
      intro init hi hg
      simp only [List.foldl_cons]
      apply ih _ _ (fun g' hg' => hg g' (List.mem_cons_of_mem g hg'))
      cases g with
      | const _ | input _ | neg _ | maj _ => exact hi
      | ltf srcs ws th =>
          exact Nat.max_le.mpr ⟨hi,
            foldl_max_fun_le ws Int.natAbs 0 1 (Nat.zero_le 1) (hg _ List.mem_cons_self srcs ws th rfl)⟩

private theorem ltfWireSum_ones_eq_filter_len (prev : List Bool) (srcs : List Nat) :
    ltfWireSum prev srcs (List.replicate srcs.length (1 : Int)) =
      ((srcs.filter (PNP.OracleCircuit.lookup prev)).length : Int) := by
  induction srcs with
  | nil => rfl
  | cons s ss ih =>
      dsimp only [ltfWireSum] at ih ⊢
      rw [List.length_cons, List.replicate_succ, List.zip_cons_cons, intSum_cons, ih]
      simp only [List.filter_cons]
      cases hlk : PNP.OracleCircuit.lookup prev s
      · simp
      · simp; omega

private theorem filter_length_ge_one_iff_any {α : Type} (l : List α) (p : α → Bool) :
    (1 ≤ (l.filter p).length) ↔ l.any p = true := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.filter_cons, List.any_cons]
      cases hpa : p a
      · simp [hpa, ih]
      · simp [hpa]

private theorem filter_length_ge_self_iff_all {α : Type} (l : List α) (p : α → Bool) :
    (l.length ≤ (l.filter p).length) ↔ l.all p = true := by
  induction l with
  | nil => simp
  | cons a as ih =>
      have hle := List.length_filter_le p as
      simp only [List.length_cons, List.filter_cons, List.all_cons, Bool.and_eq_true]
      cases hpa : p a
      · simp only [Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
        omega
      · simp only [↓reduceIte, List.length_cons, Nat.add_le_add_iff_right, true_and]
        exact ih

private theorem tc0EvalGates_append (x : Word) (gs₁ gs₂ : List TC0GateOp) (prev : List Bool) :
    tc0EvalGates x (gs₁ ++ gs₂) prev = tc0EvalGates x gs₂ (tc0EvalGates x gs₁ prev) :=
  List.foldl_append

private theorem tc0EvalGates_inputs (x : Word) (k : Nat) :
    tc0EvalGates x ((List.range k).map TC0GateOp.input) [] =
      (List.range k).map (PNP.OracleCircuit.lookup x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, tc0EvalGates_append, ih,
        List.map_append]
      rfl

private theorem tc0EvalGates_ltf_layer (x : Word) (gs₁ gs : List TC0GateOp)
    (hgs : ∀ g ∈ gs, ∃ srcs ws th, g = TC0GateOp.ltf srcs ws th ∧
      ∀ s ∈ srcs, s < (tc0EvalGates x gs₁ []).length) :
    tc0EvalGates x (gs₁ ++ gs) [] =
      tc0EvalGates x gs₁ [] ++ gs.map (fun g => g.eval x (tc0EvalGates x gs₁ [])) := by
  induction gs using List.reverseRecOn with
  | nil => simp only [List.append_nil, List.map_nil]
  | append_singleton gs' g ih =>
      have ih' := ih fun g' hg' => hgs g' (List.mem_append_left _ hg')
      obtain ⟨srcs, ws, th, rfl, hsrcs⟩ := hgs g (List.mem_append_right _ List.mem_cons_self)
      rw [← List.append_assoc, tc0EvalGates_append, ih', List.map_append, List.map_cons,
        List.map_nil]
      have hsum : ltfWireSum (tc0EvalGates x gs₁ [] ++
          List.map (fun g => g.eval x (tc0EvalGates x gs₁ [])) gs') srcs ws =
          ltfWireSum (tc0EvalGates x gs₁ []) srcs ws := by
        unfold ltfWireSum
        apply ThresholdAndNaturalProofsFrontier.intSum_congr
        intro pr hpr
        simp only [PNP.OracleCircuit.lookup, List.getElem?_append_left (hsrcs pr.1 (List.of_mem_zip hpr).1)]
        rfl
      have hev : (TC0GateOp.ltf srcs ws th).eval x (tc0EvalGates x gs₁ [] ++
          List.map (fun g => g.eval x (tc0EvalGates x gs₁ [])) gs') =
          (TC0GateOp.ltf srcs ws th).eval x (tc0EvalGates x gs₁ []) :=
        congrArg (fun z => decide (th ≤ z)) hsum
      change _ ++ [TC0GateOp.eval _ _ _] = _
      rw [hev, List.append_assoc]

/-- `andOrTC0Circuit N m n` computes `andOrWord m n x` on every word `x`. -/
theorem andOrTC0Circuit_eval (N m n : Nat) (x : Word) :
    (andOrTC0Circuit N m n).eval x = andOrWord m n x := by
  let inputs := (List.range (m * n)).map TC0GateOp.input
  let bottom := andOrBottomTC0Gates m n
  let top := TC0GateOp.ltf ((List.range m).map fun i => m * n + i)
    (List.replicate m (1 : Int)) (m : Int)
  let pre := tc0EvalGates x inputs []
  have hpre_eq : pre = (List.range (m * n)).map (PNP.OracleCircuit.lookup x) :=
    tc0EvalGates_inputs x (m * n)
  have hpre_len : pre.length = m * n := by
    rw [hpre_eq, List.length_map, List.length_range]
  have hbot : ∀ g ∈ bottom, ∃ srcs ws th, g = TC0GateOp.ltf srcs ws th ∧ ∀ s ∈ srcs, s < pre.length := by
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    refine ⟨_, _, _, rfl, fun s hs => ?_⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
    rw [hpre_len]
    exact (finProdFinEquiv (i, j)).isLt
  have hmid : tc0EvalGates x (inputs ++ bottom) [] = pre ++ bottom.map (fun g => g.eval x pre) :=
    tc0EvalGates_ltf_layer x inputs bottom hbot
  have hbot_val : ∀ (i : Fin m),
      (TC0GateOp.ltf ((List.finRange n).map fun j : Fin n => (finProdFinEquiv (i, j)).val)
        (List.replicate n (1 : Int)) 1).eval x pre =
        orBool n ((blockEquiv m n).symm (wordToAssign (m * n) x) i) := fun i => by
    dsimp only [TC0GateOp.eval, orBool]
    have hlen_srcs : ((List.finRange n).map fun j : Fin n => (finProdFinEquiv (i, j)).val).length = n := by
      simp
    have hsum : ltfWireSum pre ((List.finRange n).map fun j : Fin n => (finProdFinEquiv (i, j)).val)
        (List.replicate n (1 : Int)) =
        ((((List.finRange n).map fun j : Fin n => (finProdFinEquiv (i, j)).val).filter
          (PNP.OracleCircuit.lookup pre)).length : Int) := by
      have h0 := ltfWireSum_ones_eq_filter_len pre
        ((List.finRange n).map fun j : Fin n => (finProdFinEquiv (i, j)).val)
      rwa [hlen_srcs] at h0
    have hfun : (PNP.OracleCircuit.lookup pre ∘ fun j : Fin n => (finProdFinEquiv (i, j)).val) =
        fun j => (blockEquiv m n).symm (wordToAssign (m * n) x) i j := by
      funext j
      have hlt : (finProdFinEquiv (i, j)).val < m * n := (finProdFinEquiv (i, j)).isLt
      dsimp only [Function.comp_def, blockEquiv, wordToAssign, PNP.OracleCircuit.lookup]
      rw [hpre_eq, List.getElem?_map, List.getElem?_range hlt]
      simp [wordToAssign, PNP.OracleCircuit.lookup]
    rw [hsum]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, show (1 : Int) = ((1 : Nat) : Int) from rfl, Int.ofNat_le,
      filter_length_ge_one_iff_any, List.any_map, hfun]
  have hbot_len : (bottom.map (fun g => g.eval x pre)).length = m := by
    rw [List.length_map, andOrBottomTC0Gates_length]
  have hfull : tc0EvalGates x (andOrTC0Circuit N m n).gates [] =
      (pre ++ bottom.map (fun g => g.eval x pre)) ++
        [top.eval x (pre ++ bottom.map (fun g => g.eval x pre))] := by
    dsimp only [andOrTC0Circuit]
    change tc0EvalGates x ((inputs ++ bottom) ++ [top]) [] = _
    rw [tc0EvalGates_append, hmid]
    rfl
  unfold TC0Circuit.eval
  rw [hfull]
  have hlen_prebot : (pre ++ bottom.map (fun g => g.eval x pre)).length = m * n + m := by
    rw [List.length_append, hpre_len, hbot_len]
  have htop_out : PNP.OracleCircuit.lookup
      ((pre ++ bottom.map (fun g => g.eval x pre)) ++
        [top.eval x (pre ++ bottom.map (fun g => g.eval x pre))]) (m * n + m) =
      top.eval x (pre ++ bottom.map (fun g => g.eval x pre)) := by
    unfold PNP.OracleCircuit.lookup
    rw [List.getElem?_append_right (by rw [hlen_prebot]), hlen_prebot, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  dsimp only [andOrTC0Circuit] at htop_out ⊢
  rw [htop_out]
  dsimp only [top, andOrWord, andOrBool, compBlock, andBool]
  change decide ((m : Int) ≤ ltfWireSum (pre ++ bottom.map (fun g => g.eval x pre))
      ((List.range m).map fun i => m * n + i) (List.replicate m (1 : Int))) = _
  have hlen_top : ((List.range m).map fun i => m * n + i).length = m := by simp
  have hsum_top : ltfWireSum (pre ++ bottom.map (fun g => g.eval x pre))
      ((List.range m).map fun i => m * n + i) (List.replicate m (1 : Int)) =
      ((((List.range m).map fun i => m * n + i).filter
        (PNP.OracleCircuit.lookup (pre ++ bottom.map (fun g => g.eval x pre)))).length : Int) := by
    have h0 := ltfWireSum_ones_eq_filter_len (pre ++ bottom.map (fun g => g.eval x pre))
      ((List.range m).map fun i => m * n + i)
    rwa [hlen_top] at h0
  have hm_len : (m : Int) = ((((List.range m).map fun i => m * n + i).length : Nat) : Int) := by
    rw [hlen_top]
  have hall_range : (List.range m).all ((PNP.OracleCircuit.lookup
        (pre ++ bottom.map (fun g => g.eval x pre))) ∘ fun i => m * n + i) =
      (List.finRange m).all (fun i : Fin m =>
        PNP.OracleCircuit.lookup (pre ++ bottom.map (fun g => g.eval x pre)) (m * n + i.val)) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, List.all_eq_true]
    constructor
    · intro h i _
      exact h i.val (List.mem_range.mpr i.isLt)
    · intro h i hi
      exact h ⟨i, List.mem_range.mp hi⟩ (List.mem_finRange _)
  have hfun_top : (fun i : Fin m =>
        PNP.OracleCircuit.lookup (pre ++ bottom.map (fun g => g.eval x pre)) (m * n + i.val)) =
      fun i => orBool n ((blockEquiv m n).symm (wordToAssign (m * n) x) i) := by
    funext i
    have hlt : i.val < m := i.isLt
    unfold PNP.OracleCircuit.lookup
    rw [List.getElem?_append_right (by rw [hpre_len]; omega), hpre_len, Nat.add_sub_cancel_left]
    dsimp only [bottom, andOrBottomTC0Gates]
    have hil : i.val < (List.map (fun g => g.eval x pre)
        (List.map (fun i : Fin m => TC0GateOp.ltf
          ((List.finRange n).map fun j : Fin n => (finProdFinEquiv (i, j)).val)
          (List.replicate n (1 : Int)) 1) (List.finRange m))).length := by
      simp [hlt]
    rw [List.getElem?_eq_getElem hil, Option.getD_some, List.getElem_map, List.getElem_map,
      List.getElem_finRange]
    exact hbot_val i
  rw [hsum_top]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, hm_len, Int.ofNat_le, filter_length_ge_self_iff_all, List.all_map,
    hall_range, hfun_top]

/-- Balanced prefix `TC0Circuit` family for `balancedAndOrPrefix`. -/
def balancedAndOrTC0 (N : Nat) : TC0Circuit :=
  andOrTC0Circuit N (Nat.sqrt N) (Nat.sqrt N)

/-- **`balancedAndOrPrefix ∈ TC^0` (`balancedAndOrPrefix_in_TC0`):**
the explicit depth-`≤ 2`, linear-size, unit-weight `TC0Circuit` family `balancedAndOrTC0`
computes `balancedAndOrPrefix` on every input length `N`. -/
theorem balancedAndOrPrefix_in_TC0 : InTC0 balancedAndOrPrefix := by
  refine ⟨2, 2, 1, balancedAndOrTC0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N
    exact andOrTC0Circuit_wellFormed N (Nat.sqrt N) (Nat.sqrt N) (Nat.sqrt_le N)
  · intro N; rfl
  · intro N
    exact andOrTC0Circuit_depth_le N (Nat.sqrt N) (Nat.sqrt N)
  · intro N
    dsimp only [balancedAndOrTC0, andOrTC0Circuit]
    rw [List.length_append, List.length_append, List.length_map, List.length_range,
      andOrBottomTC0Gates_length, List.length_singleton, Nat.pow_one]
    have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have hle : Nat.sqrt N ≤ N := by
      cases hk : Nat.sqrt N with
      | zero => omega
      | succ t =>
          have hpos : 1 ≤ t + 1 := Nat.succ_pos t
          have hmul : (t + 1) * 1 ≤ (t + 1) * (t + 1) := Nat.mul_le_mul_left (t + 1) hpos
          rw [← hk] at hmul
          omega
    omega
  · intro N
    dsimp only [balancedAndOrTC0]
    have h := andOrTC0Circuit_maxAbsWeight_le N (Nat.sqrt N) (Nat.sqrt N)
    rw [Nat.pow_one]
    omega
  · intro N x hx
    have hxlen : x.length = N := (mem_wordsOfLen_iff N x).mp hx
    dsimp only [balancedAndOrTC0, balancedAndOrPrefix]
    rw [andOrTC0Circuit_eval, hxlen]

/-! ## Section 2: Bridges to `PARITY`, `F_2` Degree Obstructions, & Depth-3 `TC^0` Barrier -/

private theorem hammingWeight_wordToAssign_cons (b : Bool) (tl : Word) (n : Nat)
    (_htl : tl.length = n) :
    hammingWeight (wordToAssign (n + 1) (b :: tl)) =
      (if b = true then 1 else 0) + hammingWeight (wordToAssign n tl) := by
  dsimp only [hammingWeight]
  let equiv : Fin (n + 1) ≃ Option (Fin n) :=
    { toFun := fun ⟨v, hv⟩ => match v with
        | 0 => none
        | k' + 1 => some ⟨k', Nat.lt_of_succ_lt_succ hv⟩
      invFun := fun o => match o with | none => ⟨0, Nat.zero_lt_succ n⟩ | some i => i.succ
      left_inv := fun ⟨v, hv⟩ => by
        cases v with
        | zero => rfl
        | succ v' => rfl
      right_inv := fun o => by
        cases o with
        | none => rfl
        | some i => rfl }
  have hval : ∀ o : Option (Fin n),
      wordToAssign (n + 1) (b :: tl) (equiv.symm o) =
        match o with | none => b | some i => wordToAssign n tl i := fun o => by
    cases o with
    | none => rfl
    | some i =>
        dsimp only [equiv, wordToAssign, PNP.OracleCircuit.lookup]
        simp
  have hbij : (Finset.univ.filter fun k : Fin (n + 1) =>
        wordToAssign (n + 1) (b :: tl) k = true).card =
      (Finset.univ.filter fun o : Option (Fin n) =>
        wordToAssign (n + 1) (b :: tl) (equiv.symm o) = true).card := by
    refine Finset.card_bij (fun k _ => equiv k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rwa [equiv.symm_apply_apply]
    · intro x _ y _ hxy
      exact equiv.injective hxy
    · intro o ho
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
      exact ⟨equiv.symm o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, equiv.apply_symm_apply o⟩
  rw [hbij]
  have hsplit : (Finset.univ.filter fun o : Option (Fin n) =>
        wordToAssign (n + 1) (b :: tl) (equiv.symm o) = true) =
      (if b = true then {none} else ∅) ∪
        ((Finset.univ.filter fun i : Fin n => wordToAssign n tl i = true).image some) := by
    ext o
    cases o with
    | none =>
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hval none,
          Finset.mem_image, reduceCtorEq, and_false, exists_false, or_false]
        split_ifs with hb <;> simp [hb]
    | some i =>
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hval (some i),
          Finset.mem_image, Option.some.injEq, exists_eq_right]
        split_ifs <;> simp
  have hdisj : Disjoint
      (if b = true then {none} else ∅)
      ((Finset.univ.filter fun i : Fin n => wordToAssign n tl i = true).image some) := by
    refine Finset.disjoint_left.mpr fun o ho1 ho2 => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ho2
    split_ifs at ho1 with hb
    · simp at ho1
    · exact Finset.notMem_empty _ ho1
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)]
  congr 1
  split_ifs <;> simp only [Finset.card_singleton, Finset.card_empty]

/-- Exact word-level bridge: on every `n`-bit word `x`, `parityWord x = parityBool n (wordToAssign n x)`. -/
theorem parityWord_eq_parityBool (n : Nat) (x : Word) (hx : x.length = n) :
    parityWord x = parityBool n (wordToAssign n x) := by
  induction n generalizing x with
  | zero =>
      cases x with
      | nil =>
          have hw : hammingWeight (wordToAssign 0 []) = 0 := by
            dsimp only [hammingWeight]; simp [Finset.univ_eq_empty]
          simp [parityWord_nil, parityBool, hw]
      | cons _ _ => simp at hx
  | succ n ih =>
      cases x with
      | nil => simp at hx
      | cons b tl =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hx
          rw [parityWord_cons, ih tl hx]
          dsimp only [parityBool]
          rw [hammingWeight_wordToAssign_cons b tl n hx]
          apply Bool.eq_iff_iff.mpr
          have hmod := Nat.mod_lt (hammingWeight (wordToAssign n tl)) (by decide : 0 < 2)
          cases b
          · simp
          · simp; omega

/-- Exact word-level equivalence between `andAll n mask` and `andBool n (wordToAssign n (maskToWord n mask))`. -/
theorem andAll_eq_andBool (n mask : Nat) (hm : mask < 2 ^ n) :
    andAll n mask = andBool n (wordToAssign n (maskToWord n mask)) := by
  rw [andAll_eq_word_all n hm]
  dsimp only [andBool]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  constructor
  · intro h i _
    have hil : i.val < (maskToWord n mask).length := by rw [maskToWord_length]; exact i.isLt
    have hmem := List.getElem_mem hil
    have hval := h _ hmem
    dsimp only [id_eq] at hval
    dsimp only [wordToAssign, PNP.OracleCircuit.lookup]
    rwa [List.getElem?_eq_getElem hil, Option.getD_some]
  · intro h b hb
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hb
    have hidn : idx < n := by rwa [maskToWord_length] at hidx
    have hi := h ⟨idx, hidn⟩ (List.mem_finRange _)
    dsimp only [wordToAssign, PNP.OracleCircuit.lookup] at hi
    rw [List.getElem?_eq_getElem hidx, Option.getD_some] at hi
    exact hi

private theorem orAll_eq_word_any (n : Nat) {mask : Nat} (hm : mask < 2 ^ n) :
    orAll n mask = (maskToWord n mask).any id := by
  induction n generalizing mask with
  | zero =>
      have hm0 : mask = 0 := Nat.lt_one_iff.mp (by rwa [Nat.pow_zero] at hm)
      subst hm0
      rfl
  | succ n ih =>
      rw [maskToWord, List.any_cons]
      by_cases hge : 2 ^ n ≤ mask
      · have hne : mask ≠ 0 := by
          have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          omega
        simp only [orAll, hne, ne_eq, not_false_eq_true, decide_true, hge, id_eq, Bool.true_or]
      · have hm_lt : mask < 2 ^ n := Nat.lt_of_not_le hge
        have hmod : mask % 2 ^ n = mask := Nat.mod_eq_of_lt hm_lt
        simp only [orAll, hge, decide_false, id_eq, Bool.false_or, hmod]
        exact ih hm_lt

/-- Exact word-level equivalence between `orAll n mask` and `orBool n (wordToAssign n (maskToWord n mask))`. -/
theorem orAll_eq_orBool (n mask : Nat) (hm : mask < 2 ^ n) :
    orAll n mask = orBool n (wordToAssign n (maskToWord n mask)) := by
  rw [orAll_eq_word_any n hm]
  dsimp only [orBool]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨b, hb, hbt⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hb
    have hidn : idx < n := by rwa [maskToWord_length] at hidx
    refine ⟨⟨idx, hidn⟩, List.mem_finRange _, ?_⟩
    dsimp only [wordToAssign, PNP.OracleCircuit.lookup]
    rw [List.getElem?_eq_getElem hidx, Option.getD_some]
    exact hbt
  · rintro ⟨i, _, hi⟩
    let xs := maskToWord n mask
    have hil : i.val < xs.length := by dsimp only [xs]; rw [maskToWord_length]; exact i.isLt
    refine ⟨xs[i.val]'hil, List.getElem_mem hil, ?_⟩
    dsimp only [id_eq]
    dsimp only [wordToAssign, PNP.OracleCircuit.lookup] at hi
    change xs[i.val]?.getD false = true at hi
    rwa [List.getElem?_eq_getElem hil, Option.getD_some] at hi

/-! ## Section 3: Grand Unified Bun–Thaler Dual Approximate-Degree Atlas -/

/-- **Grand Synthesis Theorem (`bun_thaler_dual_approxDeg_grand_atlas`):**
unifies all four modules of the Bun–Thaler approximate-degree dual lower-bound development and
its circuit-complexity bridges:
1. **LP Strong Duality & Multiplicative Dual Block Composition (`M1`):**
   exact `ApproxDegGt ↔ ∃ IsDualWitness` over `ℚ`, `ℚ ↔ ℝ` approximate-degree equivalence,
   unit-`L₁` preservation, multiplicative pure high degree `d₁ * d₂`, general correlation bound,
   and `m`-independent one-sided `AND_m` block composition;
2. **Closed-Form Lagrange Duals, `Θ(√n)` Tightness, & Markov Endpoints (`M2`):**
   divided-difference orthogonality, symmetric dual lifting, explicit zero-false-positive `OR_n`
   and `AND_n` duals, tight `Θ(√n)` approximate degree, and Markov's `d^2` endpoint derivative bound;
3. **Unconditional `deg_{1/3}(AND_m ∘ OR_n) = Ω(√(m n))`, `PTF` Gap, & Multi-Level Chains (`M3`):**
   unconditional `Ω(√(m n))` lower bounds for `AND_m ∘ OR_n` and `OR_m ∘ AND_n`, balanced linear
   `Ω(n)` bound on `N = n^2` variables, `PTFDegLe ≤ k` vs. `k < approxDeg_{1/3}` separation on
   `AND_{k^2} ∘ OR_k`, exact `approxDeg (parityBool n) ε = n`, `AND_m ∘ PARITY_n` (`Ω(n √m)`),
   `(AND_m ∘ OR_n) ∘ PARITY_k` (`Ω(k √(m n))`), and arbitrary-depth `DualChain`;
4. **Published Complexity-Class Bridges (`M4`):**
   `balancedAndOrPrefix ∈ AC^0[3] ∩ TC^0` at depth `≤ 2` with `deg_{1/3} = Ω(√N)` at squares,
   contrasted with `PARITY ∈ TC^0 \ AC^0[3]`, exact `F_2` degree-`n` obstructions for `AND_n`/`OR_n`,
   and the sharp depth-3 `TC^0` Razborov–Rudich natural-proofs barrier. -/
theorem bun_thaler_dual_approxDeg_grand_atlas :
    -- (1) LP strong duality & multiplicative dual block composition
    ((∀ (n d : Nat) (f : Assignment n → Bool) (ε : ℚ), 0 ≤ ε →
        (ApproxDegGt ℚ f ε d ↔ ∃ ψ, IsDualWitness ℚ ψ f (d + 1) ε)) ∧
      (∀ (n : Nat) (f : Assignment n → Bool) (ε : ℚ), 0 ≤ ε →
        approxDeg ℚ f ε = approxDeg ℝ f (ε : ℝ)) ∧
      (∀ (m n d₁ d₂ : Nat) (ψ_f : Assignment m → ℚ) (ψ_g : Assignment n → ℚ),
        PureHighDeg ℚ ψ_f d₁ → PureHighDeg ℚ ψ_g d₂ →
          PureHighDeg ℚ (dualBlockCompose ψ_f ψ_g) (d₁ * d₂))) ∧
    -- (2) Tight Θ(√n) approximate degree of OR_n & Markov endpoint bound
    ((∀ n : Nat, 1 ≤ n →
        n ≤ 32 * (approxDeg ℝ (orBool n) (1 / 3 : ℝ)) ^ 2 ∧
          approxDeg ℝ (orBool n) (1 / 3 : ℝ) ≤ 2 * Nat.sqrt n + 2) ∧
      (∀ (d : Nat) (P : Polynomial ℝ),
        P.degree ≤ (d : WithBot ℕ) → (∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) →
          |(Polynomial.derivative P).eval 1| ≤ (d : ℝ) ^ 2 ∧
            |(Polynomial.derivative P).eval (-1)| ≤ (d : ℝ) ^ 2)) ∧
    -- (3) Unconditional AND_m ∘ OR_n, OR_m ∘ AND_n, PTF gap, & multi-level parity bounds
    ((∀ m n : Nat, 1 ≤ m → 1 ≤ n →
        m * n ≤ 1024 * (approxDeg ℝ (andOrBool m n) (1 / 3 : ℝ)) ^ 2 ∧
          m * n ≤ 1024 * (approxDeg ℝ (orAndBool m n) (1 / 3 : ℝ)) ^ 2 ∧
          Real.sqrt ((m : ℝ) * n) / 32 ≤ (approxDeg ℝ (andOrBool m n) (1 / 3 : ℝ) : ℝ)) ∧
      (∀ k : Nat, 1025 ≤ k →
        PTFDegLe (andOrBool (k ^ 2) k) k ∧
          k < approxDeg ℝ (andOrBool (k ^ 2) k) (1 / 3 : ℝ) ∧
          k ^ 3 ≤ 1024 * (approxDeg ℝ (andOrBool (k ^ 2) k) (1 / 3 : ℝ)) ^ 2) ∧
      (∀ n : Nat, approxDeg ℝ (parityBool n) (1 / 3 : ℝ) = n) ∧
      (∀ m n k : Nat, 1 ≤ m → 1 ≤ n → 1 ≤ k →
        m * n * k ^ 2 ≤ 1024 * (approxDeg ℝ (compBlock (andOrBool m n) (parityBool k)) (1 / 3 : ℝ)) ^ 2)) ∧
    -- (4) Complexity-class bridges: depth-2 AC^0 ∩ TC^0 vs. PARITY, F_2 degree, & depth-3 TC^0 PRF
    (InAC0_3 balancedAndOrPrefix ∧ InTC0 balancedAndOrPrefix ∧
      (∀ n : Nat, 1 ≤ n →
        (∀ x : Word, x.length = n * n → balancedAndOrPrefix x = andOrWord n n x) ∧
          n ≤ 32 * approxDeg ℝ (andOrBool n n) (1 / 3 : ℝ)) ∧
      (InTC0 parityWord ∧ ¬ InAC0_3 parityWord) ∧
      (∀ n (x : Word), x.length = n → parityWord x = parityBool n (wordToAssign n x)) ∧
      (∀ n (p : F2Poly n), (∀ mask < 2 ^ n, p.eval mask = andAll n mask) →
        1 ≤ n → ¬ HasDegreeAtMost n (n - 1) p.coeffs) ∧
      (∀ n (p : F2Poly n), (∀ mask < 2 ^ n, p.eval mask = orAll n mask) →
        1 ≤ n → ¬ HasDegreeAtMost n (n - 1) p.coeffs) ∧
      (∀ A k invDenom (_F : TC0Depth3PRF A k invDenom) (P : TruthTableProperty),
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstDepth3TC0 P A k))) := by
  refine ⟨⟨fun n d f ε hε => approxDegGt_iff_exists_dual f hε,
      fun n f ε hε => approxDeg_rat_eq_real f hε,
      fun m n d₁ d₂ ψ_f ψ_g h1 h2 => dualBlockCompose_pureHighDeg h1 h2⟩,
    ⟨fun n hn => orBool_tight_theta_sqrt hn,
      fun d P hdeg hbnd => markov_endpoint_ineq hdeg hbnd⟩,
    ⟨fun m n hm hn => ⟨(bun_thaler_and_or_approxDeg_one_third hm hn).2.1,
        (bun_thaler_or_and_approxDeg_lb hm hn (by norm_num) (by norm_num)).2.1,
        (bun_thaler_and_or_approxDeg_one_third hm hn).2.2⟩,
      fun k hk => andOrBool_threshold_vs_approxDeg_separation hk,
      fun n => parityBool_approxDeg_eq n (by norm_num) (by norm_num),
      fun m n k hm hn hk => (bun_thaler_and_or_parity_lb hm hn hk (by norm_num) (by norm_num)).2⟩,
    ⟨balancedAndOrPrefix_in_AC0_3, balancedAndOrPrefix_in_TC0,
      fun n hn => ⟨fun x hx => balancedAndOrPrefix_eq_square n hx,
        bun_thaler_balanced_and_or_linear_lb hn⟩,
      ⟨parity_separates_TC0_from_AC0_3.1, parity_separates_TC0_from_AC0_3.2.1⟩,
      fun n x hx => parityWord_eq_parityBool n x hx,
      fun n p hrep hn => (andAll_unique_degree_n n p hrep).2.2.2 hn,
      fun n p hrep hn => (orAll_unique_degree_n n p hrep).2 hn |>.2,
      fun A k invDenom F P => (no_natural_proof_against_depth3_tc0_under_prf F P).1⟩⟩

end PNP.DualApproxDegreeBunThalerAtlas