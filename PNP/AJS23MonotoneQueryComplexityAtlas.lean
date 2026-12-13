/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AJS23MonotoneDecisionTreeCore
import PNP.AJS23QueryHierarchyTheorem
import PNP.AJS23RestrictedQueryCircuitsCore
import PNP.AJS23NegationAndCompletenessTheorem
import PNP.AC0DepthHierarchyHRST17Atlas
import PNP.ConstructiveKarpLipton
import PNP.HeytingFPBinaryBridge

/-!
# `AJS23` Monotone Query Complexity Grand Atlas (`§8.1`–`§8.4` & `BinaryMachine`)

Formalizes the Mathlib-free `AJS23` results, `BinaryMachine` polynomial-time witnesses, and
kernel `decide`/`rfl` sanity checks across Amireddy, Jayasurya, & Sarma,
*Power of Decision Trees with Monotone Queries* (`https://arxiv.org/abs/2301.00136`, *COCOON '20*,
`https://doi.org/10.1007/978-3-030-58150-3_23`), excluding `Thm 8.1`–`8.2` (`0` direct
`import Mathlib.*`).
-/

set_option autoImplicit false

namespace PNP.AJS23MonotoneQueryComplexityAtlas

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)
open PNP.AJS23MonotoneDecisionTreeCore (leVec leVec_iff wtVec wtVec_le IsMonotoneFn
  isMonotoneFn_const isMonotoneFn_and isMonotoneFn_or IsBoundaryChain evalBoundaryDNF
  MDT getElem_append_right_of_sub foldl_max_le_bound foldl_max_getD_le_bound
  le_foldl_max_start mem_le_foldl_max all_eq_true_of_filter_length_eq foldl_max_natAbs_le_bound
  prefixReadMDT prefixReadMDT_spec altPairsWord altPairsPrefixVec listOfFn_getD
  altPairsWord_prefixVec altPairs_alt_ge QTree bsearchBoundaryQTree bsearchBoundaryQTree_spec
  clog_two_two_mul_add_three sum_pair_path_lengths_le poly_mul_eq one_add_poly_le eval_lits_eq
  TDLRule TermDL evalTDLTerm evalTDLRules evalTDLRules_iff
  one_sub_mul_le_pow_rat two_mul_add_lt_pow2 div_ceil_bounds getD_mem_of_lt
  qtree_leafIdx_congr nat_add_one_le_pow_two pow_clog_two_le_two_mul qtree_leafCount_le_pow_height
  any_all_congr pow_r_ge_CM_mul inv_neg_mul_le coef_sum_le)

open PNP.AJS23QueryHierarchyTheorem
open PNP.AJS23RestrictedQueryCircuitsCore
open PNP.AJS23NegationAndCompletenessTheorem
open PNP.ABO84ProbAC0CircuitCore
open PNP.ABO84RandomizedAC0CollapseTheorem (evalWordCirc InAC0)
open ThresholdAndNaturalProofsFrontier (TC0GateOp TC0Circuit InTC0 ltfWireSum intSum intSum_nil
  intSum_cons intSum_append intSum_congr finRange_intSum_eq_range tc0EvalGates tc0Depths
  tc0GateDepth)
open AC0ParityLowerBound (AC0GateOp AC0Circuit)
open PNP.HeytingRefutationLattice (fstWord sndWord)

private theorem ltfWireSum_cons (ev : List Bool) (s : Nat) (ss : List Nat) (w : Int) (ws : List Int) :
    ltfWireSum ev (s :: ss) (w :: ws) =
      (if OracleCircuit.lookup ev s then w else 0) + ltfWireSum ev ss ws := by
  dsimp only [ltfWireSum]; rw [List.zip_cons_cons, intSum_cons]

/-! ## Section 2: `ω(log n)` & `o(log n)` Separations, `Lemma 8.1`, & `Theorem 1.2` (`AJS23` `§8.1`) -/

section RestrictedQuerySeparations

/-- Padded Shannon hard-slice language ignoring bits beyond the `m`-bit prefix. -/
def paddedHardLang (m S : Nat) (w : Word) : Bool :=
  ConstructiveKarpLipton.hardSliceLang S (w.take m)

/-- Replaces input wires `≥ m` in an `OracleCircuit.Gate` with constant `.falsum`. -/
def restrictGate (m : Nat) : OracleCircuit.Gate → OracleCircuit.Gate
  | .input i => if i < m then .input i else .falsum
  | g => g

/-- Restricts an `OracleCircuit.Circuit` to `m` inputs by zeroing wires `≥ m`. -/
def restrictCircuit (m : Nat) (C : OracleCircuit.Circuit) : OracleCircuit.Circuit :=
  { varCount := m, gates := C.gates.map (restrictGate m), output := C.output }

/-- `restrictCircuit m C` preserves `WellFormed`, shortens `encode` when `m ≤ C.varCount`,
and agrees with `evalPure C` on `m`-bit inputs zero-padded by `k` trailing `false` bits. -/
theorem restrictCircuit_spec (m : Nat) (C : OracleCircuit.Circuit) :
    (C.WellFormed → (restrictCircuit m C).WellFormed) ∧
    (m ≤ C.varCount → (OracleCircuit.encode (restrictCircuit m C)).length ≤
      (OracleCircuit.encode C).length) ∧
    (∀ (k : Nat) (z : Word), z.length = m →
      ConstructiveKarpLipton.evalPure (restrictCircuit m C) z =
        ConstructiveKarpLipton.evalPure C (z ++ List.replicate k false)) := by
  refine ⟨fun ⟨hout, hval⟩ => ⟨by simp [restrictCircuit, hout], fun ⟨i, hi⟩ => ?_⟩,
    fun hle => ?_, fun k z hzl => ?_⟩
  · simp only [restrictCircuit] at hi ⊢
    have hi' : i < C.gates.length := by simpa [List.length_map] using hi
    have hg := hval ⟨i, hi'⟩
    rw [List.getElem_map]
    cases hgi : C.gates[i]'hi' with
    | falsum | verum => simp [restrictGate, OracleCircuit.Gate.valid]
    | input idx =>
        dsimp only [restrictGate]; split_ifs with hlt
        · simp [OracleCircuit.Gate.valid, hlt]
        · simp [OracleCircuit.Gate.valid]
    | neg s | conj s _ | oracle s =>
        simp only [hgi] at hg; simpa [restrictGate, OracleCircuit.Gate.valid] using hg
  · have hlen_g : ∀ g : OracleCircuit.Gate,
        (OracleCircuit.encodeGate (restrictGate m g)).length ≤ (OracleCircuit.encodeGate g).length :=
      fun g => by cases g <;> simp [restrictGate, OracleCircuit.encodeGate]; split_ifs <;> simp [OracleCircuit.unary]
    have hlen_gs : ∀ gs : List OracleCircuit.Gate,
        (OracleCircuit.encodeGates (gs.map (restrictGate m))).length ≤ (OracleCircuit.encodeGates gs).length := by
      intro gs; induction gs with
      | nil => simp [OracleCircuit.encodeGates]
      | cons g gs ih =>
          simp only [List.map_cons, OracleCircuit.encodeGates, List.flatMap_cons, List.length_append]
          exact Nat.add_le_add (hlen_g g) ih
    simp only [OracleCircuit.encode, restrictCircuit, List.length_append, List.length_map,
      OracleCircuit.unary, List.length_replicate, List.length_singleton]
    have hg := hlen_gs C.gates; omega
  · have hev : ∀ (gs : List OracleCircuit.Gate) (prev : List Bool),
        OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle z (gs.map (restrictGate m)) prev =
          OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle
            (z ++ List.replicate k false) gs prev := by
      intro gs; induction gs with
      | nil => intro _; rfl
      | cons g gs ih =>
          intro prev; simp only [List.map_cons, OracleCircuit.evalGates]
          have hg_eq : (restrictGate m g).eval ConstructiveKarpLipton.emptyOracle z prev =
              g.eval ConstructiveKarpLipton.emptyOracle (z ++ List.replicate k false) prev := by
            cases g with
            | falsum | verum | neg _ | conj _ _ | oracle _ => rfl
            | input idx =>
                dsimp only [restrictGate, OracleCircuit.Gate.eval, OracleCircuit.lookup]
                split_ifs with hlt
                · rw [List.getElem?_append_left (by rw [hzl]; exact hlt)]
                · rw [List.getElem?_append_right (by rw [hzl]; omega), hzl]
                  simp [List.getElem?_replicate]; split_ifs <;> rfl
          rw [hg_eq]; exact ih _
    dsimp only [ConstructiveKarpLipton.evalPure, OracleCircuit.evaluate, restrictCircuit]
    rw [hev C.gates []]

/-- **`Proposition 8.1` (`DT_{ω(log n)}(mon-C) ⊈ P/poly`):**
1. *Finite slice:* whenever `m ≤ n` and `S + 1 ≤ 2 ^ m`, `paddedHardLang m S` has a height-`≤ m`
   monotone-projection `MDT n` yet no `OracleCircuit.Circuit` of bit-length `≤ S` computes it on
   `{0,1}^n`.
2. *Asymptotic `ω(log n)`:* for any superlogarithmic query budget `m : Nat → Nat` (`m n ≤ n` and
   `2 ^ m n` eventually exceeds `c * (n + 1) ^ k`), `paddedHardLang (m |w|) (2 ^ m |w| - 1)` is
   computed by height-`≤ m n` monotone `MDT n`s yet lies outside `ConstructiveKarpLipton.InPPoly`. -/
theorem ajs23_prop8_1 :
    (∀ {m n S : Nat}, m ≤ n → S + 1 ≤ 2 ^ m →
      (∃ t : MDT n, t.IsMonotone ∧ t.height ≤ m ∧
        ∀ x : Assignment n, t.eval x = paddedHardLang m S (wordOfFun x)) ∧
      ∀ C : OracleCircuit.Circuit, (OracleCircuit.encode C).length ≤ S →
        ¬ ConstructiveKarpLipton.ComputesSlice C (paddedHardLang m S) n) ∧
    (∀ m : Nat → Nat, (∀ n, m n ≤ n) →
      (∀ c k : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, c * (n + 1) ^ k + 1 ≤ 2 ^ m n) →
      let L : Word → Bool := fun w => paddedHardLang (m w.length) (2 ^ m w.length - 1) w
      (∀ n : Nat, ∃ t : MDT n, t.IsMonotone ∧ t.height ≤ m n ∧
        ∀ x : Assignment n, t.eval x = L (wordOfFun x)) ∧
      ¬ ConstructiveKarpLipton.InPPoly L) := by
  have hmdt : ∀ {m n S : Nat} (hmn : m ≤ n),
      ∃ t : MDT n, t.IsMonotone ∧ t.height ≤ m ∧
        ∀ x : Assignment n, t.eval x = paddedHardLang m S (wordOfFun x) := fun {m n S} hmn => by
    have hpr := prefixReadMDT_spec (ConstructiveKarpLipton.hardSliceLang S) m hmn []
    refine ⟨prefixReadMDT _ m hmn [], hpr.1, hpr.2.1, fun x => ?_⟩
    rw [hpr.2.2 x, List.append_nil]; rfl
  have hslice : ∀ {m n S : Nat} (C : OracleCircuit.Circuit), m ≤ n →
      (OracleCircuit.encode C).length ≤ S → S + 1 ≤ 2 ^ m →
      ¬ ConstructiveKarpLipton.ComputesSlice C (paddedHardLang m S) n :=
    fun {m n S} C hmn hlen hS ⟨hwf, hvc, hev⟩ => by
      have hrc := restrictCircuit_spec m C
      refine ConstructiveKarpLipton.shannon_hard_slice hS (restrictCircuit m C)
        (le_trans (hrc.2.1 (by omega)) hlen) ⟨hrc.1 hwf, rfl, fun z hzl => ?_⟩
      have hlen_zn : (z ++ List.replicate (n - m) false).length = n := by simp [hzl]; omega
      rw [hrc.2.2 (n - m) z hzl, hev _ hlen_zn]
      dsimp only [paddedHardLang]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  refine ⟨fun {m n S} hmn hS => ⟨hmdt hmn, fun C hlen => hslice C hmn hlen hS⟩, fun m hmn hsup => ⟨?_, ?_⟩⟩
  · intro n; obtain ⟨t, hm, hh, hev⟩ := hmdt (S := 2 ^ m n - 1) (hmn n)
    exact ⟨t, hm, hh, fun x => by
      rw [hev x]; simp only [paddedHardLang, wordOfFun, AC0DepthHierarchyHRST17Atlas.wordOfFun, List.length_ofFn]⟩
  · rintro ⟨c, k, hpoly⟩; obtain ⟨n₀, hn₀⟩ := hsup c k; obtain ⟨C, hClen, hwf, hvc, hev⟩ := hpoly n₀
    have hS : c * (n₀ + 1) ^ k + 1 ≤ 2 ^ m n₀ := hn₀ n₀ (le_refl _)
    exact hslice (S := 2 ^ m n₀ - 1) C (hmn n₀) (by omega) (by omega) ⟨hwf, hvc, fun w hw => by
      have := hev w hw; dsimp only at this; rwa [hw] at this⟩

/-- Gadget circuit for `w_{2j} ∧ ¬ w_{2j+1}` inside `altPairsAC0Circ`. -/
private def altPairGadget (n : Nat) (j : Fin (n / 2)) : AC0Circ n :=
  andMany [{ gates := [], output := .input ⟨2 * j.1, by have := j.2; omega⟩ true },
           { gates := [], output := .input ⟨2 * j.1 + 1, by have := j.2; omega⟩ false }]

/-- Explicit depth-2 `AC0Circ n` computing `altPairsWord` on `n`-bit words. -/
def altPairsAC0Circ (n : Nat) : AC0Circ n :=
  orMany ((List.finRange (n / 2)).map (altPairGadget n))

/-- **`Proposition 8.2` (`alt = Ω(n) ⇒ ∉ DT_{o(log n)}(mon-C)` + Concrete `AC⁰` Witness):**
1. Any monotone `MDT n` computing `f` with `a ≤ alt f` has height `≥ Nat.clog 2 (a + 1)`.
2. `altPairsWord` lies in depth-2 `InAC0`, yet at every even length `2 * m` has `2 * m ≤ alt`,
   forcing height `≥ Nat.clog 2 (2 * m + 1)`. -/
theorem ajs23_prop8_2 :
    (∀ {n a : Nat} (f : Assignment n → Bool), a ≤ AJS23MonotoneDecisionTreeCore.alt f →
      ∀ t : MDT n, t.IsMonotone → (∀ x, t.eval x = f x) → Nat.clog 2 (a + 1) ≤ t.height) ∧
    InAC0 altPairsWord ∧
    ∀ m : Nat, 2 * m ≤ AJS23MonotoneDecisionTreeCore.alt
      (fun x : Assignment (2 * m) => altPairsWord (wordOfFun x)) := by
  refine ⟨fun {n a} f ha t hm hev =>
      le_trans (Nat.clog_mono_right 2 (by omega)) ((ajs23_thm4_1 f).2 t hm hev), ?_, altPairs_alt_ge⟩
  have hg : ∀ (n : Nat) (j : Fin (n / 2)),
      (altPairGadget n j).WellFormed ∧ (altPairGadget n j).depth ≤ 1 ∧ (altPairGadget n j).size = 1 ∧
      ∀ x : Assignment n, (altPairGadget n j).eval x = (x ⟨2 * j.1, by have := j.2; omega⟩ &&
        !x ⟨2 * j.1 + 1, by have := j.2; omega⟩) := by
    intro n j; have hj := j.2
    let lits : List (AC0Circ n) :=
      [{ gates := [], output := .input ⟨2 * j.1, by omega⟩ true },
       { gates := [], output := .input ⟨2 * j.1 + 1, by omega⟩ false }]
    have hwf : ∀ D ∈ lits, D.WellFormed := fun D hD => by
      simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl <;> exact ⟨rfl, fun ⟨_, hi⟩ => absurd hi (Nat.not_lt_zero _)⟩
    refine ⟨andMany_wellFormed hwf, andMany_depth_le hwf 0 (fun D hD => by
        simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hD
        rcases hD with rfl | rfl <;> simp [AC0Circ.depth, gateDepths, gateDepthsFrom]),
      by rw [altPairGadget]; exact andMany_size hwf, fun x => by
        rw [altPairGadget, andMany_eval hwf]
        simp only [lits, List.all_cons, List.all_nil, Bool.and_true, AC0Circ.eval, WireRef.eval, evalGates]
        cases x ⟨2 * j.1, by omega⟩ <;> cases x ⟨2 * j.1 + 1, by omega⟩ <;> rfl⟩
  have hmem : ∀ {n} D, D ∈ ((List.finRange (n / 2)).map (altPairGadget n)) → D.WellFormed := by
    intro n D hD; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hD; exact (hg n j).1
  refine ⟨2, 1, 1, altPairsAC0Circ, fun n => orMany_wellFormed (hmem (n := n)),
    fun n => orMany_depth_le (hmem (n := n)) 1 (fun C hC => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC; exact (hg n j).2.1), fun n => ?_, fun n w hw => ?_⟩
  · rw [altPairsAC0Circ, orMany_size (hmem (n := n))]
    have hconst1 : ∀ l : List (AC0Circ n), (∀ C ∈ l, C.size = 1) → (l.map AC0Circ.size).sum = l.length := by
      intro l hl; induction l with
      | nil => simp
      | cons C Cs ih => simp [hl C List.mem_cons_self, ih fun D hD => hl D (List.mem_cons_of_mem _ hD)]; omega
    rw [hconst1 _ fun C hC => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC; exact (hg n j).2.2.1,
      List.length_map, List.length_finRange, Nat.one_mul, Nat.pow_one]; omega
  · have hwl := (ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw
    have hlu : ∀ idx (hi : idx < n),
        HardnessVsRandomnessNW.wordToFinVec n w ⟨idx, hi⟩ = w[idx]'(by rw [hwl]; exact hi) := fun idx hi => by
      simp [HardnessVsRandomnessNW.wordToFinVec, OracleCircuit.lookup, List.getElem?_eq_getElem (by rw [hwl]; exact hi)]
    have hgd : ∀ idx (hi : idx < n), w.getD idx false = w[idx]'(by rw [hwl]; exact hi) := fun idx hi => by
      simp [List.getElem?_eq_getElem (by rw [hwl]; exact hi)]
    dsimp only [evalWordCirc, altPairsAC0Circ]; rw [orMany_eval (hmem (n := n))]
    dsimp only [altPairsWord]; rw [hwl]; apply Bool.eq_iff_iff.mpr
    simp only [List.any_map, List.any_eq_true, Function.comp_def, List.mem_finRange, true_and,
      List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨fun ⟨j, hj⟩ => ⟨j.1, j.2, by
        rw [(hg n j).2.2.2, hlu _ (by have := j.2; omega), hlu _ (by have := j.2; omega)] at hj
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hj
        rw [hgd _ (by have := j.2; omega), hgd _ (by have := j.2; omega)]; exact hj⟩,
      fun ⟨j, hj, hb1, hb2⟩ => ⟨⟨j, hj⟩, by
        rw [(hg n ⟨j, hj⟩).2.2.2, hlu _ (by omega), hlu _ (by omega)]
        simp only [Bool.and_eq_true, Bool.not_eq_true']
        rw [hgd _ (by omega)] at hb1; rw [hgd _ (by omega)] at hb2; exact ⟨hb1, hb2⟩⟩⟩

/-- Shared compiler turning weighted `(litPath, weight)` pairs into a `TC0Circuit` of depth `≤ d + 2`. -/
private def compileLitPairList (lits : List (TC0Circuit × Bool)) (off : Nat) :
    List TC0GateOp × List Nat × List Int :=
  match lits with
  | [] => ([], [], [])
  | (F, dir) :: rest =>
      let sh := F.gates.map (shiftTC0Gate off)
      let fw := off + F.output
      if dir then
        let recRes := compileLitPairList rest (off + F.gates.length)
        (sh ++ recRes.1, fw :: recRes.2.1, 1 :: recRes.2.2)
      else
        let nw := off + F.gates.length
        let recRes := compileLitPairList rest (off + F.gates.length + 1)
        (sh ++ [.neg fw] ++ recRes.1, nw :: recRes.2.1, 1 :: recRes.2.2)

private def compileWeightedPathsAux (off : Nat) :
    List (List (TC0Circuit × Bool) × Int) → List TC0GateOp × List Nat × List Int
  | [] => ([], [], [])
  | (lits, wt) :: rest =>
      let litRes := compileLitPairList lits off
      let andIdx := off + litRes.1.length
      let andG := TC0GateOp.ltf litRes.2.1 litRes.2.2 (lits.length : Int)
      let recRes := compileWeightedPathsAux (andIdx + 1) rest
      (litRes.1 ++ [andG] ++ recRes.1, andIdx :: recRes.2.1, wt :: recRes.2.2)

/-- Compiles weighted `(path, weight)` pairs into a single `TC0Circuit` outputting
`decide (thresh ≤ ∑ (if evalPath p then wt else 0))`. -/
def compileWeightedPathsToTC0 (n : Nat) (thresh : Int)
    (paths : List (List (TC0Circuit × Bool) × Int)) : TC0Circuit :=
  let comp := compileWeightedPathsAux 0 paths
  { varCount := n
    gates := comp.1 ++ [.ltf comp.2.1 comp.2.2 thresh]
    output := comp.1.length }

-- Compilation specification for `compileLitPairList`.
private theorem compileLitPairList_spec {n d W : Nat} :
    ∀ (lits : List (TC0Circuit × Bool)) (off : Nat),
      (∀ pr ∈ lits, pr.1.WellFormed ∧ pr.1.varCount = n ∧ pr.1.depth ≤ d ∧
        pr.1.maxAbsWeight ≤ W) →
      let c := compileLitPairList lits off
      c.2.1.length = lits.length ∧ c.2.2.length = lits.length ∧
      (∀ w ∈ c.2.2, w = (1 : Int)) ∧
      (∀ out ∈ c.2.1, out < off + c.1.length) ∧
      (∀ g ∈ c.1, gateMaxAbsWeight g ≤ max W 1) ∧
      (∀ i (hi : i < c.1.length), c.1[i].valid n (off + i) = true) ∧
      (∀ ds, ds.length = off →
        let ds' := c.1.foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds
        ds'.length = off + c.1.length ∧
        (∀ out ∈ c.2.1, ds'.getD out 0 ≤ d) ∧
        ∀ i, off ≤ i → i < ds'.length → ds'.getD i 0 ≤ d) ∧
      (∀ w prev, prev.length = off →
        let ev := c.1.foldl (fun acc g => acc ++ [g.eval w acc]) prev
        ev.length = off + c.1.length ∧
        ltfWireSum ev c.2.1 c.2.2 =
          ((lits.filter fun pr => pr.1.eval w == pr.2).length : Int)) := by
  intro lits; induction lits with
  | nil =>
      intro off _
      refine ⟨rfl, rfl, (fun _ h => by cases h), (fun _ h => by cases h),
        (fun _ h => by cases h), (fun _ hi => absurd hi (Nat.not_lt_zero _)),
        (fun ds hds => ⟨by simp [compileLitPairList, hds], (fun _ h => by cases h),
          fun _ _ hlt => by simp [compileLitPairList, hds] at hlt; omega⟩),
        (fun w prev hp => ⟨by simp [compileLitPairList, hp],
          by dsimp only [compileLitPairList, ltfWireSum, intSum]; rfl⟩)⟩
  | cons pr rest ih =>
      rcases pr with ⟨F, dir⟩
      intro off hlits
      have hF := hlits (F, dir) List.mem_cons_self
      have hFval : ∀ i (hi : i < F.gates.length), F.gates[i].valid n i = true := fun i hi => by
        have := hF.1.2 ⟨i, hi⟩; rwa [hF.2.1] at this
      have hsh := tc0Shift_eval_and_depth n F.gates hFval
      have hds_f : ∀ ds, ds.length = off → (F.gates.map (shiftTC0Gate off)).foldl
          (fun acc g => acc ++ [tc0GateDepth acc g]) ds = ds ++ tc0Depths F.gates := fun ds hds => by
        rw [← hds]; exact hsh.2.1 ds
      have hev_f : ∀ w prev, prev.length = off → (F.gates.map (shiftTC0Gate off)).foldl
          (fun acc g => acc ++ [g.eval w acc]) prev = prev ++ tc0EvalGates w F.gates [] := fun w prev hp => by
        rw [← hp]; exact hsh.2.2 w prev
      have hmwF : ∀ g ∈ F.gates.map (shiftTC0Gate off), gateMaxAbsWeight g ≤ max W 1 := fun g hg => by
        obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg; rw [(shiftTC0Gate_props off g0).2]
        exact le_trans ((tc0_maxAbsWeight_le_iff F W).mp hF.2.2.2 g0 hg0) (Nat.le_max_left _ _)
      have hdpF : ∀ ds suf, ds.length = off → ∀ k (hk : k < F.gates.length),
          ((ds ++ tc0Depths F.gates) ++ suf).getD (off + k) 0 ≤ d := fun ds suf hds k hk => by
        have hm : k < (tc0Depths F.gates).length := by rw [tc0Depths_length_eq]; exact hk
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [List.length_append, hds, tc0Depths_length_eq]; omega),
          List.getElem?_append_right (by rw [hds]; omega), hds, Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem hm, Option.getD_some]
        exact le_trans (mem_le_foldl_max _ _ 0 (List.getElem_mem hm)) hF.2.2.1
      cases dir with
      | true =>
          have hrec := ih (off + F.gates.length) fun q hq => hlits q (List.mem_cons_of_mem _ hq)
          have hFs := hF.1.1; dsimp only at hFs
          refine ⟨by simp [compileLitPairList, hrec.1], by simp [compileLitPairList, hrec.2.1],
            fun w hw => by rcases List.mem_cons.mp hw with rfl | h; exact rfl; exact hrec.2.2.1 w h,
            fun out ho => by
              rcases List.mem_cons.mp ho with rfl | h <;>
                simp only [compileLitPairList, ↓reduceIte, List.length_append, List.length_map]
              · omega
              · have := hrec.2.2.2.1 out h; omega,
            fun g hg => by
              simp only [compileLitPairList, ↓reduceIte, List.mem_append] at hg
              rcases hg with h | h; exact hmwF g h; exact hrec.2.2.2.2.1 g h,
            fun i hi => by
              simp only [compileLitPairList, ↓reduceIte, List.length_append, List.length_map] at hi ⊢
              by_cases hlt : i < F.gates.length
              · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]; exact hsh.1 off i hlt
              · rw [getElem_append_right_of_sub (j := i - F.gates.length) _ (by simp; omega)
                  (by omega) (by simp)]
                simpa [show off + F.gates.length + (i - F.gates.length) = off + i by omega] using
                  hrec.2.2.2.2.2.1 (i - F.gates.length) (by omega),
            fun ds hds => ?_, fun w prev hp => ?_⟩
          · have hln1 : (ds ++ tc0Depths F.gates).length = off + F.gates.length := by
              rw [List.length_append, hds, tc0Depths_length_eq]
            have hrec_d := hrec.2.2.2.2.2.2.1 (ds ++ tc0Depths F.gates) hln1
            simp only [compileLitPairList, ↓reduceIte, List.foldl_append]; rw [hds_f ds hds]
            obtain ⟨suf, hsuf⟩ := tc0Depths_exists_suf _ (ds ++ tc0Depths F.gates)
            refine ⟨by rw [hrec_d.1, List.length_append, List.length_map]; omega,
              fun out ho => by
                rcases List.mem_cons.mp ho with rfl | h
                · rw [hsuf]; exact hdpF ds suf hds F.output hF.1.1
                · exact hrec_d.2.1 out h,
              fun i hge hlt => by
                by_cases hltF : i < off + F.gates.length
                · rw [hsuf, show i = off + (i - off) by omega]; exact hdpF ds suf hds (i - off) (by omega)
                · exact hrec_d.2.2 i (by omega) hlt⟩
          · have hln1 : (prev ++ tc0EvalGates w F.gates []).length = off + F.gates.length := by
              rw [List.length_append, hp, tc0EvalGates_length_eq, List.length_nil, Nat.zero_add]
            have hrec_e := hrec.2.2.2.2.2.2.2 w (prev ++ tc0EvalGates w F.gates []) hln1
            simp only [compileLitPairList, ↓reduceIte, List.foldl_append]; rw [hev_f w prev hp]
            refine ⟨by dsimp only at hrec_e; rw [hrec_e.1, List.length_append, List.length_map]; omega, ?_⟩
            rw [ltfWireSum_cons]
            obtain ⟨suf, hsuf⟩ := tc0EvalGates_exists_suf w _ (prev ++ tc0EvalGates w F.gates [])
            have hlu_F : OracleCircuit.lookup (List.foldl (fun acc g => acc ++ [g.eval w acc])
                (prev ++ tc0EvalGates w F.gates [])
                (compileLitPairList rest (off + F.gates.length)).1) (off + F.output) = F.eval w := by
              dsimp only [ThresholdAndNaturalProofsFrontier.TC0Circuit.eval]
              change OracleCircuit.lookup (tc0EvalGates w _ (prev ++ tc0EvalGates w F.gates [])) _ = _
              rw [hsuf]; dsimp only [OracleCircuit.lookup]
              rw [List.getElem?_append_left (by rw [hln1]; exact Nat.add_lt_add_left hF.1.1 off),
                List.getElem?_append_right (by rw [hp]; exact Nat.le_add_right off F.output),
                hp, Nat.add_sub_cancel_left]
            rw [hlu_F, hrec_e.2]; simp only [List.filter_cons]; cases F.eval w <;> simp [Nat.add_comm]
      | false =>
          have hrec := ih (off + F.gates.length + 1) fun q hq => hlits q (List.mem_cons_of_mem _ hq)
          have hFs := hF.1.1; dsimp only at hFs
          refine ⟨by simp [compileLitPairList, hrec.1], by simp [compileLitPairList, hrec.2.1],
            fun w hw => by rcases List.mem_cons.mp hw with rfl | h; exact rfl; exact hrec.2.2.1 w h,
            fun out ho => by
              rcases List.mem_cons.mp ho with rfl | h <;> simp only [compileLitPairList,
                Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_map, List.length_singleton]
              · omega
              · have := hrec.2.2.2.1 out h; omega,
            fun g hg => by
              simp only [compileLitPairList, Bool.false_eq_true, ↓reduceIte, List.mem_append,
                List.mem_singleton] at hg
              rcases hg with (h | rfl) | h
              · exact hmwF g h
              · simp [gateMaxAbsWeight]
              · exact hrec.2.2.2.2.1 g h,
            fun i hi => by
              simp only [compileLitPairList, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
                List.length_append, List.length_map, List.length_cons, List.length_nil] at hi ⊢
              by_cases hlt : i < F.gates.length
              · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]; exact hsh.1 off i hlt
              · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_map]
                by_cases hmid : i - F.gates.length < 1
                · have hie : i = F.gates.length := by omega
                  subst hie; rw [List.getElem_append_left (by simp)]
                  simp only [Nat.sub_self, List.getElem_cons_zero, TC0GateOp.valid, decide_eq_true_eq]
                  omega
                · rw [getElem_append_right_of_sub (j := i - F.gates.length - 1) _ (by simp; omega)
                    (by omega) (by simp)]
                  simpa [show off + F.gates.length + 1 + (i - F.gates.length - 1) = off + i by omega] using
                    hrec.2.2.2.2.2.1 (i - F.gates.length - 1) (by omega),
            fun ds hds => ?_, fun w prev hp => ?_⟩
          · have hln1 : (ds ++ tc0Depths F.gates).length = off + F.gates.length := by
              rw [List.length_append, hds, tc0Depths_length_eq]
            have hnd : tc0GateDepth (ds ++ tc0Depths F.gates) (.neg (off + F.output)) ≤ d := by
              rw [tc0GateDepth]; simpa using hdpF ds [] hds F.output hF.1.1
            let dsMid := ds ++ tc0Depths F.gates ++
              [tc0GateDepth (ds ++ tc0Depths F.gates) (.neg (off + F.output))]
            have hln2 : dsMid.length = off + F.gates.length + 1 := by
              dsimp only [dsMid]; rw [List.length_append, List.length_singleton, hln1]
            have hrec_d := hrec.2.2.2.2.2.2.1 dsMid hln2
            simp only [compileLitPairList, Bool.false_eq_true, ↓reduceIte, List.foldl_append,
              List.foldl_cons, List.foldl_nil]
            rw [hds_f ds hds]; obtain ⟨suf, hsuf⟩ := tc0Depths_exists_suf _ dsMid
            have hgetN : (dsMid ++ suf).getD (off + F.gates.length) 0 ≤ d := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hln2]; omega),
                List.getElem?_append_right (by rw [hln1]), hln1, Nat.sub_self, List.getElem?_cons_zero,
                Option.getD_some]; exact hnd
            refine ⟨by dsimp only at hrec_d; simp only [List.length_append, List.length_map,
                List.length_cons, List.length_nil] at hrec_d ⊢; rw [hrec_d.1]; omega,
              fun out ho => by
                rcases List.mem_cons.mp ho with rfl | h
                · change ((compileLitPairList rest (off + F.gates.length + 1)).1.foldl
                      (fun acc g => acc ++ [tc0GateDepth acc g]) dsMid).getD (off + F.gates.length) 0 ≤ d
                  rw [hsuf]; exact hgetN
                · exact hrec_d.2.1 out h,
              fun i hge hlt => by
                by_cases hltF : i < off + F.gates.length
                · have hg := hdpF ds (tc0GateDepth (ds ++ tc0Depths F.gates)
                      (.neg (off + F.output)) :: suf) hds (i - off) (by omega)
                  change ((compileLitPairList rest (off + F.gates.length + 1)).1.foldl
                      (fun acc g => acc ++ [tc0GateDepth acc g]) dsMid).getD i 0 ≤ d
                  rw [hsuf]; simpa [dsMid, List.append_assoc, show off + (i - off) = i by omega] using hg
                · by_cases hneg : i = off + F.gates.length
                  · subst hneg
                    change ((compileLitPairList rest (off + F.gates.length + 1)).1.foldl
                        (fun acc g => acc ++ [tc0GateDepth acc g]) dsMid).getD
                        (off + F.gates.length) 0 ≤ d
                    rw [hsuf]; exact hgetN
                  · exact hrec_d.2.2 i (by omega) hlt⟩
          · have hln1 : (prev ++ tc0EvalGates w F.gates []).length = off + F.gates.length := by
              rw [List.length_append, hp, tc0EvalGates_length_eq, List.length_nil, Nat.zero_add]
            let evMid := prev ++ tc0EvalGates w F.gates [] ++
              [(TC0GateOp.neg (off + F.output)).eval w (prev ++ tc0EvalGates w F.gates [])]
            have hln2 : evMid.length = off + F.gates.length + 1 := by
              dsimp only [evMid]; rw [List.length_append, List.length_singleton, hln1]
            have hrec_e := hrec.2.2.2.2.2.2.2 w evMid hln2
            have hev_neg : (TC0GateOp.neg (off + F.output)).eval w (prev ++ tc0EvalGates w F.gates []) =
                !F.eval w := by
              dsimp only [TC0GateOp.eval, OracleCircuit.lookup,
                ThresholdAndNaturalProofsFrontier.TC0Circuit.eval]
              rw [List.getElem?_append_right (by rw [hp]; exact Nat.le_add_right off F.output),
                hp, Nat.add_sub_cancel_left]
            simp only [compileLitPairList, Bool.false_eq_true, ↓reduceIte, List.foldl_append,
              List.foldl_cons, List.foldl_nil]
            rw [hev_f w prev hp]
            refine ⟨by dsimp only at hrec_e; simp only [List.length_append, List.length_map,
                List.length_cons, List.length_nil]; rw [hrec_e.1]; omega, ?_⟩
            rw [ltfWireSum_cons]; obtain ⟨suf, hsuf⟩ := tc0EvalGates_exists_suf w _ evMid
            have hlu_N : OracleCircuit.lookup (List.foldl (fun acc g => acc ++ [g.eval w acc]) evMid
                (compileLitPairList rest (off + F.gates.length + 1)).1) (off + F.gates.length) =
                !F.eval w := by
              change OracleCircuit.lookup (tc0EvalGates w _ evMid) _ = _
              rw [hsuf]; dsimp only [OracleCircuit.lookup]
              rw [List.getElem?_append_left (by rw [hln2]; omega),
                List.getElem?_append_right (by rw [hln1]), hln1, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]; exact hev_neg
            rw [hlu_N, hrec_e.2]; simp only [List.filter_cons]; cases F.eval w <;> simp [Nat.add_comm]

-- Compilation specification for `compileWeightedPathsAux`.
private theorem compileWeightedPathsAux_spec {n d W B : Nat} :
    ∀ (paths : List (List (TC0Circuit × Bool) × Int)) (off : Nat),
      (∀ pw ∈ paths, (∀ pr ∈ pw.1, pr.1.WellFormed ∧ pr.1.varCount = n ∧
        pr.1.depth ≤ d ∧ pr.1.maxAbsWeight ≤ W) ∧ pw.2.natAbs ≤ B) →
      let c := compileWeightedPathsAux off paths
      c.2.1.length = paths.length ∧ c.2.2.length = paths.length ∧
      (∀ w ∈ c.2.2, w.natAbs ≤ B) ∧
      (∀ out ∈ c.2.1, out < off + c.1.length) ∧
      (∀ g ∈ c.1, gateMaxAbsWeight g ≤ max W 1) ∧
      (∀ i (hi : i < c.1.length), c.1[i].valid n (off + i) = true) ∧
      (∀ ds, ds.length = off →
        let ds' := c.1.foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds
        ds'.length = off + c.1.length ∧
        (∀ out ∈ c.2.1, ds'.getD out 0 ≤ d + 1) ∧
        ∀ i, off ≤ i → i < ds'.length → ds'.getD i 0 ≤ d + 1) ∧
      (∀ w prev, prev.length = off →
        let ev := c.1.foldl (fun acc g => acc ++ [g.eval w acc]) prev
        ev.length = off + c.1.length ∧
        ltfWireSum ev c.2.1 c.2.2 =
          intSum paths fun pw =>
            if pw.1.all (fun pr => pr.1.eval w == pr.2) then pw.2 else 0) := by
  intro paths; induction paths with
  | nil =>
      intro off _
      refine ⟨rfl, rfl, (fun _ h => by cases h), (fun _ h => by cases h),
        (fun _ h => by cases h), (fun _ hi => absurd hi (Nat.not_lt_zero _)),
        (fun ds hds => ⟨by simp [compileWeightedPathsAux, hds], (fun _ h => by cases h),
          fun _ _ hlt => by simp [compileWeightedPathsAux, hds] at hlt; omega⟩),
        (fun w prev hp => ⟨by simp [compileWeightedPathsAux, hp],
          by dsimp only [compileWeightedPathsAux, ltfWireSum, intSum]; rfl⟩)⟩
  | cons pw rest ih =>
      rcases pw with ⟨lits, wt⟩
      intro off hpaths
      have hpw := hpaths (lits, wt) List.mem_cons_self
      have hlit := compileLitPairList_spec (n := n) (d := d) (W := W) lits off hpw.1
      set litC := compileLitPairList lits off
      have hrec := ih (off + litC.1.length + 1)
        fun q hq => hpaths q (List.mem_cons_of_mem _ hq)
      have hr1_len := hrec.1
      have hr2_len := hrec.2.1
      dsimp only [litC] at hr1_len hr2_len
      refine ⟨by simp [compileWeightedPathsAux, hr1_len], by simp [compileWeightedPathsAux, hr2_len],
        fun w hw => by
          rcases List.mem_cons.mp (by simpa [compileWeightedPathsAux] using hw) with rfl | h
          · exact hpw.2
          · exact hrec.2.2.1 w h,
        fun out ho => by
          rcases List.mem_cons.mp (by simpa [compileWeightedPathsAux] using ho) with rfl | h <;>
            simp only [compileWeightedPathsAux, List.length_append, List.length_cons, List.length_nil]
          · omega
          · have := hrec.2.2.2.1 out h; dsimp only [litC] at this; omega,
        fun g hg => by
          simp only [compileWeightedPathsAux, List.mem_append, List.mem_singleton] at hg
          rcases hg with (hg1 | rfl) | hg2
          · exact hlit.2.2.2.2.1 g hg1
          · dsimp only [gateMaxAbsWeight]
            exact le_trans (foldl_max_natAbs_le_bound _ 0 1 (Nat.zero_le _) fun w hw => by
              rw [hlit.2.2.1 w hw]; decide) (Nat.le_max_right _ _)
          · exact hrec.2.2.2.2.1 g hg2,
        fun i hi => by
          simp only [compileWeightedPathsAux, List.append_assoc, List.length_append,
            List.length_cons, List.length_nil] at hi ⊢
          by_cases hlt : i < litC.1.length
          · rw [List.getElem_append_left (by dsimp only [litC] at hlt; exact hlt)]
            exact hlit.2.2.2.2.2.1 i hlt
          · dsimp only [litC] at hlt; rw [List.getElem_append_right (by omega)]
            by_cases hmid : i - (compileLitPairList lits off).1.length < 1
            · have hie : i = (compileLitPairList lits off).1.length := by omega
              subst hie; rw [List.getElem_append_left (by simp)]
              simp only [Nat.sub_self, List.getElem_cons_zero, TC0GateOp.valid,
                Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
              exact ⟨by rw [hlit.1, hlit.2.1], fun out ho => by have := hlit.2.2.2.1 out ho; omega⟩
            · have hi_len : i < (compileLitPairList lits off).1.length + 1 +
                  (compileWeightedPathsAux (off + litC.1.length + 1) rest).1.length := by
                dsimp only [litC] at hi ⊢; simp only [Nat.add_assoc] at hi ⊢; omega
              rw [getElem_append_right_of_sub (j := i - (compileLitPairList lits off).1.length - 1)
                _ (by simp; omega) (by dsimp only [litC] at hi_len; omega) (by simp)]
              have h6 := hrec.2.2.2.2.2.1 (i - (compileLitPairList lits off).1.length - 1)
                (by dsimp only [litC] at hi_len ⊢; omega)
              dsimp only [litC] at h6
              rwa [show off + (compileLitPairList lits off).1.length + 1 +
                (i - (compileLitPairList lits off).1.length - 1) = off + i by omega] at h6,
        fun ds hds => ?_, fun w prev hp => ?_⟩
      · have hdl := hlit.2.2.2.2.2.2.1 ds hds
        set ds1 := litC.1.foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds
        set andG := TC0GateOp.ltf litC.2.1 litC.2.2 (lits.length : Int)
        have hand_d : tc0GateDepth ds1 andG ≤ d + 1 := by
          simp only [andG, tc0GateDepth]
          have := foldl_max_getD_le_bound litC.2.1 ds1 0 d (Nat.zero_le _) hdl.2.1; omega
        set ds2 := ds1 ++ [tc0GateDepth ds1 andG]
        have hln2 : ds2.length = off + litC.1.length + 1 := by simp [ds2, hdl.1]
        have hrec_d := hrec.2.2.2.2.2.2.1 ds2 hln2
        simp only [compileWeightedPathsAux, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨suf, hsuf⟩ := tc0Depths_exists_suf _ ds2
        have hgetA : (ds2 ++ suf).getD (off + litC.1.length) 0 ≤ d + 1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hln2]; omega),
            List.getElem?_append_right (by rw [hdl.1]), hdl.1, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]; exact hand_d
        refine ⟨by dsimp only [litC] at hrec_d ⊢
                   simp only [List.length_append, List.length_cons, List.length_nil] at hrec_d ⊢
                   rw [hrec_d.1]; omega,
          fun out ho => by
            rcases List.mem_cons.mp ho with rfl | h
            · change ((compileWeightedPathsAux (off + litC.1.length + 1) rest).1.foldl
                (fun acc g => acc ++ [tc0GateDepth acc g]) ds2).getD (off + litC.1.length) 0 ≤ d + 1
              rw [hsuf]; exact hgetA
            · exact hrec_d.2.1 out h,
          fun i hge hlt => by
            by_cases hlt1 : i < ds1.length
            · rw [hsuf, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [ds2]; omega),
                List.getElem?_append_left hlt1]
              exact le_trans (hdl.2.2 i hge hlt1) (Nat.le_succ _)
            · by_cases ha : i = off + litC.1.length
              · subst ha
                change ((compileWeightedPathsAux (off + litC.1.length + 1) rest).1.foldl
                  (fun acc g => acc ++ [tc0GateDepth acc g]) ds2).getD (off + litC.1.length) 0 ≤ d + 1
                rw [hsuf]; exact hgetA
              · exact hrec_d.2.2 i (by rw [hdl.1] at hlt1; omega) hlt⟩
      · have hevl := hlit.2.2.2.2.2.2.2 w prev hp
        set ev1 := litC.1.foldl (fun acc g => acc ++ [g.eval w acc]) prev
        set andG := TC0GateOp.ltf litC.2.1 litC.2.2 (lits.length : Int)
        have hand_e : andG.eval w ev1 = lits.all (fun pr => pr.1.eval w == pr.2) := by
          dsimp only [andG, TC0GateOp.eval]; rw [hevl.2]; apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          have hfl_le := List.length_filter_le (fun pr => pr.1.eval w == pr.2) lits
          exact ⟨fun hge => all_eq_true_of_filter_length_eq lits _ (by omega),
            fun hall => by rw [List.filter_eq_self.mpr (List.all_eq_true.mp hall)]⟩
        set ev2 := ev1 ++ [andG.eval w ev1]
        have hln2 : ev2.length = off + litC.1.length + 1 := by simp [ev2, hevl.1]
        have hrec_e := hrec.2.2.2.2.2.2.2 w ev2 hln2
        simp only [compileWeightedPathsAux, List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine ⟨by dsimp only [litC] at hrec_e ⊢
                   simp only [List.length_append, List.length_cons, List.length_nil] at hrec_e ⊢
                   rw [hrec_e.1]; omega, ?_⟩
        rw [ltfWireSum_cons]
        obtain ⟨suf, hsuf⟩ := tc0EvalGates_exists_suf w _ ev2
        have hlu_A : OracleCircuit.lookup (List.foldl (fun acc g => acc ++ [g.eval w acc])
            ev2 (compileWeightedPathsAux (off + litC.1.length + 1) rest).1)
            (off + litC.1.length) = lits.all (fun pr => pr.1.eval w == pr.2) := by
          change OracleCircuit.lookup (tc0EvalGates w _ ev2) _ = _
          rw [hsuf]; dsimp only [OracleCircuit.lookup]
          rw [List.getElem?_append_left (by rw [hln2]; omega), List.getElem?_append_right (by rw [hevl.1]),
            hevl.1, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hand_e]
        rw [hlu_A, hrec_e.2, intSum_cons]

/-- Full specification for `compileWeightedPathsToTC0` (depth `≤ d + 2`, well-formedness, weights
`≤ max (max W B) 1`, gate bound, and exact weighted threshold semantics). -/
theorem compileWeightedPathsToTC0_spec {n d W B : Nat} (thresh : Int)
    (paths : List (List (TC0Circuit × Bool) × Int))
    (hpaths : ∀ pw ∈ paths, (∀ pr ∈ pw.1, pr.1.WellFormed ∧ pr.1.varCount = n ∧
      pr.1.depth ≤ d ∧ pr.1.maxAbsWeight ≤ W) ∧ pw.2.natAbs ≤ B) :
    let C := compileWeightedPathsToTC0 n thresh paths
    C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ d + 2 ∧
    C.maxAbsWeight ≤ max (max W B) 1 ∧
    (∀ S : Nat, (∀ pw ∈ paths, ∀ pr ∈ pw.1, pr.1.gates.length ≤ S) →
      C.gates.length ≤ 1 + paths.length * (1 + (paths.map (·.1.length)).sum * (S + 1))) ∧
    ∀ w : Word,
      C.eval w = decide (thresh ≤ intSum paths fun pw =>
        if pw.1.all (fun pr => pr.1.eval w == pr.2) then pw.2 else 0) := by
  have hcomp := compileWeightedPathsAux_spec (n := n) (d := d) (W := W) (B := B) paths 0 hpaths
  set c := compileWeightedPathsAux 0 paths
  refine ⟨⟨by simp [compileWeightedPathsToTC0], fun ⟨i, hi⟩ => ?_⟩, rfl, ?_, ?_, ?_, fun w => ?_⟩
  · let gs := c.1 ++ [TC0GateOp.ltf c.2.1 c.2.2 thresh]
    have hget : (compileWeightedPathsToTC0 n thresh paths).gates[i] = gs[i]'(show i < gs.length from hi) := rfl
    have hvc : (compileWeightedPathsToTC0 n thresh paths).varCount = n := rfl
    rw [hget, hvc]
    by_cases hlt : i < c.1.length
    · dsimp only [gs]; rw [List.getElem_append_left hlt]
      have := hcomp.2.2.2.2.2.1 i hlt; rwa [Nat.zero_add] at this
    · have hie : i = c.1.length := by have : i < gs.length := hi; dsimp only [gs] at this; simp at this; omega
      dsimp only [gs]
      rw [getElem_append_right_of_sub (j := 0) _ (by rw [hie]) (by simp) (by rw [hie, Nat.sub_self]),
        List.getElem_cons_zero, hie]
      simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨by rw [hcomp.1, hcomp.2.1], fun out ho => by have := hcomp.2.2.2.1 out ho; omega⟩
  · have hd := hcomp.2.2.2.2.2.2.1 [] rfl
    dsimp only [c] at hd
    have hds_eq : (compileWeightedPathsAux 0 paths).1.foldl
        (fun acc g => acc ++ [tc0GateDepth acc g]) [] =
        tc0Depths (compileWeightedPathsAux 0 paths).1 := rfl
    rw [hds_eq] at hd
    simp only [compileWeightedPathsToTC0, ThresholdAndNaturalProofsFrontier.TC0Circuit.depth,
      tc0Depths_append_eq, List.foldl_cons, List.foldl_nil]
    apply foldl_max_le_bound _ 0 (d + 2) (Nat.zero_le _)
    intro v hv; simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with h1 | rfl
    · obtain ⟨idx, hi, rfl⟩ := List.mem_iff_getElem.mp h1
      have hde : (tc0Depths (compileWeightedPathsAux 0 paths).1).getD idx 0 ≤ d + 1 :=
        hd.2.2 idx (Nat.zero_le _) hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hde
      omega
    · dsimp only [tc0GateDepth]
      have hmx := foldl_max_getD_le_bound (compileWeightedPathsAux 0 paths).2.1
        (tc0Depths (compileWeightedPathsAux 0 paths).1) 0 (d + 1) (Nat.zero_le _) hd.2.1
      omega
  · rw [tc0_maxAbsWeight_le_iff]; intro g hg
    simp only [compileWeightedPathsToTC0, List.mem_append, List.mem_singleton] at hg
    rcases hg with h1 | rfl
    · have := hcomp.2.2.2.2.1 g h1; omega
    · exact le_trans (foldl_max_natAbs_le_bound _ 0 B (Nat.zero_le _) hcomp.2.2.1) (by omega)
  · intro S hS
    have hlit_len : ∀ (lits : List (TC0Circuit × Bool)) (off : Nat),
        (∀ pr ∈ lits, pr.1.gates.length ≤ S) →
        (compileLitPairList lits off).1.length ≤ lits.length * (S + 1) := by
      intro lits; induction lits with
      | nil => intro _ _; simp [compileLitPairList]
      | cons pr rs ih =>
          rcases pr with ⟨F, dir⟩; intro off hl
          have hF := hl (F, dir) List.mem_cons_self; dsimp only at hF
          cases dir <;> simp only [compileLitPairList, Bool.false_eq_true, ↓reduceIte,
            List.length_append, List.length_map, List.length_cons, List.length_nil, Nat.succ_mul]
          · have := ih (off + F.gates.length + 1) fun q hq => hl q (List.mem_cons_of_mem _ hq); omega
          · have := ih (off + F.gates.length) fun q hq => hl q (List.mem_cons_of_mem _ hq); omega
    have haux_len : ∀ (ps : List (List (TC0Circuit × Bool) × Int)) (off : Nat),
        (∀ pw ∈ ps, ∀ pr ∈ pw.1, pr.1.gates.length ≤ S) →
        (compileWeightedPathsAux off ps).1.length ≤
          ps.length * (1 + (ps.map (·.1.length)).sum * (S + 1)) := by
      intro ps; induction ps with
      | nil => intro _ _; simp [compileWeightedPathsAux]
      | cons pw rs ih =>
          intro off hp
          have hl := hlit_len pw.1 off (hp pw List.mem_cons_self)
          have hr := ih (off + (compileLitPairList pw.1 off).1.length + 1)
            fun q hq => hp q (List.mem_cons_of_mem _ hq)
          simp only [compileWeightedPathsAux, List.length_append, List.length_cons, List.length_nil,
            List.map_cons, List.sum_cons, Nat.succ_mul] at hr ⊢
          have := Nat.mul_le_mul_right (S + 1) (Nat.le_add_right pw.1.length (rs.map (·.1.length)).sum)
          have := Nat.mul_le_mul_left rs.length (Nat.add_le_add_left (Nat.mul_le_mul_right (S + 1)
            (Nat.le_add_left (rs.map (·.1.length)).sum pw.1.length)) 1)
          omega
    have := haux_len paths 0 hS
    simp only [compileWeightedPathsToTC0, List.length_append, List.length_singleton]; omega
  · have he := hcomp.2.2.2.2.2.2.2 w [] rfl
    dsimp only [c] at he
    have hev_eq : (compileWeightedPathsAux 0 paths).1.foldl (fun acc g => acc ++ [g.eval w acc]) [] =
        tc0EvalGates w (compileWeightedPathsAux 0 paths).1 [] := rfl
    rw [hev_eq] at he
    dsimp only [compileWeightedPathsToTC0, ThresholdAndNaturalProofsFrontier.TC0Circuit.eval]
    rw [tc0EvalGates_lookup_self]; dsimp only [TC0GateOp.eval]
    exact congrArg (fun v : Int => decide (thresh ≤ v)) he.2

/-! ### `Lemma 8.1`, `Theorem 1.2`, & `Theorem 8.4` (`DT(mon-C)` and `RDT(mon-TC⁰)`) -/

/-- Recovering `w` via `wordOfFun (wordToFinVec n w)` for `w` of length `n`. -/
private theorem wordOfFun_wordToFinVec (n : Nat) (w : Word) (hw : w.length = n) :
    wordOfFun (HardnessVsRandomnessNW.wordToFinVec n w) = w := by
  rw [← finVecToWord_eq_wordOfFun]
  exact HardnessVsRandomnessNW.finVecToWord_wordToFinVec hw

/-- Indicator-sum threshold `1 ≤ ∑ (if p then 1 else 0)` iff `any p`. -/
private theorem intSum_ones_ge_one_iff {α : Type} (l : List α) (p : α → Bool) :
    ((1 : Int) ≤ intSum l fun a => if p a then (1 : Int) else 0) ↔ l.any p = true := by
  have hnn : ∀ ps : List α, (0 : Int) ≤ intSum ps (fun a => if p a then (1 : Int) else 0) := by
    intro ps; induction ps with
    | nil => simp [intSum]
    | cons a rs ih =>
        rw [intSum_cons]; cases p a <;> simp <;> omega
  induction l with
  | nil => simp [intSum]
  | cons a rs ih =>
      rw [intSum_cons, List.any_cons]
      cases hpa : p a with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, Int.zero_add]
          exact ih
      | true =>
          simp only [↓reduceIte, Bool.true_or]
          have := hnn rs
          exact ⟨fun _ => trivial, fun _ => by omega⟩

/-- Uniform `DT_{O(log n)}(mon-TC⁰)` class: `O(log n)`-height `QTree`s over polynomial-size
constant-depth monotone `TC0Circuit` queries. -/
def InDTMonTC0 (L : Word → Bool) : Prop :=
  ∃ (c b d A k : Nat) (t : Nat → QTree TC0Circuit),
    (∀ n, (t n).height ≤ c * Nat.clog 2 (n + 2) + b) ∧
    (∀ n, (t n).AllQueries fun C => C.WellFormed ∧ tc0Monotone C ∧ C.varCount = n ∧
      C.depth ≤ d ∧ C.gates.length ≤ A * (n + 2) ^ k ∧
      C.maxAbsWeight ≤ A * (n + 2) ^ k) ∧
    (∀ n (x : Assignment n),
      ((t n).toMDT fun C (y : Assignment n) => C.eval (wordOfFun y)).eval x = L (wordOfFun x))

/-- Uniform `RDT_{O(log n)}(mon-TC⁰)` class: `O(log n)`-height randomized `RQTree`s over
polynomial-size constant-depth monotone `TC0Circuit` queries (`(1/3, 2/3)` bounded error). -/
def InRDTMonTC0 (L : Word → Bool) : Prop :=
  ∃ (c b d A k : Nat) (t : Nat → RQTree TC0Circuit),
    (∀ n, (t n).height ≤ c * Nat.clog 2 (n + 2) + b) ∧
    (∀ n, (t n).AllQueries fun C => C.WellFormed ∧ tc0Monotone C ∧ C.varCount = n ∧
      C.depth ≤ d ∧ C.gates.length ≤ A * (n + 2) ^ k ∧
      C.maxAbsWeight ≤ A * (n + 2) ^ k) ∧
    (∀ n, ((t n).toRMDT fun C (y : Assignment n) => C.eval (wordOfFun y)).Computes
      fun (x : Assignment n) => L (wordOfFun x))

/-- Abstract DNF-closed circuit class specification used to state `Lemma 8.1` uniformly over `C`. -/
structure AbstractDNFClass (Q : Nat → Type) (evalQ : ∀ {n}, Q n → Assignment n → Bool) where
  -- Predicate capturing circuits of depth at most `d` and size at most `S` on `n` inputs.
  Bounded : ∀ {n : Nat}, Nat → Nat → Q n → Prop
  -- Ambient complexity class for words (`w ∈ wordsOfLen n`).
  InClass : (Word → Bool) → Prop
  -- Query negation preserving boundedness (up to additive/multiplicative constants).
  negQ : ∀ {n}, Q n → Q n
  negQ_eval : ∀ {n} (q : Q n) (x : Assignment n), evalQ (negQ q) x = !evalQ q x
  -- Constant-depth DNF compilation over at most `2^h` clauses of length at most `h`.
  compileDNF : ∀ {n}, List (List (Q n)) → Q n
  compileDNF_eval : ∀ {n} (dnf : List (List (Q n))) (x : Assignment n),
    evalQ (compileDNF dnf) x = dnf.any (fun term => term.all fun q => evalQ q x)
  -- Polynomial `C`-membership from `O(log n)`-depth bounded queries via `compileDNF`.
  compile_inClass : ∀ (L : Word → Bool) (c b d A k : Nat) (t : ∀ n, QTree (Q n)),
    (∀ n, (t n).height ≤ c * Nat.clog 2 (n + 2) + b) →
    (∀ n, (t n).AllQueries (Bounded d (A * (n + 2) ^ k))) →
    (∀ n (x : Assignment n),
      evalQ (compileDNF ((t n).acceptPaths.map fun p =>
        p.map fun pr => if pr.2 then pr.1 else negQ pr.1)) x = L (wordOfFun x)) →
    InClass L

/-- Deterministic DNF compilation of `QTree (AC0Circ n)` into `AC0Circ n` of depth `≤ d + 2`. -/
def qtreeToAC0 {n : Nat} (t : QTree (AC0Circ n)) : AC0Circ n :=
  orMany (t.acceptPaths.map fun p =>
    andMany (p.map fun pr => if pr.2 then pr.1 else pr.1.negate))

/-- Specification for `qtreeToAC0`: well-formedness, depth `≤ d + 2`, size `≤ 1 + 2^h * (1 + h * (S + 1))`,
and exact Boolean equivalence to `t.toMDT AC0Circ.eval`. -/
theorem qtreeToAC0_spec {n d S : Nat} (t : QTree (AC0Circ n))
    (hq : t.AllQueries fun C => C.WellFormed ∧ C.depth ≤ d ∧ C.size ≤ S) :
    let C := qtreeToAC0 t
    C.WellFormed ∧ C.depth ≤ d + 2 ∧ C.size ≤ 1 + 2 ^ t.height * (1 + t.height * (S + 1)) ∧
    ∀ x : Assignment n, C.eval x = (t.toMDT AC0Circ.eval).eval x := by
  have hap := QTree.acceptPaths_spec AC0Circ.eval t
  have hterm : ∀ p ∈ t.acceptPaths,
      let A := andMany (p.map fun pr => if pr.2 then pr.1 else pr.1.negate)
      A.WellFormed ∧ A.depth ≤ d + 1 ∧ A.size ≤ 1 + t.height * (S + 1) ∧
      ∀ x : Assignment n, A.eval x = QTree.evalLitPath AC0Circ.eval x p := by
    intro p hp
    let lits := p.map fun pr : AC0Circ n × Bool => if pr.2 then pr.1 else pr.1.negate
    have hwf_l : ∀ D ∈ lits, D.WellFormed ∧ D.depth ≤ d ∧ D.size ≤ S + 1 := fun D hD => by
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hD; have hqpr := hap.1 _ hq p hp pr hpr
      cases pr.2 with
      | true => simp only [↓reduceIte]; exact ⟨hqpr.1, hqpr.2.1, le_trans hqpr.2.2 (Nat.le_succ S)⟩
      | false => simp only [Bool.false_eq_true, ↓reduceIte]
                 exact ⟨AC0Circ.negate_wellFormed hqpr.1, by simpa using hqpr.2.1,
                   by simpa using le_trans hqpr.2.2 (Nat.le_succ S)⟩
    have hsum : (lits.map AC0Circ.size).sum ≤ t.height * (S + 1) := by
      have hgen : ∀ l : List (AC0Circ n), (∀ D ∈ l, D.size ≤ S + 1) →
          (l.map AC0Circ.size).sum ≤ l.length * (S + 1) := by
        intro l; induction l with
        | nil => intro _; simp
        | cons D Ds ih =>
            intro hl; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have := hl D List.mem_cons_self
            have := ih fun E hE => hl E (List.mem_cons_of_mem _ hE); omega
      exact le_trans (hgen lits fun D hD => (hwf_l D hD).2.2)
        (Nat.mul_le_mul_right _ (by simpa [lits] using hap.2.2.1 p hp))
    refine ⟨andMany_wellFormed fun D hD => (hwf_l D hD).1,
      andMany_depth_le (fun D hD => (hwf_l D hD).1) d (fun D hD => (hwf_l D hD).2.1),
      by rw [andMany_size fun D hD => (hwf_l D hD).1]; omega, fun x => ?_⟩
    rw [andMany_eval (fun D hD => (hwf_l D hD).1)]
    exact eval_lits_eq AC0Circ.eval AC0Circ.negate (fun q x => AC0Circ.negate_eval q x) x p
  refine ⟨orMany_wellFormed fun C hC => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hC; exact (hterm p hp).1,
    orMany_depth_le (fun C hC => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hC; exact (hterm p hp).1) (d + 1)
      fun C hC => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hC; exact (hterm p hp).2.1,
    ?_, fun x => ?_⟩
  · dsimp only [qtreeToAC0]
    rw [orMany_size fun C hC => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hC; exact (hterm p hp).1]
    have hgen : ∀ l : List (List (AC0Circ n × Bool)), (∀ p ∈ l, p ∈ t.acceptPaths) →
        ((l.map fun p => andMany (p.map fun pr => if pr.2 then pr.1 else pr.1.negate)).map AC0Circ.size).sum ≤
          l.length * (1 + t.height * (S + 1)) := by
      intro l; induction l with
      | nil => intro _; simp
      | cons p rs ih =>
          intro hl; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have := (hterm p (hl p List.mem_cons_self)).2.2.1
          have := ih fun q hq => hl q (List.mem_cons_of_mem _ hq); omega
    have := le_trans (hgen t.acceptPaths fun _ h => h) (Nat.mul_le_mul_right _ hap.2.1); omega
  · dsimp only [qtreeToAC0]
    rw [orMany_eval fun C hC => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hC; exact (hterm p hp).1, List.any_map]
    have hrec : ∀ l : List (List (AC0Circ n × Bool)), (∀ p ∈ l, p ∈ t.acceptPaths) →
        l.any ((fun C : AC0Circ n => C.eval x) ∘
          fun p => andMany (p.map fun pr => if pr.2 then pr.1 else pr.1.negate)) =
        l.any (QTree.evalLitPath AC0Circ.eval x) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons p rs ih =>
          intro hl; rw [List.any_cons, List.any_cons]; dsimp only [Function.comp_def] at ih ⊢
          rw [(hterm p (hl p List.mem_cons_self)).2.2.2 x, ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]
    rw [hrec t.acceptPaths (fun _ h => h), hap.2.2.2 x]

/-- **`Lemma 8.1` (`DT_{O(log n)}(mon-C) ⊆ C`):**
1. *Abstract closure:* Any circuit class `C` closed under literal negation and `2^{O(log n)}`-DNF
   disjunction simulates every `O(log n)`-height monotone-query `QTree` family.
2. *Deterministic `AC⁰` specialization:* `InDTMonAC0 L → InAC0 L` deterministically via `qtreeToAC0`
   at depth `d + 2` without probabilistic coins. -/
theorem ajs23_lemma8_1 :
    (∀ {Q : Nat → Type} {evalQ : ∀ {n}, Q n → Assignment n → Bool}
      (C : AbstractDNFClass Q evalQ) (L : Word → Bool) (c b d A k : Nat) (t : ∀ n, QTree (Q n)),
      (∀ n, (t n).height ≤ c * Nat.clog 2 (n + 2) + b) →
      (∀ n, (t n).AllQueries (C.Bounded d (A * (n + 2) ^ k))) →
      (∀ n (x : Assignment n), ((t n).toMDT evalQ).eval x = L (wordOfFun x)) →
      C.InClass L) ∧
    (∀ L : Word → Bool, InDTMonAC0 L → InAC0 L) := by
  refine ⟨fun {Q} {evalQ} C L c b d A k t hh hq hev =>
      C.compile_inClass L c b d A k t hh hq (fun n x => ?_),
    fun L ⟨c, b, d, A, k, t, hh, hq, hev⟩ => ?_⟩
  · have hap := QTree.acceptPaths_spec (n := n) (fun q y => evalQ q y) (t n)
    rw [C.compileDNF_eval, List.any_map]
    have hrec : ∀ l : List (List (Q n × Bool)),
        l.any ((fun term => term.all fun q => evalQ q x) ∘
          fun p => p.map fun pr => if pr.2 then pr.1 else C.negQ pr.1) =
        l.any (QTree.evalLitPath (fun q y => evalQ q y) x) := by
      intro l; induction l with
      | nil => rfl
      | cons p rs ih =>
          rw [List.any_cons, List.any_cons]; dsimp only [Function.comp_def] at ih ⊢
          rw [ih, eval_lits_eq (fun q y => evalQ q y) C.negQ C.negQ_eval x p]
    rw [hrec, hap.2.2.2 x, hev n x]
  · let R := 2 ^ (c + b)
    have hsub : ∀ n, (t n).AllQueries fun C => C.WellFormed ∧ C.depth ≤ d ∧ C.size ≤ A * (n + 2) ^ k :=
      fun n => QTree.AllQueries.mono (fun _ h => ⟨h.1, h.2.2.1, h.2.2.2⟩) (hq n)
    refine ⟨d + 2, 1 + R * (1 + R * (A + 1)), 2 * c + k, fun n => qtreeToAC0 (t n),
      fun n => (qtreeToAC0_spec (t n) (hsub n)).1, fun n => (qtreeToAC0_spec (t n) (hsub n)).2.1,
      fun n => ?_, fun n w hw => ?_⟩
    · have hsz := (qtreeToAC0_spec (t n) (hsub n)).2.2.1
      have hpow : 2 ^ (t n).height ≤ R * (n + 2) ^ c :=
        le_trans (Nat.pow_le_pow_right (by omega) (hh n)) (two_pow_linear_clog_le c b n)
      have hht : (t n).height ≤ R * (n + 2) ^ c := le_trans (nat_le_two_pow _) hpow
      have hS1 : A * (n + 2) ^ k + 1 ≤ (A + 1) * (n + 2) ^ k := by
        have := Nat.pow_pos (show 0 < n + 2 by omega : 0 < n + 2) (n := k); rw [Nat.add_mul, Nat.one_mul]; omega
      have hm1 : (t n).height * (A * (n + 2) ^ k + 1) ≤ (R * (A + 1)) * (n + 2) ^ (c + k) :=
        le_trans (Nat.mul_le_mul hht hS1) (le_of_eq (poly_mul_eq (n + 2) R (A + 1) c k))
      have h1m := one_add_poly_le n (R * (A + 1)) (c + k)
      have hm2 : 2 ^ (t n).height * (1 + (t n).height * (A * (n + 2) ^ k + 1)) ≤
          (R * (1 + R * (A + 1))) * (n + 2) ^ (2 * c + k) := by
        calc _ ≤ (R * (n + 2) ^ c) * ((1 + R * (A + 1)) * (n + 2) ^ (c + k)) := Nat.mul_le_mul hpow (by omega)
          _ = (R * (1 + R * (A + 1))) * (n + 2) ^ (c + (c + k)) := poly_mul_eq (n + 2) R _ c _
          _ = (R * (1 + R * (A + 1))) * (n + 2) ^ (2 * c + k) := by rw [show c + (c + k) = 2 * c + k by omega]
      have htop := one_add_poly_le n (R * (1 + R * (A + 1))) (2 * c + k)
      dsimp only; omega
    · have hw_eq := wordOfFun_wordToFinVec n w ((ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw)
      dsimp only [evalWordCirc]; rw [(qtreeToAC0_spec (t n) (hsub n)).2.2.2 _, hev n _, hw_eq]

/-- **`Theorem 1.2` (`DT_{O(log n)}(mon-TC⁰) = TC⁰`):**
1. `(→)`: compile `QTree.acceptPaths` to a `TC0Circuit` threshold DNF (`compileWeightedPathsToTC0`).
2. `(←)`: apply `ajs23_lemma3_2` to obtain a length-`2(n+1)` monotone boundary chain and locate
   the step index in height `≤ Nat.clog 2 (n + 2) + 1` via `bsearchBoundaryQTree`. -/
theorem ajs23_thm1_2 (L : Word → Bool) : InDTMonTC0 L ↔ InTC0 L := by
  constructor
  · rintro ⟨c, b, d, A, k, t, hh, hq, hev⟩
    let R := 2 ^ (c + b)
    let C_fam : Nat → TC0Circuit := fun n =>
      compileWeightedPathsToTC0 n 1 ((t n).acceptPaths.map fun p => (p, (1 : Int)))
    have hapOf : ∀ n, _ := fun n => QTree.acceptPaths_spec (fun C (y : Assignment n) => C.eval (wordOfFun y)) (t n)
    have hspec_of : ∀ n, _ := fun n =>
      compileWeightedPathsToTC0_spec (n := n) (d := d) (W := A * (n + 2) ^ k) (B := 1) 1
        ((t n).acceptPaths.map fun p => (p, (1 : Int))) fun pw hpw => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpw
        exact ⟨fun pr hpr => have h := (hapOf n).1 _ (hq n) p hp pr hpr; ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩,
          (by decide : (1 : Int).natAbs ≤ 1)⟩
    refine ⟨d + 2, 1 + R * (1 + R * R * (A + 1)), 3 * c + k, C_fam,
      fun n => (hspec_of n).1, fun n => (hspec_of n).2.1, fun n => (hspec_of n).2.2.1,
      fun n => ?_, fun n => ?_, fun n w hw => ?_⟩
    · have hap := hapOf n
      have hpow : 2 ^ (t n).height ≤ R * (n + 2) ^ c :=
        le_trans (Nat.pow_le_pow_right (by omega) (hh n)) (two_pow_linear_clog_le c b n)
      have hht : (t n).height ≤ R * (n + 2) ^ c := le_trans (nat_le_two_pow _) hpow
      have hplen : (t n).acceptPaths.length ≤ R * (n + 2) ^ c := le_trans hap.2.1 hpow
      have hsum : ((t n).acceptPaths.map List.length).sum ≤ (R * R) * (n + 2) ^ (2 * c) := by
        have hs : ((t n).acceptPaths.map List.length).sum ≤ (t n).acceptPaths.length * (t n).height := by
          simpa [List.map_map, Function.comp_def] using sum_pair_path_lengths_le
            ((t n).acceptPaths.map fun p => (p, ())) (t n).height
            fun pw hpw => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpw; exact hap.2.2.1 p hp
        calc _ ≤ (R * (n + 2) ^ c) * (R * (n + 2) ^ c) := le_trans hs (Nat.mul_le_mul hplen hht)
          _ = (R * R) * (n + 2) ^ (2 * c) := by rw [poly_mul_eq (n + 2) R R c c, show c + c = 2 * c by omega]
      have hS1 : A * (n + 2) ^ k + 1 ≤ (A + 1) * (n + 2) ^ k := by
        have := Nat.pow_pos (show 0 < n + 2 by omega : 0 < n + 2) (n := k); rw [Nat.add_mul, Nat.one_mul]; omega
      have hm1 := le_trans (Nat.mul_le_mul hsum hS1) (le_of_eq (poly_mul_eq (n + 2) (R * R) (A + 1) (2 * c) k))
      have h1m := one_add_poly_le n (R * R * (A + 1)) (2 * c + k)
      have hm2 : (t n).acceptPaths.length * (1 + ((t n).acceptPaths.map List.length).sum *
          (A * (n + 2) ^ k + 1)) ≤ (R * (1 + R * R * (A + 1))) * (n + 2) ^ (3 * c + k) := by
        calc _ ≤ (R * (n + 2) ^ c) * ((1 + R * R * (A + 1)) * (n + 2) ^ (2 * c + k)) := Nat.mul_le_mul hplen (by omega)
          _ = (R * (1 + R * R * (A + 1))) * (n + 2) ^ (3 * c + k) := by
            rw [poly_mul_eq (n + 2) R _ c _, show c + (2 * c + k) = 3 * c + k by omega]
      have htop := one_add_poly_le n (R * (1 + R * R * (A + 1))) (3 * c + k)
      have hlen_sz : (C_fam n).gates.length ≤ 1 + (t n).acceptPaths.length *
          (1 + ((t n).acceptPaths.map List.length).sum * (A * (n + 2) ^ k + 1)) := by
        simpa [List.map_map, Function.comp_def] using (hspec_of n).2.2.2.2.1 (A * (n + 2) ^ k) fun pw hpw pr hpr =>
          by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpw; exact (hap.1 _ (hq n) p hp pr hpr).2.2.2.2.1
      omega
    · have hpow_pos : 1 ≤ (n + 2) ^ (3 * c + k) := Nat.pow_pos (by omega)
      have hwk := Nat.mul_le_mul_left A (Nat.pow_le_pow_right (show 1 ≤ n + 2 by omega) (show k ≤ 3 * c + k by omega))
      have hR : 1 ≤ R := Nat.pow_pos (by omega)
      have hA : A ≤ 1 + R * (1 + R * R * (A + 1)) := by
        have h1 : A ≤ (R * R) * A := Nat.le_mul_of_pos_left A (Nat.mul_pos hR hR)
        have h2 : (R * R) * A ≤ R * ((R * R) * A) := Nat.le_mul_of_pos_left _ hR
        nlinarith
      exact le_trans (hspec_of n).2.2.2.1 (max_le (max_le (le_trans hwk (Nat.mul_le_mul_right _ hA))
        (Nat.mul_pos (by omega) hpow_pos)) (Nat.mul_pos (by omega) hpow_pos))
    · rw [(hspec_of n).2.2.2.2.2 w]
      have hw_eq := wordOfFun_wordToFinVec n w ((ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw)
      have hmap_sum : intSum ((t n).acceptPaths.map fun p => (p, (1 : Int)))
          (fun pw => if pw.1.all (fun pr => pr.1.eval w == pr.2) then pw.2 else 0) =
          intSum (t n).acceptPaths (fun p =>
            if QTree.evalLitPath (fun C (y : Assignment n) => C.eval (wordOfFun y))
              (HardnessVsRandomnessNW.wordToFinVec n w) p then (1 : Int) else 0) := by
        induction (t n).acceptPaths with
        | nil => simp [intSum]
        | cons p ps ih =>
            rw [List.map_cons, intSum_cons, intSum_cons, ih]; congr 1
            have : p.all (fun pr => pr.1.eval w == pr.2) =
                QTree.evalLitPath (fun C (y : Assignment n) => C.eval (wordOfFun y))
                  (HardnessVsRandomnessNW.wordToFinVec n w) p := by
              dsimp only [QTree.evalLitPath]; induction p with
              | nil => rfl | cons pr rs ihr => rw [List.all_cons, List.all_cons, ihr, hw_eq]
            rw [this]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, hmap_sum, intSum_ones_ge_one_iff, (hapOf n).2.2.2 _, hev n _, hw_eq]
  · rintro ⟨d, A, k, C, hwf, hvc, hdp, hsz, hmw, hev⟩
    let fsOf : ∀ n : Nat, { fs : List TC0Circuit //
        fs.length = 2 * (n + 1) ∧ (∀ F ∈ fs, F.WellFormed ∧ tc0Monotone F ∧ F.varCount = n ∧
          F.depth ≤ (C n).depth + 2 ∧ F.gates.length ≤ 2 * (C n).gates.length + n + 4 ∧
          F.maxAbsWeight ≤ max (C n).maxAbsWeight 2) ∧
        IsBoundaryChain (fs.map fun F (x : Assignment n) => F.eval (wordOfFun x)) ∧
        ∀ x : Assignment n,
          evalBoundaryDNF (fs.map fun F (x : Assignment n) => F.eval (wordOfFun x)) x = (C n).eval (wordOfFun x) } :=
      fun n => let ex := ajs23_lemma3_2 (C n) (hwf n) (hvc n); ⟨Classical.choose ex, Classical.choose_spec ex⟩
    let t : ∀ n : Nat, QTree TC0Circuit := fun n =>
      let fs := (fsOf n).1; bsearchBoundaryQTree fs (fs[0]'(by rw [(fsOf n).2.1]; omega)) 0 fs.length
    have hsp : ∀ n, _ := fun n => bsearchBoundaryQTree_spec (fun F (y : Assignment n) => F.eval (wordOfFun y))
      (fsOf n).1 ((fsOf n).1[0]'(by rw [(fsOf n).2.1]; omega)) (by rw [(fsOf n).2.1]; omega) (fsOf n).2.2.2.1
    refine ⟨1, 1, d + 2, 2 * A + 5, k + 1, t, fun n => ?_, fun n => ?_, fun n x => ?_⟩
    · have := clog_two_two_mul_add_three n; have h1 := (hsp n).1
      rw [congrArg (fun m => Nat.clog 2 (m + 1)) (fsOf n).2.1] at h1; dsimp only [t]; omega
    · refine QTree.AllQueries.mono (fun q hq => ?_) (hsp n).2.1
      have hqf := (fsOf n).2.2.1 q hq
      have hpow_pos : 1 ≤ (n + 2) ^ (k + 1) := Nat.pow_pos (by omega)
      have hpow_k : (n + 2) ^ k ≤ (n + 2) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_1 : n + 2 ≤ (n + 2) ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (by omega : 1 ≤ k + 1)
      have hszq : q.gates.length ≤ (2 * A + 5) * (n + 2) ^ (k + 1) := by
        have := hsz n
        have h1 : 2 * (C n).gates.length ≤ (2 * A) * (n + 2) ^ (k + 1) := by
          rw [Nat.mul_assoc]
          exact le_trans (Nat.mul_le_mul_left 2 this)
            (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left A hpow_k))
        have h2 : n + 4 ≤ 5 * (n + 2) ^ (k + 1) := by omega
        calc _ ≤ 2 * (C n).gates.length + n + 4 := hqf.2.2.2.2.1
          _ ≤ (2 * A) * (n + 2) ^ (k + 1) + 5 * (n + 2) ^ (k + 1) := by omega
          _ = (2 * A + 5) * (n + 2) ^ (k + 1) := (Nat.add_mul _ _ _).symm
      have hmwq : q.maxAbsWeight ≤ (2 * A + 5) * (n + 2) ^ (k + 1) := by
        have hA := le_trans (hmw n) (le_trans (Nat.mul_le_mul_left _ hpow_k)
          (Nat.mul_le_mul_right _ (by omega : A ≤ 2 * A + 5)))
        exact le_trans hqf.2.2.2.2.2
          (max_le hA (le_trans (by omega) (Nat.mul_le_mul (by omega : 2 ≤ 2 * A + 5) hpow_pos)))
      exact ⟨hqf.1, hqf.2.1, hqf.2.2.1, le_trans hqf.2.2.2.1 (by have := hdp n; omega), hszq, hmwq⟩
    · dsimp only [t]; rw [(hsp n).2.2 x, (fsOf n).2.2.2.2 x, hev n (wordOfFun x) ?_]
      rw [ConstructiveKarpLipton.mem_wordsOfLen_iff]; simp [wordOfFun, AC0DepthHierarchyHRST17Atlas.wordOfFun]

/-- Embeds a deterministic `QTree Q` into a zero-coin randomized `RQTree Q`. -/
def qtreeToRQTree {Q : Type} : QTree Q → RQTree Q
  | .leaf b => .leaf b
  | .branch q lo hi => .branch q (qtreeToRQTree lo) (qtreeToRQTree hi)

/-- Exact height, query-predicate, and `(0/1)` probability preservation of `qtreeToRQTree`. -/
theorem qtreeToRQTree_spec {Q : Type} {n : Nat} (evalQ : Q → Assignment n → Bool) (t : QTree Q) :
    (qtreeToRQTree t).height = t.height ∧
    (∀ P, t.AllQueries P → (qtreeToRQTree t).AllQueries P) ∧
    ∀ x : Assignment n,
      ((qtreeToRQTree t).toRMDT evalQ).probOne x =
        (if ((t.toMDT evalQ).eval x) then (1 : Rat) else 0) := by
  induction t with
  | leaf b =>
      refine ⟨rfl, fun _ _ => trivial, fun _ => ?_⟩
      cases b <;> simp [qtreeToRQTree, RQTree.toRMDT, AJS23MonotoneDecisionTreeCore.RMDT.probOne,
        QTree.toMDT, MDT.eval]
  | branch q lo hi ilo ihi =>
      refine ⟨by simp [qtreeToRQTree, RQTree.height, QTree.height, ilo.1, ihi.1],
        fun P ⟨hq, hlo, hhi⟩ => ⟨hq, ilo.2.1 P hlo, ihi.2.1 P hhi⟩, fun x => ?_⟩
      simp only [qtreeToRQTree, RQTree.toRMDT, AJS23MonotoneDecisionTreeCore.RMDT.probOne,
        QTree.toMDT, MDT.eval]
      cases hqx : evalQ q x
      · simp [ilo.2.2 x]
      · simp [ihi.2.2 x]

/-- **`Theorem 8.4` (`RDT_{O(log n)}(mon-TC⁰) = TC⁰`):**
1. `(→)`: combine `RQTree.weightedOnePaths_threshold_iff` with `compileWeightedPathsToTC0` to
   simulate bounded-error randomized monotone `TC⁰` trees inside `InTC0`.
2. `(←)`: lift `InTC0 → InDTMonTC0` (`ajs23_thm1_2`) deterministically via `qtreeToRQTree`. -/
theorem ajs23_thm8_4 (L : Word → Bool) : InRDTMonTC0 L ↔ InTC0 L := by
  constructor
  · rintro ⟨c, b, d, A, k, t, hh, hq, hcomp⟩
    let R := 2 ^ (c + b)
    let paths : Nat → List (List (TC0Circuit × Bool) × Int) := fun n =>
      ((t n).weightedOnePaths (t n).height).map fun pw => (pw.1, ((3 * pw.2 : Nat) : Int))
    let C_fam : Nat → TC0Circuit := fun n =>
      compileWeightedPathsToTC0 n (2 * (2 ^ (t n).height : Nat) : Int) (paths n)
    have hspec_of : ∀ n,
        (C_fam n).WellFormed ∧ (C_fam n).varCount = n ∧ (C_fam n).depth ≤ d + 2 ∧
        (C_fam n).maxAbsWeight ≤ max (max (A * (n + 2) ^ k) (3 * 2 ^ (t n).height)) 1 ∧
        ((C_fam n).gates.length ≤ 1 + (paths n).length *
          (1 + ((paths n).map (·.1.length)).sum * (A * (n + 2) ^ k + 1))) ∧
        ∀ w : Word, (C_fam n).eval w = decide ((2 * (2 ^ (t n).height : Nat) : Int) ≤ intSum (paths n)
          fun pw => if pw.1.all (fun pr => pr.1.eval w == pr.2) then pw.2 else 0) := fun n => by
      have hwop := RQTree.weightedOnePaths_spec (fun C (y : Assignment n) => C.eval (wordOfFun y))
        (t n).height (t n) (le_refl _)
      have hs := compileWeightedPathsToTC0_spec (n := n) (d := d) (W := A * (n + 2) ^ k)
        (B := 3 * 2 ^ (t n).height) (2 * (2 ^ (t n).height : Nat) : Int) (paths n) fun pw hpw => by
        obtain ⟨pw0, hpw0, rfl⟩ := List.mem_map.mp hpw
        exact ⟨fun pr hpr => have h := hwop.1 _ (hq n) pw0 hpw0 pr hpr; ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩,
          by have := (hwop.2.2.1 pw0 hpw0).2; dsimp only; rw [Int.natAbs_natCast]; omega⟩
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
        hs.2.2.2.2.1 (A * (n + 2) ^ k) fun pw hpw pr hpr => by
          obtain ⟨pw0, hpw0, rfl⟩ := List.mem_map.mp hpw; exact (hwop.1 _ (hq n) pw0 hpw0 pr hpr).2.2.2.2.1,
        hs.2.2.2.2.2⟩
    refine ⟨d + 2, 1 + R * (1 + R * R * (A + 1)) + 3 * R + A, 3 * c + k, C_fam,
      fun n => (hspec_of n).1, fun n => (hspec_of n).2.1, fun n => (hspec_of n).2.2.1,
      fun n => ?_, fun n => ?_, fun n w hw => ?_⟩
    · have hwop := RQTree.weightedOnePaths_spec (fun C (y : Assignment n) => C.eval (wordOfFun y))
        (t n).height (t n) (le_refl _)
      have hpow : 2 ^ (t n).height ≤ R * (n + 2) ^ c :=
        le_trans (Nat.pow_le_pow_right (by omega) (hh n)) (two_pow_linear_clog_le c b n)
      have hht : (t n).height ≤ R * (n + 2) ^ c := le_trans (nat_le_two_pow _) hpow
      have hplen : (paths n).length ≤ R * (n + 2) ^ c := by
        dsimp only [paths]; rw [List.length_map]; exact le_trans hwop.2.1 hpow
      have hsum : ((paths n).map (·.1.length)).sum ≤ (R * R) * (n + 2) ^ (2 * c) := by
        have hs := sum_pair_path_lengths_le (paths n) (t n).height fun pw hpw => by
          obtain ⟨pw0, hpw0, rfl⟩ := List.mem_map.mp hpw; exact (hwop.2.2.1 pw0 hpw0).1
        calc _ ≤ (R * (n + 2) ^ c) * (R * (n + 2) ^ c) := le_trans hs (Nat.mul_le_mul hplen hht)
          _ = (R * R) * (n + 2) ^ (2 * c) := by rw [poly_mul_eq (n + 2) R R c c, show c + c = 2 * c by omega]
      have hS1 : A * (n + 2) ^ k + 1 ≤ (A + 1) * (n + 2) ^ k := by
        have := Nat.pow_pos (show 0 < n + 2 by omega : 0 < n + 2) (n := k); rw [Nat.add_mul, Nat.one_mul]; omega
      have hm1 := le_trans (Nat.mul_le_mul hsum hS1) (le_of_eq (poly_mul_eq (n + 2) (R * R) (A + 1) (2 * c) k))
      have h1m := one_add_poly_le n (R * R * (A + 1)) (2 * c + k)
      have hm2 : (paths n).length * (1 + ((paths n).map (·.1.length)).sum * (A * (n + 2) ^ k + 1)) ≤
          (R * (1 + R * R * (A + 1))) * (n + 2) ^ (3 * c + k) := by
        calc _ ≤ (R * (n + 2) ^ c) * ((1 + R * R * (A + 1)) * (n + 2) ^ (2 * c + k)) := Nat.mul_le_mul hplen (by omega)
          _ = (R * (1 + R * R * (A + 1))) * (n + 2) ^ (3 * c + k) := by
            rw [poly_mul_eq (n + 2) R _ c _, show c + (2 * c + k) = 3 * c + k by omega]
      have htop := one_add_poly_le n (R * (1 + R * R * (A + 1))) (3 * c + k)
      have := (hspec_of n).2.2.2.2.1; have := Nat.pow_pos (show 0 < n + 2 by omega) (n := 3 * c + k)
      have : (1 + R * (1 + R * R * (A + 1))) * (n + 2) ^ (3 * c + k) ≤
          (1 + R * (1 + R * R * (A + 1)) + 3 * R + A) * (n + 2) ^ (3 * c + k) := Nat.mul_le_mul_right _ (by omega)
      omega
    · have hpow := le_trans (Nat.pow_le_pow_right (by omega) (hh n)) (two_pow_linear_clog_le c b n)
      have hpow_pos : 1 ≤ (n + 2) ^ (3 * c + k) := Nat.pow_pos (by omega)
      have hpow_c := Nat.pow_le_pow_right (show 1 ≤ n + 2 by omega) (show c ≤ 3 * c + k by omega)
      have hpow_k := Nat.pow_le_pow_right (show 1 ≤ n + 2 by omega) (show k ≤ 3 * c + k by omega)
      have hB : 3 * 2 ^ (t n).height ≤ (3 * R) * (n + 2) ^ (3 * c + k) := by
        rw [Nat.mul_assoc]
        exact le_trans (Nat.mul_le_mul_left 3 hpow) (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left R hpow_c))
      have hW : A * (n + 2) ^ k ≤ A * (n + 2) ^ (3 * c + k) := Nat.mul_le_mul_left _ hpow_k
      exact le_trans (hspec_of n).2.2.2.1 (max_le (max_le
        (le_trans hW (Nat.mul_le_mul_right _ (by omega : A ≤ 1 + R * (1 + R * R * (A + 1)) + 3 * R + A)))
        (le_trans hB (Nat.mul_le_mul_right _ (by omega : 3 * R ≤ 1 + R * (1 + R * R * (A + 1)) + 3 * R + A))))
        (Nat.mul_pos (by omega) hpow_pos))
    · rw [(hspec_of n).2.2.2.2.2 w]
      have hw_eq := wordOfFun_wordToFinVec n w ((ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw)
      have hth := RQTree.weightedOnePaths_threshold_iff (fun C (y : Assignment n) => C.eval (wordOfFun y))
        (t n).height (t n) (le_refl _) (fun y => L (wordOfFun y)) (hcomp n)
        (HardnessVsRandomnessNW.wordToFinVec n w)
      have heq_sum : intSum (paths n) (fun pw => if pw.1.all (fun pr => pr.1.eval w == pr.2) then pw.2 else 0) =
          intSum (paths n) (fun pw =>
            if pw.1.all (fun pr => pr.1.eval (wordOfFun (HardnessVsRandomnessNW.wordToFinVec n w)) == pr.2)
            then pw.2 else 0) := intSum_congr fun pw _ => by rw [hw_eq]
      rw [heq_sum, hth, hw_eq]
  · intro htc
    obtain ⟨c, b, d, A, k, t, hh, hq, hev⟩ := (ajs23_thm1_2 L).mpr htc
    refine ⟨c, b, d, A, k, fun n => qtreeToRQTree (t n),
      fun n => by rw [(qtreeToRQTree_spec (fun C (y : Assignment n) => C.eval (wordOfFun y)) (t n)).1]; exact hh n,
      fun n => (qtreeToRQTree_spec (fun C (y : Assignment n) => C.eval (wordOfFun y)) (t n)).2.1 _ (hq n),
      fun n x => ?_⟩
    · have hprob := (qtreeToRQTree_spec (fun C (y : Assignment n) => C.eval (wordOfFun y)) (t n)).2.2 x
      rw [hev n x] at hprob; dsimp only [AJS23MonotoneDecisionTreeCore.RMDT.Computes]
      by_cases hLx : L (wordOfFun x) = true
      · simp only [hLx, ↓reduceIte, hprob]
        exact (div_le_one (by norm_num)).mpr (by norm_num)
      · simp only [hLx, Bool.false_eq_true, ↓reduceIte, hprob]
        exact div_nonneg zero_le_one (by norm_num)

end RestrictedQuerySeparations

/-! ## Section 3: `BinaryMachine` Witnesses, Kernel Checks, & Grand Atlas -/

section BinaryMachineAndGrandAtlas

open PNP.HeytingFPBinaryBridge

/-- Pairwise adjacent 2-bit predicate scanner on `Word`. -/
def pairAny (p : Bool → Bool → Bool) : Word → Bool
  | a :: b :: rest => p a b || pairAny p rest
  | _ => false

private def pairScan (p : Bool → Bool → Bool) (odd prev seen : Bool) : Word → Bool
  | [] => seen
  | b :: rest =>
      if seen then true
      else if odd then pairScan p false false (p prev b) rest
      else pairScan p true b false rest

private theorem pairScan_true (p : Bool → Bool → Bool) (odd prev : Bool) :
    ∀ (w : Word), pairScan p odd prev true w = true
  | [] => rfl
  | _ :: _ => rfl

private theorem pairScan_eq_pairAny (p : Bool → Bool → Bool) :
    ∀ (w : Word), pairScan p false false false w = pairAny p w
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
      dsimp only [pairScan, pairAny]
      cases hab : p a b
      · simp [pairScan_eq_pairAny p rest]
      · simp [pairScan_true]

private theorem pairAny_corePolyTime (p : Bool → Bool → Bool) :
    CorePolyTimeFn (fun w => [pairAny p w]) := by
  let step : Bool → Word → Word → Word := fun b acc _ =>
    let odd := acc.headD false
    let prev := acc.tail.headD false
    let seen := acc.tail.tail.headD false
    if seen then [false, false, true]
    else if odd then [false, false, p prev b]
    else [true, b, false]
  have hacc : CorePolyTimeFn (fun q : Word => fstWord (sndWord q)) := core_fst_of core_snd
  have htake : ∀ {f : Word → Word}, CorePolyTimeFn f →
      CorePolyTimeFn (fun x => (f x).take 1) := fun {f} hf =>
    (core_comp core_headBit hf).of_eq fun x => by cases f x <;> rfl
  have hs0 := htake hacc
  have hs1 := htake (core_tailW_of hacc)
  have hs2 := htake (core_tailW_of (core_tailW_of hacc))
  have hb := htake core_fst
  have hhead : ∀ w : Word, ((w.take 1).head? == some true) = w.headD false
    | [] => rfl | true :: _ => rfl | false :: _ => rfl
  have hstep : CorePolyTimeFn (fun q => step ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_ite hs2 (core_const [false, false, true])
      (core_ite hs0
        (core_ite hs1
          (core_ite hb (core_const [false, false, p true true]) (core_const [false, false, p true false]))
          (core_ite hb (core_const [false, false, p false true]) (core_const [false, false, p false false])))
        (core_ite hb (core_const [true, true, false]) (core_const [true, false, false])))).of_eq fun q => by
      dsimp only [step]
      simp only [hhead]
      cases (fstWord q).headD false <;> cases (fstWord (sndWord q)).headD false <;>
        cases (fstWord (sndWord q)).tail.headD false <;>
        cases (fstWord (sndWord q)).tail.tail.headD false <;> rfl
  have hloop := core_loopBits_bounded core_id (core_const [false, false, false]) hstep
    (fun _ acc => acc.length = 3) 3 0 (fun _ => rfl) fun u b acc hlen => by
    refine ⟨by rw [hlen]; simp, ?_⟩
    dsimp only [step]; split_ifs <;> rfl
  have hfold : ∀ (w : Word) (odd prev seen : Bool) (u : Word),
      (w.foldl (fun a b => step b a u) [odd, prev, seen]).tail.tail.headD false =
        pairScan p odd prev seen w := by
    intro w; induction w with
    | nil => intro odd prev seen _; rfl
    | cons b rs ih =>
        intro odd prev seen u; dsimp only [List.foldl_cons, pairScan, step]
        cases seen
        · cases odd
          · exact ih true b false u
          · exact ih false false (p prev b) u
        · exact (ih false false true u).trans (pairScan_true p false false rs)
  exact (htake (core_tailW_of (core_tailW_of hloop))).of_eq fun u => by
    have := hfold u false false false u
    rw [pairScan_eq_pairAny] at this
    cases h : (u.foldl (fun a b => step b a u) [false, false, false]).tail.tail with
    | nil =>
        have hl : (u.foldl (fun a b => step b a u) [false, false, false]).length = 3 := by
          clear h this; induction u using List.reverseRecOn with
          | nil => rfl | append_singleton _ _ ih' =>
              rw [List.foldl_append]; dsimp only [List.foldl_cons, List.foldl_nil, step]
              split_ifs <;> rfl
        have hlen := congrArg List.length h
        simp only [List.length_tail, List.length_nil, hl] at hlen; omega
    | cons c cs => rw [h] at this; dsimp only [List.headD] at this; rw [this]; rfl

/-- `altPairsWord` agrees pointwise with `pairAny (fun a b => a && !b)`. -/
theorem altPairsWord_eq_pairAny (w : Word) : altPairsWord w = pairAny (fun a b => a && !b) w := by
  match w with
  | [] => rfl
  | [_] => simp [altPairsWord, pairAny]
  | a :: b :: rest => rw [altPairsWord_cons_cons, pairAny, altPairsWord_eq_pairAny rest]

/-- **`BinaryMachine` Witness 1:** `altPairsWord` is computable in polynomial time by a
`BinaryMachine` (`BMPolyTimeFn`). -/
theorem altPairsWord_bmPolyTime : BMPolyTimeFn (fun w => [altPairsWord w]) := by
  rw [← corePolyTimeFn_iff_bmPolyTimeFn]
  exact (pairAny_corePolyTime (fun a b => a && !b)).of_eq fun w => by rw [altPairsWord_eq_pairAny]

/-- `evalBoundaryDNF` on even-length monotone sequences agrees with `pairAny (fun a b => !a && b)`. -/
theorem evalBoundaryDNF_eq_pairAny {n : Nat} : ∀ (fs : List (Assignment n → Bool)),
    fs.length % 2 = 0 → ∀ x : Assignment n,
    evalBoundaryDNF fs x = pairAny (fun a b => !a && b) (fs.map (· x))
  | [], _, _ => rfl
  | [_], hev, _ => by simp at hev
  | f1 :: f2 :: rest, hev, x => by
      simp only [evalBoundaryDNF, List.map_cons, pairAny,
        evalBoundaryDNF_eq_pairAny rest (by simp at hev; omega) x]

/-- **`BinaryMachine` Witness 2:** the alternating boundary-DNF evaluator on bit lists is
computable in polynomial time by a `BinaryMachine` (`BMPolyTimeFn`). -/
theorem boundaryPairsWord_bmPolyTime : BMPolyTimeFn (fun w => [pairAny (fun a b => !a && b) w]) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp (pairAny_corePolyTime (fun a b => !a && b))

/-- Kernel `decide` check verifying concrete alternating-pair instances on small words. -/
theorem ajs23_kernel_altPairs_check :
    altPairsWord [true, false, false, true] = true ∧
    altPairsWord [false, true, true, true] = false := by
  decide

/-- Kernel `rfl` check verifying `bsearchBoundaryQTree` and `qtreePrefixDNF` on concrete trees. -/
theorem ajs23_kernel_tree_check :
    (bsearchBoundaryQTree [0, 1] 0 0 2).height = 2 ∧
    ((QTree.branch 0 (.leaf false) (.leaf true)).qtreePrefixDNF 1 = [[0]]) := by
  have h_pos : ∀ {α : Type} {c : Prop} [Decidable c] {t : c → α} {e : ¬ c → α} (hc : c),
      (if h : c then t h else e h) = t hc := fun hc => by split_ifs; rfl
  have h_neg : ∀ {α : Type} {c : Prop} [Decidable c] {t : c → α} {e : ¬ c → α} (hnc : ¬ c),
      (if h : c then t h else e h) = e hnc := fun hnc => by split_ifs; rfl
  have hb0 : ∀ lo, (bsearchBoundaryQTree [0, 1] 0 lo 0).height = 0 := fun lo => by
    rw [bsearchBoundaryQTree, h_pos rfl]; rfl
  have hb1 : (bsearchBoundaryQTree [0, 1] 0 0 1).height = 1 := by
    rw [bsearchBoundaryQTree]; dsimp only
    rw [h_neg (by decide : ¬ ((1 : Nat) = 0))]; dsimp only [QTree.height]
    rw [show 1 - 1 / 2 - 1 = 0 from rfl, show 1 / 2 = 0 from rfl, hb0, hb0]; rfl
  refine ⟨?_, rfl⟩
  rw [bsearchBoundaryQTree]; dsimp only
  rw [h_neg (by decide : ¬ ((2 : Nat) = 0))]; dsimp only [QTree.height]
  rw [show 2 - 2 / 2 - 1 = 0 from rfl, show 2 / 2 = 1 from rfl, hb0, hb1]; rfl

/-- Complete formalization package of all `AJS23` results across the 5-module suite
(excluding `Thm 8.1`–`8.2`), together with `BinaryMachine` polynomial-time witnesses and kernel checks. -/
structure AJS23MonotoneQueryPackage : Prop where
  -- `Theorem 4.1` (`DT_{mon} = ⌈log₂(alt + 1)⌉`).
  thm4_1 : ∀ {n : Nat} (f : Assignment n → Bool),
    (∃ t : MDT n, t.IsMonotone ∧ (∀ x, t.eval x = f x) ∧
      t.height ≤ Nat.clog 2 (AJS23MonotoneDecisionTreeCore.alt f + 1)) ∧
    ∀ t : MDT n, t.IsMonotone → (∀ x, t.eval x = f x) →
      Nat.clog 2 (AJS23MonotoneDecisionTreeCore.alt f + 1) ≤ t.height
  -- `Proposition 8.1` (`DT_{ω(log n)}(mon-C) ⊈ P/poly`).
  prop8_1 : ∀ m : Nat → Nat, (∀ n, m n ≤ n) →
    (∀ c k : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, c * (n + 1) ^ k + 1 ≤ 2 ^ m n) →
    let L : Word → Bool := fun w => paddedHardLang (m w.length) (2 ^ m w.length - 1) w
    (∀ n : Nat, ∃ t : MDT n, t.IsMonotone ∧ t.height ≤ m n ∧ ∀ x : Assignment n, t.eval x = L (wordOfFun x)) ∧
    ¬ ConstructiveKarpLipton.InPPoly L
  -- `Proposition 8.2` (`altPairsWord ∈ AC⁰` yet `∉ DT_{o(log n)}(mon-C)`).
  prop8_2 : InAC0 altPairsWord ∧
    ∀ m : Nat, 2 * m ≤ AJS23MonotoneDecisionTreeCore.alt
      (fun x : Assignment (2 * m) => altPairsWord (wordOfFun x))
  -- `Proposition 8.3` (`DT_{O(log n)}(mon-AC⁰) ⊈ TDL`).
  prop8_3 : InDTMonAC0 sipserSepLang ∧ ¬ InTDL sipserSepLang
  -- `Theorem 8.3` (`altPairsWord ∈ DT_{O(log n)}(mon-AC⁰) ⇒ AC⁰ ⊆ DT_{O(log n)}(mon-AC⁰)`).
  thm8_3 : InDTMonAC0 altPairsWord → ∀ L : Word → Bool, InAC0 L → InDTMonAC0 L
  -- `Lemma 8.1` (`DT_{O(log n)}(mon-AC⁰) ⊆ AC⁰`).
  lemma8_1 : ∀ L : Word → Bool, InDTMonAC0 L → InAC0 L
  -- `Theorem 1.2` (`DT_{O(log n)}(mon-TC⁰) = TC⁰`).
  thm1_2 : ∀ L : Word → Bool, InDTMonTC0 L ↔ InTC0 L
  -- `Theorem 8.4` (`RDT_{O(log n)}(mon-TC⁰) = TC⁰`).
  thm8_4 : ∀ L : Word → Bool, InRDTMonTC0 L ↔ InTC0 L
  -- `Theorem 1.3` (`DT_{O(log n)}(mon-AC⁰) ⊆ O(n^{p/q})-neg AC⁰`).
  thm1_3 : ∀ L q p, 0 < q → 0 < p → InDTMonAC0Syn L →
    ∃ d K c : Nat, ∀ n : Nat, ∃ C : AndOrNegDAG n,
      C.WellFormed ∧ (∀ w < C.gates.length, (dagWireDepths C.gates).getD w 0 ≤ d) ∧
      C.gates.length ≤ K * (n + 2) ^ c ∧ C.negGates ^ q ≤ K * (n + 2) ^ p ∧
      ∀ x : Assignment n, C.eval x = L (wordOfFun x)
  -- `BinaryMachine` polynomial-time witnesses for `altPairsWord` and `evalBoundaryDNF`.
  bm_witnesses : BMPolyTimeFn (fun w => [altPairsWord w]) ∧
    BMPolyTimeFn (fun w => [pairAny (fun a b => !a && b) w])

/-- **Grand Atlas:** inhabits `AJS23MonotoneQueryPackage` constructively with zero direct Mathlib imports. -/
theorem ajs23_monotone_query_complexity_grand_atlas : Nonempty AJS23MonotoneQueryPackage :=
  ⟨⟨fun f => ajs23_thm4_1 f, ajs23_prop8_1.2, ⟨ajs23_prop8_2.2.1, ajs23_prop8_2.2.2⟩,
    ajs23_prop8_3, ajs23_thm8_3, ajs23_lemma8_1.2, ajs23_thm1_2, ajs23_thm8_4,
    ajs23_thm1_3, ⟨altPairsWord_bmPolyTime, boundaryPairsWord_bmPolyTime⟩⟩⟩

end BinaryMachineAndGrandAtlas

end PNP.AJS23MonotoneQueryComplexityAtlas
