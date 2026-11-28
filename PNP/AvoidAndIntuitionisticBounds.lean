import PNP.RangeAvoidanceAndNktAsymmetry
import PNP.NearMaxCircuitAndLinearBounds
import PNP.HeytingRefutationLattice
import PNP.NaturalProofsBarrier
import PNP.HeytingKleeneSlash

/-!
# Range Avoidance Equivalences (`AVOID`) and Intuitionistic Unprovability of Circuit Size Bounds

This module connects Korten's (FOCS 2021) search-to-hardness characterization of Range Avoidance
(`AVOID`) with the Chen–Li–Oliveira (`ECCC TR24-083`) unprovability and witnessing framework for
circuit size bounds in intuitionistic bounded arithmetic (`IS¹₂` / `Heyting`), bridged to uniform
`SAT` refuters (`PNP.UniformSATRefuter`), the search-problem Heyting algebra
(`PNP.HeytingRefutationLattice`), Kleene/Aczel realizability (`PNP.HeytingKleeneSlash`), and
consistency-switched lower-bound barriers (`PNP.NaturalProofsBarrier`).

## Main Results

### Part 1: Explicit Korten `AVOID` Equivalences and `dWPHP` Reduction
- **Exact Universal Generator Range (`universalTTGen_evalMulti_eq_circuitTable`,
  `universalTTGen_avoid_iff_hard_truth_table`):**
  Every `genInLen k s`-bit seed `w` (for `1 ≤ s`) decodes constructively to a pure, well-formed
  `k`-input `OracleCircuit.Circuit` of at most `s` gates computing `evalMulti (universalTTGen k s) w`,
  establishing exact equality between `Range(universalTTGen k s)` and all truth tables of pure
  `≤ s`-gate circuits. Analogous exact characterizations are proved for `b2TruthTableGen`
  (`b2TruthTableGen_avoid_iff_not_hasB2Size`) and `checkedOracleTTGen`
  (`checkedOracleTTGen_avoid_iff_not_hasCircuitOfBitSize`, choice-free `[propext, Quot.sound]`).
- **Bidirectional Explicit Hard Truth-Table ↔ `AVOID` Equivalence
  (`avoid_in_fp_iff_explicit_hard_truth_table`, plus `_b2` and `_oracle` variants, and relativized
  `FP^O ↔ E^O` / `FP^{NP} ↔ E^{NP}`):**
  Solving `AVOID` in uniform polynomial time (`FP` in the step-counted `WordExpr` model) on
  explicit truth-table generators is equivalent to constructing an explicit single-exponential-time
  (`E = DTIME(2^{O(n)})`) truth-table family escaping `SIZE(s(n))`.
- **Dual Weak Pigeonhole Reduction (`dwphpTupleToMultiCircuit`, `dwphp_reduces_to_avoid`):**
  Compiles any `(n + 1)`-tuple of `n`-input Boolean circuits (`{0,1}^n → {0,1}^{n+1}`) in
  additive gate count into a stretching `MultiOutputCircuit`, yielding an explicit `PolyReduces`
  reduction from `dWPHP` (`{0,1}^n → {0,1}^{n+1}`) to `AVOID`.

### Part 2: Intuitionistic Unprovability of Circuit Size Bounds (`ECCC TR24-083` Bridge)
- **Witness Extraction (`intuitionistic_circuit_bound_extracts_refuter`):**
  Any constructive / `FP`-realized proof of `L ∉ SIZE(S(n))` extracts an explicit polynomial-time
  circuit refuter `f(C) = x` (`evalPure C x ≠ L x`), placing `circuitRefuteSearch L S` in `FP`.
  In `StandardRoot.Heyting`, `HeytingKleeneSlash.heyting_numerical_existence` extracts a concrete
  standard counterexample numeral `x : Nat` for each circuit code.
- **Collapse to `AVOID` and White-Box `SAT` Refutation
  (`constructive_bound_collapses_to_avoid_and_sat_refuter`):**
  Compiling uniform `BinaryMachine` programs via `SATCertificate.tableauDAG` (`inP_implies_inPPoly`)
  shows that an `FP` circuit refuter for `SAT` immediately yields a uniform `SAT` refuter against
  every fixed polynomial-time `BinaryMachine`, bridging directly to `UniformSATRefuter` and
  `searchNegDeg` in `HeytingRefutationLattice`.
- **Classical vs. Intuitionistic Separation (`hard_table_kripke_separation`,
  `intuitionistic_vs_classical_circuit_bound_separation`):**
  Constructs a concrete Kripke model (`HardTableWorld`) where every classical leaf satisfies
  `∀ C_{|C| ≤ S}, ∃ x_{|x|=n}, eval C x ≠ f(x)` (and the root forces `∀ C, ¬¬∃ x`), while root
  intuitionistic witnessing `∀ C, ∃ x` fails for all `S + 2 ≤ 2 ^ n`, complemented by
  `diagSearch` (`SearchIdeal`) and `switchedHardTable` (`Heyting` vs. `Peano`).
-/

namespace PNP.AvoidAndIntuitionisticBounds

open PNP

/-- Canonical binary word type shared across circuit, machine, and search-problem models. -/
abbrev Word := List Bool

/-! ## Part 1: Explicit Korten `AVOID` Equivalences and `dWPHP` Reduction -/

section Part1_KortenAvoid

open PNP.RangeAvoidanceAndNktAsymmetry
open PNP.NearMaxCircuitAndLinearBounds
open PNP.ConstructiveKarpLipton
open PNP.HeytingRefutationLattice

/-! ### Section 1A: Exact Range Characterization of `universalTTGen`, `b2TruthTableGen`, and `oracleTruthTableGen` -/

/-- Find the unique index `i < bound` whose `bw`-bit slice at offset `off` in `w` matches `i`. -/
def findFirstMatch (bw off bound : Nat) (w : Word) : Option Nat :=
  (List.range bound).find? (fun i => RangeAvoidanceAndNktAsymmetry.bitsMatch bw off i w)

/-- If `findFirstMatch bw off bound w = some i`, then `i < bound`. -/
theorem findFirstMatch_lt {bw off bound : Nat} {w : Word} {i : Nat}
    (h : findFirstMatch bw off bound w = some i) : i < bound :=
  List.mem_range.mp (List.mem_of_find?_eq_some h)

/-- If `findFirstMatch bw off bound w = some i`, then `bitsMatch bw off i w = true`. -/
theorem findFirstMatch_spec {bw off bound : Nat} {w : Word} {i : Nat}
    (h : findFirstMatch bw off bound w = some i) :
    RangeAvoidanceAndNktAsymmetry.bitsMatch bw off i w = true :=
  List.find?_some (p := fun j => RangeAvoidanceAndNktAsymmetry.bitsMatch bw off j w) h

private theorem bitsMatch_unique_of_lt {bw off i j : Nat} {w : Word}
    (hi : i < 2 ^ bw) (hj : j < 2 ^ bw)
    (hmi : RangeAvoidanceAndNktAsymmetry.bitsMatch bw off i w = true)
    (hmj : RangeAvoidanceAndNktAsymmetry.bitsMatch bw off j w = true) : i = j := by
  rw [RangeAvoidanceAndNktAsymmetry.bitsMatch_eq_true_iff] at hmi hmj
  exact (RangeAvoidanceAndNktAsymmetry.testBit_eq_iff_lt_pow hi hj).mp fun b hb =>
    (hmi b hb).symm.trans (hmj b hb)

private theorem any_bitsMatch_range_eq (bw off bound : Nat) (hbound : bound ≤ 2 ^ bw)
    (w : Word) (f : Nat → Bool) :
    (List.range bound).any (fun i => RangeAvoidanceAndNktAsymmetry.bitsMatch bw off i w && f i) =
      match findFirstMatch bw off bound w with
      | none => false
      | some i => f i := by
  cases hfind : findFirstMatch bw off bound w with
  | none =>
      apply Bool.eq_false_iff.mpr
      intro hany
      rw [List.any_eq_true] at hany
      obtain ⟨i, hi_mem, hi_and⟩ := hany
      rw [Bool.and_eq_true] at hi_and
      have hnone := List.find?_eq_none.mp (by simpa only [findFirstMatch] using hfind) i hi_mem
      exact absurd hi_and.1 hnone
  | some i₀ =>
      have hi₀_lt : i₀ < bound := findFirstMatch_lt hfind
      have hi₀_mem : i₀ ∈ List.range bound := List.mem_range.mpr hi₀_lt
      have hi₀_bm : RangeAvoidanceAndNktAsymmetry.bitsMatch bw off i₀ w = true :=
        findFirstMatch_spec hfind
      cases hf : f i₀ with
      | true =>
          dsimp only
          rw [hf]
          refine List.any_eq_true.mpr ⟨i₀, hi₀_mem, ?_⟩
          simp [hi₀_bm, hf]
      | false =>
          dsimp only
          rw [hf]
          apply Bool.eq_false_iff.mpr
          intro hany
          rw [List.any_eq_true] at hany
          obtain ⟨j, hj_mem, hj_and⟩ := hany
          rw [Bool.and_eq_true] at hj_and
          have hj_lt : j < bound := List.mem_range.mp hj_mem
          have heq : j = i₀ :=
            bitsMatch_unique_of_lt (Nat.lt_of_lt_of_le hj_lt hbound)
              (Nat.lt_of_lt_of_le hi₀_lt hbound) hj_and.1 hi₀_bm
          subst heq
          rw [hf] at hj_and
          cases hj_and.2

private theorem emitMatchLoop_spec_any
    {inLen off bw m : Nat} (hbound : off + bw ≤ inLen)
    {gs₀ : List OracleCircuit.Gate} (x : Word)
    (condVal : Nat → List OracleCircuit.Gate → Nat × List OracleCircuit.Gate)
    (condSpec : Nat → Bool)
    (hcond : ∀ (i : Nat), i < m → ∀ (gs' : List OracleCircuit.Gate),
      Extends gs₀ gs' → GatesWF inLen gs' → GatesPure gs' →
        Extends gs' (condVal i gs').2 ∧ (condVal i gs').1 < (condVal i gs').2.length ∧
          GatesWF inLen (condVal i gs').2 ∧ GatesPure (condVal i gs').2 ∧
          evalPureAt (condVal i gs').2 x (condVal i gs').1 = condSpec i)
    {gs : List OracleCircuit.Gate} (hext : Extends gs₀ gs)
    (hgs : GatesWF inLen gs) (hp : GatesPure gs) :
    Extends gs (emitMatchLoop off bw condVal m gs).2 ∧
      (emitMatchLoop off bw condVal m gs).1 < (emitMatchLoop off bw condVal m gs).2.length ∧
      GatesWF inLen (emitMatchLoop off bw condVal m gs).2 ∧
      GatesPure (emitMatchLoop off bw condVal m gs).2 ∧
      evalPureAt (emitMatchLoop off bw condVal m gs).2 x
          (emitMatchLoop off bw condVal m gs).1 =
        (List.range m).any (fun i => RangeAvoidanceAndNktAsymmetry.bitsMatch bw off i x && condSpec i) := by
  induction m generalizing gs with
  | zero =>
      have s := emitBool_spec inLen false gs hgs hp x
      refine ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, ?_⟩
      change evalPureAt (emitBool false gs).2 x (emitBool false gs).1 = _
      rw [s.2.2.2.2]
      rfl
  | succ m ih =>
      unfold emitMatchLoop
      have sRest := ih (fun i hi => hcond i (Nat.lt_trans hi (Nat.lt_succ_self m))) hext hgs hp
      have sEq := emitEqConst_spec (val := m) hbound sRest.2.2.1 sRest.2.2.2.1 x
      have hext_eq : Extends gs₀ (emitEqConst off m bw (emitMatchLoop off bw condVal m gs).2).2 :=
        hext.trans (sRest.1.trans sEq.1)
      have sCond := hcond m (Nat.lt_succ_self m) _ hext_eq sEq.2.2.1 sEq.2.2.2.1
      have hEq_lt : (emitEqConst off m bw (emitMatchLoop off bw condVal m gs).2).1 <
          (condVal m (emitEqConst off m bw (emitMatchLoop off bw condVal m gs).2).2).2.length :=
        Nat.lt_of_lt_of_le sEq.2.1 sCond.1.length_le
      have sBoth := emitAnd_spec hEq_lt sCond.2.1 sCond.2.2.1 sCond.2.2.2.1 x
      have hRest_lt : (emitMatchLoop off bw condVal m gs).1 <
          (emitAnd (emitEqConst off m bw (emitMatchLoop off bw condVal m gs).2).1
            (condVal m (emitEqConst off m bw (emitMatchLoop off bw condVal m gs).2).2).1
            (condVal m (emitEqConst off m bw (emitMatchLoop off bw condVal m gs).2).2).2).2.length :=
        Nat.lt_of_lt_of_le sRest.2.1 (sEq.1.trans (sCond.1.trans sBoth.1)).length_le
      have sOr := emitOr_spec hRest_lt sBoth.2.1 sBoth.2.2.1 sBoth.2.2.2.1 x
      refine ⟨sRest.1.trans (sEq.1.trans (sCond.1.trans (sBoth.1.trans sOr.1))),
        sOr.2.1, sOr.2.2.1, sOr.2.2.2.1, ?_⟩
      rw [sOr.2.2.2.2, evalPureAt_extends (sEq.1.trans (sCond.1.trans sBoth.1)) x sRest.2.1,
        sRest.2.2.2.2, sBoth.2.2.2.2, evalPureAt_extends sCond.1 x sEq.2.1, sEq.2.2.2.2, sCond.2.2.2.2]
      rw [List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]

private theorem emitTagCase_spec_any {inLen off tag : Nat} (htag : off + 3 ≤ inLen)
    {gs₀ : List OracleCircuit.Gate} (x : Word)
    (body : List OracleCircuit.Gate → Nat × List OracleCircuit.Gate)
    (bodySpec : Bool)
    (hbody : ∀ gs', Extends gs₀ gs' → GatesWF inLen gs' → GatesPure gs' →
      Extends gs' (body gs').2 ∧ (body gs').1 < (body gs').2.length ∧
        GatesWF inLen (body gs').2 ∧ GatesPure (body gs').2 ∧
        evalPureAt (body gs').2 x (body gs').1 = bodySpec)
    {gs : List OracleCircuit.Gate} (hext : Extends gs₀ gs)
    (hgs : GatesWF inLen gs) (hp : GatesPure gs) :
    Extends gs (emitTagCase off tag body gs).2 ∧
      (emitTagCase off tag body gs).1 < (emitTagCase off tag body gs).2.length ∧
      GatesWF inLen (emitTagCase off tag body gs).2 ∧
      GatesPure (emitTagCase off tag body gs).2 ∧
      evalPureAt (emitTagCase off tag body gs).2 x (emitTagCase off tag body gs).1 =
        (RangeAvoidanceAndNktAsymmetry.bitsMatch 3 off tag x && bodySpec) := by
  unfold emitTagCase
  have sTag := emitEqConst_spec (val := tag) htag hgs hp x
  have sBody := hbody _ (hext.trans sTag.1) sTag.2.2.1 sTag.2.2.2.1
  have hTag_lt : (emitEqConst off tag 3 gs).1 < (body (emitEqConst off tag 3 gs).2).2.length :=
    Nat.lt_of_lt_of_le sTag.2.1 sBody.1.length_le
  have sAnd := emitAnd_spec hTag_lt sBody.2.1 sBody.2.2.1 sBody.2.2.2.1 x
  refine ⟨sTag.1.trans (sBody.1.trans sAnd.1), sAnd.2.1, sAnd.2.2.1, sAnd.2.2.2.1, ?_⟩
  rw [sAnd.2.2.2.2, evalPureAt_extends sBody.1 x sTag.2.1, sTag.2.2.2.2, sBody.2.2.2.2]

private theorem off_bounds_of_lt_any {k s j : Nat} (hj : j < s) :
    j * wGate k s + 3 ≤ genInLen k s ∧
      j * wGate k s + 3 + bitWidth (max k s) ≤ genInLen k s ∧
      j * wGate k s + 3 + bitWidth (max k s) + bitWidth (max k s) ≤ genInLen k s ∧
      s * wGate k s + bitWidth (max k s) ≤ genInLen k s := by
  have hstep : (j + 1) * wGate k s ≤ s * wGate k s := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at hstep
  unfold genInLen
  unfold wGate at hstep ⊢
  omega

private theorem list_getD_mem_of_lt_any (xs : List Nat) {i : Nat} (hi : i < xs.length) :
    xs.getD i 0 ∈ xs := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

/-- Decode the `j`-th gate record from an arbitrary seed `w : Word` into a valid pure `Gate`. -/
def decodeUniversalGate (k s j : Nat) (w : Word) : OracleCircuit.Gate :=
  let bw := bitWidth (max k s)
  let off := j * wGate k s
  let arg1Off := off + 3
  let arg2Off := off + 3 + bw
  match findFirstMatch 3 off 5 w with
  | some 0 => .falsum
  | some 1 => .verum
  | some 2 =>
      match findFirstMatch bw arg1Off k w with
      | some i => .input i
      | none => .falsum
  | some 3 =>
      match findFirstMatch bw arg1Off j w with
      | some i => .neg i
      | none => .falsum
  | some 4 =>
      match findFirstMatch bw arg1Off j w, findFirstMatch bw arg2Off j w with
      | some a, some b => .conj a b
      | _, _ => .falsum
  | _ => .falsum

/-- Every gate produced by `decodeUniversalGate` is oracle-free (`isPureGate`). -/
theorem decodeUniversalGate_isPure (k s j : Nat) (w : Word) :
    isPureGate (decodeUniversalGate k s j w) = true := by
  dsimp only [decodeUniversalGate]
  cases h0 : findFirstMatch 3 (j * wGate k s) 5 w with
  | none => rfl
  | some t =>
      rcases t with _ | _ | _ | _ | _ | _
      · rfl
      · rfl
      · cases findFirstMatch (bitWidth (max k s)) (j * wGate k s + 3) k w <;> rfl
      · cases findFirstMatch (bitWidth (max k s)) (j * wGate k s + 3) j w <;> rfl
      · cases findFirstMatch (bitWidth (max k s)) (j * wGate k s + 3) j w <;>
          cases findFirstMatch (bitWidth (max k s)) (j * wGate k s + 3 + bitWidth (max k s)) j w <;> rfl
      · rfl

/-- Every gate produced by `decodeUniversalGate k s j w` satisfies topological wire validity. -/
theorem decodeUniversalGate_valid (k s j : Nat) (w : Word) :
    OracleCircuit.Gate.valid k j (decodeUniversalGate k s j w) = true := by
  dsimp only [decodeUniversalGate]
  cases h0 : findFirstMatch 3 (j * wGate k s) 5 w with
  | none => rfl
  | some t =>
      rcases t with _ | _ | _ | _ | _ | _
      · rfl
      · rfl
      · cases h1 : findFirstMatch (bitWidth (max k s)) (j * wGate k s + 3) k w with
        | none => rfl
        | some i => exact decide_eq_true (findFirstMatch_lt h1)
      · cases h1 : findFirstMatch (bitWidth (max k s)) (j * wGate k s + 3) j w with
        | none => rfl
        | some i => exact decide_eq_true (findFirstMatch_lt h1)
      · cases h1 : findFirstMatch (bitWidth (max k s)) (j * wGate k s + 3) j w with
        | none => rfl
        | some a =>
            cases h2 : findFirstMatch (bitWidth (max k s)) (j * wGate k s + 3 + bitWidth (max k s)) j w with
            | none => rfl
            | some b => exact decide_eq_true ⟨findFirstMatch_lt h1, findFirstMatch_lt h2⟩
      · rfl

/-- Decode any seed `w : Word` into a pure well-formed `k`-input `OracleCircuit.Circuit` of `≤ max s 1` gates. -/
def decodeUniversalCircuit (k s : Nat) (w : Word) : OracleCircuit.Circuit :=
  let bw := bitWidth (max k s)
  let outOff := s * wGate k s
  match findFirstMatch bw outOff s w with
  | some o => ⟨k, (List.range s).map (fun j => decodeUniversalGate k s j w), o⟩
  | none => ⟨k, [.falsum], 0⟩

/-- Every circuit produced by `decodeUniversalCircuit` is pure (contains no oracle gates). -/
theorem decodeUniversalCircuit_isPure (k s : Nat) (w : Word) :
    IsPureCircuit (decodeUniversalCircuit k s w) := by
  dsimp only [decodeUniversalCircuit, IsPureCircuit]
  cases ho : findFirstMatch (bitWidth (max k s)) (s * wGate k s) s w with
  | none =>
      intro g hg
      simp only [List.mem_singleton] at hg
      subst hg; rfl
  | some o =>
      intro g hg
      simp only [List.mem_map, List.mem_range] at hg
      obtain ⟨j, _, rfl⟩ := hg
      exact decodeUniversalGate_isPure k s j w

/-- Every circuit produced by `decodeUniversalCircuit` is topologically well-formed. -/
theorem decodeUniversalCircuit_wellFormed (k s : Nat) (w : Word) :
    (decodeUniversalCircuit k s w).WellFormed := by
  dsimp only [decodeUniversalCircuit]
  cases ho : findFirstMatch (bitWidth (max k s)) (s * wGate k s) s w with
  | none =>
      refine ⟨Nat.zero_lt_one, fun i => ?_⟩
      simp [OracleCircuit.Gate.valid]
  | some o =>
      refine ⟨by simp only [List.length_map, List.length_range]; exact findFirstMatch_lt ho, fun i => ?_⟩
      have hi : i.val < s := by simpa only [List.length_map, List.length_range] using i.isLt
      simp only [List.getElem_map, List.getElem_range]
      exact decodeUniversalGate_valid k s i.val w

/-- `decodeUniversalCircuit k s w` always has input arity `k`. -/
theorem decodeUniversalCircuit_varCount (k s : Nat) (w : Word) :
    (decodeUniversalCircuit k s w).varCount = k := by
  dsimp only [decodeUniversalCircuit]
  cases findFirstMatch (bitWidth (max k s)) (s * wGate k s) s w <;> rfl

/-- For `1 ≤ s`, `decodeUniversalCircuit k s w` uses at most `s` gates. -/
theorem decodeUniversalCircuit_gates_le {k s : Nat} (hs : 1 ≤ s) (w : Word) :
    (decodeUniversalCircuit k s w).gates.length ≤ s := by
  dsimp only [decodeUniversalCircuit]
  cases findFirstMatch (bitWidth (max k s)) (s * wGate k s) s w with
  | none => simpa using hs
  | some _ => simp

private theorem tag_cases_eval_eq (off : Nat) (w : Word) (c0 c1 c2 c3 c4 : Bool) :
    ((RangeAvoidanceAndNktAsymmetry.bitsMatch 3 off 0 w && c0) ||
     ((RangeAvoidanceAndNktAsymmetry.bitsMatch 3 off 1 w && c1) ||
     ((RangeAvoidanceAndNktAsymmetry.bitsMatch 3 off 2 w && c2) ||
     ((RangeAvoidanceAndNktAsymmetry.bitsMatch 3 off 3 w && c3) ||
     ((RangeAvoidanceAndNktAsymmetry.bitsMatch 3 off 4 w && c4) || false))))) =
      match findFirstMatch 3 off 5 w with
      | some 0 => c0
      | some 1 => c1
      | some 2 => c2
      | some 3 => c3
      | some 4 => c4
      | _ => false := by
  have h8 : ∀ t < 5, t < 2 ^ 3 := fun t ht => Nat.lt_trans ht (by decide)
  cases hf : findFirstMatch 3 off 5 w with
  | none =>
      have hno : ∀ t < 5, RangeAvoidanceAndNktAsymmetry.bitsMatch 3 off t w = false := fun t ht => by
        have hnone := List.find?_eq_none.mp hf t (List.mem_range.mpr ht)
        cases hb : RangeAvoidanceAndNktAsymmetry.bitsMatch 3 off t w
        · rfl
        · exact absurd hb hnone
      simp only [hno 0 (by decide), hno 1 (by decide), hno 2 (by decide),
        hno 3 (by decide), hno 4 (by decide), Bool.false_and, Bool.false_or]
  | some t =>
      have ht_lt : t < 5 := findFirstMatch_lt hf
      have ht_bm : RangeAvoidanceAndNktAsymmetry.bitsMatch 3 off t w = true :=
        findFirstMatch_spec hf
      have hother : ∀ u < 5, u ≠ t → RangeAvoidanceAndNktAsymmetry.bitsMatch 3 off u w = false :=
        fun u hu hne => by
          cases hb : RangeAvoidanceAndNktAsymmetry.bitsMatch 3 off u w
          · rfl
          · exact absurd (bitsMatch_unique_of_lt (h8 u hu) (h8 t ht_lt) hb ht_bm) hne
      have hbm_iff : ∀ u < 5, RangeAvoidanceAndNktAsymmetry.bitsMatch 3 off u w = decide (u = t) :=
        fun u hu => by
          by_cases h : u = t
          · subst h; rw [ht_bm, decide_eq_true rfl]
          · rw [hother u hu h, decide_eq_false h]
      rw [hbm_iff 0 (by decide), hbm_iff 1 (by decide), hbm_iff 2 (by decide),
        hbm_iff 3 (by decide), hbm_iff 4 (by decide)]
      rcases t with _ | _ | _ | _ | _ | t' <;>
        first
        | exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ ht_lt))))) (Nat.not_lt_zero _)
        | simp

private theorem emitGateStep_spec_any {k s j : Nat} (hj : j < s) (xin : Word)
    {prevVals : List Nat} (hpLen : prevVals.length = j)
    {gs : List OracleCircuit.Gate}
    (hpMem : ∀ v ∈ prevVals, v < gs.length)
    (hgs : GatesWF (genInLen k s) gs) (hp : GatesPure gs) (w : Word) :
    Extends gs (emitGateStep k s j xin prevVals gs).2 ∧
      (emitGateStep k s j xin prevVals gs).1 < (emitGateStep k s j xin prevVals gs).2.length ∧
      GatesWF (genInLen k s) (emitGateStep k s j xin prevVals gs).2 ∧
      GatesPure (emitGateStep k s j xin prevVals gs).2 ∧
      evalPureAt (emitGateStep k s j xin prevVals gs).2 w
          (emitGateStep k s j xin prevVals gs).1 =
        (decodeUniversalGate k s j w).eval emptyOracle xin
          (prevVals.map (evalPureAt gs w)) := by
  have hbnds := off_bounds_of_lt_any (k := k) (s := s) hj
  unfold emitGateStep
  dsimp only
  have sC0 := emitTagCase_spec_any (tag := 0) (gs₀ := gs) hbnds.1 w (emitBool false) false
    (fun gs' _ hgs' hp' => emitBool_spec (genInLen k s) false gs' hgs' hp' w)
    (Extends.refl gs) hgs hp
  rcases hC0 : emitTagCase (j * wGate k s) 0 (emitBool false) gs with ⟨idx0, gs0⟩
  rw [hC0] at sC0
  have sC1 := emitTagCase_spec_any (tag := 1) (gs₀ := gs) hbnds.1 w (emitBool true) true
    (fun gs' _ hgs' hp' => emitBool_spec (genInLen k s) true gs' hgs' hp' w)
    sC0.1 sC0.2.2.1 sC0.2.2.2.1
  rcases hC1 : emitTagCase (j * wGate k s) 1 (emitBool true) gs0 with ⟨idx1, gs1⟩
  rw [hC1] at sC1
  have sC2 := emitTagCase_spec_any (tag := 2) (gs₀ := gs) hbnds.1 w
    (emitMatchLoop (j * wGate k s + 3) (bitWidth (max k s))
      (fun i gs' => emitBool (OracleCircuit.lookup xin i) gs') k)
    ((List.range k).any (fun i =>
      RangeAvoidanceAndNktAsymmetry.bitsMatch (bitWidth (max k s)) (j * wGate k s + 3) i w &&
      OracleCircuit.lookup xin i))
    (fun gs' _ hgs' hp' =>
      emitMatchLoop_spec_any hbnds.2.1 (gs₀ := gs') w
        (fun i gs'' => emitBool (OracleCircuit.lookup xin i) gs'')
        (fun i => OracleCircuit.lookup xin i)
        (fun i _ gs'' _ hgs'' hp'' => emitBool_spec (genInLen k s) _ gs'' hgs'' hp'' w)
        (Extends.refl gs') hgs' hp')
    (sC0.1.trans sC1.1) sC1.2.2.1 sC1.2.2.2.1
  rcases hC2 : emitTagCase (j * wGate k s) 2
    (emitMatchLoop (j * wGate k s + 3) (bitWidth (max k s))
      (fun i gs' => emitBool (OracleCircuit.lookup xin i) gs') k) gs1 with ⟨idx2, gs2⟩
  rw [hC2] at sC2
  have sC3 := emitTagCase_spec_any (tag := 3) (gs₀ := gs) hbnds.1 w
    (emitMatchLoop (j * wGate k s + 3) (bitWidth (max k s))
      (fun i gs' => emitNot (prevVals.getD i 0) gs') prevVals.length)
    ((List.range prevVals.length).any (fun i =>
      RangeAvoidanceAndNktAsymmetry.bitsMatch (bitWidth (max k s)) (j * wGate k s + 3) i w &&
      !(evalPureAt gs w (prevVals.getD i 0))))
    (fun gs' hext' hgs' hp' =>
      emitMatchLoop_spec_any hbnds.2.1 (gs₀ := gs) w
        (fun i gs'' => emitNot (prevVals.getD i 0) gs'')
        (fun i => !(evalPureAt gs w (prevVals.getD i 0)))
        (fun i hi gs'' hext'' hgs'' hp'' => by
          have hmem : prevVals.getD i 0 < gs.length := hpMem _ (list_getD_mem_of_lt_any prevVals hi)
          have hlt'' : prevVals.getD i 0 < gs''.length := Nat.lt_of_lt_of_le hmem hext''.length_le
          have sn := emitNot_spec hlt'' hgs'' hp'' w
          refine ⟨sn.1, sn.2.1, sn.2.2.1, sn.2.2.2.1, ?_⟩
          rw [sn.2.2.2.2, evalPureAt_extends hext'' w hmem])
        hext' hgs' hp')
    (sC0.1.trans (sC1.1.trans sC2.1)) sC2.2.2.1 sC2.2.2.2.1
  rcases hC3 : emitTagCase (j * wGate k s) 3
    (emitMatchLoop (j * wGate k s + 3) (bitWidth (max k s))
      (fun i gs' => emitNot (prevVals.getD i 0) gs') prevVals.length) gs2 with ⟨idx3, gs3⟩
  rw [hC3] at sC3
  have sC4 := emitTagCase_spec_any (tag := 4) (gs₀ := gs) hbnds.1 w
    (fun gs' =>
      let rLhs := emitMatchLoop (j * wGate k s + 3) (bitWidth (max k s))
        (fun i gs'' => emitAnd (prevVals.getD i 0) (prevVals.getD i 0) gs'') prevVals.length gs'
      let rRhs := emitMatchLoop (j * wGate k s + 3 + bitWidth (max k s)) (bitWidth (max k s))
        (fun i gs'' => emitAnd (prevVals.getD i 0) (prevVals.getD i 0) gs'') prevVals.length rLhs.2
      emitAnd rLhs.1 rRhs.1 rRhs.2)
    (((List.range prevVals.length).any (fun i =>
        RangeAvoidanceAndNktAsymmetry.bitsMatch (bitWidth (max k s)) (j * wGate k s + 3) i w &&
        evalPureAt gs w (prevVals.getD i 0))) &&
      ((List.range prevVals.length).any (fun i =>
        RangeAvoidanceAndNktAsymmetry.bitsMatch (bitWidth (max k s)) (j * wGate k s + 3 + bitWidth (max k s)) i w &&
        evalPureAt gs w (prevVals.getD i 0))))
    (fun gs' hext' hgs' hp' => by
      have sL := emitMatchLoop_spec_any hbnds.2.1 (gs₀ := gs) w
        (fun i gs'' => emitAnd (prevVals.getD i 0) (prevVals.getD i 0) gs'')
        (fun i => evalPureAt gs w (prevVals.getD i 0))
        (fun i hi gs'' hext'' hgs'' hp'' => by
          have hmem : prevVals.getD i 0 < gs.length := hpMem _ (list_getD_mem_of_lt_any prevVals hi)
          have hlt'' : prevVals.getD i 0 < gs''.length := Nat.lt_of_lt_of_le hmem hext''.length_le
          have sa := emitAnd_spec hlt'' hlt'' hgs'' hp'' w
          refine ⟨sa.1, sa.2.1, sa.2.2.1, sa.2.2.2.1, ?_⟩
          rw [sa.2.2.2.2, evalPureAt_extends hext'' w hmem, Bool.and_self])
        hext' hgs' hp'
      have sR := emitMatchLoop_spec_any hbnds.2.2.1 (gs₀ := gs) w
        (fun i gs'' => emitAnd (prevVals.getD i 0) (prevVals.getD i 0) gs'')
        (fun i => evalPureAt gs w (prevVals.getD i 0))
        (fun i hi gs'' hext'' hgs'' hp'' => by
          have hmem : prevVals.getD i 0 < gs.length := hpMem _ (list_getD_mem_of_lt_any prevVals hi)
          have hlt'' : prevVals.getD i 0 < gs''.length := Nat.lt_of_lt_of_le hmem hext''.length_le
          have sa := emitAnd_spec hlt'' hlt'' hgs'' hp'' w
          refine ⟨sa.1, sa.2.1, sa.2.2.1, sa.2.2.2.1, ?_⟩
          rw [sa.2.2.2.2, evalPureAt_extends hext'' w hmem, Bool.and_self])
        (hext'.trans sL.1) sL.2.2.1 sL.2.2.2.1
      have hL_lt : (emitMatchLoop (j * wGate k s + 3) (bitWidth (max k s))
          (fun i gs'' => emitAnd (prevVals.getD i 0) (prevVals.getD i 0) gs'') prevVals.length gs').1 <
          (emitMatchLoop (j * wGate k s + 3 + bitWidth (max k s)) (bitWidth (max k s))
            (fun i gs'' => emitAnd (prevVals.getD i 0) (prevVals.getD i 0) gs'') prevVals.length _).2.length :=
        Nat.lt_of_lt_of_le sL.2.1 sR.1.length_le
      have sAnd := emitAnd_spec hL_lt sR.2.1 sR.2.2.1 sR.2.2.2.1 w
      refine ⟨sL.1.trans (sR.1.trans sAnd.1), sAnd.2.1, sAnd.2.2.1, sAnd.2.2.2.1, ?_⟩
      rw [sAnd.2.2.2.2, evalPureAt_extends sR.1 w sL.2.1, sL.2.2.2.2, sR.2.2.2.2])
    (sC0.1.trans (sC1.1.trans (sC2.1.trans sC3.1))) sC3.2.2.1 sC3.2.2.2.1
  rcases hC4 : emitTagCase (j * wGate k s) 4 _ gs3 with ⟨idx4, gs4⟩
  rw [hC4] at sC4
  have hmemList : ∀ v ∈ [idx0, idx1, idx2, idx3, idx4], v < gs4.length := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact Nat.lt_of_lt_of_le sC0.2.1 (sC1.1.trans (sC2.1.trans (sC3.1.trans sC4.1))).length_le
    · exact Nat.lt_of_lt_of_le sC1.2.1 (sC2.1.trans (sC3.1.trans sC4.1)).length_le
    · exact Nat.lt_of_lt_of_le sC2.2.1 (sC3.1.trans sC4.1).length_le
    · exact Nat.lt_of_lt_of_le sC3.2.1 sC4.1.length_le
    · exact sC4.2.1
  have sOr := emitOrList_spec hmemList sC4.2.2.1 sC4.2.2.2.1 w
  have hextTot : Extends gs (emitOrList [idx0, idx1, idx2, idx3, idx4] gs4).2 :=
    sC0.1.trans (sC1.1.trans (sC2.1.trans (sC3.1.trans (sC4.1.trans sOr.1))))
  refine ⟨hextTot, sOr.2.1, sOr.2.2.1, sOr.2.2.2.1, ?_⟩
  rw [sOr.2.2.2.2]
  simp only [List.any_cons, List.any_nil]
  rw [evalPureAt_extends (sC1.1.trans (sC2.1.trans (sC3.1.trans sC4.1))) w sC0.2.1,
    evalPureAt_extends (sC2.1.trans (sC3.1.trans sC4.1)) w sC1.2.1,
    evalPureAt_extends (sC3.1.trans sC4.1) w sC2.2.1,
    evalPureAt_extends sC4.1 w sC3.2.1,
    sC0.2.2.2.2, sC1.2.2.2.2, sC2.2.2.2.2, sC3.2.2.2.2, sC4.2.2.2.2]
  have hk_pow : k ≤ 2 ^ bitWidth (max k s) :=
    Nat.le_of_lt (lt_two_pow_bitWidth (max k s) k (le_max_left k s))
  have hj_pow : j ≤ 2 ^ bitWidth (max k s) :=
    Nat.le_of_lt (lt_two_pow_bitWidth (max k s) j (Nat.le_trans (Nat.le_of_lt hj) (le_max_right k s)))
  rw [any_bitsMatch_range_eq _ _ k hk_pow w,
    hpLen,
    any_bitsMatch_range_eq _ _ j hj_pow w,
    any_bitsMatch_range_eq _ _ j hj_pow w,
    any_bitsMatch_range_eq _ _ j hj_pow w]
  rw [tag_cases_eval_eq]
  unfold decodeUniversalGate
  dsimp only
  have hLookup : ∀ i : Nat, i < j →
      OracleCircuit.lookup (prevVals.map (evalPureAt gs w)) i =
        evalPureAt gs w (prevVals.getD i 0) := fun i hi => by
    have hi' : i < prevVals.length := hpLen.symm ▸ hi
    simp only [OracleCircuit.lookup, List.getElem?_map, List.getElem?_eq_getElem hi',
      List.getD_eq_getElem?_getD, Option.map_some, Option.getD_some]
  cases htag : findFirstMatch 3 (j * wGate k s) 5 w with
  | none => rfl
  | some t =>
      match t with
      | 0 => rfl
      | 1 => rfl
      | 2 => cases findFirstMatch (bitWidth (max k s)) (j * wGate k s + 3) k w <;> rfl
      | 3 =>
          cases h1 : findFirstMatch (bitWidth (max k s)) (j * wGate k s + 3) j w with
          | none => rfl
          | some i =>
              change (!(evalPureAt gs w (prevVals.getD i 0))) =
                (!(OracleCircuit.lookup (prevVals.map (evalPureAt gs w)) i))
              rw [hLookup i (findFirstMatch_lt h1)]
      | 4 =>
          cases h1 : findFirstMatch (bitWidth (max k s)) (j * wGate k s + 3) j w with
          | none => rfl
          | some a =>
              cases h2 : findFirstMatch (bitWidth (max k s)) (j * wGate k s + 3 + bitWidth (max k s)) j w with
              | none => simp [OracleCircuit.Gate.eval]
              | some b =>
                  change (evalPureAt gs w (prevVals.getD a 0) &&
                      evalPureAt gs w (prevVals.getD b 0)) =
                    (OracleCircuit.lookup (prevVals.map (evalPureAt gs w)) a &&
                      OracleCircuit.lookup (prevVals.map (evalPureAt gs w)) b)
                  rw [hLookup a (findFirstMatch_lt h1), hLookup b (findFirstMatch_lt h2)]
      | _ + 5 => rfl

private theorem emitEvalCircuitOnWord_spec_any {k s m : Nat} (hm : m ≤ s) (xin w : Word)
    {gs : List OracleCircuit.Gate} (hgs : GatesWF (genInLen k s) gs) (hp : GatesPure gs) :
    let res := emitEvalCircuitOnWord k s xin m gs
    Extends gs res.2 ∧ res.1.length = m ∧ (∀ v ∈ res.1, v < res.2.length) ∧
      GatesWF (genInLen k s) res.2 ∧ GatesPure res.2 ∧
      res.1.map (evalPureAt res.2 w) =
        OracleCircuit.evalGates emptyOracle xin
          ((List.range m).map (fun j => decodeUniversalGate k s j w)) [] := by
  induction m generalizing gs with
  | zero =>
      dsimp only [emitEvalCircuitOnWord]
      refine ⟨Extends.refl gs, rfl, (fun _ h => by cases h), hgs, hp, rfl⟩
  | succ m ih =>
      have hm_lt : m < s := hm
      have ihSpec := ih (Nat.le_of_lt hm_lt) hgs hp
      dsimp only [emitEvalCircuitOnWord]
      rcases hprev_eq : emitEvalCircuitOnWord k s xin m gs with ⟨pIdxs, pGs⟩
      dsimp only at ihSpec
      rw [hprev_eq] at ihSpec
      have hstep := emitGateStep_spec_any (k := k) (s := s) (j := m) hm_lt xin
        ihSpec.2.1 ihSpec.2.2.1 ihSpec.2.2.2.1 ihSpec.2.2.2.2.1 w
      rcases hstep_eq : emitGateStep k s m xin pIdxs pGs with ⟨sIdx, sGs⟩
      dsimp only at hstep
      rw [hstep_eq] at hstep
      refine ⟨ihSpec.1.trans hstep.1, ?_, ?_, hstep.2.2.1, hstep.2.2.2.1, ?_⟩
      · simp only [List.length_append, List.length_singleton, ihSpec.2.1]
      · intro v hv
        simp only [List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact Nat.lt_of_lt_of_le (ihSpec.2.2.1 v hv) hstep.1.length_le
        · exact hstep.2.1
      · rw [List.map_append, List.map_singleton, List.range_succ, List.map_append,
          List.map_singleton, OracleCircuit.evalGates_append]
        have hpref : pIdxs.map (evalPureAt sGs w) = pIdxs.map (evalPureAt pGs w) :=
          List.map_congr_left fun v hv => evalPureAt_extends hstep.1 w (ihSpec.2.2.1 v hv)
        rw [hpref, hstep.2.2.2.2, ihSpec.2.2.2.2.2]
        rfl

private theorem emitSelectOutput_spec_any {k s : Nat} (xin w : Word)
    {gs : List OracleCircuit.Gate} (hgs : GatesWF (genInLen k s) gs) (hp : GatesPure gs) :
    let res := emitSelectOutput k s xin gs
    Extends gs res.2 ∧ res.1 < res.2.length ∧ GatesWF (genInLen k s) res.2 ∧ GatesPure res.2 ∧
      evalPureAt res.2 w res.1 = evalPure (decodeUniversalCircuit k s w) xin := by
  have heval := emitEvalCircuitOnWord_spec_any (k := k) (s := s) (Nat.le_refl s) xin w hgs hp
  dsimp only [emitSelectOutput]
  rcases heval_eq : emitEvalCircuitOnWord k s xin s gs with ⟨evalIdxs, evalGs⟩
  dsimp only at heval
  rw [heval_eq] at heval
  have hbound : s * wGate k s + bitWidth (max k s) ≤ genInLen k s := Nat.le_refl _
  have hsLoop := emitMatchLoop_spec_any hbound (gs₀ := evalGs) w
    (fun o gs' => emitAnd (evalIdxs.getD o 0) (evalIdxs.getD o 0) gs')
    (fun o => evalPureAt evalGs w (evalIdxs.getD o 0))
    (fun o ho gs' hext' hgs' hp' => by
      have ho_len : o < evalIdxs.length := by rw [heval.2.1]; exact ho
      have hmem : evalIdxs.getD o 0 < evalGs.length :=
        heval.2.2.1 _ (list_getD_mem_of_lt_any evalIdxs ho_len)
      have hlt' : evalIdxs.getD o 0 < gs'.length := Nat.lt_of_lt_of_le hmem hext'.length_le
      have sa := emitAnd_spec hlt' hlt' hgs' hp' w
      refine ⟨sa.1, sa.2.1, sa.2.2.1, sa.2.2.2.1, ?_⟩
      rw [sa.2.2.2.2, evalPureAt_extends hext' w hmem, Bool.and_self])
    (Extends.refl evalGs) heval.2.2.2.1 heval.2.2.2.2.1
  refine ⟨heval.1.trans hsLoop.1, hsLoop.2.1, hsLoop.2.2.1, hsLoop.2.2.2.1, ?_⟩
  rw [hsLoop.2.2.2.2]
  have hs_pow : s ≤ 2 ^ bitWidth (max k s) :=
    Nat.le_of_lt (lt_two_pow_bitWidth (max k s) s (le_max_right k s))
  rw [any_bitsMatch_range_eq _ _ s hs_pow w]
  unfold decodeUniversalCircuit
  dsimp only
  cases ho : findFirstMatch (bitWidth (max k s)) (s * wGate k s) s w with
  | none => rfl
  | some o =>
      dsimp only
      have ho_lt : o < evalIdxs.length := heval.2.1.symm ▸ findFirstMatch_lt ho
      have hval : evalPureAt evalGs w (evalIdxs.getD o 0) =
          OracleCircuit.lookup (evalIdxs.map (evalPureAt evalGs w)) o := by
        simp only [OracleCircuit.lookup, List.getElem?_map, List.getElem?_eq_getElem ho_lt,
          List.getD_eq_getElem?_getD, Option.map_some, Option.getD_some]
      rw [hval, heval.2.2.2.2.2]
      rfl

private theorem emitAllWords_spec_any (k s : Nat) (ws : List Word)
    {gs : List OracleCircuit.Gate} (hgs : GatesWF (genInLen k s) gs) (hp : GatesPure gs) :
    let res := emitAllWords k s ws gs
    Extends gs res.2 ∧ (∀ o ∈ res.1, o < res.2.length) ∧
      GatesWF (genInLen k s) res.2 ∧ GatesPure res.2 ∧
      ∀ w : Word,
        res.1.map (evalPureAt res.2 w) = ws.map (evalPure (decodeUniversalCircuit k s w)) := by
  induction ws generalizing gs with
  | nil =>
      exact ⟨Extends.refl gs, (fun _ h => by cases h), hgs, hp, fun _ => rfl⟩
  | cons xin rest ih =>
      dsimp only [emitAllWords]
      have s1 := emitSelectOutput_spec_any xin [] hgs hp
      rcases h1 : emitSelectOutput k s xin gs with ⟨o1, gs1⟩
      dsimp only at s1
      rw [h1] at s1
      have sRest := ih s1.2.2.1 s1.2.2.2.1
      rcases hRest : emitAllWords k s rest gs1 with ⟨os, gs2⟩
      dsimp only at sRest
      rw [hRest] at sRest
      refine ⟨s1.1.trans sRest.1, ?_, sRest.2.2.1, sRest.2.2.2.1, fun w => ?_⟩
      · intro o ho
        rcases List.mem_cons.mp ho with rfl | ho
        · exact Nat.lt_of_lt_of_le s1.2.1 sRest.1.length_le
        · exact sRest.2.1 o ho
      · simp only [List.map_cons]
        have s1w := emitSelectOutput_spec_any xin w hgs hp
        dsimp only at s1w
        rw [h1] at s1w
        rw [evalPureAt_extends sRest.1 w s1.2.1, s1w.2.2.2.2, sRest.2.2.2.2 w]

/-- **Universal Generator Exact Evaluation (`universalTTGen_evalMulti_eq_circuitTable`):**
for every seed `w : Word` whatsoever (valid or malformed), `evalMulti (universalTTGen k s) w`
equals `circuitTable k (decodeUniversalCircuit k s w)`. -/
theorem universalTTGen_evalMulti_eq_circuitTable (k s : Nat) (w : Word) :
    evalMulti (universalTTGen k s) w = circuitTable k (decodeUniversalCircuit k s w) := by
  have hwf0 : GatesWF (genInLen k s) [] := fun i hi => absurd hi (Nat.not_lt_zero _)
  have hp0 : GatesPure [] := fun _ hg => by cases hg
  have sp := emitAllWords_spec_any k s (wordsOfLen k) hwf0 hp0
  unfold evalMulti universalTTGen circuitTable
  exact sp.2.2.2.2 w

/-- **Exact Range Equivalence for `universalTTGen`:**
for `1 ≤ s`, a word `y` avoids `universalTTGen k s` on `{0,1}^{genInLen k s}` if and only if
`y.length = 2 ^ k` and no pure well-formed `k`-input `≤ s`-gate circuit computes `y`. -/
theorem universalTTGen_avoid_iff_hard_truth_table (k s : Nat) (hs : 1 ≤ s) (y : Word) :
    IsAvoidSolution (universalTTGen k s) y ↔
      (y.length = 2 ^ k ∧
        ¬ ∃ C : OracleCircuit.Circuit,
          IsPureCircuit C ∧ C.WellFormed ∧ C.varCount = k ∧ C.gates.length ≤ s ∧
            circuitTable k C = y) := by
  constructor
  · intro hy
    have h := avoid_solver_implies_explicit_hard_truth_table k s y hy
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨hy_len, hhard⟩
    refine ⟨by simpa [universalTTGen_outputs_length] using hy_len, ?_⟩
    intro w _ hev
    rw [universalTTGen_evalMulti_eq_circuitTable k s w] at hev
    exact hhard ⟨decodeUniversalCircuit k s w, decodeUniversalCircuit_isPure k s w,
      decodeUniversalCircuit_wellFormed k s w, decodeUniversalCircuit_varCount k s w,
      decodeUniversalCircuit_gates_le hs w, hev⟩

/-! ### Exact Range Characterization for `b2TruthTableGen` and `oracleTruthTableGen` -/

private def normalizeB2Gate (n i : Nat) (g : B2Gate) : B2Gate :=
  if g.lhs < n + i then
    if g.rhs < n + i then g
    else ⟨g.op.fixRight false, g.lhs, 0⟩
  else
    if g.rhs < n + i then ⟨g.op.fixLeft false, 0, g.rhs⟩
    else ⟨B2Op.constOp (g.op.eval false false), 0, 0⟩

private theorem normalizeB2Gate_valid {n i : Nat} (hn : 1 ≤ n) (g : B2Gate) :
    (normalizeB2Gate n i g).lhs < n + i ∧ (normalizeB2Gate n i g).rhs < n + i := by
  dsimp only [normalizeB2Gate]
  split_ifs <;> (try dsimp only) <;> omega

private theorem normalizeB2Gate_eval (vals : Word) {n : Nat} (hlen : n ≤ vals.length) (g : B2Gate) :
    (normalizeB2Gate n (vals.length - n) g).op.eval
        (OracleCircuit.lookup vals (normalizeB2Gate n (vals.length - n) g).lhs)
        (OracleCircuit.lookup vals (normalizeB2Gate n (vals.length - n) g).rhs) =
      g.op.eval (OracleCircuit.lookup vals g.lhs) (OracleCircuit.lookup vals g.rhs) := by
  have hsub : n + (vals.length - n) = vals.length := by omega
  have hge : ∀ k, ¬ (k < vals.length) → OracleCircuit.lookup vals k = false := fun k hk => by
    simp only [OracleCircuit.lookup, List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.getD_none]
  dsimp only [normalizeB2Gate]
  rw [hsub]
  split_ifs with hl hr₁ hr₂
  · rfl
  · simp [B2Op.eval_fixRight, hge g.rhs hr₁]
  · simp [B2Op.eval_fixLeft, hge g.lhs hl]
  · simp [B2Op.eval_constOp, hge g.lhs hl, hge g.rhs hr₂]

private def normalizeB2Gates (n idx : Nat) : List B2Gate → List B2Gate
  | [] => []
  | g :: gs => normalizeB2Gate n idx g :: normalizeB2Gates n (idx + 1) gs

private theorem normalizeB2Gates_length (n idx : Nat) (gs : List B2Gate) :
    (normalizeB2Gates n idx gs).length = gs.length := by
  induction gs generalizing idx with
  | nil => rfl
  | cons g gs ih => simp [normalizeB2Gates, ih]

private theorem normalizeB2Gates_valid {n : Nat} (hn : 1 ≤ n) :
    ∀ (idx : Nat) (gs : List B2Gate) (i : Nat) (hi : i < (normalizeB2Gates n idx gs).length),
      let ng := normalizeB2Gates n idx gs
      ng[i].lhs < n + (idx + i) ∧ ng[i].rhs < n + (idx + i)
  | _, [], _, hi => absurd hi (Nat.not_lt_zero _)
  | idx, g :: gs, 0, _ => by
      simp only [normalizeB2Gates, List.getElem_cons_zero, Nat.add_zero]
      exact normalizeB2Gate_valid hn g
  | idx, g :: gs, i + 1, hi => by
      simp only [normalizeB2Gates, List.getElem_cons_succ]
      have hi' : i < (normalizeB2Gates n (idx + 1) gs).length := by
        simpa [normalizeB2Gates] using Nat.lt_of_succ_lt_succ hi
      have ih := normalizeB2Gates_valid hn (idx + 1) gs i hi'
      simpa only [Nat.add_assoc, show idx + 1 + i = idx + (i + 1) by omega] using ih

private theorem evalB2Gates_normalizeB2Gates {n : Nat} (gs : List B2Gate) (vals : Word)
    (hlen : n ≤ vals.length) :
    evalB2Gates (normalizeB2Gates n (vals.length - n) gs) vals = evalB2Gates gs vals := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      simp only [normalizeB2Gates, evalB2Gates]
      rw [normalizeB2Gate_eval vals hlen g]
      have hlen1 : n ≤ (vals ++ [g.op.eval (OracleCircuit.lookup vals g.lhs)
          (OracleCircuit.lookup vals g.rhs)]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      have hsub : (vals ++ [g.op.eval (OracleCircuit.lookup vals g.lhs)
          (OracleCircuit.lookup vals g.rhs)]).length - n = vals.length - n + 1 := by
        simp only [List.length_append, List.length_singleton]; omega
      have ih' := ih _ hlen1
      rwa [hsub] at ih'

private theorem mem_allB2OutsBound_valid {o : B2Out} {bound : Nat}
    (ho : o ∈ allB2OutsBound bound) : o.valid bound = true := by
  dsimp only [allB2OutsBound] at ho
  rcases List.mem_append.mp ho with hconst | hwire
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hconst
    rcases hconst with rfl | rfl <;> rfl
  · obtain ⟨idx, hidx, hmem⟩ := List.mem_flatMap.mp hwire
    have hlt := List.mem_range.mp hidx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> exact decide_eq_true hlt

private theorem allB2GateLists_mem_length {bound G : Nat} :
    ∀ {gs : List B2Gate}, gs ∈ allB2GateLists bound G → gs.length = G := by
  induction G with
  | zero =>
      intro gs hgs
      simp only [allB2GateLists, List.mem_singleton] at hgs
      subst hgs; rfl
  | succ G ih =>
      intro gs hgs
      dsimp only [allB2GateLists] at hgs
      obtain ⟨g, _, hmp⟩ := List.mem_flatMap.mp hgs
      obtain ⟨gs', hgs', rfl⟩ := List.mem_map.mp hmp
      simp [ih hgs']

/-- Any `C ∈ allFixedLenB2Circuits n G` (`1 ≤ n`) normalizes to a topologically well-formed
`B2Circuit` with `size = G`, `varCount = n`, and identical evaluation. -/
theorem allFixedLenB2Circuits_hasB2Size {n G : Nat} (hn : 1 ≤ n) {C : B2Circuit}
    (hC : C ∈ allFixedLenB2Circuits n G) :
    HasB2Size C.eval n G := by
  dsimp only [allFixedLenB2Circuits] at hC
  obtain ⟨o, ho, hmap⟩ := List.mem_flatMap.mp hC
  obtain ⟨gs, hgs_mem, rfl⟩ := List.mem_map.mp hmap
  have hgs_len : gs.length = G := allB2GateLists_mem_length hgs_mem
  let C' : B2Circuit := ⟨n, normalizeB2Gates n 0 gs, o⟩
  have hsz' : C'.size = G := by
    simp only [C', B2Circuit.size, normalizeB2Gates_length, hgs_len]
  have hout : o.valid (n + (normalizeB2Gates n 0 gs).length) = true := by
    rw [normalizeB2Gates_length, hgs_len]
    exact mem_allB2OutsBound_valid ho
  have hwf : C'.WellFormed := B2Circuit.wellFormed_of_forall hout fun i hi => by
    simpa only [C', Nat.zero_add] using normalizeB2Gates_valid hn 0 gs i hi
  refine ⟨C', by rw [hsz'], hwf, rfl, fun z _ => ?_⟩
  dsimp only [C', B2Circuit.eval]
  have hlen : (padInput n z).length = n := padInput_length n z
  have hev := evalB2Gates_normalizeB2Gates gs (padInput n z) (Nat.le_of_eq hlen.symm)
  rw [hlen, Nat.sub_self] at hev
  rw [hev]

/-- Every output of `b2TruthTableGen n G s` (`1 ≤ n`) is computed by a well-formed `≤ G`-gate `B_2` circuit. -/
theorem b2TruthTableGen_hasB2Size {n G : Nat} (hn : 1 ≤ n) (s : Word) :
    HasB2Size (evalTable n (b2TruthTableGen n G s)) n G := by
  dsimp only [b2TruthTableGen]
  let circs := allFixedLenB2Circuits n G
  cases hget : circs[wordToNat s]? with
  | none =>
      let C0 : B2Circuit := ⟨n, [], .const false⟩
      refine ⟨C0, Nat.zero_le G, ⟨rfl, fun i => absurd i.isLt (Nat.not_lt_zero _)⟩, rfl, fun z hz => ?_⟩
      dsimp only [C0, B2Circuit.eval, evalB2Gates, B2Out.eval, evalTable]
      simp only [hz, ↓reduceIte, OracleCircuit.lookup]
      let rep := List.replicate (2 ^ n) false
      cases hopt : rep[wordIndex n z]? with
      | none => rfl
      | some b =>
          have hb := List.eq_of_mem_replicate (List.mem_of_getElem? hopt)
          simp [hb]
  | some C =>
      dsimp only
      have hmem : C ∈ allFixedLenB2Circuits n G := List.mem_of_getElem? hget
      obtain ⟨C', hsz, hwf, hvc, hev⟩ := allFixedLenB2Circuits_hasB2Size hn hmem
      refine ⟨C', hsz, hwf, hvc, fun z hz => ?_⟩
      rw [hev z hz]
      have hlen : ((wordsOfLen n).map C.eval).length = 2 ^ n := by
        rw [List.length_map, wordsOfLen_length]
      have hmap := map_evalTable_eq_of_length hlen
      have hz_mem : z ∈ wordsOfLen n := (mem_wordsOfLen_iff n z).mpr hz
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz_mem
      have h1 := congrArg (fun l : Word => l[i]?.getD false) hmap
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
        Option.getD_some] at h1
      exact h1.symm

/-- **Exact Equivalence for `b2TruthTableGen`:**
for `2 ≤ n`, `G ≤ 2 ^ n / (8 * n)`, and `y.length = 2 ^ n`, escaping `b2TruthTableGen n G`
on `(2^n - 1)`-bit seeds is equivalent to `¬ HasB2Size (evalTable n y) n G`. -/
theorem b2TruthTableGen_avoid_iff_not_hasB2Size {n G : Nat} (hn : 2 ≤ n)
    (hG : G ≤ 2 ^ n / (8 * n)) {y : Word} (hy_len : y.length = 2 ^ n) :
    (∀ s : Word, s.length = 2 ^ n - 1 → b2TruthTableGen n G s ≠ y) ↔
      ¬ HasB2Size (evalTable n y) n G := by
  constructor
  · exact fun havoid => korten_avoid_to_near_max_b2 hn hG hy_len havoid
  · intro hnot s _ hseq
    apply hnot
    obtain ⟨C, hsz, hwf, hvc, hev⟩ := b2TruthTableGen_hasB2Size (n := n) (G := G) (by omega) s
    refine ⟨C, hsz, hwf, hvc, fun z hz => ?_⟩
    rw [hev z hz, hseq]

/-- Checked `OracleCircuit` truth-table generator enforcing `C.varCount = n` so every
output is computed by a well-formed `n`-input circuit of encoded bit-size `≤ S`. -/
def checkedOracleTTGen (n : Nat) (x : Word) : Word :=
  match OracleCircuit.parseUnary x with
  | none => List.replicate (2 ^ n) false
  | some (_, code) =>
      match OracleCircuit.parse code with
      | none => List.replicate (2 ^ n) false
      | some C =>
          if C.varCount = n then
            (wordsOfLen n).map (evalPure C)
          else List.replicate (2 ^ n) false

/-- **Exact Equivalence for `checkedOracleTTGen` (`[propext, Quot.sound]`):**
for `n + 7 ≤ S` and `y.length = 2 ^ n`, escaping `checkedOracleTTGen n` on `(S + 1)`-bit inputs
is equivalent to `¬ HasCircuitOfBitSize (evalTable n y) n S`. -/
theorem checkedOracleTTGen_avoid_iff_not_hasCircuitOfBitSize {n S : Nat} (hS : n + 7 ≤ S)
    {y : Word} (hy_len : y.length = 2 ^ n) :
    (∀ x : Word, x.length = S + 1 → checkedOracleTTGen n x ≠ y) ↔
      ¬ HasCircuitOfBitSize (evalTable n y) n S := by
  have hConst : ComputesSlice (NaturalProofsBarrier.constFalseCircuit n)
      (evalTable n (List.replicate (2 ^ n) false)) n :=
    NaturalProofsBarrier.constFalseCircuit_computesSlice n
  have hConstLen : (OracleCircuit.encode (NaturalProofsBarrier.constFalseCircuit n)).length ≤ S := by
    rw [NaturalProofsBarrier.constFalseCircuit_encode_length]; exact hS
  have hTabEq : ∀ (C : OracleCircuit.Circuit) (z : Word), z.length = n →
      evalTable n ((wordsOfLen n).map (evalPure C)) z = evalPure C z := by
    intro C z hz
    have hlen : ((wordsOfLen n).map (evalPure C)).length = 2 ^ n := by
      rw [List.length_map, wordsOfLen_length]
    have hmap := map_evalTable_eq_of_length hlen
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((mem_wordsOfLen_iff n z).mpr hz)
    have h1 := congrArg (fun l : Word => l[i]?.getD false) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      Option.getD_some] at h1
    exact h1
  constructor
  · intro havoid ⟨C, hlen, hwf, hvc, hev⟩
    let pad := S - (OracleCircuit.encode C).length
    let x := OracleCircuit.unary pad ++ OracleCircuit.encode C
    have hx_len : x.length = S + 1 := by
      dsimp only [x, pad]
      rw [List.length_append, OracleCircuit.unary_length]
      omega
    have hgen : checkedOracleTTGen n x = y := by
      dsimp only [checkedOracleTTGen, x]
      rw [OracleCircuit.parseUnary_append]
      dsimp only
      rw [OracleCircuit.parse_encode C hwf]
      simp only [hvc, ↓reduceIte]
      calc (wordsOfLen n).map (evalPure C)
          = (wordsOfLen n).map (evalTable n y) :=
              List.map_congr_left fun z hz => hev z ((mem_wordsOfLen_iff n z).mp hz)
        _ = y := map_evalTable_eq_of_length hy_len
    exact havoid x hx_len hgen
  · intro hnot x hx_len hxeq
    apply hnot
    dsimp only [checkedOracleTTGen] at hxeq
    cases hpu : OracleCircuit.parseUnary x with
    | none =>
        rw [hpu] at hxeq
        exact ⟨NaturalProofsBarrier.constFalseCircuit n, hConstLen, by rw [← hxeq]; exact hConst⟩
    | some p =>
        rw [hpu] at hxeq
        dsimp only at hxeq
        cases hp : OracleCircuit.parse p.2 with
        | none =>
            rw [hp] at hxeq
            exact ⟨NaturalProofsBarrier.constFalseCircuit n, hConstLen, by rw [← hxeq]; exact hConst⟩
        | some C =>
            rw [hp] at hxeq
            dsimp only at hxeq
            split_ifs at hxeq with hvc
            · obtain ⟨hp2, hwf⟩ := (OracleCircuit.parse_eq_some_iff p.2 C).mp hp
              have hxs := OracleCircuit.parseUnary_sound x p.1 p.2 hpu
              have hlen : (OracleCircuit.encode C).length ≤ S := by
                have hl := congrArg List.length hxs
                rw [hx_len, List.length_append, OracleCircuit.unary_length, hp2] at hl
                omega
              refine ⟨C, hlen, hwf, hvc, fun z hz => ?_⟩
              rw [← hxeq, hTabEq C z hz]
            · exact ⟨NaturalProofsBarrier.constFalseCircuit n, hConstLen, by rw [← hxeq]; exact hConst⟩

/-! ### Section 1B: `FP` ↔ `E` and `FP^{NP}` ↔ `E^{NP}` Korten `AVOID` Equivalences -/

/-- Uniform single-exponential-time (`E = DTIME(2^{O(n)})`) computability in the step-counted
`WordExpr` model: evaluates `prog` on `[x]` within `coeff * 2 ^ (deg * (x.length + 1))` steps. -/
structure ExpWitness (f : Word → Word) where
  prog : WordExpr
  closed : IsClosed 1 prog = true
  coeff : Nat
  deg : Nat
  spec : ∀ x : Word, ∃ r,
    evalExpr (coeff * 2 ^ (deg * (x.length + 1))) [x] prog = some (f x, r)

/-- Single-exponential-time `E`-computability predicate on `Word → Word`. -/
def ExpTimeFn (f : Word → Word) : Prop := Nonempty (ExpWitness f)

/-- Extensionality for `ExpTimeFn`. -/
theorem ExpTimeFn.of_eq {f g : Word → Word} (hf : ExpTimeFn f) (heq : ∀ x, f x = g x) :
    ExpTimeFn g := by
  rcases hf with ⟨w⟩
  exact ⟨⟨w.prog, w.closed, w.coeff, w.deg, fun x => by simpa only [heq x] using w.spec x⟩⟩

/-- Every `ExpWitness` yields output length bounded by its `2^{O(n)}` step budget. -/
theorem ExpWitness.len_le {f : Word → Word} (w : ExpWitness f) (x : Word) :
    (f x).length ≤ w.coeff * 2 ^ (w.deg * (x.length + 1)) := by
  obtain ⟨r, hr⟩ := w.spec x
  exact Nat.le_trans (evalExpr_length_le hr) (Nat.sub_le _ _)

/-- Helper: running an `ExpWitness` with any larger fuel preserves its output and preserves margin. -/
theorem expWitness_eval_margin {f : Word → Word} (w : ExpWitness f) (x : Word)
    {margin fuel : Nat} (hf : w.coeff * 2 ^ (w.deg * (x.length + 1)) + margin ≤ fuel) :
    ∃ r, evalExpr fuel [x] w.prog = some (f x, r) ∧ margin ≤ r := by
  obtain ⟨r₀, hr₀⟩ := w.spec x
  have hle : w.coeff * 2 ^ (w.deg * (x.length + 1)) ≤ fuel := by omega
  have hm := evalExpr_mono hle hr₀
  refine ⟨r₀ + (fuel - w.coeff * 2 ^ (w.deg * (x.length + 1))), hm, by omega⟩

private theorem exp_comp_bound (cf df cg dg n : Nat) :
    cf * (cg * 2 ^ (dg * n) + 1) ^ df ≤ cf * (cg + 1) ^ df * 2 ^ (df * dg * n) := by
  have hpow1 : 1 ≤ 2 ^ (dg * n) := Nat.one_le_pow _ 2 (by decide)
  have h1 : cg * 2 ^ (dg * n) + 1 ≤ (cg + 1) * 2 ^ (dg * n) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (cg * 2 ^ (dg * n) + 1) ^ df ≤ ((cg + 1) * 2 ^ (dg * n)) ^ df :=
    Nat.pow_le_pow_left h1 df
  have h3 : ((cg + 1) * 2 ^ (dg * n)) ^ df = (cg + 1) ^ df * 2 ^ (df * dg * n) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (dg * n) df, Nat.mul_assoc df dg n]
  calc cf * (cg * 2 ^ (dg * n) + 1) ^ df
      ≤ cf * ((cg + 1) ^ df * 2 ^ (df * dg * n)) := Nat.mul_le_mul_left cf (h3 ▸ h2)
    _ = cf * (cg + 1) ^ df * 2 ^ (df * dg * n) := (Nat.mul_assoc _ _ _).symm

/-- Composing a `PolyTimeFn` (`FP`) outer function with an `ExpTimeFn` (`E`) inner function
remains in `ExpTimeFn` (`E`). -/
theorem polyTimeFn_comp_expTimeFn {f g : Word → Word} (hf : PolyTimeFn f) (hg : ExpTimeFn g) :
    ExpTimeFn (fun x => f (g x)) := by
  rcases hf with ⟨wf⟩
  rcases hg with ⟨wg⟩
  let D := max wg.deg (wf.deg * wg.deg)
  let C := wg.coeff + wf.coeff * (wg.coeff + 1) ^ wf.deg + 2
  refine ⟨⟨.letE wg.prog wf.prog, ?_, C, D, fun x => ?_⟩⟩
  · simp only [IsClosed, Bool.and_eq_true]
    exact ⟨wg.closed, isClosed_mono (by decide) wf.closed⟩
  · let n := x.length + 1
    have hn : 1 ≤ n := Nat.succ_pos _
    have hpow_le : ∀ a b : Nat, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b h =>
      Nat.pow_le_pow_right (by decide) h
    have hg_le : wg.coeff * 2 ^ (wg.deg * n) ≤ wg.coeff * 2 ^ (D * n) :=
      Nat.mul_le_mul_left _ (hpow_le _ _ (Nat.mul_le_mul_right n (le_max_left _ _)))
    have hf_le : wf.coeff * ((g x).length + 1) ^ wf.deg ≤
        wf.coeff * (wg.coeff + 1) ^ wf.deg * 2 ^ (D * n) := by
      calc wf.coeff * ((g x).length + 1) ^ wf.deg
          ≤ wf.coeff * (wg.coeff * 2 ^ (wg.deg * n) + 1) ^ wf.deg :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (wg.len_le x)) _)
        _ ≤ wf.coeff * (wg.coeff + 1) ^ wf.deg * 2 ^ (wf.deg * wg.deg * n) :=
              exp_comp_bound wf.coeff wf.deg wg.coeff wg.deg n
        _ ≤ wf.coeff * (wg.coeff + 1) ^ wf.deg * 2 ^ (D * n) :=
              Nat.mul_le_mul_left _ (hpow_le _ _ (Nat.mul_le_mul_right n (le_max_right _ _)))
    have h1 : 1 ≤ 2 ^ (D * n) := Nat.one_le_pow _ 2 (by decide)
    have hsum : wg.coeff * 2 ^ (wg.deg * n) + wf.coeff * ((g x).length + 1) ^ wf.deg + 1 ≤
        C * 2 ^ (D * n) := by
      have hc : C * 2 ^ (D * n) =
          wg.coeff * 2 ^ (D * n) + wf.coeff * (wg.coeff + 1) ^ wf.deg * 2 ^ (D * n) +
            2 * 2 ^ (D * n) := by
        simp only [C, Nat.add_mul]
      omega
    have hbudget : wg.coeff * 2 ^ (wg.deg * (x.length + 1)) +
        wf.coeff * ((g x).length + 1) ^ wf.deg ≤ C * 2 ^ (D * n) - 1 := by
      have hsum' : wg.coeff * 2 ^ (wg.deg * (x.length + 1)) +
          wf.coeff * ((g x).length + 1) ^ wf.deg + 1 ≤ C * 2 ^ (D * n) := hsum
      omega
    obtain ⟨r₁, hr₁, hm₁⟩ := expWitness_eval_margin wg x
      (margin := wf.coeff * ((g x).length + 1) ^ wf.deg)
      (fuel := C * 2 ^ (D * n) - 1) hbudget
    have hr₁_eq : min r₁ (C * 2 ^ (D * n) - 1) = r₁ := by
      exact Nat.min_eq_left (evalExpr_rem_le hr₁)
    obtain ⟨r₂, hr₂, _⟩ := polyWitness_eval_margin wf (g x) (margin := 0) (fuel := r₁)
      (by omega)
    refine ⟨r₂, ?_⟩
    rw [show C * 2 ^ (D * n) = (C * 2 ^ (D * n) - 1) + 1 by omega]
    simp only [evalExpr, hr₁, hr₁_eq]
    rw [evalExpr_closed1 r₁ wf.prog wf.closed (g x) [x]]
    exact hr₂

private theorem evalExpr_var_of {env : List Word} {i fuel : Nat} {v : Word}
    (hget : env[i]?.getD [] = v) (hfuel : v.length + 1 ≤ fuel) :
    evalExpr fuel env (.var i) = some (v, fuel - 1 - v.length) := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  simp only [evalExpr, hget, show f' + 1 - 1 = f' by omega]
  split_ifs with h
  · rfl
  · omega

private theorem evalExpr_const_of {env : List Word} {w : Word} {fuel : Nat}
    (hfuel : w.length + 1 ≤ fuel) :
    evalExpr fuel env (.const w) = some (w, fuel - 1 - w.length) := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  simp only [evalExpr, show f' + 1 - 1 = f' by omega]
  split_ifs with h
  · rfl
  · omega

private theorem evalLoop_double_base :
    ∀ (xs acc : Word) (env : List Word),
      (∃ r, evalLoop (12 * 2 ^ xs.length * (acc.length + 1) - 5 * acc.length) env xs acc
          (.appendE (.var 1) (.var 1)) =
        some (List.replicate (2 ^ xs.length * acc.length) false, r)) ∨
        (acc ≠ List.replicate acc.length false) := by
  intro xs
  induction xs with
  | nil =>
      intro acc env
      by_cases hacc : acc = List.replicate acc.length false
      · left
        refine ⟨12 * 2 ^ 0 * (acc.length + 1) - 5 * acc.length, ?_⟩
        simp only [evalLoop, List.length_nil, Nat.pow_zero, Nat.one_mul]
        exact congrArg (fun w => some (w, _)) hacc
      · right; exact hacc
  | cons b bs ih =>
      intro acc env
      by_cases hacc : acc = List.replicate acc.length false
      · have hacc2 : acc ++ acc = List.replicate (acc ++ acc).length false := by
          rw [hacc, List.length_append, List.length_replicate, List.replicate_add]
        have hlen2 : (acc ++ acc).length = 2 * acc.length := by
          rw [List.length_append, Nat.two_mul]
        obtain ⟨r_rec, hrec⟩ | hne := ih (acc ++ acc) env
        · let B := 2 ^ bs.length
          have hB : 1 ≤ B := Nat.one_le_pow _ 2 (Nat.succ_pos 1)
          let F_rec := 12 * B * ((acc ++ acc).length + 1) - 5 * (acc ++ acc).length
          let F_step := 4 * acc.length + 7
          let F_tot := 12 * 2 ^ (b :: bs).length * (acc.length + 1) - 5 * acc.length
          have htot_eq : F_tot = 24 * B * acc.length + 24 * B - 5 * acc.length := by
            dsimp only [F_tot, B]
            have h12 : 12 * (2 ^ bs.length * 2) = 24 * 2 ^ bs.length := by
              rw [← Nat.mul_assoc, Nat.mul_right_comm, show 12 * 2 = 24 from rfl]
            rw [List.length_cons, Nat.pow_succ, h12, Nat.mul_add, Nat.mul_one]
          have hrec_eq : F_rec = 24 * B * acc.length + 12 * B - 10 * acc.length := by
            dsimp only [F_rec, B]
            rw [hlen2, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (12 * 2 ^ bs.length) 2,
              ← Nat.mul_assoc 2 12, show 2 * 12 = 24 from rfl, Nat.mul_assoc 24,
              ← Nat.mul_assoc 5 2, show 5 * 2 = 10 from rfl]
          have h24 : 24 * acc.length ≤ 24 * B * acc.length :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 24 hB)
          have hF_split : F_rec + F_step ≤ F_tot := by
            dsimp only [F_step]; clear * - htot_eq hrec_eq h24 hB; omega
          have hFpos : 1 ≤ F_tot := by clear * - htot_eq h24 hB; omega
          let F' := F_tot - 1
          have hF'_gt : 4 * acc.length + 4 < F' := by
            dsimp only [F']; clear * - hF_split hFpos; omega
          have hv1 : evalExpr (F' - 1) ([b] :: acc :: env) (.var 1) =
              some (acc, F' - 2 - acc.length) := by
            have h := evalExpr_var_of (env := [b] :: acc :: env) (i := 1) (v := acc) rfl
              (fuel := F' - 1) (by clear * - hF'_gt; omega)
            rwa [show F' - 1 - 1 - acc.length = F' - 2 - acc.length by clear * -; omega] at h
          have hv2 : evalExpr (min (F' - 2 - acc.length) (F' - 1)) ([b] :: acc :: env) (.var 1) =
              some (acc, F' - 3 - 2 * acc.length) := by
            rw [Nat.min_eq_left (by clear * -; omega)]
            have h := evalExpr_var_of (env := [b] :: acc :: env) (i := 1) (v := acc) rfl
              (fuel := F' - 2 - acc.length) (by clear * - hF'_gt; omega)
            rwa [show F' - 2 - acc.length - 1 - acc.length = F' - 3 - 2 * acc.length by clear * -; omega] at h
          have hlt : acc.length + acc.length < F' - 3 - 2 * acc.length := by clear * - hF'_gt; omega
          have heval_step : evalExpr F' ([b] :: acc :: env) (.appendE (.var 1) (.var 1)) =
              some (acc ++ acc, F' - 4 * acc.length - 4) := by
            rw [show F' = (F' - 1) + 1 by clear * - hF'_gt; omega]
            simp only [evalExpr, hv1, hv2, hlt, ↓reduceIte]
            exact congrArg (fun r => some (acc ++ acc, r)) (by clear * - hF'_gt; omega)
          let r_rem := F' - 4 * acc.length - 4
          have hrem_ge : F_rec ≤ min r_rem F' := by
            dsimp only [r_rem, F_step] at hF_split ⊢; clear * - hF_split hFpos; omega
          have hrec_mono := evalLoop_mono (env := env) (xs := bs) (acc := acc ++ acc)
            (step := .appendE (.var 1) (.var 1)) hrem_ge hrec
          left
          refine ⟨r_rec + (min r_rem F' - F_rec), ?_⟩
          rw [show 12 * 2 ^ (b :: bs).length * (acc.length + 1) - 5 * acc.length = F' + 1 by
            exact (Nat.sub_add_cancel hFpos).symm]
          simp only [evalLoop, heval_step]
          rw [hrec_mono, hlen2, List.length_cons, Nat.pow_succ]
          have hmul : 2 ^ bs.length * (2 * acc.length) = 2 ^ bs.length * 2 * acc.length := by
            rw [Nat.mul_assoc]
          rw [hmul]
        · exact absurd hacc2 hne
      · right; exact hacc

/-- Doubling from `[false]` `|x|` times constructs `List.replicate (2 ^ x.length) false` in
`ExpTimeFn` (`2^{O(|x|)}` steps). -/
theorem expTimeFn_replicatePow2 :
    ExpTimeFn (fun x => List.replicate (2 ^ x.length) false) := by
  refine ⟨⟨.loopBits (.var 0) (.const [false]) (.appendE (.var 1) (.var 1)), by decide,
    25, 1, fun x => ?_⟩⟩
  let F := 25 * 2 ^ (1 * (x.length + 1))
  have hF_pow : F = 50 * 2 ^ x.length := by
    dsimp only [F]; rw [Nat.one_mul, Nat.pow_succ]; clear * -; omega
  have hpos : 1 ≤ 2 ^ x.length := Nat.one_le_pow _ 2 (Nat.succ_pos 1)
  have hx_lt : x.length < 2 ^ x.length := Nat.lt_two_pow_self
  have hxvar : evalExpr (F - 1) [x] (.var 0) = some (x, F - 2 - x.length) := by
    have h := evalExpr_var_of (env := [x]) (i := 0) (v := x) rfl (fuel := F - 1) (by omega)
    rwa [show F - 1 - 1 - x.length = F - 2 - x.length by clear * -; omega] at h
  have hconst : evalExpr (min (F - 2 - x.length) (F - 1)) [x] (.const [false]) =
      some ([false], F - 4 - x.length) := by
    rw [Nat.min_eq_left (by clear * -; omega)]
    have h := evalExpr_const_of (env := [x]) (w := [false]) (fuel := F - 2 - x.length)
      (by simp only [List.length_singleton]; clear * - hF_pow hpos hx_lt; omega)
    rwa [List.length_singleton, show F - 2 - x.length - 1 - 1 = F - 4 - x.length by clear * -; omega] at h
  obtain ⟨r, hr⟩ | hne := evalLoop_double_base x [false] [x]
  · simp only [List.length_singleton, Nat.mul_one] at hr
    have hle : 12 * 2 ^ x.length * 2 - 5 ≤ min (F - 4 - x.length) (F - 1) :=
      le_min (by clear * - hF_pow hpos hx_lt; omega) (by clear * - hF_pow hpos hx_lt; omega)
    have hm := evalLoop_mono (env := [x]) (xs := x) (acc := [false])
      (step := .appendE (.var 1) (.var 1)) hle hr
    refine ⟨r + (min (F - 4 - x.length) (F - 1) - (12 * 2 ^ x.length * 2 - 5)), ?_⟩
    rw [show 25 * 2 ^ (1 * (x.length + 1)) = (F - 1) + 1 by clear * - hF_pow hpos; omega]
    simp only [evalExpr]
    rw [hxvar]
    dsimp only
    rw [hconst]
    exact hm
  · exact absurd rfl hne

/-- Explicit `AVOID` instance token at truth-table slice `k`: pairs the unary slice index `1^k`
with a `2^k`-bit padding block matching `(universalTTGen k (s k)).outputs.length`. -/
def ttAvoidInput (k : Nat) : Word :=
  HeytingRefutationLattice.pairWord (List.replicate k true) (List.replicate (2 ^ k) false)

/-- First projection of `ttAvoidInput k` equals the unary slice token `1^k`. -/
theorem ttAvoidInput_fst (k : Nat) : fstWord (ttAvoidInput k) = List.replicate k true :=
  fstWord_pairWord _ _

/-- Second projection of `ttAvoidInput k` has exact padding length `2^k`. -/
theorem ttAvoidInput_snd_len (k : Nat) : (sndWord (ttAvoidInput k)).length = 2 ^ k := by
  rw [ttAvoidInput, sndWord_pairWord, List.length_replicate]

private theorem polyTimeFn_unarySelf : PolyTimeFn (fun x => List.replicate x.length true) := by
  refine ⟨⟨.loopBits (.var 0) (.const []) (.consBit true (.var 1)), rfl, 10, 2, fun x => ?_⟩⟩
  let F := 10 * (x.length + 1) ^ 2
  have hF : (x.length + 1) + 1 + x.length * (0 + x.length + 4) + 5 ≤ F := by
    have hp : (x.length + 1) ^ 2 = x.length * x.length + 2 * x.length + 1 := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; clear * -; omega
    have hm : x.length * (0 + x.length + 4) = x.length * x.length + 4 * x.length := by
      rw [Nat.zero_add, Nat.mul_add, Nat.mul_comm x.length 4]
    dsimp only [F]; rw [hp, hm]; clear * -; omega
  obtain ⟨r, hr, _⟩ := evalLoop_consBit_true (xs := x) (acc := []) (env := [x]) (margin := 0)
    (fuel := F - 1 - (x.length + 1) - 1) (by simp only [List.length_nil]; omega)
  refine ⟨r, ?_⟩
  rw [show 10 * (x.length + 1) ^ 2 = (F - 1) + 1 by clear * - hF; omega]
  simp only [evalExpr]
  have hxvar : evalExpr (F - 1) [x] (.var 0) = some (x, F - 2 - x.length) := by
    have h' := evalExpr_var_of (env := [x]) (i := 0) (v := x) rfl (fuel := F - 1) (by clear * - hF; omega)
    rwa [show F - 1 - 1 - x.length = F - 2 - x.length by clear * -; omega] at h'
  have hconst : evalExpr (min (F - 2 - x.length) (F - 1)) [x] (.const []) =
      some ([], F - 3 - x.length) := by
    rw [Nat.min_eq_left (by clear * -; omega)]
    have h' := evalExpr_const_of (env := [x]) (w := []) (fuel := F - 2 - x.length)
      (by simp only [List.length_nil]; clear * - hF; omega)
    rwa [List.length_nil, Nat.sub_zero, show F - 2 - x.length - 1 = F - 3 - x.length by clear * -; omega] at h'
  rw [hxvar]; dsimp only; rw [hconst]; dsimp only
  rw [Nat.min_eq_left (by clear * -; omega)]
  rw [List.append_nil, show F - 1 - (x.length + 1) - 1 = F - 3 - x.length by clear * -; omega] at hr
  exact hr

/-- Pairing a `PolyTimeFn` and an `ExpTimeFn` stays in `ExpTimeFn`. -/
theorem expTimeFn_pair_poly_exp {f g : Word → Word} (hf : PolyTimeFn f) (hg : ExpTimeFn g) :
    ExpTimeFn (fun x => HeytingRefutationLattice.pairWord (f x) (g x)) := by
  rcases hf with ⟨wf⟩
  rcases hg with ⟨wg⟩
  let D := max wf.deg wg.deg
  let C := 3 * wf.coeff + 2 * wg.coeff + 3
  refine ⟨⟨.pairE wf.prog wg.prog, ?_, C, D, fun x => ?_⟩⟩
  · simp only [IsClosed, Bool.and_eq_true]; exact ⟨wf.closed, wg.closed⟩
  · let n := x.length + 1
    have hn : 1 ≤ n := Nat.succ_pos _
    have hn_pow : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    have hnd_pow : n ^ wf.deg ≤ 2 ^ (D * n) := by
      calc n ^ wf.deg ≤ (2 ^ n) ^ wf.deg := Nat.pow_le_pow_left hn_pow _
        _ = 2 ^ (wf.deg * n) := by rw [← Nat.pow_mul, Nat.mul_comm]
        _ ≤ 2 ^ (D * n) := Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.mul_le_mul_right n (le_max_left _ _))
    have hgd_pow : 2 ^ (wg.deg * n) ≤ 2 ^ (D * n) :=
      Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.mul_le_mul_right n (le_max_right _ _))
    let Bf := wf.coeff * n ^ wf.deg
    let Bg := wg.coeff * 2 ^ (wg.deg * n)
    have hBf : Bf ≤ wf.coeff * 2 ^ (D * n) := Nat.mul_le_mul_left _ hnd_pow
    have hBg : Bg ≤ wg.coeff * 2 ^ (D * n) := Nat.mul_le_mul_left _ hgd_pow
    have h1 : 1 ≤ 2 ^ (D * n) := Nat.one_le_pow _ 2 (Nat.succ_pos 1)
    have htot : Bf + (Bg + (2 * Bf + Bg + 1)) + 1 ≤ C * 2 ^ (D * n) := by
      have hc : C * 2 ^ (D * n) = (3 * wf.coeff + 2 * wg.coeff + 3) * 2 ^ (D * n) := rfl
      rw [hc]; simp only [Nat.add_mul, Nat.mul_assoc]; clear * - hBf hBg h1; omega
    have hbud1 : wf.coeff * (x.length + 1) ^ wf.deg + (Bg + (2 * Bf + Bg + 1)) ≤
        C * 2 ^ (D * n) - 1 := by
      change Bf + (Bg + (2 * Bf + Bg + 1)) ≤ C * 2 ^ (D * n) - 1
      clear * - htot; omega
    obtain ⟨r₁, hr₁, _, hm₁⟩ := polyWitness_eval_margin wf x
      (margin := Bg + (2 * Bf + Bg + 1)) (fuel := C * 2 ^ (D * n) - 1) hbud1
    obtain ⟨r₂, hr₂, hm₂⟩ := expWitness_eval_margin wg x
      (margin := 2 * Bf + Bg + 1) (fuel := min r₁ (C * 2 ^ (D * n) - 1)) hm₁
    have hfx : (f x).length ≤ Bf := wf.len_le x
    have hgx : (g x).length ≤ Bg := wg.len_le x
    have hlt : 2 * (f x).length + (g x).length < r₂ := by clear * - hfx hgx hm₂; omega
    have hmin1 : min r₁ (C * 2 ^ (D * n) - 1) = r₁ := Nat.min_eq_left (evalExpr_rem_le hr₁)
    rw [hmin1] at hr₂
    refine ⟨r₂ - (2 * (f x).length + (g x).length + 1), ?_⟩
    rw [show C * 2 ^ (D * n) = (C * 2 ^ (D * n) - 1) + 1 by clear * - htot; omega]
    simp only [evalExpr, hr₁, hmin1, hr₂, hlt, ↓reduceIte]

/-- Constructing `ttAvoidInput x.length` takes `ExpTimeFn` (`2^{O(|x|)}`) time. -/
theorem expTimeFn_ttAvoidInput : ExpTimeFn (fun x => ttAvoidInput x.length) :=
  expTimeFn_pair_poly_exp polyTimeFn_unarySelf expTimeFn_replicatePow2

/-- Helper turning an `ExpWitness T` into a `PolyTimeFn` evaluator on `ttAvoidInput k`. -/
theorem expWitness_to_polyTimeFn_on_ttAvoidInput {T : Word → Word} (wT : ExpWitness T) :
    ∃ f : Word → Word, PolyTimeFn f ∧ ∀ k : Nat, f (ttAvoidInput k) = T (List.replicate k true) := by
  let coeffC := wT.coeff * 2 ^ wT.deg + 1
  let f : Word → Word := fun u =>
    match decodeExpr (encodeExpr wT.prog) with
    | none => []
    | some prog =>
        match evalExpr (List.replicate (coeffC * ((sndWord u).length + 1) ^ wT.deg) true).length
            [fstWord u] prog with
        | none => []
        | some (out, _) => out
  have hbud : PolyTimeFn (fun u =>
      List.replicate (coeffC * ((sndWord u).length + 1) ^ wT.deg) true) := by
    have h := polyTimeFn_polyBudget_of (polyTimeFn_const (List.replicate (coeffC - 1) true))
      polyTimeFn_snd wT.deg
    refine h.of_eq fun u => ?_
    simp only [List.length_replicate, show (coeffC - 1) + 1 = coeffC by dsimp only [coeffC]; omega]
  have hf_poly : PolyTimeFn f :=
    polyTimeFn_callBounded (polyTimeFn_const (encodeExpr wT.prog)) polyTimeFn_fst hbud
  refine ⟨f, hf_poly, fun k => ?_⟩
  dsimp only [f]
  rw [decodeExpr_encodeExpr]
  dsimp only
  rw [List.length_replicate, ttAvoidInput_fst, ttAvoidInput_snd_len]
  have hpow_ge : wT.coeff * 2 ^ (wT.deg * (k + 1)) ≤ coeffC * (2 ^ k + 1) ^ wT.deg := by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ (wT.deg * k)), ← Nat.mul_assoc,
      Nat.mul_comm wT.deg k, Nat.pow_mul]
    exact Nat.mul_le_mul (by dsimp only [coeffC]; omega) (Nat.pow_le_pow_left (Nat.le_succ _) wT.deg)
  obtain ⟨r, hr⟩ := wT.spec (List.replicate k true)
  rw [List.length_replicate] at hr
  rw [evalExpr_mono hpow_ge hr]

/-- **Bidirectional Korten `AVOID` ↔ Explicit Hard Truth-Table Equivalence.**
For any circuit-size schedule `s : Nat → Nat` with `1 ≤ s k`:
- Solving `AVOID(universalTTGen k (s k))` uniformly in `FP` (`PolyTimeFn` on `ttAvoidInput k`)
  is **equivalent** to constructing an explicit `E`-computable (`ExpTimeFn`) truth-table family
  `T(1^k)` of length `2^k` escaping pure `OracleCircuit`s of at most `s k` gates. -/
theorem avoid_in_fp_iff_explicit_hard_truth_table (s : Nat → Nat)
    (hs : ∀ k : Nat, 1 ≤ s k) :
    (∃ f : Word → Word, PolyTimeFn f ∧
      ∀ k : Nat, IsAvoidSolution (universalTTGen k (s k)) (f (ttAvoidInput k))) ↔
    (∃ T : Word → Word, ExpTimeFn T ∧
      ∀ k : Nat, (T (List.replicate k true)).length = 2 ^ k ∧
        ¬ ∃ C : OracleCircuit.Circuit,
          IsPureCircuit C ∧ C.WellFormed ∧ C.varCount = k ∧ C.gates.length ≤ s k ∧
            circuitTable k C = T (List.replicate k true)) := by
  constructor
  · rintro ⟨f, hf, hsol⟩
    refine ⟨fun x => f (ttAvoidInput x.length), polyTimeFn_comp_expTimeFn hf expTimeFn_ttAvoidInput,
      fun k => ?_⟩
    dsimp only
    rw [List.length_replicate]
    exact (universalTTGen_avoid_iff_hard_truth_table k (s k) (hs k) _).mp (hsol k)
  · rintro ⟨T, ⟨wT⟩, hhard⟩
    obtain ⟨f, hf, hfeq⟩ := expWitness_to_polyTimeFn_on_ttAvoidInput wT
    refine ⟨f, hf, fun k => ?_⟩
    rw [hfeq k]
    exact (universalTTGen_avoid_iff_hard_truth_table k (s k) (hs k) _).mpr (hhard k)

/-- **Bidirectional Korten Equivalence on `B2Circuit` Truth-Table Generators.**
Solving `AVOID(b2TruthTableGen k (G k))` in `FP` on `ttAvoidInput k` for `2 ≤ k` is equivalent to
constructing an `E`-explicit truth table escaping `HasB2Size k (G k)` for `2 ≤ k`. -/
theorem avoid_in_fp_iff_explicit_hard_truth_table_b2 (G : Nat → Nat)
    (hG : ∀ k : Nat, 2 ≤ k → G k ≤ 2 ^ k / (8 * k)) :
    (∃ f : Word → Word, PolyTimeFn f ∧
      ∀ k : Nat, 2 ≤ k → NearMaxCircuitAndLinearBounds.SolvesAvoid
        (fun _ => f (ttAvoidInput k)) (b2TruthTableGen k (G k)) (2 ^ k - 1) (2 ^ k)) ↔
    (∃ T : Word → Word, ExpTimeFn T ∧
      ∀ k : Nat, 2 ≤ k → (T (List.replicate k true)).length = 2 ^ k ∧
        ¬NearMaxCircuitAndLinearBounds.HasB2Size
          (ConstructiveKarpLipton.evalTable k (T (List.replicate k true))) k (G k)) := by
  constructor
  · rintro ⟨f, hf, hsol⟩
    refine ⟨fun x => f (ttAvoidInput x.length), polyTimeFn_comp_expTimeFn hf expTimeFn_ttAvoidInput,
      fun k hk => ?_⟩
    dsimp only
    rw [List.length_replicate]
    obtain ⟨hlen, havoid⟩ := hsol k hk
    exact ⟨hlen, (b2TruthTableGen_avoid_iff_not_hasB2Size hk (hG k hk) hlen).mp havoid⟩
  · rintro ⟨T, ⟨wT⟩, hhard⟩
    obtain ⟨f, hf, hfeq⟩ := expWitness_to_polyTimeFn_on_ttAvoidInput wT
    refine ⟨f, hf, fun k hk => ?_⟩
    obtain ⟨hlen, hnot⟩ := hhard k hk
    have havoid := (b2TruthTableGen_avoid_iff_not_hasB2Size hk (hG k hk) hlen).mpr hnot
    rw [hfeq k]; exact ⟨hlen, havoid⟩

/-- **Bidirectional Korten Equivalence on Well-Formed `OracleCircuit` Truth-Table Generators.**
Solving `AVOID(checkedOracleTTGen k)` in `FP` on `ttAvoidInput k` is equivalent to constructing
an `E`-explicit truth table escaping `HasCircuitOfBitSize k (S k)`. -/
theorem avoid_in_fp_iff_explicit_hard_truth_table_oracle (S : Nat → Nat)
    (hS : ∀ k : Nat, k + 7 ≤ S k) :
    (∃ f : Word → Word, PolyTimeFn f ∧
      ∀ k : Nat, NearMaxCircuitAndLinearBounds.SolvesAvoid
        (fun _ => f (ttAvoidInput k)) (checkedOracleTTGen k) (S k + 1) (2 ^ k)) ↔
    (∃ T : Word → Word, ExpTimeFn T ∧
      ∀ k : Nat, (T (List.replicate k true)).length = 2 ^ k ∧
        ¬ConstructiveKarpLipton.HasCircuitOfBitSize
          (ConstructiveKarpLipton.evalTable k (T (List.replicate k true))) k (S k)) := by
  constructor
  · rintro ⟨f, hf, hsol⟩
    refine ⟨fun x => f (ttAvoidInput x.length), polyTimeFn_comp_expTimeFn hf expTimeFn_ttAvoidInput,
      fun k => ?_⟩
    dsimp only
    rw [List.length_replicate]
    obtain ⟨hlen, havoid⟩ := hsol k
    exact ⟨hlen, (checkedOracleTTGen_avoid_iff_not_hasCircuitOfBitSize (hS k) hlen).mp havoid⟩
  · rintro ⟨T, ⟨wT⟩, hhard⟩
    obtain ⟨f, hf, hfeq⟩ := expWitness_to_polyTimeFn_on_ttAvoidInput wT
    refine ⟨f, hf, fun k => ?_⟩
    obtain ⟨hlen, hnot⟩ := hhard k
    have havoid := (checkedOracleTTGen_avoid_iff_not_hasCircuitOfBitSize (hS k) hlen).mpr hnot
    rw [hfeq k]; exact ⟨hlen, havoid⟩

/-- Every `InBM_ExpTime` (`BinaryMachine` `2^{O(n)}`) predicate is single-exponential-time
computable (`ExpTimeFn (fun x => [L x])`) in the `WordExpr` model. -/
theorem inBM_ExpTime_implies_expTimeFn_bit {L : Word → Bool}
    (hL : NearMaxCircuitAndLinearBounds.InBM_ExpTime L) :
    ExpTimeFn (fun x => [L x]) := by
  rcases hL with ⟨p, c, k, hp⟩
  have hpolyBud : PolyTimeFn (fun w => List.replicate ((c + 1) * (w.length + 1) ^ k) true) := by
    have h := polyTimeFn_polyBudget_of (polyTimeFn_const (List.replicate c true)) polyTimeFn_id k
    refine h.of_eq fun w => ?_
    simp only [List.length_replicate]
  have hexpBud : ExpTimeFn (fun x => List.replicate ((c + 1) * (2 ^ x.length + 1) ^ k) true) :=
    (polyTimeFn_comp_expTimeFn hpolyBud expTimeFn_replicatePow2).of_eq fun x => by
      rw [List.length_replicate]
  rcases hexpBud with ⟨wBud⟩
  let pw := PNP.WindowCollapseAndMetaComplexity.natToBits (Encodable.encode p)
  let D := max wBud.deg (max k 1)
  let C := wBud.coeff + c + 2 * pw.length + 14
  let prog : WordExpr := .simBinary (.const pw) (.var 0) wBud.prog
  have hclosed : IsClosed 1 prog = true := by
    simp only [prog, IsClosed, Bool.and_eq_true]
    exact ⟨⟨trivial, rfl⟩, wBud.closed⟩
  refine ⟨⟨prog, hclosed, C, D, fun x => ?_⟩⟩
  let n := x.length + 1
  let F := C * 2 ^ (D * n)
  have h1D : 1 ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
  have hkD : k ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
  have hwD : wBud.deg ≤ D := le_max_left _ _
  have h2_ge_1 : 1 ≤ 2 ^ (D * n) := Nat.one_le_pow _ 2 (Nat.succ_pos 1)
  have hn_pow : n ≤ 2 ^ (D * n) :=
    Nat.le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.le_mul_of_pos_left n h1D))
  have hpow_bud : wBud.coeff * 2 ^ (wBud.deg * n) ≤ wBud.coeff * 2 ^ (D * n) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.mul_le_mul_right n hwD))
  let blen := (c + 1) * (2 ^ x.length + 1) ^ k
  have hb_len : blen ≤ (c + 1) * 2 ^ (D * n) := by
    dsimp only [blen]
    have h2x : 1 ≤ 2 ^ x.length := Nat.one_le_pow _ 2 (Nat.succ_pos 1)
    have h2x1 : 2 ^ x.length + 1 ≤ 2 ^ (x.length + 1) := by rw [Nat.pow_succ]; clear * - h2x; omega
    calc (c + 1) * (2 ^ x.length + 1) ^ k
        ≤ (c + 1) * (2 ^ (x.length + 1)) ^ k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2x1 k)
      _ = (c + 1) * 2 ^ (k * n) := by rw [← Nat.pow_mul, Nat.mul_comm n k]
      _ ≤ (c + 1) * 2 ^ (D * n) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.mul_le_mul_right n hkD))
  have hx_bound : x.length ≤ 2 ^ (D * n) := le_trans (Nat.le_succ _) hn_pow
  have hpw_bound : pw.length ≤ pw.length * 2 ^ (D * n) := Nat.le_mul_of_pos_right _ h2_ge_1
  have hb_len' : blen ≤ c * 2 ^ (D * n) + 2 ^ (D * n) := by
    rwa [Nat.add_mul, Nat.one_mul] at hb_len
  have hF_split : pw.length + x.length + wBud.coeff * 2 ^ (wBud.deg * (x.length + 1)) +
      blen + pw.length + x.length + 10 ≤ F := by
    have hC : F = wBud.coeff * 2 ^ (D * n) + c * 2 ^ (D * n) + 2 * (pw.length * 2 ^ (D * n)) +
        14 * 2 ^ (D * n) := by
      dsimp only [F, C]; simp only [Nat.add_mul, Nat.mul_assoc]
    have hpow_bud' : wBud.coeff * 2 ^ (wBud.deg * (x.length + 1)) ≤ wBud.coeff * 2 ^ (D * n) := hpow_bud
    clear * - hC hpow_bud' hb_len' hx_bound hpw_bound h2_ge_1; omega
  have hpw_ev : evalExpr (F - 1) [x] (.const pw) = some (pw, F - 2 - pw.length) := by
    have h := evalExpr_const_of (env := [x]) (w := pw) (fuel := F - 1) (by clear * - hF_split; omega)
    rwa [show F - 1 - 1 - pw.length = F - 2 - pw.length by clear * -; omega] at h
  have hx_ev : evalExpr (min (F - 2 - pw.length) (F - 1)) [x] (.var 0) =
      some (x, F - 3 - pw.length - x.length) := by
    rw [Nat.min_eq_left (by clear * -; omega)]
    have h := evalExpr_var_of (env := [x]) (i := 0) (v := x) rfl
      (fuel := F - 2 - pw.length) (by clear * - hF_split; omega)
    rwa [show F - 2 - pw.length - 1 - x.length = F - 3 - pw.length - x.length by clear * -; omega] at h
  have hbud_fuel : wBud.coeff * 2 ^ (wBud.deg * (x.length + 1)) + (blen + pw.length + x.length + 1) ≤
      min (F - 3 - pw.length - x.length) (F - 1) := by
    clear * - hF_split; omega
  obtain ⟨r₃, hr₃, hm₃⟩ := expWitness_eval_margin wBud x
    (margin := blen + pw.length + x.length + 1)
    (fuel := min (F - 3 - pw.length - x.length) (F - 1)) hbud_fuel
  have hbm_ge : c * 2 ^ (k * x.length) ≤ blen := by
    dsimp only [blen]
    have hpow : 2 ^ (k * x.length) ≤ (2 ^ x.length + 1) ^ k := by
      rw [Nat.mul_comm, Nat.pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_succ _) k
    calc c * 2 ^ (k * x.length) ≤ (c + 1) * 2 ^ (k * x.length) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ (c + 1) * (2 ^ x.length + 1) ^ k := Nat.mul_le_mul_left _ hpow
  have hbm_ev : BinaryMachine.evaluate p x blen = some (L x) := by
    obtain ⟨t, ht, final, hex, ho⟩ := (BinaryMachine.evaluate_spec p x (c * 2 ^ (k * x.length)) (L x)).mp (hp x)
    exact (BinaryMachine.evaluate_spec p x blen (L x)).mpr ⟨t, le_trans ht hbm_ge, final, hex, ho⟩
  have hlt : (List.replicate ((c + 1) * (2 ^ x.length + 1) ^ k) true).length + pw.length + x.length < r₃ := by
    rw [List.length_replicate]; exact Nat.lt_of_succ_le hm₃
  refine ⟨r₃ - ((List.replicate ((c + 1) * (2 ^ x.length + 1) ^ k) true).length + pw.length + x.length + 1), ?_⟩
  change evalExpr F [x] (.simBinary (.const pw) (.var 0) wBud.prog) = _
  rw [show F = (F - 1) + 1 by omega]
  simp only [evalExpr]
  rw [hpw_ev]
  dsimp only
  rw [hx_ev]
  dsimp only
  rw [hr₃]
  dsimp only
  split_ifs
  simp only [pw, bitsToNat_natToBits, BinaryMachine.decodeProgram_encode, List.length_replicate]
  change some (match BinaryMachine.evaluate p x blen with | none => [] | some outb => [outb], _) = _
  rw [hbm_ev]

/-! #### Relativized `WordExpr` (`FP^O ↔ E^O` and `FP^{NP} ↔ E^{NP}`) -/

/-- Relativized expression AST extending `WordExpr` (`lift`) with unit-cost oracle queries
(`oracleQ`) and bounded self-interpretation (`callBounded`). -/
inductive OracleWordExpr : Type
  | lift (e : WordExpr)
  | oracleQ (e : OracleWordExpr)
  | letE (v body : OracleWordExpr)
  | callBounded (code arg budget : OracleWordExpr)
  deriving DecidableEq

/-- Prefix-free binary encoding of `OracleWordExpr`. -/
def encodeOracleExpr : OracleWordExpr → Word
  | .lift e => [false, false] ++ encodeExpr e
  | .oracleQ e => [false, true] ++ encodeOracleExpr e
  | .letE v body => [true, false] ++ encodeOracleExpr v ++ encodeOracleExpr body
  | .callBounded c a b => [true, true] ++ encodeOracleExpr c ++ encodeOracleExpr a ++ encodeOracleExpr b

private theorem encodeOracleExpr_length_ge_two (e : OracleWordExpr) :
    2 ≤ (encodeOracleExpr e).length := by
  cases e <;> simp [encodeOracleExpr]

/-- Fuel-bounded parser inverting `encodeOracleExpr`. -/
def decodeOracleExprAux : Nat → Word → Option (OracleWordExpr × Word)
  | 0, _ => none
  | fuel + 1, false :: false :: rest =>
      (decodeExprAux (fuel + 1) rest).map fun p => (.lift p.1, p.2)
  | fuel + 1, false :: true :: rest =>
      (decodeOracleExprAux fuel rest).map fun p => (.oracleQ p.1, p.2)
  | fuel + 1, true :: false :: rest =>
      match decodeOracleExprAux fuel rest with
      | none => none
      | some (v, r₁) =>
          match decodeOracleExprAux fuel r₁ with
          | none => none
          | some (b, r₂) => some (.letE v b, r₂)
  | fuel + 1, true :: true :: rest =>
      match decodeOracleExprAux fuel rest with
      | none => none
      | some (c, r₁) =>
          match decodeOracleExprAux fuel r₁ with
          | none => none
          | some (a, r₂) =>
              match decodeOracleExprAux fuel r₂ with
              | none => none
              | some (b, r₃) => some (.callBounded c a b, r₃)
  | _ + 1, _ => none

/-- Decode a binary word into an `OracleWordExpr`, requiring exact consumption of all bits. -/
def decodeOracleExpr (w : Word) : Option OracleWordExpr :=
  match decodeOracleExprAux w.length w with
  | some (e, []) => some e
  | _ => none

private theorem decodeOracleExprAux_encodeOracleExpr :
    ∀ (e : OracleWordExpr) (fuel : Nat) (rest : Word),
      (encodeOracleExpr e).length ≤ fuel →
      decodeOracleExprAux fuel (encodeOracleExpr e ++ rest) = some (e, rest) := by
  intro e
  induction e with
  | lift we =>
      intro fuel rest hf
      cases fuel with
      | zero => exact absurd hf (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos 1) (encodeOracleExpr_length_ge_two (.lift we))))
      | succ fuel =>
          simp only [encodeOracleExpr, List.cons_append, List.nil_append, decodeOracleExprAux, List.length_cons] at hf ⊢
          rw [decodeExprAux_encodeExpr we rest (by clear * - hf; omega)]; rfl
  | oracleQ e ih =>
      intro fuel rest hf
      cases fuel with
      | zero => exact absurd hf (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos 1) (encodeOracleExpr_length_ge_two (.oracleQ e))))
      | succ fuel =>
          simp only [encodeOracleExpr, List.cons_append, List.nil_append, decodeOracleExprAux, List.length_cons] at hf ⊢
          rw [ih fuel rest (by clear * - hf; omega)]; rfl
  | letE v b ihv ihb =>
      intro fuel rest hf
      cases fuel with
      | zero => exact absurd hf (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos 1) (encodeOracleExpr_length_ge_two (.letE v b))))
      | succ fuel =>
          simp only [encodeOracleExpr, List.cons_append, List.nil_append, decodeOracleExprAux,
            List.length_cons, List.length_append, List.append_assoc] at hf ⊢
          rw [ihv fuel (encodeOracleExpr b ++ rest) (by clear * - hf; omega)]
          dsimp only; rw [ihb fuel rest (by clear * - hf; omega)]
  | callBounded c a b ihc iha ihb =>
      intro fuel rest hf
      cases fuel with
      | zero => exact absurd hf (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos 1) (encodeOracleExpr_length_ge_two (.callBounded c a b))))
      | succ fuel =>
          simp only [encodeOracleExpr, List.cons_append, List.nil_append, decodeOracleExprAux,
            List.length_cons, List.length_append, List.append_assoc] at hf ⊢
          rw [ihc fuel (encodeOracleExpr a ++ (encodeOracleExpr b ++ rest)) (by clear * - hf; omega)]
          dsimp only; rw [iha fuel (encodeOracleExpr b ++ rest) (by clear * - hf; omega)]
          dsimp only; rw [ihb fuel rest (by clear * - hf; omega)]

/-- Roundtrip decoding lemma for `encodeOracleExpr`. -/
@[simp] theorem decodeOracleExpr_encodeOracleExpr (e : OracleWordExpr) :
    decodeOracleExpr (encodeOracleExpr e) = some e := by
  unfold decodeOracleExpr
  have h := decodeOracleExprAux_encodeOracleExpr e (encodeOracleExpr e).length [] (Nat.le_refl _)
  rw [List.append_nil] at h
  rw [h]

/-- Closedness under `n` bound environment variables for `OracleWordExpr`. -/
def isOracleClosed (n : Nat) : OracleWordExpr → Bool
  | .lift e => IsClosed n e
  | .oracleQ e => isOracleClosed n e
  | .letE v b => isOracleClosed n v && isOracleClosed (n + 1) b
  | .callBounded c a b => isOracleClosed n c && isOracleClosed n a && isOracleClosed n b

/-- Relativized fuel-bounded evaluator for `OracleWordExpr` given oracle `O : Word → Bool`. -/
def evalOracleExpr (O : Word → Bool) (fuel : Nat) (env : List Word) (e : OracleWordExpr) :
    Option (Word × Nat) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      match e with
      | .lift we =>
          match evalExpr fuel' env we with
          | none => none
          | some (v, r) => some (v, min r fuel')
      | .oracleQ oe =>
          match evalOracleExpr O fuel' env oe with
          | none => none
          | some (q, r) =>
              if q.length < min r fuel' then
                some ([O q], min r fuel' - (q.length + 1))
              else none
      | .letE v body =>
          match evalOracleExpr O fuel' env v with
          | none => none
          | some (vv, r₁) => evalOracleExpr O (min r₁ fuel') (vv :: env) body
      | .callBounded codeE argE budgetE =>
          match evalOracleExpr O fuel' env codeE with
          | none => none
          | some (code, r₁) =>
              match evalOracleExpr O (min r₁ fuel') env argE with
              | none => none
              | some (arg, r₂) =>
                  match evalOracleExpr O (min r₂ fuel') env budgetE with
                  | none => none
                  | some (bud, r₃) =>
                      let b := bud.length
                      if hlt_bud : b + code.length < min r₃ fuel' then
                        let res :=
                          match decodeOracleExpr code with
                          | none => []
                          | some prog =>
                              match evalOracleExpr O b [arg] prog with
                              | none => []
                              | some (out, _) => out
                        some (res, min r₃ fuel' - (b + code.length + 1))
                      else none
  termination_by (fuel, e)
  decreasing_by
    all_goals
      simp only [Prod.lex_def]
      first
      | exact Or.inl (Nat.lt_succ_self _)
      | exact Or.inl (Nat.lt_succ_of_le (Nat.min_le_right _ _))
      | exact Or.inl (Nat.lt_succ_of_le (by
          have hmin : min r₃ fuel' ≤ fuel' := Nat.min_le_right _ _
          dsimp only [b] at hlt_bud
          omega))

/-- Remaining fuel returned by `evalOracleExpr` never exceeds the initial fuel budget. -/
theorem evalOracleExpr_rem_le {O : Word → Bool} :
    ∀ {fuel : Nat} {env : List Word} {e : OracleWordExpr} {v : Word} {r : Nat},
      evalOracleExpr O fuel env e = some (v, r) → r ≤ fuel := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      intro env e v r h
      cases fuel with
      | zero => simp only [evalOracleExpr, reduceCtorEq] at h
      | succ fuel' =>
          cases e with
          | lift we =>
              simp only [evalOracleExpr] at h
              cases he : evalExpr fuel' env we with
              | none => rw [he] at h; cases h
              | some p =>
                  simp only [he, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨_, rfl⟩
                  exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_succ _)
          | oracleQ oe =>
              simp only [evalOracleExpr] at h
              cases he : evalOracleExpr O fuel' env oe with
              | none => rw [he] at h; cases h
              | some p =>
                  rw [he] at h; dsimp only at h
                  split_ifs at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨_, rfl⟩
                  exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_succ _))
          | letE vE body =>
              simp only [evalOracleExpr] at h
              cases he : evalOracleExpr O fuel' env vE with
              | none => rw [he] at h; cases h
              | some p =>
                  rw [he] at h; dsimp only at h
                  exact Nat.le_trans (ih (min p.2 fuel')
                    (Nat.lt_succ_of_le (Nat.min_le_right _ _)) h)
                    (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_succ _))
          | callBounded cE aE bE =>
              simp only [evalOracleExpr] at h
              cases hc : evalOracleExpr O fuel' env cE with
              | none => rw [hc] at h; cases h
              | some pc =>
                  rw [hc] at h; dsimp only at h
                  cases ha : evalOracleExpr O (min pc.2 fuel') env aE with
                  | none => rw [ha] at h; cases h
                  | some pa =>
                      rw [ha] at h; dsimp only at h
                      cases hb : evalOracleExpr O (min pa.2 fuel') env bE with
                      | none => rw [hb] at h; cases h
                      | some pb =>
                          rw [hb] at h; dsimp only at h
                          split_ifs at h
                          simp only [Option.some.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨_, rfl⟩
                          exact Nat.le_trans (Nat.sub_le _ _)
                            (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_succ _))

/-- Step-budget monotonicity for `evalOracleExpr`: extra fuel shifts remaining fuel identically. -/
theorem evalOracleExpr_mono {O : Word → Bool} :
    ∀ {f₁ f₂ : Nat} {env : List Word} {e : OracleWordExpr} {v : Word} {r : Nat},
      f₁ ≤ f₂ → evalOracleExpr O f₁ env e = some (v, r) →
      evalOracleExpr O f₂ env e = some (v, r + (f₂ - f₁)) := by
  intro f₁
  induction f₁ using Nat.strong_induction_on with
  | h f₁ ih =>
      intro f₂ env e v r hle h
      cases f₁ with
      | zero => simp only [evalOracleExpr, reduceCtorEq] at h
      | succ f₁' =>
          obtain ⟨f₂', rfl⟩ : ∃ f₂', f₂ = f₂' + 1 := ⟨f₂ - 1, by clear * - hle; omega⟩
          have hle' : f₁' ≤ f₂' := Nat.le_of_succ_le_succ hle
          have hsub : f₂' + 1 - (f₁' + 1) = f₂' - f₁' := Nat.succ_sub_succ_eq_sub f₂' f₁'
          have hstep : ∀ {r a b : Nat}, r ≤ a → a ≤ b →
              min r a ≤ min (r + (b - a)) b ∧ min (r + (b - a)) b - min r a = b - a :=
            fun hr hab => ⟨by clear * - hr hab; omega, by clear * - hr hab; omega⟩
          cases e with
          | lift we =>
              simp only [evalOracleExpr] at h ⊢
              cases he : evalExpr f₁' env we with
              | none => rw [he] at h; cases h
              | some p =>
                  simp only [he, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have hm := evalExpr_mono hle' he
                  have hrle : p.2 ≤ f₁' := evalExpr_rem_le he
                  rw [hm]; simp only [Option.some.injEq, Prod.mk.injEq, true_and]
                  clear * - hrle hle'; omega
          | oracleQ oe =>
              simp only [evalOracleExpr] at h ⊢
              cases he : evalOracleExpr O f₁' env oe with
              | none => rw [he] at h; cases h
              | some p =>
                  simp only [he] at h
                  split_ifs at h with hlt
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have hrle := evalOracleExpr_rem_le he
                  rw [ih f₁' (Nat.lt_succ_self f₁') hle' he]; dsimp only
                  split_ifs with hlt2
                  · exact congrArg (fun r => some ([O p.1], r)) (by clear * - hlt hrle hle'; omega)
                  · clear * - hlt hlt2 hrle hle'; omega
          | letE vE body =>
              simp only [evalOracleExpr] at h ⊢
              cases he : evalOracleExpr O f₁' env vE with
              | none => rw [he] at h; cases h
              | some p =>
                  simp only [he] at h
                  have hrle := evalOracleExpr_rem_le he
                  rw [ih f₁' (Nat.lt_succ_self f₁') hle' he]; dsimp only
                  obtain ⟨hmin_le, hmin_eq⟩ := hstep hrle hle'
                  have hb := ih (min p.2 f₁') (Nat.lt_succ_of_le (Nat.min_le_right _ _)) hmin_le h
                  rw [hmin_eq] at hb; rwa [hsub]
          | callBounded cE aE bE =>
              simp only [evalOracleExpr] at h ⊢
              cases hc : evalOracleExpr O f₁' env cE with
              | none => rw [hc] at h; cases h
              | some pc =>
                  simp only [hc] at h
                  have hcm := ih f₁' (Nat.lt_succ_self f₁') hle' hc
                  have hcr := evalOracleExpr_rem_le hc
                  cases ha : evalOracleExpr O (min pc.2 f₁') env aE with
                  | none => rw [ha] at h; cases h
                  | some pa =>
                      simp only [ha] at h
                      obtain ⟨hmin1, hmin1_eq⟩ := hstep hcr hle'
                      have ham := ih (min pc.2 f₁') (Nat.lt_succ_of_le (Nat.min_le_right _ _)) hmin1 ha
                      have har := evalOracleExpr_rem_le ha
                      rw [hmin1_eq] at ham
                      cases hb : evalOracleExpr O (min pa.2 f₁') env bE with
                      | none => rw [hb] at h; cases h
                      | some pb =>
                          simp only [hb] at h
                          obtain ⟨hmin2, hmin2_eq⟩ := hstep (Nat.le_trans (evalOracleExpr_rem_le ha) (Nat.min_le_right _ _)) hle'
                          have hbm := ih (min pa.2 f₁') (Nat.lt_succ_of_le (Nat.min_le_right _ _)) hmin2 hb
                          have hbr := evalOracleExpr_rem_le hb
                          rw [hmin2_eq] at hbm
                          split_ifs at h with hlt
                          simp only [Option.some.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl⟩
                          rw [hcm]; dsimp only; rw [ham]; dsimp only; rw [hbm]; dsimp only
                          split_ifs with hlt2
                          · exact congrArg (fun r => some (_, r)) (by clear * - hlt hbr har hcr hle'; omega)
                          · clear * - hlt hlt2 hbr har hcr hle'; omega

/-- Output bit-length bound for `evalOracleExpr`: output length is at most consumed fuel `fuel - r`. -/
theorem evalOracleExpr_length_le {O : Word → Bool} :
    ∀ {fuel : Nat} {env : List Word} {e : OracleWordExpr} {v : Word} {r : Nat},
      evalOracleExpr O fuel env e = some (v, r) → v.length ≤ fuel - r := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      intro env e v r h
      cases fuel with
      | zero => simp only [evalOracleExpr, reduceCtorEq] at h
      | succ fuel' =>
          cases e with
          | lift we =>
              simp only [evalOracleExpr] at h
              cases he : evalExpr fuel' env we with
              | none => rw [he] at h; cases h
              | some p =>
                  simp only [he, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have hl := evalExpr_length_le he
                  clear * - hl; omega
          | oracleQ oe =>
              simp only [evalOracleExpr] at h
              cases he : evalOracleExpr O fuel' env oe with
              | none => rw [he] at h; cases h
              | some p =>
                  rw [he] at h; dsimp only at h
                  split_ifs at h with hlt
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  simp only [List.length_singleton]; clear * - hlt; omega
          | letE vE body =>
              simp only [evalOracleExpr] at h
              cases he : evalOracleExpr O fuel' env vE with
              | none => rw [he] at h; cases h
              | some p =>
                  rw [he] at h; dsimp only at h
                  have hl := ih (min p.2 fuel') (Nat.lt_succ_of_le (Nat.min_le_right _ _)) h
                  clear * - hl; omega
          | callBounded cE aE bE =>
              simp only [evalOracleExpr] at h
              cases hc : evalOracleExpr O fuel' env cE with
              | none => rw [hc] at h; cases h
              | some pc =>
                  rw [hc] at h; dsimp only at h
                  cases ha : evalOracleExpr O (min pc.2 fuel') env aE with
                  | none => rw [ha] at h; cases h
                  | some pa =>
                      rw [ha] at h; dsimp only at h
                      cases hb : evalOracleExpr O (min pa.2 fuel') env bE with
                      | none => rw [hb] at h; cases h
                      | some pb =>
                          rw [hb] at h; dsimp only at h
                          split_ifs at h with hlt
                          simp only [Option.some.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl⟩
                          suffices hs : (match decodeOracleExpr pc.1 with
                              | none => ([] : Word)
                              | some prog =>
                                  match evalOracleExpr O pb.1.length [pa.1] prog with
                                  | none => []
                                  | some (out, _) => out).length ≤ pb.1.length by
                            have hmin_le : min pb.2 fuel' ≤ fuel' := Nat.min_le_right _ _
                            exact Nat.le_trans hs (by clear * - hmin_le hlt; omega)
                          cases hdec : decodeOracleExpr pc.1 with
                          | none => simp only [List.length_nil]; exact Nat.zero_le _
                          | some prog =>
                              dsimp only
                              cases hrun : evalOracleExpr O pb.1.length [pa.1] prog with
                              | none => simp only [List.length_nil]; exact Nat.zero_le _
                              | some po =>
                                  dsimp only
                                  have hlt_sub : pb.1.length < fuel' + 1 :=
                                    Nat.lt_succ_of_le (by clear * - hlt; omega)
                                  exact Nat.le_trans (ih pb.1.length hlt_sub hrun) (Nat.sub_le _ _)

private theorem isOracleClosed_mono {e : OracleWordExpr} :
    ∀ {m n : Nat}, m ≤ n → isOracleClosed m e = true → isOracleClosed n e = true := by
  induction e with
  | lift we => exact fun h hcl => isClosed_mono h hcl
  | oracleQ oe ih => exact fun h hcl => ih h hcl
  | letE v b ihv ihb =>
      intro m n h hcl
      simp only [isOracleClosed, Bool.and_eq_true] at hcl ⊢
      exact ⟨ihv h hcl.1, ihb (Nat.succ_le_succ h) hcl.2⟩
  | callBounded c a b ihc iha ihb =>
      intro m n h hcl
      simp only [isOracleClosed, Bool.and_eq_true] at hcl ⊢
      exact ⟨⟨ihc h hcl.1.1, iha h hcl.1.2⟩, ihb h hcl.2⟩

/-- Closed `OracleWordExpr` programs are invariant under extending the evaluation environment. -/
theorem evalOracleExpr_closed {O : Word → Bool} :
    ∀ {n : Nat} {e : OracleWordExpr},
      isOracleClosed n e = true →
      ∀ (fuel : Nat) (env ext : List Word), env.length = n →
        evalOracleExpr O fuel (env ++ ext) e = evalOracleExpr O fuel env e := by
  intro n e
  induction e generalizing n with
  | lift we =>
      intro hcl fuel env ext hlen
      simp only [isOracleClosed] at hcl
      cases fuel with
      | zero => simp only [evalOracleExpr]
      | succ fuel' =>
          simp only [evalOracleExpr]
          rw [evalExpr_take_congr fuel' n (env ++ ext) env we hcl
            (by rw [List.take_left' hlen, List.take_of_length_le (Nat.le_of_eq hlen)])]
  | oracleQ oe ih =>
      intro hcl fuel env ext hlen
      simp only [isOracleClosed] at hcl
      cases fuel with
      | zero => simp only [evalOracleExpr]
      | succ fuel' => simp only [evalOracleExpr, ih hcl fuel' env ext hlen]
  | letE vE body ihv ihb =>
      intro hcl fuel env ext hlen
      simp only [isOracleClosed, Bool.and_eq_true] at hcl
      cases fuel with
      | zero => simp only [evalOracleExpr]
      | succ fuel' =>
          simp only [evalOracleExpr, ihv hcl.1 fuel' env ext hlen]
          cases he : evalOracleExpr O fuel' env vE with
          | none => rfl
          | some p =>
              dsimp only; rw [← List.cons_append]
              exact ihb hcl.2 (min p.2 fuel') (p.1 :: env) ext (by rw [List.length_cons, hlen])
  | callBounded cE aE bE ihc iha ihb =>
      intro hcl fuel env ext hlen
      simp only [isOracleClosed, Bool.and_eq_true] at hcl
      cases fuel with
      | zero => simp only [evalOracleExpr]
      | succ fuel' =>
          simp only [evalOracleExpr, ihc hcl.1.1 fuel' env ext hlen]
          cases hc : evalOracleExpr O fuel' env cE with
          | none => rfl
          | some pc =>
              dsimp only; rw [iha hcl.1.2 (min pc.2 fuel') env ext hlen]
              cases ha : evalOracleExpr O (min pc.2 fuel') env aE with
              | none => rfl
              | some pa => dsimp only; rw [ihb hcl.2 (min pa.2 fuel') env ext hlen]

/-- Relativized `FP^O` witness (`O : Word → Bool`). -/
structure OraclePolyWitness (O : Word → Bool) (f : Word → Word) where
  prog : OracleWordExpr
  closed : isOracleClosed 1 prog = true
  coeff : Nat
  deg : Nat
  spec : ∀ x : Word, ∃ r,
    evalOracleExpr O (coeff * (x.length + 1) ^ deg) [x] prog = some (f x, r)

/-- Relativized polynomial-time computability `FP^O`. -/
def OraclePolyTimeFn (O : Word → Bool) (f : Word → Word) : Prop :=
  Nonempty (OraclePolyWitness O f)

/-- Relativized `E^O` witness (`O : Word → Bool`). -/
structure OracleExpWitness (O : Word → Bool) (f : Word → Word) where
  prog : OracleWordExpr
  closed : isOracleClosed 1 prog = true
  coeff : Nat
  deg : Nat
  spec : ∀ x : Word, ∃ r,
    evalOracleExpr O (coeff * 2 ^ (deg * (x.length + 1))) [x] prog = some (f x, r)

/-- Relativized single-exponential-time computability `E^O`. -/
def OracleExpTimeFn (O : Word → Bool) (f : Word → Word) : Prop :=
  Nonempty (OracleExpWitness O f)

/-- Output length of an `OraclePolyWitness` is bounded by its polynomial step budget. -/
theorem OraclePolyWitness.len_le {O : Word → Bool} {f : Word → Word}
    (w : OraclePolyWitness O f) (x : Word) :
    (f x).length ≤ w.coeff * (x.length + 1) ^ w.deg := by
  obtain ⟨r, hr⟩ := w.spec x
  exact Nat.le_trans (evalOracleExpr_length_le hr) (Nat.sub_le _ _)

/-- Output length of an `OracleExpWitness` is bounded by its single-exponential step budget. -/
theorem OracleExpWitness.len_le {O : Word → Bool} {f : Word → Word}
    (w : OracleExpWitness O f) (x : Word) :
    (f x).length ≤ w.coeff * 2 ^ (w.deg * (x.length + 1)) := by
  obtain ⟨r, hr⟩ := w.spec x
  exact Nat.le_trans (evalOracleExpr_length_le hr) (Nat.sub_le _ _)

/-- Running an `OraclePolyWitness` with extra `margin` fuel preserves output and leaves `≥ margin`. -/
theorem oraclePolyWitness_eval_margin {O : Word → Bool} {f : Word → Word}
    (w : OraclePolyWitness O f) (x : Word) {margin fuel : Nat}
    (hf : w.coeff * (x.length + 1) ^ w.deg + margin ≤ fuel) :
    ∃ r, evalOracleExpr O fuel [x] w.prog = some (f x, r) ∧ margin ≤ r := by
  obtain ⟨r₀, hr₀⟩ := w.spec x
  have hm := evalOracleExpr_mono (by omega : w.coeff * (x.length + 1) ^ w.deg ≤ fuel) hr₀
  exact ⟨r₀ + (fuel - w.coeff * (x.length + 1) ^ w.deg), hm, by omega⟩

/-- Running an `OracleExpWitness` with extra `margin` fuel preserves output and leaves `≥ margin`. -/
theorem oracleExpWitness_eval_margin {O : Word → Bool} {f : Word → Word}
    (w : OracleExpWitness O f) (x : Word) {margin fuel : Nat}
    (hf : w.coeff * 2 ^ (w.deg * (x.length + 1)) + margin ≤ fuel) :
    ∃ r, evalOracleExpr O fuel [x] w.prog = some (f x, r) ∧ margin ≤ r := by
  obtain ⟨r₀, hr₀⟩ := w.spec x
  have hm := evalOracleExpr_mono (by omega : w.coeff * 2 ^ (w.deg * (x.length + 1)) ≤ fuel) hr₀
  exact ⟨r₀ + (fuel - w.coeff * 2 ^ (w.deg * (x.length + 1))), hm, by omega⟩

/-- Every unrelativized `PolyTimeFn` embeds into `OraclePolyTimeFn O` for any oracle `O`. -/
theorem OraclePolyTimeFn.of_polyTimeFn (O : Word → Bool) {f : Word → Word} (hf : PolyTimeFn f) :
    OraclePolyTimeFn O f := by
  rcases hf with ⟨w⟩
  refine ⟨⟨.lift w.prog, w.closed, w.coeff + 1, w.deg, fun x => ?_⟩⟩
  obtain ⟨r₀, hr₀⟩ := w.spec x
  have h1 : 1 ≤ (x.length + 1) ^ w.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hle : w.coeff * (x.length + 1) ^ w.deg ≤ (w.coeff + 1) * (x.length + 1) ^ w.deg - 1 := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hm := evalExpr_mono hle hr₀
  let F := (w.coeff + 1) * (x.length + 1) ^ w.deg
  have hF_eq : (w.coeff + 1) * (x.length + 1) ^ w.deg = (F - 1) + 1 := by
    have hF1 : 1 ≤ F := by dsimp only [F]; rw [Nat.add_mul, Nat.one_mul]; omega
    exact (Nat.sub_add_cancel hF1).symm
  refine ⟨min (r₀ + (F - 1 - w.coeff * (x.length + 1) ^ w.deg)) (F - 1), ?_⟩
  rw [hF_eq]
  simp only [evalOracleExpr]
  rw [show F - 1 = (w.coeff + 1) * (x.length + 1) ^ w.deg - 1 from rfl, hm]

/-- Every unrelativized `ExpTimeFn` embeds into `OracleExpTimeFn O` for any oracle `O`. -/
theorem OracleExpTimeFn.of_expTimeFn (O : Word → Bool) {f : Word → Word} (hf : ExpTimeFn f) :
    OracleExpTimeFn O f := by
  rcases hf with ⟨w⟩
  refine ⟨⟨.lift w.prog, w.closed, w.coeff + 1, w.deg, fun x => ?_⟩⟩
  obtain ⟨r₀, hr₀⟩ := w.spec x
  have h1 : 1 ≤ 2 ^ (w.deg * (x.length + 1)) := Nat.one_le_pow _ 2 (Nat.succ_pos 1)
  have hle : w.coeff * 2 ^ (w.deg * (x.length + 1)) ≤
      (w.coeff + 1) * 2 ^ (w.deg * (x.length + 1)) - 1 := by
    rw [Nat.add_mul, Nat.one_mul]; clear * - h1; omega
  have hm := evalExpr_mono hle hr₀
  let F := (w.coeff + 1) * 2 ^ (w.deg * (x.length + 1))
  have hF_eq : (w.coeff + 1) * 2 ^ (w.deg * (x.length + 1)) = (F - 1) + 1 := by
    have hF1 : 1 ≤ F := by dsimp only [F]; rw [Nat.add_mul, Nat.one_mul]; clear * - h1; omega
    exact (Nat.sub_add_cancel hF1).symm
  refine ⟨min (r₀ + (F - 1 - w.coeff * 2 ^ (w.deg * (x.length + 1)))) (F - 1), ?_⟩
  rw [hF_eq]
  simp only [evalOracleExpr]
  rw [show F - 1 = (w.coeff + 1) * 2 ^ (w.deg * (x.length + 1)) - 1 from rfl, hm]

/-- Composing an `OraclePolyTimeFn O` outer function with an `OracleExpTimeFn O` inner function
stays in `OracleExpTimeFn O`. -/
theorem oraclePolyTimeFn_comp_expTimeFn {O : Word → Bool} {f g : Word → Word}
    (hf : OraclePolyTimeFn O f) (hg : OracleExpTimeFn O g) :
    OracleExpTimeFn O (fun x => f (g x)) := by
  rcases hf with ⟨wf⟩
  rcases hg with ⟨wg⟩
  let D := max wg.deg (wf.deg * wg.deg)
  let C := wg.coeff + wf.coeff * (wg.coeff + 1) ^ wf.deg + 2
  refine ⟨⟨.letE wg.prog wf.prog, ?_, C, D, fun x => ?_⟩⟩
  · simp only [isOracleClosed, Bool.and_eq_true]
    exact ⟨wg.closed, isOracleClosed_mono (Nat.le_succ 1) wf.closed⟩
  · let n := x.length + 1
    have hpow_le : ∀ a b : Nat, a ≤ b → 2 ^ a ≤ 2 ^ b := fun _ _ h =>
      Nat.pow_le_pow_right (Nat.succ_pos 1) h
    have hg_le : wg.coeff * 2 ^ (wg.deg * n) ≤ wg.coeff * 2 ^ (D * n) :=
      Nat.mul_le_mul_left _ (hpow_le _ _ (Nat.mul_le_mul_right n (le_max_left _ _)))
    have hf_le : wf.coeff * ((g x).length + 1) ^ wf.deg ≤
        wf.coeff * (wg.coeff + 1) ^ wf.deg * 2 ^ (D * n) := by
      calc wf.coeff * ((g x).length + 1) ^ wf.deg
          ≤ wf.coeff * (wg.coeff * 2 ^ (wg.deg * n) + 1) ^ wf.deg :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (wg.len_le x)) _)
        _ ≤ wf.coeff * (wg.coeff + 1) ^ wf.deg * 2 ^ (wf.deg * wg.deg * n) :=
              exp_comp_bound wf.coeff wf.deg wg.coeff wg.deg n
        _ ≤ wf.coeff * (wg.coeff + 1) ^ wf.deg * 2 ^ (D * n) :=
              Nat.mul_le_mul_left _ (hpow_le _ _ (Nat.mul_le_mul_right n (le_max_right _ _)))
    have h1 : 1 ≤ 2 ^ (D * n) := Nat.one_le_pow _ 2 (Nat.succ_pos 1)
    have hsum : wg.coeff * 2 ^ (wg.deg * n) + wf.coeff * ((g x).length + 1) ^ wf.deg + 1 ≤
        C * 2 ^ (D * n) := by
      have hc : C * 2 ^ (D * n) =
          wg.coeff * 2 ^ (D * n) + wf.coeff * (wg.coeff + 1) ^ wf.deg * 2 ^ (D * n) +
            2 * 2 ^ (D * n) := by simp only [C, Nat.add_mul]
      clear * - hc hg_le hf_le h1; omega
    have hbud : wg.coeff * 2 ^ (wg.deg * (x.length + 1)) +
        wf.coeff * ((g x).length + 1) ^ wf.deg ≤ C * 2 ^ (D * n) - 1 := by
      dsimp only [n] at hsum ⊢; clear * - hsum; omega
    obtain ⟨r₁, hr₁, hm₁⟩ := oracleExpWitness_eval_margin wg x
      (margin := wf.coeff * ((g x).length + 1) ^ wf.deg)
      (fuel := C * 2 ^ (D * n) - 1) hbud
    have hr₁_eq : min r₁ (C * 2 ^ (D * n) - 1) = r₁ :=
      Nat.min_eq_left (evalOracleExpr_rem_le hr₁)
    obtain ⟨r₂, hr₂, _⟩ := oraclePolyWitness_eval_margin wf (g x) (margin := 0) (fuel := r₁)
      (by clear * - hm₁; omega)
    refine ⟨r₂, ?_⟩
    change evalOracleExpr O (C * 2 ^ (D * n)) [x] (.letE wg.prog wf.prog) = _
    rw [← Nat.sub_add_cancel (Nat.mul_pos (by dsimp only [C]; omega) h1)]
    simp only [evalOracleExpr, hr₁, hr₁_eq]
    have hcl := evalOracleExpr_closed (O := O) wf.closed r₁ [g x] [x] rfl
    rw [List.singleton_append] at hcl
    rw [hcl]
    exact hr₂

/-- Turning an `OracleExpWitness O T` into an `OraclePolyTimeFn O` evaluator on `ttAvoidInput k`. -/
theorem oracleExpWitness_to_oraclePolyTimeFn_on_ttAvoidInput {O : Word → Bool} {T : Word → Word}
    (wT : OracleExpWitness O T) :
    ∃ f : Word → Word, OraclePolyTimeFn O f ∧
      ∀ k : Nat, f (ttAvoidInput k) = T (List.replicate k true) := by
  let coeffC := wT.coeff * 2 ^ wT.deg + 1
  have hbudPoly : OraclePolyTimeFn O (fun u =>
      List.replicate (coeffC * ((sndWord u).length + 1) ^ wT.deg) true) := by
    apply OraclePolyTimeFn.of_polyTimeFn
    have h := polyTimeFn_polyBudget_of (polyTimeFn_const (List.replicate (coeffC - 1) true))
      polyTimeFn_snd wT.deg
    refine h.of_eq fun u => ?_
    simp only [List.length_replicate, show (coeffC - 1) + 1 = coeffC by dsimp only [coeffC]; omega]
  have hfst : OraclePolyTimeFn O fstWord := OraclePolyTimeFn.of_polyTimeFn O polyTimeFn_fst
  rcases hbudPoly with ⟨wBud⟩
  rcases hfst with ⟨wFst⟩
  let code := encodeOracleExpr wT.prog
  let D := max wFst.deg wBud.deg
  let C := wFst.coeff + 2 * wBud.coeff + 2 * code.length + 5
  let f : Word → Word := fun u =>
    match decodeOracleExpr code with
    | none => []
    | some prog =>
        match evalOracleExpr O (coeffC * ((sndWord u).length + 1) ^ wT.deg) [fstWord u] prog with
        | none => []
        | some (out, _) => out
  refine ⟨f, ⟨⟨.callBounded (.lift (.const code)) wFst.prog wBud.prog, ?_, C, D, fun u => ?_⟩⟩,
    fun k => ?_⟩
  · simp only [isOracleClosed, Bool.and_eq_true, IsClosed]
    exact ⟨⟨trivial, wFst.closed⟩, wBud.closed⟩
  · let m := u.length + 1
    let F := C * m ^ D
    have h1m : 1 ≤ m := Nat.succ_pos _
    have hpow_fst : wFst.coeff * m ^ wFst.deg ≤ wFst.coeff * m ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1m (le_max_left _ _))
    have hpow_bud : wBud.coeff * m ^ wBud.deg ≤ wBud.coeff * m ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1m (le_max_right _ _))
    have h1pow : 1 ≤ m ^ D := Nat.one_le_pow _ _ h1m
    have hcode_pow : code.length ≤ code.length * m ^ D := Nat.le_mul_of_pos_right _ h1pow
    have htot : code.length + wFst.coeff * m ^ wFst.deg + wBud.coeff * m ^ wBud.deg +
        (coeffC * ((sndWord u).length + 1) ^ wT.deg) + code.length + 5 ≤ F := by
      have hblen := wBud.len_le u; rw [List.length_replicate] at hblen
      change coeffC * ((sndWord u).length + 1) ^ wT.deg ≤ wBud.coeff * m ^ wBud.deg at hblen
      have hC : F = (wFst.coeff + 2 * wBud.coeff + 2 * code.length + 5) * m ^ D := rfl
      rw [hC]; simp only [Nat.add_mul, Nat.mul_assoc]; clear * - hpow_fst hpow_bud hcode_pow h1pow hblen; omega
    have hc_ev : evalOracleExpr O (F - 1) [u] (.lift (.const code)) =
        some (code, min (F - 3 - code.length) (F - 2)) := by
      have hc0 := evalExpr_const_of (env := [u]) (w := code) (fuel := F - 2) (by dsimp only [m] at htot; clear * - htot; omega)
      rw [show F - 2 - 1 - code.length = F - 3 - code.length by clear * -; omega] at hc0
      rw [show F - 1 = (F - 2) + 1 by dsimp only [m] at htot; clear * - htot; omega]; simp only [evalOracleExpr]; rw [hc0]
    have hFmin : min (F - 3 - code.length) (F - 2) = F - 3 - code.length := by clear * -; omega
    have hbud1 : wFst.coeff * (u.length + 1) ^ wFst.deg +
        (wBud.coeff * m ^ wBud.deg + coeffC * ((sndWord u).length + 1) ^ wT.deg + code.length + 1) ≤
        min (min (F - 3 - code.length) (F - 2)) (F - 1) := by
      dsimp only [m] at htot ⊢
      rw [hFmin, Nat.min_eq_left (by clear * -; omega)]; clear * - htot; omega
    obtain ⟨r₂, hr₂, hm₂⟩ := oraclePolyWitness_eval_margin wFst u
      (margin := wBud.coeff * m ^ wBud.deg + coeffC * ((sndWord u).length + 1) ^ wT.deg + code.length + 1)
      (fuel := min (min (F - 3 - code.length) (F - 2)) (F - 1)) hbud1
    have hr₂_le : r₂ ≤ F - 1 := Nat.le_trans (evalOracleExpr_rem_le hr₂) (Nat.min_le_right _ _)
    have hr₂_min : min r₂ (F - 1) = r₂ := Nat.min_eq_left hr₂_le
    have hbud2 : wBud.coeff * (u.length + 1) ^ wBud.deg +
        (coeffC * ((sndWord u).length + 1) ^ wT.deg + code.length + 1) ≤ r₂ := by
      change wBud.coeff * m ^ wBud.deg +
          (coeffC * ((sndWord u).length + 1) ^ wT.deg + code.length + 1) ≤ r₂
      clear * - hm₂; omega
    obtain ⟨r₃, hr₃, hm₃⟩ := oraclePolyWitness_eval_margin wBud u
      (margin := coeffC * ((sndWord u).length + 1) ^ wT.deg + code.length + 1)
      (fuel := r₂) hbud2
    have hlt : (List.replicate (coeffC * ((sndWord u).length + 1) ^ wT.deg) true).length + code.length <
        min r₃ (F - 1) := by
      rw [List.length_replicate]
      have hr₃_le : r₃ ≤ r₂ := evalOracleExpr_rem_le hr₃
      clear * - hm₃ hr₃_le hr₂_le; omega
    refine ⟨min r₃ (F - 1) - ((List.replicate (coeffC * ((sndWord u).length + 1) ^ wT.deg) true).length + code.length + 1), ?_⟩
    change evalOracleExpr O F [u] (.callBounded (.lift (.const code)) wFst.prog wBud.prog) = _
    rw [show F = (F - 1) + 1 by dsimp only [m] at htot; clear * - htot; omega]
    simp only [evalOracleExpr]
    rw [hc_ev]
    dsimp only
    rw [hr₂]
    dsimp only
    rw [hr₂_min, hr₃]
    dsimp only
    split_ifs
    · simp only [List.length_replicate]; rfl
  · dsimp only [f, code]
    rw [decodeOracleExpr_encodeOracleExpr]
    dsimp only
    rw [ttAvoidInput_fst, ttAvoidInput_snd_len]
    have hpow_ge : wT.coeff * 2 ^ (wT.deg * (k + 1)) ≤ coeffC * (2 ^ k + 1) ^ wT.deg := by
      have hk : 2 ^ k ≤ 2 ^ k + 1 := Nat.le_succ _
      have hcoeff : wT.coeff * 2 ^ wT.deg ≤ coeffC := by dsimp only [coeffC]; omega
      calc wT.coeff * 2 ^ (wT.deg * (k + 1))
          = wT.coeff * 2 ^ (wT.deg * k + wT.deg) := by rw [Nat.mul_add, Nat.mul_one]
        _ = wT.coeff * (2 ^ (wT.deg * k) * 2 ^ wT.deg) := by rw [Nat.pow_add]
        _ = (wT.coeff * 2 ^ wT.deg) * (2 ^ k) ^ wT.deg := by
            rw [Nat.mul_comm (2 ^ (wT.deg * k)) (2 ^ wT.deg), ← Nat.mul_assoc,
              Nat.mul_comm wT.deg k, Nat.pow_mul]
        _ ≤ coeffC * (2 ^ k + 1) ^ wT.deg :=
            Nat.mul_le_mul hcoeff (Nat.pow_le_pow_left hk wT.deg)
    obtain ⟨r, hr⟩ := wT.spec (List.replicate k true)
    rw [List.length_replicate] at hr
    rw [evalOracleExpr_mono hpow_ge hr]

/-- **Relativized Korten `AVOID` ↔ Explicit Hard Truth-Table Equivalence (`FP^O ↔ E^O`).**
For any oracle `O : Word → Bool`, solving `AVOID(universalTTGen k (s k))` in `FP^O` is equivalent
to constructing an `E^O`-explicit truth-table family escaping pure `OracleCircuit`s of at most
`s k` gates. -/
theorem relativized_avoid_fp_iff_e_hard_truth_table (O : Word → Bool) (s : Nat → Nat)
    (hs : ∀ k : Nat, 1 ≤ s k) :
    (∃ f : Word → Word, OraclePolyTimeFn O f ∧
      ∀ k : Nat, IsAvoidSolution (universalTTGen k (s k)) (f (ttAvoidInput k))) ↔
    (∃ T : Word → Word, OracleExpTimeFn O T ∧
      ∀ k : Nat, (T (List.replicate k true)).length = 2 ^ k ∧
        ¬ ∃ C : OracleCircuit.Circuit,
          IsPureCircuit C ∧ C.WellFormed ∧ C.varCount = k ∧ C.gates.length ≤ s k ∧
            circuitTable k C = T (List.replicate k true)) := by
  constructor
  · rintro ⟨f, hf, hsol⟩
    refine ⟨fun x => f (ttAvoidInput x.length),
      oraclePolyTimeFn_comp_expTimeFn hf (OracleExpTimeFn.of_expTimeFn O expTimeFn_ttAvoidInput),
      fun k => ?_⟩
    dsimp only
    rw [List.length_replicate]
    exact (universalTTGen_avoid_iff_hard_truth_table k (s k) (hs k) _).mp (hsol k)
  · rintro ⟨T, ⟨wT⟩, hhard⟩
    obtain ⟨f, hf, hfeq⟩ := oracleExpWitness_to_oraclePolyTimeFn_on_ttAvoidInput wT
    refine ⟨f, hf, fun k => ?_⟩
    rw [hfeq k]
    exact (universalTTGen_avoid_iff_hard_truth_table k (s k) (hs k) _).mpr (hhard k)

/-- **Relativized `FP^{NP} ↔ E^{NP}` Specialization (`O := SATCertificate.satWord`).** -/
theorem avoid_in_fpNP_iff_explicit_hard_truth_table_eNP (s : Nat → Nat)
    (hs : ∀ k : Nat, 1 ≤ s k) :
    (∃ f : Word → Word, OraclePolyTimeFn SATCertificate.satWord f ∧
      ∀ k : Nat, IsAvoidSolution (universalTTGen k (s k)) (f (ttAvoidInput k))) ↔
    (∃ T : Word → Word, OracleExpTimeFn SATCertificate.satWord T ∧
      ∀ k : Nat, (T (List.replicate k true)).length = 2 ^ k ∧
        ¬ ∃ C : OracleCircuit.Circuit,
          IsPureCircuit C ∧ C.WellFormed ∧ C.varCount = k ∧ C.gates.length ≤ s k ∧
            circuitTable k C = T (List.replicate k true)) :=
  relativized_avoid_fp_iff_e_hard_truth_table SATCertificate.satWord s hs

/-! ### Section 1C: Explicit Reduction of `dWPHP` (`{0,1}^n → {0,1}^{n+1}`) to `AVOID`

In Korten's search-problem hierarchy, the **dual weak pigeonhole principle** (`dWPHP`) on
circuits mapping `{0,1}^n → {0,1}^{n+1}` asks, given a polynomial-size circuit (equivalently
`n + 1` single-output `n`-variable circuits) specifying `G : {0,1}^n → {0,1}^{n+1}`, to find
any `y ∈ {0,1}^{n+1}` outside the range of `G`.

We establish this reduction constructively in two complementary ways:
1. **Structural circuit compilation (`dwphpTupleToMultiCircuit`):** Any `(n + 1)` pure
   well-formed single-output `OracleCircuit.Circuit`s `[C₀, ..., Cₙ]` compile in additive
   gate count into a single stretching `MultiOutputCircuit` `M` (`M.inLen = n`,
   `M.outputs.length = n + 1`) whose avoiding strings coincide identically with `dWPHP`.
2. **Search-problem reduction (`dwphp_reduces_to_avoid`):** Both `dwphpSearchProblem` and
   `avoidSearchProblem` are `TotalSearchProblem`s via `avoid_always_has_solution`,
   and `PolyReduces dwphpSearchProblem.toSearchProblem avoidSearchProblem.toSearchProblem`
   holds constructively via `(id, sndWord)`. -/

/-- Relocate gate wire references by `off` for appending a pure subcircuit after `off` gates. -/
def shiftGate (off : Nat) : OracleCircuit.Gate → OracleCircuit.Gate
  | .falsum => .falsum
  | .verum => .verum
  | .input i => .input i
  | .neg i => .neg (i + off)
  | .conj i j => .conj (i + off) (j + off)
  | .oracle is => .oracle (is.map (· + off))

private theorem shiftGate_valid {n off i : Nat} {g : OracleCircuit.Gate}
    (hg : g.valid n i = true) : (shiftGate off g).valid n (i + off) = true := by
  cases g with
  | falsum | verum | input => exact hg
  | neg u =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg
      simp only [shiftGate, OracleCircuit.Gate.valid, decide_eq_true_eq]
      omega
  | conj u v =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg
      simp only [shiftGate, OracleCircuit.Gate.valid, decide_eq_true_eq]
      omega
  | oracle is =>
      simp only [OracleCircuit.Gate.valid, List.all_eq_true, decide_eq_true_eq] at hg
      simp only [shiftGate, OracleCircuit.Gate.valid, List.all_eq_true, List.mem_map,
        decide_eq_true_eq]
      rintro _ ⟨u, hu, rfl⟩
      have := hg u hu
      omega

private theorem shiftGate_pure {off : Nat} {g : OracleCircuit.Gate}
    (hg : isPureGate g = true) : isPureGate (shiftGate off g) = true := by
  cases g with
  | falsum | verum | input | neg | conj => rfl
  | oracle is => simp [isPureGate] at hg

private theorem evalGates_shift_append (A : Word → Bool) (x : Word) :
    ∀ (gs : List OracleCircuit.Gate) (pref cur : List Bool),
      OracleCircuit.evalGates A x (gs.map (shiftGate pref.length)) (pref ++ cur) =
        pref ++ OracleCircuit.evalGates A x gs cur := by
  intro gs
  induction gs with
  | nil => intro _ _; rfl
  | cons g gs ih =>
      intro pref cur
      have hgate : (shiftGate pref.length g).eval A x (pref ++ cur) = g.eval A x cur := by
        cases g with
        | falsum | verum | input => rfl
        | neg u =>
            simp only [shiftGate, OracleCircuit.Gate.eval, OracleCircuit.lookup]
            rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
        | conj u v =>
            simp only [shiftGate, OracleCircuit.Gate.eval, OracleCircuit.lookup]
            rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel,
              List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
        | oracle is =>
            simp only [shiftGate, OracleCircuit.Gate.eval, List.map_map]
            congr 1; apply List.map_congr_left; intro u _
            simp only [Function.comp_apply, OracleCircuit.lookup]
            rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
      simp only [List.map_cons, OracleCircuit.evalGates, hgate, List.append_assoc]
      exact ih pref (cur ++ [g.eval A x cur])

private theorem evalGates_length_eq (A : Word → Bool) (x : Word) :
    ∀ (gs : List OracleCircuit.Gate) (vals : List Bool),
      (OracleCircuit.evalGates A x gs vals).length = vals.length + gs.length := by
  intro gs
  induction gs with
  | nil => intro vals; simp only [OracleCircuit.evalGates, List.length_nil, Nat.add_zero]
  | cons g gs ih =>
      intro vals
      rw [OracleCircuit.evalGates, ih, List.length_append, List.length_singleton, List.length_cons]
      clear * -; omega

/-- Concatenate a list of single-output circuits onto an accumulator gate list `gs`, shifting
internal wires of each circuit so gate counts add cleanly and outputs remain valid. -/
def concatCircuitsAux (gs : List OracleCircuit.Gate) :
    List OracleCircuit.Circuit → List OracleCircuit.Gate × List Nat
  | [] => (gs, [])
  | c :: cs =>
      let off := gs.length
      let gs' := gs ++ c.gates.map (shiftGate off)
      let res := concatCircuitsAux gs' cs
      (res.1, (c.output + off) :: res.2)

private theorem concatCircuitsAux_extends :
    ∀ (cs : List OracleCircuit.Circuit) (gs : List OracleCircuit.Gate),
      Extends gs (concatCircuitsAux gs cs).1 := by
  intro cs
  induction cs with
  | nil => intro gs; exact ⟨[], by simp only [concatCircuitsAux, List.append_nil]⟩
  | cons c cs ih =>
      intro gs
      rcases ih (gs ++ c.gates.map (shiftGate gs.length)) with ⟨tail, htail⟩
      exact ⟨c.gates.map (shiftGate gs.length) ++ tail, by
        simpa only [concatCircuitsAux, List.append_assoc] using htail⟩

private theorem concatCircuitsAux_outputs_len :
    ∀ (cs : List OracleCircuit.Circuit) (gs : List OracleCircuit.Gate),
      (concatCircuitsAux gs cs).2.length = cs.length := by
  intro cs
  induction cs with
  | nil => intro _; rfl
  | cons _ _ ih => intro gs; simp only [concatCircuitsAux, List.length_cons, ih]

private theorem concatCircuitsAux_gates_len :
    ∀ (cs : List OracleCircuit.Circuit) (gs : List OracleCircuit.Gate),
      (concatCircuitsAux gs cs).1.length =
        gs.length + (cs.map (fun c => c.gates.length)).sum := by
  intro cs
  induction cs with
  | nil => intro gs; simp only [concatCircuitsAux, List.map_nil, List.sum_nil, Nat.add_zero]
  | cons c cs ih =>
      intro gs
      simp only [concatCircuitsAux, List.map_cons, List.sum_cons, ih, List.length_append, List.length_map]
      clear * -; omega

private theorem concatCircuitsAux_wf_pure (n : Nat) :
    ∀ (cs : List OracleCircuit.Circuit) (gs : List OracleCircuit.Gate),
      (∀ i (hi : i < gs.length), gs[i].valid n i = true) →
      (∀ g ∈ gs, isPureGate g = true) →
      (∀ c ∈ cs, c.WellFormed ∧ IsPureCircuit c ∧ c.varCount = n) →
      (∀ i (hi : i < (concatCircuitsAux gs cs).1.length),
        (concatCircuitsAux gs cs).1[i].valid n i = true) ∧
      (∀ g ∈ (concatCircuitsAux gs cs).1, isPureGate g = true) ∧
      (∀ o ∈ (concatCircuitsAux gs cs).2, o < (concatCircuitsAux gs cs).1.length) := by
  intro cs
  induction cs with
  | nil =>
      intro gs hgs_wf hgs_pure _
      refine ⟨hgs_wf, hgs_pure, fun o ho => by simp only [concatCircuitsAux, List.not_mem_nil] at ho⟩
  | cons c cs ih =>
      intro gs hgs_wf hgs_pure hcs
      have hc := hcs c List.mem_cons_self
      let gs' := gs ++ c.gates.map (shiftGate gs.length)
      have hgs'_wf : ∀ i (hi : i < gs'.length), gs'[i].valid n i = true := by
        intro i hi
        by_cases hil : i < gs.length
        · simp only [gs', List.getElem_append_left hil]; exact hgs_wf i hil
        · have hij : i - gs.length < c.gates.length := by
            simp only [gs', List.length_append, List.length_map] at hi; clear * - hi hil; omega
          simp only [gs', List.getElem_append_right (Nat.le_of_not_lt hil), List.getElem_map]
          have hv := hc.1.2 ⟨i - gs.length, hij⟩
          rw [hc.2.2] at hv
          have hsv := shiftGate_valid (off := gs.length) hv
          rwa [show i - gs.length + gs.length = i by clear * - hil; omega] at hsv
      have hgs'_pure : ∀ g ∈ gs', isPureGate g = true := by
        intro g hg
        simp only [gs', List.mem_append, List.mem_map] at hg
        rcases hg with hg | ⟨g₀, hg₀, rfl⟩
        · exact hgs_pure g hg
        · exact shiftGate_pure (hc.2.1 g₀ hg₀)
      obtain ⟨hwf_rec, hpure_rec, hout_rec⟩ := ih gs' hgs'_wf hgs'_pure fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')
      refine ⟨hwf_rec, hpure_rec, fun o ho => ?_⟩
      simp only [concatCircuitsAux, List.mem_cons] at ho
      rcases ho with rfl | ho_tail
      · rcases concatCircuitsAux_extends cs gs' with ⟨tail, htail⟩
        have hlen_le : gs'.length ≤ (concatCircuitsAux gs' cs).1.length := by
          rw [htail]; simp only [List.length_append]; exact Nat.le_add_right _ _
        have hlt : c.output + gs.length < gs'.length := by
          simp only [gs', List.length_append, List.length_map]
          have := hc.1.1; clear * - this; omega
        exact Nat.lt_of_lt_of_le hlt hlen_le
      · exact hout_rec o ho_tail

private theorem concatCircuitsAux_eval (_n : Nat) :
    ∀ (cs : List OracleCircuit.Circuit) (gs : List OracleCircuit.Gate) (x : Word),
      (∀ c ∈ cs, c.WellFormed) →
      (concatCircuitsAux gs cs).2.map (evalPureAt (concatCircuitsAux gs cs).1 x) =
        cs.map (fun c => evalPure c x) := by
  intro cs
  induction cs with
  | nil => intro _ _ _; rfl
  | cons c cs ih =>
      intro gs x hcs
      have hc : c.WellFormed := hcs c List.mem_cons_self
      let gs' := gs ++ c.gates.map (shiftGate gs.length)
      have hhead : evalPureAt (concatCircuitsAux gs' cs).1 x (c.output + gs.length) = evalPure c x := by
        have hval_len : (OracleCircuit.evalGates emptyOracle x gs []).length = gs.length := by
          rw [evalGates_length_eq, List.length_nil, Nat.zero_add]
        have hex := concatCircuitsAux_extends cs gs'
        have hlt : c.output + gs.length < gs'.length := by
          simp only [gs', List.length_append, List.length_map]
          have := hc.1; clear * - this; omega
        rw [evalPureAt_extends hex x hlt]
        simp only [evalPureAt, gs', OracleCircuit.evalGates_append]
        let vals := OracleCircuit.evalGates emptyOracle x gs []
        change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x
            (c.gates.map (shiftGate gs.length)) vals) (c.output + gs.length) = evalPure c x
        rw [← hval_len, ← List.append_nil vals, evalGates_shift_append]
        simp only [evalPure, OracleCircuit.evaluate, OracleCircuit.lookup]
        rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
      simp only [concatCircuitsAux, List.map_cons]
      exact congrArg₂ List.cons hhead (ih gs' x fun c' hc' => hcs c' (List.mem_cons_of_mem c hc'))

/-- Compile a list of single-output pure `OracleCircuit.Circuit`s into a single
`MultiOutputCircuit` in additive total gate count. -/
def dwphpTupleToMultiCircuit (n : Nat) (cs : List OracleCircuit.Circuit) : MultiOutputCircuit :=
  let res := concatCircuitsAux [] cs
  ⟨n, res.1, res.2⟩

/-- **Structural `dWPHP` Circuit Compilation Specification:**
Any `(n + 1)` pure well-formed single-output circuits `[C₀, ..., Cₙ]` on `n` variables compile
into a pure well-formed stretching `MultiOutputCircuit` `M` with additive gate count,
`M.inLen = n`, `M.outputs.length = cs.length`, and exact coordinate-wise evaluation
`evalMulti M x = cs.map (fun C => evalPure C x)`. -/
theorem dwphpTupleToMultiCircuit_spec (n : Nat) (cs : List OracleCircuit.Circuit)
    (hcs : ∀ c ∈ cs, c.WellFormed ∧ IsPureCircuit c ∧ c.varCount = n) :
    let M := dwphpTupleToMultiCircuit n cs
    M.WellFormed ∧ M.IsPure ∧ M.inLen = n ∧ M.outputs.length = cs.length ∧
      M.gates.length = (cs.map (fun c => c.gates.length)).sum ∧
      ∀ x : Word, evalMulti M x = cs.map (fun c => evalPure c x) := by
  let nilG : List OracleCircuit.Gate := []
  have hwf_nil : ∀ i (hi : i < nilG.length), nilG[i].valid n i = true :=
    fun _ hi => absurd hi (by simp [nilG])
  have hpure_nil : ∀ g ∈ nilG, isPureGate g = true :=
    fun _ hg => absurd hg (by simp [nilG])
  obtain ⟨hwf_g, hpure_g, hout_g⟩ := concatCircuitsAux_wf_pure n cs nilG hwf_nil hpure_nil hcs
  refine ⟨⟨hwf_g, hout_g⟩, hpure_g, rfl, concatCircuitsAux_outputs_len cs nilG, ?_, ?_⟩
  · simpa only [dwphpTupleToMultiCircuit, nilG, List.length_nil, Nat.zero_add] using
      concatCircuitsAux_gates_len cs []
  · intro x
    exact concatCircuitsAux_eval n cs nilG x (fun c hc => (hcs c hc).1)

/-- Avoiding strings for `dwphpTupleToMultiCircuit n cs` coincide identically with strings in
`{0,1}^{cs.length}` outside the tuple's image. -/
theorem dwphpTupleToMultiCircuit_avoid_iff (n : Nat) (cs : List OracleCircuit.Circuit)
    (hcs : ∀ c ∈ cs, c.WellFormed ∧ IsPureCircuit c ∧ c.varCount = n) (y : Word) :
    IsAvoidSolution (dwphpTupleToMultiCircuit n cs) y ↔
      (y.length = cs.length ∧ ∀ x : Word, x.length = n → cs.map (fun c => evalPure c x) ≠ y) := by
  have hspec := dwphpTupleToMultiCircuit_spec n cs hcs
  simp only [IsAvoidSolution, hspec.2.2.1, hspec.2.2.2.1]
  constructor <;> rintro ⟨hlen, hne⟩
  · refine ⟨hlen, fun x hx => ?_⟩
    rw [← hspec.2.2.2.2.2 x]
    exact hne x hx
  · refine ⟨hlen, fun x hx => ?_⟩
    rw [hspec.2.2.2.2.2 x]
    exact hne x hx

/-- Binary encoding of a `MultiOutputCircuit` via `OracleCircuit.{unary,fields,encodeGates}`. -/
def encodeMultiCircuit (M : MultiOutputCircuit) : Word :=
  OracleCircuit.unary M.inLen ++ OracleCircuit.unary M.gates.length ++
    OracleCircuit.unary M.outputs.length ++ OracleCircuit.fields M.outputs ++
    OracleCircuit.encodeGates M.gates

private def parseMultiCircuitRaw (xs : Word) : Option MultiOutputCircuit :=
  match OracleCircuit.parseUnary xs with
  | none => none
  | some (inLen, tail) =>
      match OracleCircuit.parseUnary tail with
      | none => none
      | some (gateLen, tail) =>
          match OracleCircuit.parseUnary tail with
          | none => none
          | some (outLen, tail) =>
              match OracleCircuit.parseFields outLen tail with
              | none => none
              | some (outs, tail) =>
                  match OracleCircuit.parseGates gateLen tail with
                  | none => none
                  | some (gates, rest) =>
                      if rest = [] then some ⟨inLen, gates, outs⟩ else none

private def multiWellFormedB (M : MultiOutputCircuit) : Bool :=
  (List.finRange M.gates.length).all (fun i => M.gates[i.val].valid M.inLen i.val) &&
    M.outputs.all (fun o => decide (o < M.gates.length))

private theorem multiWellFormedB_iff (M : MultiOutputCircuit) :
    multiWellFormedB M = true ↔ M.WellFormed := by
  simp only [multiWellFormedB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    decide_eq_true_eq, MultiOutputCircuit.WellFormed]
  constructor
  · rintro ⟨hg, ho⟩
    exact ⟨fun i hi => hg ⟨i, hi⟩ (by simp), ho⟩
  · rintro ⟨hg, ho⟩
    exact ⟨fun i _ => hg i.val i.isLt, ho⟩

private def multiIsPureB (M : MultiOutputCircuit) : Bool :=
  M.gates.all isPureGate

private theorem multiIsPureB_iff (M : MultiOutputCircuit) :
    multiIsPureB M = true ↔ M.IsPure := by
  simp only [multiIsPureB, List.all_eq_true, MultiOutputCircuit.IsPure]

/-- Parse a `MultiOutputCircuit`, accepting only pure well-formed instances. -/
def parseMultiCircuit (xs : Word) : Option MultiOutputCircuit :=
  match parseMultiCircuitRaw xs with
  | none => none
  | some M =>
      if multiWellFormedB M && multiIsPureB M then some M else none

private theorem parseMultiCircuitRaw_encode (M : MultiOutputCircuit) :
    parseMultiCircuitRaw (encodeMultiCircuit M) = some M := by
  have hg := OracleCircuit.parseGates_append M.gates []
  simp only [List.append_nil] at hg
  simp only [encodeMultiCircuit, parseMultiCircuitRaw, List.append_assoc,
    OracleCircuit.parseUnary_append, OracleCircuit.parseFields_append, hg, ↓reduceIte]

/-- Roundtrip parsing theorem for pure well-formed multi-output circuits. -/
theorem parseMultiCircuit_encode (M : MultiOutputCircuit)
    (hwf : M.WellFormed) (hpure : M.IsPure) :
    parseMultiCircuit (encodeMultiCircuit M) = some M := by
  simp only [parseMultiCircuit, parseMultiCircuitRaw_encode]
  split_ifs with h
  · rfl
  · exfalso
    apply h
    simp only [Bool.and_eq_true, multiWellFormedB_iff, multiIsPureB_iff]
    exact ⟨hwf, hpure⟩

private theorem parseFields_length_eq :
    ∀ (k : Nat) (xs : Word) (outs : List Nat) (rest : Word),
      OracleCircuit.parseFields k xs = some (outs, rest) → outs.length = k := by
  intro k
  induction k with
  | zero =>
      intro _ outs _ h
      simp only [OracleCircuit.parseFields, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; rfl
  | succ k ih =>
      intro xs outs rest h
      simp only [OracleCircuit.parseFields] at h
      cases hu : OracleCircuit.parseUnary xs with
      | none => rw [hu] at h; cases h
      | some p1 =>
          rw [hu] at h; dsimp only [bind, Option.bind] at h
          cases hf : OracleCircuit.parseFields k p1.2 with
          | none => rw [hf] at h; cases h
          | some p2 =>
              rw [hf] at h; dsimp only [pure, bind, Option.bind] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              rw [List.length_cons, ih p1.2 p2.1 p2.2 hf]

private theorem parseMultiCircuitRaw_outputs_le {xs : Word} {M : MultiOutputCircuit}
    (hp : parseMultiCircuitRaw xs = some M) : M.outputs.length ≤ xs.length := by
  simp only [parseMultiCircuitRaw] at hp
  cases hu1 : OracleCircuit.parseUnary xs with
  | none => rw [hu1] at hp; cases hp
  | some p1 =>
      rw [hu1] at hp; dsimp only at hp
      cases hu2 : OracleCircuit.parseUnary p1.2 with
      | none => rw [hu2] at hp; cases hp
      | some p2 =>
          rw [hu2] at hp; dsimp only at hp
          cases hu3 : OracleCircuit.parseUnary p2.2 with
          | none => rw [hu3] at hp; cases hp
          | some p3 =>
              rw [hu3] at hp; dsimp only at hp
              cases hf : OracleCircuit.parseFields p3.1 p3.2 with
              | none => rw [hf] at hp; cases hp
              | some pf =>
                  rw [hf] at hp; dsimp only at hp
                  cases hg : OracleCircuit.parseGates p2.1 pf.2 with
                  | none => rw [hg] at hp; cases hp
                  | some pg =>
                      rw [hg] at hp; dsimp only at hp
                      split_ifs at hp
                      simp only [Option.some.injEq] at hp; subst hp
                      have hs1 := OracleCircuit.parseUnary_sound xs p1.1 p1.2 hu1
                      have hs2 := OracleCircuit.parseUnary_sound p1.2 p2.1 p2.2 hu2
                      have hs3 := OracleCircuit.parseUnary_sound p2.2 p3.1 p3.2 hu3
                      have hflen : pf.1.length = p3.1 := parseFields_length_eq p3.1 p3.2 pf.1 pf.2 hf
                      have hxs : xs.length = (OracleCircuit.unary p1.1).length +
                          (OracleCircuit.unary p2.1).length + (OracleCircuit.unary p3.1).length +
                          p3.2.length := by
                        rw [hs1, hs2, hs3, List.length_append, List.length_append, List.length_append]; clear * -; omega
                      have hul : (OracleCircuit.unary p3.1).length = p3.1 + 1 := by
                        simp only [OracleCircuit.unary, List.length_append, List.length_replicate, List.length_singleton]
                      change pf.1.length ≤ xs.length
                      clear * - hflen hxs hul; omega

private theorem parseMultiCircuit_eq_some_raw {u : Word} {M : MultiOutputCircuit}
    (hp : parseMultiCircuit u = some M) : parseMultiCircuitRaw u = some M := by
  simp only [parseMultiCircuit] at hp
  cases hpr : parseMultiCircuitRaw u with
  | none => rw [hpr] at hp; cases hp
  | some M' => simp only [hpr] at hp; split_ifs at hp; exact hp

/-- **`AVOID` as a `TotalSearchProblem`:**
Given an encoded pure well-formed stretching `MultiOutputCircuit` (`M.inLen < M.outputs.length`),
find `y ∈ {0,1}^{M.outputs.length}` outside the range of `evalMulti M`.
(Malformed or non-stretching encodings accept `[]`.) -/
def avoidSearchProblem : TotalSearchProblem where
  rel u y :=
    match parseMultiCircuit u with
    | some M =>
        if M.inLen < M.outputs.length then IsAvoidSolution M y else y = []
    | none => y = []
  polyBound := ⟨1, 1, fun u y hy => by
    simp only [Nat.one_mul, Nat.pow_one]
    cases hp : parseMultiCircuit u with
    | none => simp only [hp] at hy; subst hy; simp
    | some M =>
        simp only [hp] at hy
        split_ifs at hy with hlt
        · have hlen := parseMultiCircuitRaw_outputs_le (parseMultiCircuit_eq_some_raw hp)
          rw [hy.1]
          omega
        · subst hy; simp⟩
  total u := by
    cases hp : parseMultiCircuit u with
    | none => exact ⟨[], by simp⟩
    | some M =>
        by_cases hlt : M.inLen < M.outputs.length
        · obtain ⟨y, hy⟩ := avoid_always_has_solution M hlt
          exact ⟨y, by dsimp only; split_ifs; exact hy⟩
        · exact ⟨[], by dsimp only; split_ifs; rfl⟩

private theorem avoidSearchProblem_len_le {u y : Word} (h : avoidSearchProblem.rel u y) :
    y.length ≤ u.length := by
  dsimp only [avoidSearchProblem] at h
  cases hp : parseMultiCircuit u with
  | none => simp only [hp] at h; subst h; simp
  | some M =>
      simp only [hp] at h
      split_ifs at h
      · rw [h.1]; exact parseMultiCircuitRaw_outputs_le (parseMultiCircuit_eq_some_raw hp)
      · subst h; simp

/-- **`dWPHP` (`{0,1}^n → {0,1}^{n+1}`) as a `TotalSearchProblem`:**
Range avoidance on pure well-formed circuits of minimal 1-bit stretch `M.outputs.length = M.inLen + 1`.
On out-of-promise encodings, any witness of length `≤ u.length` is accepted (`[]` suffices for
totality). -/
def dwphpSearchProblem : TotalSearchProblem where
  rel u y :=
    match parseMultiCircuit u with
    | some M =>
        if M.outputs.length = M.inLen + 1 then IsAvoidSolution M y else y.length ≤ u.length
    | none => y.length ≤ u.length
  polyBound := ⟨1, 1, fun u y hy => by
    simp only [Nat.one_mul, Nat.pow_one]
    cases hp : parseMultiCircuit u with
    | none => simp only [hp] at hy; omega
    | some M =>
        simp only [hp] at hy
        split_ifs at hy
        · have hlen := parseMultiCircuitRaw_outputs_le (parseMultiCircuit_eq_some_raw hp)
          rw [hy.1]
          omega
        · omega⟩
  total u := by
    cases hp : parseMultiCircuit u with
    | none => exact ⟨[], by simp⟩
    | some M =>
        by_cases heq : M.outputs.length = M.inLen + 1
        · obtain ⟨y, hy⟩ := avoid_always_has_solution M (show IsStretchingGenerator M by
            change M.inLen < M.outputs.length; omega)
          exact ⟨y, by dsimp only; split_ifs; exact hy⟩
        · exact ⟨[], by dsimp only; split_ifs; simp⟩

/-- On valid `1`-bit-stretching `MultiOutputCircuit` encodings, `dwphpSearchProblem` characterizes
exact `dWPHP` avoiding witnesses. -/
theorem dwphpSearchProblem_spec (M : MultiOutputCircuit)
    (hwf : M.WellFormed) (hpure : M.IsPure) (heq : M.outputs.length = M.inLen + 1) (y : Word) :
    dwphpSearchProblem.rel (encodeMultiCircuit M) y ↔ IsAvoidSolution M y := by
  simp only [dwphpSearchProblem, parseMultiCircuit_encode M hwf hpure, heq, ↓reduceIte]

/-- **Explicit Polynomial-Time Reduction of `dWPHP` (`{0,1}^n → {0,1}^{n+1}`) to `AVOID`:**
Any polynomial-time `AVOID` solver solves `dWPHP` via `(id, sndWord)` directly in `PolyReduces`. -/
theorem dwphp_reduces_to_avoid :
    PolyReduces dwphpSearchProblem.toSearchProblem avoidSearchProblem.toSearchProblem := by
  refine ⟨id, fun _ w => w, polyTimeFn_id, polyTimeFn_snd, fun u w hw => ?_⟩
  have hlen := avoidSearchProblem_len_le hw
  dsimp only [SearchProblem.rel, avoidSearchProblem, dwphpSearchProblem, id] at hw ⊢
  cases hp : parseMultiCircuit u with
  | none => exact hlen
  | some M =>
      simp only [hp] at hw ⊢
      split_ifs with heq
      · have hlt : M.inLen < M.outputs.length := by omega
        split_ifs at hw
        exact hw
      · exact hlen

/-- **Surjectivity Refutation from `dWPHP`/`AVOID`:**
No pure well-formed tuple of `(n + 1)` single-output `n`-variable circuits (and no function
`Fin (2^n) → Fin (2^(n+1))`) can surject onto `{0,1}^{n+1}` or `Fin (2^(n+1))`. -/
theorem dwphp_no_surjection_from_avoid (n : Nat) (cs : List OracleCircuit.Circuit)
    (hclen : cs.length = n + 1)
    (hcs : ∀ c ∈ cs, c.WellFormed ∧ IsPureCircuit c ∧ c.varCount = n) :
    ∃ y : Word, y.length = n + 1 ∧ ∀ x : Word, x.length = n → cs.map (fun c => evalPure c x) ≠ y := by
  let M := dwphpTupleToMultiCircuit n cs
  have hspec := dwphpTupleToMultiCircuit_spec n cs hcs
  have hlt : M.inLen < M.outputs.length := by
    rw [hspec.2.2.1, hspec.2.2.2.1, hclen]; omega
  obtain ⟨y, hy⟩ := avoid_always_has_solution M hlt
  have hy_iff := (dwphpTupleToMultiCircuit_avoid_iff n cs hcs y).mp hy
  exact ⟨y, by rw [← hclen]; exact hy_iff.1, hy_iff.2⟩

/-- Choice-free `dWPHP` surjection refutation on finite types `Fin (2^n) → Fin (2^(n+1))`. -/
theorem dwphp_fin_no_surjection (n : Nat) (f : Fin (2 ^ n) → Fin (2 ^ (n + 1))) :
    ¬ Function.Surjective f := by
  intro hsurj
  let img := (List.finRange (2 ^ n)).map f
  have hlt : img.length < (List.finRange (2 ^ (n + 1))).length := by
    simp only [img, List.length_map, List.length_finRange]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)
  obtain ⟨y, _, hy_not⟩ :=
    ConstructiveKarpLipton.exists_not_mem_of_nodup_length_lt (List.nodup_finRange (2 ^ (n + 1))) hlt
  obtain ⟨x, rfl⟩ := hsurj y
  exact hy_not (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩)

end Part1_KortenAvoid

/-! ## Part 2: Intuitionistic Unprovability of Circuit Size Bounds (`ECCC TR24-083` Bridge)

Chen–Li–Oliveira (`ECCC TR24-083`) show that proving `SAT ∉ SIZE(n^k)` in intuitionistic bounded
arithmetic (`IS¹₂` / `Heyting`) is fundamentally stronger than classical unprovability-free counting
or non-constructive existence: any intuitionistic `∀ C ∃ x` proof must extract a **uniform
polynomial-time refuter** finding counterexamples `x = f(C)` on demand. We formalize:
1. **Witness Extraction (`intuitionistic_circuit_bound_extracts_refuter`,
   `heyting_numerical_circuit_bound_extracts_witness`):** Any `IS¹₂`/constructive proof of a
   `SIZE(S(n))` lower bound for `L` yields `InFP (circuitRefuteSearch L S)`, and in
   `StandardRoot.Heyting`, `HeytingKleeneSlash.heyting_numerical_existence` extracts a standard
   counterexample numeral per circuit code.
2. **Collapse to `AVOID` and White-Box `SAT` Refutation
   (`constructive_bound_collapses_to_avoid_and_sat_refuter`):** Compiling uniform `P`-time
   `BinaryMachine`s via `SATCertificate.tableauDAG` turns any `FP` circuit refuter for `SAT` into a
   uniform `FP` refuter against every fixed `P`-time machine, bridging directly to
   `UniformSATRefuter`, `HeytingRefutationLattice.searchNegDeg`, Part 1 `AVOID`, and
   `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`.
3. **Kripke & Search-Lattice Separation (`HardTableWorld`, `hard_table_kripke_separation`,
   `intuitionistic_vs_classical_circuit_bound_separation`):** Exhibits a concrete Kripke
   frame where every classical leaf proves `∀ C_{|C| ≤ S}, ∃ x_{|x|=n}, evalPure C x ≠ f x`
   while intuitionistic `∀ C ∃ x` witnessing fails at the root, alongside `diagSearch`
   (`SearchIdeal`) and `switchedHardTable` (`Heyting` vs. `Peano`). -/

section Part2_IntuitionisticCircuitBounds

open PNP.ConstructiveKarpLipton
open PNP.HeytingRefutationLattice
open PNP.NaturalProofsBarrier
open PNP.UniformSATRefuter

/-! ### Section 2A: Constructive Witness Extraction (`IS¹₂` / `Heyting`) -/

/-- Circuit-refutation search problem `circuitRefuteSearch L S`:
Given `u = pairWord (List.replicate n true) cw` where `OracleCircuit.parse cw = some C`,
`C.varCount = n`, and `cw.length ≤ S n`, find a counterexample `x` of length `n` with
`evalPure C x ≠ L x`. Out-of-promise inputs accept `[]`. -/
private theorem unpairWord_sound {u a b : Word} (h : unpairWord u = some (a, b)) :
    u = pairWord a b := by
  unfold unpairWord at h
  cases hp : SATCertificate.parseUnary u with
  | none => simp [hp] at h
  | some p =>
      rw [hp] at h
      dsimp only at h
      split_ifs at h with hle
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hu := SATCertificate.parseUnary_sound hp
      have hlen : (p.2.take p.1).length = p.1 := List.length_take_of_le hle
      simp only [pairWord, hlen]
      simpa only [List.append_assoc, List.take_append_drop] using hu

/-- Circuit-refutation search problem `circuitRefuteSearch L S`:
Given `u = pairWord (List.replicate n true) (OracleCircuit.encode C)` where `C.WellFormed`,
`C.varCount = n`, and `(OracleCircuit.encode C).length ≤ S n`, find a counterexample `x` of
length `n` with `evalPure C x ≠ L x`. Out-of-promise inputs accept `[]`. -/
def circuitRefuteSearch (L : Word → Bool) (S : Nat → Nat) : SearchProblem where
  rel u x :=
    match unpairWord u with
    | some (nTok, cw) =>
        if nTok = List.replicate nTok.length true then
          match OracleCircuit.parse cw with
          | some C =>
              if cw = OracleCircuit.encode C ∧ C.varCount = nTok.length ∧ cw.length ≤ S nTok.length then
                x.length = nTok.length ∧ evalPure C x ≠ L x
              else x = []
          | none => x = []
        else x = []
    | none => x = []

/-- `circuitRefuteSearch L S` is polynomially witness-bounded (`x.length ≤ u.length`). -/
theorem circuitRefuteSearch_isPolyBounded (L : Word → Bool) (S : Nat → Nat) :
    (circuitRefuteSearch L S).IsPolyBounded := by
  refine ⟨1, 1, fun u x hx => ?_⟩
  simp only [Nat.one_mul, Nat.pow_one]
  dsimp only [circuitRefuteSearch] at hx
  cases hu : unpairWord u with
  | none => rw [hu] at hx; dsimp only at hx; subst hx; exact Nat.zero_le _
  | some p =>
      rw [hu] at hx; dsimp only at hx
      have hup := unpairWord_sound hu
      split_ifs at hx
      · cases hp : OracleCircuit.parse p.2 with
        | none => rw [hp] at hx; dsimp only at hx; subst hx; exact Nat.zero_le _
        | some C =>
            rw [hp] at hx; dsimp only at hx
            split_ifs at hx with hwf
            · have hlen := hx.1; rw [hlen, hup, pairWord_length]; clear * -; omega
            · subst hx; exact Nat.zero_le _
      · subst hx; exact Nat.zero_le _

/-- Specialization of `circuitRefuteSearch` to `SAT` (`L := SATCertificate.satWord`). -/
abbrev satCircuitRefuteSearch (S : Nat → Nat) : SearchProblem :=
  circuitRefuteSearch SATCertificate.satWord S

/-- On valid circuit encodings `(1^n, encode C)` of size `≤ S n`, `circuitRefuteSearch L S`
characterizes counterexample witnesses `x` of length `n` with `evalPure C x ≠ L x`. -/
theorem circuitRefuteSearch_spec (L : Word → Bool) (S : Nat → Nat)
    {n : Nat} {C : OracleCircuit.Circuit} (hwf : C.WellFormed) (hvar : C.varCount = n)
    (hsize : (OracleCircuit.encode C).length ≤ S n) (x : Word) :
    (circuitRefuteSearch L S).rel
        (pairWord (List.replicate n true) (OracleCircuit.encode C)) x ↔
      (x.length = n ∧ evalPure C x ≠ L x) := by
  simp only [circuitRefuteSearch, unpairWord_pairWord, List.length_replicate,
    ↓reduceIte, OracleCircuit.parse_encode C hwf, hvar, hsize, and_self]

/-- An `IS¹₂`-style realizability / Buss-witnessing certificate for the circuit lower bound
`∀ n C, C.WellFormed → C.varCount = n → |encode C| ≤ S n → ∃ x_{|x|=n}, evalPure C x ≠ L x`:
every intuitionistic / `IS¹₂` proof of a bounded `∀ C ∃ x` circuit lower bound yields a `PolyTimeFn`
witnessing function `refuter` extracting counterexamples `x` from `(1^n, encode C)`. -/
structure IS12CircuitBoundWitness (L : Word → Bool) (S : Nat → Nat) where
  refuter : Word → Word
  polyTime : PolyTimeFn refuter
  out_spec : ∀ {n : Nat} {C : OracleCircuit.Circuit},
    C.WellFormed → C.varCount = n → (OracleCircuit.encode C).length ≤ S n →
    let x := refuter (pairWord (List.replicate n true) (OracleCircuit.encode C))
    x.length = n ∧ evalPure C x ≠ L x

/-- **Constructive Circuit-Bound Witness Extraction:**
Any `IS¹₂` / constructive proof of `∀ C_{|C|≤S(n)}, ∃ x_{|x|=n}, evalPure C x ≠ L x`
extracts an explicit polynomial-time circuit refuter placing `circuitRefuteSearch L S` in `FP`. -/
theorem intuitionistic_circuit_bound_extracts_refuter (L : Word → Bool) (S : Nat → Nat)
    (hIS : IS12CircuitBoundWitness L S)
    (hnorm : ∀ u : Word,
      (¬ ∃ n C, C.WellFormed ∧ C.varCount = n ∧ (OracleCircuit.encode C).length ≤ S n ∧
        u = pairWord (List.replicate n true) (OracleCircuit.encode C)) →
      hIS.refuter u = []) :
    InFP (circuitRefuteSearch L S) ∧
    (∀ {n : Nat} {C : OracleCircuit.Circuit},
      C.WellFormed → C.varCount = n → (OracleCircuit.encode C).length ≤ S n →
      let x := hIS.refuter (pairWord (List.replicate n true) (OracleCircuit.encode C))
      x.length = n ∧ evalPure C x ≠ L x) := by
  refine ⟨⟨hIS.refuter, hIS.polyTime, fun u => ?_⟩, fun hwf hvar hsize => hIS.out_spec hwf hvar hsize⟩
  dsimp only [circuitRefuteSearch]
  cases hu : unpairWord u with
  | none =>
      exact hnorm u fun ⟨n, C, _, _, _, heq⟩ => by rw [heq, unpairWord_pairWord] at hu; cases hu
  | some p =>
      rcases p with ⟨nTok, cw⟩
      dsimp only
      have hup := unpairWord_sound hu
      split_ifs with hrep
      · cases hp : OracleCircuit.parse cw with
        | none =>
            dsimp only
            exact hnorm u fun ⟨n, C, hwf, _, _, heq⟩ => by
              rw [heq, unpairWord_pairWord] at hu
              simp only [Option.some.injEq, Prod.mk.injEq] at hu
              rw [← hu.2, OracleCircuit.parse_encode C hwf] at hp
              cases hp
        | some C =>
            dsimp only
            split_ifs with hcond
            · rcases hcond with ⟨hcw, hvar, hsize⟩
              have hwf := OracleCircuit.parse_wellFormed cw C hp
              have hu_eq : u = pairWord (List.replicate nTok.length true) (OracleCircuit.encode C) := by
                rw [hup, hcw]
                conv_lhs => rw [hrep]
              rw [hu_eq]
              simpa only [List.length_replicate] using hIS.out_spec hwf hvar (hcw ▸ hsize)
            · exact hnorm u fun ⟨n, C', hwf', hvar', hsize', heq⟩ => by
                rw [heq, unpairWord_pairWord] at hu
                simp only [Option.some.injEq, Prod.mk.injEq] at hu
                rcases hu with ⟨rfl, rfl⟩
                rw [OracleCircuit.parse_encode C' hwf'] at hp
                simp only [Option.some.injEq] at hp
                subst hp
                exact hcond ⟨rfl, by simpa only [List.length_replicate] using hvar',
                  by simpa only [List.length_replicate] using hsize'⟩
      · exact hnorm u fun ⟨n, C', _, _, _, heq⟩ => by
          rw [heq, unpairWord_pairWord] at hu
          simp only [Option.some.injEq, Prod.mk.injEq] at hu
          rw [← hu.1, List.length_replicate] at hrep
          exact hrep rfl

section ArithmeticWitnessBridge

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Arithmetized `Heyting` Numerical Existence Extraction (`HeytingKleeneSlash`):**
Whenever intuitionistic arithmetic (`StandardRoot.Heyting`) proves a circuit-counterexample claim
`∃ x, Counterexample(n, c, x)` for concrete circuit index `c`, Kleene slash soundness extracts a
standard natural number `x : Nat` whose counterexample property is provable in `Heyting`. -/
theorem heyting_numerical_circuit_bound_extracts_witness
    (A : Semisentenceᵢ ℒₒᵣ 1)
    (hHey : StandardRoot.Heyting ⊢ ∃¹ A) :
    ∃ x : Nat, StandardRoot.Heyting ⊢ A/[(↑x : ClosedTerm ℒₒᵣ)] :=
  HeytingKleeneSlash.heyting_numerical_existence A hHey

end ArithmeticWitnessBridge

/-! ### Section 2B: Collapse to `AVOID`, White-Box `SAT` Refutation, and Natural Proofs -/

/-- **White-Box Collapse of Constructive Circuit Lower Bounds:**
1. **White-Box `SAT` Refutation of Any Fixed `P`-Time `BinaryMachine`:** By `inP_implies_inPPoly`,
   any `SATCertificate.InP M` predicate compiles into well-formed slice circuits `Cₙ` of size
   `≤ c₀ * (n + 1) ^ k₀`; hence whenever `S` dominates `(c₀, k₀)` from `n₀` onward, any
   `InFP (satCircuitRefuteSearch S)` refuter `f` computes explicit counterexamples `xₙ` (`|xₙ| = n`,
   `M xₙ ≠ SATCertificate.satWord xₙ`) on `(1^n, encode Cₙ)` (and refutes `SATCertificate.InP satWord`
   whenever `S` dominates every polynomial).
2. **`UniformSATRefuter` & Heyting Lattice Bridge (`searchNegDeg`):** By `satRefute_embeds_gst_refuter`,
   any coded clocked algorithm with local defect embeds into `searchNegDeg d satDecisionSearch.toSearchProblem`
   with `gst_self_reduction_refuter` producing `y ∈ gstRefuterCandidates w m` refuting `w`.
3. **Korten `AVOID` & Natural Proofs Bridge:** Solving `AVOID` in `FP` on `universalTTGen` yields
   an `ExpTimeFn` hard truth-table family (`avoid_in_fp_iff_explicit_hard_truth_table`), while any
   dense `P`-constructive property useful against `SIZE(S)` contradicts `PRFSecure` ensembles via
   `razborov_rudich_natural_proofs_barrier`. -/
theorem constructive_bound_collapses_to_avoid_and_sat_refuter
    {S : Nat → Nat} (hRef : InFP (satCircuitRefuteSearch S))
    (hS_superpoly : ∀ c₀ k₀ : Nat, ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → c₀ * (n + 1) ^ k₀ ≤ S n) :
    (∀ M : Word → Bool, SATCertificate.InP M →
      ∃ (c₀ k₀ n₀ : Nat) (f : Word → Word), PolyTimeFn f ∧
        ∀ n : Nat, n₀ ≤ n → ∃ C : OracleCircuit.Circuit,
          C.WellFormed ∧ C.varCount = n ∧ (OracleCircuit.encode C).length ≤ c₀ * (n + 1) ^ k₀ ∧
          (∀ z : Word, z.length = n → evalPure C z = M z) ∧
          let x := f (pairWord (List.replicate n true) (OracleCircuit.encode C))
          x.length = n ∧ M x ≠ SATCertificate.satWord x) ∧
    ¬ SATCertificate.InP SATCertificate.satWord ∧
    (∀ w m : Nat, (∃ xs : Word, xs.length = m ∧ UniformSATRefuter.hasLocalDefect w xs = true) →
      ∃ d M_w,
        HeytingRefutationLattice.isWellFormedImplCand M_w = true ∧
        (∀ y : Word, (searchNegDeg d satDecisionSearch.toSearchProblem).rel M_w (pairWord y []) ↔
          CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ∧
        ∃ y ∈ UniformSATRefuter.gstRefuterCandidates w m,
          y.length ≤ (UniformSATRefuter.defectFormulaWord w m).length ∧
          CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ∧
    (∀ s : Nat → Nat, (∀ m : Nat, 1 ≤ s m) →
      ((∃ f : Word → Word, PolyTimeFn f ∧
        ∀ m : Nat, RangeAvoidanceAndNktAsymmetry.IsAvoidSolution
          (RangeAvoidanceAndNktAsymmetry.universalTTGen m (s m)) (f (ttAvoidInput m))) ↔
      (∃ T : Word → Word, ExpTimeFn T ∧
        ∀ m : Nat, (T (List.replicate m true)).length = 2 ^ m ∧
          ¬ ∃ C : OracleCircuit.Circuit,
            RangeAvoidanceAndNktAsymmetry.IsPureCircuit C ∧ C.WellFormed ∧ C.varCount = m ∧
              C.gates.length ≤ s m ∧ circuitTable m C = T (List.replicate m true)))) ∧
      (∀ {invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) := by
  have hRefuteAny : ∀ M : Word → Bool, SATCertificate.InP M →
      ∃ (c₀ k₀ n₀ : Nat) (f : Word → Word), PolyTimeFn f ∧
        ∀ n : Nat, n₀ ≤ n → ∃ C : OracleCircuit.Circuit,
          C.WellFormed ∧ C.varCount = n ∧ (OracleCircuit.encode C).length ≤ c₀ * (n + 1) ^ k₀ ∧
          (∀ z : Word, z.length = n → evalPure C z = M z) ∧
          let x := f (pairWord (List.replicate n true) (OracleCircuit.encode C))
          x.length = n ∧ M x ≠ SATCertificate.satWord x := by
    intro M hM
    rcases hRef with ⟨f, hf, hsol⟩
    obtain ⟨c₀, k₀, hPoly⟩ := inP_implies_inPPoly hM
    obtain ⟨n₀, hn₀⟩ := hS_superpoly c₀ k₀
    refine ⟨c₀, k₀, n₀, f, hf, fun n hn => ?_⟩
    obtain ⟨C, hc_len, hc_wf, hc_var, hc_eval⟩ := hPoly n
    have hrel := hsol (pairWord (List.replicate n true) (OracleCircuit.encode C))
    rw [circuitRefuteSearch_spec SATCertificate.satWord S hc_wf hc_var (le_trans hc_len (hn₀ n hn))] at hrel
    rcases hrel with ⟨hxlen, hne⟩
    refine ⟨C, hc_wf, hc_var, hc_len, hc_eval, hxlen, ?_⟩
    rw [← hc_eval _ hxlen]
    exact hne
  refine ⟨hRefuteAny, fun hSAT => ?_, ?_, ?_⟩
  · obtain ⟨_, _, n₀, f, _, hbad⟩ := hRefuteAny SATCertificate.satWord hSAT
    obtain ⟨C, _, _, _, _, _, hne⟩ := hbad n₀ (le_refl n₀)
    exact hne rfl
  · intro w m hdef
    obtain ⟨d, M_w, hwf, hrel, hgst⟩ := satRefute_embeds_gst_refuter w
    obtain ⟨y, hy_mem, hy_len, hne, _⟩ := hgst m hdef
    exact ⟨d, M_w, hwf, hrel, y, hy_mem, hy_len, hne⟩
  · refine ⟨fun s hs => avoid_in_fp_iff_explicit_hard_truth_table s hs, ?_⟩
    intro invDenom F hSec P
    exact razborov_rudich_natural_proofs_barrier F hSec P

/-! ### Section 2C: Choice-Free Kripke Model Separating Classical vs. Intuitionistic Bounds -/

/-- Flip bit `idx` of binary word `w` (used for the `2 ^ (2 ^ n - 1)` involution count). -/
def toggleBit (idx : Nat) (w : Word) : Word :=
  w.set idx (!w[idx]?.getD false)

/-- Bit-flipping preserves word length. -/
@[simp] theorem toggleBit_length (idx : Nat) (w : Word) :
    (toggleBit idx w).length = w.length :=
  List.length_set

private theorem toggleBit_involutive {idx : Nat} {w : Word} (hidx : idx < w.length) :
    toggleBit idx (toggleBit idx w) = w := by
  let b0 := !w[idx]?.getD false
  let w1 := List.set w idx b0
  have h1 : w1[idx]? = some b0 := List.getElem?_set_self hidx
  have hfold : toggleBit idx (toggleBit idx w) = List.set w1 idx (!w1[idx]?.getD false) := rfl
  rw [hfold, h1, Option.getD_some]
  simp only [w1, b0, Bool.not_not, List.set_set]
  apply List.ext_getElem
  · simp
  · intro i hi _
    by_cases h : i = idx
    · subst h; rw [List.getElem_set_self (by simpa only [List.length_set] using hidx)]
      simp only [List.getElem?_eq_getElem hidx, Option.getD_some]
    · rw [List.getElem_set_ne (Ne.symm h)]

private theorem wordPos_lt_of_mem :
    ∀ (ws : List Word) (z : Word), z ∈ ws → wordPos ws z < ws.length
  | [], _, hz => absurd hz (by simp)
  | w :: ws, z, hz => by
      simp only [List.mem_cons] at hz
      simp only [wordPos, List.length_cons]
      split_ifs with h
      · exact Nat.zero_lt_succ _
      · rcases hz with rfl | hmem
        · exact absurd rfl h
        · exact Nat.succ_lt_succ (wordPos_lt_of_mem ws z hmem)

private theorem wordIndex_lt_two_pow {n : Nat} {z : Word} (hz : z.length = n) :
    wordIndex n z < 2 ^ n := by
  have hmem : z ∈ wordsOfLen n := (mem_wordsOfLen_iff n z).mpr hz
  unfold wordIndex
  simpa only [wordsOfLen_length] using wordPos_lt_of_mem (wordsOfLen n) z hmem

private theorem evalTable_toggleBit {n : Nat} {T x₀ : Word} (hT : T.length = 2 ^ n)
    (hx : x₀.length = n) :
    evalTable n (toggleBit (wordIndex n x₀) T) x₀ = !evalTable n T x₀ := by
  have hidx : wordIndex n x₀ < T.length := hT ▸ wordIndex_lt_two_pow hx
  simp only [evalTable, hx, ↓reduceIte, OracleCircuit.lookup, toggleBit,
    List.getElem?_set_self hidx, Option.getD_some]

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ a ∈ l₁, a ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
      have ha_mem : a ∈ l₂ := hsub a (by simp)
      have ha_not : a ∉ t := (List.nodup_cons.mp hnd).1
      have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
      have ht_sub : ∀ x ∈ t, x ∈ l₂.erase a := by
        intro x hx
        have hx2 : x ∈ l₂ := hsub x (by simp [hx])
        have hne : x ≠ a := fun heq => ha_not (heq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr hx2
      have hrec := nodup_length_le_of_subset t (l₂.erase a) ht_nd ht_sub
      have herase : (l₂.erase a).length = l₂.length - 1 := List.length_erase_of_mem ha_mem
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha_mem
      simp only [List.length_cons]
      omega

private theorem filter_length_add_not {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | a :: t => by
      have ih := filter_length_add_not p t
      cases hpa : p a <;> simp only [List.filter_cons, hpa, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- **Hard Truth-Table Density Lemma:**
Whenever `S + 2 ≤ 2 ^ n`, for EVERY input `x₀` of length `n` and EVERY bit `b : Bool`, there
exists a truth table `T ∈ wordsOfLen (2 ^ n)` escaping `coveredTables n S` (`¬HasCircuitOfBitSize`)
while satisfying `evalTable n T x₀ = b`. -/
theorem exists_hard_table_with_bit {n S : Nat} (hS : S + 2 ≤ 2 ^ n)
    {x₀ : Word} (hx₀ : x₀.length = n) (b : Bool) :
    ∃ T : Word, T.length = 2 ^ n ∧ ¬HasCircuitOfBitSize (evalTable n T) n S ∧
      evalTable n T x₀ = b := by
  let all := wordsOfLen (2 ^ n)
  let p : Word → Bool := fun T => evalTable n T x₀ == b
  let agree := all.filter p
  let disagree := all.filter (fun T => !p T)
  have hall_nd : all.Nodup := wordsOfLen_nodup (2 ^ n)
  have hag_nd : agree.Nodup := hall_nd.filter p
  have hdis_nd : disagree.Nodup := hall_nd.filter _
  let f : Word → Word := toggleBit (wordIndex n x₀)
  have hf_inj : ∀ {T₁ T₂ : Word}, T₁.length = 2 ^ n → T₂.length = 2 ^ n →
      f T₁ = f T₂ → T₁ = T₂ := by
    intro T₁ T₂ h1 h2 heq
    have hidx1 : wordIndex n x₀ < T₁.length := h1 ▸ wordIndex_lt_two_pow hx₀
    have hidx2 : wordIndex n x₀ < T₂.length := h2 ▸ wordIndex_lt_two_pow hx₀
    calc T₁ = f (f T₁) := (toggleBit_involutive hidx1).symm
      _ = f (f T₂) := congrArg f heq
      _ = T₂ := toggleBit_involutive hidx2
  have hf_map_nodup : ∀ (l : List Word), l.Nodup → (∀ T ∈ l, T.length = 2 ^ n) →
      (l.map f).Nodup := by
    intro l hnd hl
    induction l with
    | nil => exact List.nodup_nil
    | cons a t ih =>
        simp only [List.map_cons, List.nodup_cons]
        obtain ⟨ha_not, ht_nd⟩ := List.nodup_cons.mp hnd
        refine ⟨?_, ih ht_nd fun T hT => hl T (List.mem_cons_of_mem a hT)⟩
        intro ha_mem
        rcases List.mem_map.mp ha_mem with ⟨u, hu, heq⟩
        exact ha_not (hf_inj (hl u (List.mem_cons_of_mem a hu)) (hl a List.mem_cons_self) heq ▸ hu)
  have hhalf : ∀ (src dst : List Word) (q r : Word → Bool),
      src = all.filter q → dst = all.filter r → src.Nodup →
      (∀ T, T.length = 2 ^ n → q T = true → r (f T) = true) → src.length ≤ dst.length := by
    intro src dst q r hsrc hdst hnd hqr
    have hslen : ∀ T ∈ src, T.length = 2 ^ n := fun T hT =>
      (mem_wordsOfLen_iff _ _).mp (List.mem_filter.mp (hsrc ▸ hT)).1
    rw [← List.length_map (f := f)]
    refine nodup_length_le_of_subset (src.map f) dst (hf_map_nodup src hnd hslen) ?_
    intro w hw
    rcases List.mem_map.mp hw with ⟨T, hT, rfl⟩
    obtain ⟨hT_all, hT_q⟩ := List.mem_filter.mp (hsrc ▸ hT)
    have hT_len := (mem_wordsOfLen_iff _ _).mp hT_all
    rw [hdst]
    exact List.mem_filter.mpr ⟨(mem_wordsOfLen_iff _ _).mpr
      (by simp only [f, toggleBit_length, hT_len]), hqr T hT_len hT_q⟩
  have hag_to_dis := hhalf agree disagree p (fun T => !p T) rfl rfl hag_nd fun T hT hTp => by
    simp only [p, f, evalTable_toggleBit hT hx₀]
    simp only [p, beq_iff_eq] at hTp; rw [hTp]; cases b <;> rfl
  have hdis_to_ag := hhalf disagree agree (fun T => !p T) p rfl rfl hdis_nd fun T hT hTp => by
    simp only [p, f, evalTable_toggleBit hT hx₀]
    simp only [p, Bool.not_eq_true', beq_eq_false_iff_ne] at hTp
    cases ht : evalTable n T x₀ <;> cases hb : b <;>
      first | rfl | exact absurd (ht.trans hb.symm) hTp
  have hsum : agree.length + disagree.length = 2 ^ (2 ^ n) := by
    have h := filter_length_add_not p all; rwa [wordsOfLen_length] at h
  have h2pow : 2 ^ (2 ^ n) = 2 * 2 ^ (2 ^ n - 1) := by
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ 2 (Nat.succ_pos 1)
    conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.pow_succ, Nat.mul_comm]
  have hag_eq : agree.length = 2 ^ (2 ^ n - 1) := by clear * - hag_to_dis hdis_to_ag hsum h2pow; omega
  have hcov_lt : (coveredTables n S).length < agree.length := by
    have h1 := coveredTables_length_lt n S
    have h2 : 2 ^ (S + 1) ≤ 2 ^ (2 ^ n - 1) := Nat.pow_le_pow_right (Nat.succ_pos 1) (by clear * - hS; omega)
    clear * - h1 h2 hag_eq; omega
  obtain ⟨T, hT_ag, hT_not⟩ := exists_not_mem_of_nodup_length_lt hag_nd hcov_lt
  obtain ⟨hT_all, hT_p⟩ := List.mem_filter.mp hT_ag
  have hT_len : T.length = 2 ^ n := (mem_wordsOfLen_iff _ _).mp hT_all
  have hT_bit : evalTable n T x₀ = b := by simpa only [p, beq_iff_eq] using hT_p
  refine ⟨T, hT_len, ?_, hT_bit⟩
  rintro ⟨C, hc_len, hc_wf, hc_var, hc_comp⟩
  apply hT_not
  rw [mem_coveredTables_iff n S T]
  refine ⟨C, hc_len, hc_wf, hc_var, ?_⟩
  rw [circuitTable, ← map_evalTable_eq_of_length hT_len]
  exact List.map_congr_left fun z hz => hc_comp z ((mem_wordsOfLen_iff n z).mp hz)

/-- World of the Kripke countermodel `HardTableWorld n S`:
a single root world `root` extended by every genuinely hard truth table `leaf T`. -/
inductive HardTableWorld (n S : Nat) : Type
  | root
  | leaf (T : Word) (hlen : T.length = 2 ^ n) (hhard : ¬HasCircuitOfBitSize (evalTable n T) n S)

/-- Accessibility order on `HardTableWorld`: `root` accesses all worlds; leaves are maximal. -/
def HardTableWorld.le {n S : Nat} : HardTableWorld n S → HardTableWorld n S → Prop
  | .root, _ => True
  | .leaf T₁ _ _, .leaf T₂ _ _ => T₁ = T₂
  | .leaf _ _ _, .root => False

/-- Kripke forcing relation on `HardTableWorld`: at `root`, no input bit of the unknown hard
oracle is forced; at each leaf `leaf T`, bit `x` is forced to `evalTable n T x`. -/
def hardWorldForcesBit {n S : Nat} : HardTableWorld n S → Word → Bool → Prop
  | .root, _, _ => False
  | .leaf T _ _, x, b => evalTable n T x = b

private theorem exists_leaf_disagreement {n S : Nat} {T : Word}
    (hT_hard : ¬HasCircuitOfBitSize (evalTable n T) n S)
    {C : OracleCircuit.Circuit} (hc_wf : C.WellFormed) (hc_var : C.varCount = n)
    (hc_len : (OracleCircuit.encode C).length ≤ S) :
    ∃ x : Word, x.length = n ∧ evalTable n T x ≠ evalPure C x := by
  cases hfind : (wordsOfLen n).find? (fun z => evalPure C z != evalTable n T z) with
  | some x =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred : (evalPure C x != evalTable n T x) = true :=
        List.find?_some (p := fun z => evalPure C z != evalTable n T z) hfind
      exact ⟨x, (mem_wordsOfLen_iff n x).mp hmem,
        fun heq => by simp [heq] at hpred⟩
  | none =>
      exfalso
      apply hT_hard
      refine ⟨C, hc_len, hc_wf, hc_var, fun z hz => ?_⟩
      have hmem := (mem_wordsOfLen_iff n z).mpr hz
      have hnone := List.find?_eq_none.mp hfind z hmem
      simpa only [bne_iff_ne, not_not] using hnone

/-- **Concrete Kripke Countermodel Separation (`ECCC TR24-083`):**
Whenever `S + 2 ≤ 2 ^ n`:
- *Classical / leaf validity:* At every leaf `w = leaf T ...`, every well-formed circuit `C` of
  bit-size `≤ S` (`C.varCount = n`) fails to force `(evalPure C x)` at some `x` of length `n`.
- *Double-negation forcing at root:* From every `w ≥ root`, some accessible `w' ≥ w` forces
  a counterexample `x` (`hardWorldForcesBit w' x (!evalPure C x)`).
- *Failure of intuitionistic `∀ C ∃ x` witnessing at root:* For every well-formed `C` of size `≤ S`
  (`C.varCount = n`), no `x` of length `n` can force `!evalPure C x` across all leaves above `root`. -/
theorem hard_table_kripke_separation (n S : Nat) (hS : S + 2 ≤ 2 ^ n) :
    (∀ (w : HardTableWorld n S), w ≠ .root →
      ∀ C : OracleCircuit.Circuit, C.WellFormed → C.varCount = n →
        (OracleCircuit.encode C).length ≤ S →
        ∃ x : Word, x.length = n ∧ ¬hardWorldForcesBit w x (evalPure C x)) ∧
    (∀ (w : HardTableWorld n S), HardTableWorld.le .root w →
      ∀ C : OracleCircuit.Circuit, C.WellFormed → C.varCount = n →
        (OracleCircuit.encode C).length ≤ S →
        ∃ w' : HardTableWorld n S, HardTableWorld.le w w' ∧
          ∃ x : Word, x.length = n ∧ hardWorldForcesBit w' x (!evalPure C x)) ∧
    (∀ C : OracleCircuit.Circuit, C.WellFormed → C.varCount = n →
      (OracleCircuit.encode C).length ≤ S →
      ¬ ∃ x : Word, x.length = n ∧ ∀ w' : HardTableWorld n S, HardTableWorld.le .root w' →
        hardWorldForcesBit w' x (!evalPure C x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hwne C hc_wf hc_var hc_len
    cases w with
    | root => exact absurd rfl hwne
    | leaf T _hT_len hT_hard =>
        obtain ⟨x, hx, hne⟩ := exists_leaf_disagreement hT_hard hc_wf hc_var hc_len
        exact ⟨x, hx, fun h => hne h⟩
  · intro w _ C hc_wf hc_var hc_len
    cases w with
    | root =>
        obtain ⟨T, hT_len, hT_hard, hT_bit⟩ :=
          exists_hard_table_with_bit hS (List.length_replicate (a := false) (n := n))
            (!evalPure C (List.replicate n false))
        exact ⟨.leaf T hT_len hT_hard, trivial, List.replicate n false, List.length_replicate, hT_bit⟩
    | leaf T hT_len hT_hard =>
        obtain ⟨x, hx, hne⟩ := exists_leaf_disagreement hT_hard hc_wf hc_var hc_len
        refine ⟨.leaf T hT_len hT_hard, rfl, x, hx, ?_⟩
        simp only [hardWorldForcesBit]
        cases hev : evalPure C x with
        | false =>
            cases ht : evalTable n T x with
            | false => exact absurd (ht.trans hev.symm) hne
            | true => rfl
        | true =>
            cases ht : evalTable n T x with
            | false => rfl
            | true => exact absurd (ht.trans hev.symm) hne
  · intro C _ _ _ ⟨x, hx, hforce⟩
    obtain ⟨T, hT_len, hT_hard, hT_bit⟩ := exists_hard_table_with_bit hS hx (evalPure C x)
    have hf := hforce (.leaf T hT_len hT_hard) trivial
    simp only [hardWorldForcesBit] at hf
    rw [hT_bit] at hf
    cases hev : evalPure C x <;> simp [hev] at hf

/-- **Combined Intuitionistic vs. Classical Circuit-Bound Separation (`ECCC TR24-083`):**
Unites the concrete Kripke countermodel separation (`hard_table_kripke_separation`) with
failure of LEM and refutation hardness in `SearchIdeal` (`diagSearch`, `lem_fails_on_search_lattice`). -/
theorem intuitionistic_vs_classical_circuit_bound_separation :
    (∀ (n S : Nat), S + 2 ≤ 2 ^ n →
      (∀ (w : HardTableWorld n S), w ≠ .root →
        ∀ C : OracleCircuit.Circuit, C.WellFormed → C.varCount = n →
          (OracleCircuit.encode C).length ≤ S →
          ∃ x : Word, x.length = n ∧ ¬hardWorldForcesBit w x (evalPure C x)) ∧
      (∀ (w : HardTableWorld n S), HardTableWorld.le .root w →
        ∀ C : OracleCircuit.Circuit, C.WellFormed → C.varCount = n →
          (OracleCircuit.encode C).length ≤ S →
          ∃ w' : HardTableWorld n S, HardTableWorld.le w w' ∧
            ∃ x : Word, x.length = n ∧ hardWorldForcesBit w' x (!evalPure C x)) ∧
      (∀ C : OracleCircuit.Circuit, C.WellFormed → C.varCount = n →
        (OracleCircuit.encode C).length ≤ S →
        ¬ ∃ x : Word, x.length = n ∧ ∀ w' : HardTableWorld n S, HardTableWorld.le .root w' →
          hardWorldForcesBit w' x (!evalPure C x))) ∧
    (evalIPCOnSearch (.atom 0 ⋎ ∼(.atom 0)) (fun _ => diagSearch.toSearchProblem) ≠ ⊤ ∧
      ¬ InFP diagSearch.toSearchProblem ∧
      ∀ d : Nat, 1 ≤ d → ¬ InFP (searchNegDeg d diagSearch.toSearchProblem)) :=
  ⟨hard_table_kripke_separation,
    lem_fails_on_search_lattice, diagSearch_not_inFP, diagSearch_negDeg_not_inFP⟩

section SwitchedArithmeticBridge

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Consistency-Switched Arithmetic Separation (`Peano` vs. `StandardRoot.Heyting`):**
Separates classical semantic hardness of `switchedHardTable` in `ℕ` from unprovability of its
consistency guard in both `Peano` and `StandardRoot.Heyting`. -/
theorem switched_hard_table_heyting_vs_peano_separation
    [Entailment.Consistent Peano] :
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
      ¬HasCircuitOfBitSize (evalTable n (switchedHardTable n S)) n S) ∧
    (Peano ⊬ switchedGuardASTSentence) ∧
    (StandardRoot.Heyting ⊬ StandardRoot.intuitionisticReading switchedGuardASTSentence) := by
  have hnat := switchedHardTable_genuinely_hard_in_nat
  have hpa := pa_cannot_prove_no_contradiction_trigger
  exact ⟨fun n S hS => hnat.2.2 n S hS, hpa.2.1,
    HAClassicalEmbedding.heyting_unprovable_of_pa_unprovable hpa.2.1⟩

end SwitchedArithmeticBridge

end Part2_IntuitionisticCircuitBounds

end PNP.AvoidAndIntuitionisticBounds
