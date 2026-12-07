import PNP.SATTimeSpaceTradeoff
import PNP.WindowCollapseAndMetaComplexity
import PNP.ParallelKtAndWeakProofBarrier
import PNP.AC0ParityLowerBound

/-!
# Range Avoidance (`AVOID`), Nondeterministic Levin Complexity `nKt` Asymmetry, and Top-Down `AC^0`

Formalizes three self-contained developments in explicit circuit lower bounds, meta-complexity,
and constant-depth circuit complexity strictly within `[propext, Quot.sound]`:
- **Section 1 (Range Avoidance & Time–Space–Alternation Plasticity):** Explicit Range Avoidance
  (`AVOID`), constructive pigeonhole totality (`avoid_always_has_solution`), Korten (2021) universal
  truth-table stretching generators (`avoid_solver_implies_explicit_hard_truth_table`), and the
  Li–Tell (`ECCC TR26-233` Rev #1) Time–Space–Alternation Plasticity bridge
  (`plasticity_time_to_space_alternation_tradeoff`, `avoid_hardness_vs_time_space_plasticity`).
- **Section 2 (Nondeterministic Levin Complexity `nKt` & Symmetry-of-Information Asymmetry):**
  Concrete `DetProg`-based `Kt` and `nKt` (Goldberg–Hu–Lu–Lyu–Oliveira `ECCC TR26-290`),
  extending `WindowCollapseAndMetaComplexity` and wiring to `ParallelKtAndWeakProofBarrier`.
- **Section 3 (Pure Top-Down `AC^0` Parity Lower Bounds):** Korten's top-down `AC^0` Parity lower
  bounds (`ECCC TR26-221` / `HJP95` / `PPZ99`) via Pajor's lemma and `M`-limit mirror sets without
  Razborov–Smolensky `F_3` polynomials, contrasted with `AC0ParityLowerBound`, plus unified synthesis.
-/

namespace PNP.RangeAvoidanceAndNktAsymmetry

open PNP

/-!
## Section 1: Range Avoidance (`AVOID`), Korten Truth-Table Reduction, and Li–Tell Plasticity
-/

section L13a

/-- Binary input word type, aliasing `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-- Pure (oracle-free) gate predicate on `PNP.OracleCircuit.Gate`. -/
def isPureGate : PNP.OracleCircuit.Gate → Bool
  | .oracle _ => false
  | _ => true

/-- Pure (oracle-free) single-output Boolean circuit. -/
def IsPureCircuit (C : PNP.OracleCircuit.Circuit) : Prop :=
  ∀ g ∈ C.gates, isPureGate g = true

/-- Multi-output Boolean circuit over `PNP.OracleCircuit.Gate`. -/
structure MultiOutputCircuit where
  inLen : Nat
  gates : List PNP.OracleCircuit.Gate
  outputs : List Nat

/-- Well-formedness for a multi-output circuit: all gates and output indices are in range. -/
def MultiOutputCircuit.WellFormed (G : MultiOutputCircuit) : Prop :=
  (∀ (i : Nat), (hi : i < G.gates.length) →
    PNP.OracleCircuit.Gate.valid G.inLen i G.gates[i] = true) ∧
  (∀ o ∈ G.outputs, o < G.gates.length)

/-- Oracle-free condition for a multi-output circuit. -/
def MultiOutputCircuit.IsPure (G : MultiOutputCircuit) : Prop :=
  ∀ g ∈ G.gates, isPureGate g = true

/-- Evaluate gate index `o` of a gate list under `emptyOracle` on input `x`. -/
def evalPureAt (gs : List PNP.OracleCircuit.Gate) (x : Word) (o : Nat) : Bool :=
  PNP.OracleCircuit.lookup
    (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x gs []) o

/-- Evaluate a multi-output circuit `G` on input `x` to a bitstring of length `G.outputs.length`. -/
def evalMulti (G : MultiOutputCircuit) (x : Word) : Word :=
  G.outputs.map (evalPureAt G.gates x)

/-- `evalMulti G x` has length `G.outputs.length`. -/
@[simp] theorem evalMulti_length (G : MultiOutputCircuit) (x : Word) :
    (evalMulti G x).length = G.outputs.length := by
  simp [evalMulti]

/-- A multi-output circuit is stretching if its output length strictly exceeds its input length. -/
def IsStretchingGenerator (G : MultiOutputCircuit) : Prop :=
  G.inLen < G.outputs.length

/-- `y` is a Range Avoidance (`AVOID`) witness for `G` if `y` has output length `G.outputs.length`
and lies outside the image of `evalMulti G` on `{0,1}^{G.inLen}`. -/
def IsAvoidSolution (G : MultiOutputCircuit) (y : Word) : Prop :=
  y.length = G.outputs.length ∧ ∀ x : Word, x.length = G.inLen → evalMulti G x ≠ y

/-- Explicit enumerated image of `G` on all `2 ^ G.inLen` binary inputs. -/
def mappedRange (G : MultiOutputCircuit) : List Word :=
  (PNP.ConstructiveKarpLipton.wordsOfLen G.inLen).map (evalMulti G)

/-- `mappedRange G` has length `2 ^ G.inLen`. -/
@[simp] theorem mappedRange_length (G : MultiOutputCircuit) :
    (mappedRange G).length = 2 ^ G.inLen := by
  simp [mappedRange, PNP.ConstructiveKarpLipton.wordsOfLen_length]

/-- Constructive choice-free search for the lexicographically first non-output of `G`. -/
def avoidSearch (G : MultiOutputCircuit) : Option Word :=
  (PNP.ConstructiveKarpLipton.wordsOfLen G.outputs.length).find?
    (fun y => !(mappedRange G).contains y)

private theorem list_filter_nil_of_forall_false {α : Type} (l : List α) (p : α → Bool)
    (hp : ∀ x ∈ l, p x = false) : l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.filter_cons, hp a List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun x hx => hp x (List.mem_cons_of_mem a hx))

private theorem filter_ne_length_lt (t : Word) (cs : List Word) (ht : t ∈ cs) :
    (cs.filter (fun z => !(decide (z = t)))).length < cs.length := by
  induction cs with
  | nil => cases ht
  | cons c cs ih =>
      rcases List.mem_cons.mp ht with rfl | hc
      · simp only [List.filter_cons, List.length_cons]
        rw [ite_eq_right_iff.mpr (fun h => by simp at h)]
        exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) (Nat.lt_succ_self _)
      · have ih' := ih hc
        simp only [List.filter_cons, List.length_cons]
        cases decide (c = t)
        · simp only [Bool.not_false, ↓reduceIte, List.length_cons]
          exact Nat.succ_lt_succ ih'
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact Nat.lt_trans ih' (Nat.lt_succ_self _)

private theorem list_exists_not_mem_of_nodup_lt
    (ts cs : List Word) (hnod : ts.Nodup) (hlt : cs.length < ts.length) :
    ∃ y ∈ ts, y ∉ cs := by
  induction ts generalizing cs with
  | nil => exact absurd hlt (Nat.not_lt_zero _)
  | cons t ts ih =>
      have hcons := List.nodup_cons.mp hnod
      cases hb : cs.any (fun z => decide (z = t)) with
      | true =>
          obtain ⟨z, hz_mem, hz_eq⟩ := List.any_eq_true.mp hb
          have ht : t ∈ cs := (of_decide_eq_true hz_eq) ▸ hz_mem
          have hlt' : (cs.filter (fun w => !(decide (w = t)))).length < ts.length := by
            have hf := filter_ne_length_lt t cs ht
            simp only [List.length_cons] at hlt
            omega
          obtain ⟨y, hy_mem, hy_not⟩ :=
            ih (cs.filter (fun w => !(decide (w = t)))) hcons.2 hlt'
          refine ⟨y, List.mem_cons_of_mem t hy_mem, ?_⟩
          intro hy_cs
          have hne : y ≠ t := fun heq => hcons.1 (heq ▸ hy_mem)
          apply hy_not
          refine List.mem_filter.mpr ⟨hy_cs, ?_⟩
          simp [hne]
      | false =>
          have hnt : t ∉ cs := fun ht => by
            have h1 : cs.any (fun z => decide (z = t)) = true :=
              List.any_eq_true.mpr ⟨t, ht, decide_eq_true rfl⟩
            rw [h1] at hb; cases hb
          exact ⟨t, List.mem_cons_self .., hnt⟩

private theorem nat_two_pow_lt_two_pow {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have hle : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have hpos : 0 < 2 ^ a := Nat.pow_pos (by decide : 0 < 2)
  rw [Nat.pow_succ] at hle
  omega

/-- For every stretching `MultiOutputCircuit`, `avoidSearch G` returns `some y` satisfying `IsAvoidSolution G y`. -/
theorem avoidSearch_some_of_stretching (G : MultiOutputCircuit)
    (hStretch : IsStretchingGenerator G) :
    ∃ y : Word, avoidSearch G = some y ∧ IsAvoidSolution G y := by
  have hlt : (mappedRange G).length <
      (PNP.ConstructiveKarpLipton.wordsOfLen G.outputs.length).length := by
    rw [mappedRange_length, PNP.ConstructiveKarpLipton.wordsOfLen_length]
    exact nat_two_pow_lt_two_pow hStretch
  obtain ⟨y0, hy0_mem, hy0_not⟩ :=
    list_exists_not_mem_of_nodup_lt
      (PNP.ConstructiveKarpLipton.wordsOfLen G.outputs.length)
      (mappedRange G)
      (PNP.ConstructiveKarpLipton.wordsOfLen_nodup G.outputs.length)
      hlt
  have hne : avoidSearch G ≠ none := by
    intro hnone
    have hfail := List.find?_eq_none.mp hnone y0 hy0_mem
    have hc : (mappedRange G).elem y0 = true := by
      cases h : (mappedRange G).contains y0
      · rw [h] at hfail; exact absurd rfl hfail
      · exact h
    exact absurd (List.elem_iff.mp hc) hy0_not
  cases hres : avoidSearch G with
  | none => exact absurd hres hne
  | some y =>
      have hspec := List.find?_some hres
      have hy_mem : y ∈ PNP.ConstructiveKarpLipton.wordsOfLen G.outputs.length :=
        List.mem_of_find?_eq_some hres
      have hy_len : y.length = G.outputs.length :=
        (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff G.outputs.length y).mp hy_mem
      have hy_not_range : y ∉ mappedRange G := by
        simp only [Bool.not_eq_true'] at hspec
        intro hy
        have hc : (mappedRange G).contains y = true := List.elem_iff.mpr hy
        rw [hc] at hspec
        cases hspec
      refine ⟨y, rfl, hy_len, ?_⟩
      intro x hx hev
      apply hy_not_range
      refine List.mem_map.mpr ⟨x, ?_, hev⟩
      exact (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff G.inLen x).mpr hx

/-- **Choice-Free Unconditional Totality of `AVOID`** (`[propext, Quot.sound]`):
every stretching multi-output circuit has a witness `y ∉ Range(G)`. -/
theorem avoid_always_has_solution (G : MultiOutputCircuit)
    (hStretch : IsStretchingGenerator G) :
    ∃ y : Word, IsAvoidSolution G y := by
  obtain ⟨y, _, hy⟩ := avoidSearch_some_of_stretching G hStretch
  exact ⟨y, hy⟩

/-! ### Korten (2021) Universal Truth-Table Stretching Generator -/

/-- Minimum bit width sufficient to encode integers `≤ n` (`n < 2 ^ bitWidth n`). -/
def bitWidth (n : Nat) : Nat := Nat.log 2 n + 1

/-- Every `i ≤ n` satisfies `i < 2 ^ bitWidth n`. -/
theorem lt_two_pow_bitWidth (n i : Nat) (hi : i ≤ n) : i < 2 ^ bitWidth n := by
  unfold bitWidth
  exact Nat.lt_of_le_of_lt hi (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)

/-- Bit width of one gate record in `universalTTGen k s`. -/
def wGate (k s : Nat) : Nat := 3 + 2 * bitWidth (max k s)

/-- Total input length of the universal truth-table generator `universalTTGen k s`. -/
def genInLen (k s : Nat) : Nat := s * wGate k s + bitWidth (max k s)

/-- LSB-first `w`-bit encoding of a natural number `x`. -/
def encodeNatBits (w x : Nat) : Word :=
  (List.range w).map (fun b => Nat.testBit x b)

/-- `encodeNatBits w x` has length `w`. -/
@[simp] theorem encodeNatBits_length (w x : Nat) :
    (encodeNatBits w x).length = w := by
  simp [encodeNatBits]

/-- Bit `b < w` of `encodeNatBits w x` equals `Nat.testBit x b`. -/
theorem encodeNatBits_lookup (w x b : Nat) (hb : b < w) :
    PNP.OracleCircuit.lookup (encodeNatBits w x) b = Nat.testBit x b := by
  unfold PNP.OracleCircuit.lookup encodeNatBits
  simp [hb]

/-- Two naturals `< 2 ^ w` are equal iff they agree on `Nat.testBit` at all bit positions `< w`. -/
theorem testBit_eq_iff_lt_pow {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (∀ i < w, Nat.testBit a i = Nat.testBit b i) ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < w
    · exact h i hi
    · have hi_ge : w ≤ i := Nat.le_of_not_lt hi
      have hpa : a < 2 ^ i := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hi_ge)
      have hpb : b < 2 ^ i := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi_ge)
      rw [Nat.testBit_lt_two_pow hpa, Nat.testBit_lt_two_pow hpb]
  · intro hab i _
    subst hab
    rfl

/-- Boolean bit-slice equality check: `x[off + b] == Nat.testBit val b` for all `b < w`. -/
def bitsMatch (w off val : Nat) (x : Word) : Bool :=
  (List.range w).all (fun b => PNP.OracleCircuit.lookup x (off + b) == Nat.testBit val b)

/-- `bitsMatch 0` vacuously returns `true`. -/
@[simp] theorem bitsMatch_zero (off val : Nat) (x : Word) :
    bitsMatch 0 off val x = true := rfl

/-- Inductive step decomposing `bitsMatch (w + 1)` into `bitsMatch w` and the `w`-th bit comparison. -/
theorem bitsMatch_succ (w off val : Nat) (x : Word) :
    bitsMatch (w + 1) off val x =
      (bitsMatch w off val x && (PNP.OracleCircuit.lookup x (off + w) == Nat.testBit val w)) := by
  unfold bitsMatch
  rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]

/-- `bitsMatch w off val x = true` iff input slice `[off .. off + w)` matches `Nat.testBit val`. -/
theorem bitsMatch_eq_true_iff (w off val : Nat) (x : Word) :
    bitsMatch w off val x = true ↔ ∀ b < w, PNP.OracleCircuit.lookup x (off + b) = Nat.testBit val b := by
  unfold bitsMatch
  rw [List.all_eq_true]
  constructor
  · intro h b hb
    exact beq_iff_eq.mp (h b (List.mem_range.mpr hb))
  · intro h b hb
    exact beq_iff_eq.mpr (h b (List.mem_range.mp hb))

/-- When `x[off .. off + w)` encodes `a < 2 ^ w` and `b < 2 ^ w`, `bitsMatch w off b x = decide (a = b)`. -/
theorem bitsMatch_eq_decide {w off a b : Nat} {x : Word}
    (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (hx : ∀ i < w, PNP.OracleCircuit.lookup x (off + i) = Nat.testBit a i) :
    bitsMatch w off b x = decide (a = b) := by
  by_cases hab : a = b
  · subst hab
    rw [decide_eq_true rfl, bitsMatch_eq_true_iff]
    exact hx
  · rw [decide_eq_false hab]
    apply Bool.eq_false_iff.mpr
    intro hbx
    rw [bitsMatch_eq_true_iff] at hbx
    apply hab
    exact (testBit_eq_iff_lt_pow ha hb).mp (fun i hi => (hx i hi).symm.trans (hbx i hi))

private theorem evalGates_length (A : Word → Bool) (z : Word)
    (gs : List PNP.OracleCircuit.Gate) (vs : Word) :
    (PNP.OracleCircuit.evalGates A z gs vs).length = vs.length + gs.length := by
  induction gs generalizing vs with
  | nil => simp [PNP.OracleCircuit.evalGates]
  | cons g gs ih =>
      simp only [PNP.OracleCircuit.evalGates]
      rw [ih (vs ++ [PNP.OracleCircuit.Gate.eval A z vs g])]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

private theorem evalGates_prefix_lookup (A : Word → Bool) (z : Word)
    (gs : List PNP.OracleCircuit.Gate) (vs : Word) :
    ∀ i, i < vs.length →
      PNP.OracleCircuit.lookup (PNP.OracleCircuit.evalGates A z gs vs) i =
        PNP.OracleCircuit.lookup vs i := by
  induction gs generalizing vs with
  | nil => intro i _; rfl
  | cons g gs ih =>
      intro i hi
      simp only [PNP.OracleCircuit.evalGates]
      have hi' : i < (vs ++ [PNP.OracleCircuit.Gate.eval A z vs g]).length := by
        simp only [List.length_append]
        omega
      rw [ih (vs ++ [PNP.OracleCircuit.Gate.eval A z vs g]) i hi']
      unfold PNP.OracleCircuit.lookup
      rw [List.getElem?_append_left hi]

private theorem evalGates_append_eq_of_lt (A : Word → Bool) (z : Word)
    (gs rest : List PNP.OracleCircuit.Gate) {i : Nat} (hi : i < gs.length) :
    PNP.OracleCircuit.lookup (PNP.OracleCircuit.evalGates A z (gs ++ rest) []) i =
      PNP.OracleCircuit.lookup (PNP.OracleCircuit.evalGates A z gs []) i := by
  rw [PNP.OracleCircuit.evalGates_append]
  have hlen : (PNP.OracleCircuit.evalGates A z gs []).length = gs.length := by
    rw [evalGates_length, List.length_nil, Nat.zero_add]
  exact evalGates_prefix_lookup A z rest (PNP.OracleCircuit.evalGates A z gs []) i (hlen ▸ hi)

private theorem evalGates_snoc_at (A : Word → Bool) (z : Word)
    (gs : List PNP.OracleCircuit.Gate) (g : PNP.OracleCircuit.Gate) :
    PNP.OracleCircuit.lookup (PNP.OracleCircuit.evalGates A z (gs ++ [g]) []) gs.length =
      g.eval A z (PNP.OracleCircuit.evalGates A z gs []) := by
  unfold PNP.OracleCircuit.lookup
  rw [PNP.OracleCircuit.evalGates_append]
  simp only [PNP.OracleCircuit.evalGates]
  let out := PNP.OracleCircuit.evalGates A z gs []
  let res := out ++ [PNP.OracleCircuit.Gate.eval A z out g]
  have hlen : out.length = gs.length := by
    change (PNP.OracleCircuit.evalGates A z gs []).length = gs.length
    rw [evalGates_length, List.length_nil, Nat.zero_add]
  have hget : res[gs.length]? = some (PNP.OracleCircuit.Gate.eval A z out g) := by
    have h1 : res[gs.length]? =
        [PNP.OracleCircuit.Gate.eval A z out g][gs.length - out.length]? :=
      List.getElem?_append_right (by omega)
    rw [h1, hlen]
    simp only [Nat.sub_self, List.getElem?_cons_zero]
  change res[gs.length]?.getD false = PNP.OracleCircuit.Gate.eval A z out g
  rw [hget]
  rfl

private theorem evalPureAt_step {gs : List PNP.OracleCircuit.Gate} {x : Word} {m : Nat}
    (hm : m < gs.length) :
    evalPureAt gs x m =
      gs[m].eval PNP.ConstructiveKarpLipton.emptyOracle x
        (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x (gs.take m) []) := by
  have hdrop : gs.drop m = gs[m] :: gs.drop (m + 1) := List.drop_eq_getElem_cons hm
  have hsplit : gs = (gs.take m ++ [gs[m]]) ++ gs.drop (m + 1) := by
    conv_lhs => rw [← List.take_append_drop m gs, hdrop]
    simp
  have hlen_take : (gs.take m).length = m := List.length_take_of_le (Nat.le_of_lt hm)
  have hlt : m < (gs.take m ++ [gs[m]]).length := by
    rw [List.length_append, hlen_take, List.length_cons, List.length_nil]
    omega
  unfold evalPureAt
  conv_lhs => rw [hsplit]
  rw [evalGates_append_eq_of_lt PNP.ConstructiveKarpLipton.emptyOracle x
    (gs.take m ++ [gs[m]]) (gs.drop (m + 1)) hlt]
  have hsnoc := evalGates_snoc_at PNP.ConstructiveKarpLipton.emptyOracle x (gs.take m) gs[m]
  rw [hlen_take] at hsnoc
  exact hsnoc

private theorem lookup_evalGates_take_eq {gs : List PNP.OracleCircuit.Gate} {x : Word}
    {a m : Nat} (ha : a < m) (hm : m ≤ gs.length) :
    PNP.OracleCircuit.lookup
        (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x (gs.take m) []) a =
      evalPureAt gs x a := by
  have hsplit : gs = gs.take m ++ gs.drop m := (List.take_append_drop m gs).symm
  have ha_take : a < (gs.take m).length := by
    rw [List.length_take_of_le hm]
    exact ha
  unfold evalPureAt
  conv_rhs => rw [hsplit]
  rw [evalGates_append_eq_of_lt PNP.ConstructiveKarpLipton.emptyOracle x (gs.take m) (gs.drop m) ha_take]

/-- Prefix extension relation on gate lists. -/
def Extends (gs gs' : List PNP.OracleCircuit.Gate) : Prop :=
  ∃ rest, gs' = gs ++ rest

/-- Reflexivity of gate-list prefix extension `Extends`. -/
theorem Extends.refl (gs : List PNP.OracleCircuit.Gate) : Extends gs gs :=
  ⟨[], by simp⟩

/-- Transitivity of gate-list prefix extension `Extends`. -/
theorem Extends.trans {gs₁ gs₂ gs₃ : List PNP.OracleCircuit.Gate}
    (h₁ : Extends gs₁ gs₂) (h₂ : Extends gs₂ gs₃) : Extends gs₁ gs₃ := by
  rcases h₁ with ⟨r₁, rfl⟩
  rcases h₂ with ⟨r₂, rfl⟩
  exact ⟨r₁ ++ r₂, List.append_assoc _ _ _⟩

/-- Prefix extension never shrinks gate-list length. -/
theorem Extends.length_le {gs gs' : List PNP.OracleCircuit.Gate}
    (h : Extends gs gs') : gs.length ≤ gs'.length := by
  rcases h with ⟨r, rfl⟩
  rw [List.length_append]
  exact Nat.le_add_right _ _

/-- Prefix extension preserves `evalPureAt` at all pre-existing gate indices `i < gs.length`. -/
theorem evalPureAt_extends {gs gs' : List PNP.OracleCircuit.Gate}
    (h : Extends gs gs') (x : Word) {i : Nat} (hi : i < gs.length) :
    evalPureAt gs' x i = evalPureAt gs x i := by
  rcases h with ⟨r, rfl⟩
  exact evalGates_append_eq_of_lt PNP.ConstructiveKarpLipton.emptyOracle x gs r hi

/-- Acyclicity well-formedness invariant for a gate list relative to `inLen` inputs. -/
def GatesWF (inLen : Nat) (gs : List PNP.OracleCircuit.Gate) : Prop :=
  ∀ i (hi : i < gs.length), PNP.OracleCircuit.Gate.valid inLen i gs[i] = true

/-- Purity invariant asserting every gate in `gs` satisfies `isPureGate`. -/
def GatesPure (gs : List PNP.OracleCircuit.Gate) : Prop :=
  ∀ g ∈ gs, isPureGate g = true

/-- Append one pure gate `g` to `gs`. -/
def emitGate (g : PNP.OracleCircuit.Gate) (gs : List PNP.OracleCircuit.Gate) :
    Nat × List PNP.OracleCircuit.Gate :=
  (gs.length, gs ++ [g])

/-- `emitGate g gs` extends `gs`. -/
theorem emitGate_extends (g : PNP.OracleCircuit.Gate) (gs : List PNP.OracleCircuit.Gate) :
    Extends gs (emitGate g gs).2 :=
  ⟨[g], rfl⟩

/-- The gate index returned by `emitGate g gs` is in range of the extended gate list. -/
theorem emitGate_idx_lt (g : PNP.OracleCircuit.Gate) (gs : List PNP.OracleCircuit.Gate) :
    (emitGate g gs).1 < (emitGate g gs).2.length := by
  dsimp only [emitGate]
  rw [List.length_append, List.length_singleton]
  exact Nat.lt_succ_self _

/-- Appending a valid gate preserves `GatesWF`. -/
theorem emitGate_wf {inLen : Nat} {g : PNP.OracleCircuit.Gate} {gs : List PNP.OracleCircuit.Gate}
    (hgs : GatesWF inLen gs) (hg : PNP.OracleCircuit.Gate.valid inLen gs.length g = true) :
    GatesWF inLen (emitGate g gs).2 := by
  intro i hi
  simp only [emitGate, List.length_append, List.length_singleton] at hi
  by_cases hil : i < gs.length
  · have hget : (emitGate g gs).2[i] = gs[i] := by
      simp only [emitGate]
      exact List.getElem_append_left hil
    rw [hget]
    exact hgs i hil
  · have hieq : i = gs.length := by omega
    subst hieq
    have hget : (emitGate g gs).2[gs.length] = g := by
      simp [emitGate]
    rw [hget]
    exact hg

/-- Appending a pure gate preserves `GatesPure`. -/
theorem emitGate_pure {g : PNP.OracleCircuit.Gate} {gs : List PNP.OracleCircuit.Gate}
    (hgs : GatesPure gs) (hg : isPureGate g = true) :
    GatesPure (emitGate g gs).2 := by
  intro u hu
  simp only [emitGate, List.mem_append, List.mem_singleton] at hu
  rcases hu with hu | rfl
  · exact hgs u hu
  · exact hg

/-- Evaluating the emitted gate index equals `g.eval` on the prior gate evaluations. -/
theorem emitGate_eval (g : PNP.OracleCircuit.Gate) (gs : List PNP.OracleCircuit.Gate) (x : Word) :
    evalPureAt (emitGate g gs).2 x (emitGate g gs).1 =
      g.eval PNP.ConstructiveKarpLipton.emptyOracle x
        (PNP.OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x gs []) :=
  evalGates_snoc_at PNP.ConstructiveKarpLipton.emptyOracle x gs g

/-- Emit a constant Boolean gate (`.verum` or `.falsum`). -/
def emitBool (b : Bool) : List PNP.OracleCircuit.Gate → Nat × List PNP.OracleCircuit.Gate :=
  emitGate (if b then .verum else .falsum)

/-- Emit a unary negation gate `.neg a`. -/
def emitNot (a : Nat) : List PNP.OracleCircuit.Gate → Nat × List PNP.OracleCircuit.Gate :=
  emitGate (.neg a)

/-- Emit a binary conjunction gate `.conj a b`. -/
def emitAnd (a b : Nat) : List PNP.OracleCircuit.Gate → Nat × List PNP.OracleCircuit.Gate :=
  emitGate (.conj a b)

/-- Emit a binary disjunction gate `¬(¬a ∧ ¬b)` using `emitNot` and `emitAnd`. -/
def emitOr (a b : Nat) (gs : List PNP.OracleCircuit.Gate) : Nat × List PNP.OracleCircuit.Gate :=
  let r1 := emitNot a gs
  let r2 := emitNot b r1.2
  let r3 := emitAnd r1.1 r2.1 r2.2
  emitNot r3.1 r3.2

/-- Combined extension, well-formedness, purity, and evaluation specification for `emitBool`. -/
theorem emitBool_spec (inLen : Nat) (b : Bool) (gs : List PNP.OracleCircuit.Gate)
    (hgs : GatesWF inLen gs) (hp : GatesPure gs) (x : Word) :
    Extends gs (emitBool b gs).2 ∧ (emitBool b gs).1 < (emitBool b gs).2.length ∧
      GatesWF inLen (emitBool b gs).2 ∧ GatesPure (emitBool b gs).2 ∧
      evalPureAt (emitBool b gs).2 x (emitBool b gs).1 = b := by
  refine ⟨emitGate_extends _ gs, emitGate_idx_lt _ gs,
    emitGate_wf hgs (by cases b <;> rfl), emitGate_pure hp (by cases b <;> rfl), ?_⟩
  rw [emitBool, emitGate_eval]
  cases b <;> rfl

/-- Combined extension, well-formedness, purity, and evaluation specification for `emitNot`. -/
theorem emitNot_spec {inLen a : Nat} {gs : List PNP.OracleCircuit.Gate}
    (ha : a < gs.length) (hgs : GatesWF inLen gs) (hp : GatesPure gs) (x : Word) :
    Extends gs (emitNot a gs).2 ∧ (emitNot a gs).1 < (emitNot a gs).2.length ∧
      GatesWF inLen (emitNot a gs).2 ∧ GatesPure (emitNot a gs).2 ∧
      evalPureAt (emitNot a gs).2 x (emitNot a gs).1 = !(evalPureAt gs x a) := by
  have hvalid : PNP.OracleCircuit.Gate.valid inLen gs.length (.neg a) = true := by
    simp [PNP.OracleCircuit.Gate.valid, ha]
  refine ⟨emitGate_extends _ gs, emitGate_idx_lt _ gs,
    emitGate_wf hgs hvalid, emitGate_pure hp rfl, ?_⟩
  rw [emitNot, emitGate_eval]
  rfl

/-- Combined extension, well-formedness, purity, and evaluation specification for `emitAnd`. -/
theorem emitAnd_spec {inLen a b : Nat} {gs : List PNP.OracleCircuit.Gate}
    (ha : a < gs.length) (hb : b < gs.length)
    (hgs : GatesWF inLen gs) (hp : GatesPure gs) (x : Word) :
    Extends gs (emitAnd a b gs).2 ∧ (emitAnd a b gs).1 < (emitAnd a b gs).2.length ∧
      GatesWF inLen (emitAnd a b gs).2 ∧ GatesPure (emitAnd a b gs).2 ∧
      evalPureAt (emitAnd a b gs).2 x (emitAnd a b gs).1 =
        (evalPureAt gs x a && evalPureAt gs x b) := by
  have hvalid : PNP.OracleCircuit.Gate.valid inLen gs.length (.conj a b) = true := by
    simp [PNP.OracleCircuit.Gate.valid, ha, hb]
  refine ⟨emitGate_extends _ gs, emitGate_idx_lt _ gs,
    emitGate_wf hgs hvalid, emitGate_pure hp rfl, ?_⟩
  rw [emitAnd, emitGate_eval]
  rfl

/-- Combined extension, well-formedness, purity, and evaluation specification for `emitOr`. -/
theorem emitOr_spec {inLen a b : Nat} {gs : List PNP.OracleCircuit.Gate}
    (ha : a < gs.length) (hb : b < gs.length)
    (hgs : GatesWF inLen gs) (hp : GatesPure gs) (x : Word) :
    Extends gs (emitOr a b gs).2 ∧ (emitOr a b gs).1 < (emitOr a b gs).2.length ∧
      GatesWF inLen (emitOr a b gs).2 ∧ GatesPure (emitOr a b gs).2 ∧
      evalPureAt (emitOr a b gs).2 x (emitOr a b gs).1 =
        (evalPureAt gs x a || evalPureAt gs x b) := by
  unfold emitOr
  have s1 := emitNot_spec ha hgs hp x
  have hb1 : b < (emitNot a gs).2.length := Nat.lt_of_lt_of_le hb s1.1.length_le
  have s2 := emitNot_spec hb1 s1.2.2.1 s1.2.2.2.1 x
  have ha12 : (emitNot a gs).1 < (emitNot b (emitNot a gs).2).2.length :=
    Nat.lt_of_lt_of_le s1.2.1 s2.1.length_le
  have s3 := emitAnd_spec ha12 s2.2.1 s2.2.2.1 s2.2.2.2.1 x
  have s4 := emitNot_spec s3.2.1 s3.2.2.1 s3.2.2.2.1 x
  refine ⟨s1.1.trans (s2.1.trans (s3.1.trans s4.1)), s4.2.1, s4.2.2.1, s4.2.2.2.1, ?_⟩
  rw [s4.2.2.2.2, s3.2.2.2.2, evalPureAt_extends s2.1 x s1.2.1, s1.2.2.2.2, s2.2.2.2.2,
    evalPureAt_extends s1.1 x hb]
  cases evalPureAt gs x a <;> cases evalPureAt gs x b <;> rfl

/-- Emit a single-literal check: bit `bitPos` of input equals `expected`. -/
def emitBitLit (bitPos : Nat) (expected : Bool) (gs : List PNP.OracleCircuit.Gate) :
    Nat × List PNP.OracleCircuit.Gate :=
  let r1 := emitGate (.input bitPos) gs
  if expected then r1 else emitNot r1.1 r1.2

/-- Combined extension, well-formedness, purity, and evaluation specification for `emitBitLit`. -/
theorem emitBitLit_spec {inLen bitPos : Nat} (hpos : bitPos < inLen)
    (expected : Bool) {gs : List PNP.OracleCircuit.Gate}
    (hgs : GatesWF inLen gs) (hp : GatesPure gs) (x : Word) :
    Extends gs (emitBitLit bitPos expected gs).2 ∧
      (emitBitLit bitPos expected gs).1 < (emitBitLit bitPos expected gs).2.length ∧
      GatesWF inLen (emitBitLit bitPos expected gs).2 ∧
      GatesPure (emitBitLit bitPos expected gs).2 ∧
      evalPureAt (emitBitLit bitPos expected gs).2 x (emitBitLit bitPos expected gs).1 =
        (PNP.OracleCircuit.lookup x bitPos == expected) := by
  unfold emitBitLit
  have hvalid : PNP.OracleCircuit.Gate.valid inLen gs.length (.input bitPos) = true := by
    simp [PNP.OracleCircuit.Gate.valid, hpos]
  have e1 : Extends gs (emitGate (.input bitPos) gs).2 := emitGate_extends _ gs
  have i1 : (emitGate (.input bitPos) gs).1 < (emitGate (.input bitPos) gs).2.length :=
    emitGate_idx_lt _ gs
  have wf1 : GatesWF inLen (emitGate (.input bitPos) gs).2 := emitGate_wf hgs hvalid
  have p1 : GatesPure (emitGate (.input bitPos) gs).2 := emitGate_pure hp rfl
  have ev1 : evalPureAt (emitGate (.input bitPos) gs).2 x (emitGate (.input bitPos) gs).1 =
      PNP.OracleCircuit.lookup x bitPos := by
    rw [emitGate_eval]; rfl
  cases expected with
  | true =>
      refine ⟨e1, i1, wf1, p1, ?_⟩
      simp [ev1]
  | false =>
      have s2 := emitNot_spec i1 wf1 p1 x
      refine ⟨e1.trans s2.1, s2.2.1, s2.2.2.1, s2.2.2.2.1, ?_⟩
      simp [s2.2.2.2.2, ev1]

/-- Emit equality test comparing input bits `[off .. off + w)` against `encodeNatBits w val`. -/
def emitEqConst (off val : Nat) : Nat → List PNP.OracleCircuit.Gate →
    Nat × List PNP.OracleCircuit.Gate
  | 0, gs => emitBool true gs
  | w + 1, gs =>
      let r1 := emitEqConst off val w gs
      let r2 := emitBitLit (off + w) (Nat.testBit val w) r1.2
      emitAnd r1.1 r2.1 r2.2

/-- Combined extension, well-formedness, purity, and evaluation specification for `emitEqConst`. -/
theorem emitEqConst_spec {inLen off val w : Nat} (hbound : off + w ≤ inLen)
    {gs : List PNP.OracleCircuit.Gate} (hgs : GatesWF inLen gs) (hp : GatesPure gs) (x : Word) :
    Extends gs (emitEqConst off val w gs).2 ∧
      (emitEqConst off val w gs).1 < (emitEqConst off val w gs).2.length ∧
      GatesWF inLen (emitEqConst off val w gs).2 ∧
      GatesPure (emitEqConst off val w gs).2 ∧
      evalPureAt (emitEqConst off val w gs).2 x (emitEqConst off val w gs).1 =
        bitsMatch w off val x := by
  induction w generalizing gs with
  | zero =>
      have s := emitBool_spec inLen true gs hgs hp x
      refine ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, ?_⟩
      change evalPureAt (emitBool true gs).2 x (emitBool true gs).1 = true
      exact s.2.2.2.2
  | succ w ih =>
      unfold emitEqConst
      have s1 := ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self (off + w)) hbound)) hgs hp
      have hpos : off + w < inLen := Nat.lt_of_lt_of_le (Nat.lt_succ_self (off + w)) hbound
      have s2 := emitBitLit_spec hpos (Nat.testBit val w) s1.2.2.1 s1.2.2.2.1 x
      have hr1_lt : (emitEqConst off val w gs).1 <
          (emitBitLit (off + w) (Nat.testBit val w) (emitEqConst off val w gs).2).2.length :=
        Nat.lt_of_lt_of_le s1.2.1 s2.1.length_le
      have s3 := emitAnd_spec hr1_lt s2.2.1 s2.2.2.1 s2.2.2.2.1 x
      refine ⟨s1.1.trans (s2.1.trans s3.1), s3.2.1, s3.2.2.1, s3.2.2.2.1, ?_⟩
      rw [s3.2.2.2.2, evalPureAt_extends s2.1 x s1.2.1, s1.2.2.2.2, s2.2.2.2.2, bitsMatch_succ]

/-- Disjunction over an explicit list of gate indices. -/
def emitOrList : List Nat → List PNP.OracleCircuit.Gate → Nat × List PNP.OracleCircuit.Gate
  | [], gs => emitBool false gs
  | a :: rest, gs =>
      let r1 := emitOrList rest gs
      emitOr a r1.1 r1.2

/-- Combined extension, well-formedness, purity, and evaluation specification for `emitOrList`. -/
theorem emitOrList_spec {inLen : Nat} {idxs : List Nat} {gs : List PNP.OracleCircuit.Gate}
    (hidxs : ∀ i ∈ idxs, i < gs.length)
    (hgs : GatesWF inLen gs) (hp : GatesPure gs) (x : Word) :
    Extends gs (emitOrList idxs gs).2 ∧
      (emitOrList idxs gs).1 < (emitOrList idxs gs).2.length ∧
      GatesWF inLen (emitOrList idxs gs).2 ∧
      GatesPure (emitOrList idxs gs).2 ∧
      evalPureAt (emitOrList idxs gs).2 x (emitOrList idxs gs).1 =
        idxs.any (evalPureAt gs x) := by
  induction idxs generalizing gs with
  | nil =>
      have s := emitBool_spec inLen false gs hgs hp x
      refine ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, ?_⟩
      change evalPureAt (emitBool false gs).2 x (emitBool false gs).1 = _
      rw [s.2.2.2.2]
      rfl
  | cons a rest ih =>
      unfold emitOrList
      have ha : a < gs.length := hidxs a (List.mem_cons_self ..)
      have hrest : ∀ i ∈ rest, i < gs.length := fun i hi => hidxs i (List.mem_cons_of_mem a hi)
      have s1 := ih hrest hgs hp
      have ha1 : a < (emitOrList rest gs).2.length := Nat.lt_of_lt_of_le ha s1.1.length_le
      have s2 := emitOr_spec ha1 s1.2.1 s1.2.2.1 s1.2.2.2.1 x
      refine ⟨s1.1.trans s2.1, s2.2.1, s2.2.2.1, s2.2.2.2.1, ?_⟩
      rw [s2.2.2.2.2, evalPureAt_extends s1.1 x ha, s1.2.2.2.2]
      simp [List.any_cons]

/-- Fold over `List.range m`, evaluating `∃ i < m, (arg == i) && cond(i)`. -/
def emitMatchLoop (off bw : Nat)
    (condVal : Nat → List PNP.OracleCircuit.Gate → Nat × List PNP.OracleCircuit.Gate) :
    Nat → List PNP.OracleCircuit.Gate → Nat × List PNP.OracleCircuit.Gate
  | 0, gs => emitBool false gs
  | m + 1, gs =>
      let rRest := emitMatchLoop off bw condVal m gs
      let rEq := emitEqConst off m bw rRest.2
      let rCond := condVal m rEq.2
      let rBoth := emitAnd rEq.1 rCond.1 rCond.2
      emitOr rRest.1 rBoth.1 rBoth.2

private theorem emitMatchLoop_spec
    {inLen off bw m : Nat} (hbound : off + bw ≤ inLen)
    {gs₀ : List PNP.OracleCircuit.Gate} (x : Word)
    (condVal : Nat → List PNP.OracleCircuit.Gate → Nat × List PNP.OracleCircuit.Gate)
    (condSpec : Nat → Bool)
    (hcond : ∀ (i : Nat), i < m → ∀ (gs' : List PNP.OracleCircuit.Gate),
      Extends gs₀ gs' → GatesWF inLen gs' → GatesPure gs' →
        Extends gs' (condVal i gs').2 ∧ (condVal i gs').1 < (condVal i gs').2.length ∧
          GatesWF inLen (condVal i gs').2 ∧ GatesPure (condVal i gs').2 ∧
          evalPureAt (condVal i gs').2 x (condVal i gs').1 = condSpec i)
    {gs : List PNP.OracleCircuit.Gate} (hext : Extends gs₀ gs)
    (hgs : GatesWF inLen gs) (hp : GatesPure gs) :
    Extends gs (emitMatchLoop off bw condVal m gs).2 ∧
      (emitMatchLoop off bw condVal m gs).1 < (emitMatchLoop off bw condVal m gs).2.length ∧
      GatesWF inLen (emitMatchLoop off bw condVal m gs).2 ∧
      GatesPure (emitMatchLoop off bw condVal m gs).2 ∧
      evalPureAt (emitMatchLoop off bw condVal m gs).2 x
          (emitMatchLoop off bw condVal m gs).1 =
        (List.range m).any (fun i => bitsMatch bw off i x && condSpec i) := by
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

/-- Helper combinator guarding `body` by checking whether 3-bit tag at `off` equals `tag`. -/
def emitTagCase (off tag : Nat)
    (body : List PNP.OracleCircuit.Gate → Nat × List PNP.OracleCircuit.Gate)
    (gs : List PNP.OracleCircuit.Gate) : Nat × List PNP.OracleCircuit.Gate :=
  let rTag := emitEqConst off tag 3 gs
  let rBody := body rTag.2
  emitAnd rTag.1 rBody.1 rBody.2

private theorem emitTagCase_spec {inLen off tag : Nat} (htag : off + 3 ≤ inLen)
    {gs₀ : List PNP.OracleCircuit.Gate} (x : Word)
    (body : List PNP.OracleCircuit.Gate → Nat × List PNP.OracleCircuit.Gate)
    (bodySpec : Bool)
    (hbody : ∀ gs', Extends gs₀ gs' → GatesWF inLen gs' → GatesPure gs' →
      Extends gs' (body gs').2 ∧ (body gs').1 < (body gs').2.length ∧
        GatesWF inLen (body gs').2 ∧ GatesPure (body gs').2 ∧
        evalPureAt (body gs').2 x (body gs').1 = bodySpec)
    {gs : List PNP.OracleCircuit.Gate} (hext : Extends gs₀ gs)
    (hgs : GatesWF inLen gs) (hp : GatesPure gs) :
    Extends gs (emitTagCase off tag body gs).2 ∧
      (emitTagCase off tag body gs).1 < (emitTagCase off tag body gs).2.length ∧
      GatesWF inLen (emitTagCase off tag body gs).2 ∧
      GatesPure (emitTagCase off tag body gs).2 ∧
      evalPureAt (emitTagCase off tag body gs).2 x (emitTagCase off tag body gs).1 =
        (bitsMatch 3 off tag x && bodySpec) := by
  unfold emitTagCase
  have sTag := emitEqConst_spec (val := tag) htag hgs hp x
  have sBody := hbody _ (hext.trans sTag.1) sTag.2.2.1 sTag.2.2.2.1
  have hTag_lt : (emitEqConst off tag 3 gs).1 < (body (emitEqConst off tag 3 gs).2).2.length :=
    Nat.lt_of_lt_of_le sTag.2.1 sBody.1.length_le
  have sAnd := emitAnd_spec hTag_lt sBody.2.1 sBody.2.2.1 sBody.2.2.2.1 x
  refine ⟨sTag.1.trans (sBody.1.trans sAnd.1), sAnd.2.1, sAnd.2.2.1, sAnd.2.2.2.1, ?_⟩
  rw [sAnd.2.2.2.2, evalPureAt_extends sBody.1 x sTag.2.1, sTag.2.2.2.2, sBody.2.2.2.2]

/-- Emit evaluation of gate `j` (`prevVals.length = j`) on fixed input `xin : Word`. -/
def emitGateStep (k s j : Nat) (xin : Word) (prevVals : List Nat)
    (gs : List PNP.OracleCircuit.Gate) : Nat × List PNP.OracleCircuit.Gate :=
  let bw := bitWidth (max k s)
  let off := j * wGate k s
  let arg1Off := off + 3
  let arg2Off := off + 3 + bw
  let rC0 := emitTagCase off 0 (emitBool false) gs
  let rC1 := emitTagCase off 1 (emitBool true) rC0.2
  let rC2 := emitTagCase off 2
    (emitMatchLoop arg1Off bw (fun i gs' => emitBool (PNP.OracleCircuit.lookup xin i) gs') k) rC1.2
  let rC3 := emitTagCase off 3
    (emitMatchLoop arg1Off bw (fun i gs' => emitNot (prevVals.getD i 0) gs') prevVals.length) rC2.2
  let rC4 := emitTagCase off 4
    (fun gs' =>
      let rLhs := emitMatchLoop arg1Off bw
        (fun i gs'' => emitAnd (prevVals.getD i 0) (prevVals.getD i 0) gs'') prevVals.length gs'
      let rRhs := emitMatchLoop arg2Off bw
        (fun i gs'' => emitAnd (prevVals.getD i 0) (prevVals.getD i 0) gs'') prevVals.length rLhs.2
      emitAnd rLhs.1 rRhs.1 rRhs.2) rC3.2
  emitOrList [rC0.1, rC1.1, rC2.1, rC3.1, rC4.1] rC4.2

/-- Emit simulation of all `s` circuit gates on fixed `xin : Word`, returning gate indices. -/
def emitEvalCircuitOnWord (k s : Nat) (xin : Word) :
    Nat → List PNP.OracleCircuit.Gate → List Nat × List PNP.OracleCircuit.Gate
  | 0, gs => ([], gs)
  | j + 1, gs =>
      let prev := emitEvalCircuitOnWord k s xin j gs
      let step := emitGateStep k s j xin prev.1 prev.2
      (prev.1 ++ [step.1], step.2)

/-- Emit final output-index selector for `universalTTGen k s` on fixed `xin`. -/
def emitSelectOutput (k s : Nat) (xin : Word) (gs : List PNP.OracleCircuit.Gate) :
    Nat × List PNP.OracleCircuit.Gate :=
  let evalRes := emitEvalCircuitOnWord k s xin s gs
  let bw := bitWidth (max k s)
  let outOff := s * wGate k s
  emitMatchLoop outOff bw
    (fun o gs' => emitAnd (evalRes.1.getD o 0) (evalRes.1.getD o 0) gs') s evalRes.2

/-- Emit outputs for every input `xin` in `words`. -/
def emitAllWords (k s : Nat) : List Word → List PNP.OracleCircuit.Gate →
    List Nat × List PNP.OracleCircuit.Gate
  | [], gs => ([], gs)
  | xin :: rest, gs =>
      let r1 := emitSelectOutput k s xin gs
      let rRest := emitAllWords k s rest r1.2
      (r1.1 :: rRest.1, rRest.2)

/-- Concrete universal truth-table stretching generator for pure `s`-gate circuits on `k` bits. -/
def universalTTGen (k s : Nat) : MultiOutputCircuit :=
  let built := emitAllWords k s (PNP.ConstructiveKarpLipton.wordsOfLen k) []
  ⟨genInLen k s, built.2, built.1⟩

/-- Input length of `universalTTGen k s` equals `genInLen k s`. -/
@[simp] theorem universalTTGen_inLen (k s : Nat) :
    (universalTTGen k s).inLen = genInLen k s := rfl

private theorem emitAllWords_length (k s : Nat) (ws : List Word)
    (gs : List PNP.OracleCircuit.Gate) :
    (emitAllWords k s ws gs).1.length = ws.length := by
  induction ws generalizing gs with
  | nil => simp [emitAllWords]
  | cons w ws ih =>
      simp only [emitAllWords, List.length_cons]
      rw [ih]

/-- Output length of `universalTTGen k s` equals `2 ^ k`. -/
@[simp] theorem universalTTGen_outputs_length (k s : Nat) :
    (universalTTGen k s).outputs.length = 2 ^ k := by
  unfold universalTTGen
  rw [emitAllWords_length, PNP.ConstructiveKarpLipton.wordsOfLen_length]

/-- Fixed-width encoding of a single gate into `wGate k s` bits. -/
def encodeGateRecord (k s : Nat) (g : PNP.OracleCircuit.Gate) : Word :=
  let bw := bitWidth (max k s)
  match g with
  | .falsum => encodeNatBits 3 0 ++ encodeNatBits bw 0 ++ encodeNatBits bw 0
  | .verum => encodeNatBits 3 1 ++ encodeNatBits bw 0 ++ encodeNatBits bw 0
  | .input i => encodeNatBits 3 2 ++ encodeNatBits bw i ++ encodeNatBits bw 0
  | .neg i => encodeNatBits 3 3 ++ encodeNatBits bw i ++ encodeNatBits bw 0
  | .conj a b => encodeNatBits 3 4 ++ encodeNatBits bw a ++ encodeNatBits bw b
  | .oracle _ => encodeNatBits 3 0 ++ encodeNatBits bw 0 ++ encodeNatBits bw 0

/-- Encoded gate record `encodeGateRecord k s g` has fixed length `wGate k s`. -/
@[simp] theorem encodeGateRecord_length (k s : Nat) (g : PNP.OracleCircuit.Gate) :
    (encodeGateRecord k s g).length = wGate k s := by
  have hlen : ∀ (bw t x y : Nat),
      (encodeNatBits 3 t ++ encodeNatBits bw x ++ encodeNatBits bw y).length = 3 + 2 * bw := fun bw t x y => by
    simp only [List.length_append, encodeNatBits_length]; omega
  cases g <;> exact hlen (bitWidth (max k s)) _ _ _

/-- Fixed-width encoding of a circuit `C` into `genInLen k s` bits. -/
def encodeCircuitWord (k s : Nat) (C : PNP.OracleCircuit.Circuit) : Word :=
  ((List.range s).flatMap (fun j => encodeGateRecord k s (C.gates.getD j .falsum))) ++
    encodeNatBits (bitWidth (max k s)) C.output

private theorem flatMap_encodeGateRecord_length (k s m : Nat)
    (f : Nat → PNP.OracleCircuit.Gate) :
    ((List.range m).flatMap (fun j => encodeGateRecord k s (f j))).length = m * wGate k s := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        ih, encodeGateRecord_length, Nat.succ_mul]

/-- Encoded circuit word `encodeCircuitWord k s C` has fixed length `genInLen k s`. -/
@[simp] theorem encodeCircuitWord_length (k s : Nat) (C : PNP.OracleCircuit.Circuit) :
    (encodeCircuitWord k s C).length = genInLen k s := by
  unfold encodeCircuitWord genInLen
  rw [List.length_append, flatMap_encodeGateRecord_length, encodeNatBits_length]

private theorem lookup_flatMap_fixed (recFn : Nat → Word) (wLen : Nat)
    (hlen : ∀ j, (recFn j).length = wLen) (m j b : Nat) (hj : j < m) (hb : b < wLen) :
    PNP.OracleCircuit.lookup ((List.range m).flatMap recFn) (j * wLen + b) =
      PNP.OracleCircuit.lookup (recFn j) b := by
  induction m with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hpre_len : ((List.range m).flatMap recFn).length = m * wLen := by
        clear hj ih
        induction m with
        | zero => simp
        | succ m' ih' =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
              List.length_append, ih', hlen, Nat.succ_mul]
      by_cases hjm : j < m
      · have hidx : j * wLen + b < m * wLen := by
          have : (j + 1) * wLen ≤ m * wLen := Nat.mul_le_mul_right wLen hjm
          rw [Nat.succ_mul] at this
          omega
        unfold PNP.OracleCircuit.lookup
        let pre := (List.range m).flatMap recFn
        let full := pre ++ recFn m
        have heq : full[j * wLen + b]? = pre[j * wLen + b]? :=
          List.getElem?_append_left (hpre_len ▸ hidx)
        change full[j * wLen + b]?.getD false =
          PNP.OracleCircuit.lookup (recFn j) b
        rw [heq]
        exact ih hjm
      · have hjeq : j = m := by omega
        subst j
        unfold PNP.OracleCircuit.lookup
        let pre := (List.range m).flatMap recFn
        let r := recFn m
        let full := pre ++ r
        have heq : full[m * wLen + b]? = r[m * wLen + b - pre.length]? :=
          List.getElem?_append_right (by rw [hpre_len]; exact Nat.le_add_right _ _)
        change full[m * wLen + b]?.getD false = r[b]?.getD false
        rw [heq, hpre_len]
        have hsub : m * wLen + b - m * wLen = b := by omega
        rw [hsub]

private theorem lookup_encodeCircuitWord_record (k s : Nat) (C : PNP.OracleCircuit.Circuit)
    {j b : Nat} (hj : j < s) (hb : b < wGate k s) :
    PNP.OracleCircuit.lookup (encodeCircuitWord k s C) (j * wGate k s + b) =
      PNP.OracleCircuit.lookup (encodeGateRecord k s (C.gates.getD j .falsum)) b := by
  unfold encodeCircuitWord PNP.OracleCircuit.lookup
  have hpre_len : ((List.range s).flatMap
      (fun j => encodeGateRecord k s (C.gates.getD j .falsum))).length = s * wGate k s :=
    flatMap_encodeGateRecord_length k s s _
  have hidx : j * wGate k s + b < s * wGate k s := by
    have : (j + 1) * wGate k s ≤ s * wGate k s := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at this
    omega
  let pre := (List.range s).flatMap (fun j => encodeGateRecord k s (C.gates.getD j .falsum))
  let post := encodeNatBits (bitWidth (max k s)) C.output
  let full := pre ++ post
  have heq : full[j * wGate k s + b]? = pre[j * wGate k s + b]? :=
    List.getElem?_append_left (hpre_len ▸ hidx)
  change full[j * wGate k s + b]?.getD false =
    PNP.OracleCircuit.lookup (encodeGateRecord k s (C.gates.getD j .falsum)) b
  rw [heq]
  exact lookup_flatMap_fixed (fun j => encodeGateRecord k s (C.gates.getD j .falsum))
    (wGate k s) (fun _ => encodeGateRecord_length k s _) s j b hj hb

private theorem lookup_encodeCircuitWord_output (k s : Nat) (C : PNP.OracleCircuit.Circuit)
    {b : Nat} (hb : b < bitWidth (max k s)) :
    PNP.OracleCircuit.lookup (encodeCircuitWord k s C) (s * wGate k s + b) =
      Nat.testBit C.output b := by
  unfold encodeCircuitWord PNP.OracleCircuit.lookup
  have hpre_len : ((List.range s).flatMap
      (fun j => encodeGateRecord k s (C.gates.getD j .falsum))).length = s * wGate k s :=
    flatMap_encodeGateRecord_length k s s _
  let pre := (List.range s).flatMap (fun j => encodeGateRecord k s (C.gates.getD j .falsum))
  let post := encodeNatBits (bitWidth (max k s)) C.output
  let full := pre ++ post
  have heq : full[s * wGate k s + b]? = post[s * wGate k s + b - pre.length]? :=
    List.getElem?_append_right (by rw [hpre_len]; exact Nat.le_add_right _ _)
  rw [hpre_len] at heq
  have hsub : s * wGate k s + b - s * wGate k s = b := by omega
  rw [hsub] at heq
  change full[s * wGate k s + b]?.getD false = Nat.testBit C.output b
  rw [heq]
  exact encodeNatBits_lookup (bitWidth (max k s)) C.output b hb

private theorem list_getD_mem_of_lt (xs : List Nat) {i : Nat} (hi : i < xs.length) :
    xs.getD i 0 ∈ xs := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

private theorem off_bounds_of_lt {k s j : Nat} (hj : j < s) :
    j * wGate k s + 3 ≤ genInLen k s ∧
      j * wGate k s + 3 + bitWidth (max k s) ≤ genInLen k s ∧
      j * wGate k s + 3 + bitWidth (max k s) + bitWidth (max k s) ≤ genInLen k s ∧
      s * wGate k s + bitWidth (max k s) ≤ genInLen k s := by
  have hstep : (j + 1) * wGate k s ≤ s * wGate k s := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at hstep
  unfold genInLen
  unfold wGate at hstep ⊢
  omega

private theorem emitGateStep_spec {k s j : Nat} (hj : j < s) (xin : Word)
    {prevVals : List Nat}
    {gs : List PNP.OracleCircuit.Gate}
    (hpMem : ∀ v ∈ prevVals, v < gs.length)
    (hgs : GatesWF (genInLen k s) gs) (hp : GatesPure gs) (w : Word) :
    Extends gs (emitGateStep k s j xin prevVals gs).2 ∧
      (emitGateStep k s j xin prevVals gs).1 < (emitGateStep k s j xin prevVals gs).2.length ∧
      GatesWF (genInLen k s) (emitGateStep k s j xin prevVals gs).2 ∧
      GatesPure (emitGateStep k s j xin prevVals gs).2 ∧
      evalPureAt (emitGateStep k s j xin prevVals gs).2 w
          (emitGateStep k s j xin prevVals gs).1 =
        (let bw := bitWidth (max k s)
         let off := j * wGate k s
         let arg1Off := off + 3
         let arg2Off := off + 3 + bw
         let eqTag t := bitsMatch 3 off t w
         let match1 i := bitsMatch bw arg1Off i w
         let match2 i := bitsMatch bw arg2Off i w
         (eqTag 0 && false) ||
         ((eqTag 1 && true) ||
         ((eqTag 2 && (List.range k).any (fun i => match1 i && PNP.OracleCircuit.lookup xin i)) ||
         ((eqTag 3 && (List.range prevVals.length).any
            (fun i => match1 i && !(evalPureAt gs w (prevVals.getD i 0)))) ||
         ((eqTag 4 &&
            ((List.range prevVals.length).any (fun i => match1 i && evalPureAt gs w (prevVals.getD i 0)) &&
             (List.range prevVals.length).any (fun i => match2 i && evalPureAt gs w (prevVals.getD i 0)))) ||
          false))))) := by
  have hbnds := off_bounds_of_lt (k := k) (s := s) hj
  unfold emitGateStep
  dsimp only
  have sC0 := emitTagCase_spec (tag := 0) (gs₀ := gs) hbnds.1 w (emitBool false) false
    (fun gs' _ hgs' hp' => emitBool_spec (genInLen k s) false gs' hgs' hp' w)
    (Extends.refl gs) hgs hp
  rcases hC0 : emitTagCase (j * wGate k s) 0 (emitBool false) gs with ⟨idx0, gs0⟩
  rw [hC0] at sC0
  have sC1 := emitTagCase_spec (tag := 1) (gs₀ := gs) hbnds.1 w (emitBool true) true
    (fun gs' _ hgs' hp' => emitBool_spec (genInLen k s) true gs' hgs' hp' w)
    sC0.1 sC0.2.2.1 sC0.2.2.2.1
  rcases hC1 : emitTagCase (j * wGate k s) 1 (emitBool true) gs0 with ⟨idx1, gs1⟩
  rw [hC1] at sC1
  have sC2 := emitTagCase_spec (tag := 2) (gs₀ := gs) hbnds.1 w
    (emitMatchLoop (j * wGate k s + 3) (bitWidth (max k s))
      (fun i gs' => emitBool (PNP.OracleCircuit.lookup xin i) gs') k)
    ((List.range k).any (fun i =>
      bitsMatch (bitWidth (max k s)) (j * wGate k s + 3) i w &&
      PNP.OracleCircuit.lookup xin i))
    (fun gs' _ hgs' hp' =>
      emitMatchLoop_spec hbnds.2.1 (gs₀ := gs') w
        (fun i gs'' => emitBool (PNP.OracleCircuit.lookup xin i) gs'')
        (fun i => PNP.OracleCircuit.lookup xin i)
        (fun i _ gs'' _ hgs'' hp'' => emitBool_spec (genInLen k s) _ gs'' hgs'' hp'' w)
        (Extends.refl gs') hgs' hp')
    (sC0.1.trans sC1.1) sC1.2.2.1 sC1.2.2.2.1
  rcases hC2 : emitTagCase (j * wGate k s) 2
    (emitMatchLoop (j * wGate k s + 3) (bitWidth (max k s))
      (fun i gs' => emitBool (PNP.OracleCircuit.lookup xin i) gs') k) gs1 with ⟨idx2, gs2⟩
  rw [hC2] at sC2
  have sC3 := emitTagCase_spec (tag := 3) (gs₀ := gs) hbnds.1 w
    (emitMatchLoop (j * wGate k s + 3) (bitWidth (max k s))
      (fun i gs' => emitNot (prevVals.getD i 0) gs') prevVals.length)
    ((List.range prevVals.length).any (fun i =>
      bitsMatch (bitWidth (max k s)) (j * wGate k s + 3) i w &&
      !(evalPureAt gs w (prevVals.getD i 0))))
    (fun gs' hext' hgs' hp' =>
      emitMatchLoop_spec hbnds.2.1 (gs₀ := gs) w
        (fun i gs'' => emitNot (prevVals.getD i 0) gs'')
        (fun i => !(evalPureAt gs w (prevVals.getD i 0)))
        (fun i hi gs'' hext'' hgs'' hp'' => by
          have hmem : prevVals.getD i 0 < gs.length := hpMem _ (list_getD_mem_of_lt prevVals hi)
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
  have sC4 := emitTagCase_spec (tag := 4) (gs₀ := gs) hbnds.1 w
    (fun gs' =>
      let rLhs := emitMatchLoop (j * wGate k s + 3) (bitWidth (max k s))
        (fun i gs'' => emitAnd (prevVals.getD i 0) (prevVals.getD i 0) gs'') prevVals.length gs'
      let rRhs := emitMatchLoop (j * wGate k s + 3 + bitWidth (max k s)) (bitWidth (max k s))
        (fun i gs'' => emitAnd (prevVals.getD i 0) (prevVals.getD i 0) gs'') prevVals.length rLhs.2
      emitAnd rLhs.1 rRhs.1 rRhs.2)
    ((List.range prevVals.length).any (fun i =>
        bitsMatch (bitWidth (max k s)) (j * wGate k s + 3) i w &&
        evalPureAt gs w (prevVals.getD i 0)) &&
      (List.range prevVals.length).any (fun i =>
        bitsMatch (bitWidth (max k s)) (j * wGate k s + 3 + bitWidth (max k s)) i w &&
        evalPureAt gs w (prevVals.getD i 0)))
    (fun gs' hext' hgs' hp' => by
      dsimp only
      have sLhs := emitMatchLoop_spec hbnds.2.1 (gs₀ := gs) w
        (fun i gs'' => emitAnd (prevVals.getD i 0) (prevVals.getD i 0) gs'')
        (fun i => evalPureAt gs w (prevVals.getD i 0))
        (fun i hi gs'' hext'' hgs'' hp'' => by
          have hmem : prevVals.getD i 0 < gs.length := hpMem _ (list_getD_mem_of_lt prevVals hi)
          have hlt'' : prevVals.getD i 0 < gs''.length := Nat.lt_of_lt_of_le hmem hext''.length_le
          have sa := emitAnd_spec hlt'' hlt'' hgs'' hp'' w
          refine ⟨sa.1, sa.2.1, sa.2.2.1, sa.2.2.2.1, ?_⟩
          rw [sa.2.2.2.2, evalPureAt_extends hext'' w hmem, Bool.and_self])
        hext' hgs' hp'
      rcases hLhs : emitMatchLoop (j * wGate k s + 3) (bitWidth (max k s))
        (fun i gs'' => emitAnd (prevVals.getD i 0) (prevVals.getD i 0) gs'') prevVals.length gs' with ⟨idxL, gsL⟩
      rw [hLhs] at sLhs
      have sRhs := emitMatchLoop_spec hbnds.2.2.1 (gs₀ := gs) w
        (fun i gs'' => emitAnd (prevVals.getD i 0) (prevVals.getD i 0) gs'')
        (fun i => evalPureAt gs w (prevVals.getD i 0))
        (fun i hi gs'' hext'' hgs'' hp'' => by
          have hmem : prevVals.getD i 0 < gs.length := hpMem _ (list_getD_mem_of_lt prevVals hi)
          have hlt'' : prevVals.getD i 0 < gs''.length := Nat.lt_of_lt_of_le hmem hext''.length_le
          have sa := emitAnd_spec hlt'' hlt'' hgs'' hp'' w
          refine ⟨sa.1, sa.2.1, sa.2.2.1, sa.2.2.2.1, ?_⟩
          rw [sa.2.2.2.2, evalPureAt_extends hext'' w hmem, Bool.and_self])
        (hext'.trans sLhs.1) sLhs.2.2.1 sLhs.2.2.2.1
      rcases hRhs : emitMatchLoop (j * wGate k s + 3 + bitWidth (max k s)) (bitWidth (max k s))
        (fun i gs'' => emitAnd (prevVals.getD i 0) (prevVals.getD i 0) gs'') prevVals.length gsL with ⟨idxR, gsR⟩
      rw [hRhs] at sRhs
      have sA := emitAnd_spec (Nat.lt_of_lt_of_le sLhs.2.1 sRhs.1.length_le)
        sRhs.2.1 sRhs.2.2.1 sRhs.2.2.2.1 w
      refine ⟨sLhs.1.trans (sRhs.1.trans sA.1), sA.2.1, sA.2.2.1, sA.2.2.2.1, ?_⟩
      rw [sA.2.2.2.2, evalPureAt_extends sRhs.1 w sLhs.2.1, sLhs.2.2.2.2, sRhs.2.2.2.2])
    (sC0.1.trans (sC1.1.trans (sC2.1.trans sC3.1))) sC3.2.2.1 sC3.2.2.2.1
  rcases hC4 : emitTagCase (j * wGate k s) 4
    (fun gs' =>
      let rLhs := emitMatchLoop (j * wGate k s + 3) (bitWidth (max k s))
        (fun i gs'' => emitAnd (prevVals.getD i 0) (prevVals.getD i 0) gs'') prevVals.length gs'
      let rRhs := emitMatchLoop (j * wGate k s + 3 + bitWidth (max k s)) (bitWidth (max k s))
        (fun i gs'' => emitAnd (prevVals.getD i 0) (prevVals.getD i 0) gs'') prevVals.length rLhs.2
      emitAnd rLhs.1 rRhs.1 rRhs.2) gs3 with ⟨idx4, gs4⟩
  rw [hC4] at sC4
  have e04 : Extends gs0 gs4 := sC1.1.trans (sC2.1.trans (sC3.1.trans sC4.1))
  have e14 : Extends gs1 gs4 := sC2.1.trans (sC3.1.trans sC4.1)
  have e24 : Extends gs2 gs4 := sC3.1.trans sC4.1
  have e34 : Extends gs3 gs4 := sC4.1
  have hidxs : ∀ idx ∈ [idx0, idx1, idx2, idx3, idx4], idx < gs4.length := by
    intro idx hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact Nat.lt_of_lt_of_le sC0.2.1 e04.length_le
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact Nat.lt_of_lt_of_le sC1.2.1 e14.length_le
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact Nat.lt_of_lt_of_le sC2.2.1 e24.length_le
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact Nat.lt_of_lt_of_le sC3.2.1 e34.length_le
    · rw [List.mem_singleton.mp hmem]
      exact sC4.2.1
  have sOr := emitOrList_spec hidxs sC4.2.2.1 sC4.2.2.2.1 w
  refine ⟨(sC0.1.trans e04).trans sOr.1, sOr.2.1, sOr.2.2.1, sOr.2.2.2.1, ?_⟩
  rw [sOr.2.2.2.2]
  simp only [List.any_cons, List.any_nil]
  rw [evalPureAt_extends e04 w sC0.2.1, sC0.2.2.2.2,
    evalPureAt_extends e14 w sC1.2.1, sC1.2.2.2.2,
    evalPureAt_extends e24 w sC2.2.1, sC2.2.2.2.2,
    evalPureAt_extends e34 w sC3.2.1, sC3.2.2.2.2,
    sC4.2.2.2.2]

private theorem lookup_triple_left {a b c : Word} {k : Nat} (hk : k < a.length) :
    PNP.OracleCircuit.lookup (a ++ b ++ c) k = PNP.OracleCircuit.lookup a k := by
  unfold PNP.OracleCircuit.lookup
  have h1 : k < (a ++ b).length := by simp only [List.length_append]; omega
  rw [List.getElem?_append_left h1, List.getElem?_append_left hk]

private theorem lookup_triple_mid {a b c : Word} {k : Nat} (hk : k < b.length) :
    PNP.OracleCircuit.lookup (a ++ b ++ c) (a.length + k) = PNP.OracleCircuit.lookup b k := by
  unfold PNP.OracleCircuit.lookup
  have h1 : a.length + k < (a ++ b).length := by simp only [List.length_append]; omega
  rw [List.getElem?_append_left h1, List.getElem?_append_right (Nat.le_add_right _ _)]
  have hsub : a.length + k - a.length = k := by omega
  rw [hsub]

private theorem lookup_triple_right {a b c : Word} {k : Nat} :
    PNP.OracleCircuit.lookup (a ++ b ++ c) (a.length + b.length + k) = PNP.OracleCircuit.lookup c k := by
  unfold PNP.OracleCircuit.lookup
  have hlen : (a ++ b).length = a.length + b.length := List.length_append
  rw [List.getElem?_append_right (by omega), hlen]
  have hsub : a.length + b.length + k - (a.length + b.length) = k := by omega
  rw [hsub]

private theorem encodeGateRecord_fields_lookup (k s : Nat) (g : PNP.OracleCircuit.Gate) :
    let bw := bitWidth (max k s)
    let tag := match g with | .falsum => 0 | .verum => 1 | .input _ => 2 | .neg _ => 3 | .conj _ _ => 4 | .oracle _ => 0
    let a1 := match g with | .input i => i | .neg i => i | .conj a _ => a | _ => 0
    let a2 := match g with | .conj _ b => b | _ => 0
    (∀ b < 3, PNP.OracleCircuit.lookup (encodeGateRecord k s g) b = Nat.testBit tag b) ∧
    (∀ b < bw, PNP.OracleCircuit.lookup (encodeGateRecord k s g) (3 + b) = Nat.testBit a1 b) ∧
    (∀ b < bw, PNP.OracleCircuit.lookup (encodeGateRecord k s g) (3 + bw + b) = Nat.testBit a2 b) := by
  have htriple : ∀ (bw t x y : Nat),
      (∀ b < 3, PNP.OracleCircuit.lookup (encodeNatBits 3 t ++ encodeNatBits bw x ++ encodeNatBits bw y) b = Nat.testBit t b) ∧
      (∀ b < bw, PNP.OracleCircuit.lookup (encodeNatBits 3 t ++ encodeNatBits bw x ++ encodeNatBits bw y) (3 + b) = Nat.testBit x b) ∧
      (∀ b < bw, PNP.OracleCircuit.lookup (encodeNatBits 3 t ++ encodeNatBits bw x ++ encodeNatBits bw y) (3 + bw + b) = Nat.testBit y b) := by
    intro bw t x y
    have h3 : (encodeNatBits 3 t).length = 3 := encodeNatBits_length 3 t
    have hbw : (encodeNatBits bw x).length = bw := encodeNatBits_length bw x
    refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_⟩
    · rw [lookup_triple_left (h3.symm ▸ hb), encodeNatBits_lookup 3 t b hb]
    · rw [show 3 + b = (encodeNatBits 3 t).length + b from congrArg (· + b) h3.symm,
        lookup_triple_mid (hbw.symm ▸ hb), encodeNatBits_lookup bw x b hb]
    · rw [show 3 + bw + b = (encodeNatBits 3 t).length + (encodeNatBits bw x).length + b by rw [h3, hbw],
        lookup_triple_right, encodeNatBits_lookup bw y b hb]
  cases g <;> exact htriple (bitWidth (max k s)) _ _ _

private theorem eqTag_eq_decide {k s j t actual : Nat} (hj : j < s) (ht : t < 8) (ha : actual < 8)
    {C : PNP.OracleCircuit.Circuit}
    (hrec : ∀ b < 3, PNP.OracleCircuit.lookup (encodeGateRecord k s (C.gates.getD j .falsum)) b = Nat.testBit actual b) :
    bitsMatch 3 (j * wGate k s) t (encodeCircuitWord k s C) = decide (actual = t) := by
  apply bitsMatch_eq_decide ha ht
  intro b hb
  rw [lookup_encodeCircuitWord_record k s C hj (by unfold wGate; omega)]
  exact hrec b hb

private theorem any_match_eq_val {bw off m a : Nat} (ha : a < 2 ^ bw) (ham : a < m)
    (hm_lt : m ≤ 2 ^ bw) (w : Word) (f : Nat → Bool)
    (hw : ∀ b < bw, PNP.OracleCircuit.lookup w (off + b) = Nat.testBit a b) :
    (List.range m).any (fun i => bitsMatch bw off i w && f i) = f a := by
  have hdec : ∀ i < m, bitsMatch bw off i w = decide (a = i) := fun i hi =>
    bitsMatch_eq_decide ha (Nat.lt_of_lt_of_le hi hm_lt) hw
  by_cases hfa : f a = true
  · rw [hfa]
    apply List.any_eq_true.mpr
    refine ⟨a, List.mem_range.mpr ham, ?_⟩
    rw [hdec a ham, decide_eq_true rfl, hfa]
    rfl
  · have hfaf : f a = false := Bool.eq_false_iff.mpr hfa
    rw [hfaf]
    apply List.any_eq_false.mpr
    intro i hi
    have him : i < m := List.mem_range.mp hi
    rw [hdec i him]
    by_cases hai : a = i
    · subst hai; simp only [decide_true, hfaf, Bool.and_false]; exact Bool.false_ne_true
    · simp only [decide_eq_false hai, Bool.false_and]; exact Bool.false_ne_true

private theorem evalGateDispatch_eq {k s j actual : Nat} (hj : j < s) (ha : actual < 5)
    {C : PNP.OracleCircuit.Circuit}
    (hrec : ∀ b < 3, PNP.OracleCircuit.lookup (encodeGateRecord k s (C.gates.getD j .falsum)) b = Nat.testBit actual b)
    (v0 v1 v2 v3 v4 : Bool) :
    (let w := encodeCircuitWord k s C
     let off := j * wGate k s
     (bitsMatch 3 off 0 w && v0) ||
     ((bitsMatch 3 off 1 w && v1) ||
     ((bitsMatch 3 off 2 w && v2) ||
     ((bitsMatch 3 off 3 w && v3) ||
     ((bitsMatch 3 off 4 w && v4) || false))))) =
      (match actual with
       | 0 => v0
       | 1 => v1
       | 2 => v2
       | 3 => v3
       | _ => v4) := by
  have ha8 : actual < 8 := Nat.lt_trans ha (by decide)
  have h0 := eqTag_eq_decide hj (by decide : 0 < 8) ha8 hrec
  have h1 := eqTag_eq_decide hj (by decide : 1 < 8) ha8 hrec
  have h2 := eqTag_eq_decide hj (by decide : 2 < 8) ha8 hrec
  have h3 := eqTag_eq_decide hj (by decide : 3 < 8) ha8 hrec
  have h4 := eqTag_eq_decide hj (by decide : 4 < 8) ha8 hrec
  dsimp only
  rw [h0, h1, h2, h3, h4]
  match actual, ha with
  | 0, _ => exact Bool.or_false v0
  | 1, _ => exact Bool.or_false v1
  | 2, _ => exact Bool.or_false v2
  | 3, _ => exact Bool.or_false v3
  | 4, _ => exact Bool.or_false v4
  | _ + 5, ha => exact absurd ha (by omega)

private theorem emitEvalCircuitOnWord_spec {k s m : Nat} (hm : m ≤ s) (xin : Word)
    {gs : List PNP.OracleCircuit.Gate} (hgs : GatesWF (genInLen k s) gs) (hp : GatesPure gs) :
    let res := emitEvalCircuitOnWord k s xin m gs
    Extends gs res.2 ∧ res.1.length = m ∧ (∀ v ∈ res.1, v < res.2.length) ∧
      GatesWF (genInLen k s) res.2 ∧ GatesPure res.2 ∧
      ∀ (C : PNP.OracleCircuit.Circuit),
        IsPureCircuit C → C.WellFormed → C.varCount = k → C.gates.length ≤ s →
        ∀ j < m, j < C.gates.length →
          evalPureAt res.2 (encodeCircuitWord k s C) (res.1.getD j 0) = evalPureAt C.gates xin j := by
  induction m generalizing gs with
  | zero =>
      dsimp only [emitEvalCircuitOnWord]
      refine ⟨Extends.refl gs, rfl, (fun _ h => by cases h), hgs, hp, ?_⟩
      intro _ _ _ _ _ j hj
      exact absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
      have hm_lt : m < s := hm
      have ihSpec := ih (Nat.le_of_lt hm_lt) hgs hp
      dsimp only [emitEvalCircuitOnWord]
      rcases hprev_eq : emitEvalCircuitOnWord k s xin m gs with ⟨pIdxs, pGs⟩
      dsimp only at ihSpec
      rw [hprev_eq] at ihSpec
      have hsW := fun w => emitGateStep_spec hm_lt xin ihSpec.2.2.1 ihSpec.2.2.2.1 ihSpec.2.2.2.2.1 w
      rcases hstep_eq : emitGateStep k s m xin pIdxs pGs with ⟨sIdx, sGs⟩
      have hsInv := hsW []
      rw [hstep_eq] at hsInv
      have hStepExt : Extends pGs sGs := hsInv.1
      have hStepLt : sIdx < sGs.length := hsInv.2.1
      have hStepWF : GatesWF (genInLen k s) sGs := hsInv.2.2.1
      have hStepPure : GatesPure sGs := hsInv.2.2.2.1
      refine ⟨ihSpec.1.trans hStepExt, ?_, ?_, hStepWF, hStepPure, ?_⟩
      · simp only [List.length_append, List.length_singleton, ihSpec.2.1]
      · intro v hv
        simp only [List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact Nat.lt_of_lt_of_le (ihSpec.2.2.1 v hv) hStepExt.length_le
        · exact hStepLt
      · intro C hCp hCwf hCvar hCslen j hj hjC
        by_cases hjm : j < m
        · have hget : (pIdxs ++ [sIdx]).getD j 0 = pIdxs.getD j 0 := by
            have hj_len : j < pIdxs.length := by rw [ihSpec.2.1]; exact hjm
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj_len]
          rw [hget]
          have hmem : pIdxs.getD j 0 < pGs.length :=
            ihSpec.2.2.1 _ (list_getD_mem_of_lt pIdxs (by rw [ihSpec.2.1]; exact hjm))
          rw [evalPureAt_extends hStepExt (encodeCircuitWord k s C) hmem]
          exact ihSpec.2.2.2.2.2 C hCp hCwf hCvar hCslen j hjm hjC
        · have hjeq : j = m := by omega
          subst j
          have hget : (pIdxs ++ [sIdx]).getD m 0 = sIdx := by
            simp only [List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (ihSpec.2.1 ▸ Nat.le_refl m), ihSpec.2.1, Nat.sub_self]
            rfl
          have hsEval := (hsW (encodeCircuitWord k s C)).2.2.2.2
          rw [hstep_eq] at hsEval
          rw [hget, hsEval]
          have hmC : m < C.gates.length := hjC
          have hgetD_gate : C.gates.getD m .falsum = C.gates[m] := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmC, Option.getD_some]
          have hgPure : isPureGate C.gates[m] = true := hCp _ (List.getElem_mem hmC)
          have hgValid : PNP.OracleCircuit.Gate.valid C.varCount m C.gates[m] = true :=
            hCwf.2 ⟨m, hmC⟩
          have hflds := encodeGateRecord_fields_lookup k s C.gates[m]
          have hbw_k : k ≤ max k s := le_max_left k s
          have hbw_s : s ≤ max k s := le_max_right k s
          have hm_pow : m ≤ 2 ^ bitWidth (max k s) :=
            Nat.le_of_lt (lt_two_pow_bitWidth (max k s) m (Nat.le_trans (Nat.le_of_lt hm_lt) hbw_s))
          have hk_pow : k ≤ 2 ^ bitWidth (max k s) :=
            Nat.le_of_lt (lt_two_pow_bitWidth (max k s) k hbw_k)
          have h3b1 : ∀ u < bitWidth (max k s), 3 + u < wGate k s := by
            intro u hu; dsimp only [wGate]; clear * - hu; omega
          have h3b2 : ∀ u < bitWidth (max k s), 3 + bitWidth (max k s) + u < wGate k s := by
            intro u hu; dsimp only [wGate]; clear * - hu; omega
          have hfTag : ∀ {g : PNP.OracleCircuit.Gate} {t : Nat}, C.gates[m] = g →
              (∀ u < 3, PNP.OracleCircuit.lookup (encodeGateRecord k s g) u = Nat.testBit t u) →
              ∀ u < 3, PNP.OracleCircuit.lookup (encodeGateRecord k s (C.gates.getD m .falsum)) u = Nat.testBit t u :=
            fun hg ht u hu => by rw [hgetD_gate, hg]; exact ht u hu
          rw [evalPureAt_step hmC]
          cases hgate : C.gates[m] with
          | oracle _ => rw [hgate] at hgPure; cases hgPure
          | falsum =>
              rw [hgate] at hflds
              rw [evalGateDispatch_eq hm_lt (by decide : 0 < 5) (hfTag hgate hflds.1)]; rfl
          | verum =>
              rw [hgate] at hflds
              rw [evalGateDispatch_eq hm_lt (by decide : 1 < 5) (hfTag hgate hflds.1)]; rfl
          | input a =>
              rw [hgate] at hgValid hflds
              have ha_k : a < k := by rw [← hCvar]; exact of_decide_eq_true hgValid
              have ha_pow := lt_two_pow_bitWidth (max k s) a (Nat.le_trans (Nat.le_of_lt ha_k) hbw_k)
              rw [evalGateDispatch_eq hm_lt (by decide : 2 < 5) (hfTag hgate hflds.1)]; dsimp only
              apply any_match_eq_val ha_pow ha_k hk_pow
              intro u hu
              rw [Nat.add_assoc, lookup_encodeCircuitWord_record k s C hm_lt (h3b1 u hu), hgetD_gate, hgate]
              exact hflds.2.1 u hu
          | neg a =>
              rw [hgate] at hgValid hflds
              have ha_m : a < m := of_decide_eq_true hgValid
              have ha_pow := lt_two_pow_bitWidth (max k s) a (Nat.le_trans (Nat.le_of_lt (Nat.lt_trans ha_m hm_lt)) hbw_s)
              rw [evalGateDispatch_eq hm_lt (by decide : 3 < 5) (hfTag hgate hflds.1)]; dsimp only
              have hmatch1 : (List.range pIdxs.length).any (fun i =>
                  bitsMatch (bitWidth (max k s)) (m * wGate k s + 3) i (encodeCircuitWord k s C) &&
                  !(evalPureAt pGs (encodeCircuitWord k s C) (pIdxs.getD i 0))) =
                  !(evalPureAt pGs (encodeCircuitWord k s C) (pIdxs.getD a 0)) := by
                apply any_match_eq_val ha_pow (ihSpec.2.1.symm ▸ ha_m) (ihSpec.2.1.symm ▸ hm_pow)
                intro u hu
                rw [Nat.add_assoc, lookup_encodeCircuitWord_record k s C hm_lt (h3b1 u hu), hgetD_gate, hgate]
                exact hflds.2.1 u hu
              rw [hmatch1, ihSpec.2.2.2.2.2 C hCp hCwf hCvar hCslen a ha_m (Nat.lt_trans ha_m hmC)]
              simp only [PNP.OracleCircuit.Gate.eval]
              rw [lookup_evalGates_take_eq ha_m (Nat.le_of_lt hmC)]
          | conj a b =>
              rw [hgate] at hgValid hflds
              have hconj : a < m ∧ b < m := of_decide_eq_true hgValid
              have ha_m := hconj.1; have hb_m := hconj.2
              have ha_pow := lt_two_pow_bitWidth (max k s) a (Nat.le_trans (Nat.le_of_lt (Nat.lt_trans ha_m hm_lt)) hbw_s)
              have hb_pow := lt_two_pow_bitWidth (max k s) b (Nat.le_trans (Nat.le_of_lt (Nat.lt_trans hb_m hm_lt)) hbw_s)
              rw [evalGateDispatch_eq hm_lt (by decide : 4 < 5) (hfTag hgate hflds.1)]; dsimp only
              have hmatch1 : (List.range pIdxs.length).any (fun i =>
                  bitsMatch (bitWidth (max k s)) (m * wGate k s + 3) i (encodeCircuitWord k s C) &&
                  evalPureAt pGs (encodeCircuitWord k s C) (pIdxs.getD i 0)) =
                  evalPureAt pGs (encodeCircuitWord k s C) (pIdxs.getD a 0) := by
                apply any_match_eq_val ha_pow (ihSpec.2.1.symm ▸ ha_m) (ihSpec.2.1.symm ▸ hm_pow)
                intro u hu
                rw [Nat.add_assoc, lookup_encodeCircuitWord_record k s C hm_lt (h3b1 u hu), hgetD_gate, hgate]
                exact hflds.2.1 u hu
              have hmatch2 : (List.range pIdxs.length).any (fun i =>
                  bitsMatch (bitWidth (max k s)) (m * wGate k s + 3 + bitWidth (max k s)) i
                    (encodeCircuitWord k s C) &&
                  evalPureAt pGs (encodeCircuitWord k s C) (pIdxs.getD i 0)) =
                  evalPureAt pGs (encodeCircuitWord k s C) (pIdxs.getD b 0) := by
                apply any_match_eq_val hb_pow (ihSpec.2.1.symm ▸ hb_m) (ihSpec.2.1.symm ▸ hm_pow)
                intro u hu
                rw [Nat.add_assoc (m * wGate k s) 3, Nat.add_assoc (m * wGate k s),
                  lookup_encodeCircuitWord_record k s C hm_lt (h3b2 u hu), hgetD_gate, hgate]
                exact hflds.2.2 u hu
              rw [hmatch1, hmatch2,
                ihSpec.2.2.2.2.2 C hCp hCwf hCvar hCslen a ha_m (Nat.lt_trans ha_m hmC),
                ihSpec.2.2.2.2.2 C hCp hCwf hCvar hCslen b hb_m (Nat.lt_trans hb_m hmC)]
              simp only [PNP.OracleCircuit.Gate.eval]
              rw [lookup_evalGates_take_eq ha_m (Nat.le_of_lt hmC),
                lookup_evalGates_take_eq hb_m (Nat.le_of_lt hmC)]

private theorem emitSelectOutput_spec (k s : Nat) (xin : Word)
    {gs : List PNP.OracleCircuit.Gate} (hgs : GatesWF (genInLen k s) gs) (hp : GatesPure gs) :
    let res := emitSelectOutput k s xin gs
    Extends gs res.2 ∧ res.1 < res.2.length ∧ GatesWF (genInLen k s) res.2 ∧ GatesPure res.2 ∧
      ∀ (C : PNP.OracleCircuit.Circuit),
        IsPureCircuit C → C.WellFormed → C.varCount = k → C.gates.length ≤ s →
        evalPureAt res.2 (encodeCircuitWord k s C) res.1 = PNP.ConstructiveKarpLipton.evalPure C xin := by
  dsimp only [emitSelectOutput]
  have heval := emitEvalCircuitOnWord_spec (k := k) (s := s) (Nat.le_refl s) xin hgs hp
  let evalRes := emitEvalCircuitOnWord k s xin s gs
  have hbound : s * wGate k s + bitWidth (max k s) ≤ genInLen k s := Nat.le_refl _
  have hsLoop := fun w => emitMatchLoop_spec hbound (gs₀ := evalRes.2) w
    (fun o gs' => emitAnd (evalRes.1.getD o 0) (evalRes.1.getD o 0) gs')
    (fun o => evalPureAt evalRes.2 w (evalRes.1.getD o 0))
    (fun o ho gs' hext' hgs' hp' => by
      have ho_len : o < evalRes.1.length := by rw [heval.2.1]; exact ho
      have hmem : evalRes.1.getD o 0 < evalRes.2.length :=
        heval.2.2.1 _ (list_getD_mem_of_lt evalRes.1 ho_len)
      have hlt' : evalRes.1.getD o 0 < gs'.length := Nat.lt_of_lt_of_le hmem hext'.length_le
      have sa := emitAnd_spec hlt' hlt' hgs' hp' w
      refine ⟨sa.1, sa.2.1, sa.2.2.1, sa.2.2.2.1, ?_⟩
      rw [sa.2.2.2.2, evalPureAt_extends hext' w hmem, Bool.and_self])
    (Extends.refl evalRes.2) heval.2.2.2.1 heval.2.2.2.2.1
  refine ⟨heval.1.trans (hsLoop []).1, (hsLoop []).2.1, (hsLoop []).2.2.1, (hsLoop []).2.2.2.1, ?_⟩
  intro C hCp hCwf hCvar hCslen
  rw [(hsLoop (encodeCircuitWord k s C)).2.2.2.2]
  have hout_s : C.output < s := Nat.lt_of_lt_of_le hCwf.1 hCslen
  have hout_pow : C.output < 2 ^ bitWidth (max k s) :=
    lt_two_pow_bitWidth (max k s) C.output (Nat.le_trans (Nat.le_of_lt hout_s) (le_max_right k s))
  have hs_pow : s ≤ 2 ^ bitWidth (max k s) :=
    Nat.le_of_lt (lt_two_pow_bitWidth (max k s) s (le_max_right k s))
  rw [any_match_eq_val hout_pow hout_s hs_pow _ _
    (fun b hb => lookup_encodeCircuitWord_output k s C hb)]
  exact heval.2.2.2.2.2 C hCp hCwf hCvar hCslen C.output hout_s hCwf.1

private theorem emitAllWords_spec (k s : Nat) (ws : List Word)
    {gs : List PNP.OracleCircuit.Gate} (hgs : GatesWF (genInLen k s) gs) (hp : GatesPure gs) :
    let res := emitAllWords k s ws gs
    Extends gs res.2 ∧ (∀ o ∈ res.1, o < res.2.length) ∧
      GatesWF (genInLen k s) res.2 ∧ GatesPure res.2 ∧
      ∀ (C : PNP.OracleCircuit.Circuit),
        IsPureCircuit C → C.WellFormed → C.varCount = k → C.gates.length ≤ s →
        res.1.map (evalPureAt res.2 (encodeCircuitWord k s C)) =
          ws.map (PNP.ConstructiveKarpLipton.evalPure C) := by
  induction ws generalizing gs with
  | nil =>
      dsimp only [emitAllWords]
      refine ⟨Extends.refl gs, (fun _ h => by cases h), hgs, hp, ?_⟩
      intro _ _ _ _ _
      rfl
  | cons xin rest ih =>
      dsimp only [emitAllWords]
      have s1 := emitSelectOutput_spec k s xin hgs hp
      have sRest := ih s1.2.2.1 s1.2.2.2.1
      refine ⟨s1.1.trans sRest.1, ?_, sRest.2.2.1, sRest.2.2.2.1, ?_⟩
      · intro o ho
        rcases List.mem_cons.mp ho with rfl | ho
        · exact Nat.lt_of_lt_of_le s1.2.1 sRest.1.length_le
        · exact sRest.2.1 o ho
      · intro C hCp hCwf hCvar hCslen
        simp only [List.map_cons]
        rw [evalPureAt_extends sRest.1 (encodeCircuitWord k s C) s1.2.1,
          s1.2.2.2.2 C hCp hCwf hCvar hCslen,
          sRest.2.2.2.2 C hCp hCwf hCvar hCslen]

/-- `universalTTGen k s` is well-formed for all `k, s`. -/
theorem universalTTGen_wellFormed (k s : Nat) :
    (universalTTGen k s).WellFormed := by
  have h0_wf : GatesWF (genInLen k s) [] := fun i hi => absurd hi (Nat.not_lt_zero _)
  have h0_pure : GatesPure [] := fun _ hg => by cases hg
  have sp := emitAllWords_spec k s (PNP.ConstructiveKarpLipton.wordsOfLen k) h0_wf h0_pure
  exact ⟨sp.2.2.1, sp.2.1⟩

/-- `universalTTGen k s` is pure (oracle-free) for all `k, s`. -/
theorem universalTTGen_isPure (k s : Nat) :
    (universalTTGen k s).IsPure := by
  have h0_wf : GatesWF (genInLen k s) [] := fun i hi => absurd hi (Nat.not_lt_zero _)
  have h0_pure : GatesPure [] := fun _ hg => by cases hg
  have sp := emitAllWords_spec k s (PNP.ConstructiveKarpLipton.wordsOfLen k) h0_wf h0_pure
  exact sp.2.2.2.1

/-- **Universal Circuit Simulation Soundness**: `universalTTGen k s` outputs `circuitTable k C`
on `encodeCircuitWord k s C` for every well-formed pure `s`-gate circuit `C` on `k` inputs. -/
theorem universalTTGen_sound (k s : Nat) (C : PNP.OracleCircuit.Circuit)
    (hPure : IsPureCircuit C) (hWF : C.WellFormed) (hVar : C.varCount = k)
    (hSize : C.gates.length ≤ s) :
    evalMulti (universalTTGen k s) (encodeCircuitWord k s C) =
      PNP.ConstructiveKarpLipton.circuitTable k C := by
  have h0_wf : GatesWF (genInLen k s) [] := fun i hi => absurd hi (Nat.not_lt_zero _)
  have h0_pure : GatesPure [] := fun _ hg => by cases hg
  have sp := emitAllWords_spec k s (PNP.ConstructiveKarpLipton.wordsOfLen k) h0_wf h0_pure
  unfold evalMulti universalTTGen PNP.ConstructiveKarpLipton.circuitTable
  exact sp.2.2.2.2 C hPure hWF hVar hSize

private theorem three_mul_gates_le_encodeGates (gs : List PNP.OracleCircuit.Gate) :
    3 * gs.length ≤ (PNP.OracleCircuit.encodeGates gs).length := by
  induction gs with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
      change 3 * (g :: gs).length ≤
        (PNP.OracleCircuit.encodeGate g ++ PNP.OracleCircuit.encodeGates gs).length
      rw [List.length_append, List.length_cons]
      have hg3 : 3 ≤ (PNP.OracleCircuit.encodeGate g).length := by
        cases g <;> simp only [PNP.OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil] <;> omega
      omega

private theorem three_mul_gates_le_encode (C : PNP.OracleCircuit.Circuit) :
    3 * C.gates.length ≤ (PNP.OracleCircuit.encode C).length := by
  unfold PNP.OracleCircuit.encode
  simp only [List.length_append]
  have := three_mul_gates_le_encodeGates C.gates
  omega

/-- Pure (oracle-free) bounded bit-size circuit predicate, mirroring `HasCircuitOfBitSize`. -/
def PureHasCircuitOfBitSize (L : Word → Bool) (n S : Nat) : Prop :=
  ∃ C : PNP.OracleCircuit.Circuit,
    IsPureCircuit C ∧ (PNP.OracleCircuit.encode C).length ≤ S ∧
      PNP.ConstructiveKarpLipton.ComputesSlice C L n

/-- **Korten (2021) Reduction Theorem**:
any `AVOID` witness `y` for `universalTTGen k s` defines an explicit truth table of length `2 ^ k`
that cannot be computed by any well-formed pure `s`-gate circuit (nor any `3 * s`-bit pure circuit),
regardless of whether `universalTTGen k s` stretches (and when `genInLen k s < 2 ^ k`, `avoidSearch`
constructs such a witness unconditionally). -/
theorem avoid_solver_implies_explicit_hard_truth_table (k s : Nat) (y : Word)
    (hy : IsAvoidSolution (universalTTGen k s) y) :
    y.length = 2 ^ k ∧
      (¬ ∃ C : PNP.OracleCircuit.Circuit,
        IsPureCircuit C ∧ C.WellFormed ∧ C.varCount = k ∧ C.gates.length ≤ s ∧
          PNP.ConstructiveKarpLipton.circuitTable k C = y) ∧
      (¬ PureHasCircuitOfBitSize (PNP.ConstructiveKarpLipton.evalTable k y) k (3 * s)) := by
  have hy_len : y.length = 2 ^ k := by
    simpa [universalTTGen_outputs_length] using hy.1
  refine ⟨hy_len, ?_, ?_⟩
  · rintro ⟨C, hCp, hCwf, hCvar, hCslen, htab⟩
    apply hy.2 (encodeCircuitWord k s C) (encodeCircuitWord_length k s C)
    rw [universalTTGen_sound k s C hCp hCwf hCvar hCslen, htab]
  · rintro ⟨C, hCp, hEncLen, hCwf, hCvar, hSlice⟩
    have hGatesLe : C.gates.length ≤ s := by
      have h3 := three_mul_gates_le_encode C
      omega
    apply hy.2 (encodeCircuitWord k s C) (encodeCircuitWord_length k s C)
    rw [universalTTGen_sound k s C hCp hCwf hCvar hGatesLe]
    have htab : PNP.ConstructiveKarpLipton.circuitTable k C = y := by
      unfold PNP.ConstructiveKarpLipton.circuitTable
      have hmap :
          (PNP.ConstructiveKarpLipton.wordsOfLen k).map (PNP.ConstructiveKarpLipton.evalPure C) =
            (PNP.ConstructiveKarpLipton.wordsOfLen k).map
              (PNP.ConstructiveKarpLipton.evalTable k y) := by
        refine List.map_congr_left fun z hz => ?_
        exact hSlice z ((PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff k z).mp hz)
      rw [hmap]
      exact PNP.ConstructiveKarpLipton.map_evalTable_eq_of_length hy_len
    exact htab

/-! ### Li–Tell (`ECCC TR26-233` Rev #1) Time–Space–Alternation Plasticity Bridge -/

/-- Recursive `d`-round alternating waypoint simulation predicate over `SATTimeSpaceTradeoff.stepPadSpace`:
existentially guesses `b + 1` space-`S` waypoints and universally checks all `b` sub-intervals
at alternation level `d - 1`, matching Williams/Li–Tell tree-evaluation compression. -/
def AltWaypointCheck (p : PNP.BinaryMachine.Program) (S : Nat) :
    Nat → Nat → Nat → PNP.BinaryMachine.Config → PNP.BinaryMachine.Config → Prop
  | 0, _, L, c₀, c₁ => PNP.SATTimeSpaceTradeoff.stepPadSpace p S L c₀ = some c₁
  | d + 1, b, L, c₀, c₁ =>
      ∃ cs : Fin (b + 1) → PNP.BinaryMachine.Config,
        cs 0 = c₀ ∧
        cs ⟨b, Nat.lt_succ_self b⟩ = c₁ ∧
        (∀ j : Fin (b + 1), PNP.SATTimeSpaceTradeoff.SpaceBounded S (cs j)) ∧
        (∀ j : Fin b, AltWaypointCheck p S d b L (cs j.castSucc) (cs j.succ))

/-- **Time–Space–Alternation Plasticity Theorem**:
any deterministic time-`T` (`T = b ^ d * L`) space-`S`-bounded run is exact-equivalent to
a `d`-alternation block-respecting waypoint check with space-`S` checkpoints and leaf block time `L`. -/
theorem plasticity_time_to_space_alternation_tradeoff
    (p : PNP.BinaryMachine.Program) (S d b L : Nat)
    (c₀ c₁ : PNP.BinaryMachine.Config) :
    AltWaypointCheck p S d b L c₀ c₁ ↔
      PNP.SATTimeSpaceTradeoff.stepPadSpace p S (b ^ d * L) c₀ = some c₁ := by
  induction d generalizing c₀ c₁ with
  | zero =>
      simp [AltWaypointCheck]
  | succ d ih =>
      have hmul : b ^ (d + 1) * L = b * (b ^ d * L) := by
        rw [Nat.pow_succ, Nat.mul_comm (b ^ d) b, Nat.mul_assoc]
      rw [hmul, PNP.SATTimeSpaceTradeoff.steps_pad_split_waypoints p S b (b ^ d * L) c₀ c₁]
      constructor
      · rintro ⟨cs, h0, hb, hsp, hstep⟩
        exact ⟨cs, h0, hb, hsp, fun j => (ih (cs j.castSucc) (cs j.succ)).mp (hstep j)⟩
      · rintro ⟨cs, h0, hb, hsp, hstep⟩
        exact ⟨cs, h0, hb, hsp, fun j => (ih (cs j.castSucc) (cs j.succ)).mpr (hstep j)⟩

/-- Direct single-level (`d = 1`, `b = √(T/S)`) space-compressed waypoint instantiation
wired directly to `SATTimeSpaceTradeoff.space_compressed_sigma2_tableau_size`. -/
theorem plasticity_sqrt_time_space_witness
    (p : PNP.BinaryMachine.Program) (x : Word) (S T : Nat)
    (hS : 1 ≤ S) (hST : S ≤ T) (c_halt : PNP.BinaryMachine.Config)
    (hrun : let b := (T / S).sqrt; let L := (T + b - 1) / b;
      PNP.SATTimeSpaceTradeoff.stepPadSpace p S (b * L) (PNP.BinaryMachine.initial x) = some c_halt) :
    let b := (T / S).sqrt
    let L := (T + b - 1) / b
    1 ≤ b ∧
      T ≤ b * L ∧
      b * S ≤ (T * S).sqrt ∧
      L ≤ 5 * (T * S).sqrt + 1 ∧
      AltWaypointCheck p S 1 b L (PNP.BinaryMachine.initial x) c_halt ∧
      ∃ cs : List PNP.BinaryMachine.Config,
        cs.length = b + 1 ∧
        ((∀ c ∈ cs, c.1 ≤ p.length) →
          (PNP.SATTimeSpaceTradeoff.encodeWaypoints p.length S cs).length ≤
            (b + 1) * (p.length + 2 * S + 5)) := by
  have hcomp := PNP.SATTimeSpaceTradeoff.space_compressed_sigma2_tableau_size p x S T hS hST c_halt
  dsimp only at hcomp hrun ⊢
  rcases hcomp with ⟨hb1, hTle, hbSle, hLle, heqv⟩
  obtain ⟨csFn, w, hw_eq, _, hwp_bound, _⟩ := heqv.mp hrun
  have h1 : AltWaypointCheck p S 1 (T / S).sqrt ((T + (T / S).sqrt - 1) / (T / S).sqrt)
      (PNP.BinaryMachine.initial x) c_halt := by
    rw [plasticity_time_to_space_alternation_tradeoff, Nat.pow_one]
    exact hrun
  refine ⟨hb1, hTle, hbSle, hLle, h1, List.ofFn csFn, List.length_ofFn, ?_⟩
  intro hpc
  rw [← hw_eq]
  apply hwp_bound
  intro j
  exact hpc (csFn j) (List.mem_ofFn.mpr ⟨j, rfl⟩)

/-- **Li–Tell (`TR26-233`) Dichotomy: `AVOID` Hardness vs. Time–Space Plasticity & Circuit Compression**:
for any `k, s` with stretching `universalTTGen k s` (`genInLen k s < 2 ^ k`) and any target
truth-table word `y` of length `2 ^ k`:
1. Totality unconditionally guarantees some explicit hard truth table outside `s`-gate pure circuits.
2. Either `y` itself solves `AVOID` (giving an explicit lower bound via
   `avoid_solver_implies_explicit_hard_truth_table`), OR `y` compresses succinctly into a `genInLen k s`-bit
   generator seed `w` (`y ∈ mappedRange (universalTTGen k s)`).
3. Combined with `plasticity_time_to_space_alternation_tradeoff`, any machine simulating `T = b ^ d * L`
   steps in space `S` simultaneously admits `d`-level waypoint compression. -/
theorem avoid_hardness_vs_time_space_plasticity (k s : Nat)
    (hStretch : genInLen k s < 2 ^ k) (y : Word) (hy_len : y.length = 2 ^ k) :
    (∃ yHard : Word,
      IsAvoidSolution (universalTTGen k s) yHard ∧
      ¬ PureHasCircuitOfBitSize (PNP.ConstructiveKarpLipton.evalTable k yHard) k (3 * s)) ∧
    ((IsAvoidSolution (universalTTGen k s) y ∧
        ¬ PureHasCircuitOfBitSize (PNP.ConstructiveKarpLipton.evalTable k y) k (3 * s)) ∨
     (∃ w : Word, w.length = genInLen k s ∧ evalMulti (universalTTGen k s) w = y)) := by
  have hGenStretch : IsStretchingGenerator (universalTTGen k s) := by
    rw [IsStretchingGenerator, universalTTGen_inLen, universalTTGen_outputs_length]
    exact hStretch
  obtain ⟨yHard, hyHard⟩ := avoid_always_has_solution (universalTTGen k s) hGenStretch
  have hHard := avoid_solver_implies_explicit_hard_truth_table k s yHard hyHard
  refine ⟨⟨yHard, hyHard, hHard.2.2⟩, ?_⟩
  by_cases hIn : y ∈ mappedRange (universalTTGen k s)
  · right
    rcases List.mem_map.mp hIn with ⟨w, hw_mem, hw_eq⟩
    exact ⟨w, (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff (genInLen k s) w).mp hw_mem, hw_eq⟩
  · left
    have hAvoidY : IsAvoidSolution (universalTTGen k s) y := by
      refine ⟨by rw [universalTTGen_outputs_length]; exact hy_len, ?_⟩
      intro w hw heq
      apply hIn
      exact List.mem_map.mpr
        ⟨w, (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff (genInLen k s) w).mpr hw, heq⟩
    exact ⟨hAvoidY, (avoid_solver_implies_explicit_hard_truth_table k s y hAvoidY).2.2⟩

/-- **Model-Sensitivity Guard:**
`SATTimeSpaceTradeoff.barrierModel` collapses `SAT` to `DTIME[2] ∩ SPACE[0]`, establishing
that unconditional `DTIME[t] ⊆ DSPACE[√t]` or time–space lower bounds cannot hold over arbitrary
`TimeSpaceSystem`s without concrete block/waypoint hypotheses. -/
theorem plasticity_model_sensitivity_guard :
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model

end L13a

/-!
## Section 2: Nondeterministic Levin Complexity `nKt` and Symmetry-of-Information Asymmetry
-/

section L13b

/-- Prefix-free LSB-first `w`-bit encoding of a natural number `n`. -/
def encodeNatPFBits : Nat → Nat → Word
  | 0, _ => []
  | w + 1, n => decide (n % 2 = 1) :: encodeNatPFBits w (n / 2)

/-- `encodeNatPFBits w n` has length `w`. -/
@[simp] theorem encodeNatPFBits_length (w n : Nat) :
    (encodeNatPFBits w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [encodeNatPFBits, ih]

/-- Inverse of `encodeNatPFBits` on binary words. -/
def decodeNatBits : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * decodeNatBits bs

/-- `decodeNatBits (encodeNatPFBits w n) = n % 2 ^ w`. -/
theorem decodeNatBits_encodeNatPFBits (w n : Nat) :
    decodeNatBits (encodeNatPFBits w n) = n % 2 ^ w := by
  induction w generalizing n with
  | zero =>
      rw [encodeNatPFBits, decodeNatBits, Nat.pow_zero, Nat.mod_one]
  | succ w ih =>
      simp only [encodeNatPFBits, decodeNatBits, ih]
      have hbit : (if decide (n % 2 = 1) then 1 else 0) = n % 2 := by
        rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
      rw [hbit, Nat.pow_succ']
      have h1 : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
      have h2 : 2 ^ w * (n / 2 / 2 ^ w) + n / 2 % 2 ^ w = n / 2 := Nat.div_add_mod (n / 2) (2 ^ w)
      have hmul : n = (2 * 2 ^ w) * (n / 2 / 2 ^ w) + (n % 2 + 2 * (n / 2 % 2 ^ w)) := by
        rw [← h2] at h1
        rw [Nat.mul_add, ← Nat.mul_assoc] at h1
        omega
      have hlt : n % 2 + 2 * (n / 2 % 2 ^ w) < 2 * 2 ^ w := by
        have hm := Nat.mod_lt (n / 2) (Nat.pow_pos (by decide : 0 < 2) (n := w))
        omega
      conv_rhs => rw [hmul]
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Prefix-free `O(log n)` encoding of natural numbers via unary bit-width + `encodeNatPFBits`. -/
def encodeLenPF (n : Nat) : Word :=
  PNP.OracleCircuit.unary (bitWidth n) ++ encodeNatPFBits (bitWidth n) n

/-- Bit length of `encodeLenPF n` is `2 * bitWidth n + 1`. -/
@[simp] theorem encodeLenPF_length (n : Nat) :
    (encodeLenPF n).length = 2 * bitWidth n + 1 := by
  simp [encodeLenPF, PNP.OracleCircuit.unary_length, encodeNatPFBits_length]
  omega

/-- Parse a prefix-free length-prefixed natural number. -/
def parseLenPF (xs : Word) : Option (Nat × Word) := do
  let (w, tail) ← PNP.OracleCircuit.parseUnary xs
  if w ≤ tail.length then
    some (decodeNatBits (tail.take w), tail.drop w)
  else
    none

/-- Prefix-free round-trip identity `parseLenPF (encodeLenPF n ++ rest) = some (n, rest)`. -/
@[simp] theorem parseLenPF_append (n : Nat) (rest : Word) :
    parseLenPF (encodeLenPF n ++ rest) = some (n, rest) := by
  unfold parseLenPF encodeLenPF
  rw [List.append_assoc, PNP.OracleCircuit.parseUnary_append]
  dsimp only [bind, Option.bind]
  have hle : bitWidth n ≤ (encodeNatPFBits (bitWidth n) n ++ rest).length := by
    rw [List.length_append, encodeNatPFBits_length]
    exact Nat.le_add_right _ _
  have htake : (encodeNatPFBits (bitWidth n) n ++ rest).take (bitWidth n) =
      encodeNatPFBits (bitWidth n) n :=
    List.take_left' (encodeNatPFBits_length (bitWidth n) n)
  have hdrop : (encodeNatPFBits (bitWidth n) n ++ rest).drop (bitWidth n) = rest :=
    List.drop_left' (encodeNatPFBits_length (bitWidth n) n)
  have hmod : n % 2 ^ bitWidth n = n :=
    Nat.mod_eq_of_lt (lt_two_pow_bitWidth n n (Nat.le_refl n))
  simp only [hle, ↓reduceIte, htake, hdrop, decodeNatBits_encodeNatPFBits, hmod]

/-- Self-delimiting binary pairing `⟨x, y⟩ = encodeLenPF |x| ++ x ++ y`. -/
def pairWord (x y : Word) : Word :=
  encodeLenPF x.length ++ x ++ y

/-- Exact bit length of self-delimiting pair `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = x.length + y.length + 2 * bitWidth x.length + 1 := by
  simp [pairWord, encodeLenPF_length]
  omega

/-- Parse a self-delimiting binary pair `⟨x, y⟩`. -/
def parsePairWord (xs : Word) : Option (Word × Word) := do
  let (len, tail) ← parseLenPF xs
  if len ≤ tail.length then
    some (tail.take len, tail.drop len)
  else
    none

/-- Round-trip identity `parsePairWord (pairWord x y) = some (x, y)`. -/
@[simp] theorem parsePairWord_pairWord (x y : Word) :
    parsePairWord (pairWord x y) = some (x, y) := by
  unfold parsePairWord pairWord
  rw [List.append_assoc, parseLenPF_append]
  dsimp only [bind, Option.bind]
  have hle : x.length ≤ (x ++ y).length := by
    rw [List.length_append]
    exact Nat.le_add_right _ _
  have htake : (x ++ y).take x.length = x := List.take_left' rfl
  have hdrop : (x ++ y).drop x.length = y := List.drop_left' rfl
  simp only [hle, ↓reduceIte, htake, hdrop]

/-- Injectivity of self-delimiting binary pairing `pairWord`. -/
theorem pairWord_inj {x₁ y₁ x₂ y₂ : Word} (h : pairWord x₁ y₁ = pairWord x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hp := congrArg parsePairWord h
  simp only [parsePairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at hp
  exact hp

/-- Encode a list of natural numbers using `encodeLenPF`. -/
def encodeLenListPF (xs : List Nat) : Word := xs.flatMap encodeLenPF

/-- Prefix-free parser decoding `n` natural numbers encoded via `encodeLenListPF`. -/
def parseLenListPF : Nat → Word → Option (List Nat × Word)
  | 0, xs => some ([], xs)
  | n + 1, xs => do
      let (v, tail) ← parseLenPF xs
      let (vs, rest) ← parseLenListPF n tail
      pure (v :: vs, rest)

/-- Prefix-free round-trip identity for `parseLenListPF` on `encodeLenListPF`. -/
@[simp] theorem parseLenListPF_append (xs : List Nat) (rest : Word) :
    parseLenListPF xs.length (encodeLenListPF xs ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      unfold encodeLenListPF
      simp only [List.flatMap_cons, List.append_assoc, List.length_cons,
        parseLenListPF, parseLenPF_append, Option.bind_some, Option.pure_def,
        Option.bind_eq_bind]
      change (parseLenListPF xs.length (encodeLenListPF xs ++ rest)).bind
        (fun a => some (x :: a.1, a.2)) = some (x :: xs, rest)
      rw [ih]
      rfl

/-- Encode an `OracleCircuit.Gate` using `encodeLenPF` (logarithmic index cost). -/
def encodeGatePF : PNP.OracleCircuit.Gate → Word
  | .falsum => [false, false, false]
  | .verum => [false, false, true]
  | .input i => [false, true, false] ++ encodeLenPF i
  | .neg i => [false, true, true] ++ encodeLenPF i
  | .conj i j => [true, false, false] ++ encodeLenPF i ++ encodeLenPF j
  | .oracle is => [true, false, true] ++ encodeLenPF is.length ++ encodeLenListPF is

/-- Prefix-free parser for `OracleCircuit.Gate` inverse to `encodeGatePF`. -/
def parseGatePF : Word → Option (PNP.OracleCircuit.Gate × Word)
  | false :: false :: false :: xs => some (.falsum, xs)
  | false :: false :: true :: xs => some (.verum, xs)
  | false :: true :: false :: xs => (parseLenPF xs).map (fun p => (.input p.1, p.2))
  | false :: true :: true :: xs => (parseLenPF xs).map (fun p => (.neg p.1, p.2))
  | true :: false :: false :: xs => do
      let (i, tail) ← parseLenPF xs
      let (j, rest) ← parseLenPF tail
      pure (.conj i j, rest)
  | true :: false :: true :: xs => do
      let (n, tail) ← parseLenPF xs
      let (is, rest) ← parseLenListPF n tail
      pure (.oracle is, rest)
  | _ => none

/-- Prefix-free round-trip identity for `parseGatePF` on `encodeGatePF`. -/
@[simp] theorem parseGatePF_append (g : PNP.OracleCircuit.Gate) (rest : Word) :
    parseGatePF (encodeGatePF g ++ rest) = some (g, rest) := by
  cases g <;>
    simp only [encodeGatePF, List.cons_append, List.nil_append, List.append_assoc] <;>
    unfold parseGatePF <;>
    simp only [Option.map, bind, Option.bind, parseLenPF_append, parseLenListPF_append, Option.pure_def]

/-- Concatenate prefix-free encodings of all gates in `gs`. -/
def encodeGatesPF (gs : List PNP.OracleCircuit.Gate) : Word := gs.flatMap encodeGatePF

/-- Prefix-free parser decoding `n` gates encoded via `encodeGatesPF`. -/
def parseGatesPF : Nat → Word → Option (List PNP.OracleCircuit.Gate × Word)
  | 0, xs => some ([], xs)
  | n + 1, xs => do
      let (g, tail) ← parseGatePF xs
      let (gs, rest) ← parseGatesPF n tail
      pure (g :: gs, rest)

/-- Prefix-free round-trip identity for `parseGatesPF` on `encodeGatesPF`. -/
@[simp] theorem parseGatesPF_append (gs : List PNP.OracleCircuit.Gate) (rest : Word) :
    parseGatesPF gs.length (encodeGatesPF gs ++ rest) = some (gs, rest) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      unfold encodeGatesPF
      simp only [List.flatMap_cons, List.append_assoc, List.length_cons,
        parseGatesPF, parseGatePF_append, Option.bind_some, Option.pure_def,
        Option.bind_eq_bind]
      change (parseGatesPF gs.length (encodeGatesPF gs ++ rest)).bind
        (fun a => some (g :: a.1, a.2)) = some (g :: gs, rest)
      rw [ih]
      rfl

/-- Prefix-free encoding of a `MultiOutputCircuit`. -/
def encodeMultiPF (G : MultiOutputCircuit) : Word :=
  encodeLenPF G.inLen ++ encodeLenPF G.gates.length ++ encodeLenPF G.outputs.length ++
    encodeGatesPF G.gates ++ encodeLenListPF G.outputs

/-- Prefix-free parser for `MultiOutputCircuit` inverse to `encodeMultiPF`. -/
def parseMultiPF (xs : Word) : Option (MultiOutputCircuit × Word) := do
  let (inLen, tail) ← parseLenPF xs
  let (numGates, tail) ← parseLenPF tail
  let (numOuts, tail) ← parseLenPF tail
  let (gates, tail) ← parseGatesPF numGates tail
  let (outputs, rest) ← parseLenListPF numOuts tail
  pure (⟨inLen, gates, outputs⟩, rest)

/-- Prefix-free round-trip identity for `parseMultiPF` on `encodeMultiPF`. -/
@[simp] theorem parseMultiPF_append (G : MultiOutputCircuit) (rest : Word) :
    parseMultiPF (encodeMultiPF G ++ rest) = some (G, rest) := by
  unfold parseMultiPF encodeMultiPF
  dsimp only [bind, Option.bind]
  simp only [List.append_assoc, parseLenPF_append, parseGatesPF_append, parseLenListPF_append,
    Option.pure_def]

/-- Concrete two-tape (`aux`, `wit`) deterministic prefix-free evaluator syntax for `Kt` and `nKt`.
All 16 4-bit opcodes have linear prefix-free binary descriptions (`encodeDetProg`) and exact
structural step accounting (`detRun`). -/
inductive DetProg where
  | constWord (w : Word)
  | echoAux
  | echoWit
  | fstPair
  | sndPair
  | swapPair
  | guardExp (k : Nat) (p : DetProg)
  | withEmptyWit (p : DetProg)
  | withWitFst (p : DetProg)
  | withWitSnd (p : DetProg)
  | multiCircuit (G : MultiOutputCircuit)
  | pipe (p₁ p₂ : DetProg)
  | pairPipe (p₁ p₂ : DetProg)
  | ifEqEmit (p₁ p₂ pOut : DetProg)
  | wrapTrue (p : DetProg)
  | unwrapTrue (p : DetProg)

/-- Prefix-free binary description of `DetProg`. -/
def encodeDetProg : DetProg → Word
  | .constWord w => [false, false, false, false] ++ encodeLenPF w.length ++ w
  | .echoAux => [false, false, false, true]
  | .echoWit => [false, false, true, false]
  | .fstPair => [false, false, true, true]
  | .sndPair => [false, true, false, false]
  | .swapPair => [false, true, false, true]
  | .guardExp k p => [false, true, true, false] ++ encodeLenPF k ++ encodeDetProg p
  | .withEmptyWit p => [false, true, true, true] ++ encodeDetProg p
  | .withWitFst p => [true, false, false, false] ++ encodeDetProg p
  | .withWitSnd p => [true, false, false, true] ++ encodeDetProg p
  | .multiCircuit G => [true, false, true, false] ++ encodeMultiPF G
  | .pipe p₁ p₂ => [true, false, true, true] ++ encodeDetProg p₁ ++ encodeDetProg p₂
  | .pairPipe p₁ p₂ => [true, true, false, false] ++ encodeDetProg p₁ ++ encodeDetProg p₂
  | .ifEqEmit p₁ p₂ pOut =>
      [true, true, false, true] ++ encodeDetProg p₁ ++ encodeDetProg p₂ ++ encodeDetProg pOut
  | .wrapTrue p => [true, true, true, false] ++ encodeDetProg p
  | .unwrapTrue p => [true, true, true, true] ++ encodeDetProg p

/-- Every `DetProg` encoding has length at least `4` (its 4-bit opcode header). -/
theorem encodeDetProg_length_ge_four (p : DetProg) : 4 ≤ (encodeDetProg p).length := by
  have h4 : ∀ (a b c d : Bool) (t : Word), 4 ≤ (a :: b :: c :: d :: t).length := fun _ _ _ _ _ => Nat.le_add_left 4 _
  cases p <;> simp only [encodeDetProg, List.cons_append, List.nil_append, List.append_assoc] <;> apply h4

/-- Fuel-bounded prefix-free parser for `encodeDetProg`. -/
def parseDetProgAux : Nat → Word → Option (DetProg × Word)
  | 0, _ => none
  | _ + 1, false :: false :: false :: false :: tail => do
      let (len, rest) ← parseLenPF tail
      if len ≤ rest.length then some (.constWord (rest.take len), rest.drop len) else none
  | _ + 1, false :: false :: false :: true :: tail => some (.echoAux, tail)
  | _ + 1, false :: false :: true :: false :: tail => some (.echoWit, tail)
  | _ + 1, false :: false :: true :: true :: tail => some (.fstPair, tail)
  | _ + 1, false :: true :: false :: false :: tail => some (.sndPair, tail)
  | _ + 1, false :: true :: false :: true :: tail => some (.swapPair, tail)
  | fuel + 1, false :: true :: true :: false :: tail => do
      let (k, tail₁) ← parseLenPF tail
      let (p, rest) ← parseDetProgAux fuel tail₁
      some (.guardExp k p, rest)
  | fuel + 1, false :: true :: true :: true :: tail => do
      let (p, rest) ← parseDetProgAux fuel tail
      some (.withEmptyWit p, rest)
  | fuel + 1, true :: false :: false :: false :: tail => do
      let (p, rest) ← parseDetProgAux fuel tail
      some (.withWitFst p, rest)
  | fuel + 1, true :: false :: false :: true :: tail => do
      let (p, rest) ← parseDetProgAux fuel tail
      some (.withWitSnd p, rest)
  | _ + 1, true :: false :: true :: false :: tail => do
      let (G, rest) ← parseMultiPF tail
      some (.multiCircuit G, rest)
  | fuel + 1, true :: false :: true :: true :: tail => do
      let (p₁, tail₁) ← parseDetProgAux fuel tail
      let (p₂, rest) ← parseDetProgAux fuel tail₁
      some (.pipe p₁ p₂, rest)
  | fuel + 1, true :: true :: false :: false :: tail => do
      let (p₁, tail₁) ← parseDetProgAux fuel tail
      let (p₂, rest) ← parseDetProgAux fuel tail₁
      some (.pairPipe p₁ p₂, rest)
  | fuel + 1, true :: true :: false :: true :: tail => do
      let (p₁, tail₁) ← parseDetProgAux fuel tail
      let (p₂, tail₂) ← parseDetProgAux fuel tail₁
      let (pOut, rest) ← parseDetProgAux fuel tail₂
      some (.ifEqEmit p₁ p₂ pOut, rest)
  | fuel + 1, true :: true :: true :: false :: tail => do
      let (p, rest) ← parseDetProgAux fuel tail
      some (.wrapTrue p, rest)
  | fuel + 1, true :: true :: true :: true :: tail => do
      let (p, rest) ← parseDetProgAux fuel tail
      some (.unwrapTrue p, rest)
  | _ + 1, _ => none

/-- Prefix-free round-trip soundness of `parseDetProgAux` given sufficient fuel. -/
theorem parseDetProgAux_append (p : DetProg) :
    ∀ (fuel : Nat) (rest : Word), (encodeDetProg p ++ rest).length ≤ fuel →
      parseDetProgAux fuel (encodeDetProg p ++ rest) = some (p, rest) := by
  have hzero : ∀ (q : DetProg) (r : Word), (encodeDetProg q ++ r).length ≤ 0 → False := by
    intro q r h; have := encodeDetProg_length_ge_four q; rw [List.length_append] at h; omega
  have hsub1 : ∀ {a b c d : Bool} {u : Word} {f : Nat},
      (a :: b :: c :: d :: u).length ≤ f + 1 → u.length ≤ f :=
    fun h => Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_of_succ_le_succ h)
  have hsubR : ∀ {u v : Word} {f : Nat}, (u ++ v).length ≤ f → v.length ≤ f :=
    fun h => Nat.le_trans (by rw [List.length_append]; exact Nat.le_add_left _ _) h
  induction p with
  | constWord w =>
      intro fuel rest hfuel
      cases fuel with
      | zero => exact (hzero _ _ hfuel).elim
      | succ fuel =>
          simp only [encodeDetProg, List.cons_append, List.nil_append, List.append_assoc]
          change (parseLenPF (encodeLenPF w.length ++ (w ++ rest))).bind (fun x =>
            if x.1 ≤ x.2.length then some (DetProg.constWord (x.2.take x.1), x.2.drop x.1) else none) = _
          rw [parseLenPF_append]
          simp only [Option.bind, List.length_append, Nat.le_add_right, ↓reduceIte, List.take_left' rfl, List.drop_left' rfl]
  | echoAux => intro fuel rest hfuel; cases fuel with | zero => exact (hzero _ _ hfuel).elim | succ _ => rfl
  | echoWit => intro fuel rest hfuel; cases fuel with | zero => exact (hzero _ _ hfuel).elim | succ _ => rfl
  | fstPair => intro fuel rest hfuel; cases fuel with | zero => exact (hzero _ _ hfuel).elim | succ _ => rfl
  | sndPair => intro fuel rest hfuel; cases fuel with | zero => exact (hzero _ _ hfuel).elim | succ _ => rfl
  | swapPair => intro fuel rest hfuel; cases fuel with | zero => exact (hzero _ _ hfuel).elim | succ _ => rfl
  | guardExp k p ih =>
      intro fuel rest hfuel
      cases fuel with
      | zero => exact (hzero _ _ hfuel).elim
      | succ fuel =>
          simp only [encodeDetProg, List.cons_append, List.nil_append, List.append_assoc] at hfuel ⊢
          change (parseLenPF (encodeLenPF k ++ (encodeDetProg p ++ rest))).bind (fun x =>
            (parseDetProgAux fuel x.2).bind (fun y => some (DetProg.guardExp x.1 y.1, y.2))) = _
          rw [parseLenPF_append]; dsimp only [Option.bind]; rw [ih fuel rest (hsubR (hsub1 hfuel))]
  | withEmptyWit p ih =>
      intro fuel rest hfuel
      cases fuel with
      | zero => exact (hzero _ _ hfuel).elim
      | succ fuel =>
          change (parseDetProgAux fuel (encodeDetProg p ++ rest)).bind (fun y => some (DetProg.withEmptyWit y.1, y.2)) = _
          rw [ih fuel rest (hsub1 hfuel)]; rfl
  | withWitFst p ih =>
      intro fuel rest hfuel
      cases fuel with
      | zero => exact (hzero _ _ hfuel).elim
      | succ fuel =>
          change (parseDetProgAux fuel (encodeDetProg p ++ rest)).bind (fun y => some (DetProg.withWitFst y.1, y.2)) = _
          rw [ih fuel rest (hsub1 hfuel)]; rfl
  | withWitSnd p ih =>
      intro fuel rest hfuel
      cases fuel with
      | zero => exact (hzero _ _ hfuel).elim
      | succ fuel =>
          change (parseDetProgAux fuel (encodeDetProg p ++ rest)).bind (fun y => some (DetProg.withWitSnd y.1, y.2)) = _
          rw [ih fuel rest (hsub1 hfuel)]; rfl
  | multiCircuit G =>
      intro fuel rest hfuel
      cases fuel with
      | zero => exact (hzero _ _ hfuel).elim
      | succ fuel =>
          change (parseMultiPF (encodeMultiPF G ++ rest)).bind (fun y => some (DetProg.multiCircuit y.1, y.2)) = _
          rw [parseMultiPF_append]; rfl
  | pipe p₁ p₂ ih₁ ih₂ =>
      intro fuel rest hfuel
      cases fuel with
      | zero => exact (hzero _ _ hfuel).elim
      | succ fuel =>
          simp only [encodeDetProg, List.cons_append, List.nil_append, List.append_assoc] at hfuel ⊢
          have h1 := hsub1 hfuel
          change (parseDetProgAux fuel (encodeDetProg p₁ ++ (encodeDetProg p₂ ++ rest))).bind (fun x =>
            (parseDetProgAux fuel x.2).bind (fun y => some (DetProg.pipe x.1 y.1, y.2))) = _
          rw [ih₁ fuel _ h1]; dsimp only [Option.bind]; rw [ih₂ fuel rest (hsubR h1)]
  | pairPipe p₁ p₂ ih₁ ih₂ =>
      intro fuel rest hfuel
      cases fuel with
      | zero => exact (hzero _ _ hfuel).elim
      | succ fuel =>
          simp only [encodeDetProg, List.cons_append, List.nil_append, List.append_assoc] at hfuel ⊢
          have h1 := hsub1 hfuel
          change (parseDetProgAux fuel (encodeDetProg p₁ ++ (encodeDetProg p₂ ++ rest))).bind (fun x =>
            (parseDetProgAux fuel x.2).bind (fun y => some (DetProg.pairPipe x.1 y.1, y.2))) = _
          rw [ih₁ fuel _ h1]; dsimp only [Option.bind]; rw [ih₂ fuel rest (hsubR h1)]
  | ifEqEmit p₁ p₂ pOut ih₁ ih₂ ih₃ =>
      intro fuel rest hfuel
      cases fuel with
      | zero => exact (hzero _ _ hfuel).elim
      | succ fuel =>
          simp only [encodeDetProg, List.cons_append, List.nil_append, List.append_assoc] at hfuel ⊢
          have h1 := hsub1 hfuel
          change (parseDetProgAux fuel (encodeDetProg p₁ ++ (encodeDetProg p₂ ++ (encodeDetProg pOut ++ rest)))).bind (fun x =>
            (parseDetProgAux fuel x.2).bind (fun y =>
              (parseDetProgAux fuel y.2).bind (fun z => some (DetProg.ifEqEmit x.1 y.1 z.1, z.2)))) = _
          rw [ih₁ fuel _ h1]; dsimp only [Option.bind]
          rw [ih₂ fuel _ (hsubR h1)]; dsimp only [Option.bind]
          rw [ih₃ fuel rest (hsubR (hsubR h1))]
  | wrapTrue p ih =>
      intro fuel rest hfuel
      cases fuel with
      | zero => exact (hzero _ _ hfuel).elim
      | succ fuel =>
          change (parseDetProgAux fuel (encodeDetProg p ++ rest)).bind (fun y => some (DetProg.wrapTrue y.1, y.2)) = _
          rw [ih fuel rest (hsub1 hfuel)]; rfl
  | unwrapTrue p ih =>
      intro fuel rest hfuel
      cases fuel with
      | zero => exact (hzero _ _ hfuel).elim
      | succ fuel =>
          change (parseDetProgAux fuel (encodeDetProg p ++ rest)).bind (fun y => some (DetProg.unwrapTrue y.1, y.2)) = _
          rw [ih fuel rest (hsub1 hfuel)]; rfl

attribute [local irreducible] parseGatePF parseDetProgAux

private theorem parsePairWord_lengths {xs a b : Word} (hp : parsePairWord xs = some (a, b)) :
    a.length + b.length < xs.length := by
  unfold parsePairWord at hp
  cases hlen : parseLenPF xs with
  | none => rw [hlen] at hp; cases hp
  | some lr =>
      rw [hlen] at hp
      dsimp only [bind, Option.bind] at hp
      split at hp
      · next hle =>
          have hp' : (lr.2.take lr.1, lr.2.drop lr.1) = (a, b) := Option.some.inj hp
          have ha : a = lr.2.take lr.1 := (Prod.mk.inj hp').1.symm
          have hb : b = lr.2.drop lr.1 := (Prod.mk.inj hp').2.symm
          have hsum : a.length + b.length = lr.2.length := by
            rw [ha, hb, List.length_take, List.length_drop]; omega
          unfold parseLenPF at hlen
          cases hu : PNP.OracleCircuit.parseUnary xs with
          | none => rw [hu] at hlen; cases hlen
          | some wt =>
              rw [hu] at hlen
              dsimp only [bind, Option.bind] at hlen
              split at hlen
              · next hw =>
                  have htail := (Prod.mk.inj (Option.some.inj hlen)).2
                  have hxs := PNP.OracleCircuit.parseUnary_sound xs wt.1 wt.2 hu
                  rw [← htail, List.length_drop] at hsum
                  rw [hxs, List.length_append, PNP.OracleCircuit.unary_length]
                  omega
              · cases hlen
      · cases hp

/-- Concrete step-counted execution of `DetProg` on `(aux, wit)`.
Returns `(stepsUsed, result)`. Every output bit and intermediate step is charged. -/
def detRun : DetProg → Word → Word → Nat × Option Word
  | .constWord w, _, _ => (w.length + 1, some w)
  | .echoAux, aux, _ => (aux.length + 1, some aux)
  | .echoWit, _, wit => (wit.length + 1, some wit)
  | .fstPair, aux, _ =>
      match parsePairWord aux with
      | some (a, _) => (aux.length + 1, some a)
      | none => (aux.length + 1, none)
  | .sndPair, aux, _ =>
      match parsePairWord aux with
      | some (_, b) => (aux.length + 1, some b)
      | none => (aux.length + 1, none)
  | .swapPair, aux, _ =>
      match parsePairWord aux with
      | some (a, b) => (aux.length + (pairWord b a).length + 1, some (pairWord b a))
      | none => (aux.length + 1, none)
  | .guardExp k p, aux, wit =>
      let (t, r) := detRun p aux wit
      (t + 1, if wit.length ≤ 2 ^ k ∧ t ≤ 2 ^ k then r else none)
  | .withEmptyWit p, aux, _ =>
      let (t, r) := detRun p aux []
      (t + 1, r)
  | .withWitFst p, aux, wit =>
      match parsePairWord wit with
      | some (w₁, _) =>
          let (t, r) := detRun p aux w₁
          (wit.length + t + 1, r)
      | none => (wit.length + 1, none)
  | .withWitSnd p, aux, wit =>
      match parsePairWord wit with
      | some (_, w₂) =>
          let (t, r) := detRun p aux w₂
          (wit.length + t + 1, r)
      | none => (wit.length + 1, none)
  | .multiCircuit G, aux, _ =>
      let cost := aux.length + G.gates.length + G.outputs.length + 1
      if aux.length = G.inLen then
        let validGates :=
          (List.range G.gates.length).all (fun i =>
            match G.gates[i]? with
            | some g => isPureGate g && PNP.OracleCircuit.Gate.valid G.inLen i g
            | none => false)
        let validOuts := G.outputs.all (fun o => decide (o < G.gates.length))
        if validGates && validOuts then (cost, some (evalMulti G aux)) else (cost, none)
      else
        (cost, none)
  | .pipe p₁ p₂, aux, wit =>
      let (t₁, r₁) := detRun p₁ aux wit
      match r₁ with
      | none => (t₁ + 1, none)
      | some mid =>
          let (t₂, r₂) := detRun p₂ mid wit
          (t₁ + t₂ + 1, r₂)
  | .pairPipe p₁ p₂, aux, wit =>
      let (t₁, r₁) := detRun p₁ aux wit
      match r₁ with
      | none => (t₁ + 1, none)
      | some a =>
          let (t₂, r₂) := detRun p₂ a wit
          match r₂ with
          | none => (t₁ + t₂ + 1, none)
          | some b => (t₁ + t₂ + (pairWord a b).length + 1, some (pairWord a b))
  | .ifEqEmit p₁ p₂ pOut, aux, wit =>
      let (t₁, r₁) := detRun p₁ aux wit
      match r₁ with
      | none => (t₁ + 1, none)
      | some a =>
          let (t₂, r₂) := detRun p₂ aux wit
          match r₂ with
          | none => (t₁ + t₂ + 1, none)
          | some b =>
              let (t₃, r₃) := detRun pOut aux wit
              match r₃ with
              | none => (t₁ + t₂ + t₃ + a.length + 1, none)
              | some res =>
                  (t₁ + t₂ + t₃ + a.length + res.length + 1,
                    some (if a == b then true :: res else [false]))
  | .wrapTrue p, aux, wit =>
      let (t, r) := detRun p aux wit
      (t + 1, r.map (true :: ·))
  | .unwrapTrue p, aux, wit =>
      let (t, r) := detRun p aux wit
      match r with
      | some (true :: rest) => (t + 1, some rest)
      | _ => (t + 1, none)

private theorem multiCircuit_valid_of_wf_pure (G : MultiOutputCircuit)
    (hwf : G.WellFormed) (hpure : G.IsPure) :
    (List.range G.gates.length).all (fun i =>
      match G.gates[i]? with
      | some g => isPureGate g && PNP.OracleCircuit.Gate.valid G.inLen i g
      | none => false) = true ∧
    G.outputs.all (fun o => decide (o < G.gates.length)) = true := by
  constructor
  · rw [List.all_eq_true]
    intro i hi
    have hi_lt : i < G.gates.length := List.mem_range.mp hi
    rw [List.getElem?_eq_getElem hi_lt]
    simp only [Bool.and_eq_true]
    exact ⟨hpure G.gates[i] (List.getElem_mem hi_lt), hwf.1 i hi_lt⟩
  · rw [List.all_eq_true]
    intro o ho
    exact decide_eq_true (hwf.2 o ho)

private theorem detRun_echoWit (aux wit : Word) :
    detRun .echoWit aux wit = (wit.length + 1, some wit) := rfl

private theorem detRun_fstPair (aux wit : Word) :
    detRun .fstPair aux wit =
      match parsePairWord aux with | some (a, _) => (aux.length + 1, some a) | none => (aux.length + 1, none) := rfl

private theorem detRun_sndPair (aux wit : Word) :
    detRun .sndPair aux wit =
      match parsePairWord aux with | some (_, b) => (aux.length + 1, some b) | none => (aux.length + 1, none) := rfl

private theorem detRun_swapPair (aux wit : Word) :
    detRun .swapPair aux wit =
      match parsePairWord aux with
      | some (a, b) => (aux.length + (pairWord b a).length + 1, some (pairWord b a))
      | none => (aux.length + 1, none) := rfl

private theorem detRun_guardExp (k : Nat) (p : DetProg) (aux wit : Word) :
    detRun (.guardExp k p) aux wit =
      let (t, r) := detRun p aux wit
      (t + 1, if wit.length ≤ 2 ^ k ∧ t ≤ 2 ^ k then r else none) := rfl

private theorem detRun_withEmptyWit (p : DetProg) (aux wit : Word) :
    detRun (.withEmptyWit p) aux wit = let (t, r) := detRun p aux []; (t + 1, r) := rfl

private theorem detRun_withWitFst (p : DetProg) (aux wit : Word) :
    detRun (.withWitFst p) aux wit =
      match parsePairWord wit with
      | some (w₁, _) => let (t, r) := detRun p aux w₁; (wit.length + t + 1, r)
      | none => (wit.length + 1, none) := rfl

private theorem detRun_withWitSnd (p : DetProg) (aux wit : Word) :
    detRun (.withWitSnd p) aux wit =
      match parsePairWord wit with
      | some (_, w₂) => let (t, r) := detRun p aux w₂; (wit.length + t + 1, r)
      | none => (wit.length + 1, none) := rfl

private theorem detRun_multiCircuit (G : MultiOutputCircuit) (aux wit : Word) :
    detRun (.multiCircuit G) aux wit =
      let cost := aux.length + G.gates.length + G.outputs.length + 1
      if aux.length = G.inLen then
        let validGates := (List.range G.gates.length).all (fun i =>
          match G.gates[i]? with | some g => isPureGate g && PNP.OracleCircuit.Gate.valid G.inLen i g | none => false)
        let validOuts := G.outputs.all (fun o => decide (o < G.gates.length))
        if validGates && validOuts then (cost, some (evalMulti G aux)) else (cost, none)
      else (cost, none) := rfl

private theorem detRun_pipe (p₁ p₂ : DetProg) (aux wit : Word) :
    detRun (.pipe p₁ p₂) aux wit =
      let (t₁, r₁) := detRun p₁ aux wit
      match r₁ with | none => (t₁ + 1, none) | some mid => let (t₂, r₂) := detRun p₂ mid wit; (t₁ + t₂ + 1, r₂) := rfl

private theorem detRun_pairPipe (p₁ p₂ : DetProg) (aux wit : Word) :
    detRun (.pairPipe p₁ p₂) aux wit =
      let (t₁, r₁) := detRun p₁ aux wit
      match r₁ with
      | none => (t₁ + 1, none)
      | some a =>
          let (t₂, r₂) := detRun p₂ a wit
          match r₂ with
          | none => (t₁ + t₂ + 1, none)
          | some b => (t₁ + t₂ + (pairWord a b).length + 1, some (pairWord a b)) := rfl

private theorem detRun_ifEqEmit (p₁ p₂ pOut : DetProg) (aux wit : Word) :
    detRun (.ifEqEmit p₁ p₂ pOut) aux wit =
      let (t₁, r₁) := detRun p₁ aux wit
      match r₁ with
      | none => (t₁ + 1, none)
      | some a =>
          let (t₂, r₂) := detRun p₂ aux wit
          match r₂ with
          | none => (t₁ + t₂ + 1, none)
          | some b =>
              let (t₃, r₃) := detRun pOut aux wit
              match r₃ with
              | none => (t₁ + t₂ + t₃ + a.length + 1, none)
              | some res => (t₁ + t₂ + t₃ + a.length + res.length + 1,
                  some (if a == b then true :: res else [false])) := rfl

private theorem detRun_wrapTrue (p : DetProg) (aux wit : Word) :
    detRun (.wrapTrue p) aux wit = let (t, r) := detRun p aux wit; (t + 1, r.map (true :: ·)) := rfl

private theorem detRun_unwrapTrue (p : DetProg) (aux wit : Word) :
    detRun (.unwrapTrue p) aux wit =
      let (t, r) := detRun p aux wit
      match r with | some (true :: rest) => (t + 1, some rest) | _ => (t + 1, none) := rfl

/-- Exact step count and output of `detRun (.multiCircuit G)` for well-formed pure `G` on inputs of length `G.inLen`. -/
@[simp] theorem detRun_multiCircuit_of_wf_pure (G : MultiOutputCircuit)
    (hwf : G.WellFormed) (hpure : G.IsPure) (aux wit : Word) (hlen : aux.length = G.inLen) :
    detRun (.multiCircuit G) aux wit =
      (aux.length + G.gates.length + G.outputs.length + 1, some (evalMulti G aux)) := by
  rcases multiCircuit_valid_of_wf_pure G hwf hpure with ⟨hg, ho⟩
  rw [detRun_multiCircuit]; dsimp only
  simp only [hlen, ↓reduceIte, hg, ho, Bool.and_self]

/-- Every `detRun` execution charges at least `1` step. -/
theorem detRun_steps_pos (p : DetProg) (aux wit : Word) : 1 ≤ (detRun p aux wit).1 := by
  cases p with
  | constWord _ | echoAux | echoWit | guardExp _ _ | withEmptyWit _ | wrapTrue _ =>
      exact Nat.succ_le_succ (Nat.zero_le _)
  | fstPair => rw [detRun_fstPair]; cases parsePairWord aux <;> exact Nat.succ_le_succ (Nat.zero_le _)
  | sndPair => rw [detRun_sndPair]; cases parsePairWord aux <;> exact Nat.succ_le_succ (Nat.zero_le _)
  | swapPair => rw [detRun_swapPair]; cases parsePairWord aux <;> exact Nat.succ_le_succ (Nat.zero_le _)
  | withWitFst _ => rw [detRun_withWitFst]; cases parsePairWord wit <;> exact Nat.succ_le_succ (Nat.zero_le _)
  | withWitSnd _ => rw [detRun_withWitSnd]; cases parsePairWord wit <;> exact Nat.succ_le_succ (Nat.zero_le _)
  | multiCircuit _ =>
      rw [detRun_multiCircuit]; dsimp only
      rw [apply_ite Prod.fst, apply_ite Prod.fst, ite_self, ite_self]
      exact Nat.succ_le_succ (Nat.zero_le _)
  | pipe p₁ _ =>
      rw [detRun_pipe]; dsimp only; cases (detRun p₁ aux wit).2 <;> exact Nat.succ_le_succ (Nat.zero_le _)
  | pairPipe p₁ p₂ =>
      rw [detRun_pairPipe]; dsimp only
      cases (detRun p₁ aux wit).2 with
      | none => exact Nat.succ_le_succ (Nat.zero_le _)
      | some a => dsimp only; cases (detRun p₂ a wit).2 <;> exact Nat.succ_le_succ (Nat.zero_le _)
  | ifEqEmit p₁ p₂ pOut =>
      rw [detRun_ifEqEmit]; dsimp only
      cases (detRun p₁ aux wit).2 with
      | none => exact Nat.succ_le_succ (Nat.zero_le _)
      | some _ => cases (detRun p₂ aux wit).2 with
        | none => exact Nat.succ_le_succ (Nat.zero_le _)
        | some _ => cases (detRun pOut aux wit).2 <;> exact Nat.succ_le_succ (Nat.zero_le _)
  | unwrapTrue p =>
      rw [detRun_unwrapTrue]; dsimp only
      cases (detRun p aux wit).2 with
      | none => exact Nat.succ_le_succ (Nat.zero_le _)
      | some w => cases w with
        | nil => exact Nat.succ_le_succ (Nat.zero_le _)
        | cons b _ => cases b <;> exact Nat.succ_le_succ (Nat.zero_le _)

/-- If `detRun p aux wit` succeeds returning `some out`, then `out.length < (detRun p aux wit).1`. -/
theorem detRun_out_length_lt_steps : ∀ (p : DetProg) (aux wit out : Word),
    (detRun p aux wit).2 = some out → out.length < (detRun p aux wit).1 := by
  intro p
  induction p with
  | constWord _ | echoAux | echoWit =>
      intro aux wit out h; cases Option.some.inj h; exact Nat.lt_succ_self _
  | fstPair =>
      intro aux wit out h; rw [detRun_fstPair] at h ⊢
      cases hp : parsePairWord aux with
      | none => rw [hp] at h; cases h
      | some ab => rw [hp] at h; dsimp only at h ⊢; cases Option.some.inj h; have := parsePairWord_lengths hp; omega
  | sndPair =>
      intro aux wit out h; rw [detRun_sndPair] at h ⊢
      cases hp : parsePairWord aux with
      | none => rw [hp] at h; cases h
      | some ab => rw [hp] at h; dsimp only at h ⊢; cases Option.some.inj h; have := parsePairWord_lengths hp; omega
  | swapPair =>
      intro aux wit out h; rw [detRun_swapPair] at h ⊢
      cases hp : parsePairWord aux with
      | none => rw [hp] at h; cases h
      | some ab => rw [hp] at h; cases Option.some.inj h; exact Nat.lt_succ_of_le (Nat.le_add_left _ _)
  | guardExp k p ih =>
      intro aux wit out h; rw [detRun_guardExp] at h ⊢; dsimp only at h ⊢
      by_cases hg : wit.length ≤ 2 ^ k ∧ (detRun p aux wit).1 ≤ 2 ^ k
      · simp only [hg] at h; exact Nat.lt_succ_of_lt (ih aux wit out h)
      · simp only [hg] at h; cases h
  | withEmptyWit p ih =>
      intro aux wit out h; rw [detRun_withEmptyWit] at h ⊢; exact Nat.lt_succ_of_lt (ih aux [] out h)
  | withWitFst p ih =>
      intro aux wit out h; rw [detRun_withWitFst] at h ⊢
      cases hp : parsePairWord wit with
      | none => rw [hp] at h; cases h
      | some ws => rw [hp] at h; exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (ih aux ws.1 out h) (Nat.le_add_left _ _))
  | withWitSnd p ih =>
      intro aux wit out h; rw [detRun_withWitSnd] at h ⊢
      cases hp : parsePairWord wit with
      | none => rw [hp] at h; cases h
      | some ws => rw [hp] at h; exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (ih aux ws.2 out h) (Nat.le_add_left _ _))
  | multiCircuit G =>
      intro aux wit out h; rw [detRun_multiCircuit] at h ⊢; dsimp only at h ⊢
      by_cases hlen : aux.length = G.inLen
      · simp only [hlen, ↓reduceIte] at h ⊢
        by_cases hval : ((List.range G.gates.length).all (fun i =>
            match G.gates[i]? with | some g => isPureGate g && PNP.OracleCircuit.Gate.valid G.inLen i g | none => false) &&
            G.outputs.all (fun o => decide (o < G.gates.length))) = true
        · simp only [hval, ↓reduceIte] at h ⊢; cases Option.some.inj h; rw [evalMulti_length]
          exact Nat.lt_succ_of_le (Nat.le_add_left _ _)
        · simp only [hval] at h; cases h
      · simp only [hlen, ↓reduceIte] at h; cases h
  | pipe p₁ p₂ _ ih₂ =>
      intro aux wit out h; rw [detRun_pipe] at h ⊢; dsimp only at h ⊢
      cases hr₁ : (detRun p₁ aux wit).2 with
      | none => rw [hr₁] at h; cases h
      | some mid => rw [hr₁] at h; exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (ih₂ mid wit out h) (Nat.le_add_left _ _))
  | pairPipe p₁ p₂ _ _ =>
      intro aux wit out h; rw [detRun_pairPipe] at h ⊢; dsimp only at h ⊢
      cases hr₁ : (detRun p₁ aux wit).2 with
      | none => rw [hr₁] at h; cases h
      | some a =>
          rw [hr₁] at h; dsimp only at h ⊢
          cases hr₂ : (detRun p₂ a wit).2 with
          | none => rw [hr₂] at h; cases h
          | some b => rw [hr₂] at h; cases Option.some.inj h; exact Nat.lt_succ_of_le (Nat.le_add_left _ _)
  | ifEqEmit p₁ p₂ pOut _ _ _ =>
      intro aux wit out h; rw [detRun_ifEqEmit] at h ⊢; dsimp only at h ⊢
      cases hr₁ : (detRun p₁ aux wit).2 with
      | none => rw [hr₁] at h; cases h
      | some a =>
          rw [hr₁] at h; dsimp only at h ⊢
          cases hr₂ : (detRun p₂ aux wit).2 with
          | none => rw [hr₂] at h; cases h
          | some b =>
              rw [hr₂] at h; dsimp only at h ⊢
              cases hr₃ : (detRun pOut aux wit).2 with
              | none => rw [hr₃] at h; cases h
              | some res =>
                  rw [hr₃] at h; dsimp only at h ⊢; cases Option.some.inj h
                  have hd := detRun_steps_pos p₁ aux wit
                  cases (a == b)
                  · simp only [Bool.false_eq_true, ↓reduceIte, List.length_singleton]; clear * - hd; omega
                  · simp only [↓reduceIte, List.length_cons]; clear * - hd; omega
  | wrapTrue p ih =>
      intro aux wit out h; rw [detRun_wrapTrue] at h ⊢; dsimp only at h ⊢
      rcases Option.map_eq_some_iff.mp h with ⟨res, hr, rfl⟩
      rw [List.length_cons]; exact Nat.succ_lt_succ (ih aux wit res hr)
  | unwrapTrue p ih =>
      intro aux wit out h; rw [detRun_unwrapTrue] at h ⊢; dsimp only at h ⊢
      cases hr : (detRun p aux wit).2 with
      | none => rw [hr] at h; cases h
      | some w =>
          rw [hr] at h
          cases w with
          | nil => cases h
          | cons hd tl =>
              cases hd
              · cases h
              · cases Option.some.inj h
                have hlt := ih aux wit (true :: out) hr
                rw [List.length_cons] at hlt
                exact Nat.lt_trans (Nat.lt_of_succ_lt hlt) (Nat.lt_succ_self _)

/-- Clocked evaluation of `DetProg` on `(aux, wit)` within `t` steps. -/
def detEval (p : DetProg) (aux wit : Word) (t : Nat) : Option Word :=
  let r := detRun p aux wit
  if r.1 ≤ t then r.2 else none

/-- `detEval p aux wit t = some out` iff `detRun p aux wit` succeeds with `out` in `≤ t` steps. -/
theorem detEval_eq_some_iff {p : DetProg} {aux wit out : Word} {t : Nat} :
    detEval p aux wit t = some out ↔
      (detRun p aux wit).1 ≤ t ∧ (detRun p aux wit).2 = some out := by
  unfold detEval
  dsimp only
  split <;> simp_all

/-- Monotonicity of clocked evaluation `detEval` in step budget `t`. -/
theorem detEval_mono {p : DetProg} {aux wit out : Word} {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (h : detEval p aux wit t₁ = some out) : detEval p aux wit t₂ = some out := by
  rw [detEval_eq_some_iff] at h ⊢
  exact ⟨Nat.le_trans h.1 hle, h.2⟩

private theorem detRun_constWord (w aux wit : Word) :
    detRun (.constWord w) aux wit = (w.length + 1, some w) := rfl

private theorem detRun_echoAux (aux wit : Word) :
    detRun .echoAux aux wit = (aux.length + 1, some aux) := rfl

private theorem detRun_wrapTrue_eq_some {p : DetProg} {aux wit out : Word} :
    (detRun (.wrapTrue p) aux wit).2 = some out →
      ∃ res : Word, (detRun p aux wit).2 = some res ∧ out = true :: res := by
  intro h; rw [detRun_wrapTrue] at h; dsimp only at h
  rcases Option.map_eq_some_iff.mp h with ⟨res, hr, rfl⟩; exact ⟨res, hr, rfl⟩

private theorem detRun_unwrapTrue_eq_some {p : DetProg} {aux wit out : Word} :
    (detRun (.unwrapTrue p) aux wit).2 = some out →
      (detRun p aux wit).2 = some (true :: out) := by
  intro h; rw [detRun_unwrapTrue] at h; dsimp only at h
  cases hr : (detRun p aux wit).2 with
  | none => rw [hr] at h; cases h
  | some w =>
      rw [hr] at h
      cases w with
      | nil => cases h
      | cons b tl =>
          cases b with
          | false => cases h
          | true => cases Option.some.inj h; rfl

private theorem detRun_guardExp_eq_some {k : Nat} {p : DetProg} {aux wit out : Word} :
    (detRun (.guardExp k p) aux wit).2 = some out →
      wit.length ≤ 2 ^ k ∧ (detRun p aux wit).1 ≤ 2 ^ k ∧ (detRun p aux wit).2 = some out := by
  intro h; rw [detRun_guardExp] at h; dsimp only at h
  by_cases hg : wit.length ≤ 2 ^ k ∧ (detRun p aux wit).1 ≤ 2 ^ k
  · simp only [hg] at h; exact ⟨hg.1, hg.2, h⟩
  · simp only [hg] at h; cases h

private theorem detRun_withWitFst_eq_some {p : DetProg} {aux wit out : Word} :
    (detRun (.withWitFst p) aux wit).2 = some out →
      ∃ w₁ w₂ : Word, parsePairWord wit = some (w₁, w₂) ∧ (detRun p aux w₁).2 = some out := by
  intro h; rw [detRun_withWitFst] at h
  cases hp : parsePairWord wit with
  | none => rw [hp] at h; cases h
  | some ws => rw [hp] at h; exact ⟨ws.1, ws.2, rfl, h⟩

private theorem detRun_withWitSnd_eq_some {p : DetProg} {aux wit out : Word} :
    (detRun (.withWitSnd p) aux wit).2 = some out →
      ∃ w₁ w₂ : Word, parsePairWord wit = some (w₁, w₂) ∧ (detRun p aux w₂).2 = some out := by
  intro h; rw [detRun_withWitSnd] at h
  cases hp : parsePairWord wit with
  | none => rw [hp] at h; cases h
  | some ws => rw [hp] at h; exact ⟨ws.1, ws.2, rfl, h⟩

private theorem detRun_pipe_eq_some {p₁ p₂ : DetProg} {aux wit out : Word} :
    (detRun (.pipe p₁ p₂) aux wit).2 = some out →
      ∃ mid : Word, (detRun p₁ aux wit).2 = some mid ∧ (detRun p₂ mid wit).2 = some out := by
  intro h; rw [detRun_pipe] at h; dsimp only at h
  cases hr : (detRun p₁ aux wit).2 with
  | none => rw [hr] at h; cases h
  | some mid => rw [hr] at h; exact ⟨mid, rfl, h⟩

private theorem detRun_pairPipe_eq_some {p₁ p₂ : DetProg} {aux wit out : Word} :
    (detRun (.pairPipe p₁ p₂) aux wit).2 = some out →
      ∃ a b : Word, (detRun p₁ aux wit).2 = some a ∧ (detRun p₂ a wit).2 = some b ∧
        out = pairWord a b := by
  intro h; rw [detRun_pairPipe] at h; dsimp only at h
  cases ha : (detRun p₁ aux wit).2 with
  | none => rw [ha] at h; cases h
  | some a =>
      rw [ha] at h; dsimp only at h
      cases hb : (detRun p₂ a wit).2 with
      | none => rw [hb] at h; cases h
      | some b => rw [hb] at h; exact ⟨a, b, rfl, hb, (Option.some.inj h).symm⟩

attribute [local irreducible] detRun

/-- **Concrete Deterministic Levin Complexity (`HasSmallKtAt`):**
`x` has conditional deterministic Levin complexity `≤ B` given `aux` if some `DetProg` `p`
generates `x` from `(aux, [])` in `2 ^ k` steps with budget `|encodeDetProg p| + k ≤ B`. -/
def HasSmallKtAt (aux x : Word) (B : Nat) : Prop :=
  ∃ (p : DetProg) (k : Nat),
    (encodeDetProg p).length + k ≤ B ∧ detEval p aux [] (2 ^ k) = some x

/-- Unconditional deterministic Levin complexity `Kt(x) ≤ B`. -/
def HasSmallKt (x : Word) (B : Nat) : Prop := HasSmallKtAt [] x B

/-- **Concrete Nondeterministic Levin Complexity (`HasSmallNKtAt`, `TR26-290` §1.2):**
`x` has conditional nondeterministic Levin complexity `≤ B` given `aux` if some `DetProg` verifier
`v` of budget `|encodeDetProg v| + k ≤ B` accepts `true :: x` for some witness `w` of length `≤ 2 ^ k`
in `≤ 2 ^ k` steps, and every accepted output over all `w'` (`|w'| ≤ 2 ^ k`) equals `x`
(unambiguous / single-valued specification). -/
def HasSmallNKtAt (aux x : Word) (B : Nat) : Prop :=
  ∃ (v : DetProg) (k : Nat),
    (encodeDetProg v).length + k ≤ B ∧
    (∃ w : Word, w.length ≤ 2 ^ k ∧ detEval v aux w (2 ^ k) = some (true :: x)) ∧
    (∀ w' x' : Word, w'.length ≤ 2 ^ k →
      detEval v aux w' (2 ^ k) = some (true :: x') → x' = x)

/-- Unconditional nondeterministic Levin complexity `nKt(x) ≤ B`. -/
def HasSmallNKt (x : Word) (B : Nat) : Prop := HasSmallNKtAt [] x B

/-- Monotonicity of deterministic Levin complexity `HasSmallKtAt` in budget `B`. -/
theorem hasSmallKtAt_mono {aux x : Word} {B₁ B₂ : Nat} (hle : B₁ ≤ B₂)
    (h : HasSmallKtAt aux x B₁) : HasSmallKtAt aux x B₂ := by
  rcases h with ⟨p, k, hcost, heval⟩
  exact ⟨p, k, Nat.le_trans hcost hle, heval⟩

/-- Monotonicity of nondeterministic Levin complexity `HasSmallNKtAt` in budget `B`. -/
theorem hasSmallNKtAt_mono {aux x : Word} {B₁ B₂ : Nat} (hle : B₁ ≤ B₂)
    (h : HasSmallNKtAt aux x B₁) : HasSmallNKtAt aux x B₂ := by
  rcases h with ⟨v, k, hcost, hw, huniq⟩
  exact ⟨v, k, Nat.le_trans hcost hle, hw, huniq⟩

/-- **`nKt ≤ Kt` (`nKt_le_Kt`, `[propext, Quot.sound]`):**
any deterministic Levin generator `p` for `x` given `aux` embeds unconditionally into an
unambiguous nondeterministic verifier with constant `+ 10` overhead (`withEmptyWit`). -/
theorem nKt_le_Kt {aux x : Word} {B : Nat} (h : HasSmallKtAt aux x B) :
    HasSmallNKtAt aux x (B + 10) := by
  obtain ⟨p, k, hcost, heval⟩ := h
  have hr := detEval_eq_some_iff.mp heval
  let v := DetProg.wrapTrue (DetProg.withEmptyWit p)
  have hlen : (encodeDetProg v).length = (encodeDetProg p).length + 8 := by
    simp only [v, encodeDetProg, List.length_append, List.length_cons, List.length_nil]
    omega
  have hrun : ∀ w : Word,
      detRun v aux w = ((detRun p aux []).1 + 2, some (true :: x)) := by
    intro w
    simp only [v, detRun_wrapTrue, detRun_withEmptyWit, hr.2, Option.map_some, Nat.add_assoc]
  have hstep : (detRun p aux []).1 + 2 ≤ 2 ^ (k + 2) := by
    have hp1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_add]; omega
    have := hr.1
    omega
  refine ⟨v, k + 2, by omega, ⟨[], Nat.zero_le _, ?_⟩, ?_⟩
  · rw [detEval_eq_some_iff, hrun []]
    exact ⟨hstep, rfl⟩
  · intro w' x' _ hw'
    rw [detEval_eq_some_iff, hrun w'] at hw'
    have hcons : true :: x = true :: x' := Option.some.inj hw'.2
    exact (List.cons.inj hcons).2.symm

/-! ### Constructive Counting Incompressibility for `nKt` -/

private def allWordsUpTo : Nat → List Word
  | 0 => [[]]
  | m + 1 => allWordsUpTo m ++ PNP.ConstructiveKarpLipton.wordsOfLen (m + 1)

private theorem mem_allWordsUpTo_iff (m : Nat) (w : Word) :
    w ∈ allWordsUpTo m ↔ w.length ≤ m := by
  induction m with
  | zero =>
      simp [allWordsUpTo, List.length_eq_zero_iff]
  | succ m ih =>
      simp only [allWordsUpTo, List.mem_append, ih,
        PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff]
      omega

private def findAccepted (v : DetProg) (aux : Word) (t : Nat) : List Word → Option Word
  | [] => none
  | w :: ws =>
      match detEval v aux w t with
      | some (true :: x) => some x
      | _ => findAccepted v aux t ws

private theorem findAccepted_some_of_mem (v : DetProg) (aux : Word) (t : Nat) :
    ∀ {ws : List Word} {w₀ x₀ : Word},
      w₀ ∈ ws → detEval v aux w₀ t = some (true :: x₀) →
      ∃ w' ∈ ws, ∃ x' : Word, detEval v aux w' t = some (true :: x') ∧
        findAccepted v aux t ws = some x' := by
  intro ws
  induction ws with
  | nil => intro _ _ hmem _; cases hmem
  | cons w ws ih =>
      intro w₀ x₀ hmem hev
      have hstep : detEval v aux w t ≠ some (true :: x₀) →
          findAccepted v aux t (w :: ws) = findAccepted v aux t ws →
          ∃ w' ∈ w :: ws, ∃ x' : Word, detEval v aux w' t = some (true :: x') ∧
            findAccepted v aux t (w :: ws) = some x' := by
        intro hne hfa
        have hw' : w₀ ∈ ws := (List.mem_cons.mp hmem).resolve_left (fun h => hne (h ▸ hev))
        obtain ⟨w', hw'm, x', hev', hres⟩ := ih hw' hev
        exact ⟨w', List.mem_cons_of_mem w hw'm, x', hev', hfa.trans hres⟩
      cases hcur : detEval v aux w t with
      | none => exact hstep (by rw [hcur]; intro h; cases h) (by conv_lhs => unfold findAccepted; rw [hcur])
      | some res =>
          cases res with
          | nil => exact hstep (by rw [hcur]; intro h; cases h) (by conv_lhs => unfold findAccepted; rw [hcur])
          | cons b tl =>
              cases b
              · exact hstep (by rw [hcur]; intro h; cases h) (by conv_lhs => unfold findAccepted; rw [hcur])
              · exact ⟨w, List.mem_cons_self, tl, hcur, by unfold findAccepted; rw [hcur]⟩

private def splitLeadingFalses : Word → Nat × Option Word
  | [] => (0, none)
  | true :: rest => (0, some rest)
  | false :: rest =>
      let p := splitLeadingFalses rest
      (p.1 + 1, p.2)

private theorem splitLeadingFalses_append (k : Nat) (tail : Word) :
    splitLeadingFalses (List.replicate k false ++ true :: tail) = (k, some tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, splitLeadingFalses, ih]

private def decodeNKtCandidate (aux u : Word) : Option Word :=
  match splitLeadingFalses u with
  | (k, some tail) =>
      match parseDetProgAux tail.length tail with
      | some (v, _) => findAccepted v aux (2 ^ k) (allWordsUpTo (2 ^ k))
      | none => none
  | (_, none) => none

/-- **Constructive `nKt` Counting Incompressibility:**
for every auxiliary string `aux`, bit length `n`, and budget `B` with `B + 2 ≤ n`,
there exists a length-`n` binary string `x` violating `HasSmallNKtAt aux x B`. -/
theorem nkt_counting_incompressibility (aux : Word) (n B : Nat) (hBn : B + 2 ≤ n) :
    ∃ x : Word, x.length = n ∧ ¬ HasSmallNKtAt aux x B := by
  let covered : List Word :=
    (PNP.ConstructiveKarpLipton.wordsOfLen (B + 1)).filterMap (decodeNKtCandidate aux)
  have hcov_len : covered.length < (PNP.ConstructiveKarpLipton.wordsOfLen n).length := by
    have h1 : covered.length ≤ (PNP.ConstructiveKarpLipton.wordsOfLen (B + 1)).length :=
      List.length_filterMap_le _ _
    rw [PNP.ConstructiveKarpLipton.wordsOfLen_length] at h1
    rw [PNP.ConstructiveKarpLipton.wordsOfLen_length]
    have hlt : 2 ^ (B + 1) < 2 ^ n :=
      nat_two_pow_lt_two_pow (by omega)
    exact Nat.lt_of_le_of_lt h1 hlt
  obtain ⟨x, hx_mem, hx_not⟩ :=
    list_exists_not_mem_of_nodup_lt (PNP.ConstructiveKarpLipton.wordsOfLen n) covered
      (PNP.ConstructiveKarpLipton.wordsOfLen_nodup n) hcov_len
  refine ⟨x, (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hx_mem, ?_⟩
  intro hsmall
  apply hx_not
  obtain ⟨v, k, hcost, ⟨w, hw_len, hw_eval⟩, huniq⟩ := hsmall
  let pad := List.replicate (B - k - (encodeDetProg v).length) false
  let u := List.replicate k false ++ true :: (encodeDetProg v ++ pad)
  have hu_len : u.length = B + 1 := by
    simp only [u, pad, List.length_append, List.length_cons, List.length_replicate]
    omega
  have hu_mem : u ∈ PNP.ConstructiveKarpLipton.wordsOfLen (B + 1) :=
    (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff (B + 1) u).mpr hu_len
  have hsplit : splitLeadingFalses u = (k, some (encodeDetProg v ++ pad)) := by
    simpa only [u, List.append_assoc, List.cons_append] using
      splitLeadingFalses_append k (encodeDetProg v ++ pad)
  have hparse : parseDetProgAux (encodeDetProg v ++ pad).length (encodeDetProg v ++ pad) =
      some (v, pad) :=
    parseDetProgAux_append v (encodeDetProg v ++ pad).length pad (Nat.le_refl _)
  obtain ⟨w', hw'_mem, x', hw'_eval, hfind⟩ :=
    findAccepted_some_of_mem v aux (2 ^ k)
      ((mem_allWordsUpTo_iff (2 ^ k) w).mpr hw_len) hw_eval
  have hx' : x' = x := huniq w' x' ((mem_allWordsUpTo_iff (2 ^ k) w').mp hw'_mem) hw'_eval
  rw [hx'] at hfind
  have hdec : decodeNKtCandidate aux u = some x := by
    unfold decodeNKtCandidate
    rw [hsplit]; dsimp only
    rw [hparse]; dsimp only
    rw [hfind]
  exact List.mem_filterMap.mpr ⟨u, hu_mem, hdec⟩

/-! ### Subadditivity / Chain-Rule Upper Bounds for `Kt` and `nKt` -/

private theorem two_mul_bitWidth_add_one_le (k : Nat) :
    2 * bitWidth (2 ^ k) + 1 ≤ 4 * 2 ^ k := by
  have hlog : Nat.log 2 (2 ^ k) = k := Nat.log_pow (by decide : 1 < 2) k
  have hbw : bitWidth (2 ^ k) = k + 1 := by unfold bitWidth; rw [hlog]
  rw [hbw]
  clear hlog hbw
  induction k with
  | zero => decide
  | succ k ih =>
      rw [Nat.pow_succ']
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega

private theorem bitWidth_mono {a b : Nat} (h : a ≤ b) : bitWidth a ≤ bitWidth b := by
  unfold bitWidth
  exact Nat.add_le_add_right (Nat.log_mono_right h) 1

/-- **Deterministic `Kt` Pair Subadditivity Upper Bound:**
`Kt(⟨x, y⟩) ≤ Kt(x) + Kt(y | x) + 8`. -/
theorem kt_pair_subadditive_upper_bound {x y : Word} {B₁ B₂ : Nat}
    (hx : HasSmallKt x B₁) (hy : HasSmallKtAt x y B₂) :
    HasSmallKt (pairWord x y) (B₁ + B₂ + 8) := by
  obtain ⟨p₁, k₁, hcost₁, hev₁⟩ := hx
  obtain ⟨p₂, k₂, hcost₂, hev₂⟩ := hy
  have hr₁ := detEval_eq_some_iff.mp hev₁
  have hr₂ := detEval_eq_some_iff.mp hev₂
  have hx_lt : x.length < (detRun p₁ [] []).1 := detRun_out_length_lt_steps p₁ [] [] x hr₁.2
  have hy_lt : y.length < (detRun p₂ x []).1 := detRun_out_length_lt_steps p₂ x [] y hr₂.2
  have hbw : 2 * bitWidth x.length + 1 ≤ 4 * 2 ^ k₁ := by
    have hm := bitWidth_mono (Nat.le_trans (Nat.le_of_lt hx_lt) hr₁.1)
    have ht := two_mul_bitWidth_add_one_le k₁
    omega
  let p := DetProg.pairPipe p₁ p₂
  have henc : (encodeDetProg p).length = (encodeDetProg p₁).length + (encodeDetProg p₂).length + 4 := by
    simp only [p, encodeDetProg, List.length_append, List.length_cons, List.length_nil]
    omega
  have hrun : detRun p [] [] =
      ((detRun p₁ [] []).1 + (detRun p₂ x []).1 + (pairWord x y).length + 1, some (pairWord x y)) := by
    simp only [p, detRun_pairPipe, hr₁.2, hr₂.2]
  have hsteps : (detRun p₁ [] []).1 + (detRun p₂ x []).1 + (pairWord x y).length + 1 ≤
      2 ^ (k₁ + k₂ + 4) := by
    rw [pairWord_length]
    have hpow1 : 2 ^ k₁ ≤ 2 ^ (k₁ + k₂) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_right _ _)
    have hpow2 : 2 ^ k₂ ≤ 2 ^ (k₁ + k₂) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_left _ _)
    have hpow4 : 2 ^ (k₁ + k₂ + 4) = 16 * 2 ^ (k₁ + k₂) := by rw [Nat.pow_add]; omega
    omega
  refine ⟨p, k₁ + k₂ + 4, by omega, ?_⟩
  rw [detEval_eq_some_iff, hrun]
  exact ⟨hsteps, rfl⟩

/-- **Nondeterministic `nKt` Pair Subadditivity Upper Bound:**
`nKt(⟨x, y⟩) ≤ nKt(x) + nKt(y | x) + 2 * bitWidth B₁ + 2 * bitWidth B₂ + 42`. -/
theorem nkt_pair_subadditive_upper_bound {x y : Word} {B₁ B₂ : Nat}
    (hx : HasSmallNKt x B₁) (hy : HasSmallNKtAt x y B₂) :
    HasSmallNKt (pairWord x y) (B₁ + B₂ + 2 * bitWidth B₁ + 2 * bitWidth B₂ + 42) := by
  obtain ⟨v₁, k₁, hcost₁, ⟨w₁, hw₁_len, hw₁_ev⟩, huniq₁⟩ := hx
  obtain ⟨v₂, k₂, hcost₂, ⟨w₂, hw₂_len, hw₂_ev⟩, huniq₂⟩ := hy
  have hr₁ := detEval_eq_some_iff.mp hw₁_ev
  have hr₂ := detEval_eq_some_iff.mp hw₂_ev
  let u₁ := DetProg.withWitFst (DetProg.unwrapTrue (DetProg.guardExp k₁ v₁))
  let u₂ := DetProg.withWitSnd (DetProg.unwrapTrue (DetProg.guardExp k₂ v₂))
  let v := DetProg.wrapTrue (DetProg.pairPipe u₁ u₂)
  have henc : (encodeDetProg v).length ≤
      (encodeDetProg v₁).length + (encodeDetProg v₂).length + 2 * bitWidth B₁ + 2 * bitWidth B₂ + 34 := by
    have hm₁ := bitWidth_mono (Nat.le_trans (Nat.le_add_left _ _) hcost₁)
    have hm₂ := bitWidth_mono (Nat.le_trans (Nat.le_add_left _ _) hcost₂)
    simp only [v, u₁, u₂, encodeDetProg, encodeLenPF_length, List.length_append, List.length_cons, List.length_nil]
    clear * - hm₁ hm₂; omega
  have hx_lt : x.length + 1 ≤ (detRun v₁ [] w₁).1 :=
    Nat.le_of_lt (List.length_cons ▸ detRun_out_length_lt_steps v₁ [] w₁ (true :: x) hr₁.2)
  have hy_lt : y.length + 1 ≤ (detRun v₂ x w₂).1 :=
    Nat.le_of_lt (List.length_cons ▸ detRun_out_length_lt_steps v₂ x w₂ (true :: y) hr₂.2)
  have h1 := hr₁.1; have h2 := hr₂.1
  have hw₁_bw : 2 * bitWidth w₁.length + 1 ≤ 4 * 2 ^ k₁ := by
    have hm := bitWidth_mono hw₁_len; have ht := two_mul_bitWidth_add_one_le k₁; clear * - hm ht; omega
  have hx_bw : 2 * bitWidth x.length + 1 ≤ 4 * 2 ^ k₁ := by
    have hm := bitWidth_mono (Nat.le_trans (Nat.le_of_succ_le hx_lt) h1)
    have ht := two_mul_bitWidth_add_one_le k₁; clear * - hm ht; omega
  have hpow1 : 2 ^ k₁ ≤ 2 ^ (k₁ + k₂) := Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.le_add_right _ _)
  have hpow2 : 2 ^ k₂ ≤ 2 ^ (k₁ + k₂) := Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.le_add_left _ _)
  have hpow7 : 2 ^ (k₁ + k₂ + 7) = 128 * 2 ^ (k₁ + k₂) := by rw [Nat.pow_add, Nat.mul_comm]
  let w := pairWord w₁ w₂
  have hw_len : w.length ≤ 2 ^ (k₁ + k₂ + 7) := by
    dsimp only [w]; rw [pairWord_length]; clear * - hw₁_len hw₂_len hw₁_bw hpow1 hpow2 hpow7; omega
  have hu₁_run : detRun u₁ [] w = (w.length + ((detRun v₁ [] w₁).1 + 2) + 1, some x) := by
    dsimp only [u₁, w]; rw [detRun_withWitFst, parsePairWord_pairWord]; dsimp only
    rw [detRun_unwrapTrue, detRun_guardExp]; dsimp only; simp only [hw₁_len, h1, and_self, ↓reduceIte, hr₁.2, Nat.add_assoc]
  have hu₂_run : detRun u₂ x w = (w.length + ((detRun v₂ x w₂).1 + 2) + 1, some y) := by
    dsimp only [u₂, w]; rw [detRun_withWitSnd, parsePairWord_pairWord]; dsimp only
    rw [detRun_unwrapTrue, detRun_guardExp]; dsimp only; simp only [hw₂_len, h2, and_self, ↓reduceIte, hr₂.2, Nat.add_assoc]
  have hv_run : detRun v [] w =
      ((w.length + ((detRun v₁ [] w₁).1 + 2) + 1) +
        (w.length + ((detRun v₂ x w₂).1 + 2) + 1) +
        (pairWord x y).length + 2, some (true :: pairWord x y)) := by
    dsimp only [v]; rw [detRun_wrapTrue, detRun_pairPipe]; dsimp only
    rw [hu₁_run]; dsimp only; rw [hu₂_run]; rfl
  have hv_steps : (detRun v [] w).1 ≤ 2 ^ (k₁ + k₂ + 7) := by
    rw [hv_run, pairWord_length]; dsimp only [w]; rw [pairWord_length]
    clear * - h1 h2 hx_lt hy_lt hw₁_len hw₂_len hw₁_bw hx_bw hpow1 hpow2 hpow7; omega
  refine ⟨v, k₁ + k₂ + 7, by clear * - hcost₁ hcost₂ henc; omega, ⟨w, hw_len, ?_⟩, ?_⟩
  · rw [detEval_eq_some_iff]
    exact ⟨hv_steps, by rw [hv_run]⟩
  · intro w' out' _ hw'
    rw [detEval_eq_some_iff] at hw'
    rcases detRun_wrapTrue_eq_some hw'.2 with ⟨out0, hpp, hcons⟩
    rcases detRun_pairPipe_eq_some hpp with ⟨x', y', hu1, hu2, rfl⟩
    have hx'_eq : x' = x := by
      rcases detRun_withWitFst_eq_some hu1 with ⟨w₁', _, _, hgw1⟩
      have hguard := detRun_guardExp_eq_some (detRun_unwrapTrue_eq_some hgw1)
      exact huniq₁ w₁' x' hguard.1 (detEval_eq_some_iff.mpr ⟨hguard.2.1, hguard.2.2⟩)
    subst hx'_eq
    have hy'_eq : y' = y := by
      rcases detRun_withWitSnd_eq_some hu2 with ⟨_, w₂', _, hgw2⟩
      have hguard := detRun_guardExp_eq_some (detRun_unwrapTrue_eq_some hgw2)
      exact huniq₂ w₂' y' hguard.1 (detEval_eq_some_iff.mpr ⟨hguard.2.1, hguard.2.2⟩)
    subst hy'_eq
    exact (List.cons.inj hcons).2

/-- Project the second component of an unambiguously specified pair in `nKt`. -/
theorem nkt_snd_of_pair {x y : Word} {B : Nat} (h : HasSmallNKt (pairWord x y) B) :
    HasSmallNKt y (B + 2 * bitWidth B + 24) := by
  obtain ⟨v, k, hcost, ⟨w, hw_len, hw_ev⟩, huniq⟩ := h
  have hr := detEval_eq_some_iff.mp hw_ev
  let v' := DetProg.wrapTrue (DetProg.pipe (DetProg.unwrapTrue (DetProg.guardExp k v)) DetProg.sndPair)
  have hk_le : k ≤ B := by omega
  have hm_bw : bitWidth k ≤ bitWidth B := bitWidth_mono hk_le
  have henc : (encodeDetProg v').length ≤ (encodeDetProg v).length + 2 * bitWidth B + 21 := by
    simp only [v', encodeDetProg, encodeLenPF_length, List.length_append, List.length_cons, List.length_nil]
    omega
  have hp_lt : (pairWord x y).length < (detRun v [] w).1 := by
    have := detRun_out_length_lt_steps v [] w (true :: pairWord x y) hr.2
    rw [List.length_cons] at this
    omega
  have hv'_run : detRun v' [] w =
      (((detRun v [] w).1 + 2) + ((pairWord x y).length + 1) + 2, some (true :: y)) := by
    simp only [v', detRun_wrapTrue, detRun_pipe, detRun_unwrapTrue, detRun_guardExp, detRun_sndPair,
      hw_len, hr.1, hr.2, and_self, ↓reduceIte, parsePairWord_pairWord, Option.map_some]
  have hv'_steps : (detRun v' [] w).1 ≤ 2 ^ (k + 3) := by
    rw [hv'_run]
    have h1 := hr.1
    have hp1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow3 : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [Nat.pow_add]; omega
    omega
  refine ⟨v', k + 3, by omega, ⟨w, Nat.le_trans hw_len
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_right k 3)), ?_⟩, ?_⟩
  · rw [detEval_eq_some_iff]
    exact ⟨hv'_steps, by rw [hv'_run]⟩
  · intro w' y' _ hw'_ev
    rw [detEval_eq_some_iff] at hw'_ev
    rcases detRun_wrapTrue_eq_some hw'_ev.2 with ⟨y0, hpipe, hcons⟩
    rcases detRun_pipe_eq_some hpipe with ⟨mid, hug, hsnd⟩
    have hguard := detRun_guardExp_eq_some (detRun_unwrapTrue_eq_some hug)
    have hmid_eq : mid = pairWord x y :=
      huniq w' mid hguard.1 (detEval_eq_some_iff.mpr ⟨hguard.2.1, hguard.2.2⟩)
    rw [hmid_eq, detRun_sndPair, parsePairWord_pairWord] at hsnd
    have hy0 : y0 = y := (Option.some.inj hsnd).symm
    rw [hy0] at hcons
    exact (List.cons.inj hcons).2

/-! ### `nKt` vs `Kt` Inversion Asymmetry & Goldberg–Hu–Lu–Lyu–Oliveira (`ECCC TR26-290`) -/

/-- Injectivity of a concrete multi-output circuit generator on `{0,1}^{G.inLen}`. -/
def IsInjectiveGenerator (G : MultiOutputCircuit) : Prop :=
  ∀ s₁ s₂ : Word, s₁.length = G.inLen → s₂.length = G.inLen →
    evalMulti G s₁ = evalMulti G s₂ → s₁ = s₂

/-- Explicit cost of nondeterministically inverting `G` via `ifEqEmit`. -/
def genInvBudget (G : MultiOutputCircuit) : Nat :=
  (encodeMultiPF G).length + bitWidth (G.inLen + G.gates.length + G.outputs.length + 1) + 28

/-- **`nKt(s | G(s))` is Tiny for Every Injective Circuit Generator:**
a nondeterministic verifier of size `O(|G| + log(|G| + n))` guesses `s'` and verifies `G(s') = y`. -/
theorem generator_inversion_small_nkt (G : MultiOutputCircuit)
    (hwf : G.WellFormed) (hpure : G.IsPure) (hInj : IsInjectiveGenerator G)
    (s : Word) (hs : s.length = G.inLen) :
    HasSmallNKtAt (evalMulti G s) s (genInvBudget G) := by
  let y := evalMulti G s
  let v := DetProg.ifEqEmit DetProg.echoAux (DetProg.pipe DetProg.echoWit (DetProg.multiCircuit G)) DetProg.echoWit
  have henc : (encodeDetProg v).length = (encodeMultiPF G).length + 24 := by
    simp only [v, encodeDetProg, List.length_append, List.length_cons, List.length_nil]
    omega
  let M := G.inLen + G.gates.length + G.outputs.length + 1
  let k := bitWidth M + 3
  have hm_lt : M < 2 ^ bitWidth M := lt_two_pow_bitWidth M M (Nat.le_refl M)
  have hk_pow : 2 ^ k = 8 * 2 ^ bitWidth M := by
    simp only [k]; rw [Nat.pow_add, show (2 ^ 3 : Nat) = 8 by decide, Nat.mul_comm]
  have hy_len : y.length = G.outputs.length := evalMulti_length G s
  have hv_run : detRun v y s =
      ((y.length + 1) + ((s.length + 1) + (s.length + G.gates.length + G.outputs.length + 1) + 1) +
        (s.length + 1) + y.length + s.length + 1, some (true :: s)) := by
    simp only [v, detRun_ifEqEmit, detRun_echoAux, detRun_pipe, detRun_echoWit,
      detRun_multiCircuit_of_wf_pure G hwf hpure s s hs, y, beq_self_eq_true, ↓reduceIte]
  have hv_steps : (detRun v y s).1 ≤ 2 ^ k := by
    rw [hv_run, hy_len, hs]
    change (G.outputs.length + 1) + ((G.inLen + 1) + M + 1) +
      (G.inLen + 1) + G.outputs.length + G.inLen + 1 ≤ 2 ^ k
    rw [hk_pow]; clear * - hm_lt; omega
  refine ⟨v, k, by dsimp only [M, k]; unfold genInvBudget; omega, ⟨s, by rw [hs, hk_pow]; clear * - hm_lt; omega, ?_⟩, ?_⟩
  · rw [detEval_eq_some_iff]
    exact ⟨hv_steps, by rw [hv_run]⟩
  · intro w' x' _ hw'
    rw [detEval_eq_some_iff] at hw'
    have hres := hw'.2
    simp only [v, detRun_ifEqEmit, detRun_echoAux, detRun_echoWit] at hres
    cases hm : detRun (DetProg.pipe DetProg.echoWit (DetProg.multiCircuit G)) y w' with
    | mk t2 r2 =>
        rw [hm] at hres
        cases r2 with
        | none => cases hres
        | some b =>
            have hres_eq := Option.some.inj hres
            cases heq : (evalMulti G s == b) with
            | false => simp only [heq, Bool.false_eq_true, ↓reduceIte] at hres_eq; cases hres_eq
            | true =>
                simp only [heq, ↓reduceIte] at hres_eq
                have hcons := (List.cons.inj hres_eq).2
                have hb : (detRun (.multiCircuit G) w' w').2 = some b := by
                  have := congrArg Prod.snd hm
                  rw [detRun_pipe, detRun_echoWit] at this; exact this
                by_cases hlen_eq : w'.length = G.inLen
                · rw [detRun_multiCircuit_of_wf_pure G hwf hpure w' w' hlen_eq] at hb
                  have hy_b : y = evalMulti G w' := (beq_iff_eq.mp heq).trans (Option.some.inj hb).symm
                  rw [← hcons, (hInj s w' hs hlen_eq hy_b).symm]
                · rw [detRun_multiCircuit] at hb; simp only [hlen_eq, ↓reduceIte] at hb; cases hb

/-- Deterministic forward joint budget for `⟨G(s), s⟩` (`≤ |s| + |G| + O(log(|G| + |s|))`). -/
def genJointKtBudget (G : MultiOutputCircuit) (s : Word) : Nat :=
  s.length + (encodeMultiPF G).length + 2 * bitWidth s.length +
    bitWidth (G.inLen + G.gates.length + G.outputs.length + 1) + 35

/-- Forward evaluation puts `⟨G(s), s⟩` inside deterministic `Kt` with budget `genJointKtBudget G s`. -/
theorem generator_joint_small_kt (G : MultiOutputCircuit)
    (hwf : G.WellFormed) (hpure : G.IsPure) (s : Word) (hs : s.length = G.inLen) :
    HasSmallKt (pairWord (evalMulti G s) s) (genJointKtBudget G s) := by
  let y := evalMulti G s
  let p := DetProg.pipe (DetProg.pipe (DetProg.constWord s) (DetProg.pairPipe DetProg.echoAux (DetProg.multiCircuit G)))
    DetProg.swapPair
  have henc : (encodeDetProg p).length =
      s.length + (encodeMultiPF G).length + 2 * bitWidth s.length + 29 := by
    simp only [p, encodeDetProg, encodeLenPF_length, List.length_append,
      List.length_cons, List.length_nil]
    omega
  let M := G.inLen + G.gates.length + G.outputs.length + 1
  let k := bitWidth M + 5
  have hm_lt : M < 2 ^ bitWidth M := lt_two_pow_bitWidth M M (Nat.le_refl M)
  have hk_pow : 2 ^ k = 32 * 2 ^ bitWidth M := by
    simp only [k]; rw [Nat.pow_add, show (2 ^ 5 : Nat) = 32 by decide, Nat.mul_comm]
  have hy_len : y.length = G.outputs.length := evalMulti_length G s
  have hmc : detRun (DetProg.multiCircuit G) s [] =
      (s.length + G.gates.length + G.outputs.length + 1, some y) :=
    detRun_multiCircuit_of_wf_pure G hwf hpure s [] hs
  have hp_run : detRun p [] [] =
      ((s.length + 1) + ((s.length + 1) + (s.length + G.gates.length + G.outputs.length + 1) +
        (pairWord s y).length + 1) + 1 +
        ((pairWord s y).length + (pairWord y s).length + 1) + 1, some (pairWord y s)) := by
    dsimp only [p]
    rw [detRun_pipe, detRun_pipe]
    simp only [detRun_constWord, detRun_pairPipe, detRun_echoAux, hmc, detRun_swapPair,
      parsePairWord_pairWord]
  have hbw_M : 2 * bitWidth M + 1 ≤ 4 * 2 ^ bitWidth M := by
    have h1 : bitWidth M ≤ M + 1 := by unfold bitWidth; have := Nat.log_le_self 2 M; omega
    clear * - h1 hm_lt; omega
  have hbw_s : 2 * bitWidth s.length + 1 ≤ 4 * 2 ^ bitWidth M := by
    have := bitWidth_mono (show s.length ≤ M by clear * - hs; omega); clear * - this hbw_M; omega
  have hbw_y : 2 * bitWidth y.length + 1 ≤ 4 * 2 ^ bitWidth M := by
    have := bitWidth_mono (show y.length ≤ M by clear * - hy_len; omega); clear * - this hbw_M; omega
  have hp_steps : (detRun p [] []).1 ≤ 2 ^ k := by
    rw [hp_run, pairWord_length, pairWord_length, hy_len, hs]
    rw [hs] at hbw_s; rw [hy_len] at hbw_y; rw [hk_pow]
    clear * - hm_lt hbw_s hbw_y; omega
  refine ⟨p, k, by dsimp only [M, k]; unfold genJointKtBudget; omega, ?_⟩
  rw [detEval_eq_some_iff]
  exact ⟨hp_steps, by rw [hp_run]⟩

/-- Conditional Symmetry-of-Information predicate for deterministic `Kt`. -/
def DetSoIHoldsAt (x y : Word) (Δ : Nat) : Prop :=
  ∀ B₀ : Nat, HasSmallKt (pairWord x y) B₀ →
    ∃ B₁ B₂ : Nat, B₁ + B₂ ≤ B₀ + Δ ∧ HasSmallKt x B₁ ∧ HasSmallKtAt x y B₂

/-- Conditional Symmetry-of-Information predicate for nondeterministic `nKt` (`TR26-290`). -/
def NKtSoIHoldsAt (x y : Word) (Δ : Nat) : Prop :=
  ∀ B₀ : Nat, HasSmallNKt (pairWord x y) B₀ →
    ∃ B₁ B₂ : Nat, B₁ + B₂ ≤ B₀ + Δ ∧ HasSmallNKt x B₁ ∧ HasSmallNKtAt x y B₂

/-- Monotone `O(|G| + log M)` overhead incurred when projecting an `nKt` description of `G(s)` back to `s`. -/
def genPreservedOverhead (G : MultiOutputCircuit) (M : Nat) : Nat :=
  let Bpair := M + genInvBudget G + 2 * bitWidth M + 2 * bitWidth (genInvBudget G) + 42
  genInvBudget G + 2 * bitWidth M + 2 * bitWidth (genInvBudget G) + 2 * bitWidth Bpair + 66

/-- Monotonicity of `genPreservedOverhead G` in its size argument. -/
theorem genPreservedOverhead_mono (G : MultiOutputCircuit) {a b : Nat} (h : a ≤ b) :
    genPreservedOverhead G a ≤ genPreservedOverhead G b := by
  unfold genPreservedOverhead
  dsimp only
  have h1 := bitWidth_mono h
  have h2 := bitWidth_mono (by omega :
    a + genInvBudget G + 2 * bitWidth a + 2 * bitWidth (genInvBudget G) + 42 ≤
    b + genInvBudget G + 2 * bitWidth b + 2 * bitWidth (genInvBudget G) + 42)
  omega

/-- Wait-free `nKt` lower-bound preservation through an injective pure circuit generator. -/
theorem injective_generator_preserves_nkt_lower_bound (G : MultiOutputCircuit)
    (hwf : G.WellFormed) (hpure : G.IsPure) (hInj : IsInjectiveGenerator G)
    (s : Word) (hs : s.length = G.inLen) {B : Nat} (hY : HasSmallNKt (evalMulti G s) B) :
    HasSmallNKt s (B + genPreservedOverhead G B) :=
  hasSmallNKtAt_mono (by unfold genPreservedOverhead; dsimp only; omega)
    (nkt_snd_of_pair (nkt_pair_subadditive_upper_bound hY (generator_inversion_small_nkt G hwf hpure hInj s hs)))

/-- **Symmetry of Information Implies Generator Inversion (`nkt_symmetry_implies_generator_inversion`):**
for any injective pure generator `G` and `nKt`-incompressible seed `s` (`¬ HasSmallNKt s B_seed`),
if deterministic `Kt` obeys Symmetry of Information on `(G(s), s)` with slack `Δ`, then `s` is
deterministically inverted from `G(s)` within budget `O(|G| + (|s| - B_seed) + Δ + log n)`. -/
theorem nkt_symmetry_implies_generator_inversion (G : MultiOutputCircuit)
    (hwf : G.WellFormed) (hpure : G.IsPure) (hInj : IsInjectiveGenerator G)
    (s : Word) (hs : s.length = G.inLen) {B_seed Δ : Nat}
    (hIncomp : ¬ HasSmallNKt s B_seed)
    (hSoI : DetSoIHoldsAt (evalMulti G s) s Δ) :
    HasSmallKtAt (evalMulti G s) s
      ((genJointKtBudget G s + Δ + 10 + genPreservedOverhead G (genJointKtBudget G s + Δ + 10)) - B_seed) := by
  obtain ⟨B₁, B₂, hsum, hKtY, hKtInv⟩ :=
    hSoI (genJointKtBudget G s) (generator_joint_small_kt G hwf hpure s hs)
  have hNKtY := nKt_le_Kt hKtY
  have hNKtS := injective_generator_preserves_nkt_lower_bound G hwf hpure hInj s hs hNKtY
  have hlt : B_seed < (B₁ + 10) + genPreservedOverhead G (B₁ + 10) := by
    by_contra hle
    exact hIncomp (hasSmallNKtAt_mono (Nat.le_of_not_lt hle) hNKtS)
  have hmono := genPreservedOverhead_mono G (by omega : B₁ + 10 ≤ genJointKtBudget G s + Δ + 10)
  exact hasSmallKtAt_mono (by omega) hKtInv

/-- **Exponential `nKt` vs. `Kt` Symmetry-of-Information Asymmetry (`nkt_symmetry_of_information_asymmetry`):**
for any injective generator `G` and `nKt`-incompressible seed `s` (`¬ HasSmallNKt s B_seed`) that
resists deterministic inversion up to budget `B_inv` (`¬ HasSmallKtAt (evalMulti G s) s B_inv`):
1. `nKt(s | G(s)) ≤ genInvBudget G` unconditionally (nondeterminism inverts injective `G` easily),
2. `Kt(s | G(s)) > B_inv` (exponential `nKt` vs `Kt` gap),
3. Deterministic `Kt` Symmetry of Information fails on `(G(s), s)` whenever `B_inv` exceeds
   `genJointKtBudget G s + Δ + 10 + genPreservedOverhead G ... - B_seed`. -/
theorem nkt_symmetry_of_information_asymmetry (G : MultiOutputCircuit)
    (hwf : G.WellFormed) (hpure : G.IsPure) (hInj : IsInjectiveGenerator G)
    (s : Word) (hs : s.length = G.inLen) {B_seed B_inv Δ : Nat}
    (hIncomp : ¬ HasSmallNKt s B_seed)
    (hOWF : ¬ HasSmallKtAt (evalMulti G s) s B_inv)
    (hGap : (genJointKtBudget G s + Δ + 10 + genPreservedOverhead G (genJointKtBudget G s + Δ + 10)) - B_seed ≤ B_inv) :
    HasSmallNKtAt (evalMulti G s) s (genInvBudget G) ∧
      ¬ HasSmallKtAt (evalMulti G s) s B_inv ∧
      ¬ DetSoIHoldsAt (evalMulti G s) s Δ := by
  refine ⟨generator_inversion_small_nkt G hwf hpure hInj s hs, hOWF, ?_⟩
  intro hSoI
  exact hOWF (hasSmallKtAt_mono hGap
    (nkt_symmetry_implies_generator_inversion G hwf hpure hInj s hs hIncomp hSoI))

/-- **`TR26-290` §1.2.1 Subtlety Witness (`tr26_290_nkt_owf_no_direct_contradiction`):**
unlike deterministic `Kt`, pure `nKt` puts the inverse `s | G(s)` in budget `genInvBudget G`,
demonstrating formally why standard cryptographic OWF hardness alone does not break `nKt` SoI. -/
theorem tr26_290_nkt_owf_no_direct_contradiction (G : MultiOutputCircuit)
    (hwf : G.WellFormed) (hpure : G.IsPure) (hInj : IsInjectiveGenerator G)
    (s : Word) (hs : s.length = G.inLen) :
    HasSmallNKtAt (evalMulti G s) s (genInvBudget G) ∧
      HasSmallNKt (pairWord (evalMulti G s) s) (genJointKtBudget G s + 10) :=
  ⟨generator_inversion_small_nkt G hwf hpure hInj s hs,
    nKt_le_Kt (generator_joint_small_kt G hwf hpure s hs)⟩

/-- **`TR26-290` Canonical Pair Separation (`tr26_290_canonical_pair_breaks_nkt_soi`):**
any pair `(x, y)` constructed with joint `nKt` cost `≤ B_joint` whose components satisfy
`¬ HasSmallNKt x B₁` and `¬ HasSmallNKtAt x y B₂` witnesses a concrete failure of `NKtSoIHoldsAt x y Δ`
for all `Δ` with `B_joint + Δ ≤ B₁ + B₂ + 1`. -/
theorem tr26_290_canonical_pair_breaks_nkt_soi {x y : Word} {B_joint B₁ B₂ Δ : Nat}
    (hJoint : HasSmallNKt (pairWord x y) B_joint)
    (hx : ¬ HasSmallNKt x B₁) (hy : ¬ HasSmallNKtAt x y B₂)
    (hGap : B_joint + Δ ≤ B₁ + B₂ + 1) :
    ¬ NKtSoIHoldsAt x y Δ := by
  intro hSoI
  obtain ⟨A₁, A₂, hsum, hAx, hAy⟩ := hSoI B_joint hJoint
  have h1 : B₁ < A₁ := by by_contra hle; exact hx (hasSmallNKtAt_mono (Nat.le_of_not_lt hle) hAx)
  have h2 : B₂ < A₂ := by by_contra hle; exact hy (hasSmallNKtAt_mono (Nat.le_of_not_lt hle) hAy)
  omega

/-- **Gap-Collapse Contraction (`nkt_soi_implies_witness_compression`):**
if `NKtSoIHoldsAt x w Δ` holds on `(x, w)` with `HasSmallNKt (pairWord x w) B_joint` and
`¬ HasSmallNKt x B_x`, then `nKt(w | x)` compresses below `B_joint + Δ - B_x`. -/
theorem nkt_soi_implies_witness_compression {x w : Word} {B_joint B_x Δ : Nat}
    (hJoint : HasSmallNKt (pairWord x w) B_joint) (hx : ¬ HasSmallNKt x B_x)
    (hSoI : NKtSoIHoldsAt x w Δ) :
    HasSmallNKtAt x w ((B_joint + Δ) - (B_x + 1)) := by
  obtain ⟨A₁, A₂, hsum, hAx, hAw⟩ := hSoI B_joint hJoint
  have hlt : B_x + 1 ≤ A₁ := by
    by_contra hle
    exact hx (hasSmallNKtAt_mono (by omega) hAx)
  exact hasSmallNKtAt_mono (by omega) hAw

/-- **Unified Meta-Complexity & PRF Barrier Synthesis:**
combines:
1. `WindowCollapseAndMetaComplexity.meta_complexity_np_conp_polarity_barrier` (`NP`→`SAT` vs `coNP` polarity),
2. `ParallelKtAndWeakProofBarrier.depth3_tc0_prf_implies_kp_average_case_hard_choice_free` (depth-3 `TC^0` PRF defeats every circuit-constructive `OneSidedKPGapApproximator`),
3. Unconditional `nKt` incompressibility (`nkt_counting_incompressibility`) and `nKt` vs `Kt` generator asymmetry (`nkt_symmetry_of_information_asymmetry`). -/
theorem a6_k12a_l13b_unified_meta_complexity_bridge
    {A k : Nat} {invDenom : Nat → Nat}
    (F : PNP.ThresholdAndNaturalProofsFrontier.TC0PRFEnsemble 3 A k)
    (hWire : ∀ (n : Nat) (s : Fin (F.seedCount n)),
      PNP.Depth3TC0AndPRFFrontier.tc0WireCount (F.fn n s) ≤ A * (n + 2) ^ k)
    (P : PNP.NaturalProofsBarrier.TruthTableProperty) (D : Nat → Nat)
    (hCons : PNP.Depth3TC0AndPRFFrontier.CircuitConstructiveProperty P D)
    (hSec : PNP.Depth3TC0AndPRFFrontier.CircuitPRFSecure
      (PNP.Depth3TC0AndPRFFrontier.tc0PRFToPRFEnsemble F hWire) D invDenom) :
    (∀ (Comp : Word → Bool), PNP.SATCertificate.InNP Comp →
      PNP.SATCertificate.PolyPrimrecReduces Comp PNP.SATCertificate.satWord) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
      PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
        (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
    (¬ PNP.ParallelKtAndWeakProofBarrier.OneSidedKPGapApproximator
      PNP.ParallelKtAndWeakProofBarrier.depth3TC0Class
      (PNP.Depth3TC0AndPRFFrontier.depth3CodePolyBound A k) invDenom P) ∧
    (∀ (n B : Nat), B + 2 ≤ n → ∃ s : Word, s.length = n ∧ ¬ HasSmallNKt s B) :=
  ⟨PNP.WindowCollapseAndMetaComplexity.meta_complexity_np_conp_polarity_barrier.1,
    PNP.WindowCollapseAndMetaComplexity.meta_complexity_np_conp_polarity_barrier.2.2.1,
    PNP.ParallelKtAndWeakProofBarrier.depth3_tc0_prf_implies_kp_average_case_hard_choice_free
      F hWire P D hCons hSec,
    fun n B hBn => nkt_counting_incompressibility [] n B hBn⟩

end L13b

/-!
## Section 3: Pure Top-Down `AC^0` Parity Lower Bounds (`ECCC TR26-221`) & Unified Synthesis
-/

section L13c

/-! ### Top-Down Subcubes, Shattering, and Pajor's Lemma (`[propext, Quot.sound]`) -/

/-- `agreeOn x y P` holds iff `x` and `y` agree on every coordinate selected by `P` (`P[i] = true`). -/
def agreeOn : Word → Word → Word → Bool
  | [], _, _ => true
  | _, [], _ => true
  | _, _, [] => true
  | a :: xs, b :: ys, p :: ps => (!p || (a == b)) && agreeOn xs ys ps

/-- `agreeOutside x y P` holds iff `y ∈ [x]_P` (`x` and `y` agree outside `P`, i.e., where `P[i] = false`). -/
def agreeOutside : Word → Word → Word → Bool
  | [], _, _ => true
  | _, [], _ => true
  | _, _, [] => true
  | a :: xs, b :: ys, p :: ps => (p || (a == b)) && agreeOutside xs ys ps

/-- Coordinate-wise subset order on characteristic masks (`P ⊆ Q`). -/
def subMask : Word → Word → Bool
  | [], [] => true
  | a :: xs, b :: ys => (!a || b) && subMask xs ys
  | _, _ => false

private theorem word_beq_self (x : Word) : (x == x) = true := by
  induction x with
  | nil => rfl
  | cons b xs ih => cases b <;> exact ih

/-- Reflexivity of coordinate-mask agreement `agreeOn`. -/
theorem agreeOn_refl (x P : Word) : agreeOn x x P = true := by
  induction x generalizing P with
  | nil => rfl
  | cons a xs ih =>
      cases P with
      | nil => rfl
      | cons p ps => cases p <;> cases a <;> exact ih ps

/-- Reflexivity of outside-mask agreement `agreeOutside`. -/
theorem agreeOutside_refl (x P : Word) : agreeOutside x x P = true := by
  induction x generalizing P with
  | nil => rfl
  | cons a xs ih =>
      cases P with
      | nil => rfl
      | cons p ps => cases p <;> cases a <;> exact ih ps

/-- Symmetry of outside-mask agreement `agreeOutside`. -/
theorem agreeOutside_symm (x y P : Word) : agreeOutside x y P = agreeOutside y x P := by
  induction x generalizing y P with
  | nil => cases y <;> cases P <;> rfl
  | cons a xs ih =>
      cases y with
      | nil => cases P <;> rfl
      | cons b ys =>
          cases P with
          | nil => rfl
          | cons p ps =>
              simp only [agreeOutside, ih ys ps]
              cases a <;> cases b <;> rfl

/-- Antitonicity of `agreeOn` in the mask: agreement on `Q` implies agreement on any submask `P ⊆ Q`. -/
theorem agreeOn_mono {x y P Q : Word} (hsub : subMask P Q = true)
    (hagree : agreeOn x y Q = true) : agreeOn x y P = true := by
  induction P generalizing Q x y with
  | nil =>
      cases x <;> cases y <;> rfl
  | cons a ps ih =>
      cases Q with
      | nil => cases hsub
      | cons b qs =>
          cases x with
          | nil => rfl
          | cons u xs =>
              cases y with
              | nil => rfl
              | cons v ys =>
                  simp only [subMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub
                  simp only [agreeOn, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                    beq_iff_eq] at hagree ⊢
                  refine ⟨?_, ih hsub.2 hagree.2⟩
                  rcases hsub.1 with rfl | hb
                  · exact Or.inl rfl
                  · rcases hagree.1 with hc | heq
                    · rw [hb] at hc; cases hc
                    · exact Or.inr heq

/-- `X` shatters coordinate subset `P ⊆ [n]` iff every length-`n` pattern matches some `x ∈ X` on `P`. -/
def shattersBool (n : Nat) (X : List Word) (P : Word) : Bool :=
  (PNP.ConstructiveKarpLipton.wordsOfLen n).all (fun y => X.any (fun x => agreeOn x y P))

/-- Downward closure of shattering: if `X` shatters `Q` and `P ⊆ Q`, then `X` shatters `P`. -/
theorem shattersBool_downward_closed {n : Nat} {X : List Word} {P Q : Word}
    (hsub : subMask P Q = true) (hQ : shattersBool n X Q = true) :
    shattersBool n X P = true := by
  unfold shattersBool at hQ ⊢
  rw [List.all_eq_true] at hQ ⊢
  intro y hy
  obtain ⟨x, hx, hag⟩ := List.any_eq_true.mp (hQ y hy)
  exact List.any_eq_true.mpr ⟨x, hx, agreeOn_mono hsub hag⟩

private def splitBitWords (b0 : Bool) : List Word → List Word
  | [] => []
  | (b :: tl) :: xs => if b = b0 then tl :: splitBitWords b0 xs else splitBitWords b0 xs
  | [] :: xs => splitBitWords b0 xs

private theorem mem_splitBitWords_iff (b0 : Bool) (X : List Word) (w : Word) :
    w ∈ splitBitWords b0 X ↔ (b0 :: w) ∈ X := by
  induction X with
  | nil => simp only [splitBitWords, List.not_mem_nil]
  | cons x xs ih =>
      cases x with
      | nil => simp only [splitBitWords, ih, List.mem_cons, reduceCtorEq, false_or]
      | cons b tl =>
          by_cases hb : b = b0
          · subst hb
            simp only [splitBitWords, ↓reduceIte, List.mem_cons, List.cons.injEq, true_and, ih]
          · simp only [splitBitWords, ite_eq_right_iff.mpr (fun h => absurd h hb), ih, List.mem_cons]
            exact ⟨Or.inr, fun h => h.elim (fun he => absurd (List.cons.inj he).1.symm hb) id⟩

private theorem splitBitWords_nodup (b0 : Bool) {X : List Word} (hnd : X.Nodup) :
    (splitBitWords b0 X).Nodup := by
  induction X with
  | nil => simp [splitBitWords]
  | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hx_not, hxs⟩
      have ih' := ih hxs
      cases x with
      | nil => simpa [splitBitWords] using ih'
      | cons b tl =>
          by_cases hb : b = b0
          · subst hb
            simp only [splitBitWords, ↓reduceIte, List.nodup_cons]
            refine ⟨?_, ih'⟩
            intro hmem
            exact hx_not ((mem_splitBitWords_iff b xs tl).mp hmem)
          · simp [splitBitWords, hb, ih']

private theorem splitBitWords_length_add {n : Nat} {X : List Word}
    (hlen : ∀ x ∈ X, x.length = n + 1) :
    (splitBitWords false X).length + (splitBitWords true X).length = X.length := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
      have hx := hlen x List.mem_cons_self
      have hxs := ih (fun w hw => hlen w (List.mem_cons_of_mem x hw))
      cases x with
      | nil => simp only [List.length_nil] at hx; cases hx
      | cons b tl =>
          cases b
          · rw [splitBitWords, splitBitWords,
              ite_eq_left_iff.mpr (fun h => absurd rfl h),
              ite_eq_right_iff.mpr (fun h => by cases h),
              List.length_cons, List.length_cons]
            omega
          · rw [splitBitWords, splitBitWords,
              ite_eq_right_iff.mpr (fun h => by cases h),
              ite_eq_left_iff.mpr (fun h => absurd rfl h),
              List.length_cons, List.length_cons]
            omega

private theorem shattersBool_cons_false_of_left {n : Nat} {X : List Word} {R : Word}
    (h0 : shattersBool n (splitBitWords false X) R = true) :
    shattersBool (n + 1) X (false :: R) = true := by
  unfold shattersBool at h0 ⊢
  rw [List.all_eq_true] at h0 ⊢
  intro y hy
  have hy_len : y.length = n + 1 := (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff (n + 1) y).mp hy
  cases y with
  | nil => simp only [List.length_nil] at hy_len; cases hy_len
  | cons b yt =>
      simp only [List.length_cons] at hy_len
      have hyt : yt ∈ PNP.ConstructiveKarpLipton.wordsOfLen n :=
        (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n yt).mpr (Nat.succ.inj hy_len)
      obtain ⟨x0, hx0, hag⟩ := List.any_eq_true.mp (h0 yt hyt)
      exact List.any_eq_true.mpr ⟨false :: x0, (mem_splitBitWords_iff false X x0).mp hx0,
        by simp only [agreeOn, Bool.not_false, Bool.true_or, Bool.true_and, hag]⟩

private theorem shattersBool_cons_false_of_right {n : Nat} {X : List Word} {R : Word}
    (h1 : shattersBool n (splitBitWords true X) R = true) :
    shattersBool (n + 1) X (false :: R) = true := by
  unfold shattersBool at h1 ⊢
  rw [List.all_eq_true] at h1 ⊢
  intro y hy
  have hy_len : y.length = n + 1 := (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff (n + 1) y).mp hy
  cases y with
  | nil => simp only [List.length_nil] at hy_len; cases hy_len
  | cons b yt =>
      simp only [List.length_cons] at hy_len
      have hyt : yt ∈ PNP.ConstructiveKarpLipton.wordsOfLen n :=
        (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n yt).mpr (Nat.succ.inj hy_len)
      obtain ⟨x1, hx1, hag⟩ := List.any_eq_true.mp (h1 yt hyt)
      exact List.any_eq_true.mpr ⟨true :: x1, (mem_splitBitWords_iff true X x1).mp hx1,
        by simp only [agreeOn, Bool.not_false, Bool.true_or, Bool.true_and, hag]⟩

private theorem shattersBool_cons_true_of_both {n : Nat} {X : List Word} {R : Word}
    (h0 : shattersBool n (splitBitWords false X) R = true)
    (h1 : shattersBool n (splitBitWords true X) R = true) :
    shattersBool (n + 1) X (true :: R) = true := by
  unfold shattersBool at h0 h1 ⊢
  rw [List.all_eq_true] at h0 h1 ⊢
  intro y hy
  have hy_len : y.length = n + 1 := (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff (n + 1) y).mp hy
  cases y with
  | nil => simp only [List.length_nil] at hy_len; cases hy_len
  | cons b yt =>
      simp only [List.length_cons] at hy_len
      have hyt : yt ∈ PNP.ConstructiveKarpLipton.wordsOfLen n :=
        (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n yt).mpr (Nat.succ.inj hy_len)
      cases b
      · obtain ⟨x0, hx0, hag⟩ := List.any_eq_true.mp (h0 yt hyt)
        exact List.any_eq_true.mpr ⟨false :: x0, (mem_splitBitWords_iff false X x0).mp hx0,
          by simp only [agreeOn, Bool.not_true, Bool.false_or, hag]; rfl⟩
      · obtain ⟨x1, hx1, hag⟩ := List.any_eq_true.mp (h1 yt hyt)
        exact List.any_eq_true.mpr ⟨true :: x1, (mem_splitBitWords_iff true X x1).mp hx1,
          by simp only [agreeOn, Bool.not_true, Bool.false_or, hag]; rfl⟩

/-- **Pajor's Lemma (`pajor_lemma`, `[propext, Quot.sound]`):**
any `Nodup` subset `X ⊆ {0,1}^n` shatters at least `X.length` coordinate subsets `R ⊆ [n]`. -/
theorem pajor_lemma : ∀ (n : Nat) (X : List Word),
    (∀ x ∈ X, x.length = n) → X.Nodup →
    X.length ≤ ((PNP.ConstructiveKarpLipton.wordsOfLen n).filter (shattersBool n X)).length := by
  intro n
  induction n with
  | zero =>
      intro X hlen hnd
      cases X with
      | nil => exact Nat.zero_le _
      | cons x xs =>
          have hx := hlen x List.mem_cons_self
          have hx_nil : x = [] := List.length_eq_zero_iff.mp hx
          subst hx_nil
          cases xs with
          | nil =>
              have hsh : shattersBool 0 [[]] [] = true := by
                simp only [shattersBool, PNP.ConstructiveKarpLipton.wordsOfLen, List.all_cons,
                  List.all_nil, Bool.and_true, List.any_cons, List.any_nil, Bool.or_false, agreeOn]
              simp only [List.length_cons, List.length_nil, PNP.ConstructiveKarpLipton.wordsOfLen,
                List.filter_cons, List.filter_nil, hsh, ↓reduceIte, Nat.le_refl]
          | cons y ys =>
              have hy := hlen y (List.mem_cons_of_mem [] List.mem_cons_self)
              have hy_nil : y = [] := List.length_eq_zero_iff.mp hy
              subst hy_nil
              exact absurd List.mem_cons_self (List.nodup_cons.mp hnd).1
  | succ n ih =>
      intro X hlen hnd
      let X0 := splitBitWords false X
      let X1 := splitBitWords true X
      have h0_len : ∀ x ∈ X0, x.length = n := by
        intro x hx
        have := hlen (false :: x) ((mem_splitBitWords_iff false X x).mp hx)
        simp only [List.length_cons] at this
        exact Nat.succ.inj this
      have h1_len : ∀ x ∈ X1, x.length = n := by
        intro x hx
        have := hlen (true :: x) ((mem_splitBitWords_iff true X x).mp hx)
        simp only [List.length_cons] at this
        exact Nat.succ.inj this
      have ih0 := ih X0 h0_len (splitBitWords_nodup false hnd)
      have ih1 := ih X1 h1_len (splitBitWords_nodup true hnd)
      let S0 := (PNP.ConstructiveKarpLipton.wordsOfLen n).filter (shattersBool n X0)
      let S1 := (PNP.ConstructiveKarpLipton.wordsOfLen n).filter (shattersBool n X1)
      let L1 := S0.map (false :: ·)
      let L2 := S1.map (fun R => (shattersBool n X0 R) :: R)
      have hL1_nd : L1.Nodup :=
        (PNP.ConstructiveKarpLipton.wordsOfLen_nodup n |>.filter _).map
          (fun _ _ h => (List.cons.inj h).2)
      have hL2_nd : L2.Nodup :=
        (PNP.ConstructiveKarpLipton.wordsOfLen_nodup n |>.filter _).map
          (fun _ _ h => (List.cons.inj h).2)
      have hL_nd : (L1 ++ L2).Nodup := by
        rw [List.nodup_append]
        refine ⟨hL1_nd, hL2_nd, ?_⟩
        intro a ha1 a' ha2 heq
        subst heq
        rcases List.mem_map.mp ha1 with ⟨R1, hR1, rfl⟩
        rcases List.mem_map.mp ha2 with ⟨R2, hR2, hcons⟩
        have hb := (List.cons.inj hcons).1
        have hR := (List.cons.inj hcons).2
        subst hR
        have hR1s := (List.mem_filter.mp hR1).2
        rw [hR1s] at hb
        cases hb
      have hL_sub : ∀ u ∈ L1 ++ L2,
          u ∈ (PNP.ConstructiveKarpLipton.wordsOfLen (n + 1)).filter (shattersBool (n + 1) X) := by
        intro u hu
        rw [List.mem_filter, PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff]
        rcases List.mem_append.mp hu with hu1 | hu2
        · rcases List.mem_map.mp hu1 with ⟨R, hR, rfl⟩
          have hRf := List.mem_filter.mp hR
          have hRl := (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n R).mp hRf.1
          exact ⟨by rw [List.length_cons, hRl], shattersBool_cons_false_of_left hRf.2⟩
        · rcases List.mem_map.mp hu2 with ⟨R, hR, rfl⟩
          have hRf := List.mem_filter.mp hR
          have hRl := (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n R).mp hRf.1
          refine ⟨by rw [List.length_cons, hRl], ?_⟩
          cases hX0R : shattersBool n X0 R
          · exact shattersBool_cons_false_of_right hRf.2
          · exact shattersBool_cons_true_of_both hX0R hRf.2
      have hle := PNP.AC0ParityLowerBound.list_length_le_of_inj_mem (id) hL_nd
        (fun u hu => hL_sub u hu) (fun _ _ _ _ h => h)
      have hsum : X.length = X0.length + X1.length := (splitBitWords_length_add hlen).symm
      rw [hsum]
      have hL_len : (L1 ++ L2).length = S0.length + S1.length := by
        dsimp only [L1, L2]
        rw [List.length_append, List.length_map, List.length_map]
      dsimp only [S0, S1] at hL_len
      omega

/-! ### Downward-Closed Transference & Integer Shattering Lemma (`Korten Lemma 3`) -/

/-- Exact unnormalized probability weight sum of a predicate `A` over `m`-bit masks
when each `false` has weight `w0` and each `true` has weight `w1`. -/
def weightedCount (w0 w1 : Nat) : (m : Nat) → (Word → Bool) → Nat
  | 0, A => if A [] then 1 else 0
  | m + 1, A =>
      w0 * weightedCount w0 w1 m (fun x => A (false :: x)) +
      w1 * weightedCount w0 w1 m (fun x => A (true :: x))

/-- Downward closure of a Boolean predicate on `m`-bit masks. -/
def IsDownwardClosed (m : Nat) (A : Word → Bool) : Prop :=
  ∀ x y : Word, x.length = m → y.length = m → subMask x y = true → A y = true → A x = true

private theorem isDownwardClosed_cons {m : Nat} {A : Word → Bool} (hA : IsDownwardClosed (m + 1) A) :
    IsDownwardClosed m (fun x => A (false :: x)) ∧
    IsDownwardClosed m (fun x => A (true :: x)) ∧
    (∀ x : Word, x.length = m → A (true :: x) = true → A (false :: x) = true) := by
  have hrefl : ∀ z : Word, subMask z z = true := by
    intro z; induction z with | nil => rfl | cons b zs ih => cases b <;> exact ih
  refine ⟨fun x y hx hy hsub hAy => hA (false :: x) (false :: y) (congrArg Nat.succ hx) (congrArg Nat.succ hy) hsub hAy,
    fun x y hx hy hsub hAy => hA (true :: x) (true :: y) (congrArg Nat.succ hx) (congrArg Nat.succ hy) hsub hAy,
    fun x hx hAx => hA (false :: x) (true :: x) (congrArg Nat.succ hx) (congrArg Nat.succ hx) (hrefl x) hAx⟩

private theorem weightedCount_mono {w0 w1 m : Nat} {A B : Word → Bool}
    (hAB : ∀ x : Word, x.length = m → A x = true → B x = true) :
    weightedCount w0 w1 m A ≤ weightedCount w0 w1 m B := by
  induction m generalizing A B with
  | zero =>
      simp only [weightedCount]
      cases hA : A [] with
      | false => exact Nat.zero_le _
      | true => rw [hAB [] rfl hA]
  | succ m ih =>
      simp only [weightedCount]
      exact Nat.add_le_add
        (Nat.mul_le_mul_left w0 (ih (fun x hx => hAB (false :: x) (congrArg Nat.succ hx))))
        (Nat.mul_le_mul_left w1 (ih (fun x hx => hAB (true :: x) (congrArg Nat.succ hx))))

/-- Uniform `(1, 1)` weighted count equals the cardinality of `(wordsOfLen m).filter A`. -/
theorem weightedCount_one_one (m : Nat) (A : Word → Bool) :
    weightedCount 1 1 m A = ((PNP.ConstructiveKarpLipton.wordsOfLen m).filter A).length := by
  induction m generalizing A with
  | zero =>
      simp only [weightedCount, PNP.ConstructiveKarpLipton.wordsOfLen, List.filter_cons,
        List.filter_nil]
      split <;> simp
  | succ m ih =>
      simp only [weightedCount, Nat.one_mul, PNP.ConstructiveKarpLipton.wordsOfLen,
        List.filter_append, List.length_append]
      have hmap : ∀ (b : Bool) (xs : List Word),
          ((xs.map (b :: ·)).filter A).length = (xs.filter (fun x => A (b :: x))).length := by
        intro b xs
        induction xs with
        | nil => rfl
        | cons x xs ihx =>
            simp only [List.map_cons, List.filter_cons]
            cases A (b :: x) <;> simp [ihx]
      rw [hmap false, hmap true, ih (fun x => A (false :: x)), ih (fun x => A (true :: x))]

/-- Total `(w0, w1)` weight over all `m`-bit masks equals `(w0 + w1) ^ m`. -/
theorem weightedCount_all_true (w0 w1 m : Nat) :
    weightedCount w0 w1 m (fun _ => true) = (w0 + w1) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [weightedCount, ih, Nat.pow_succ]
      rw [← Nat.add_mul, Nat.mul_comm (w0 + w1)]

/-- **Downward-Closed Distribution Coupling (`[propext, Quot.sound]`):**
for downward-closed `A`, lowering each bit's `true`-probability (`w1 / (w0 + w1) ≤ u1 / (u0 + u1)`)
never decreases `weightedCount / (w0 + w1) ^ m`. -/
theorem weightedCount_coupling (u0 u1 w0 w1 : Nat) :
    ∀ (m : Nat) (A : Word → Bool),
      IsDownwardClosed m A → u0 * w1 ≤ w0 * u1 →
      (w0 + w1) ^ m * weightedCount u0 u1 m A ≤ (u0 + u1) ^ m * weightedCount w0 w1 m A := by
  intro m
  induction m with
  | zero =>
      intro A _ _
      simp only [weightedCount, Nat.pow_zero, Nat.one_mul, Nat.le_refl]
  | succ m ih =>
      intro A hA hcmp
      rcases isDownwardClosed_cons hA with ⟨hA0, hA1, hA10⟩
      let A0 := fun x => A (false :: x)
      let A1 := fun x => A (true :: x)
      have ih0 := ih A0 hA0 hcmp
      have ih1 := ih A1 hA1 hcmp
      have hW10 : weightedCount w0 w1 m A1 ≤ weightedCount w0 w1 m A0 :=
        weightedCount_mono hA10
      let W0w := weightedCount w0 w1 m A0
      let W1w := weightedCount w0 w1 m A1
      let W0u := weightedCount u0 u1 m A0
      let W1u := weightedCount u0 u1 m A1
      have hstep1 : (w0 + w1) ^ m * (u0 * W0u + u1 * W1u) ≤
          (u0 + u1) ^ m * (u0 * W0w + u1 * W1w) := by
        have h_u0 := Nat.mul_le_mul_left u0 ih0
        have h_u1 := Nat.mul_le_mul_left u1 ih1
        calc
          (w0 + w1) ^ m * (u0 * W0u + u1 * W1u)
            = u0 * ((w0 + w1) ^ m * W0u) + u1 * ((w0 + w1) ^ m * W1u) := by
                rw [Nat.mul_add]; ac_rfl
          _ ≤ u0 * ((u0 + u1) ^ m * W0w) + u1 * ((u0 + u1) ^ m * W1w) :=
                Nat.add_le_add h_u0 h_u1
          _ = (u0 + u1) ^ m * (u0 * W0w + u1 * W1w) := by
                rw [Nat.mul_add]; ac_rfl
      have hstep2 : (w0 + w1) * (u0 * W0w + u1 * W1w) ≤
          (u0 + u1) * (w0 * W0w + w1 * W1w) := by
        have hdiff_w : u0 * w1 ≤ w0 * u1 := hcmp
        have hdiff_W : W1w ≤ W0w := hW10
        have hprod : (w0 * u1 - u0 * w1) * W1w ≤ (w0 * u1 - u0 * w1) * W0w :=
          Nat.mul_le_mul_left _ hdiff_W
        rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib] at hprod
        have hle1 : u0 * w1 * W1w ≤ w0 * u1 * W1w := Nat.mul_le_mul_right W1w hdiff_w
        have hle0 : u0 * w1 * W0w ≤ w0 * u1 * W0w := Nat.mul_le_mul_right W0w hdiff_w
        have hmain : u0 * w1 * W0w + w0 * u1 * W1w ≤ w0 * u1 * W0w + u0 * w1 * W1w := by omega
        calc
          (w0 + w1) * (u0 * W0w + u1 * W1w)
            = (w0 * u0 * W0w + w1 * u1 * W1w) + (u0 * w1 * W0w + w0 * u1 * W1w) := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; ac_rfl
          _ ≤ (w0 * u0 * W0w + w1 * u1 * W1w) + (w0 * u1 * W0w + u0 * w1 * W1w) :=
                Nat.add_le_add_left hmain _
          _ = (u0 + u1) * (w0 * W0w + w1 * W1w) := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; ac_rfl
      simp only [weightedCount, Nat.pow_succ]
      change (w0 + w1) ^ m * (w0 + w1) * (u0 * W0u + u1 * W1u) ≤
        (u0 + u1) ^ m * (u0 + u1) * (w0 * W0w + w1 * W1w)
      calc
        (w0 + w1) ^ m * (w0 + w1) * (u0 * W0u + u1 * W1u)
          = (w0 + w1) * ((w0 + w1) ^ m * (u0 * W0u + u1 * W1u)) := by ac_rfl
        _ ≤ (w0 + w1) * ((u0 + u1) ^ m * (u0 * W0w + u1 * W1w)) :=
              Nat.mul_le_mul_left (w0 + w1) hstep1
        _ = (u0 + u1) ^ m * ((w0 + w1) * (u0 * W0w + u1 * W1w)) := by ac_rfl
        _ ≤ (u0 + u1) ^ m * ((u0 + u1) * (w0 * W0w + w1 * W1w)) :=
              Nat.mul_le_mul_left _ hstep2
        _ = (u0 + u1) ^ m * (u0 + u1) * (w0 * W0w + w1 * W1w) := by ac_rfl

/-- All length-`n` vectors of natural numbers `< M`. -/
def wordsBase (M : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (List.range M).flatMap (fun c => (wordsBase M n).map (c :: ·))

/-- Cardinality of `wordsBase M n` equals `M ^ n`. -/
theorem wordsBase_length (M n : Nat) : (wordsBase M n).length = M ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [wordsBase, List.length_flatMap, List.length_map, ih]
      have hconst : ((List.range M).map (fun _ => M ^ n)).sum = M * M ^ n := by
        clear ih
        have : ∀ k : Nat, ((List.range k).map (fun _ => M ^ n)).sum = k * M ^ n := by
          intro k
          induction k with
          | zero =>
              simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.zero_mul]
          | succ k ihk =>
              rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton, ihk, Nat.succ_mul]
        exact this M
      rw [hconst, Nat.pow_succ']

/-- Membership in `wordsBase M n` characterizes length-`n` lists of naturals `< M`. -/
theorem mem_wordsBase_iff (M n : Nat) (f : List Nat) :
    f ∈ wordsBase M n ↔ f.length = n ∧ ∀ x ∈ f, x < M := by
  induction n generalizing f with
  | zero =>
      simp only [wordsBase, List.mem_singleton, List.length_eq_zero_iff]
      constructor
      · rintro rfl
        exact ⟨rfl, fun _ h => by cases h⟩
      · rintro ⟨hfl, _⟩
        exact hfl
  | succ n ih =>
      simp only [wordsBase, List.mem_flatMap, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨c, hc, g, hg, rfl⟩
        rcases (ih g).mp hg with ⟨hgl, hgb⟩
        refine ⟨by rw [List.length_cons, hgl], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hgx
        · exact hc
        · exact hgb x hgx
      · rintro ⟨hfl, hfb⟩
        cases f with
        | nil => simp only [List.length_nil] at hfl; cases hfl
        | cons c g =>
            simp only [List.length_cons] at hfl
            refine ⟨c, hfb c List.mem_cons_self, g, (ih g).mpr ⟨Nat.succ.inj hfl,
              fun x hx => hfb x (List.mem_cons_of_mem c hx)⟩, rfl⟩

/-- Characteristic `n`-bit mask `P` extracted from sample `f ∈ wordsBase M n` (`i ∈ P ↔ f[i] = 0`). -/
def maskOfSample (f : List Nat) : Word := f.map (fun a => decide (a = 0))

private theorem list_nodup_range (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
      rw [List.range_succ, List.nodup_append]
      refine ⟨ih, List.nodup_singleton n, fun a ha b hb => ?_⟩
      rw [List.mem_range] at ha
      rw [List.mem_singleton] at hb
      omega

private theorem list_filter_map_count {α β : Type} (f : α → β) (P : β → Bool) (xs : List α) :
    ((xs.map f).filter P).length = (xs.filter (fun x => P (f x))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.filter_cons]
      cases P (f x)
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      · simp only [↓reduceIte, List.length_cons, ih]

private theorem list_length_filter_add_not {α : Type} (xs : List α) (P : α → Bool) :
    (xs.filter P).length + (xs.filter (fun x => !(P x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filter_cons]
      cases P x <;> simp <;> omega

/-- Exact identity relating `(M - 1, 1)` weighted count to filtering `wordsBase M n` via `maskOfSample`. -/
theorem weightedCount_eq_wordsBase_count (M n : Nat) (hM : 1 ≤ M) (A : Word → Bool) :
    weightedCount (M - 1) 1 n A =
      ((wordsBase M n).filter (fun f => A (maskOfSample f))).length := by
  induction n generalizing A with
  | zero =>
      simp only [weightedCount, wordsBase, List.filter_cons, List.filter_nil, maskOfSample,
        List.map_nil]
      cases A [] <;> rfl
  | succ n ih =>
      simp only [weightedCount, wordsBase, List.filter_flatMap]
      have hsplit : ∀ k : Nat, k ≤ M →
          ((List.range k).flatMap (fun c =>
            ((wordsBase M n).map (c :: ·)).filter (fun f => A (maskOfSample f)))).length =
          (if k = 0 then 0 else
            ((wordsBase M n).filter (fun g => A (true :: maskOfSample g))).length +
            (k - 1) * ((wordsBase M n).filter (fun g => A (false :: maskOfSample g))).length) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
            rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
              list_filter_map_count, ihk (Nat.le_of_lt hk)]
            cases k with
            | zero =>
                simp [maskOfSample]
            | succ k' =>
                have hmask : ((wordsBase M n).filter (fun g => A (maskOfSample ((k' + 1) :: g)))).length =
                    ((wordsBase M n).filter (fun g => A (false :: maskOfSample g))).length := by
                  simp [maskOfSample]
                rw [hmask]
                have hne1 : k' + 1 ≠ 0 := Nat.succ_ne_zero k'
                have hne2 : k' + 1 + 1 ≠ 0 := Nat.succ_ne_zero (k' + 1)
                rw [ite_eq_right_iff.mpr (fun h => absurd h hne1),
                  ite_eq_right_iff.mpr (fun h => absurd h hne2)]
                have hsub1 : k' + 1 - 1 = k' := Nat.succ_sub_one k'
                have hsub2 : k' + 1 + 1 - 1 = k' + 1 := Nat.succ_sub_one (k' + 1)
                rw [hsub1, hsub2, Nat.succ_mul]
                omega
      have hM0 : M ≠ 0 := by omega
      rw [hsplit M (Nat.le_refl M), ite_eq_right_iff.mpr (fun h => absurd h hM0),
        ← ih (fun x => A (true :: x)), ← ih (fun x => A (false :: x))]
      omega

private def gridAll (M h : Nat) : Nat → List (List (List Nat))
  | 0 => [[]]
  | n + 1 => (wordsBase M h).flatMap (fun row => (gridAll M h n).map (row :: ·))

private theorem gridAll_nodup (M h n : Nat) : (gridAll M h n).Nodup := by
  have hwb : ∀ M' m', (wordsBase M' m').Nodup := by
    intro M' m'
    induction m' with
    | zero => simp [wordsBase]
    | succ m' ihm =>
        unfold wordsBase
        rw [List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro c _
          exact ihm.map (fun _ _ h => (List.cons.inj h).2)
        · exact List.Pairwise.imp (fun {c₁ c₂} hne => by
            dsimp only [Function.onFun]
            rw [List.disjoint_iff_ne]
            intro x hx₁ y hx₂ heq
            rcases List.mem_map.mp hx₁ with ⟨g₁, _, rfl⟩
            rcases List.mem_map.mp hx₂ with ⟨g₂, _, rfl⟩
            exact hne (List.cons.inj heq).1) (list_nodup_range M')
  induction n with
  | zero => simp [gridAll]
  | succ n ihn =>
      unfold gridAll
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro r _
        exact ihn.map (fun _ _ h => (List.cons.inj h).2)
      · exact List.Pairwise.imp (fun {r₁ r₂} hne => by
          dsimp only [Function.onFun]
          rw [List.disjoint_iff_ne]
          intro x hx₁ y hx₂ heq
          rcases List.mem_map.mp hx₁ with ⟨g₁, _, rfl⟩
          rcases List.mem_map.mp hx₂ with ⟨g₂, _, rfl⟩
          exact hne (List.cons.inj heq).1) (hwb M h)

private theorem mem_gridAll_iff (M h n : Nat) (g : List (List Nat)) :
    g ∈ gridAll M h n ↔ g.length = n ∧ ∀ row ∈ g, row ∈ wordsBase M h := by
  induction n generalizing g with
  | zero =>
      simp only [gridAll, List.mem_singleton, List.length_eq_zero_iff]
      exact ⟨fun h => ⟨h, fun _ hr => by subst h; cases hr⟩, fun h => h.1⟩
  | succ n ih =>
      simp only [gridAll, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨row, hrow, g', hg', rfl⟩
        rcases (ih g').mp hg' with ⟨hgl, hgb⟩
        refine ⟨by rw [List.length_cons, hgl], ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hgr
        · exact hrow
        · exact hgb r hgr
      · rintro ⟨hgl, hgb⟩
        cases g with
        | nil => simp only [List.length_nil] at hgl; cases hgl
        | cons row g' =>
            simp only [List.length_cons] at hgl
            exact ⟨row, hgb row List.mem_cons_self, g', (ih g').mpr ⟨Nat.succ.inj hgl,
              fun r hr => hgb r (List.mem_cons_of_mem row hr)⟩, rfl⟩

private def unionMaskOfGrid (g : List (List Nat)) : Word :=
  g.map (fun row => row.any (fun a => decide (a = 0)))

private def listPow {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | h + 1 => xs.flatMap (fun x => (listPow xs h).map (x :: ·))

private theorem mem_listPow_iff {α : Type} (xs : List α) (h : Nat) (ys : List α) :
    ys ∈ listPow xs h ↔ ys.length = h ∧ ∀ y ∈ ys, y ∈ xs := by
  induction h generalizing ys with
  | zero =>
      simp only [listPow, List.mem_singleton, List.length_eq_zero_iff]
      exact ⟨fun h => ⟨h, fun _ hr => by subst h; cases hr⟩, fun h => h.1⟩
  | succ h ih =>
      simp only [listPow, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨x, hx, ys', hys', rfl⟩
        rcases (ih ys').mp hys' with ⟨hl, hb⟩
        exact ⟨by rw [List.length_cons, hl], fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ hx) (hb y)⟩
      · rintro ⟨hl, hb⟩
        cases ys with
        | nil => simp only [List.length_nil] at hl; cases hl
        | cons y ys' =>
            simp only [List.length_cons] at hl
            exact ⟨y, hb y List.mem_cons_self, ys',
              (ih ys').mpr ⟨Nat.succ.inj hl, fun z hz => hb z (List.mem_cons_of_mem y hz)⟩, rfl⟩

private theorem listPow_filter_length {α : Type} (xs : List α) (P : α → Bool) (h : Nat) :
    ((listPow xs h).filter (fun ys => ys.all P)).length = (xs.filter P).length ^ h := by
  induction h with
  | zero => rfl
  | succ h ih =>
      simp only [listPow, List.filter_flatMap]
      have hflat : ∀ us : List α,
          (us.flatMap (fun x => ((listPow xs h).map (x :: ·)).filter (fun ys => ys.all P))).length =
          (us.filter P).length * (xs.filter P).length ^ h := by
        intro us
        induction us with
        | nil => simp only [List.flatMap_nil, List.length_nil, List.filter_nil, Nat.zero_mul]
        | cons u us ihu =>
            rw [List.flatMap_cons, List.length_append, ihu, list_filter_map_count]
            have h1 : ((listPow xs h).filter (fun ys => (u :: ys).all P)).length =
                if P u then (xs.filter P).length ^ h else 0 := by
              cases hPu : P u
              · have hempty : ((listPow xs h).filter (fun ys => (u :: ys).all P)) = [] :=
                  list_filter_nil_of_forall_false _ _ (fun ys _ => by simp only [List.all_cons, hPu, Bool.false_and])
                change ((listPow xs h).filter (fun ys => (u :: ys).all P)).length = 0
                rw [hempty]
                rfl
              · have hfilt : (listPow xs h).filter (fun ys => (u :: ys).all P) =
                    (listPow xs h).filter (fun ys => ys.all P) := by
                  apply List.filter_congr
                  intro ys _
                  simp only [List.all_cons, hPu, Bool.true_and]
                change ((listPow xs h).filter (fun ys => (u :: ys).all P)).length = (xs.filter P).length ^ h
                rw [hfilt, ih]
            rw [h1, List.filter_cons]
            cases hPu' : P u
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            · simp only [↓reduceIte, List.length_cons, Nat.succ_mul]
              exact Nat.add_comm _ _
      rw [hflat xs, Nat.pow_succ']

private def colOfGrid (j : Nat) (g : List (List Nat)) : List Nat :=
  g.map (fun row => row.getD j 0)

private def tupleOfGrid (h : Nat) (g : List (List Nat)) : List (List Nat) :=
  (List.range h).map (fun j => colOfGrid j g)

private theorem tupleOfGrid_inj {M h n : Nat} {g₁ g₂ : List (List Nat)}
    (hg1 : g₁ ∈ gridAll M h n) (hg2 : g₂ ∈ gridAll M h n)
    (heq : tupleOfGrid h g₁ = tupleOfGrid h g₂) : g₁ = g₂ := by
  rcases (mem_gridAll_iff M h n g₁).mp hg1 with ⟨hl1, hb1⟩
  rcases (mem_gridAll_iff M h n g₂).mp hg2 with ⟨hl2, hb2⟩
  apply List.ext_getElem (hl1.trans hl2.symm)
  intro i hi1 hi2
  have hr1 : g₁[i].length = h := ((mem_wordsBase_iff M h _).mp (hb1 g₁[i] (List.getElem_mem hi1))).1
  have hr2 : g₂[i].length = h := ((mem_wordsBase_iff M h _).mp (hb2 g₂[i] (List.getElem_mem hi2))).1
  apply List.ext_getElem (hr1.trans hr2.symm)
  intro j hj1 hj2
  have hjh : j < h := by omega
  have hcol := congrArg (fun cols => (cols[j]?).getD []) heq
  simp only [tupleOfGrid, List.getElem?_map, List.getElem?_range hjh, Option.map_some,
    Option.getD_some] at hcol
  have hentry := congrArg (fun col => col.getD i 0) hcol
  simp only [colOfGrid, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.map_some,
    Option.getD_some, List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at hentry
  exact hentry

private theorem subMask_col_unionMaskOfGrid {h j : Nat} {g : List (List Nat)}
    (hj : j < h) (hg : ∀ row ∈ g, row.length = h) :
    subMask (maskOfSample (colOfGrid j g)) (unionMaskOfGrid g) = true := by
  induction g with
  | nil => rfl
  | cons row g ih =>
      have hr : row.length = h := hg row List.mem_cons_self
      have hg' : ∀ r ∈ g, r.length = h := fun r hrm => hg r (List.mem_cons_of_mem row hrm)
      simp only [colOfGrid, unionMaskOfGrid, maskOfSample, List.map_cons, subMask,
        Bool.and_eq_true]
      refine ⟨?_, ih hg'⟩
      by_cases h0 : row.getD j 0 = 0
      · have hjr : j < row.length := by omega
        have hmem : 0 ∈ row := by
          have : row[j] = 0 := by simpa [List.getD_eq_getElem?_getD, hjr] using h0
          exact this ▸ List.getElem_mem hjr
        have hany : row.any (fun a => decide (a = 0)) = true :=
          List.any_eq_true.mpr ⟨0, hmem, decide_eq_true rfl⟩
        simp [hany]
      · rw [List.getD_eq_getElem?_getD] at h0
        simp [h0]

private theorem weightedCount_union_bound (M h n : Nat) (hM : 1 ≤ M) (A : Word → Bool)
    (hA : IsDownwardClosed n A) :
    weightedCount ((M - 1) ^ h) (M ^ h - (M - 1) ^ h) n A ≤
      (weightedCount (M - 1) 1 n A) ^ h := by
  have hrow0 : ((wordsBase M h).filter (fun row => !(row.any (fun a => decide (a = 0))))).length =
      (M - 1) ^ h := by
    clear A hA
    induction h with
    | zero => rfl
    | succ h ih =>
        unfold wordsBase
        rw [List.filter_flatMap]
        have hsum : ((List.range M).flatMap (fun c =>
            ((wordsBase M h).map (c :: ·)).filter (fun row => !(row.any (fun a => decide (a = 0)))))).length =
            (M - 1) * (M - 1) ^ h := by
          have hgen : ∀ k, ((List.range (k + 1)).flatMap (fun c =>
              ((wordsBase M h).map (c :: ·)).filter (fun row => !(row.any (fun a => decide (a = 0)))))).length =
              k * (M - 1) ^ h := by
            intro k
            induction k with
            | zero =>
                rw [List.range_succ, List.range_zero, List.nil_append, List.flatMap_singleton, list_filter_map_count]
                have hempty : (wordsBase M h).filter (fun row => !((0 :: row).any (fun a => decide (a = 0)))) = [] :=
                  list_filter_nil_of_forall_false _ _ (fun _ _ => rfl)
                rw [hempty, List.length_nil, Nat.zero_mul]
            | succ k ihk =>
                rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
                  list_filter_map_count, ihk]
                have hnz : decide (k + 1 = 0) = false := decide_eq_false (Nat.succ_ne_zero k)
                have hc : ((wordsBase M h).filter (fun x => !(((k + 1) :: x).any (fun a => decide (a = 0))))).length =
                    (M - 1) ^ h := by simpa only [List.any_cons, hnz, Bool.false_or] using ih
                rw [hc, Nat.succ_mul]
          rw [congrArg List.range (Nat.sub_add_cancel hM).symm]
          exact hgen (M - 1)
        rw [hsum, Nat.pow_succ']
  have hrow1 : ((wordsBase M h).filter (fun row => row.any (fun a => decide (a = 0)))).length =
      M ^ h - (M - 1) ^ h := by
    have hpart := list_length_filter_add_not (wordsBase M h) (fun row => row.any (fun a => decide (a = 0)))
    rw [wordsBase_length] at hpart
    have hneg : ((wordsBase M h).filter (fun row => !(row.any (fun a => decide (a = 0))))).length = (M - 1) ^ h :=
      hrow0
    omega
  have hgrid : ∀ (m : Nat) (B : Word → Bool),
      weightedCount ((M - 1) ^ h) (M ^ h - (M - 1) ^ h) m B =
        ((gridAll M h m).filter (fun g => B (unionMaskOfGrid g))).length := by
    intro m B
    induction m generalizing B with
    | zero =>
        simp only [weightedCount, gridAll, unionMaskOfGrid, List.map_nil, List.filter_cons,
          List.filter_nil]
        cases B [] <;> rfl
    | succ m ihm =>
        simp only [weightedCount, gridAll, List.filter_flatMap]
        have hstep : ∀ (rows : List (List Nat)),
            (rows.flatMap (fun row =>
              ((gridAll M h m).map (row :: ·)).filter (fun g => B (unionMaskOfGrid g)))).length =
            (rows.filter (fun row => !(row.any (fun a => decide (a = 0))))).length *
              ((gridAll M h m).filter (fun g => B (false :: unionMaskOfGrid g))).length +
            (rows.filter (fun row => row.any (fun a => decide (a = 0)))).length *
              ((gridAll M h m).filter (fun g => B (true :: unionMaskOfGrid g))).length := by
          intro rows
          induction rows with
          | nil =>
              simp only [List.flatMap_nil, List.length_nil, List.filter_nil, Nat.zero_mul, Nat.add_zero]
          | cons row rows ihr =>
              rw [List.flatMap_cons, List.length_append, ihr, list_filter_map_count]
              simp only [List.filter_cons, unionMaskOfGrid, List.map_cons]
              cases hany : row.any (fun a => decide (a = 0))
              · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons,
                  Nat.succ_mul]
                omega
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons,
                  Nat.succ_mul]
                omega
        rw [hstep (wordsBase M h), hrow0, hrow1, ← ihm (fun x => B (false :: x)),
          ← ihm (fun x => B (true :: x))]
  rw [hgrid n A, weightedCount_eq_wordsBase_count M n hM A]
  let goodG := (gridAll M h n).filter (fun g => A (unionMaskOfGrid g))
  let goodTuples := (listPow (wordsBase M n) h).filter (fun ys => ys.all (fun f => A (maskOfSample f)))
  have hle_grid : goodG.length ≤ goodTuples.length := by
    apply PNP.AC0ParityLowerBound.list_length_le_of_inj_mem (tupleOfGrid h)
      ((gridAll_nodup M h n).filter _)
    · intro g hg
      rcases List.mem_filter.mp hg with ⟨hgAll, hgA⟩
      rcases (mem_gridAll_iff M h n g).mp hgAll with ⟨hgl, hgb⟩
      rw [List.mem_filter, mem_listPow_iff]
      refine ⟨⟨by simp only [tupleOfGrid, List.length_map, List.length_range], ?_⟩, ?_⟩
      · intro col hcol
        rcases List.mem_map.mp hcol with ⟨j, _, rfl⟩
        rw [mem_wordsBase_iff]
        refine ⟨by simp only [colOfGrid, List.length_map, hgl], ?_⟩
        intro x hx
        rcases List.mem_map.mp hx with ⟨row, hrow, rfl⟩
        have hrb := ((mem_wordsBase_iff M h row).mp (hgb row hrow)).2
        by_cases hjr : j < row.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr, Option.getD_some]
          exact hrb row[j] (List.getElem_mem hjr)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hjr), Option.getD_none]
          exact hM
      · rw [List.all_eq_true]
        intro col hcol
        rcases List.mem_map.mp hcol with ⟨j, hj, rfl⟩
        have hsub := subMask_col_unionMaskOfGrid (List.mem_range.mp hj)
          (fun r hr => ((mem_wordsBase_iff M h r).mp (hgb r hr)).1)
        exact hA (maskOfSample (colOfGrid j g)) (unionMaskOfGrid g)
          (by simp only [maskOfSample, colOfGrid, List.length_map, hgl])
          (by simp only [unionMaskOfGrid, List.length_map, hgl]) hsub hgA
    · intro g₁ hg1 g₂ hg2 heq
      exact tupleOfGrid_inj (List.mem_filter.mp hg1).1 (List.mem_filter.mp hg2).1 heq
  rw [listPow_filter_length] at hle_grid
  exact hle_grid

private theorem bernoulli_lower_bound (M h : Nat) (hh : h ≤ M) :
    (M - h) * M ^ h ≤ (M - 1) ^ h * M := by
  induction h with
  | zero => simp only [Nat.sub_zero, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.le_refl]
  | succ h ih =>
      have ih' := ih (Nat.le_of_lt hh)
      have hmul := Nat.mul_le_mul_right (M - 1) ih'
      rw [Nat.pow_succ (M - 1) h, Nat.pow_succ M h]
      calc
        (M - (h + 1)) * (M ^ h * M)
          ≤ (M - h) * M ^ h * (M - 1) := by
              have hquad : (M - (h + 1)) * M ≤ (M - h) * (M - 1) := by
                rcases M with _ | M'
                · omega
                · simp only [Nat.succ_sub_one]
                  have hd1 : M' + 1 - (h + 1) = M' - h := by omega
                  have hd2 : M' + 1 - h = (M' - h) + 1 := by omega
                  rw [hd1, hd2, Nat.mul_succ, Nat.succ_mul]
                  omega
              calc
                (M - (h + 1)) * (M ^ h * M) = ((M - (h + 1)) * M) * M ^ h := by ac_rfl
                _ ≤ ((M - h) * (M - 1)) * M ^ h := Nat.mul_le_mul_right _ hquad
                _ = (M - h) * M ^ h * (M - 1) := by ac_rfl
        _ ≤ (M - 1) ^ h * M * (M - 1) := hmul
        _ = (M - 1) ^ h * (M - 1) * M := by ac_rfl

private theorem nat_lt_of_mul_lt_mul_left {a b c : Nat} (h : a * b < a * c) : b < c := by
  cases Nat.lt_or_ge b c with
  | inl hlt => exact hlt
  | inr hge =>
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left a hge)))

private theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : b * a < c * a) : b < c := by
  cases Nat.lt_or_ge b c with
  | inl hlt => exact hlt
  | inr hge =>
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right a hge)))

private theorem binomial_lower_strict {x y b : Nat} (hb : 1 ≤ b) (hy : 1 ≤ y) (hby : b * y ≥ x + y) :
    2 * x ^ b < (x + y) ^ b := by
  have hbin : ∀ k : Nat, x ^ k + k * x ^ (k - 1) * y ≤ (x + y) ^ k := by
    intro k
    induction k with
    | zero =>
        simp only [Nat.pow_zero, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
    | succ k ihk =>
        cases k with
        | zero =>
            simp only [Nat.zero_add, Nat.pow_one, Nat.sub_self, Nat.pow_zero, Nat.one_mul,
              Nat.mul_one, Nat.le_refl]
        | succ k' =>
            have h1 := Nat.mul_le_mul_right (x + y) ihk
            rw [Nat.pow_succ (x + y) (k' + 1)]
            have hlin : x ^ (k' + 1 + 1) + (k' + 1 + 1) * x ^ (k' + 1) * y ≤
                (x ^ (k' + 1) + (k' + 1) * x ^ k' * y) * (x + y) := by
              have hpow2 : x ^ (k' + 1 + 1) = x ^ (k' + 1) * x := Nat.pow_succ x (k' + 1)
              have hpow1 : x ^ (k' + 1) = x ^ k' * x := Nat.pow_succ x k'
              have hleft : x ^ (k' + 1 + 1) + (k' + 1 + 1) * x ^ (k' + 1) * y =
                  x ^ (k' + 1) * x + (x ^ (k' + 1) * y + (k' + 1) * x ^ k' * y * x) := by
                rw [hpow2, Nat.succ_mul (k' + 1) (x ^ (k' + 1)), Nat.add_mul]
                calc
                  x ^ (k' + 1) * x + ((k' + 1) * x ^ (k' + 1) * y + x ^ (k' + 1) * y)
                    = x ^ (k' + 1) * x + (x ^ (k' + 1) * y + (k' + 1) * (x ^ k' * x) * y) := by
                        rw [hpow1]; ac_rfl
                  _ = x ^ (k' + 1) * x + (x ^ (k' + 1) * y + (k' + 1) * x ^ k' * y * x) := by ac_rfl
              have hright : (x ^ (k' + 1) + (k' + 1) * x ^ k' * y) * (x + y) =
                  (x ^ (k' + 1) * x + (x ^ (k' + 1) * y + (k' + 1) * x ^ k' * y * x)) +
                  (k' + 1) * x ^ k' * y * y := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
                ac_rfl
              rw [hleft, hright]
              exact Nat.le_add_right _ _
            exact Nat.le_trans hlin h1
  cases x with
  | zero =>
      simp only [Nat.zero_pow (by omega : 0 < b), Nat.zero_add]
      exact Nat.pow_pos (by omega)
  | succ x' =>
      have hx : 1 ≤ x' + 1 := by omega
      have hxb := hbin b
      have hpow : (x' + 1) ^ b = (x' + 1) ^ (b - 1) * (x' + 1) := by
        cases b with | zero => omega | succ b' => exact Nat.pow_succ _ _
      have hmul : (x' + 1 + b * y) * (x' + 1) ^ b ≤ (x' + 1) * (x' + 1 + y) ^ b := by
        have h2 := Nat.mul_le_mul_left (x' + 1) hxb
        have hterm : b * (x' + 1) ^ b * y = (x' + 1) * (b * (x' + 1) ^ (b - 1) * y) := by
          calc
            b * (x' + 1) ^ b * y = b * ((x' + 1) ^ (b - 1) * (x' + 1)) * y := by rw [hpow]
            _ = (x' + 1) * (b * (x' + 1) ^ (b - 1) * y) := by ac_rfl
        calc
          (x' + 1 + b * y) * (x' + 1) ^ b
            = (x' + 1) * (x' + 1) ^ b + b * (x' + 1) ^ b * y := by rw [Nat.add_mul]; ac_rfl
          _ = (x' + 1) * (x' + 1) ^ b + (x' + 1) * (b * (x' + 1) ^ (b - 1) * y) := by rw [hterm]
          _ = (x' + 1) * ((x' + 1) ^ b + b * (x' + 1) ^ (b - 1) * y) := by rw [Nat.mul_add]
          _ ≤ (x' + 1) * (x' + 1 + y) ^ b := h2
      have hgt : 2 * (x' + 1) < x' + 1 + b * y := by omega
      have hstrict : 2 * (x' + 1) * (x' + 1) ^ b < (x' + 1 + b * y) * (x' + 1) ^ b :=
        Nat.mul_lt_mul_of_pos_right hgt (Nat.pow_pos hx)
      have hcmp : (x' + 1) * (2 * (x' + 1) ^ b) < (x' + 1) * (x' + 1 + y) ^ b := by
        calc
          (x' + 1) * (2 * (x' + 1) ^ b) = 2 * (x' + 1) * (x' + 1) ^ b := by ac_rfl
          _ < (x' + 1 + b * y) * (x' + 1) ^ b := hstrict
          _ ≤ (x' + 1) * (x' + 1 + y) ^ b := hmul
      exact nat_lt_of_mul_lt_mul_left hcmp

/-- **Pure `ℕ` Shattering Lemma (`Korten Lemma 3`, `[propext, Quot.sound]`):**
if `X ⊆ {0,1}^n` has `2 ^ n ≤ 2 ^ k * X.length` (`k ≥ 1`), and we sample `P` with coordinate
inclusion rate `p = 1 / M` where `M = 4 * k * b` (`b ≥ 1`), then the fraction of samples `P`
NOT shattered by `X` is strictly less than `1 / b` (`b * notShattered < M ^ n`). -/
theorem shattering_lemma (n k b : Nat) (hk : 1 ≤ k) (hb : 1 ≤ b) (X : List Word)
    (hX_len : ∀ x ∈ X, x.length = n) (hX_nd : X.Nodup)
    (hDef : 2 ^ n ≤ 2 ^ k * X.length) :
    let M := 4 * k * b
    let bad := ((wordsBase M n).filter (fun f => !(shattersBool n X (maskOfSample f)))).length
    b * bad < M ^ n := by
  intro M bad
  let h := k * b
  have hM_eq : M = 4 * h := Nat.mul_assoc 4 k b
  have hh1 : 1 ≤ h := Nat.mul_pos hk hb
  have hM1 : 1 ≤ M := by rw [hM_eq]; clear * - hh1; omega
  have hbern := bernoulli_lower_bound M h (by rw [hM_eq]; clear * -; omega)
  have hrate : 3 * M ^ h ≤ 4 * (M - 1) ^ h := by
    have h4h : h * (3 * M ^ h) ≤ h * (4 * (M - 1) ^ h) := by
      have hsub : 4 * h - h = 3 * h := by clear * -; omega
      calc h * (3 * M ^ h) = (M - h) * M ^ h := by rw [hM_eq, hsub, ← Nat.mul_assoc, Nat.mul_comm h 3]
        _ ≤ (M - 1) ^ h * M := hbern
        _ = h * (4 * (M - 1) ^ h) := by rw [hM_eq, Nat.mul_comm _ (4 * h), Nat.mul_assoc, Nat.mul_left_comm]
    exact Nat.le_of_mul_le_mul_left h4h hh1
  have hhalf : M ^ h - (M - 1) ^ h ≤ (M - 1) ^ h := by clear * - hrate; omega
  let A := shattersBool n X
  have hA_dc : IsDownwardClosed n A := fun _ _ _ _ hsub hQ => shattersBool_downward_closed hsub hQ
  have hcoup := weightedCount_coupling 1 1 ((M - 1) ^ h) (M ^ h - (M - 1) ^ h) n A hA_dc
    (by rw [Nat.one_mul, Nat.mul_one]; exact hhalf)
  rw [Nat.add_sub_cancel' (Nat.pow_le_pow_left (Nat.sub_le M 1) h), weightedCount_one_one] at hcoup
  have h2n := Nat.le_trans hDef (Nat.mul_le_mul_left (2 ^ k) (pajor_lemma n X hX_len hX_nd))
  have hgood_pow : M ^ (n * h) ≤ 2 ^ k * (weightedCount (M - 1) 1 n A) ^ h := by
    have h2n'' : 2 ^ n * (M ^ h) ^ n ≤ 2 ^ n * (2 ^ k * weightedCount ((M - 1) ^ h) (M ^ h - (M - 1) ^ h) n A) := by
      calc 2 ^ n * (M ^ h) ^ n
          ≤ (2 ^ k * ((PNP.ConstructiveKarpLipton.wordsOfLen n).filter A).length) * (M ^ h) ^ n := Nat.mul_le_mul_right _ h2n
        _ = 2 ^ k * ((M ^ h) ^ n * ((PNP.ConstructiveKarpLipton.wordsOfLen n).filter A).length) := by rw [Nat.mul_assoc, Nat.mul_comm _ ((M ^ h) ^ n)]
        _ ≤ 2 ^ k * ((1 + 1) ^ n * weightedCount ((M - 1) ^ h) (M ^ h - (M - 1) ^ h) n A) := Nat.mul_le_mul_left _ hcoup
        _ = 2 ^ n * (2 ^ k * weightedCount ((M - 1) ^ h) (M ^ h - (M - 1) ^ h) n A) := Nat.mul_left_comm _ _ _
    have hcut := Nat.le_of_mul_le_mul_left h2n'' (Nat.pow_pos (Nat.succ_pos 1))
    rw [← Nat.pow_mul, Nat.mul_comm h n] at hcut
    exact Nat.le_trans hcut (Nat.mul_le_mul_left (2 ^ k) (weightedCount_union_bound M h n hM1 A hA_dc))
  let good := weightedCount (M - 1) 1 n A
  have hpart : good + bad = M ^ n := by
    have hp := list_length_filter_add_not (wordsBase M n) (fun f => A (maskOfSample f))
    rw [wordsBase_length, ← weightedCount_eq_wordsBase_count M n hM1] at hp; exact hp
  cases Nat.lt_or_ge (b * bad) (M ^ n) with
  | inl hlt => exact hlt
  | inr hge =>
    exfalso
    cases Nat.eq_zero_or_pos good with
    | inl hg0 =>
        have hgood0 : weightedCount (M - 1) 1 n A = 0 := hg0
        rw [hgood0, Nat.zero_pow hh1, Nat.mul_zero] at hgood_pow
        exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (Nat.pow_pos hM1) hgood_pow)
    | inr hgp =>
        have hbad1 : 1 ≤ bad := by
          have hpos : 1 ≤ M ^ n := Nat.pow_pos hM1
          rcases hbad_eq : bad with _ | _
          · rw [hbad_eq, Nat.mul_zero] at hge; exact absurd hge (Nat.not_le_of_gt hpos)
          · exact Nat.succ_pos _
        have hstrict_b : 2 * good ^ b < (M ^ n) ^ b := by
          rw [← hpart]
          exact binomial_lower_strict hb hbad1 (by clear * - hge hpart; omega)
        have hstrict_k : 2 ^ k * (good ^ b) ^ k < ((M ^ n) ^ b) ^ k := by
          rw [← Nat.mul_pow]; exact Nat.pow_lt_pow_left hstrict_b (Nat.ne_of_gt hk)
        rw [← Nat.pow_mul, Nat.mul_comm b k, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm b k] at hstrict_k
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hstrict_k hgood_pow)

/-! ### Pure `ℕ` Projections, Bucket Deficit (`Korten Lemma 4`), and `(M + 1)^r ≤ 3 * M^r` -/

/-- Number of `true` coordinates in mask `S`. -/
def countTrue : Word → Nat
  | [] => 0
  | true :: xs => countTrue xs + 1
  | false :: xs => countTrue xs

/-- Number of `true` bits in `S` is at most `S.length`. -/
theorem countTrue_le_length (S : Word) : countTrue S ≤ S.length := by
  induction S with
  | nil => exact Nat.le_refl 0
  | cons b xs ih =>
      cases b <;> simp only [countTrue, List.length_cons] <;> omega

/-- Coordinates of `x` strictly outside mask `S` (`S[i] = false`). -/
def projOutside : Word → Word → Word
  | [], _ => []
  | _, [] => []
  | b :: xs, s :: ss => if s then projOutside xs ss else b :: projOutside xs ss

/-- Coordinates of `x` strictly inside mask `S` (`S[i] = true`). -/
def restrictOn : Word → Word → Word
  | [], _ => []
  | _, [] => []
  | b :: xs, s :: ss => if s then b :: restrictOn xs ss else restrictOn xs ss

/-- Length of `projOutside x S` equals `S.length - countTrue S`. -/
theorem projOutside_length {x S : Word} (hx : x.length = S.length) :
    (projOutside x S).length = S.length - countTrue S := by
  induction x generalizing S with
  | nil =>
      cases S with
      | nil => rfl
      | cons _ _ => cases hx
  | cons b xs ih =>
      cases S with
      | nil => cases hx
      | cons s ss =>
          have hlen : xs.length = ss.length := Nat.succ.inj hx
          have ih' := ih hlen
          have hct := countTrue_le_length ss
          cases s
          · simp only [projOutside, Bool.false_eq_true, ↓reduceIte, List.length_cons,
              countTrue, ih']
            omega
          · simp only [projOutside, ↓reduceIte, countTrue, List.length_cons, ih']
            omega

/-- Length of `restrictOn x S` equals `countTrue S`. -/
theorem restrictOn_length {x S : Word} (hx : x.length = S.length) :
    (restrictOn x S).length = countTrue S := by
  induction x generalizing S with
  | nil =>
      cases S with
      | nil => rfl
      | cons _ _ => cases hx
  | cons b xs ih =>
      cases S with
      | nil => cases hx
      | cons s ss =>
          have hlen : xs.length = ss.length := Nat.succ.inj hx
          cases s <;> simp only [restrictOn, Bool.false_eq_true, ↓reduceIte, countTrue,
            List.length_cons, ih hlen]

/-- `agreeOutside x y S = true` iff `x` and `y` have identical projections outside `S`. -/
theorem agreeOutside_iff_projOutside_eq {x y S : Word}
    (hx : x.length = S.length) (hy : y.length = S.length) :
    agreeOutside x y S = true ↔ projOutside x S = projOutside y S := by
  induction x generalizing y S with
  | nil =>
      cases S with
      | nil =>
          cases y with
          | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
          | cons _ _ => cases hy
      | cons _ _ => cases hx
  | cons a xs ih =>
      cases S with
      | nil => cases hx
      | cons s ss =>
          cases y with
          | nil => cases hy
          | cons b ys =>
              have hx' : xs.length = ss.length := Nat.succ.inj hx
              have hy' : ys.length = ss.length := Nat.succ.inj hy
              cases s
              · simp only [agreeOutside, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
                  projOutside, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, ih hx' hy']
              · simp only [agreeOutside, Bool.true_or, Bool.true_and, projOutside, ↓reduceIte,
                  ih hx' hy']

/-- Monotonicity of `agreeOutside` in the mask: agreement outside `P` implies agreement outside any supermask `Q ⊇ P`. -/
theorem agreeOutside_subMask {x y P Q : Word} (hsub : subMask P Q = true)
    (hag : agreeOutside x y P = true) : agreeOutside x y Q = true := by
  induction P generalizing Q x y with
  | nil =>
      cases Q with
      | nil => cases x <;> cases y <;> rfl
      | cons _ _ => cases hsub
  | cons a ps ih =>
      cases Q with
      | nil => cases hsub
      | cons b qs =>
          cases x with
          | nil => rfl
          | cons u xs =>
              cases y with
              | nil => rfl
              | cons v ys =>
                  simp only [subMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub
                  simp only [agreeOutside, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hag ⊢
                  refine ⟨?_, ih hsub.2 hag.2⟩
                  rcases hag.1 with rfl | heq
                  · rcases hsub.1 with hc | rfl
                    · cases hc
                    · exact Or.inl rfl
                  · exact Or.inr heq

/-- Two equal-length words agreeing both outside `S` (`projOutside`) and inside `S` (`restrictOn`) are equal. -/
theorem restrictOn_inj_of_projOutside_eq {x y S : Word}
    (hx : x.length = S.length) (hy : y.length = S.length)
    (hp : projOutside x S = projOutside y S) (hr : restrictOn x S = restrictOn y S) :
    x = y := by
  induction x generalizing y S with
  | nil =>
      cases y with
      | nil => rfl
      | cons _ _ =>
          have hS0 : S.length = 0 := hx.symm
          rw [hS0] at hy
          cases hy
  | cons a xs ih =>
      cases S with
      | nil => cases hx
      | cons s ss =>
          cases y with
          | nil => cases hy
          | cons b ys =>
              have hx' : xs.length = ss.length := Nat.succ.inj hx
              have hy' : ys.length = ss.length := Nat.succ.inj hy
              cases s
              · simp only [projOutside, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at hp
                simp only [restrictOn, Bool.false_eq_true, ↓reduceIte] at hr
                exact congrArg₂ (· :: ·) hp.1 (ih hx' hy' hp.2 hr)
              · simp only [projOutside, ↓reduceIte] at hp
                simp only [restrictOn, ↓reduceIte, List.cons.injEq] at hr
                exact congrArg₂ (· :: ·) hr.1 (ih hx' hy' hp hr.2)

/-- Number of words in `{0,1}^n` lying in the subcube `[y]_P` equals `2 ^ countTrue P`. -/
theorem wordsOfLen_count_agreeOutside {y P : Word} (hy : y.length = P.length) :
    ((PNP.ConstructiveKarpLipton.wordsOfLen P.length).filter (agreeOutside y · P)).length =
      2 ^ countTrue P := by
  induction P generalizing y with
  | nil =>
      cases y with
      | nil => rfl
      | cons _ _ => cases hy
  | cons p ps ih =>
      cases y with
      | nil => cases hy
      | cons b ys =>
          simp only [List.length_cons] at hy
          have hy' : ys.length = ps.length := Nat.succ.inj hy
          have ih' := ih hy'
          simp only [List.length_cons, PNP.ConstructiveKarpLipton.wordsOfLen, List.filter_append,
            List.length_append, list_filter_map_count]
          cases p
          · cases b
            · have hfalse : (PNP.ConstructiveKarpLipton.wordsOfLen ps.length).filter
                  (fun x => agreeOutside (false :: ys) (false :: x) (false :: ps)) =
                  (PNP.ConstructiveKarpLipton.wordsOfLen ps.length).filter
                    (agreeOutside ys · ps) := by
                apply List.filter_congr; intro x _
                simp only [agreeOutside, Bool.false_or]; rfl
              have htrue : (PNP.ConstructiveKarpLipton.wordsOfLen ps.length).filter
                  (fun x => agreeOutside (false :: ys) (true :: x) (false :: ps)) = [] :=
                list_filter_nil_of_forall_false _ _ (fun _ _ => rfl)
              rw [hfalse, htrue, ih']
              simp only [countTrue, List.length_nil, Nat.add_zero]
            · have hfalse : (PNP.ConstructiveKarpLipton.wordsOfLen ps.length).filter
                  (fun x => agreeOutside (true :: ys) (false :: x) (false :: ps)) = [] :=
                list_filter_nil_of_forall_false _ _ (fun _ _ => rfl)
              have htrue : (PNP.ConstructiveKarpLipton.wordsOfLen ps.length).filter
                  (fun x => agreeOutside (true :: ys) (true :: x) (false :: ps)) =
                  (PNP.ConstructiveKarpLipton.wordsOfLen ps.length).filter
                    (agreeOutside ys · ps) := by
                apply List.filter_congr; intro x _
                simp only [agreeOutside, Bool.false_or]; rfl
              rw [hfalse, htrue, ih']
              simp only [countTrue, List.length_nil, Nat.zero_add]
          · have hfalse : (PNP.ConstructiveKarpLipton.wordsOfLen ps.length).filter
                (fun x => agreeOutside (b :: ys) (false :: x) (true :: ps)) =
                (PNP.ConstructiveKarpLipton.wordsOfLen ps.length).filter
                  (agreeOutside ys · ps) := by
              apply List.filter_congr; intro x _
              simp only [agreeOutside, Bool.true_or, Bool.true_and]
            have htrue : (PNP.ConstructiveKarpLipton.wordsOfLen ps.length).filter
                (fun x => agreeOutside (b :: ys) (true :: x) (true :: ps)) =
                (PNP.ConstructiveKarpLipton.wordsOfLen ps.length).filter
                  (agreeOutside ys · ps) := by
              apply List.filter_congr; intro x _
              simp only [agreeOutside, Bool.true_or, Bool.true_and]
            rw [hfalse, htrue, ih', countTrue, Nat.pow_succ]
            omega

/-- Exact combinatorial sum `∑_{f ∈ [M]^n} 2^{|maskOfSample f|} = (M + 1)^n`. -/
theorem sum_wordsBase_two_pow_countTrue (M n : Nat) (hM : 1 ≤ M) :
    ((wordsBase M n).map (fun f => 2 ^ countTrue (maskOfSample f))).sum = (M + 1) ^ n := by
  induction n with
  | zero =>
      simp only [wordsBase, maskOfSample, countTrue, List.map_nil, List.map_cons,
        List.sum_cons, List.sum_nil, Nat.pow_zero, Nat.add_zero]
  | succ n ih =>
      have hmap_sum : ∀ (rs : List Nat),
          (((rs.flatMap (fun c => (wordsBase M n).map (c :: ·))).map
            (fun f => 2 ^ countTrue (maskOfSample f))).sum) =
          (rs.map (fun c =>
            (((wordsBase M n).map (c :: ·)).map (fun f => 2 ^ countTrue (maskOfSample f))).sum)).sum := by
        intro rs
        induction rs with
        | nil => rfl
        | cons r rs ihr => simp only [List.flatMap_cons, List.map_append, List.sum_append, ihr, List.map_cons, List.sum_cons]
      have hsplit : ∀ k ≤ M,
          ((List.range k).map (fun c =>
            (((wordsBase M n).map (c :: ·)).map (fun f => 2 ^ countTrue (maskOfSample f))).sum)).sum =
          (if k = 0 then 0 else (k + 1) * (M + 1) ^ n) := by
        intro k hk
        induction k with
        | zero =>
            simp only [List.range_zero, List.map_nil, List.sum_nil, ite_true]
        | succ k ihk =>
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton, ihk (Nat.le_of_lt hk), List.map_map]
            simp only [Function.comp_def]
            cases k with
            | zero =>
                have hzero : ((wordsBase M n).map (fun x => 2 ^ countTrue (maskOfSample (0 :: x)))).sum =
                    2 * (M + 1) ^ n := by
                  have hmap : (wordsBase M n).map (fun x => 2 ^ countTrue (maskOfSample (0 :: x))) =
                      (wordsBase M n).map (fun x => 2 * 2 ^ countTrue (maskOfSample x)) := by
                    apply List.map_congr_left
                    intro x _
                    simp only [maskOfSample, List.map_cons, decide_true, countTrue, Nat.pow_succ, Nat.mul_comm]
                  have hsum2 : ∀ xs : List (List Nat),
                      (xs.map (fun x => 2 * 2 ^ countTrue (maskOfSample x))).sum =
                      2 * (xs.map (fun x => 2 ^ countTrue (maskOfSample x))).sum := by
                    intro xs
                    induction xs with
                    | nil => simp only [List.map_nil, List.sum_nil, Nat.mul_zero]
                    | cons x xs ihxs => simp only [List.map_cons, List.sum_cons, ihxs, Nat.mul_add]
                  rw [hmap, hsum2, ih]
                rw [hzero]
                have hf1 : (1 = 0) = False := eq_false Nat.one_ne_zero
                simp only [Nat.zero_add, hf1, ↓reduceIte, Nat.one_add]
            | succ k' =>
                have hpos : ((wordsBase M n).map (fun x => 2 ^ countTrue (maskOfSample ((k' + 1) :: x)))).sum =
                    (M + 1) ^ n := by
                  have hmap : (wordsBase M n).map (fun x => 2 ^ countTrue (maskOfSample ((k' + 1) :: x))) =
                      (wordsBase M n).map (fun x => 2 ^ countTrue (maskOfSample x)) := by
                    apply List.map_congr_left
                    intro x _
                    simp only [maskOfSample, List.map_cons, decide_eq_false (Nat.succ_ne_zero k'), countTrue]
                  rw [hmap, ih]
                rw [hpos]
                have hne1 : k' + 1 ≠ 0 := Nat.succ_ne_zero k'
                have hne2 : k' + 1 + 1 ≠ 0 := Nat.succ_ne_zero (k' + 1)
                rw [ite_eq_right_iff.mpr (fun h => absurd h hne1),
                  ite_eq_right_iff.mpr (fun h => absurd h hne2)]
                rw [Nat.succ_mul (k' + 1 + 1) ((M + 1) ^ n)]
      simp only [wordsBase]
      rw [hmap_sum (List.range M), hsplit M (Nat.le_refl M),
        ite_eq_right_iff.mpr (fun h => absurd h (by omega : M ≠ 0)), Nat.pow_succ']

/-- Elements of `X` agreeing with `x` strictly outside `S`. -/
def bucketWords (X : List Word) (S x : Word) : List Word :=
  X.filter (agreeOutside x · S)

/-- `x` lies in a bucket of size `< 2 ^ (countTrue S - (k + 6))`. -/
def isBadBucket (k : Nat) (X : List Word) (S x : Word) : Bool :=
  decide (2 ^ (k + 6) * (bucketWords X S x).length < 2 ^ countTrue S)

private theorem sum_filter_proj_eq {α : Type} (X : List α) (ps : List Word) (hnd : ps.Nodup)
    (proj : α → Word) (hmem : ∀ x ∈ X, proj x ∈ ps) (g : Word → Bool) :
    (ps.map (fun p => (X.filter (fun x => (proj x == p) && g p)).length)).sum =
      (X.filter (fun x => g (proj x))).length := by
  induction X with
  | nil =>
      clear hnd hmem
      induction ps with
      | nil => rfl
      | cons _ ps ih => rw [List.map_cons, List.sum_cons, ih]; rfl
  | cons x xs ih =>
      have hx_mem : proj x ∈ ps := hmem x List.mem_cons_self
      have ih' := ih (fun z hz => hmem z (List.mem_cons_of_mem x hz))
      have hsplit : (ps.map (fun p =>
          ((x :: xs).filter (fun z => (proj z == p) && g p)).length)).sum =
          (ps.map (fun p => (xs.filter (fun z => (proj z == p) && g p)).length +
            if (proj x == p) && g p then 1 else 0)).sum := by
        congr 1
        apply List.map_congr_left
        intro p _
        simp only [List.filter_cons]
        cases (proj x == p) && g p
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        · simp only [↓reduceIte, List.length_cons]
      have hsum_add : ∀ {γ : Type} (l : List γ) (f₁ f₂ : γ → Nat),
          (l.map (fun a => f₁ a + f₂ a)).sum = (l.map f₁).sum + (l.map f₂).sum := by
        intro γ l f₁ f₂
        induction l with | nil => rfl | cons a l ihl => simp only [List.map_cons, List.sum_cons, ihl]; omega
      have hind : (ps.map (fun p => if (proj x == p) && g p then 1 else 0)).sum =
          if g (proj x) then 1 else 0 := by
        clear ih ih' hsplit hsum_add hmem
        induction ps with
        | nil => cases hx_mem
        | cons p ps ihp =>
            rcases List.nodup_cons.mp hnd with ⟨hp_not, hps⟩
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hx_mem with rfl | hrest
            · have h0 : ∀ ls : List Word, proj x ∉ ls →
                  (ls.map (fun q => if (proj x == q) && g q then 1 else 0)).sum = 0 := by
                intro ls hnot
                induction ls with
                | nil => rfl
                | cons q qs ihqs =>
                    have hqp : proj x ≠ q := fun h => hnot (h ▸ List.mem_cons_self)
                    simp only [List.map_cons, List.sum_cons, beq_eq_false_iff_ne.mpr hqp,
                      Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                    exact ihqs (fun hm => hnot (List.mem_cons_of_mem q hm))
              rw [h0 ps hp_not, Nat.add_zero, word_beq_self, Bool.true_and]
            · have hneq : proj x ≠ p := fun h => hp_not (h ▸ hrest)
              simp only [beq_eq_false_iff_ne.mpr hneq, Bool.false_and, Bool.false_eq_true,
                ↓reduceIte, Nat.zero_add]
              exact ihp hps hrest
      rw [hsplit, hsum_add, ih', hind]
      simp only [List.filter_cons]
      cases g (proj x)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · simp only [↓reduceIte, List.length_cons]

/-- **Pure `ℕ` Bucket Deficit Lemma (`Korten Lemma 4`, Shannon-entropy-free):**
for any subset `X ⊆ {0,1}^n` with `2^n ≤ 2^k * |X|` and any mask `S` of length `n`,
at most `1 / 64` of elements `x ∈ X` fall into buckets `bucketWords X S x`
whose deficit inside `S` exceeds `k + 6`. -/
theorem bucket_deficit_lemma (n k : Nat) (X : List Word)
    (hX_len : ∀ x ∈ X, x.length = n) (hDef : 2 ^ n ≤ 2 ^ k * X.length)
    (S : Word) (hS : S.length = n) :
    64 * (X.filter (fun x => isBadBucket k X S x)).length ≤ X.length := by
  let s := countTrue S
  have hs : s ≤ n := by
    have hct := countTrue_le_length S
    rw [hS] at hct
    exact hct
  let m := n - s
  let ps := PNP.ConstructiveKarpLipton.wordsOfLen m
  have hps_nd : ps.Nodup := PNP.ConstructiveKarpLipton.wordsOfLen_nodup m
  have hmem : ∀ x ∈ X, projOutside x S ∈ ps := by
    intro x hx
    rw [PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff]
    exact (projOutside_length ((hX_len x hx).trans hS.symm)).trans (by dsimp only [m, s]; rw [hS])
  let B : Word → List Word := fun p => X.filter (fun z => projOutside z S == p)
  let g : Word → Bool := fun p => decide (2 ^ (k + 6) * (B p).length < 2 ^ s)
  have hfilter_eq : X.filter (fun x => isBadBucket k X S x) =
      X.filter (fun x => g (projOutside x S)) := by
    apply List.filter_congr
    intro x hx
    have hbx : bucketWords X S x = B (projOutside x S) := by
      apply List.filter_congr
      intro z hz
      have hzx := (agreeOutside_iff_projOutside_eq
        ((hX_len x hx).trans hS.symm) ((hX_len z hz).trans hS.symm))
      rw [Bool.eq_iff_iff, beq_iff_eq, hzx]
      exact eq_comm
    simp only [isBadBucket, g, s, hbx]
  rw [hfilter_eq, ← sum_filter_proj_eq X ps hps_nd (fun x => projOutside x S) hmem g]
  have hterm : ∀ p ∈ ps,
      2 ^ (k + 6) * (X.filter (fun x => (projOutside x S == p) && g p)).length ≤ 2 ^ s := by
    intro p _
    cases hgp : g p
    · have hempty : X.filter (fun x => (projOutside x S == p) && false) = [] :=
        list_filter_nil_of_forall_false _ _ (fun _ _ => by simp only [Bool.and_false])
      rw [hempty]
      simp only [List.length_nil, Nat.mul_zero]
      exact Nat.zero_le _
    · have hconj : X.filter (fun x => (projOutside x S == p) && true) = B p := by
        apply List.filter_congr
        intro x _
        exact Bool.and_true _
      rw [hconj]
      have hlt : 2 ^ (k + 6) * (B p).length < 2 ^ s := by
        simp only [g, decide_eq_true_eq] at hgp
        exact hgp
      exact Nat.le_of_lt hlt
  have hsum_bound : ∀ (ls : List Word) (f : Word → Nat),
      (∀ p ∈ ls, 2 ^ (k + 6) * f p ≤ 2 ^ s) →
      2 ^ (k + 6) * (ls.map f).sum ≤ ls.length * 2 ^ s := by
    intro ls f hf
    induction ls with
    | nil =>
        simp only [List.map_nil, List.sum_nil, Nat.mul_zero, List.length_nil, Nat.zero_mul, Nat.le_refl]
    | cons a ls ihl =>
        have ha := hf a List.mem_cons_self
        have hls := ihl (fun b hb => hf b (List.mem_cons_of_mem a hb))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
        omega
  have hmain := hsum_bound ps (fun p => (X.filter (fun x => (projOutside x S == p) && g p)).length) hterm
  rw [PNP.ConstructiveKarpLipton.wordsOfLen_length] at hmain
  have hpow_eq : 2 ^ m * 2 ^ s = 2 ^ n := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hpow_eq] at hmain
  have h2k : 2 ^ (k + 6) = 2 ^ k * 64 := by
    rw [Nat.pow_add]
  have hle : 2 ^ k * (64 * (ps.map (fun p =>
      (X.filter (fun x => (projOutside x S == p) && g p)).length)).sum) ≤ 2 ^ k * X.length := by
    calc
      2 ^ k * (64 * (ps.map _).sum) = 2 ^ (k + 6) * (ps.map _).sum := by rw [h2k, Nat.mul_assoc]
      _ ≤ 2 ^ n := hmain
      _ ≤ 2 ^ k * X.length := hDef
  exact Nat.le_of_mul_le_mul_left hle (Nat.pow_pos (by decide : 0 < 2))

private theorem nat_choose_zero_right : ∀ n : Nat, Nat.choose n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

private theorem nat_choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → Nat.choose n k = 0 := by
  intro n
  induction n with
  | zero => intro k h; cases k with | zero => exact absurd h (Nat.lt_irrefl 0) | succ _ => rfl
  | succ n ih =>
      intro k h; cases k with
      | zero => exact absurd h (Nat.not_lt_zero _)
      | succ k =>
          have h' := Nat.lt_of_succ_lt_succ h
          rw [Nat.choose_succ_succ n k, ih h', ih (Nat.lt_trans h' (Nat.lt_succ_self k))]

private theorem nat_choose_self : ∀ n : Nat, Nat.choose n n = 1
  | 0 => rfl
  | n + 1 => by
      rw [Nat.choose_succ_succ n n, nat_choose_self n, nat_choose_eq_zero_of_lt (Nat.lt_succ_self n)]

private theorem nat_choose_one_right : ∀ n : Nat, Nat.choose n 1 = n
  | 0 => rfl
  | n + 1 => by
      rw [Nat.choose_succ_succ n 0, nat_choose_zero_right n, nat_choose_one_right n]
      omega

private theorem nat_choose_succ_mul_succ :
    ∀ r j : Nat, Nat.choose (r + 1) (j + 1) * (j + 1) = (r + 1) * Nat.choose r j := by
  intro r
  induction r with
  | zero =>
      intro j; cases j with
      | zero => rfl
      | succ j =>
          rw [nat_choose_eq_zero_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ j)),
            nat_choose_eq_zero_of_lt (Nat.zero_lt_succ j), Nat.zero_mul, Nat.mul_zero]
  | succ r ih =>
      intro j; cases j with
      | zero => rw [Nat.mul_one, nat_choose_one_right (r + 2), nat_choose_zero_right (r + 1), Nat.mul_one]
      | succ j =>
          rw [Nat.choose_succ_succ (r + 1) (j + 1), Nat.add_mul,
            show (j + 1).succ = j + 1 + 1 from rfl, ih (j + 1),
            Nat.mul_succ (Nat.choose (r + 1) (j + 1)) (j + 1), ih j,
            Nat.choose_succ_succ r j, Nat.succ_mul (r + 1), Nat.mul_add]
          ac_rfl

private theorem nat_choose_mul_factorial_le_pow :
    ∀ j r : Nat, Nat.choose r j * Nat.factorial j ≤ r ^ j := by
  intro j
  induction j with
  | zero => intro r; rw [nat_choose_zero_right r]; exact Nat.le_refl 1
  | succ j ih =>
      intro r; cases r with
      | zero => rw [nat_choose_eq_zero_of_lt (Nat.zero_lt_succ j), Nat.zero_mul]; exact Nat.zero_le _
      | succ r =>
          rw [Nat.factorial_succ, ← Nat.mul_assoc, nat_choose_succ_mul_succ, Nat.mul_assoc, Nat.pow_succ']
          exact Nat.mul_le_mul_left (r + 1)
            (Nat.le_trans (ih r) (Nat.pow_le_pow_left (Nat.le_succ r) j))

/-- Elementary binomial prefix sum `∑_{j=0}^k C(r, j) x^j y^(r-j)` in pure `ℕ`. -/
private def binSum (x y r : Nat) : Nat → Nat
  | 0 => y ^ r
  | k + 1 => binSum x y r k + Nat.choose r (k + 1) * x ^ (k + 1) * y ^ (r - (k + 1))

private theorem binSum_succ_eq (x y r : Nat) :
    ∀ k ≤ r,
      binSum x y (r + 1) k =
        (if k = 0 then 0 else x * binSum x y r (k - 1)) + y * binSum x y r k := by
  intro k hk
  induction k with
  | zero =>
      simp only [binSum, ite_true, Nat.zero_add, Nat.pow_succ]
      rw [Nat.mul_comm]
  | succ k ih =>
      have ih' := ih (Nat.le_of_lt hk)
      have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne), Nat.succ_sub_one]
      have hstep : binSum x y (r + 1) (k + 1) =
          binSum x y (r + 1) k + Nat.choose (r + 1) (k + 1) * x ^ (k + 1) * y ^ (r - k) := by
        dsimp only [binSum]
        rw [Nat.succ_sub_succ]
      rw [hstep, ih', Nat.choose_succ_succ]
      have hrk : r - k = (r - (k + 1)) + 1 := by omega
      have hy_pow : y * y ^ (r - (k + 1)) = y ^ (r - k) := by
        rw [hrk, Nat.pow_succ, Nat.mul_comm]
      cases k with
      | zero =>
          simp only [binSum, ite_true, Nat.zero_add, nat_choose_zero_right, Nat.pow_one,
            Nat.sub_zero]
          have hy1 : y * y ^ (r - 1) = y ^ r := by
            have hr0 : r = (r - 1) + 1 := by omega
            conv_rhs => rw [hr0, Nat.pow_succ, Nat.mul_comm]
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          calc
            y * y ^ r + (x * y ^ r + Nat.choose r 1 * x * y ^ r)
              = x * y ^ r + (y * y ^ r + Nat.choose r 1 * x * (y * y ^ (r - 1))) := by
                  rw [hy1]; ac_rfl
            _ = x * y ^ r + y * (y ^ r + Nat.choose r 1 * x * y ^ (r - 1)) := by
                  rw [Nat.mul_add]; ac_rfl
      | succ k' =>
          have hne0 : k' + 1 ≠ 0 := Nat.succ_ne_zero k'
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne0), Nat.succ_sub_one]
          simp only [Nat.succ_eq_add_one]
          have hsplit_x : x * binSum x y r (k' + 1) =
              x * binSum x y r k' + Nat.choose r (k' + 1) * x ^ (k' + 1 + 1) * y ^ (r - (k' + 1)) := by
            conv_lhs => rw [binSum]
            rw [Nat.mul_add, Nat.pow_succ x (k' + 1)]
            congr 1
            rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm x (Nat.choose r (k' + 1)),
              Nat.mul_assoc (Nat.choose r (k' + 1)) x (x ^ (k' + 1)),
              Nat.mul_comm x (x ^ (k' + 1))]
          have hsplit_y : y * binSum x y r (k' + 1 + 1) =
              y * binSum x y r (k' + 1) +
              Nat.choose r (k' + 1 + 1) * x ^ (k' + 1 + 1) * y ^ (r - (k' + 1)) := by
            conv_lhs => rw [binSum]
            rw [Nat.mul_add]
            calc
              y * binSum x y r (k' + 1) +
                  y * (Nat.choose r (k' + 1 + 1) * x ^ (k' + 1 + 1) * y ^ (r - (k' + 1 + 1)))
                = y * binSum x y r (k' + 1) +
                    Nat.choose r (k' + 1 + 1) * x ^ (k' + 1 + 1) * (y * y ^ (r - (k' + 1 + 1))) := by
                    ac_rfl
              _ = y * binSum x y r (k' + 1) +
                    Nat.choose r (k' + 1 + 1) * x ^ (k' + 1 + 1) * y ^ (r - (k' + 1)) := by
                    rw [hy_pow]
          rw [hsplit_x, hsplit_y, Nat.add_mul, Nat.add_mul]
          ac_rfl

private theorem binSum_eq_pow (x y r : Nat) : binSum x y r r = (x + y) ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      have hprev := binSum_succ_eq x y r r (Nat.le_refl r)
      have hlast : binSum x y (r + 1) (r + 1) =
          binSum x y (r + 1) r + x ^ (r + 1) := by
        simp only [binSum, nat_choose_self, Nat.one_mul, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      rw [hlast, hprev, Nat.pow_succ (x + y) r, ← ih, Nat.mul_add (binSum x y r r) x y]
      cases r with
      | zero =>
          simp only [binSum, ite_true, Nat.zero_add, Nat.pow_zero, Nat.pow_one,
            Nat.one_mul, Nat.mul_one, Nat.add_zero, Nat.add_comm]
      | succ r' =>
          have hne : r' + 1 ≠ 0 := Nat.succ_ne_zero r'
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne), Nat.succ_sub_one]
          have hbin : binSum x y (r' + 1) (r' + 1) = binSum x y (r' + 1) r' + x ^ (r' + 1) := by
            simp only [binSum, nat_choose_self, Nat.one_mul, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
          calc
            x * binSum x y (r' + 1) r' + y * binSum x y (r' + 1) (r' + 1) + x ^ (r' + 1 + 1)
              = x * (binSum x y (r' + 1) r' + x ^ (r' + 1)) + y * binSum x y (r' + 1) (r' + 1) := by
                  rw [Nat.mul_add, Nat.pow_succ x (r' + 1)]; ac_rfl
            _ = (x + y) * binSum x y (r' + 1) (r' + 1) := by
                  rw [← hbin, Nat.add_mul]
            _ = binSum x y (r' + 1) (r' + 1) * x + binSum x y (r' + 1) (r' + 1) * y := by
                  rw [Nat.add_mul, Nat.mul_comm x, Nat.mul_comm y]

private theorem binSum_mono (x y r : Nat) : ∀ {a b : Nat}, a ≤ b → binSum x y r a ≤ binSum x y r b := by
  intro a b hab
  induction b with
  | zero => cases Nat.eq_zero_of_le_zero hab; exact Nat.le_refl _
  | succ b ih =>
      rcases Nat.le_or_eq_of_le_succ hab with h | rfl
      · exact Nat.le_trans (ih h) (Nat.le_add_right _ _)
      · exact Nat.le_refl _

private theorem two_pow_pred_le_factorial : ∀ j : Nat, 1 ≤ j → 2 ^ (j - 1) ≤ Nat.factorial j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact Nat.le_refl 1
  | succ k hk ih =>
      rw [Nat.succ_sub_one, Nat.factorial_succ, Nat.mul_comm (k + 1)]
      have hsub : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      conv_lhs => rw [hsub, Nat.pow_succ]
      exact Nat.mul_le_mul ih (Nat.succ_le_succ hk)

private theorem choose_mul_two_pow_le (r j : Nat) (hj : 1 ≤ j) :
    Nat.choose r j * 2 ^ (j - 1) ≤ r ^ j :=
  Nat.le_trans (Nat.mul_le_mul_left _ (two_pow_pred_le_factorial j hj))
    (nat_choose_mul_factorial_le_pow j r)

/-- Pure `ℕ` upper bound `(M + 1)^r ≤ 3 * M^r` for all `r ≤ M` (`1 ≤ M`),
avoiding `Real.exp` / logarithms in `[propext, Quot.sound]`. -/
theorem pow_succ_le_three_pow (M r : Nat) (_hM : 1 ≤ M) (hr : r ≤ M) :
    (M + 1) ^ r ≤ 3 * M ^ r := by
  cases r with
  | zero => exact Nat.succ_le_succ (Nat.zero_le 2)
  | succ r' =>
      have hinv : ∀ k, 1 ≤ k → k ≤ r' + 1 → 2 ^ k * binSum 1 M (r' + 1) k ≤ (3 * 2 ^ k - 2) * M ^ (r' + 1) := by
        intro k hk1 hkr
        induction k, hk1 using Nat.le_induction with
        | base =>
            dsimp only [binSum]
            rw [Nat.pow_one, Nat.pow_one, nat_choose_one_right, Nat.mul_one, Nat.succ_sub_one]
            have hrM : (r' + 1) * M ^ r' ≤ M ^ (r' + 1) := by
              rw [Nat.pow_succ, Nat.mul_comm (M ^ r') M]; exact Nat.mul_le_mul_right (M ^ r') hr
            clear * - hrM; omega
        | succ k hk1 ih =>
            have ih' := ih (Nat.le_of_lt hkr)
            have hchoose : Nat.choose (r' + 1) (k + 1) * 2 ^ k ≤ M ^ (k + 1) := by
              have hc := choose_mul_two_pow_le (r' + 1) (k + 1) (Nat.succ_pos k)
              rw [Nat.succ_sub_one] at hc
              exact Nat.le_trans hc (Nat.pow_le_pow_left hr (k + 1))
            have hterm : 2 ^ (k + 1) * (Nat.choose (r' + 1) (k + 1) * 1 ^ (k + 1) * M ^ (r' + 1 - (k + 1))) ≤
                2 * M ^ (r' + 1) := by
              rw [Nat.one_pow, Nat.mul_one, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc 2,
                ← Nat.mul_assoc (2 ^ k), Nat.mul_comm (2 ^ k)]
              refine Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.mul_le_mul_right _ hchoose) ?_)
              rw [← Nat.pow_add, Nat.add_sub_cancel' hkr]
            have hcoef : 2 * (3 * 2 ^ k - 2) + 2 = 3 * 2 ^ (k + 1) - 2 := by
              have h2k : 1 ≤ 2 ^ k := Nat.pow_pos (Nat.succ_pos 1)
              rw [Nat.pow_succ]; clear * - h2k; omega
            calc 2 ^ (k + 1) * binSum 1 M (r' + 1) (k + 1)
                = 2 * (2 ^ k * binSum 1 M (r' + 1) k) +
                    2 ^ (k + 1) * (Nat.choose (r' + 1) (k + 1) * 1 ^ (k + 1) * M ^ (r' + 1 - (k + 1))) := by
                    dsimp only [binSum]; rw [Nat.mul_add]; congr 1
                    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
              _ ≤ 2 * ((3 * 2 ^ k - 2) * M ^ (r' + 1)) + 2 * M ^ (r' + 1) :=
                    Nat.add_le_add (Nat.mul_le_mul_left 2 ih') hterm
              _ = (3 * 2 ^ (k + 1) - 2) * M ^ (r' + 1) := by
                    rw [← Nat.mul_assoc, ← Nat.add_mul, hcoef]
      have hfull := hinv (r' + 1) (Nat.succ_pos r') (Nat.le_refl _)
      rw [binSum_eq_pow, Nat.add_comm 1 M] at hfull
      have h3 : (3 * 2 ^ (r' + 1) - 2) * M ^ (r' + 1) ≤ 2 ^ (r' + 1) * (3 * M ^ (r' + 1)) := by
        rw [Nat.mul_left_comm (2 ^ (r' + 1)) 3, ← Nat.mul_assoc 3]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans hfull h3) (Nat.pow_pos (Nat.succ_pos 1))

/-- Iterated pure `ℕ` bound: `(M + 1)^n ≤ 2 ^ (2 * (n / M) + 2) * M^n` for every `n` and `M ≥ 1`. -/
theorem pow_succ_bound (M n : Nat) (hM : 1 ≤ M) :
    (M + 1) ^ n ≤ 2 ^ (2 * (n / M) + 2) * M ^ n := by
  let q := n / M
  let rem := n % M
  have hdiv : n = M * q + rem := (Nat.div_add_mod n M).symm
  have hrem : rem < M := Nat.mod_lt n hM
  have hMpow : (M + 1) ^ M ≤ 4 * M ^ M :=
    Nat.le_trans (pow_succ_le_three_pow M M hM (Nat.le_refl M)) (by omega)
  have hremPow : (M + 1) ^ rem ≤ 4 * M ^ rem :=
    Nat.le_trans (pow_succ_le_three_pow M rem hM (Nat.le_of_lt hrem)) (by omega)
  have hqPow : ((M + 1) ^ M) ^ q ≤ 4 ^ q * (M ^ M) ^ q := by
    calc
      ((M + 1) ^ M) ^ q ≤ (4 * M ^ M) ^ q := Nat.pow_le_pow_left hMpow q
      _ = 4 ^ q * (M ^ M) ^ q := Nat.mul_pow 4 (M ^ M) q
  have h4pow : 4 ^ (q + 1) = 2 ^ (2 * q + 2) := by
    have : 4 = 2 ^ 2 := by decide
    rw [this, ← Nat.pow_mul, Nat.mul_add]
  have hmul_swap : (4 ^ q * (M ^ M) ^ q) * (4 * M ^ rem) =
      4 ^ (q + 1) * ((M ^ M) ^ q * M ^ rem) := by
    rw [Nat.pow_succ]
    exact Nat.mul_mul_mul_comm (4 ^ q) ((M ^ M) ^ q) 4 (M ^ rem)
  calc
    (M + 1) ^ n = ((M + 1) ^ M) ^ q * (M + 1) ^ rem := by
        rw [hdiv, Nat.pow_add, Nat.pow_mul]
    _ ≤ (4 ^ q * (M ^ M) ^ q) * (4 * M ^ rem) := Nat.mul_le_mul hqPow hremPow
    _ = 4 ^ (q + 1) * ((M ^ M) ^ q * M ^ rem) := hmul_swap
    _ = 2 ^ (2 * (n / M) + 2) * M ^ n := by
        rw [h4pow, ← Nat.pow_mul, ← Nat.pow_add, ← hdiv]

/-! ### `M`-Limits and Choice-Free Mirror Set Lemma (`Korten Lemma 2`, `[propext, Quot.sound]`) -/

/-- Decidable `M`-limit predicate: at coordinate drop rate `1 / M`, at least `3/4` of
random subcubes `[x]_P` intersect `Y`. -/
def isMLimitBool (n M : Nat) (Y : List Word) (x : Word) : Bool :=
  decide (3 * M ^ n ≤
    4 * ((wordsBase M n).filter (fun f => Y.any (agreeOutside x · (maskOfSample f)))).length)

/-- `x` is an `M`-limit of `Y` (`Pr_{P ~ 1/M}[Y ∩ [x]_P ≠ ∅] ≥ 3/4`). -/
def IsMLimit (n M : Nat) (Y : List Word) (x : Word) : Prop :=
  isMLimitBool n M Y x = true

/-- Computable choice-free guiding function `g(x, P) ∈ [x]_P`, preferring `Y ∩ [x]_P` when nonempty. -/
def guideWord (Y : List Word) (x P : Word) : Word :=
  (Y.find? (agreeOutside x · P)).getD x

/-- `guideWord Y x P` always lies in the subcube `[x]_P`. -/
theorem guideWord_agreeOutside (Y : List Word) (x P : Word) :
    agreeOutside x (guideWord Y x P) P = true := by
  unfold guideWord
  cases h : Y.find? (agreeOutside x · P) with
  | none => exact agreeOutside_refl x P
  | some y =>
      have hy := List.find?_some h
      exact hy

/-- Whenever `Y` intersects `[x]_P`, `guideWord Y x P` belongs to `Y`. -/
theorem guideWord_mem_of_any {Y : List Word} {x P : Word}
    (h : Y.any (agreeOutside x · P) = true) : guideWord Y x P ∈ Y := by
  unfold guideWord
  cases hf : Y.find? (agreeOutside x · P) with
  | none =>
      obtain ⟨y, hy, hag⟩ := List.any_eq_true.mp h
      have hf' := List.find?_eq_none.mp hf y hy
      rw [hag] at hf'
      exact False.elim (hf' (Eq.refl true))
  | some y =>
      exact List.mem_of_find?_eq_some hf

/-- `guideWord Y x P` preserves word length `n`. -/
theorem guideWord_length {n : Nat} {Y : List Word} {x P : Word}
    (hY : ∀ y ∈ Y, y.length = n) (hx : x.length = n) : (guideWord Y x P).length = n := by
  unfold guideWord
  cases hf : Y.find? (agreeOutside x · P) with
  | none => exact hx
  | some y => exact hY y (List.mem_of_find?_eq_some hf)

/-- Pointwise union of two coordinate masks `P ∪ Q`. -/
def maskUnion : Word → Word → Word
  | a :: as, b :: bs => (a || b) :: maskUnion as bs
  | _, _ => []

/-- Pointwise difference of two coordinate masks `P \ Q`. -/
def maskDiff : Word → Word → Word
  | a :: as, b :: bs => (a && !b) :: maskDiff as bs
  | _, _ => []

/-- Length of pointwise mask union `maskUnion P Q` equals `P.length`. -/
theorem maskUnion_length {P Q : Word} (hP : P.length = Q.length) :
    (maskUnion P Q).length = P.length := by
  induction P generalizing Q with
  | nil => cases Q <;> rfl
  | cons a ps ih =>
      cases Q with
      | nil => cases hP
      | cons b qs =>
          simp only [maskUnion, List.length_cons, ih (Nat.succ.inj hP)]

/-- Length of pointwise mask difference `maskDiff P Q` equals `P.length`. -/
theorem maskDiff_length {P Q : Word} (hP : P.length = Q.length) :
    (maskDiff P Q).length = P.length := by
  induction P generalizing Q with
  | nil => cases Q <;> rfl
  | cons a ps ih =>
      cases Q with
      | nil => cases hP
      | cons b qs =>
          simp only [maskDiff, List.length_cons, ih (Nat.succ.inj hP)]

private theorem agreeOutside_of_bucket_agreeOn_aux :
    ∀ (P Q x y z : Word),
      x.length = P.length → y.length = P.length → z.length = P.length → P.length = Q.length →
      agreeOutside x z (maskUnion P Q) = true →
      agreeOutside x y P = true →
      agreeOn (restrictOn z (maskUnion P Q)) (restrictOn y (maskUnion P Q))
        (restrictOn (maskDiff P Q) (maskUnion P Q)) = true →
      agreeOutside y z Q = true := by
  intro P
  induction P with
  | nil =>
      intro Q x y z _ _ _ hPQ _ _ _
      cases Q with | nil => cases y <;> cases z <;> rfl | cons _ _ => cases hPQ
  | cons p ps ih =>
      intro Q x y z hx hy hz hPQ hxzS hxyP hzyR
      cases Q with
      | nil => cases hPQ
      | cons q qs =>
          cases x with
          | nil => cases hx
          | cons a xs =>
              cases y with
              | nil => cases hy
              | cons b ys =>
                  cases z with
                  | nil => cases hz
                  | cons c zs =>
                      have hx' := Nat.succ.inj hx; have hy' := Nat.succ.inj hy
                      have hz' := Nat.succ.inj hz; have hPQ' := Nat.succ.inj hPQ
                      cases p <;> cases q
                      · simp only [maskUnion, maskDiff, Bool.false_or, agreeOutside, Bool.false_and,
                          restrictOn, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hxzS hxyP hzyR ⊢
                        exact ⟨hxyP.1.symm.trans hxzS.1, ih qs xs ys zs hx' hy' hz' hPQ' hxzS.2 hxyP.2 hzyR⟩
                      · simp only [maskUnion, maskDiff, Bool.false_or, Bool.false_and, restrictOn, ↓reduceIte,
                          agreeOutside, Bool.true_or, Bool.true_and, agreeOn, Bool.not_false, Bool.and_eq_true] at hxzS hxyP hzyR ⊢
                        exact ih qs xs ys zs hx' hy' hz' hPQ' hxzS hxyP.2 hzyR
                      · simp only [maskUnion, maskDiff, Bool.true_or, Bool.true_and, Bool.not_false, restrictOn,
                          ↓reduceIte, agreeOutside, Bool.false_or, agreeOn, Bool.not_true, Bool.and_eq_true, beq_iff_eq] at hxzS hxyP hzyR ⊢
                        exact ⟨hzyR.1.symm, ih qs xs ys zs hx' hy' hz' hPQ' hxzS hxyP hzyR.2⟩
                      · simp only [maskUnion, maskDiff, Bool.true_or, Bool.true_and, Bool.not_true, Bool.and_false,
                          restrictOn, ↓reduceIte, agreeOutside, agreeOn, Bool.not_false] at hxzS hxyP hzyR ⊢
                        exact ih qs xs ys zs hx' hy' hz' hPQ' hxzS hxyP hzyR

/-- Subcube transfer lemma: if `y ∈ [x]_P` and the `P`-bucket of `x` in `X` shatters `P \ Q`, then some `x' ∈ X` lies in `[y]_Q`. -/
theorem agreeOutside_of_bucket_shatters {n : Nat} {X : List Word} {x y P Q : Word}
    (hX_len : ∀ z ∈ X, z.length = n) (hx : x.length = n) (hy : y.length = n)
    (hP : P.length = n) (hQ : Q.length = n)
    (hyP : agreeOutside x y P = true)
    (hshat : shattersBool (countTrue (maskUnion P Q))
      ((bucketWords X (maskUnion P Q) x).map (restrictOn · (maskUnion P Q)))
      (restrictOn (maskDiff P Q) (maskUnion P Q)) = true) :
    X.any (agreeOutside y · Q) = true := by
  let S := maskUnion P Q
  let R := maskDiff P Q
  have hS : S.length = n := (maskUnion_length (hP.trans hQ.symm)).trans hP
  have hyS : (restrictOn y S).length = countTrue S :=
    restrictOn_length (hy.trans hS.symm)
  have hy_mem : restrictOn y S ∈ PNP.ConstructiveKarpLipton.wordsOfLen (countTrue S) :=
    (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff (countTrue S) (restrictOn y S)).mpr hyS
  unfold shattersBool at hshat
  rw [List.all_eq_true] at hshat
  obtain ⟨zS, hzS_mem, hzS_ag⟩ := List.any_eq_true.mp (hshat (restrictOn y S) hy_mem)
  rcases List.mem_map.mp hzS_mem with ⟨z, hz_buck, rfl⟩
  rcases List.mem_filter.mp hz_buck with ⟨hzX, hxzS⟩
  have hag := agreeOutside_of_bucket_agreeOn_aux P Q x y z (hx.trans hP.symm) (hy.trans hP.symm)
    ((hX_len z hzX).trans hP.symm) (hP.trans hQ.symm) hxzS hyP hzS_ag
  exact List.any_eq_true.mpr ⟨z, hzX, hag⟩

private def pairHitSumS (M_p M_q : Nat) : (S : Word) → (Word → Bool) → Nat
  | [], A => if A [] then 1 else 0
  | false :: Ss, A =>
      ((wordsBase M_p (Ss.length + 1)).map (fun f =>
        ((wordsBase M_q (Ss.length + 1)).filter (fun g =>
          (maskUnion (maskOfSample f) (maskOfSample g) == false :: Ss) &&
          A (restrictOn (maskDiff (maskOfSample f) (maskOfSample g)) (false :: Ss)))).length)).sum
  | true :: Ss, A =>
      ((wordsBase M_p (Ss.length + 1)).map (fun f =>
        ((wordsBase M_q (Ss.length + 1)).filter (fun g =>
          (maskUnion (maskOfSample f) (maskOfSample g) == true :: Ss) &&
          A (restrictOn (maskDiff (maskOfSample f) (maskOfSample g)) (true :: Ss)))).length)).sum

private theorem pairHitSumS_eq_raw (M_p M_q : Nat) (S : Word) (A : Word → Bool) :
    ((wordsBase M_p S.length).map (fun f =>
      ((wordsBase M_q S.length).filter (fun g =>
        (maskUnion (maskOfSample f) (maskOfSample g) == S) &&
        A (restrictOn (maskDiff (maskOfSample f) (maskOfSample g)) S))).length)).sum =
      pairHitSumS M_p M_q S A := by
  cases S with
  | nil =>
      simp only [List.length_nil, wordsBase, List.map_cons, List.map_nil, List.filter_cons,
        List.filter_nil, maskOfSample, maskUnion, maskDiff, restrictOn, word_beq_self,
        Bool.true_and, List.sum_cons, List.sum_nil, Nat.add_zero, pairHitSumS]
      cases A [] <;> rfl
  | cons s Ss => cases s <;> rfl

private theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_map_const_mul {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    (l.map (fun a => c * f a)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.mul_zero]
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem wordsBase_succ (M n : Nat) :
    wordsBase M (n + 1) = (List.range M).flatMap (fun c => (wordsBase M n).map (c :: ·)) := rfl

private theorem sum_map_range_zero_succ (M a b : Nat) (hM : 1 ≤ M) (f : Nat → Nat)
    (h0 : f 0 = a) (hs : ∀ k, f (k + 1) = b) :
    ((List.range M).map f).sum = a + (M - 1) * b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  clear hM
  rw [Nat.add_sub_cancel]
  induction m with
  | zero =>
      simp only [Nat.zero_add, List.range_succ, List.range_zero, List.nil_append,
        List.map_singleton, List.sum_singleton, h0, Nat.zero_mul, Nat.add_zero]
  | succ m ih =>
      rw [show m + 1 + 1 = (m + 1) + 1 from rfl, List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, ih, hs m, Nat.succ_mul, Nat.add_assoc]

private theorem filter_wordsBase_succ_len (M n : Nat) (P : List Nat → Bool) :
    ((wordsBase M (n + 1)).filter P).length =
      ((List.range M).map (fun d => ((wordsBase M n).filter (fun g => P (d :: g))).length)).sum := by
  have hflat : ∀ (rs : List Nat) (Φ : Nat → List (List Nat)),
      (rs.flatMap Φ).length = (rs.map (fun d => (Φ d).length)).sum := by
    intro rs Φ; induction rs with
    | nil => rfl
    | cons d rs ih => simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]
  rw [wordsBase_succ, List.filter_flatMap, hflat]
  exact congrArg List.sum (List.map_congr_left fun d _ => list_filter_map_count (d :: ·) P (wordsBase M n))

private theorem sum_map_zero_const {α : Type} (xs : List α) : (xs.map (fun _ => (0 : Nat))).sum = 0 := by
  induction xs with | nil => rfl | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]

private theorem pairHitSumS_formula (M_p M_q : Nat) (hMp : 1 ≤ M_p) (hMq : 1 ≤ M_q) :
    ∀ (S : Word) (A : Word → Bool),
      pairHitSumS M_p M_q S A =
        ((M_p - 1) * (M_q - 1)) ^ (S.length - countTrue S) *
        weightedCount M_p (M_q - 1) (countTrue S) A := by
  intro S
  induction S with
  | nil =>
      intro A
      simp only [pairHitSumS, List.length_nil, countTrue, Nat.sub_zero, Nat.pow_zero, weightedCount, Nat.one_mul]
  | cons s Ss ih =>
      intro A
      have hflat : ∀ (rs : List Nat) (Φ : List Nat → Nat),
          ((rs.flatMap (fun c => (wordsBase M_p Ss.length).map (c :: ·))).map Φ).sum =
          (rs.map (fun c => ((wordsBase M_p Ss.length).map (fun f' => Φ (c :: f'))).sum)).sum := by
        intro rs Φ; induction rs with
        | nil => rfl
        | cons r rs ihr =>
            simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
              Function.comp_def, ihr, List.map_cons, List.sum_cons]
      have hfilt_zero : ∀ {P : List Nat → Bool}, (∀ g ∈ wordsBase M_q Ss.length, P g = false) →
          ((wordsBase M_q Ss.length).filter P).length = 0 := fun h => by
        rw [list_filter_nil_of_forall_false _ _ h]; rfl
      cases s with
      | false =>
          have hinner : ∀ (c : Nat) (f' : List Nat),
              ((wordsBase M_q (Ss.length + 1)).filter (fun g =>
                (maskUnion (maskOfSample (c :: f')) (maskOfSample g) == false :: Ss) &&
                A (restrictOn (maskDiff (maskOfSample (c :: f')) (maskOfSample g)) (false :: Ss)))).length =
              if c = 0 then 0 else
                (M_q - 1) * ((wordsBase M_q Ss.length).filter (fun g' =>
                  (maskUnion (maskOfSample f') (maskOfSample g') == Ss) &&
                  A (restrictOn (maskDiff (maskOfSample f') (maskOfSample g')) Ss))).length := by
            intro c f'
            rw [filter_wordsBase_succ_len]
            cases c with
            | zero =>
                simp only [↓reduceIte]
                rw [sum_map_range_zero_succ M_q 0 0 hMq _
                  (hfilt_zero fun _ _ => rfl) (fun _ => hfilt_zero fun _ _ => rfl), Nat.mul_zero]
            | succ c' =>
                let B := ((wordsBase M_q Ss.length).filter (fun g' =>
                  (maskUnion (maskOfSample f') (maskOfSample g') == Ss) &&
                  A (restrictOn (maskDiff (maskOfSample f') (maskOfSample g')) Ss))).length
                rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero c')),
                  sum_map_range_zero_succ M_q 0 B hMq _
                    (hfilt_zero fun _ _ => by simp only [maskOfSample, maskUnion, List.map_cons, decide_eq_false (Nat.succ_ne_zero c'), decide_true]; rfl)
                    (fun d' => congrArg List.length (List.filter_congr fun _ _ => by
                      simp only [maskOfSample, List.map_cons,
                        decide_eq_false (Nat.succ_ne_zero c'), decide_eq_false (Nat.succ_ne_zero d')]; rfl)),
                  Nat.zero_add]
          have houter := sum_map_range_zero_succ M_p 0 ((M_q - 1) * pairHitSumS M_p M_q Ss A) hMp
            (fun c => ((wordsBase M_p Ss.length).map (fun f' =>
              ((wordsBase M_q (Ss.length + 1)).filter (fun g =>
                (maskUnion (maskOfSample (c :: f')) (maskOfSample g) == false :: Ss) &&
                A (restrictOn (maskDiff (maskOfSample (c :: f')) (maskOfSample g)) (false :: Ss)))).length)).sum)
            (by
              rw [show _ = (wordsBase M_p Ss.length).map (fun _ => 0) from
                List.map_congr_left (fun f' _ => by rw [hinner 0 f']; rfl)]
              exact sum_map_zero_const _)
            (fun c' => by
              rw [show _ = (wordsBase M_p Ss.length).map (fun f' =>
                    (M_q - 1) * ((wordsBase M_q Ss.length).filter (fun g' =>
                      (maskUnion (maskOfSample f') (maskOfSample g') == Ss) &&
                      A (restrictOn (maskDiff (maskOfSample f') (maskOfSample g')) Ss))).length) from
                List.map_congr_left (fun f' _ => by
                  rw [hinner (c' + 1) f', ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero c'))])]
              rw [list_sum_map_const_mul, pairHitSumS_eq_raw])
          have hpow : (false :: Ss).length - countTrue (false :: Ss) = (Ss.length - countTrue Ss) + 1 := by
            have := countTrue_le_length Ss; simp only [List.length_cons, countTrue]; omega
          dsimp only [pairHitSumS]
          rw [wordsBase_succ M_p Ss.length, hflat (List.range M_p), houter, Nat.zero_add,
            ih A, hpow, Nat.pow_succ, countTrue]
          ac_rfl
      | true =>
          have hinner : ∀ (c : Nat) (f' : List Nat),
              ((wordsBase M_q (Ss.length + 1)).filter (fun g =>
                (maskUnion (maskOfSample (c :: f')) (maskOfSample g) == true :: Ss) &&
                A (restrictOn (maskDiff (maskOfSample (c :: f')) (maskOfSample g)) (true :: Ss)))).length =
              ((wordsBase M_q Ss.length).filter (fun g' =>
                (maskUnion (maskOfSample f') (maskOfSample g') == Ss) &&
                A (false :: restrictOn (maskDiff (maskOfSample f') (maskOfSample g')) Ss))).length +
              (if c = 0 then (M_q - 1) *
                ((wordsBase M_q Ss.length).filter (fun g' =>
                  (maskUnion (maskOfSample f') (maskOfSample g') == Ss) &&
                  A (true :: restrictOn (maskDiff (maskOfSample f') (maskOfSample g')) Ss))).length
              else 0) := by
            intro c f'
            rw [filter_wordsBase_succ_len]
            cases c with
            | zero =>
                simp only [↓reduceIte]
                exact sum_map_range_zero_succ M_q _ _ hMq _ rfl (fun d' =>
                  congrArg List.length (List.filter_congr fun _ _ => by
                    simp only [maskOfSample, maskUnion, maskDiff, restrictOn, List.map_cons,
                      decide_true, decide_eq_false (Nat.succ_ne_zero d')]; rfl))
            | succ c' =>
                let Bf := ((wordsBase M_q Ss.length).filter (fun g' =>
                  (maskUnion (maskOfSample f') (maskOfSample g') == Ss) &&
                  A (false :: restrictOn (maskDiff (maskOfSample f') (maskOfSample g')) Ss))).length
                rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero c')), Nat.add_zero,
                  sum_map_range_zero_succ M_q Bf 0 hMq _
                    (congrArg List.length (List.filter_congr fun g' _ => by
                      simp only [maskOfSample, List.map_cons, decide_eq_false (Nat.succ_ne_zero c'), decide_true]; rfl))
                    (fun d' => hfilt_zero fun _ _ => by
                      simp only [maskOfSample, maskUnion, List.map_cons,
                        decide_eq_false (Nat.succ_ne_zero c'), decide_eq_false (Nat.succ_ne_zero d')]; rfl),
                  Nat.mul_zero, Nat.add_zero]
          let Pf := pairHitSumS M_p M_q Ss (fun w => A (false :: w))
          let Pt := pairHitSumS M_p M_q Ss (fun w => A (true :: w))
          have houter := sum_map_range_zero_succ M_p (Pf + (M_q - 1) * Pt) Pf hMp
            (fun c => ((wordsBase M_p Ss.length).map (fun f' =>
              ((wordsBase M_q (Ss.length + 1)).filter (fun g =>
                (maskUnion (maskOfSample (c :: f')) (maskOfSample g) == true :: Ss) &&
                A (restrictOn (maskDiff (maskOfSample (c :: f')) (maskOfSample g)) (true :: Ss)))).length)).sum)
            (by
              rw [show _ = (wordsBase M_p Ss.length).map (fun f' =>
                    ((wordsBase M_q Ss.length).filter (fun g' =>
                      (maskUnion (maskOfSample f') (maskOfSample g') == Ss) &&
                      A (false :: restrictOn (maskDiff (maskOfSample f') (maskOfSample g')) Ss))).length +
                    (M_q - 1) * ((wordsBase M_q Ss.length).filter (fun g' =>
                      (maskUnion (maskOfSample f') (maskOfSample g') == Ss) &&
                      A (true :: restrictOn (maskDiff (maskOfSample f') (maskOfSample g')) Ss))).length) from
                List.map_congr_left (fun f' _ => by simpa only [↓reduceIte] using hinner 0 f')]
              rw [list_sum_map_add, list_sum_map_const_mul,
                pairHitSumS_eq_raw M_p M_q Ss (fun w => A (false :: w)),
                pairHitSumS_eq_raw M_p M_q Ss (fun w => A (true :: w))])
            (fun c' => by
              rw [show _ = (wordsBase M_p Ss.length).map (fun f' =>
                    ((wordsBase M_q Ss.length).filter (fun g' =>
                      (maskUnion (maskOfSample f') (maskOfSample g') == Ss) &&
                      A (false :: restrictOn (maskDiff (maskOfSample f') (maskOfSample g')) Ss))).length) from
                List.map_congr_left (fun f' _ => by
                  rw [hinner (c' + 1) f', ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero c')), Nat.add_zero])]
              exact pairHitSumS_eq_raw M_p M_q Ss (fun w => A (false :: w)))
          have hpow : (true :: Ss).length - countTrue (true :: Ss) = Ss.length - countTrue Ss := by
            have := countTrue_le_length Ss; simp only [List.length_cons, countTrue]; omega
          have hMp_add : Pf + (M_q - 1) * Pt + (M_p - 1) * Pf = M_p * Pf + (M_q - 1) * Pt := by
            have h1 : Pf + (M_p - 1) * Pf = M_p * Pf := by
              rw [show Pf + (M_p - 1) * Pf = (1 + (M_p - 1)) * Pf by rw [Nat.add_mul, Nat.one_mul],
                Nat.add_sub_cancel' hMp]
            rw [Nat.add_right_comm, h1]
          dsimp only [pairHitSumS]
          rw [wordsBase_succ M_p Ss.length, hflat (List.range M_p), houter, hMp_add]
          dsimp only [Pf, Pt]
          rw [ih (fun w => A (false :: w)), ih (fun w => A (true :: w)), hpow, countTrue, weightedCount, Nat.mul_add]
          rw [← Nat.mul_assoc, Nat.mul_comm M_p, Nat.mul_assoc, ← Nat.mul_assoc (M_q - 1), Nat.mul_comm (M_q - 1), Nat.mul_assoc]

private theorem sum_pair_group_S (M_p M_q n : Nat) (Φ : List Nat → List Nat → Bool) :
    ((PNP.ConstructiveKarpLipton.wordsOfLen n).map (fun S =>
      ((wordsBase M_p n).map (fun f =>
        ((wordsBase M_q n).filter (fun g =>
          (maskUnion (maskOfSample f) (maskOfSample g) == S) && Φ f g)).length)).sum)).sum =
      ((wordsBase M_p n).map (fun f =>
        ((wordsBase M_q n).filter (fun g => Φ f g)).length)).sum := by
  let ps := PNP.ConstructiveKarpLipton.wordsOfLen n
  have hps_nd : ps.Nodup := PNP.ConstructiveKarpLipton.wordsOfLen_nodup n
  have hswap : (ps.map (fun S =>
      ((wordsBase M_p n).map (fun f =>
        ((wordsBase M_q n).filter (fun g =>
          (maskUnion (maskOfSample f) (maskOfSample g) == S) && Φ f g)).length)).sum)).sum =
      ((wordsBase M_p n).map (fun f =>
        (ps.map (fun S =>
          ((wordsBase M_q n).filter (fun g =>
            (maskUnion (maskOfSample f) (maskOfSample g) == S) && Φ f g)).length)).sum)).sum := by
    clear hps_nd
    induction ps with
    | nil =>
        have h0 : ∀ xs : List (List Nat), (xs.map (fun _ => 0)).sum = 0 := by
          intro xs; induction xs with | nil => rfl | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]
        simp only [List.map_nil, List.sum_nil]
        exact (h0 (wordsBase M_p n)).symm
    | cons S ps ihp =>
        simp only [List.map_cons, List.sum_cons, ihp]
        rw [list_sum_map_add]
  rw [hswap]
  congr 1
  apply List.map_congr_left
  intro f hf
  have hf_len : f.length = n := ((mem_wordsBase_iff M_p n f).mp hf).1
  have hmem : ∀ g ∈ wordsBase M_q n, maskUnion (maskOfSample f) (maskOfSample g) ∈ ps := by
    intro g hg
    have hg_len : g.length = n := ((mem_wordsBase_iff M_q n g).mp hg).1
    rw [PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff]
    have hP : (maskOfSample f).length = n := by simp [maskOfSample, hf_len]
    have hQ : (maskOfSample g).length = n := by simp [maskOfSample, hg_len]
    exact (maskUnion_length (hP.trans hQ.symm)).trans hP
  have hproj' := sum_filter_proj_eq ((wordsBase M_q n).filter (Φ f)) ps hps_nd
    (fun g => maskUnion (maskOfSample f) (maskOfSample g))
    (fun g hg => hmem g (List.mem_filter.mp hg).1) (fun _ => true)
  have hleft : (ps.map (fun S =>
      ((wordsBase M_q n).filter (fun g =>
        (maskUnion (maskOfSample f) (maskOfSample g) == S) && Φ f g)).length)).sum =
      (ps.map (fun S =>
        (((wordsBase M_q n).filter (Φ f)).filter (fun g =>
          (maskUnion (maskOfSample f) (maskOfSample g) == S) && true)).length)).sum := by
    congr 1
    apply List.map_congr_left
    intro S _
    congr 1
    rw [List.filter_filter]
    apply List.filter_congr
    intro g _
    simp only [Bool.and_true]
  have hright : (((wordsBase M_q n).filter (Φ f)).filter (fun _ => true)).length =
      ((wordsBase M_q n).filter (Φ f)).length := by
    congr 1; apply List.filter_eq_self.mpr; intro _ _; rfl
  rw [hleft, hproj', hright]

private theorem list_length_filter_and_add_not {α : Type} (xs : List α) (P Q : α → Bool) :
    (xs.filter (fun a => P a && Q a)).length +
    (xs.filter (fun a => P a && !(Q a))).length =
    (xs.filter P).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.filter_cons]
      cases P a <;> cases Q a
      · simpa only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] using ih
      · simpa only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] using ih
      · simp only [Bool.true_and, Bool.and_false, Bool.not_false, Bool.false_eq_true,
          ↓reduceIte, List.length_cons]
        omega
      · simp only [Bool.true_and, Bool.and_true, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, List.length_cons]
        omega

private theorem list_sum_map_le_of_forall {α : Type} (c : Nat) (ls : List α) (f g : α → Nat)
    (hle : ∀ a ∈ ls, c * f a ≤ g a) :
    c * (ls.map f).sum ≤ (ls.map g).sum := by
  induction ls with
  | nil =>
      simp only [List.map_nil, List.sum_nil, Nat.mul_zero, Nat.le_refl]
  | cons a ls ih =>
      have ha := hle a List.mem_cons_self
      have hls := ih (fun b hb => hle b (List.mem_cons_of_mem a hb))
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      omega

attribute [local irreducible] pairHitSumS

private theorem mirror_bucket_shatter_bound (n k M_q : Nat) (hk : 1 ≤ k) (hMq : 2 ≤ M_q)
    (X : List Word) (hX_len : ∀ x ∈ X, x.length = n) (hX_nd : X.Nodup)
    (_hDef : 2 ^ n ≤ 2 ^ k * X.length) (x : Word) (hx : x ∈ X) :
    let M_r := 128 * (k + 6)
    let M_p := M_r * M_q
    32 * ((wordsBase M_p n).map (fun f =>
      ((wordsBase M_q n).filter (fun g =>
        let S := maskUnion (maskOfSample f) (maskOfSample g)
        let R := maskDiff (maskOfSample f) (maskOfSample g)
        !(isBadBucket k X S x) &&
        !(shattersBool (countTrue S) ((bucketWords X S x).map (restrictOn · S))
          (restrictOn R S)))).length)).sum ≤
      M_p ^ n * M_q ^ n := by
  intro M_r M_p
  have hMp1 : 1 ≤ M_p := Nat.mul_pos (by omega) (by omega)
  have hMq1 : 1 ≤ M_q := by omega
  let Ψ : List Nat → List Nat → Bool := fun f g =>
    let S := maskUnion (maskOfSample f) (maskOfSample g)
    let R := maskDiff (maskOfSample f) (maskOfSample g)
    !(isBadBucket k X S x) &&
    !(shattersBool (countTrue S) ((bucketWords X S x).map (restrictOn · S)) (restrictOn R S))
  change 32 * ((wordsBase M_p n).map (fun f => ((wordsBase M_q n).filter (Ψ f)).length)).sum ≤ _
  rw [← sum_pair_group_S M_p M_q n Ψ]
  have htotal : ((PNP.ConstructiveKarpLipton.wordsOfLen n).map (fun S =>
      pairHitSumS M_p M_q S (fun _ => true))).sum = M_p ^ n * M_q ^ n := by
    have hmap : (PNP.ConstructiveKarpLipton.wordsOfLen n).map (fun S => pairHitSumS M_p M_q S (fun _ => true)) =
        (PNP.ConstructiveKarpLipton.wordsOfLen n).map (fun S =>
          ((wordsBase M_p n).map (fun f =>
            ((wordsBase M_q n).filter (fun g => (maskUnion (maskOfSample f) (maskOfSample g) == S) && true)).length)).sum) :=
      List.map_congr_left fun S hS => by
        have hSn : S.length = n := (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n S).mp hS
        have hraw := pairHitSumS_eq_raw M_p M_q S (fun _ => true); rw [hSn] at hraw; exact hraw.symm
    rw [hmap, sum_pair_group_S]
    have hconst : ∀ (xs : List (List Nat)), (xs.map (fun _ => M_q ^ n)).sum = xs.length * M_q ^ n := by
      intro xs; induction xs with
      | nil => exact (Nat.zero_mul _).symm
      | cons _ xs ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
    have hfilt : (wordsBase M_q n).filter (fun _ => true) = wordsBase M_q n := List.filter_eq_self.mpr fun _ _ => rfl
    rw [List.map_congr_left (fun _ _ => by rw [hfilt, wordsBase_length]), hconst, wordsBase_length]
  have hperS : ∀ S ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
      32 * ((wordsBase M_p n).map (fun f =>
        ((wordsBase M_q n).filter (fun g => (maskUnion (maskOfSample f) (maskOfSample g) == S) && Ψ f g)).length)).sum ≤
        pairHitSumS M_p M_q S (fun _ => true) := by
    intro S hS
    have hSn : S.length = n := (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n S).mp hS
    cases hbad : isBadBucket k X S x
    · let s := countTrue S
      let X' := (bucketWords X S x).map (restrictOn · S)
      have hX'_len : ∀ w ∈ X', w.length = s := fun w hw => by
        rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩
        exact restrictOn_length ((hX_len z (List.mem_filter.mp hz).1).trans hSn.symm)
      have hX'_nd : X'.Nodup :=
        List.Nodup.map_on (fun z₁ hz₁ z₂ hz₂ heq => by
          have hz₁X := (List.mem_filter.mp hz₁).1; have hz₂X := (List.mem_filter.mp hz₂).1
          have hp₁ := ((agreeOutside_iff_projOutside_eq ((hX_len x hx).trans hSn.symm) ((hX_len z₁ hz₁X).trans hSn.symm)).mp (List.mem_filter.mp hz₁).2).symm
          have hp₂ := ((agreeOutside_iff_projOutside_eq ((hX_len x hx).trans hSn.symm) ((hX_len z₂ hz₂X).trans hSn.symm)).mp (List.mem_filter.mp hz₂).2).symm
          exact restrictOn_inj_of_projOutside_eq ((hX_len z₁ hz₁X).trans hSn.symm) ((hX_len z₂ hz₂X).trans hSn.symm) (hp₁.trans hp₂.symm) heq)
          (hX_nd.filter _)
      have hDef' : 2 ^ s ≤ 2 ^ (k + 6) * X'.length := by
        simp only [X', List.length_map]
        simp only [isBadBucket, decide_eq_false_iff_not, Nat.not_lt] at hbad; exact hbad
      have hshat := shattering_lemma s (k + 6) 32 (by omega) (by decide : 1 ≤ 32) X' hX'_len hX'_nd hDef'
      have hMreq : 4 * (k + 6) * 32 = M_r := by omega
      rw [hMreq] at hshat
      let A := shattersBool s X'
      have hA_dc : IsDownwardClosed s A := fun _ _ _ _ hsub hQ => shattersBool_downward_closed hsub hQ
      have hpart_Mr : weightedCount (M_r - 1) 1 s A +
          ((wordsBase M_r s).filter (fun f => !(A (maskOfSample f)))).length = M_r ^ s := by
        have hp := list_length_filter_add_not (wordsBase M_r s) (fun f => A (maskOfSample f))
        rw [wordsBase_length, ← weightedCount_eq_wordsBase_count M_r s (by omega)] at hp; exact hp
      have hgood_Mr : 31 * M_r ^ s ≤ 32 * weightedCount (M_r - 1) 1 s A := by
        dsimp only [A] at hpart_Mr ⊢; clear * - hshat hpart_Mr; omega
      have hcmp : (M_r - 1) * (M_q - 1) ≤ M_p * 1 := by
        rw [Nat.mul_one]; exact Nat.mul_le_mul (Nat.sub_le M_r 1) (Nat.sub_le M_q 1)
      have hcoup := weightedCount_coupling (M_r - 1) 1 M_p (M_q - 1) s A hA_dc hcmp
      rw [show (M_r - 1) + 1 = M_r by clear * -; omega] at hcoup
      have hgood_w : 31 * (M_p + (M_q - 1)) ^ s ≤ 32 * weightedCount M_p (M_q - 1) s A := by
        have h2 : M_r ^ s * (31 * (M_p + (M_q - 1)) ^ s) ≤ M_r ^ s * (32 * weightedCount M_p (M_q - 1) s A) := by
          calc M_r ^ s * (31 * (M_p + (M_q - 1)) ^ s)
              = (31 * M_r ^ s) * (M_p + (M_q - 1)) ^ s := by ac_rfl
            _ ≤ (32 * weightedCount (M_r - 1) 1 s A) * (M_p + (M_q - 1)) ^ s := Nat.mul_le_mul_right _ hgood_Mr
            _ = 32 * ((M_p + (M_q - 1)) ^ s * weightedCount (M_r - 1) 1 s A) := by ac_rfl
            _ ≤ 32 * (M_r ^ s * weightedCount M_p (M_q - 1) s A) := Nat.mul_le_mul_left 32 hcoup
            _ = M_r ^ s * (32 * weightedCount M_p (M_q - 1) s A) := by ac_rfl
        exact Nat.le_of_mul_le_mul_left h2 (Nat.pow_pos (by clear * -; omega : 0 < M_r))
      let badS := ((wordsBase M_p n).map (fun f =>
          ((wordsBase M_q n).filter (fun g =>
            (maskUnion (maskOfSample f) (maskOfSample g) == S) &&
            !(A (restrictOn (maskDiff (maskOfSample f) (maskOfSample g)) S)))).length)).sum
      have hbad_eq : ((wordsBase M_p n).map (fun f =>
          ((wordsBase M_q n).filter (fun g => (maskUnion (maskOfSample f) (maskOfSample g) == S) && Ψ f g)).length)).sum = badS :=
        congrArg List.sum (List.map_congr_left fun f _ => congrArg List.length (List.filter_congr fun g _ => by
          cases hU : (maskUnion (maskOfSample f) (maskOfSample g) == S)
          · rfl
          · have hUeq : maskUnion (maskOfSample f) (maskOfSample g) = S := beq_iff_eq.mp hU
            simp only [Ψ, hUeq, hbad, Bool.not_false, Bool.true_and, A, X', s]))
      have hpart_S : pairHitSumS M_p M_q S A + badS = pairHitSumS M_p M_q S (fun _ => true) := by
        dsimp only [badS]
        rw [← hSn, ← pairHitSumS_eq_raw M_p M_q S A, ← pairHitSumS_eq_raw M_p M_q S (fun _ => true), ← list_sum_map_add]
        exact congrArg List.sum (List.map_congr_left fun f _ => by
          simpa only [Bool.and_true] using list_length_filter_and_add_not (wordsBase M_q S.length)
            (fun g => maskUnion (maskOfSample f) (maskOfSample g) == S)
            (fun g => A (restrictOn (maskDiff (maskOfSample f) (maskOfSample g)) S)))
      let C := ((M_p - 1) * (M_q - 1)) ^ (S.length - s)
      have hfA : pairHitSumS M_p M_q S A = C * weightedCount M_p (M_q - 1) s A := pairHitSumS_formula M_p M_q hMp1 hMq1 S A
      have hfT : pairHitSumS M_p M_q S (fun _ => true) = C * (M_p + (M_q - 1)) ^ s := by
        rw [pairHitSumS_formula M_p M_q hMp1 hMq1 S (fun _ => true), weightedCount_all_true]
      have h31 : 31 * pairHitSumS M_p M_q S (fun _ => true) ≤ 32 * pairHitSumS M_p M_q S A := by
        rw [hfT, hfA]
        calc 31 * (C * (M_p + (M_q - 1)) ^ s) = C * (31 * (M_p + (M_q - 1)) ^ s) := by ac_rfl
          _ ≤ C * (32 * weightedCount M_p (M_q - 1) s A) := Nat.mul_le_mul_left C hgood_w
          _ = 32 * (C * weightedCount M_p (M_q - 1) s A) := by ac_rfl
      rw [hbad_eq]; clear * - hpart_S h31; omega
    · have hempty : ((wordsBase M_p n).map (fun f =>
          ((wordsBase M_q n).filter (fun g => (maskUnion (maskOfSample f) (maskOfSample g) == S) && Ψ f g)).length)).sum = 0 := by
        rw [show _ = (wordsBase M_p n).map (fun _ => 0) from List.map_congr_left (fun f _ => by
          rw [list_filter_nil_of_forall_false _ _ fun g _ => by
            cases hU : (maskUnion (maskOfSample f) (maskOfSample g) == S)
            · rfl
            · have hUeq : maskUnion (maskOfSample f) (maskOfSample g) = S := beq_iff_eq.mp hU
              simp only [Ψ, hUeq, hbad, Bool.not_true, Bool.false_and, Bool.and_false]]; rfl)]
        exact sum_map_zero_const _
      rw [hempty, Nat.mul_zero]; exact Nat.zero_le _
  rw [← htotal]
  exact list_sum_map_le_of_forall 32 (PNP.ConstructiveKarpLipton.wordsOfLen n) _ _ hperS

private theorem list_filter_length_le_add {α : Type} (l : List α) (Φ B₁ B₂ : α → Bool)
    (h : ∀ a ∈ l, Φ a = true → B₁ a = true ∨ B₂ a = true) :
    (l.filter Φ).length ≤ (l.filter B₁).length + (l.filter B₂).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha := h a List.mem_cons_self
      have ihl := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
      simp only [List.filter_cons]
      cases hΦ : Φ a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases B₁ a <;> cases B₂ a <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
      · rcases ha hΦ with h1 | h2
        · simp only [↓reduceIte, h1, List.length_cons]
          cases B₂ a <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
        · simp only [↓reduceIte, h2, List.length_cons]
          cases B₁ a <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

private theorem list_sum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha := h a List.mem_cons_self
      have ihl := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem list_sum_map_le_const {α : Type} (c B : Nat) (l : List α) (f : α → Nat)
    (h : ∀ a ∈ l, c * f a ≤ B) : c * (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha := h a List.mem_cons_self
      have ihl := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
      omega

private theorem list_sum_map_ge_const {α : Type} (c B : Nat) (l : List α) (f : α → Nat)
    (h : ∀ a ∈ l, B ≤ c * f a) : l.length * B ≤ c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha := h a List.mem_cons_self
      have ihl := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
      omega

private theorem sum_filter_swap {α β : Type} (xs : List α) (ys : List β) (P : α → β → Bool) :
    (xs.map (fun x => (ys.filter (P x)).length)).sum =
      (ys.map (fun y => (xs.filter (fun x => P x y)).length)).sum := by
  induction xs with
  | nil => exact (sum_map_zero_const ys).symm
  | cons x xs ih =>
      have hsplit : (ys.map (fun y => ((x :: xs).filter (fun z => P z y)).length)) =
          ys.map (fun y => (if P x y then 1 else 0) + (xs.filter (fun z => P z y)).length) :=
        List.map_congr_left fun y _ => by
          simp only [List.filter_cons]
          cases P x y
          · exact (Nat.zero_add _).symm
          · exact Nat.add_comm _ 1
      have hfilt : (ys.map (fun y => if P x y then 1 else 0)).sum = (ys.filter (P x)).length := by
        clear ih hsplit
        induction ys with
        | nil => rfl
        | cons y ys ihy =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            cases P x y
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ihy]
            · simp only [↓reduceIte, List.length_cons, ihy, Nat.add_comm]
      rw [List.map_cons, List.sum_cons, ih, hsplit, list_sum_map_add, hfilt]

private theorem sum_map_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil =>
      have h0 : ∀ zs : List β, (zs.map (fun _ => 0)).sum = 0 := by
        intro zs; induction zs with | nil => rfl | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]
      simp only [List.map_nil, List.sum_nil]
      exact (h0 ys).symm
  | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, ih]
      have hmap : ys.map (fun y => ((x :: xs).map (fun z => f z y)).sum) =
          ys.map (fun y => f x y + (xs.map (fun z => f z y)).sum) := by
        apply List.map_congr_left; intro y _; rfl
      rw [hmap, list_sum_map_add]

private theorem one_le_filter_length_of_any {α : Type} (xs : List α) (p : α → Bool)
    (h : xs.any p = true) : 1 ≤ (xs.filter p).length := by
  obtain ⟨a, ha, hpa⟩ := List.any_eq_true.mp h
  have hmem : a ∈ xs.filter p := List.mem_filter.mpr ⟨ha, hpa⟩
  rcases hfilt : xs.filter p with _ | _
  · rw [hfilt] at hmem; cases hmem
  · rw [List.length_cons]; exact Nat.succ_pos _

/-- **Mirror Set Lemma (`Korten Lemma 2`, `[propext, Quot.sound]`):**
if `X ⊆ {0,1}^n` satisfies `2^n ≤ 2^k * |X|` (`k ≥ 1`) and every `x ∈ X` is an `M_p`-limit of `Y`,
where `M_p = 128 * (k + 6) * M_q` and `M_q ≥ 2`, then there exists `Y' ⊆ Y` (`Y'.Nodup`) such that:
1. `2 ^ n ≤ 2 ^ (k + 2 * (n / M_p) + 3) * Y'.length`, and
2. every `y ∈ Y'` is an `M_q`-limit of `X`. -/
theorem mirror_set_lemma (n k M_q : Nat) (hk : 1 ≤ k) (hMq : 2 ≤ M_q)
    (X Y : List Word)
    (hX_len : ∀ x ∈ X, x.length = n) (hX_nd : X.Nodup)
    (hY_len : ∀ y ∈ Y, y.length = n) (hY_nd : Y.Nodup)
    (hDef : 2 ^ n ≤ 2 ^ k * X.length)
    (hLim : ∀ x ∈ X, IsMLimit n (128 * (k + 6) * M_q) Y x) :
    ∃ Y' : List Word,
      (∀ y ∈ Y', y ∈ Y) ∧ Y'.Nodup ∧
      2 ^ n ≤ 2 ^ (k + 2 * (n / (128 * (k + 6) * M_q)) + 3) * Y'.length ∧
      (∀ y ∈ Y', IsMLimit n M_q X y) := by
  let M_r := 128 * (k + 6)
  let M_p := M_r * M_q
  have hMp1 : 1 ≤ M_p := Nat.mul_pos (by omega) (by omega)
  let Y' := Y.filter (isMLimitBool n M_q X)
  refine ⟨Y', fun _ hy => (List.mem_filter.mp hy).1, hY_nd.filter _, ?_,
    fun y hy => (List.mem_filter.mp hy).2⟩
  let hitY : Word → List Nat → Bool := fun x f => Y.any (agreeOutside x · (maskOfSample f))
  let goodQ : Word → List Nat → List Nat → Bool :=
    fun x f g => X.any (agreeOutside (guideWord Y x (maskOfSample f)) · (maskOfSample g))
  let badTriples := (X.map (fun x => ((wordsBase M_p n).map (fun f =>
    ((wordsBase M_q n).filter (fun g => !(goodQ x f g))).length)).sum)).sum
  let termBucket := (X.map (fun x => ((wordsBase M_p n).map (fun f =>
    ((wordsBase M_q n).filter (fun g =>
      isBadBucket k X (maskUnion (maskOfSample f) (maskOfSample g)) x)).length)).sum)).sum
  let termShatter := (X.map (fun x => ((wordsBase M_p n).map (fun f =>
    ((wordsBase M_q n).filter (fun g =>
      let S := maskUnion (maskOfSample f) (maskOfSample g)
      let R := maskDiff (maskOfSample f) (maskOfSample g)
      !(isBadBucket k X S x) &&
      !(shattersBool (countTrue S) ((bucketWords X S x).map (restrictOn · S))
        (restrictOn R S)))).length)).sum)).sum
  have hbad_split : badTriples ≤ termBucket + termShatter := by
    dsimp only [badTriples, termBucket, termShatter]
    rw [← list_sum_map_add]
    apply list_sum_map_le X
    intro x hx
    rw [← list_sum_map_add]
    apply list_sum_map_le (wordsBase M_p n)
    intro f hf
    apply list_filter_length_le_add
    intro g hg hbadg
    have hf_len : (maskOfSample f).length = n := by
      simp only [maskOfSample, List.length_map, ((mem_wordsBase_iff M_p n f).mp hf).1]
    have hg_len : (maskOfSample g).length = n := by
      simp only [maskOfSample, List.length_map, ((mem_wordsBase_iff M_q n g).mp hg).1]
    let P := maskOfSample f
    let Q := maskOfSample g
    let S := maskUnion P Q
    let R := maskDiff P Q
    cases hbb : isBadBucket k X S x
    · right
      cases hval : shattersBool (countTrue S) ((bucketWords X S x).map (restrictOn · S))
          (restrictOn R S) with
      | false =>
          simp only [Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨trivial, trivial⟩
      | true =>
          exfalso
          have hok := agreeOutside_of_bucket_shatters hX_len (hX_len x hx)
            (guideWord_length hY_len (hX_len x hx)) hf_len hg_len
            (guideWord_agreeOutside Y x P) hval
          simp only [goodQ, Bool.not_eq_true'] at hbadg
          rw [hok] at hbadg
          cases hbadg
    · left; rfl
  have hbucket_bound : 64 * termBucket ≤ X.length * (M_p ^ n * M_q ^ n) := by
    let Φ : Word → List Nat → List Nat → Bool := fun x f g =>
      isBadBucket k X (maskUnion (maskOfSample f) (maskOfSample g)) x
    have hswap1 : termBucket = ((wordsBase M_p n).map (fun f =>
        ((wordsBase M_q n).map (fun g => (X.filter (fun x => Φ x f g)).length)).sum)).sum := by
      dsimp only [termBucket]
      rw [sum_map_swap X (wordsBase M_p n)]
      congr 1; apply List.map_congr_left; intro f _
      exact sum_filter_swap X (wordsBase M_q n) (fun x g => Φ x f g)
    rw [hswap1]
    have h1 : ∀ f ∈ wordsBase M_p n,
        64 * ((wordsBase M_q n).map (fun g => (X.filter (fun x => Φ x f g)).length)).sum ≤
          M_q ^ n * X.length := by
      intro f hf
      have hf_len : (maskOfSample f).length = n := by
        simp only [maskOfSample, List.length_map, ((mem_wordsBase_iff M_p n f).mp hf).1]
      have hq := list_sum_map_le_const 64 X.length (wordsBase M_q n)
        (fun g => (X.filter (fun x => Φ x f g)).length) (fun g hg => by
          have hg_len : (maskOfSample g).length = n := by
            simp only [maskOfSample, List.length_map, ((mem_wordsBase_iff M_q n g).mp hg).1]
          have hS_len : (maskUnion (maskOfSample f) (maskOfSample g)).length = n :=
            (maskUnion_length (hf_len.trans hg_len.symm)).trans hf_len
          exact bucket_deficit_lemma n k X hX_len hDef _ hS_len)
      rw [wordsBase_length] at hq
      exact hq
    have h2 := list_sum_map_le_const 64 (M_q ^ n * X.length) (wordsBase M_p n)
      (fun f => ((wordsBase M_q n).map (fun g => (X.filter (fun x => Φ x f g)).length)).sum) h1
    rw [wordsBase_length] at h2
    calc
      64 * ((wordsBase M_p n).map _).sum ≤ M_p ^ n * (M_q ^ n * X.length) := h2
      _ = X.length * (M_p ^ n * M_q ^ n) := by ac_rfl
  have hshatter_bound : 32 * termShatter ≤ X.length * (M_p ^ n * M_q ^ n) := by
    dsimp only [termShatter]
    exact list_sum_map_le_const 32 (M_p ^ n * M_q ^ n) X _ (fun x hx =>
      mirror_bucket_shatter_bound n k M_q hk hMq X hX_len hX_nd hDef x hx)
  have hbadTriples : 64 * badTriples ≤ 3 * (X.length * M_p ^ n * M_q ^ n) := by
    have h1 := Nat.mul_le_mul_left 64 hbad_split
    rw [Nat.mul_add] at h1
    have h2 : 64 * termShatter = 2 * (32 * termShatter) := Nat.mul_assoc 2 32 _
    have h3 := Nat.le_trans h1 (h2 ▸ Nat.add_le_add hbucket_bound (Nat.mul_le_mul_left 2 hshatter_bound))
    rw [Nat.mul_assoc X.length]
    clear * - h3; omega
  let isLimY : Word → List Nat → Bool := fun x f =>
    isMLimitBool n M_q X (guideWord Y x (maskOfSample f))
  let hitCount := (X.map (fun x => ((wordsBase M_p n).filter (hitY x)).length)).sum
  let inY' := (X.map (fun x => ((wordsBase M_p n).filter (fun f => hitY x f && isLimY x f)).length)).sum
  let notInY' := (X.map (fun x => ((wordsBase M_p n).filter (fun f => hitY x f && !(isLimY x f))).length)).sum
  have hhit_split : inY' + notInY' = hitCount := by
    dsimp only [inY', notInY', hitCount]
    rw [← list_sum_map_add]
    congr 1; apply List.map_congr_left; intro x _
    exact list_length_filter_and_add_not (wordsBase M_p n) (hitY x) (isLimY x)
  have hhit_ge : 3 * (X.length * M_p ^ n) ≤ 4 * hitCount := by
    rw [Nat.mul_left_comm]
    exact list_sum_map_ge_const 4 (3 * M_p ^ n) X (fun x => ((wordsBase M_p n).filter (hitY x)).length)
      (fun x hx => by have hL := hLim x hx; simp only [IsMLimit, isMLimitBool, decide_eq_true_eq] at hL; exact hL)
  have hfilt_le_sum : ∀ {α : Type} (c : Nat) (l : List α) (p : α → Bool) (g : α → Nat),
      (∀ a ∈ l, p a = true → c ≤ g a) → (l.filter p).length * c ≤ (l.map g).sum := by
    intro α c l p g hle
    induction l with
    | nil => simp only [List.filter_nil, List.length_nil, Nat.zero_mul, List.map_nil, List.sum_nil, Nat.le_refl]
    | cons a l ihl =>
        have ihl' := ihl (fun b hb hp => hle b (List.mem_cons_of_mem a hb) hp)
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases hp : p a
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_trans ihl' (Nat.le_add_left _ _)
        · simp only [↓reduceIte, List.length_cons, Nat.succ_mul]
          rw [Nat.add_comm]; exact Nat.add_le_add (hle a List.mem_cons_self hp) ihl'
  have hnotInY'_bad : notInY' * M_q ^ n ≤ 4 * badTriples := by
    dsimp only [notInY', badTriples]
    rw [Nat.mul_comm _ (M_q ^ n), ← list_sum_map_const_mul, ← list_sum_map_const_mul]
    apply list_sum_map_le X; intro x _
    rw [Nat.mul_comm (M_q ^ n), ← list_sum_map_const_mul]
    refine hfilt_le_sum (M_q ^ n) (wordsBase M_p n) _ _ (fun f _ hcond => ?_)
    have hnotLim : isLimY x f = false := by
      have hn := (Bool.and_eq_true_iff.mp hcond).2; simp only [Bool.not_eq_true'] at hn; exact hn
    simp only [isLimY, isMLimitBool, decide_eq_false_iff_not, Nat.not_le] at hnotLim
    have hpart_g := list_length_filter_add_not (wordsBase M_q n) (goodQ x f)
    rw [wordsBase_length] at hpart_g; dsimp only [goodQ] at hpart_g ⊢
    clear * - hnotLim hpart_g; omega
  have hnotInY'_bound : 16 * notInY' ≤ 3 * (X.length * M_p ^ n) := by
    have hmul : (16 * notInY') * M_q ^ n ≤ (3 * (X.length * M_p ^ n)) * M_q ^ n := by
      calc (16 * notInY') * M_q ^ n = 16 * (notInY' * M_q ^ n) := Nat.mul_assoc _ _ _
        _ ≤ 16 * (4 * badTriples) := Nat.mul_le_mul_left 16 hnotInY'_bad
        _ = 64 * badTriples := (Nat.mul_assoc 16 4 _).symm
        _ ≤ 3 * (X.length * M_p ^ n * M_q ^ n) := hbadTriples
        _ = (3 * (X.length * M_p ^ n)) * M_q ^ n := (Nat.mul_assoc 3 _ _).symm
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hMq))
  have hinY'_ge : X.length * M_p ^ n ≤ 2 * inY' := by
    clear * - hhit_split hhit_ge hnotInY'_bound; omega
  have hinY'_le : inY' ≤ Y'.length * (M_p + 1) ^ n := by
    let ψ : Word → List Nat → Word → Bool := fun x f y => agreeOutside y x (maskOfSample f)
    have hstep1 : inY' ≤ (X.map (fun x => ((wordsBase M_p n).map (fun f =>
        (Y'.filter (fun y => ψ x f y)).length)).sum)).sum := by
      apply list_sum_map_le X; intro x _
      have h1 := hfilt_le_sum 1 (wordsBase M_p n) (fun f => hitY x f && isLimY x f)
        (fun f => (Y'.filter (fun y => ψ x f y)).length) (fun f _ hcond => by
          rcases Bool.and_eq_true_iff.mp hcond with ⟨hhit, hlim⟩
          let y0 := guideWord Y x (maskOfSample f)
          have hy0_ag : ψ x f y0 = true := by
            dsimp only [ψ]; rw [agreeOutside_symm]; exact guideWord_agreeOutside Y x (maskOfSample f)
          exact one_le_filter_length_of_any Y' (fun y => ψ x f y)
            (List.any_eq_true.mpr ⟨y0, List.mem_filter.mpr ⟨guideWord_mem_of_any hhit, hlim⟩, hy0_ag⟩))
      rwa [Nat.mul_one] at h1
    have hswap_xyf : (X.map (fun x => ((wordsBase M_p n).map (fun f =>
        (Y'.filter (fun y => ψ x f y)).length)).sum)).sum =
        (Y'.map (fun y => ((wordsBase M_p n).map (fun f =>
          (X.filter (fun x => ψ x f y)).length)).sum)).sum := by
      rw [sum_map_swap X (wordsBase M_p n)]
      trans ((wordsBase M_p n).map (fun f => (Y'.map (fun y => (X.filter (fun x => ψ x f y)).length)).sum)).sum
      · congr 1; apply List.map_congr_left; intro f _; exact sum_filter_swap X Y' (fun x y => ψ x f y)
      · exact sum_map_swap (wordsBase M_p n) Y' (fun f y => (X.filter (fun x => ψ x f y)).length)
    rw [hswap_xyf] at hstep1
    have hper_y : ∀ y ∈ Y',
        ((wordsBase M_p n).map (fun f => (X.filter (fun x => ψ x f y)).length)).sum ≤ (M_p + 1) ^ n := by
      intro y hy
      have hy_len : y.length = n := hY_len y (List.mem_filter.mp hy).1
      rw [← sum_wordsBase_two_pow_countTrue M_p n hMp1]
      apply list_sum_map_le (wordsBase M_p n); intro f hf
      have hfP : (maskOfSample f).length = n := by
        simp only [maskOfSample, List.length_map, ((mem_wordsBase_iff M_p n f).mp hf).1]
      have hcnt : (X.filter (fun x => ψ x f y)).length ≤
          ((PNP.ConstructiveKarpLipton.wordsOfLen n).filter (agreeOutside y · (maskOfSample f))).length := by
        apply PNP.AC0ParityLowerBound.list_length_le_of_inj_mem id (hX_nd.filter _)
        · intro x hx; rcases List.mem_filter.mp hx with ⟨hxX, hxag⟩
          exact List.mem_filter.mpr ⟨(PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mpr (hX_len x hxX), hxag⟩
        · exact fun _ _ _ _ h => h
      have hcnt2 := wordsOfLen_count_agreeOutside (hy_len.trans hfP.symm)
      rw [hfP] at hcnt2; exact hcnt2 ▸ hcnt
    have hsumY := list_sum_map_le_const 1 ((M_p + 1) ^ n) Y'
      (fun y => ((wordsBase M_p n).map (fun f => (X.filter (fun x => ψ x f y)).length)).sum)
      (fun y hy => (Nat.one_mul _).symm ▸ hper_y y hy)
    rw [Nat.one_mul] at hsumY
    exact Nat.le_trans hstep1 hsumY
  have hpow_succ := pow_succ_bound M_p n hMp1
  have hchain : 2 ^ n * M_p ^ n ≤ (2 ^ (k + 2 * (n / M_p) + 3) * Y'.length) * M_p ^ n := by
    calc 2 ^ n * M_p ^ n ≤ (2 ^ k * X.length) * M_p ^ n := Nat.mul_le_mul_right _ hDef
      _ = 2 ^ k * (X.length * M_p ^ n) := Nat.mul_assoc _ _ _
      _ ≤ 2 ^ k * (2 * inY') := Nat.mul_le_mul_left _ hinY'_ge
      _ = 2 ^ (k + 1) * inY' := by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 inY', ← Nat.mul_assoc]
      _ ≤ 2 ^ (k + 1) * (Y'.length * (M_p + 1) ^ n) := Nat.mul_le_mul_left _ hinY'_le
      _ ≤ 2 ^ (k + 1) * (Y'.length * (2 ^ (2 * (n / M_p) + 2) * M_p ^ n)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_succ)
      _ = (2 ^ (k + 2 * (n / M_p) + 3) * Y'.length) * M_p ^ n := by
          have hadd : k + 2 * (n / M_p) + 3 = (k + 1) + (2 * (n / M_p) + 2) := by clear * -; omega
          rw [hadd, Nat.pow_add 2 (k + 1), Nat.mul_left_comm Y'.length, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right hchain (Nat.pow_pos hMp1)

/-! ### Pure `AC^0` (`IsPureAC0`) Semantics & Top-Down Depth-2 / Depth-`d` Parity Lower Bounds (`ECCC TR26-221`) -/

/-- Pure `AC^0` gate predicate: excludes `.mod3` modular gates from the `AC0Circuit` basis. -/
def AC0GateOp.isPure : PNP.AC0ParityLowerBound.AC0GateOp → Bool
  | .mod3 _ => false
  | _ => true

/-- A circuit in `AC0ParityLowerBound.AC0Circuit` is pure `AC^0` iff every gate uses only
`const`, `input`, `neg`, unbounded fan-in `andGate`, or unbounded fan-in `orGate`. -/
def IsPureAC0 (C : PNP.AC0ParityLowerBound.AC0Circuit) : Prop :=
  ∀ g ∈ C.gates, AC0GateOp.isPure g = true

/-- Wire evaluation at gate index `idx` inside `AC0Circuit`. -/
def evalAtIdx (C : PNP.AC0ParityLowerBound.AC0Circuit) (x : Word) (idx : Nat) : Bool :=
  (PNP.AC0ParityLowerBound.ac0EvalGates x C.gates []).getD idx false

/-- Gate depth at gate index `idx` inside `AC0Circuit`. -/
def gateDepthAt (C : PNP.AC0ParityLowerBound.AC0Circuit) (idx : Nat) : Nat :=
  (PNP.AC0ParityLowerBound.ac0Depths C.gates).getD idx 0

private theorem lookup_eq_getD (xs : List Bool) (i : Nat) :
    PNP.OracleCircuit.lookup xs i = xs.getD i false := by
  simp [PNP.OracleCircuit.lookup, List.getD_eq_getElem?_getD]

/-- `AC0Circuit.eval C x` agrees with `evalAtIdx C x C.output`. -/
theorem ac0Circuit_eval_eq_evalAtIdx (C : PNP.AC0ParityLowerBound.AC0Circuit) (x : Word) :
    C.eval x = evalAtIdx C x C.output := by
  exact lookup_eq_getD (PNP.AC0ParityLowerBound.ac0EvalGates x C.gates []) C.output

private theorem foldl_snoc_length {α β : Type} (step : List α → β → α)
    (gs : List β) (prev : List α) :
    (gs.foldl (fun acc g => acc ++ [step acc g]) prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem foldl_snoc_getElem?_prefix {α β : Type} (step : List α → β → α)
    (gs : List β) (prev : List α) (i : Nat) (hi : i < prev.length) :
    (let res := gs.foldl (fun acc g => acc ++ [step acc g]) prev; res[i]?) = prev[i]? := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (prev ++ [step prev g]).length := by
        rw [List.length_append, List.length_singleton]
        exact Nat.lt_trans hi (Nat.lt_succ_self _)
      dsimp only
      rw [List.foldl_cons]
      exact (ih (prev ++ [step prev g]) hi').trans (List.getElem?_append_left hi)

private theorem foldl_snoc_step_congr_eq {α β : Type} (step : List α → β → α)
    (gs : List β) (prev : List α) (k : Nat) (hk : k < gs.length)
    (hstep : ∀ acc₁ acc₂ : List α,
      (∀ j < prev.length + k, acc₁[j]? = acc₂[j]?) →
      step acc₁ gs[k] = step acc₂ gs[k]) :
    (let res := gs.foldl (fun acc g => acc ++ [step acc g]) prev; res[prev.length + k]?) =
      some (step (gs.foldl (fun acc g => acc ++ [step acc g]) prev) gs[k]) := by
  induction gs generalizing prev k with
  | nil => cases hk
  | cons g gs ih =>
      cases k with
      | zero =>
          dsimp only
          rw [Nat.add_zero, List.foldl_cons]
          simp only [List.getElem_cons_zero]
          have hlen : prev.length < (prev ++ [step prev g]).length := by
            rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _
          have hpref := foldl_snoc_getElem?_prefix step gs (prev ++ [step prev g]) prev.length hlen
          dsimp only at hpref
          rw [List.getElem?_append_right (Nat.le_refl _)] at hpref
          simp only [Nat.sub_self, List.getElem?_cons_zero] at hpref
          rw [hpref]
          congr 1
          apply hstep
          intro j hj
          have hj' : j < (prev ++ [step prev g]).length := by
            rw [List.length_append, List.length_singleton]; omega
          have hp := foldl_snoc_getElem?_prefix step gs (prev ++ [step prev g]) j hj'
          dsimp only at hp
          rw [List.getElem?_append_left hj] at hp
          exact hp.symm
      | succ k' =>
          have hk' : k' < gs.length := by
            simp only [List.length_cons] at hk; exact Nat.lt_of_succ_lt_succ hk
          have hlen_eq : (prev ++ [step prev g]).length + k' = prev.length + (k' + 1) := by
            rw [List.length_append, List.length_singleton]; omega
          dsimp only
          rw [List.foldl_cons, ← hlen_eq]
          exact ih (prev ++ [step prev g]) k' hk' (fun acc₁ acc₂ hag =>
            hstep acc₁ acc₂ (fun j hj => hag j (by omega)))

private theorem ac0GateOp_eval_congr {vc i : Nat} {x : Word}
    {g : PNP.AC0ParityLowerBound.AC0GateOp}
    (hv : PNP.AC0ParityLowerBound.AC0GateOp.valid vc i g = true)
    {acc₁ acc₂ : List Bool} (hag : ∀ j < i, acc₁[j]? = acc₂[j]?) :
    PNP.AC0ParityLowerBound.AC0GateOp.eval x acc₁ g =
      PNP.AC0ParityLowerBound.AC0GateOp.eval x acc₂ g := by
  cases g with
  | const _ => rfl
  | input _ => rfl
  | neg s =>
      simp only [PNP.AC0ParityLowerBound.AC0GateOp.valid, decide_eq_true_eq] at hv
      simp only [PNP.AC0ParityLowerBound.AC0GateOp.eval, PNP.OracleCircuit.lookup, hag s hv]
  | andGate srcs =>
      simp only [PNP.AC0ParityLowerBound.AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
      simp only [PNP.AC0ParityLowerBound.AC0GateOp.eval]
      induction srcs with
      | nil => rfl
      | cons s srcs ih =>
          have hs := hv s List.mem_cons_self
          have ih' := ih (fun t ht => hv t (List.mem_cons_of_mem s ht))
          simp only [List.all_cons, PNP.OracleCircuit.lookup, hag s hs, ih']
  | orGate srcs =>
      simp only [PNP.AC0ParityLowerBound.AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
      simp only [PNP.AC0ParityLowerBound.AC0GateOp.eval]
      induction srcs with
      | nil => rfl
      | cons s srcs ih =>
          have hs := hv s List.mem_cons_self
          have ih' := ih (fun t ht => hv t (List.mem_cons_of_mem s ht))
          simp only [List.any_cons, PNP.OracleCircuit.lookup, hag s hs, ih']
  | mod3 srcs =>
      simp only [PNP.AC0ParityLowerBound.AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
      simp only [PNP.AC0ParityLowerBound.AC0GateOp.eval]
      have hf : srcs.filter (PNP.OracleCircuit.lookup acc₁) =
          srcs.filter (PNP.OracleCircuit.lookup acc₂) := by
        apply List.filter_congr; intro s hs
        simp only [PNP.OracleCircuit.lookup, hag s (hv s hs)]
      rw [hf]

private theorem ac0GateDepth_congr {vc i : Nat}
    {g : PNP.AC0ParityLowerBound.AC0GateOp}
    (hv : PNP.AC0ParityLowerBound.AC0GateOp.valid vc i g = true)
    {acc₁ acc₂ : List Nat} (hag : ∀ j < i, acc₁[j]? = acc₂[j]?) :
    PNP.AC0ParityLowerBound.ac0GateDepth acc₁ g =
      PNP.AC0ParityLowerBound.ac0GateDepth acc₂ g := by
  have hfold : ∀ (srcs : List Nat) (hsrcs : ∀ s ∈ srcs, s < i) (init : Nat),
      srcs.foldl (fun acc s => max acc (acc₁.getD s 0)) init =
      srcs.foldl (fun acc s => max acc (acc₂.getD s 0)) init := by
    intro srcs hsrcs init
    induction srcs generalizing init with
    | nil => rfl
    | cons s srcs ihs =>
        have hs := hsrcs s List.mem_cons_self
        have hsl := ihs (fun t ht => hsrcs t (List.mem_cons_of_mem s ht))
        simp only [List.foldl_cons, List.getD_eq_getElem?_getD, hag s hs]
        exact hsl _
  cases g with
  | const _ => rfl
  | input _ => rfl
  | neg s =>
      simp only [PNP.AC0ParityLowerBound.AC0GateOp.valid, decide_eq_true_eq] at hv
      simp only [PNP.AC0ParityLowerBound.ac0GateDepth, List.getD_eq_getElem?_getD, hag s hv]
  | andGate srcs =>
      simp only [PNP.AC0ParityLowerBound.AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
      simp only [PNP.AC0ParityLowerBound.ac0GateDepth, hfold srcs hv 0]
  | orGate srcs =>
      simp only [PNP.AC0ParityLowerBound.AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
      simp only [PNP.AC0ParityLowerBound.ac0GateDepth, hfold srcs hv 0]
  | mod3 srcs =>
      simp only [PNP.AC0ParityLowerBound.AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
      simp only [PNP.AC0ParityLowerBound.ac0GateDepth, hfold srcs hv 0]

/-- For well-formed `C` and `i < C.gates.length`, `evalAtIdx C x i` equals evaluating gate `C.gates[i]`. -/
theorem evalAtIdx_eq_gate_eval {C : PNP.AC0ParityLowerBound.AC0Circuit}
    (hwf : C.WellFormed) (x : Word) (i : Nat) (hi : i < C.gates.length) :
    evalAtIdx C x i = PNP.AC0ParityLowerBound.AC0GateOp.eval x
      (PNP.AC0ParityLowerBound.ac0EvalGates x C.gates []) C.gates[i] := by
  have hv := hwf.2 ⟨i, hi⟩
  have heq := foldl_snoc_step_congr_eq (fun acc g => PNP.AC0ParityLowerBound.AC0GateOp.eval x acc g)
    C.gates [] i hi (fun acc₁ acc₂ hag => by
      simp only [List.length_nil, Nat.zero_add] at hag
      exact ac0GateOp_eval_congr hv hag)
  dsimp only at heq
  rw [List.length_nil, Nat.zero_add] at heq
  unfold evalAtIdx PNP.AC0ParityLowerBound.ac0EvalGates
  rw [List.getD_eq_getElem?_getD, heq]
  rfl

/-- For well-formed `C` and `i < C.gates.length`, `gateDepthAt C i` equals `ac0GateDepth` of `C.gates[i]`. -/
theorem gateDepthAt_eq_gate_depth {C : PNP.AC0ParityLowerBound.AC0Circuit}
    (hwf : C.WellFormed) (i : Nat) (hi : i < C.gates.length) :
    gateDepthAt C i = PNP.AC0ParityLowerBound.ac0GateDepth
      (PNP.AC0ParityLowerBound.ac0Depths C.gates) C.gates[i] := by
  have hv := hwf.2 ⟨i, hi⟩
  have heq := foldl_snoc_step_congr_eq PNP.AC0ParityLowerBound.ac0GateDepth
    C.gates [] i hi (fun acc₁ acc₂ hag => by
      simp only [List.length_nil, Nat.zero_add] at hag
      exact ac0GateDepth_congr hv hag)
  dsimp only at heq
  rw [List.length_nil, Nat.zero_add] at heq
  unfold gateDepthAt PNP.AC0ParityLowerBound.ac0Depths
  rw [List.getD_eq_getElem?_getD, heq]
  rfl

private theorem foldl_max_ge (xs : List Nat) (init : Nat) :
    init ≤ xs.foldl max init ∧ ∀ i < xs.length, xs.getD i 0 ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | cons a xs ih =>
      rcases ih (max init a) with ⟨h0, hl⟩
      refine ⟨Nat.le_trans (Nat.le_max_left init a) h0, ?_⟩
      intro i hi
      cases i with
      | zero => exact Nat.le_trans (Nat.le_max_right init a) h0
      | succ i' =>
          simp only [List.length_cons] at hi
          exact hl i' (Nat.lt_of_succ_lt_succ hi)

/-- Every gate's depth `gateDepthAt C i` is at most `C.depth`. -/
theorem gateDepthAt_le_depth (C : PNP.AC0ParityLowerBound.AC0Circuit)
    (i : Nat) (hi : i < C.gates.length) : gateDepthAt C i ≤ C.depth := by
  have hlen : (PNP.AC0ParityLowerBound.ac0Depths C.gates).length = C.gates.length := by
    simpa [PNP.AC0ParityLowerBound.ac0Depths] using
      foldl_snoc_length PNP.AC0ParityLowerBound.ac0GateDepth C.gates []
  exact (foldl_max_ge (PNP.AC0ParityLowerBound.ac0Depths C.gates) 0).2 i (hlen ▸ hi)

private theorem foldl_max_elem_le (srcs : List Nat) (f : Nat → Nat) (init : Nat) :
    init ≤ srcs.foldl (fun acc s => max acc (f s)) init ∧
    ∀ s ∈ srcs, f s ≤ srcs.foldl (fun acc s => max acc (f s)) init := by
  induction srcs generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons a srcs ih =>
      rcases ih (max init (f a)) with ⟨h0, hl⟩
      refine ⟨Nat.le_trans (Nat.le_max_left init (f a)) h0, ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hsl
      · exact Nat.le_trans (Nat.le_max_right init (f s)) h0
      · exact hl s hsl

/-- Constant gate `.const b` evaluates to `b` under `evalAtIdx`. -/
theorem evalAtIdx_const {C : PNP.AC0ParityLowerBound.AC0Circuit} (hwf : C.WellFormed)
    {i : Nat} (hi : i < C.gates.length) {b : Bool} (hg : C.gates[i] = .const b) (x : Word) :
    evalAtIdx C x i = b := by
  rw [evalAtIdx_eq_gate_eval hwf x i hi, hg]; rfl

/-- Input gate `.input j` evaluates to `x.getD j false` under `evalAtIdx`. -/
theorem evalAtIdx_input {C : PNP.AC0ParityLowerBound.AC0Circuit} (hwf : C.WellFormed)
    {i : Nat} (hi : i < C.gates.length) {j : Nat} (hg : C.gates[i] = .input j) (x : Word) :
    evalAtIdx C x i = x.getD j false := by
  rw [evalAtIdx_eq_gate_eval hwf x i hi, hg]
  exact lookup_eq_getD x j

/-- Negation gate `.neg s` negates `evalAtIdx C x s` while preserving gate depth. -/
theorem evalAtIdx_neg {C : PNP.AC0ParityLowerBound.AC0Circuit} (hwf : C.WellFormed)
    {i : Nat} (hi : i < C.gates.length) {s : Nat} (hg : C.gates[i] = .neg s) (x : Word) :
    evalAtIdx C x i = !(evalAtIdx C x s) ∧ s < i ∧ gateDepthAt C s = gateDepthAt C i := by
  have hv := hwf.2 ⟨i, hi⟩
  rw [hg] at hv
  simp only [PNP.AC0ParityLowerBound.AC0GateOp.valid, decide_eq_true_eq] at hv
  refine ⟨?_, hv, ?_⟩
  · rw [evalAtIdx_eq_gate_eval hwf x i hi, hg]
    simp only [PNP.AC0ParityLowerBound.AC0GateOp.eval, evalAtIdx, lookup_eq_getD]
  · rw [gateDepthAt_eq_gate_depth hwf i hi, hg]
    rfl

/-- Unbounded fan-in `.andGate srcs` evaluates to `srcs.all (evalAtIdx C x)` with strictly smaller child depths. -/
theorem evalAtIdx_andGate {C : PNP.AC0ParityLowerBound.AC0Circuit} (hwf : C.WellFormed)
    {i : Nat} (hi : i < C.gates.length) {srcs : List Nat} (hg : C.gates[i] = .andGate srcs)
    (x : Word) :
    evalAtIdx C x i = srcs.all (evalAtIdx C x) ∧
    (∀ s ∈ srcs, s < i ∧ gateDepthAt C s + 1 ≤ gateDepthAt C i) := by
  have hv := hwf.2 ⟨i, hi⟩
  rw [hg] at hv
  simp only [PNP.AC0ParityLowerBound.AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
  refine ⟨?_, ?_⟩
  · rw [evalAtIdx_eq_gate_eval hwf x i hi, hg]
    simp only [PNP.AC0ParityLowerBound.AC0GateOp.eval]
    exact congrArg srcs.all (funext (fun s => lookup_eq_getD _ s))
  · intro s hs
    refine ⟨hv s hs, ?_⟩
    have hd := gateDepthAt_eq_gate_depth hwf i hi
    rw [hg] at hd
    simp only [PNP.AC0ParityLowerBound.ac0GateDepth] at hd
    have hm := (foldl_max_elem_le srcs (fun t => (PNP.AC0ParityLowerBound.ac0Depths C.gates).getD t 0) 0).2 s hs
    change gateDepthAt C s ≤ _ at hm
    omega

/-- Unbounded fan-in `.orGate srcs` evaluates to `srcs.any (evalAtIdx C x)` with strictly smaller child depths. -/
theorem evalAtIdx_orGate {C : PNP.AC0ParityLowerBound.AC0Circuit} (hwf : C.WellFormed)
    {i : Nat} (hi : i < C.gates.length) {srcs : List Nat} (hg : C.gates[i] = .orGate srcs)
    (x : Word) :
    evalAtIdx C x i = srcs.any (evalAtIdx C x) ∧
    (∀ s ∈ srcs, s < i ∧ gateDepthAt C s + 1 ≤ gateDepthAt C i) := by
  have hv := hwf.2 ⟨i, hi⟩
  rw [hg] at hv
  simp only [PNP.AC0ParityLowerBound.AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
  refine ⟨?_, ?_⟩
  · rw [evalAtIdx_eq_gate_eval hwf x i hi, hg]
    simp only [PNP.AC0ParityLowerBound.AC0GateOp.eval]
    exact congrArg srcs.any (funext (fun s => lookup_eq_getD _ s))
  · intro s hs
    refine ⟨hv s hs, ?_⟩
    have hd := gateDepthAt_eq_gate_depth hwf i hi
    rw [hg] at hd
    simp only [PNP.AC0ParityLowerBound.ac0GateDepth] at hd
    have hm := (foldl_max_elem_le srcs (fun t => (PNP.AC0ParityLowerBound.ac0Depths C.gates).getD t 0) 0).2 s hs
    change gateDepthAt C s ≤ _ at hm
    omega

/-- Flip bit `j` of a Boolean word. -/
def flipBit : Word → Nat → Word
  | [], _ => []
  | b :: xs, 0 => (!b) :: xs
  | b :: xs, j + 1 => b :: flipBit xs j

/-- Flipping bit `j` preserves word length. -/
theorem flipBit_length (x : Word) (j : Nat) : (flipBit x j).length = x.length := by
  induction x generalizing j with
  | nil => cases j <;> rfl
  | cons b xs ih => cases j <;> simp [flipBit, ih]

/-- Flipping any in-bounds bit `j < x.length` negates `parityWord x`. -/
theorem parityWord_flipBit {x : Word} {j : Nat} (hj : j < x.length) :
    PNP.AC0ParityLowerBound.parityWord (flipBit x j) =
      !(PNP.AC0ParityLowerBound.parityWord x) := by
  induction x generalizing j with
  | nil =>
      simp only [List.length_nil] at hj
      exact absurd hj (Nat.not_lt_zero _)
  | cons b xs ih =>
      cases j with
      | zero =>
          simp only [flipBit, PNP.AC0ParityLowerBound.parityWord_cons]
          cases b <;> cases PNP.AC0ParityLowerBound.parityWord xs <;> rfl
      | succ j' =>
          simp only [List.length_cons] at hj
          have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
          simp only [flipBit, PNP.AC0ParityLowerBound.parityWord_cons, ih hj']
          cases b <;> cases PNP.AC0ParityLowerBound.parityWord xs <;> rfl

/-- Reading bit `j` of `flipBit x j` returns the negated bit `!(x.getD j false)`. -/
theorem flipBit_getD_self {x : Word} {j : Nat} (hj : j < x.length) :
    (flipBit x j).getD j false = !(x.getD j false) := by
  induction x generalizing j with
  | nil =>
      simp only [List.length_nil] at hj
      exact absurd hj (Nat.not_lt_zero _)
  | cons b xs ih =>
      cases j with
      | zero => simp only [flipBit, List.getD_cons_zero]
      | succ j' =>
          simp only [List.length_cons] at hj
          have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
          simpa only [flipBit, List.getD_cons_succ] using ih hj'

/-- Flipping bit `j` leaves all other coordinates `i ≠ j` unchanged. -/
theorem flipBit_getD_ne {x : Word} {i j : Nat} (hne : i ≠ j) :
    (flipBit x j).getD i false = x.getD i false := by
  induction x generalizing i j with
  | nil => cases j <;> cases i <;> rfl
  | cons b xs ih =>
      cases j with
      | zero =>
          cases i with
          | zero => exact absurd rfl hne
          | succ i' => rfl
      | succ j' =>
          cases i with
          | zero => rfl
          | succ i' =>
              have hne' : i' ≠ j' := fun h => hne (congrArg Nat.succ h)
              simpa [flipBit] using ih hne'

/-- Strip leading `.neg` gates up to `fuel` steps, returning `(rootIdx, negPolarity)`. -/
def stripNeg (C : PNP.AC0ParityLowerBound.AC0Circuit) : Nat → Nat → Nat × Bool
  | 0, idx => (idx, false)
  | fuel + 1, idx =>
      match C.gates[idx]? with
      | none => (idx, false)
      | some (.const _) => (idx, false)
      | some (.input _) => (idx, false)
      | some (.neg s) =>
          let r := stripNeg C fuel s
          (r.1, !r.2)
      | some (.andGate _) => (idx, false)
      | some (.orGate _) => (idx, false)
      | some (.mod3 _) => (idx, false)

private theorem ne_neg_of_fst_eq {C : PNP.AC0ParityLowerBound.AC0Circuit} {tgt : Nat}
    {res : Nat × Bool} (hfst : res.1 = tgt) (htgt : tgt < C.gates.length)
    (hnot : ∀ s, C.gates[tgt] ≠ .neg s) :
    ∀ s, C.gates[res.1]'(hfst ▸ htgt) ≠ .neg s := by
  intro s h
  have heq : C.gates[tgt] = .neg s := by
    rcases res with ⟨a, b⟩
    dsimp only at hfst
    subst hfst
    exact h
  exact hnot s heq

private theorem xor_not_flip (a b : Bool) : (!xor a b) = xor a (!b) := by
  cases a <;> cases b <;> rfl

/-- Soundness of `stripNeg`: returns a non-`.neg` gate index of identical depth whose evaluation XOR `negPolarity` matches `evalAtIdx C x idx`. -/
theorem stripNeg_spec (C : PNP.AC0ParityLowerBound.AC0Circuit) (hwf : C.WellFormed) :
    ∀ (fuel idx : Nat), idx < fuel → idx < C.gates.length →
      let res := stripNeg C fuel idx
      ∃ hlen : res.1 < C.gates.length,
        gateDepthAt C res.1 = gateDepthAt C idx ∧
        (∀ s, C.gates[res.1]'hlen ≠ .neg s) ∧
        (∀ x : Word, evalAtIdx C x idx = xor (evalAtIdx C x res.1) res.2) := by
  intro fuel
  induction fuel with
  | zero => intro idx h; exact absurd h (Nat.not_lt_zero _)
  | succ fuel ih =>
      intro idx hfuel hidx
      cases hg : C.gates[idx] with
      | neg s =>
          have hstep : stripNeg C (fuel + 1) idx =
              ((stripNeg C fuel s).1, !(stripNeg C fuel s).2) := by
            rw [stripNeg, List.getElem?_eq_getElem hidx, hg]
          have hfst : (stripNeg C (fuel + 1) idx).1 = (stripNeg C fuel s).1 := by
            rw [hstep]
          have hneg := evalAtIdx_neg hwf hidx hg
          have hs_lt : s < idx := (hneg []).2.1
          have hs_fuel : s < fuel := Nat.lt_of_lt_of_le hs_lt (Nat.le_of_lt_succ hfuel)
          have hs_len : s < C.gates.length := Nat.lt_trans hs_lt hidx
          rcases ih s hs_fuel hs_len with ⟨hr_len, hr_dep, hr_non, hr_eval⟩
          refine ⟨hfst.symm ▸ hr_len, ?_, ne_neg_of_fst_eq hfst hr_len hr_non, fun x => ?_⟩
          · rw [hfst]; exact hr_dep.trans (hneg []).2.2
          · rw [hstep]; dsimp only; rw [(hneg x).1, hr_eval x]; exact xor_not_flip _ _
      | const _ =>
          have hstep : stripNeg C (fuel + 1) idx = (idx, false) := by
            rw [stripNeg, List.getElem?_eq_getElem hidx, hg]
          have hfst : (stripNeg C (fuel + 1) idx).1 = idx :=
            congrArg (fun p : Nat × Bool => p.1) hstep
          refine ⟨hfst.symm ▸ hidx, by rw [hfst],
            ne_neg_of_fst_eq hfst hidx (fun s h => by rw [h] at hg; cases hg),
            (fun x => by rw [hstep]; exact (Bool.xor_false _).symm)⟩
      | input _ =>
          have hstep : stripNeg C (fuel + 1) idx = (idx, false) := by
            rw [stripNeg, List.getElem?_eq_getElem hidx, hg]
          have hfst : (stripNeg C (fuel + 1) idx).1 = idx :=
            congrArg (fun p : Nat × Bool => p.1) hstep
          refine ⟨hfst.symm ▸ hidx, by rw [hfst],
            ne_neg_of_fst_eq hfst hidx (fun s h => by rw [h] at hg; cases hg),
            (fun x => by rw [hstep]; exact (Bool.xor_false _).symm)⟩
      | andGate _ =>
          have hstep : stripNeg C (fuel + 1) idx = (idx, false) := by
            rw [stripNeg, List.getElem?_eq_getElem hidx, hg]
          have hfst : (stripNeg C (fuel + 1) idx).1 = idx :=
            congrArg (fun p : Nat × Bool => p.1) hstep
          refine ⟨hfst.symm ▸ hidx, by rw [hfst],
            ne_neg_of_fst_eq hfst hidx (fun s h => by rw [h] at hg; cases hg),
            (fun x => by rw [hstep]; exact (Bool.xor_false _).symm)⟩
      | orGate _ =>
          have hstep : stripNeg C (fuel + 1) idx = (idx, false) := by
            rw [stripNeg, List.getElem?_eq_getElem hidx, hg]
          have hfst : (stripNeg C (fuel + 1) idx).1 = idx :=
            congrArg (fun p : Nat × Bool => p.1) hstep
          refine ⟨hfst.symm ▸ hidx, by rw [hfst],
            ne_neg_of_fst_eq hfst hidx (fun s h => by rw [h] at hg; cases hg),
            (fun x => by rw [hstep]; exact (Bool.xor_false _).symm)⟩
      | mod3 _ =>
          have hstep : stripNeg C (fuel + 1) idx = (idx, false) := by
            rw [stripNeg, List.getElem?_eq_getElem hidx, hg]
          have hfst : (stripNeg C (fuel + 1) idx).1 = idx :=
            congrArg (fun p : Nat × Bool => p.1) hstep
          refine ⟨hfst.symm ▸ hidx, by rw [hfst],
            ne_neg_of_fst_eq hfst hidx (fun s h => by rw [h] at hg; cases hg),
            (fun x => by rw [hstep]; exact (Bool.xor_false _).symm)⟩

private theorem depth0_not_and_or {C : PNP.AC0ParityLowerBound.AC0Circuit} (hwf : C.WellFormed)
    (hpure : IsPureAC0 C) {i : Nat} (hi : i < C.gates.length) (hd : gateDepthAt C i = 0)
    (hnon : ∀ s, C.gates[i] ≠ .neg s) :
    (∃ b, C.gates[i] = .const b) ∨ (∃ j, C.gates[i] = .input j) := by
  have hp : AC0GateOp.isPure C.gates[i] = true := hpure C.gates[i] (List.getElem_mem hi)
  cases hg : C.gates[i] with
  | const b => exact Or.inl ⟨b, rfl⟩
  | input j => exact Or.inr ⟨j, rfl⟩
  | neg s => exact absurd hg (hnon s)
  | andGate srcs =>
      exfalso
      have hd_eq := gateDepthAt_eq_gate_depth hwf i hi
      rw [hg, PNP.AC0ParityLowerBound.ac0GateDepth] at hd_eq
      omega
  | orGate srcs =>
      exfalso
      have hd_eq := gateDepthAt_eq_gate_depth hwf i hi
      rw [hg, PNP.AC0ParityLowerBound.ac0GateDepth] at hd_eq
      omega
  | mod3 srcs =>
      rw [hg] at hp
      cases hp

private theorem depth0_depends_at_most_one {C : PNP.AC0ParityLowerBound.AC0Circuit}
    (hwf : C.WellFormed) (hpure : IsPureAC0 C) {n i j : Nat}
    (hi : i < C.gates.length) (hd : gateDepthAt C i = 0)
    {x w : Word} (hx : x.length = n) (hj : j < n)
    (hdiff : evalAtIdx C x i ≠ evalAtIdx C (flipBit x j) i)
    (hwj : w.getD j false ≠ x.getD j false) :
    evalAtIdx C w i = evalAtIdx C (flipBit x j) i := by
  have hst := stripNeg_spec C hwf (i + 1) i (Nat.lt_succ_self i) hi
  rcases hst with ⟨hr_len, hr_dep, hr_non, hr_eval⟩
  let r := (stripNeg C (i + 1) i).1
  let fl := (stripNeg C (i + 1) i).2
  have hdr : gateDepthAt C r = 0 := hr_dep.trans hd
  rcases depth0_not_and_or hwf hpure hr_len hdr hr_non with ⟨b, hgb⟩ | ⟨idx, hgi⟩
  · exfalso
    rw [hr_eval x, hr_eval (flipBit x j), evalAtIdx_const hwf hr_len hgb x,
      evalAtIdx_const hwf hr_len hgb (flipBit x j)] at hdiff
    exact hdiff rfl
  · have hidx_eq : idx = j := by
      by_contra hne
      rw [hr_eval x, hr_eval (flipBit x j), evalAtIdx_input hwf hr_len hgi x,
        evalAtIdx_input hwf hr_len hgi (flipBit x j), flipBit_getD_ne hne] at hdiff
      exact hdiff rfl
    subst hidx_eq
    have hw_eq : w.getD idx false = (flipBit x idx).getD idx false := by
      rw [flipBit_getD_self (hx ▸ hj)]
      cases hw : w.getD idx false <;> cases hx0 : x.getD idx false
      · rw [hw, hx0] at hwj; exact absurd rfl hwj
      · rfl
      · rfl
      · rw [hw, hx0] at hwj; exact absurd rfl hwj
    rw [hr_eval w, hr_eval (flipBit x idx), evalAtIdx_input hwf hr_len hgi w,
      evalAtIdx_input hwf hr_len hgi (flipBit x idx), hw_eq]

private theorem eq_xor_of_xor_eq {a b c : Bool} (h : xor a b = c) : a = xor c b := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact absurd h (by decide)

private theorem xor_not_left (a b : Bool) : xor (!a) b = !(xor a b) := by
  cases a <;> cases b <;> rfl

private theorem false_of_eq_not {a : Bool} (h : a = !a) : False := by
  cases a <;> cases h

private theorem parityWord_replicate_false (n : Nat) :
    PNP.AC0ParityLowerBound.parityWord (List.replicate n false) = false := by
  induction n with
  | zero => rfl
  | succ k ihk =>
      simpa [List.replicate_succ, PNP.AC0ParityLowerBound.parityWord_cons] using ihk

private theorem false_of_xor_false_eq_xor_true {fl : Bool}
    (h : xor false fl = xor true fl) : False := by
  cases fl <;> cases h

private theorem xor_not_self (b : Bool) : xor (!b) b = true := by
  cases b <;> rfl

private theorem xor_not_not_self (b : Bool) : xor (!(!b)) b = false := by
  cases b <;> rfl

private theorem exists_mem_eq_false_of_all_eq_false {α : Type} (xs : List α) (f : α → Bool)
    (h : xs.all f = false) : ∃ x ∈ xs, f x = false := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
      simp only [List.all_cons] at h
      cases ha : f a with
      | false => exact ⟨a, List.mem_cons_self, ha⟩
      | true =>
          rw [ha, Bool.true_and] at h
          obtain ⟨x, hx, hfx⟩ := ih h
          exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

private theorem exists_diff_coord_of_ne {x₁ x₂ : Word} {n : Nat}
    (hx1 : x₁.length = n) (hx2 : x₂.length = n) (hneq : x₁ ≠ x₂) :
    ∃ j < n, x₂.getD j false ≠ x₁.getD j false := by
  induction x₁ generalizing x₂ n with
  | nil =>
      cases x₂ with
      | nil => exact absurd rfl hneq
      | cons _ _ =>
          simp only [List.length_nil] at hx1
          simp only [List.length_cons] at hx2
          omega
  | cons a xs ih =>
      cases x₂ with
      | nil =>
          simp only [List.length_cons] at hx1
          simp only [List.length_nil] at hx2
          omega
      | cons b ys =>
          cases n with
          | zero => simp only [List.length_cons] at hx1; omega
          | succ n' =>
              cases hab : decide (a = b) with
              | false =>
                  refine ⟨0, Nat.zero_lt_succ n', ?_⟩
                  intro h
                  simp only [List.getD_cons_zero] at h
                  have he : decide (a = b) = true := decide_eq_true h.symm
                  rw [he] at hab; cases hab
              | true =>
                  have he : a = b := of_decide_eq_true hab
                  subst he
                  have hxs : xs ≠ ys := fun h => hneq (congrArg (a :: ·) h)
                  obtain ⟨j', hj', hdiff⟩ := ih (Nat.succ.inj hx1) (Nat.succ.inj hx2) hxs
                  refine ⟨j' + 1, Nat.succ_lt_succ hj', ?_⟩
                  simpa only [List.getD_cons_succ] using hdiff

private theorem depth1_sensitive_unique {C : PNP.AC0ParityLowerBound.AC0Circuit}
    (hwf : C.WellFormed) (hpure : IsPureAC0 C) {n : Nat} (hn : 2 ≤ n)
    {s : Nat} (hs : s < C.gates.length) (hds : gateDepthAt C s ≤ 1)
    {x₁ x₂ : Word} (hx1 : x₁.length = n) (hx2 : x₂.length = n) (b : Bool)
    (hsens1 : evalAtIdx C x₁ s = b ∧ ∀ j < n, evalAtIdx C (flipBit x₁ j) s = !b)
    (hsens2 : evalAtIdx C x₂ s = b ∧ ∀ j < n, evalAtIdx C (flipBit x₂ j) s = !b) :
    x₁ = x₂ := by
  have hst := stripNeg_spec C hwf (s + 1) s (Nat.lt_succ_self s) hs
  rcases hst with ⟨hr_len, hr_dep, hr_non, hr_eval⟩
  let r := (stripNeg C (s + 1) s).1
  let fl := (stripNeg C (s + 1) s).2
  let b' := xor b fl
  have h1_r : evalAtIdx C x₁ r = b' := by
    have h := hsens1.1
    rw [hr_eval x₁] at h
    exact eq_xor_of_xor_eq h
  have h1_flip : ∀ j < n, evalAtIdx C (flipBit x₁ j) r = !b' := by
    intro j hj
    have h := hsens1.2 j hj
    rw [hr_eval (flipBit x₁ j)] at h
    exact (eq_xor_of_xor_eq h).trans (xor_not_left b fl)
  have h2_r : evalAtIdx C x₂ r = b' := by
    have h := hsens2.1
    rw [hr_eval x₂] at h
    exact eq_xor_of_xor_eq h
  have hdr : gateDepthAt C r ≤ 1 := hr_dep.symm ▸ hds
  have hp : AC0GateOp.isPure C.gates[r] = true := hpure C.gates[r] (List.getElem_mem hr_len)
  have hpick_ne : ∀ idx : Nat, ∃ j < n, idx ≠ j := fun idx =>
    if h0 : idx = 0 then ⟨1, hn, by omega⟩ else ⟨0, Nat.lt_of_lt_of_le (Nat.succ_pos 1) hn, h0⟩
  have hdepth0_contra : ∀ (c : Nat) (v : Bool), c < C.gates.length → gateDepthAt C c = 0 →
      evalAtIdx C x₁ c = v → (∀ j < n, evalAtIdx C (flipBit x₁ j) c = !v) → False := by
    intro c v hc_len hc_d0 hc_x1 hc_flip
    rcases stripNeg_spec C hwf (c + 1) c (Nat.lt_succ_self c) hc_len with ⟨hrc_len, hrc_dep, hrc_non, hrc_eval⟩
    rcases depth0_not_and_or hwf hpure hrc_len (hrc_dep.trans hc_d0) hrc_non with ⟨bc, hgbc⟩ | ⟨idx, hgic⟩
    · have hf0 := hc_flip 0 (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hn)
      rw [hrc_eval x₁, evalAtIdx_const hwf hrc_len hgbc x₁] at hc_x1
      rw [hrc_eval (flipBit x₁ 0), evalAtIdx_const hwf hrc_len hgbc (flipBit x₁ 0), hc_x1] at hf0
      exact false_of_eq_not hf0
    · obtain ⟨j, hj, hne⟩ := hpick_ne idx
      have hfj := hc_flip j hj
      rw [hrc_eval x₁, evalAtIdx_input hwf hrc_len hgic x₁] at hc_x1
      rw [hrc_eval (flipBit x₁ j), evalAtIdx_input hwf hrc_len hgic (flipBit x₁ j), flipBit_getD_ne hne, hc_x1] at hfj
      exact false_of_eq_not hfj
  cases hg : C.gates[r] with
  | const _ =>
      exfalso; have h0 := h1_flip 0 (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hn)
      rw [evalAtIdx_const hwf hr_len hg x₁] at h1_r
      rw [evalAtIdx_const hwf hr_len hg (flipBit x₁ 0), h1_r] at h0
      exact false_of_eq_not h0
  | input idx =>
      exfalso; obtain ⟨j, hj, hne⟩ := hpick_ne idx; have hf := h1_flip j hj
      rw [evalAtIdx_input hwf hr_len hg x₁] at h1_r
      rw [evalAtIdx_input hwf hr_len hg (flipBit x₁ j), flipBit_getD_ne hne, h1_r] at hf
      exact false_of_eq_not hf
  | neg u => exact absurd hg (hr_non u)
  | mod3 _ => rw [hg] at hp; cases hp
  | andGate ch =>
      have hand1 := evalAtIdx_andGate hwf hr_len hg x₁
      have hand2 := evalAtIdx_andGate hwf hr_len hg x₂
      cases hb' : b'
      · exfalso; rw [hb', hand1.1] at h1_r
        obtain ⟨c, hc_mem, hc_x1⟩ := exists_mem_eq_false_of_all_eq_false ch (evalAtIdx C x₁) h1_r
        have hc_info := hand1.2 c hc_mem
        exact hdepth0_contra c false (Nat.lt_trans hc_info.1 hr_len) (by dsimp only [r] at hdr; clear * - hc_info hdr; omega) hc_x1
          (fun j hj => by
            have hfj := h1_flip j hj
            rw [hb', Bool.not_false, (evalAtIdx_andGate hwf hr_len hg (flipBit x₁ j)).1, List.all_eq_true] at hfj
            exact hfj c hc_mem)
      · rw [hb'] at h1_r h2_r
        by_contra hneq
        obtain ⟨j, hj, hdiffj⟩ := exists_diff_coord_of_ne hx1 hx2 hneq
        have hfj := h1_flip j hj
        rw [hb', Bool.not_true, (evalAtIdx_andGate hwf hr_len hg (flipBit x₁ j)).1] at hfj
        obtain ⟨c, hc_mem, hcf⟩ := exists_mem_eq_false_of_all_eq_false ch (evalAtIdx C (flipBit x₁ j)) hfj
        have hc_info := hand1.2 c hc_mem
        have hc_x1 : evalAtIdx C x₁ c = true := List.all_eq_true.mp (hand1.1 ▸ h1_r) c hc_mem
        have hc_x2 : evalAtIdx C x₂ c = true := List.all_eq_true.mp (hand2.1 ▸ h2_r) c hc_mem
        have hcontra := depth0_depends_at_most_one hwf hpure (Nat.lt_trans hc_info.1 hr_len)
          (by dsimp only [r] at hdr; clear * - hc_info hdr; omega) hx1 hj (by rw [hc_x1, hcf]; exact Bool.false_ne_true.symm) hdiffj
        rw [hc_x2, hcf] at hcontra; cases hcontra
  | orGate ch =>
      have hor1 := evalAtIdx_orGate hwf hr_len hg x₁
      have hor2 := evalAtIdx_orGate hwf hr_len hg x₂
      cases hb' : b'
      · rw [hb'] at h1_r h2_r
        by_contra hneq
        obtain ⟨j, hj, hdiffj⟩ := exists_diff_coord_of_ne hx1 hx2 hneq
        have hfj := h1_flip j hj
        rw [hb', Bool.not_false, (evalAtIdx_orGate hwf hr_len hg (flipBit x₁ j)).1] at hfj
        obtain ⟨c, hc_mem, hcf⟩ := List.any_eq_true.mp hfj
        have hc_info := hor1.2 c hc_mem
        have hc_false : ∀ w, evalAtIdx C w r = false → evalAtIdx C w c = false := fun w hw => by
          cases hcw : evalAtIdx C w c
          · rfl
          · rw [(evalAtIdx_orGate hwf hr_len hg w).1, List.any_eq_true.mpr ⟨c, hc_mem, hcw⟩] at hw; cases hw
        have hc_x1 := hc_false x₁ h1_r; have hc_x2 := hc_false x₂ h2_r
        have hcontra := depth0_depends_at_most_one hwf hpure (Nat.lt_trans hc_info.1 hr_len)
          (by dsimp only [r] at hdr; clear * - hc_info hdr; omega) hx1 hj (by rw [hc_x1, hcf]; exact Bool.false_ne_true) hdiffj
        rw [hc_x2, hcf] at hcontra; cases hcontra
      · exfalso; rw [hb', hor1.1] at h1_r
        obtain ⟨c, hc_mem, hc_x1⟩ := List.any_eq_true.mp h1_r
        have hc_info := hor1.2 c hc_mem
        exact hdepth0_contra c true (Nat.lt_trans hc_info.1 hr_len) (by dsimp only [r] at hdr; clear * - hc_info hdr; omega) hc_x1
          (fun j hj => by
            have hfj := h1_flip j hj
            rw [hb', Bool.not_true, (evalAtIdx_orGate hwf hr_len hg (flipBit x₁ j)).1] at hfj
            cases hc2 : evalAtIdx C (flipBit x₁ j) c
            · rfl
            · rw [List.any_eq_true.mpr ⟨c, hc_mem, hc2⟩] at hfj; cases hfj)

private theorem mem_parityWords_iff {b : Bool} {n : Nat} {x : Word} :
    x ∈ PNP.AC0ParityLowerBound.parityWords b n ↔
      x.length = n ∧ PNP.AC0ParityLowerBound.parityWord x = b := by
  simp [PNP.AC0ParityLowerBound.parityWords, List.mem_filter,
    PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff]

/-- **Korten (`ECCC TR26-221`) Depth-2 Top-Down `AC^0` Parity Lower Bound (`[propext, Quot.sound]`):**
any depth-`≤ 2` pure `AC^0` circuit computing `PARITY_n` (`n ≥ 2`) requires at least `2 ^ (n - 1)` gates,
proved directly by top-down sensitive-input isolation without random restrictions or polynomials. -/
theorem korten_depth2_top_down_lower_bound (n : Nat) (hn : 2 ≤ n)
    (C : PNP.AC0ParityLowerBound.AC0Circuit) (hwf : C.WellFormed) (hpure : IsPureAC0 C)
    (hvc : C.varCount = n) (hdep : C.depth ≤ 2)
    (hcomp : ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
      C.eval x = PNP.AC0ParityLowerBound.parityWord x) :
    2 ^ (n - 1) ≤ C.gates.length := by
  let _ := hvc
  have hst := stripNeg_spec C hwf (C.output + 1) C.output (Nat.lt_succ_self C.output) hwf.1
  rcases hst with ⟨htop_len, _, htop_non, htop_eval⟩
  let top := (stripNeg C (C.output + 1) C.output).1
  let fl := (stripNeg C (C.output + 1) C.output).2
  have htop_dep : gateDepthAt C top ≤ 2 :=
    Nat.le_trans (gateDepthAt_le_depth C top htop_len) hdep
  have htop_par : ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
      evalAtIdx C x top = xor (PNP.AC0ParityLowerBound.parityWord x) fl := by
    intro x hx
    have he := hcomp x hx
    rw [ac0Circuit_eval_eq_evalAtIdx, htop_eval x] at he
    exact eq_xor_of_xor_eq he
  let x0 := List.replicate n false
  have hx0_len : x0.length = n := List.length_replicate
  have hx0_mem : x0 ∈ PNP.ConstructiveKarpLipton.wordsOfLen n :=
    (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x0).mpr hx0_len
  have hp_x0 : PNP.AC0ParityLowerBound.parityWord x0 = false :=
    parityWord_replicate_false n
  have hx1_mem : flipBit x0 0 ∈ PNP.ConstructiveKarpLipton.wordsOfLen n :=
    (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n _).mpr ((flipBit_length x0 0).trans hx0_len)
  have hp_x1 : PNP.AC0ParityLowerBound.parityWord (flipBit x0 0) = true := by
    rw [parityWord_flipBit (by omega : 0 < x0.length), hp_x0]; rfl
  have hp_top : AC0GateOp.isPure C.gates[top] = true := hpure C.gates[top] (List.getElem_mem htop_len)
  cases hg : C.gates[top] with
  | const b =>
      exfalso
      have h0 := htop_par x0 hx0_mem
      have h1 := htop_par (flipBit x0 0) hx1_mem
      rw [evalAtIdx_const hwf htop_len hg, hp_x0] at h0
      rw [evalAtIdx_const hwf htop_len hg, hp_x1] at h1
      rw [h0] at h1
      exact false_of_xor_false_eq_xor_true h1
  | input idx =>
      exfalso
      obtain ⟨j, hj, hne⟩ : ∃ j < n, idx ≠ j :=
        if h0 : idx = 0 then ⟨1, hn, by omega⟩ else ⟨0, Nat.lt_of_lt_of_le (Nat.succ_pos 1) hn, h0⟩
      have hxj_mem : flipBit x0 j ∈ PNP.ConstructiveKarpLipton.wordsOfLen n :=
        (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n _).mpr ((flipBit_length x0 j).trans hx0_len)
      have h0 := htop_par x0 hx0_mem
      have hj' := htop_par (flipBit x0 j) hxj_mem
      rw [evalAtIdx_input hwf htop_len hg, hp_x0] at h0
      rw [evalAtIdx_input hwf htop_len hg, flipBit_getD_ne hne,
        parityWord_flipBit (by omega : j < x0.length), hp_x0] at hj'
      rw [h0] at hj'
      exact false_of_xor_false_eq_xor_true hj'
  | neg u => exact absurd hg (htop_non u)
  | mod3 _ => rw [hg] at hp_top; cases hp_top
  | andGate srcs =>
      let X0 := PNP.AC0ParityLowerBound.parityWords fl n
      have hX0_nd : X0.Nodup := (PNP.ConstructiveKarpLipton.wordsOfLen_nodup n).filter _
      let pick : Word → Nat := fun x => (srcs.find? (fun s => !(evalAtIdx C x s))).getD C.gates.length
      have hsens : ∀ x ∈ X0, ∃ s ∈ srcs,
          pick x = s ∧ evalAtIdx C x s = false ∧ ∀ j < n, evalAtIdx C (flipBit x j) s = true := by
        intro x hx
        rcases mem_parityWords_iff.mp hx with ⟨hx_len, hx_par⟩
        have hx_mem : x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n :=
          (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mpr hx_len
        have hxt := htop_par x hx_mem
        rw [hx_par, Bool.xor_self, (evalAtIdx_andGate hwf htop_len hg x).1] at hxt
        have hex : ∃ s ∈ srcs, evalAtIdx C x s = false :=
          exists_mem_eq_false_of_all_eq_false srcs (evalAtIdx C x) hxt
        cases hf : srcs.find? (fun s => !(evalAtIdx C x s)) with
        | none =>
            obtain ⟨s, hs, hsf⟩ := hex
            exact absurd (by rw [hsf]; rfl) (List.find?_eq_none.mp hf s hs)
        | some s =>
            have hs_mem := List.mem_of_find?_eq_some hf
            have hs_val : evalAtIdx C x s = false := by
              have h := List.find?_some hf; simp only [Bool.not_eq_true'] at h; exact h
            refine ⟨s, hs_mem, by simp only [pick, hf, Option.getD_some], hs_val, fun j hj => ?_⟩
            have hfj_mem : flipBit x j ∈ PNP.ConstructiveKarpLipton.wordsOfLen n :=
              (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n _).mpr ((flipBit_length x j).trans hx_len)
            have hft := htop_par (flipBit x j) hfj_mem
            rw [parityWord_flipBit (hx_len ▸ hj), hx_par] at hft
            have htrue : evalAtIdx C (flipBit x j) top = true := by
              rw [hft, xor_not_self]
            rw [(evalAtIdx_andGate hwf htop_len hg (flipBit x j)).1, List.all_eq_true] at htrue
            exact htrue s hs_mem
      have hle : X0.length ≤ (List.range C.gates.length).length := by
        apply PNP.AC0ParityLowerBound.list_length_le_of_inj_mem pick hX0_nd
        · intro x hx
          obtain ⟨s, hs_mem, hp_eq, _⟩ := hsens x hx
          have hs_lt := ((evalAtIdx_andGate hwf htop_len hg x).2 s hs_mem).1
          rw [hp_eq, List.mem_range]
          exact Nat.lt_trans hs_lt htop_len
        · intro x₁ hx1 x₂ hx2 heq
          obtain ⟨s₁, hs1_mem, hp1, h1_v, h1_f⟩ := hsens x₁ hx1
          obtain ⟨s₂, hs2_mem, hp2, h2_v, h2_f⟩ := hsens x₂ hx2
          have hs_eq : s₁ = s₂ := by rw [← hp1, ← hp2, heq]
          subst hs_eq
          have hs_info := (evalAtIdx_andGate hwf htop_len hg x₁).2 s₁ hs1_mem
          have hs_d1 : gateDepthAt C s₁ ≤ 1 := by
            have : gateDepthAt C s₁ + 1 ≤ gateDepthAt C top := hs_info.2
            omega
          exact depth1_sensitive_unique hwf hpure hn (Nat.lt_trans hs_info.1 htop_len)
            hs_d1 (mem_parityWords_iff.mp hx1).1 (mem_parityWords_iff.mp hx2).1
            false ⟨h1_v, h1_f⟩ ⟨h2_v, h2_f⟩
      rw [PNP.AC0ParityLowerBound.parityWords_length (by omega), List.length_range] at hle
      exact hle
  | orGate srcs =>
      let X0 := PNP.AC0ParityLowerBound.parityWords (!fl) n
      have hX0_nd : X0.Nodup := (PNP.ConstructiveKarpLipton.wordsOfLen_nodup n).filter _
      let pick : Word → Nat := fun x => (srcs.find? (evalAtIdx C x)).getD C.gates.length
      have hsens : ∀ x ∈ X0, ∃ s ∈ srcs,
          pick x = s ∧ evalAtIdx C x s = true ∧ ∀ j < n, evalAtIdx C (flipBit x j) s = false := by
        intro x hx
        rcases mem_parityWords_iff.mp hx with ⟨hx_len, hx_par⟩
        have hx_mem : x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n :=
          (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mpr hx_len
        have hxt := htop_par x hx_mem
        rw [hx_par, (evalAtIdx_orGate hwf htop_len hg x).1] at hxt
        have htrue : srcs.any (evalAtIdx C x) = true := by
          rw [hxt, xor_not_self]
        cases hf : srcs.find? (evalAtIdx C x) with
        | none =>
            obtain ⟨s, hs, hst⟩ := List.any_eq_true.mp htrue
            exact absurd hst (List.find?_eq_none.mp hf s hs)
        | some s =>
            have hs_mem := List.mem_of_find?_eq_some hf
            have hs_val : evalAtIdx C x s = true := List.find?_some hf
            refine ⟨s, hs_mem, by simp only [pick, hf, Option.getD_some], hs_val, fun j hj => ?_⟩
            have hfj_mem : flipBit x j ∈ PNP.ConstructiveKarpLipton.wordsOfLen n :=
              (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n _).mpr ((flipBit_length x j).trans hx_len)
            have hft := htop_par (flipBit x j) hfj_mem
            rw [parityWord_flipBit (hx_len ▸ hj), hx_par] at hft
            have hfalse : evalAtIdx C (flipBit x j) top = false := by
              rw [hft, xor_not_not_self]
            rw [(evalAtIdx_orGate hwf htop_len hg (flipBit x j)).1] at hfalse
            cases hs2 : evalAtIdx C (flipBit x j) s
            · rfl
            · have : srcs.any (evalAtIdx C (flipBit x j)) = true :=
                List.any_eq_true.mpr ⟨s, hs_mem, hs2⟩
              rw [this] at hfalse; cases hfalse
      have hle : X0.length ≤ (List.range C.gates.length).length := by
        apply PNP.AC0ParityLowerBound.list_length_le_of_inj_mem pick hX0_nd
        · intro x hx
          obtain ⟨s, hs_mem, hp_eq, _⟩ := hsens x hx
          have hs_lt := ((evalAtIdx_orGate hwf htop_len hg x).2 s hs_mem).1
          rw [hp_eq, List.mem_range]
          exact Nat.lt_trans hs_lt htop_len
        · intro x₁ hx1 x₂ hx2 heq
          obtain ⟨s₁, hs1_mem, hp1, h1_v, h1_f⟩ := hsens x₁ hx1
          obtain ⟨s₂, hs2_mem, hp2, h2_v, h2_f⟩ := hsens x₂ hx2
          have hs_eq : s₁ = s₂ := by rw [← hp1, ← hp2, heq]
          subst hs_eq
          have hs_info := (evalAtIdx_orGate hwf htop_len hg x₁).2 s₁ hs1_mem
          have hs_d1 : gateDepthAt C s₁ ≤ 1 := by
            have : gateDepthAt C s₁ + 1 ≤ gateDepthAt C top := hs_info.2
            omega
          exact depth1_sensitive_unique hwf hpure hn (Nat.lt_trans hs_info.1 htop_len)
            hs_d1 (mem_parityWords_iff.mp hx1).1 (mem_parityWords_iff.mp hx2).1
            true ⟨h1_v, h1_f⟩ ⟨h2_v, h2_f⟩
      rw [PNP.AC0ParityLowerBound.parityWords_length (by omega), List.length_range] at hle
      exact hle

/-! ### Arbitrary Constant-Depth Top-Down `AC^0` Parity Lower Bound (`Korten Theorem 1`) -/

private theorem count_wordsBase_coord_nonzero (M n j : Nat) (hM : 1 ≤ M) (hj : j < n) :
    ((wordsBase M n).filter (fun f => decide (f.getD j 0 ≠ 0))).length =
      (M - 1) * M ^ (n - 1) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
      simp only [wordsBase, List.filter_flatMap]
      cases j with
      | zero =>
          have hstep : ∀ k ≤ M,
              ((List.range k).flatMap (fun c =>
                ((wordsBase M n).map (c :: ·)).filter (fun f => decide (f.getD 0 0 ≠ 0)))).length =
              if k = 0 then 0 else (k - 1) * M ^ n := by
            intro k hk
            induction k with
            | zero => simp only [List.range_zero, List.flatMap_nil, List.length_nil, ↓reduceIte]
            | succ k ihk =>
                rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
                  list_filter_map_count, ihk (Nat.le_of_lt hk)]
                cases k with
                | zero =>
                    have hempty : (wordsBase M n).filter (fun f => decide ((0 :: f).getD 0 0 ≠ 0)) = [] :=
                      list_filter_nil_of_forall_false _ _ (fun _ _ => rfl)
                    have hf0 : (0 + 1 = 0) = False := eq_false (Nat.succ_ne_zero 0)
                    rw [hempty]
                    simp only [List.length_nil, hf0, ↓reduceIte, Nat.add_zero, Nat.sub_self, Nat.zero_mul]
                | succ k' =>
                    have hfilt : (wordsBase M n).filter (fun f => decide (((k' + 1) :: f).getD 0 0 ≠ 0)) =
                        wordsBase M n := by
                      apply List.filter_eq_self.mpr; intro _ _
                      exact decide_eq_true (Nat.succ_ne_zero k')
                    rw [hfilt, wordsBase_length]
                    have hf1 : (k' + 1 = 0) = False := eq_false (Nat.succ_ne_zero k')
                    have hf2 : (k' + 1 + 1 = 0) = False := eq_false (Nat.succ_ne_zero (k' + 1))
                    simp only [hf1, hf2, ↓reduceIte, Nat.succ_sub_one, Nat.succ_mul]
          rw [hstep M (Nat.le_refl M), ite_eq_right_iff.mpr (fun h => absurd h (by omega : M ≠ 0))]
          simp only [Nat.add_sub_cancel]
      | succ j' =>
          have hj' : j' < n := by omega
          have hstep : ∀ k ≤ M,
              ((List.range k).flatMap (fun c =>
                ((wordsBase M n).map (c :: ·)).filter (fun f => decide (f.getD (j' + 1) 0 ≠ 0)))).length =
              k * ((M - 1) * M ^ (n - 1)) := by
            intro k hk
            induction k with
            | zero => simp only [List.range_zero, List.flatMap_nil, List.length_nil, Nat.zero_mul]
            | succ k ihk =>
                rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
                  list_filter_map_count, ihk (Nat.le_of_lt hk)]
                have hfilt : ((wordsBase M n).filter (fun f => decide ((k :: f).getD (j' + 1) 0 ≠ 0))).length =
                    (M - 1) * M ^ (n - 1) := by
                  simpa only [List.getD_cons_succ] using ih j' hj'
                rw [hfilt, Nat.succ_mul]
          rw [hstep M (Nat.le_refl M), Nat.succ_sub_one]
          have hn1 : n = (n - 1) + 1 := by omega
          conv_rhs => rw [hn1, Nat.pow_succ]
          ac_rfl

private theorem count_wordsBase_all_nonzero (M n : Nat) (hM : 1 ≤ M) :
    ((wordsBase M n).filter (fun f => f.all (fun a => decide (a ≠ 0)))).length = (M - 1) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [wordsBase, List.filter_flatMap]
      have hstep : ∀ k ≤ M,
          ((List.range k).flatMap (fun c =>
            ((wordsBase M n).map (c :: ·)).filter (fun f => f.all (fun a => decide (a ≠ 0))))).length =
          if k = 0 then 0 else (k - 1) * (M - 1) ^ n := by
        intro k hk
        induction k with
        | zero => simp only [List.range_zero, List.flatMap_nil, List.length_nil, ↓reduceIte]
        | succ k ihk =>
            rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
              list_filter_map_count, ihk (Nat.le_of_lt hk)]
            cases k with
            | zero =>
                have hempty : (wordsBase M n).filter (fun f => (0 :: f).all (fun a => decide (a ≠ 0))) = [] :=
                  list_filter_nil_of_forall_false _ _ (fun _ _ => rfl)
                have hf0 : (0 + 1 = 0) = False := eq_false (Nat.succ_ne_zero 0)
                rw [hempty]
                simp only [List.length_nil, hf0, ↓reduceIte, Nat.add_zero, Nat.sub_self, Nat.zero_mul]
            | succ k' =>
                have hfilt : ((wordsBase M n).filter (fun f => ((k' + 1) :: f).all (fun a => decide (a ≠ 0)))).length =
                    (M - 1) ^ n := by
                  have hnz : decide (k' + 1 ≠ 0) = true := decide_eq_true (Nat.succ_ne_zero k')
                  simpa only [List.all_cons, hnz, Bool.true_and] using ih
                rw [hfilt]
                have hf1 : (k' + 1 = 0) = False := eq_false (Nat.succ_ne_zero k')
                have hf2 : (k' + 1 + 1 = 0) = False := eq_false (Nat.succ_ne_zero (k' + 1))
                simp only [hf1, hf2, ↓reduceIte, Nat.succ_sub_one, Nat.succ_mul]
      rw [hstep M (Nat.le_refl M), ite_eq_right_iff.mpr (fun h => absurd h (by omega : M ≠ 0)),
        Nat.pow_succ']

private theorem exists_mem_both_filter_of_length_add_gt {α : Type} (l : List α) (p q : α → Bool)
    (h : l.length < (l.filter p).length + (l.filter q).length) :
    ∃ a ∈ l, p a = true ∧ q a = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
      simp only [List.filter_cons, List.length_cons] at h
      cases hp : p a <;> cases hq : q a
      · simp only [hp, hq, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨b, hb, hpb, hqb⟩ := ih (by omega)
        exact ⟨b, List.mem_cons_of_mem a hb, hpb, hqb⟩
      · simp only [hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons] at h
        obtain ⟨b, hb, hpb, hqb⟩ := ih (by omega)
        exact ⟨b, List.mem_cons_of_mem a hb, hpb, hqb⟩
      · simp only [hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons] at h
        obtain ⟨b, hb, hpb, hqb⟩ := ih (by omega)
        exact ⟨b, List.mem_cons_of_mem a hb, hpb, hqb⟩
      · exact ⟨a, List.mem_cons_self, hp, hq⟩

private theorem maskOfSample_getD_eq_false {f : List Nat} {j : Nat}
    (hf : j < f.length) (hnz : f.getD j 0 ≠ 0) :
    (maskOfSample f).getD j false = false := by
  induction f generalizing j with
  | nil => simp only [List.length_nil] at hf; omega
  | cons c f ih =>
      cases j with
      | zero => simp only [maskOfSample, List.map_cons, List.getD_cons_zero, decide_eq_false_iff_not]; exact hnz
      | succ j' =>
          simp only [List.length_cons] at hf
          have hj' : j' < f.length := Nat.lt_of_succ_lt_succ hf
          simpa only [maskOfSample, List.map_cons, List.getD_cons_succ] using
            ih hj' (by simpa only [List.getD_cons_succ] using hnz)

private theorem maskOfSample_getD_eq_true {f : List Nat} {j : Nat}
    (hf : j < f.length) (hz : f.getD j 0 = 0) :
    (maskOfSample f).getD j false = true := by
  induction f generalizing j with
  | nil => simp only [List.length_nil] at hf; omega
  | cons c f ih =>
      cases j with
      | zero => simp only [maskOfSample, List.map_cons, List.getD_cons_zero, decide_eq_true_eq]; exact hz
      | succ j' =>
          simp only [List.length_cons] at hf
          have hj' : j' < f.length := Nat.lt_of_succ_lt_succ hf
          simpa only [maskOfSample, List.map_cons, List.getD_cons_succ] using
            ih hj' (by simpa only [List.getD_cons_succ] using hz)

private theorem agreeOutside_getD_eq {x y P : Word} {j : Nat}
    (hx : j < x.length) (hy : j < y.length) (hP : j < P.length)
    (hag : agreeOutside x y P = true) (hPf : P.getD j false = false) :
    x.getD j false = y.getD j false := by
  induction x generalizing y P j with
  | nil => simp only [List.length_nil] at hx; omega
  | cons a xs ih =>
      cases y with
      | nil => simp only [List.length_nil] at hy; omega
      | cons b ys =>
          cases P with
          | nil => simp only [List.length_nil] at hP; omega
          | cons p ps =>
              cases j with
              | zero =>
                  have hp0 : p = false := by simpa only [List.getD_cons_zero] using hPf
                  subst hp0
                  simp only [agreeOutside, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hag
                  exact hag.1
              | succ j' =>
                  simp only [agreeOutside, Bool.and_eq_true] at hag
                  simp only [List.length_cons] at hx hy hP
                  exact ih (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)
                    (Nat.lt_of_succ_lt_succ hP) hag.2 (by simpa only [List.getD_cons_succ] using hPf)

private theorem isMLimit_not_separated_at {n M j : Nat} (hM : 2 ≤ M) (hj : j < n)
    {Y : List Word} {x : Word} (hx : x.length = n) (hY : ∀ y ∈ Y, y.length = n)
    (hLim : IsMLimit n M Y x) :
    ∃ y ∈ Y, y.getD j false = x.getD j false := by
  let hitF := (wordsBase M n).filter (fun f => Y.any (agreeOutside x · (maskOfSample f)))
  let nzF := (wordsBase M n).filter (fun f => decide (f.getD j 0 ≠ 0))
  have hhit : 3 * M ^ n ≤ 4 * hitF.length := by
    simp only [IsMLimit, isMLimitBool, decide_eq_true_eq] at hLim
    exact hLim
  have hnz : nzF.length = (M - 1) * M ^ (n - 1) :=
    count_wordsBase_coord_nonzero M n j (by omega) hj
  have hnz2 : M ^ n ≤ 2 * nzF.length := by
    rw [hnz]
    have hn1 : n = (n - 1) + 1 := by omega
    have h2m : M ≤ 2 * (M - 1) := by omega
    calc
      M ^ n = M * M ^ (n - 1) := by conv_lhs => rw [hn1, Nat.pow_succ, Nat.mul_comm]
      _ ≤ 2 * (M - 1) * M ^ (n - 1) := Nat.mul_le_mul_right _ h2m
      _ = 2 * ((M - 1) * M ^ (n - 1)) := by ac_rfl
  have hgt : (wordsBase M n).length < hitF.length + nzF.length := by
    rw [wordsBase_length]
    have hpos : 0 < M ^ n := Nat.pow_pos (by omega)
    omega
  obtain ⟨f, hf_mem, hf_hit, hf_nz⟩ := exists_mem_both_filter_of_length_add_gt _ _ _ hgt
  have hf_len : f.length = n := ((mem_wordsBase_iff M n f).mp hf_mem).1
  obtain ⟨y, hy_mem, hy_ag⟩ := List.any_eq_true.mp hf_hit
  have hy_len : y.length = n := hY y hy_mem
  have hPf : (maskOfSample f).getD j false = false :=
    maskOfSample_getD_eq_false (hf_len ▸ hj) (by simpa only [decide_eq_true_eq] using hf_nz)
  have hPf_len : j < (maskOfSample f).length := by
    simp only [maskOfSample, List.length_map, hf_len, hj]
  have heq := agreeOutside_getD_eq (hx ▸ hj) (hy_len ▸ hj) hPf_len hy_ag hPf
  exact ⟨y, hy_mem, heq.symm⟩

private theorem isMLimit_mono_le {n M' M : Nat} (hM' : 1 ≤ M') (hle : M' ≤ M)
    {Y : List Word} {x : Word} (hLim : IsMLimit n M Y x) :
    IsMLimit n M' Y x := by
  have hM : 1 ≤ M := Nat.le_trans hM' hle
  let A : Word → Bool := fun P => !(Y.any (agreeOutside x · P))
  have hA_dc : IsDownwardClosed n A := by
    intro P Q _ _ hsub hAQ
    cases hAP : A P
    · exfalso
      have hPT : Y.any (agreeOutside x · P) = true := by
        dsimp only [A] at hAP
        cases h : Y.any (agreeOutside x · P)
        · rw [h] at hAP; cases hAP
        · rfl
      obtain ⟨y, hy, hag⟩ := List.any_eq_true.mp hPT
      have hQT : Y.any (agreeOutside x · Q) = true :=
        List.any_eq_true.mpr ⟨y, hy, agreeOutside_subMask hsub hag⟩
      dsimp only [A] at hAQ
      rw [hQT] at hAQ
      cases hAQ
    · rfl
  have hcmp : (M' - 1) * 1 ≤ (M - 1) * 1 := by omega
  have hcoup := weightedCount_coupling (M' - 1) 1 (M - 1) 1 n A hA_dc hcmp
  have hm' : (M' - 1) + 1 = M' := by omega
  have hm : (M - 1) + 1 = M := by omega
  rw [hm', hm, weightedCount_eq_wordsBase_count M' n hM' A,
    weightedCount_eq_wordsBase_count M n hM A] at hcoup
  have hpartM := list_length_filter_add_not (wordsBase M n) (fun f => Y.any (agreeOutside x · (maskOfSample f)))
  have hpartM' := list_length_filter_add_not (wordsBase M' n) (fun f => Y.any (agreeOutside x · (maskOfSample f)))
  rw [wordsBase_length] at hpartM hpartM'
  have hgoodM : 3 * M ^ n ≤ 4 * ((wordsBase M n).filter (fun f => Y.any (agreeOutside x · (maskOfSample f)))).length := by
    simp only [IsMLimit, isMLimitBool, decide_eq_true_eq] at hLim
    exact hLim
  have hbadM : 4 * ((wordsBase M n).filter (fun f => A (maskOfSample f))).length ≤ M ^ n := by
    dsimp only [A]
    omega
  have hbadM'_mul : M ^ n * (4 * ((wordsBase M' n).filter (fun f => A (maskOfSample f))).length) ≤
      M ^ n * M' ^ n := by
    calc
      M ^ n * (4 * ((wordsBase M' n).filter (fun f => A (maskOfSample f))).length)
        = 4 * (M ^ n * ((wordsBase M' n).filter (fun f => A (maskOfSample f))).length) := by ac_rfl
      _ ≤ 4 * (M' ^ n * ((wordsBase M n).filter (fun f => A (maskOfSample f))).length) :=
          Nat.mul_le_mul_left 4 hcoup
      _ = M' ^ n * (4 * ((wordsBase M n).filter (fun f => A (maskOfSample f))).length) := by ac_rfl
      _ ≤ M' ^ n * M ^ n := Nat.mul_le_mul_left _ hbadM
      _ = M ^ n * M' ^ n := Nat.mul_comm _ _
  have hbadM' : 4 * ((wordsBase M' n).filter (fun f => A (maskOfSample f))).length ≤ M' ^ n :=
    Nat.le_of_mul_le_mul_left hbadM'_mul (Nat.pow_pos (by omega : 0 < M))
  dsimp only [A] at hbadM'
  simp only [IsMLimit, isMLimitBool, decide_eq_true_eq]
  omega

private theorem pow_add_one_ge_double_pred (M : Nat) (hM : 2 ≤ M) :
    2 * (M - 1) ^ M ≤ M ^ M := by
  have hb : (M - 1) ^ M + M * (M - 1) ^ (M - 1) ≤ M ^ M := by
    have h1 := binSum_mono 1 (M - 1) M (Nat.le_trans (by decide : 1 ≤ 2) hM)
    rw [binSum_eq_pow, Nat.add_sub_cancel' (Nat.le_trans (by decide) hM)] at h1
    simpa only [binSum, Nat.zero_add, nat_choose_one_right, Nat.pow_one, Nat.mul_one] using h1
  have hp : (M - 1) ^ M = (M - 1) ^ (M - 1) * (M - 1) := by
    have hm1 : M = (M - 1) + 1 := by omega
    calc (M - 1) ^ M = (M - 1) ^ ((M - 1) + 1) := congrArg ((M - 1) ^ ·) hm1
      _ = (M - 1) ^ (M - 1) * (M - 1) := Nat.pow_succ _ _
  have hmul : 2 * (M - 1) ^ M ≤ (M - 1) ^ M + M * (M - 1) ^ (M - 1) := by
    calc 2 * (M - 1) ^ M = (2 * (M - 1)) * (M - 1) ^ (M - 1) := by rw [hp]; ac_rfl
      _ ≤ ((M - 1) + M) * (M - 1) ^ (M - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = (M - 1) ^ M + M * (M - 1) ^ (M - 1) := by rw [Nat.add_mul, Nat.mul_comm (M - 1), ← hp]
  exact Nat.le_trans hmul hb

private theorem agreeOutside_flipBit_of_zero {x : Word} {f : List Nat} {j : Nat}
    (hx : x.length = f.length) (hj : j < f.length) (hz : f.getD j 0 = 0) :
    agreeOutside x (flipBit x j) (maskOfSample f) = true := by
  induction x generalizing f j with
  | nil =>
      simp only [List.length_nil] at hx
      rw [← hx] at hj
      exact absurd hj (Nat.not_lt_zero _)
  | cons b xs ih =>
      cases f with
      | nil => simp only [List.length_nil, List.length_cons] at hx; cases hx
      | cons c f' =>
          simp only [List.length_cons] at hx
          have hx' : xs.length = f'.length := Nat.succ.inj hx
          cases j with
          | zero =>
              have hc : c = 0 := by simpa only [List.getD_cons_zero] using hz
              subst hc
              simp only [flipBit, maskOfSample, List.map_cons, decide_true, agreeOutside,
                Bool.true_or, Bool.true_and]
              exact agreeOutside_refl xs (maskOfSample f')
          | succ j' =>
              simp only [List.length_cons] at hj
              have hj' : j' < f'.length := Nat.lt_of_succ_lt_succ hj
              have hz' : f'.getD j' 0 = 0 := by simpa only [List.getD_cons_succ] using hz
              simp only [flipBit, maskOfSample, List.map_cons, agreeOutside]
              cases decide (c = 0) <;> cases b <;> exact ih hx' hj' hz'

private theorem exists_getD_zero_of_not_all_ne {f : List Nat} {n : Nat}
    (hf : f.length = n) (hnot : ¬f.all (fun a => decide (a ≠ 0)) = true) :
    ∃ j < n, f.getD j 0 = 0 := by
  induction f generalizing n with
  | nil => exact absurd rfl hnot
  | cons c f' ih =>
      cases n with
      | zero => cases hf
      | succ n' =>
          cases c with
          | zero => exact ⟨0, Nat.zero_lt_succ n', rfl⟩
          | succ c' =>
              have hne : decide (c' + 1 ≠ 0) = true := decide_eq_true (Nat.succ_ne_zero c')
              simp only [List.all_cons, hne, Bool.true_and] at hnot
              obtain ⟨j', hj', hzj'⟩ := ih (Nat.succ.inj hf) hnot
              exact ⟨j' + 1, Nat.succ_lt_succ hj', hzj'⟩

private theorem wordsBase_nodup (M n : Nat) : (wordsBase M n).Nodup := by
  induction n with
  | zero => simp only [wordsBase]; exact List.nodup_singleton []
  | succ n ih =>
      unfold wordsBase
      rw [List.nodup_flatMap]
      refine ⟨fun c _ => ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      exact List.Pairwise.imp (fun {c₁ c₂} hne => by
        dsimp only [Function.onFun]
        rw [List.disjoint_iff_ne]
        intro u hu₁ v hu₂ heq
        rcases List.mem_map.mp hu₁ with ⟨g₁, _, rfl⟩
        rcases List.mem_map.mp hu₂ with ⟨g₂, _, rfl⟩
        exact hne (List.cons.inj heq).1) (list_nodup_range M)

/-- For `2 ≤ M` and `2 * M ≤ n`, every length-`n` word of parity `b` is an `M`-limit of `parityWords (!b) n`. -/
theorem parityWords_isMLimit (n M : Nat) (hM2 : 2 ≤ M) (hMn : 2 * M ≤ n)
    (b : Bool) (x : Word) (hx : x.length = n) (hx_par : PNP.AC0ParityLowerBound.parityWord x = b) :
    IsMLimit n M (PNP.AC0ParityLowerBound.parityWords (!b) n) x := by
  have hpow2M : 4 * (M - 1) ^ (2 * M) ≤ M ^ (2 * M) := by
    have h1 := pow_add_one_ge_double_pred M hM2
    calc
      4 * (M - 1) ^ (2 * M) = (2 * (M - 1) ^ M) * (2 * (M - 1) ^ M) := by
          rw [Nat.two_mul M, Nat.pow_add, show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
      _ ≤ M ^ M * M ^ M := Nat.mul_le_mul h1 h1
      _ = M ^ (2 * M) := by rw [← Nat.pow_add, ← Nat.two_mul]
  have hpow_n : 4 * (M - 1) ^ n ≤ M ^ n := by
    have hsplit : n = 2 * M + (n - 2 * M) := by omega
    have hrest : (M - 1) ^ (n - 2 * M) ≤ M ^ (n - 2 * M) := Nat.pow_le_pow_left (by omega) _
    calc
      4 * (M - 1) ^ n = (4 * (M - 1) ^ (2 * M)) * (M - 1) ^ (n - 2 * M) := by
          conv_lhs => rw [hsplit, Nat.pow_add]
          ac_rfl
      _ ≤ M ^ (2 * M) * M ^ (n - 2 * M) := Nat.mul_le_mul hpow2M hrest
      _ = M ^ n := by rw [← Nat.pow_add, ← hsplit]
  let P := fun f : List Nat => (PNP.AC0ParityLowerBound.parityWords (!b) n).any (agreeOutside x · (maskOfSample f))
  have hbad_imp : ∀ f ∈ wordsBase M n, (!P f) = true → f.all (fun a => decide (a ≠ 0)) = true := by
    intro f hf hnot
    have hf_len : f.length = n := ((mem_wordsBase_iff M n f).mp hf).1
    cases hall : f.all (fun a => decide (a ≠ 0))
    · exfalso
      obtain ⟨j, hj, hzj⟩ := exists_getD_zero_of_not_all_ne hf_len (by rw [hall]; exact Bool.false_ne_true)
      let y := flipBit x j
      have hy_mem : y ∈ PNP.AC0ParityLowerBound.parityWords (!b) n := by
        rw [mem_parityWords_iff]
        exact ⟨(flipBit_length x j).trans hx, by rw [parityWord_flipBit (hx ▸ hj), hx_par]⟩
      have hy_ag : agreeOutside x y (maskOfSample f) = true :=
        agreeOutside_flipBit_of_zero (hx.trans hf_len.symm) (hf_len ▸ hj) hzj
      have hPT : P f = true := List.any_eq_true.mpr ⟨y, hy_mem, hy_ag⟩
      rw [hPT] at hnot
      cases hnot
    · rfl
  have hwb_nd : (wordsBase M n).Nodup := wordsBase_nodup M n
  have hbad_le : ((wordsBase M n).filter (fun f => !P f)).length ≤ (M - 1) ^ n := by
    rw [← count_wordsBase_all_nonzero M n (by omega)]
    apply PNP.AC0ParityLowerBound.list_length_le_of_inj_mem id (hwb_nd.filter _)
    · intro f hf
      rcases List.mem_filter.mp hf with ⟨hfm, hfn⟩
      exact List.mem_filter.mpr ⟨hfm, hbad_imp f hfm hfn⟩
    · exact fun _ _ _ _ h => h
  have hpart := list_length_filter_add_not (wordsBase M n) P
  rw [wordsBase_length] at hpart
  simp only [IsMLimit, isMLimitBool, decide_eq_true_eq]
  change 3 * M ^ n ≤ 4 * ((wordsBase M n).filter P).length
  omega

/-- Deficit threshold sequence `K_r` in Korten's top-down `AC^0` depth-`d` adversary. -/
def kortenK (ℓ : Nat) : Nat → Nat
  | 0 => ℓ + 10
  | r + 1 => 512 * (kortenK ℓ r + 10) ^ 2

/-- Shrinkage divisor `D_r = 128 * (K_r + 6)` at step `r`. -/
def kortenD (ℓ r : Nat) : Nat := 128 * (kortenK ℓ r + 6)

/-- Suffix product `∏_{j=0}^{rem-1} D_{r+j}` used to keep `M_r` an exact product down to `M_d ≥ 2`. -/
def kortenSuffixProdD (ℓ r : Nat) : Nat → Nat
  | 0 => 1
  | rem + 1 => kortenD ℓ r * kortenSuffixProdD ℓ (r + 1) rem

/-- Prefix product `∏_{j=0}^{r-1} D_j`. -/
def kortenProdD (ℓ : Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => kortenProdD ℓ r * kortenD ℓ r

/-- Lower bound `10 ≤ kortenK ℓ r` for every round `r`. -/
theorem kortenK_ge_ten (ℓ r : Nat) : 10 ≤ kortenK ℓ r := by
  induction r with
  | zero => dsimp only [kortenK]; omega
  | succ r ih =>
      simp only [kortenK]
      have : 400 ≤ (kortenK ℓ r + 10) ^ 2 := by
        have h20 : 20 ≤ kortenK ℓ r + 10 := by omega
        calc 400 = 20 ^ 2 := by decide
          _ ≤ (kortenK ℓ r + 10) ^ 2 := Nat.pow_le_pow_left h20 2
      omega

/-- Monotonicity `kortenK ℓ r ≤ kortenK ℓ (r + 1)` across rounds. -/
theorem kortenK_mono_step (ℓ r : Nat) : kortenK ℓ r ≤ kortenK ℓ (r + 1) := by
  simp only [kortenK]
  have h1 : kortenK ℓ r + 10 ≤ (kortenK ℓ r + 10) ^ 2 := by
    have hpos : 1 ≤ kortenK ℓ r + 10 := by omega
    calc kortenK ℓ r + 10 = (kortenK ℓ r + 10) * 1 := (Nat.mul_one _).symm
      _ ≤ (kortenK ℓ r + 10) * (kortenK ℓ r + 10) := Nat.mul_le_mul_left _ hpos
      _ = (kortenK ℓ r + 10) ^ 2 := (Nat.pow_two _).symm
  omega

/-- Every round threshold satisfies `kortenK ℓ 0 ≤ kortenK ℓ r`. -/
theorem kortenK_ge_zero (ℓ r : Nat) : kortenK ℓ 0 ≤ kortenK ℓ r := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih => exact Nat.le_trans ih (kortenK_mono_step ℓ r)

/-- Every suffix product `kortenSuffixProdD ℓ r rem` is positive (`≥ 1`). -/
theorem kortenSuffixProdD_pos (ℓ r rem : Nat) : 1 ≤ kortenSuffixProdD ℓ r rem := by
  induction rem generalizing r with
  | zero => exact Nat.le_refl 1
  | succ rem ih =>
      simp only [kortenSuffixProdD, kortenD]
      exact Nat.mul_pos (by omega) (ih (r + 1))

/-- At `r = 0`, `kortenSuffixProdD ℓ 0 d` equals `kortenProdD ℓ d`. -/
theorem kortenSuffixProdD_zero_eq (ℓ d : Nat) : kortenSuffixProdD ℓ 0 d = kortenProdD ℓ d := by
  have hgen : ∀ r, kortenProdD ℓ r * kortenSuffixProdD ℓ r d = kortenProdD ℓ (r + d) := by
    induction d with
    | zero => intro r; dsimp only [kortenSuffixProdD]; rw [Nat.mul_one, Nat.add_zero]
    | succ d ih =>
        intro r
        simp only [kortenSuffixProdD, ← Nat.mul_assoc]
        rw [show kortenProdD ℓ r * kortenD ℓ r = kortenProdD ℓ (r + 1) from rfl, ih (r + 1)]
        congr 1; omega
  have h0 := hgen 0
  dsimp only [kortenProdD] at h0
  rw [Nat.one_mul, Nat.zero_add] at h0
  exact h0

/-- Doubly-exponential upper bound `522 * (kortenK ℓ r + 10) ≤ (2048 * (ℓ + 10)) ^ (2 ^ r)`. -/
theorem kortenK_bound (ℓ r : Nat) :
    522 * (kortenK ℓ r + 10) ≤ (2048 * (ℓ + 10)) ^ (2 ^ r) := by
  let B := 2048 * (ℓ + 10)
  induction r with
  | zero =>
      simp only [kortenK, Nat.pow_zero, Nat.pow_one]
      omega
  | succ r ih =>
      have hK := kortenK_ge_ten ℓ r
      have hstep : 522 * (kortenK ℓ (r + 1) + 10) ≤ (522 * (kortenK ℓ r + 10)) ^ 2 := by
        simp only [kortenK]
        have hsq : 10 ≤ 10 * (kortenK ℓ r + 10) ^ 2 := by
          have : 1 ≤ (kortenK ℓ r + 10) ^ 2 := Nat.pow_pos (by omega)
          omega
        calc
          522 * (512 * (kortenK ℓ r + 10) ^ 2 + 10)
            ≤ 522 * (512 * (kortenK ℓ r + 10) ^ 2 + 10 * (kortenK ℓ r + 10) ^ 2) := by omega
          _ = 522 * (522 * (kortenK ℓ r + 10) ^ 2) := by
              congr 1; rw [← Nat.add_mul]
          _ = (522 * (kortenK ℓ r + 10)) ^ 2 := by
              rw [Nat.pow_two, Nat.mul_pow]
              rw [Nat.pow_two, Nat.pow_two]; ac_rfl
      calc
        522 * (kortenK ℓ (r + 1) + 10) ≤ (522 * (kortenK ℓ r + 10)) ^ 2 := hstep
        _ ≤ (B ^ (2 ^ r)) ^ 2 := Nat.pow_le_pow_left ih 2
        _ = B ^ (2 ^ (r + 1)) := by rw [← Nat.pow_mul, Nat.pow_succ]

/-- Upper bound `8 * kortenProdD ℓ d ≤ (2048 * (ℓ + 10)) ^ (2 ^ d)` controlling the depth-`d` threshold `n`. -/
theorem eight_mul_kortenProdD_le (ℓ d : Nat) :
    8 * kortenProdD ℓ d ≤ (2048 * (ℓ + 10)) ^ (2 ^ d) := by
  let B := 2048 * (ℓ + 10)
  have hprod : ∀ r, kortenProdD ℓ r ≤ B ^ (2 ^ r - 1) := by
    intro r
    induction r with
    | zero =>
        simp only [kortenProdD, Nat.pow_zero, Nat.sub_self]
        exact Nat.le_refl 1
    | succ r ih =>
        have hDr : kortenD ℓ r ≤ B ^ (2 ^ r) := by
          have hD : kortenD ℓ r ≤ 522 * (kortenK ℓ r + 10) := by dsimp only [kortenD]; omega
          exact Nat.le_trans hD (kortenK_bound ℓ r)
        have hp1 : 1 ≤ 2 ^ r := Nat.pow_pos (by decide)
        have hexp : (2 ^ r - 1) + 2 ^ r = 2 ^ (r + 1) - 1 := by
          rw [Nat.pow_succ]; omega
        calc
          kortenProdD ℓ (r + 1) = kortenProdD ℓ r * kortenD ℓ r := rfl
          _ ≤ B ^ (2 ^ r - 1) * B ^ (2 ^ r) := Nat.mul_le_mul ih hDr
          _ = B ^ (2 ^ (r + 1) - 1) := by rw [← Nat.pow_add, hexp]
  have hB8 : 8 ≤ B := by simp only [B]; omega
  have hp1 : 1 ≤ 2 ^ d := Nat.pow_pos (by decide)
  have hexp : 1 + (2 ^ d - 1) = 2 ^ d := by omega
  calc
    8 * kortenProdD ℓ d ≤ B * B ^ (2 ^ d - 1) := Nat.mul_le_mul hB8 (hprod d)
    _ = B ^ 1 * B ^ (2 ^ d - 1) := by rw [Nat.pow_one]
    _ = B ^ (2 ^ d) := by rw [← Nat.pow_add, hexp]

/-- Symmetric Korten adversary invariant on rectangle `X × Y`:
both sides have size `≥ 2 ^ (n - k)` and one side consists of `M`-limits of the other. -/
def SymmetricLimitInv (n k M : Nat) (X Y : List Word) : Prop :=
  X.Nodup ∧ Y.Nodup ∧
  (∀ x ∈ X, x.length = n) ∧ (∀ y ∈ Y, y.length = n) ∧
  2 ^ n ≤ 2 ^ k * X.length ∧ 2 ^ n ≤ 2 ^ k * Y.length ∧
  ((∀ x ∈ X, IsMLimit n M Y x) ∨ (∀ y ∈ Y, IsMLimit n M X y))

/-- Symmetry of `SymmetricLimitInv` upon swapping `X` and `Y`. -/
theorem SymmetricLimitInv.symm {n k M : Nat} {X Y : List Word}
    (h : SymmetricLimitInv n k M X Y) : SymmetricLimitInv n k M Y X :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.symm⟩

private def natDedup : List Nat → List Nat
  | [] => []
  | a :: xs =>
      let ys := natDedup xs
      if ys.any (Nat.beq · a) then ys else a :: ys

private theorem natDedup_nodup (xs : List Nat) : (natDedup xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
      dsimp only [natDedup]
      cases hany : (natDedup xs).any (Nat.beq · a)
      · exact List.nodup_cons.mpr ⟨(fun hmem => by
          have h1 : (natDedup xs).any (Nat.beq · a) = true := List.any_eq_true.mpr ⟨a, hmem, Nat.beq_refl a⟩
          rw [h1] at hany; cases hany), ih⟩
      · exact ih

private theorem mem_natDedup_iff {a : Nat} {xs : List Nat} : a ∈ natDedup xs ↔ a ∈ xs := by
  induction xs with
  | nil => exact Iff.rfl
  | cons b xs ih =>
      dsimp only [natDedup]
      cases hany : (natDedup xs).any (Nat.beq · b)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      · simp only [↓reduceIte, List.mem_cons]
        refine ⟨fun h => Or.inr (ih.mp h), fun h => h.elim (fun he => ?_) ih.mpr⟩
        subst he; obtain ⟨c, hc, hcb⟩ := List.any_eq_true.mp hany
        exact Nat.eq_of_beq_eq_true hcb ▸ hc

private theorem pigeonhole_filter_exists {n k ℓ bound : Nat} {X : List Word}
    (hX : 2 ^ n ≤ 2 ^ k * X.length) (hbound : bound ≤ 2 ^ ℓ)
    {srcs : List Nat} (hnd : srcs.Nodup) (hlt : ∀ s ∈ srcs, s < bound)
    (P : Nat → Word → Bool) (hcov : ∀ x ∈ X, ∃ s ∈ srcs, P s x = true) :
    ∃ s ∈ srcs, 2 ^ n ≤ 2 ^ (k + ℓ) * (X.filter (P s)).length := by
  have hsrcs_le : srcs.length ≤ 2 ^ ℓ := by
    have hr := PNP.AC0ParityLowerBound.list_length_le_of_inj_mem id hnd
      (fun s hs => List.mem_range.mpr (hlt s hs)) (fun _ _ _ _ h => h)
    rw [List.length_range] at hr
    exact Nat.le_trans hr hbound
  have hsum_cov : X.length ≤ (srcs.map (fun s => (X.filter (P s)).length)).sum := by
    clear hX hbound hnd hlt hsrcs_le
    induction X with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
        have hxs := ih (fun z hz => hcov z (List.mem_cons_of_mem x hz))
        obtain ⟨s0, hs0_mem, hs0_P⟩ := hcov x List.mem_cons_self
        have hstep : (srcs.map (fun s => (xs.filter (P s)).length)).sum + 1 ≤
            (srcs.map (fun s => ((x :: xs).filter (P s)).length)).sum := by
          clear ih hxs hcov
          induction srcs with
          | nil => cases hs0_mem
          | cons s srcs ihs =>
              simp only [List.map_cons, List.sum_cons, List.filter_cons]
              rcases List.mem_cons.mp hs0_mem with rfl | hrest
              · rw [hs0_P]
                simp only [↓reduceIte, List.length_cons]
                have hle : (srcs.map (fun t => (xs.filter (P t)).length)).sum ≤
                    (srcs.map (fun t => (if P t x = true then x :: xs.filter (P t) else xs.filter (P t)).length)).sum := by
                  apply list_sum_map_le srcs
                  intro t _
                  cases P t x
                  · exact Nat.le_refl _
                  · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
                    exact Nat.le_succ _
                omega
              · have ihs' := ihs hrest
                simp only [List.filter_cons] at ihs'
                cases hPs : P s x with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    omega
                | true =>
                    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
                    simp only [List.length_cons]
                    omega
        simp only [List.length_cons]
        omega
  have hXpos : 1 ≤ X.length := by
    have h2n : 1 ≤ 2 ^ n := Nat.pow_pos (by decide)
    cases X with
    | nil => simp only [List.length_nil, Nat.mul_zero] at hX; omega
    | cons _ _ => rw [List.length_cons]; exact Nat.succ_pos _
  have hsrcs_ne : srcs ≠ [] := by
    intro he
    rw [he] at hsum_cov
    simp only [List.map_nil, List.sum_nil] at hsum_cov
    omega
  have hpick : ∃ s ∈ srcs, X.length ≤ srcs.length * (X.filter (P s)).length := by
    cases hany : srcs.any (fun s => decide (X.length ≤ srcs.length * (X.filter (P s)).length)) with
    | true =>
        obtain ⟨s, hs, hdec⟩ := List.any_eq_true.mp hany
        exact ⟨s, hs, of_decide_eq_true hdec⟩
    | false =>
        exfalso
        have hlt_all : ∀ s ∈ srcs, srcs.length * (X.filter (P s)).length ≤ X.length - 1 := by
          intro s hs
          have hnot : ¬ (X.length ≤ srcs.length * (X.filter (P s)).length) := by
            intro hle
            have h1 : srcs.any (fun s => decide (X.length ≤ srcs.length * (X.filter (P s)).length)) = true :=
              List.any_eq_true.mpr ⟨s, hs, decide_eq_true hle⟩
            rw [h1] at hany; cases hany
          have hlt : srcs.length * (X.filter (P s)).length < X.length := Nat.lt_of_not_ge hnot
          omega
        have hsum_le := list_sum_map_le_const srcs.length (X.length - 1) srcs
          (fun s => (X.filter (P s)).length) hlt_all
        have hpos_srcs : 1 ≤ srcs.length := by
          cases srcs with
          | nil => exact absurd rfl hsrcs_ne
          | cons _ _ => rw [List.length_cons]; exact Nat.succ_pos _
        have hmul_cov : srcs.length * X.length ≤
            srcs.length * (srcs.map (fun s => (X.filter (P s)).length)).sum :=
          Nat.mul_le_mul_left srcs.length hsum_cov
        have hmul_lt : srcs.length * (X.length - 1) < srcs.length * X.length :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
  obtain ⟨s, hs, hslen⟩ := hpick
  refine ⟨s, hs, ?_⟩
  have hxs : X.length ≤ 2 ^ ℓ * (X.filter (P s)).length :=
    Nat.le_trans hslen (Nat.mul_le_mul_right _ hsrcs_le)
  calc
    2 ^ n ≤ 2 ^ k * X.length := hX
    _ ≤ 2 ^ k * (2 ^ ℓ * (X.filter (P s)).length) := Nat.mul_le_mul_left _ hxs
    _ = 2 ^ (k + ℓ) * (X.filter (P s)).length := by rw [Nat.pow_add, Nat.mul_assoc]

private theorem korten_adversary_walk {n ℓ : Nat}
    (C : PNP.AC0ParityLowerBound.AC0Circuit)
    (hwf : C.WellFormed) (hpure : IsPureAC0 C) (hvc : C.varCount = n)
    (hsize : C.gates.length ≤ 2 ^ ℓ)
    (M_d : Nat) (hMd : 2 ≤ M_d) :
    ∀ (rem r idx : Nat) (X Y : List Word),
      idx < C.gates.length →
      gateDepthAt C idx ≤ rem →
      SymmetricLimitInv n (kortenK ℓ r) (M_d * kortenSuffixProdD ℓ r rem) X Y →
      n / (M_d * kortenSuffixProdD ℓ r rem) ≤ kortenK ℓ r →
      (∀ x ∈ X, evalAtIdx C x idx = false) →
      (∀ y ∈ Y, evalAtIdx C y idx = true) →
      False := by
  have nonempty_of_def : ∀ {k : Nat} {Z : List Word}, 2 ^ n ≤ 2 ^ k * Z.length → ∃ z, z ∈ Z := by
    intro k Z hDef
    cases Z with
    | nil =>
        rw [List.length_nil, Nat.mul_zero] at hDef
        exact False.elim (Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le (Nat.pow_pos Nat.zero_lt_two) hDef))
    | cons z _ => exact ⟨z, List.mem_cons_self⟩
  have prep_mirror : ∀ {r M_next : Nat} {A B : List Word},
      2 ≤ M_next →
      A.Nodup → B.Nodup → (∀ a ∈ A, a.length = n) → (∀ b ∈ B, b.length = n) →
      2 ^ n ≤ 2 ^ kortenK ℓ r * A.length → 2 ^ n ≤ 2 ^ kortenK ℓ r * B.length →
      n / (kortenD ℓ r * M_next) ≤ kortenK ℓ r →
      ((∀ a ∈ A, IsMLimit n (kortenD ℓ r * M_next) B a) ∨
       (∀ b ∈ B, IsMLimit n (kortenD ℓ r * M_next) A b)) →
      ∃ Acur : List Word,
        (∀ a ∈ Acur, a ∈ A) ∧ Acur.Nodup ∧
        2 ^ n ≤ 2 ^ (3 * kortenK ℓ r + 3) * Acur.length ∧
        (∀ a ∈ Acur, IsMLimit n M_next B a) := by
    intro r M_next A B hMn2 hA_nd hB_nd hA_len hB_len hDefA hDefB hdiv hLim
    have hD_pos : 1 ≤ kortenD ℓ r := by dsimp only [kortenD]; omega
    have hM_ge : M_next ≤ kortenD ℓ r * M_next := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right M_next hD_pos
    rcases hLim with hLA | hLB
    · refine ⟨A, fun _ h => h, hA_nd,
        Nat.le_trans hDefA (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))),
        fun a ha => isMLimit_mono_le (by omega) hM_ge (hLA a ha)⟩
    · have hK1 : 1 ≤ kortenK ℓ r := by have := kortenK_ge_ten ℓ r; omega
      obtain ⟨A', hA'sub, hA'nd, hA'def, hA'lim⟩ :=
        mirror_set_lemma n (kortenK ℓ r) M_next hK1 hMn2 B A hB_len hB_nd hA_len hA_nd hDefB hLB
      exact ⟨A', hA'sub, hA'nd,
        Nat.le_trans hA'def (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by dsimp only [kortenD] at hdiv; omega))),
        hA'lim⟩
  have hbase_fail : ∀ {k M idx : Nat} {X Y : List Word},
      2 ≤ M → (hidx : idx < C.gates.length) →
      SymmetricLimitInv n k M X Y →
      (∀ x ∈ X, evalAtIdx C x idx = false) → (∀ y ∈ Y, evalAtIdx C y idx = true) →
      (∀ b, C.gates[idx]'hidx = .const b → False) ∧ (∀ j, C.gates[idx]'hidx = .input j → False) := by
    intro k M idx X Y hM2 hidx ⟨_, _, hX_len, hY_len, hDefX, hDefY, hLim⟩ hsepX hsepY
    refine ⟨fun b hg => ?_, fun j hg => ?_⟩
    · obtain ⟨x, hx⟩ := nonempty_of_def hDefX; obtain ⟨y, hy⟩ := nonempty_of_def hDefY
      have hx_v := hsepX x hx; have hy_v := hsepY y hy
      rw [evalAtIdx_const hwf hidx hg] at hx_v hy_v; rw [hx_v] at hy_v; cases hy_v
    · have hv := hwf.2 ⟨idx, hidx⟩; rw [hg] at hv
      have hj : j < n := hvc ▸ of_decide_eq_true hv
      rcases hLim with hLX | hLY
      · obtain ⟨x, hx⟩ := nonempty_of_def hDefX
        obtain ⟨y, hy, hyeq⟩ := isMLimit_not_separated_at hM2 hj (hX_len x hx) hY_len (hLX x hx)
        have hx_v := hsepX x hx; have hy_v := hsepY y hy
        rw [evalAtIdx_input hwf hidx hg] at hx_v hy_v; rw [hyeq, hx_v] at hy_v; cases hy_v
      · obtain ⟨y, hy⟩ := nonempty_of_def hDefY
        obtain ⟨x, hx, hxeq⟩ := isMLimit_not_separated_at hM2 hj (hY_len y hy) hX_len (hLY y hy)
        have hx_v := hsepX x hx; have hy_v := hsepY y hy
        rw [evalAtIdx_input hwf hidx hg] at hx_v hy_v; rw [hxeq, hy_v] at hx_v; cases hx_v
  intro rem
  induction rem with
  | zero =>
      intro r idx
      induction idx using Nat.strong_induction_on with
      | _ idx ih_idx =>
          intro X Y hidx hdep hinv hnM hsepX hsepY
          have hM2 : 2 ≤ M_d * kortenSuffixProdD ℓ r 0 := by dsimp only [kortenSuffixProdD]; rw [Nat.mul_one]; exact hMd
          have hf := hbase_fail hM2 hidx hinv hsepX hsepY
          have hp := hpure C.gates[idx] (List.getElem_mem hidx)
          cases hg : C.gates[idx] with
          | const b => exact hf.1 b hg
          | input j => exact hf.2 j hg
          | mod3 _ => rw [hg] at hp; cases hp
          | andGate _ | orGate _ =>
              have hd := gateDepthAt_eq_gate_depth hwf idx hidx
              rw [hg, PNP.AC0ParityLowerBound.ac0GateDepth] at hd; omega
          | neg s =>
              rcases hinv with ⟨hX_nd, hY_nd, hX_len, hY_len, hDefX, hDefY, hLim⟩
              have hneg := evalAtIdx_neg hwf hidx hg
              exact ih_idx s (hneg []).2.1 Y X (Nat.lt_trans (hneg []).2.1 hidx) ((hneg []).2.2 ▸ hdep)
                ⟨hY_nd, hX_nd, hY_len, hX_len, hDefY, hDefX, hLim.symm⟩ hnM
                (fun y hy => by have hy0 := hsepY y hy; cases hv : evalAtIdx C y s with | false => rfl | true => rw [(hneg y).1, hv] at hy0; cases hy0)
                (fun x hx => by have hx0 := hsepX x hx; cases hv : evalAtIdx C x s with | false => rw [(hneg x).1, hv] at hx0; cases hx0 | true => rfl)
  | succ rem' ih_rem =>
      intro r idx
      induction idx using Nat.strong_induction_on with
      | _ idx ih_idx =>
          intro X Y hidx hdep hinv hnM hsepX hsepY
          set M := M_d * kortenSuffixProdD ℓ r (rem' + 1)
          set M_next := M_d * kortenSuffixProdD ℓ (r + 1) rem'
          have hM_eq : M = kortenD ℓ r * M_next := by
            show M_d * (kortenD ℓ r * kortenSuffixProdD ℓ (r + 1) rem') = kortenD ℓ r * (M_d * kortenSuffixProdD ℓ (r + 1) rem')
            ac_rfl
          have hMn2 : 2 ≤ M_next := Nat.le_trans hMd (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left M_d (kortenSuffixProdD_pos ℓ (r + 1) rem'))
          have hD_pos : 1 ≤ kortenD ℓ r := by dsimp only [kortenD]; omega
          have hM2 : 2 ≤ M := Nat.le_trans hMn2 (by rw [hM_eq]; simpa only [Nat.one_mul] using Nat.mul_le_mul_right M_next hD_pos)
          have hf := hbase_fail hM2 hidx hinv hsepX hsepY
          have hp := hpure C.gates[idx] (List.getElem_mem hidx)
          rcases hinv with ⟨hX_nd, hY_nd, hX_len, hY_len, hDefX, hDefY, hLim⟩
          cases hg : C.gates[idx] with
          | const b => exact hf.1 b hg
          | input j => exact hf.2 j hg
          | mod3 _ => rw [hg] at hp; cases hp
          | neg s =>
              have hneg := evalAtIdx_neg hwf hidx hg
              exact ih_idx s (hneg []).2.1 Y X (Nat.lt_trans (hneg []).2.1 hidx) ((hneg []).2.2 ▸ hdep)
                ⟨hY_nd, hX_nd, hY_len, hX_len, hDefY, hDefX, hLim.symm⟩ hnM
                (fun y hy => by have hy0 := hsepY y hy; cases hv : evalAtIdx C y s with | false => rfl | true => rw [(hneg y).1, hv] at hy0; cases hy0)
                (fun x hx => by have hx0 := hsepX x hx; cases hv : evalAtIdx C x s with | false => rw [(hneg x).1, hv] at hx0; cases hx0 | true => rfl)
          | andGate srcs =>
              have hnM_next : n / M_next ≤ kortenK ℓ (r + 1) := by
                have hlt_n : n < (n / M + 1) * M := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (by omega)
                have hmul_lt : (n / M_next) * M_next < ((n / M + 1) * kortenD ℓ r) * M_next := by
                  calc (n / M_next) * M_next ≤ n := Nat.div_mul_le_self n M_next
                    _ < (n / M + 1) * M := hlt_n
                    _ = ((n / M + 1) * kortenD ℓ r) * M_next := by rw [hM_eq, Nat.mul_assoc]
                have hlt_coef := nat_lt_of_mul_lt_mul_right hmul_lt
                have h1 : n / M + 1 ≤ kortenK ℓ r + 10 := by clear * - hnM; omega
                have h2 : kortenD ℓ r ≤ 512 * (kortenK ℓ r + 10) := by dsimp only [kortenD]; omega
                have hprod_le : (n / M + 1) * kortenD ℓ r ≤ kortenK ℓ (r + 1) := by
                  calc (n / M + 1) * kortenD ℓ r ≤ (kortenK ℓ r + 10) * (512 * (kortenK ℓ r + 10)) := Nat.mul_le_mul h1 h2
                    _ = 512 * (kortenK ℓ r + 10) ^ 2 := by rw [Nat.pow_two]; ac_rfl
                    _ = kortenK ℓ (r + 1) := rfl
                exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt_coef hprod_le)
              have hk_step_le : 3 * kortenK ℓ r + 3 + ℓ ≤ kortenK ℓ (r + 1) := by
                have hK0 := kortenK_ge_zero ℓ r; have hℓ : ℓ + 10 = kortenK ℓ 0 := rfl
                have hsq : 10 * (kortenK ℓ r + 10) ≤ (kortenK ℓ r + 10) ^ 2 := by
                  rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
                simp only [kortenK]; clear * - hK0 hℓ hsq; omega
              have hand := evalAtIdx_andGate hwf hidx hg
              obtain ⟨Xcur, hXcur_sub, hXcur_nd, hXcur_def, hXcur_lim⟩ :=
                prep_mirror hMn2 hX_nd hY_nd hX_len hY_len hDefX hDefY (hM_eq ▸ hnM) (hM_eq ▸ hLim)
              let srcs' := natDedup srcs
              have hsrcs'_lt : ∀ s ∈ srcs', s < C.gates.length := fun s hs =>
                Nat.lt_trans ((hand []).2 s (mem_natDedup_iff.mp hs)).1 hidx
              have hcov : ∀ x ∈ Xcur, ∃ s ∈ srcs', (!evalAtIdx C x s) = true := fun x hx => by
                have hx_v := hsepX x (hXcur_sub x hx); rw [(hand x).1] at hx_v
                obtain ⟨s, hs_in, hsf⟩ := exists_mem_eq_false_of_all_eq_false srcs (evalAtIdx C x) hx_v
                exact ⟨s, mem_natDedup_iff.mpr hs_in, by simp only [hsf, Bool.not_false]⟩
              obtain ⟨s, hs_mem, hXs_def⟩ := pigeonhole_filter_exists hXcur_def hsize (natDedup_nodup srcs) hsrcs'_lt
                (fun s x => !(evalAtIdx C x s)) hcov
              have hs_in := mem_natDedup_iff.mp hs_mem; have hs_info := (hand []).2 s hs_in
              let X_s := Xcur.filter (fun x => !(evalAtIdx C x s))
              exact ih_rem (r + 1) s X_s Y (Nat.lt_trans hs_info.1 hidx) (by clear * - hs_info hdep; omega)
                ⟨hXcur_nd.filter _, hY_nd, fun x hx => hX_len x (hXcur_sub x (List.mem_filter.mp hx).1), hY_len,
                  Nat.le_trans hXs_def (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk_step_le)),
                  Nat.le_trans hDefY (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (kortenK_mono_step ℓ r))),
                  Or.inl fun x hx => hXcur_lim x (List.mem_filter.mp hx).1⟩
                hnM_next
                (fun x hx => (Bool.not_eq_true' _).mp (List.mem_filter.mp hx).2)
                (fun y hy => by have hy_v := hsepY y hy; rw [(hand y).1, List.all_eq_true] at hy_v; exact hy_v s hs_in)
          | orGate srcs =>
              have hnM_next : n / M_next ≤ kortenK ℓ (r + 1) := by
                have hlt_n : n < (n / M + 1) * M := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (by omega)
                have hmul_lt : (n / M_next) * M_next < ((n / M + 1) * kortenD ℓ r) * M_next := by
                  calc (n / M_next) * M_next ≤ n := Nat.div_mul_le_self n M_next
                    _ < (n / M + 1) * M := hlt_n
                    _ = ((n / M + 1) * kortenD ℓ r) * M_next := by rw [hM_eq, Nat.mul_assoc]
                have hlt_coef := nat_lt_of_mul_lt_mul_right hmul_lt
                have h1 : n / M + 1 ≤ kortenK ℓ r + 10 := by clear * - hnM; omega
                have h2 : kortenD ℓ r ≤ 512 * (kortenK ℓ r + 10) := by dsimp only [kortenD]; omega
                have hprod_le : (n / M + 1) * kortenD ℓ r ≤ kortenK ℓ (r + 1) := by
                  calc (n / M + 1) * kortenD ℓ r ≤ (kortenK ℓ r + 10) * (512 * (kortenK ℓ r + 10)) := Nat.mul_le_mul h1 h2
                    _ = 512 * (kortenK ℓ r + 10) ^ 2 := by rw [Nat.pow_two]; ac_rfl
                    _ = kortenK ℓ (r + 1) := rfl
                exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt_coef hprod_le)
              have hk_step_le : 3 * kortenK ℓ r + 3 + ℓ ≤ kortenK ℓ (r + 1) := by
                have hK0 := kortenK_ge_zero ℓ r; have hℓ : ℓ + 10 = kortenK ℓ 0 := rfl
                have hsq : 10 * (kortenK ℓ r + 10) ≤ (kortenK ℓ r + 10) ^ 2 := by
                  rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
                simp only [kortenK]; clear * - hK0 hℓ hsq; omega
              have hor := evalAtIdx_orGate hwf hidx hg
              obtain ⟨Ycur, hYcur_sub, hYcur_nd, hYcur_def, hYcur_lim⟩ :=
                prep_mirror hMn2 hY_nd hX_nd hY_len hX_len hDefY hDefX (hM_eq ▸ hnM) (hM_eq ▸ hLim).symm
              let srcs' := natDedup srcs
              have hsrcs'_lt : ∀ s ∈ srcs', s < C.gates.length := fun s hs =>
                Nat.lt_trans ((hor []).2 s (mem_natDedup_iff.mp hs)).1 hidx
              have hcov : ∀ y ∈ Ycur, ∃ s ∈ srcs', evalAtIdx C y s = true := fun y hy => by
                have hy_v := hsepY y (hYcur_sub y hy); rw [(hor y).1] at hy_v
                obtain ⟨s, hs_in, hs_v⟩ := List.any_eq_true.mp hy_v
                exact ⟨s, mem_natDedup_iff.mpr hs_in, hs_v⟩
              obtain ⟨s, hs_mem, hYs_def⟩ := pigeonhole_filter_exists hYcur_def hsize (natDedup_nodup srcs) hsrcs'_lt
                (fun s y => evalAtIdx C y s) hcov
              have hs_in := mem_natDedup_iff.mp hs_mem; have hs_info := (hor []).2 s hs_in
              let Y_s := Ycur.filter (fun y => evalAtIdx C y s)
              exact ih_rem (r + 1) s X Y_s (Nat.lt_trans hs_info.1 hidx) (by clear * - hs_info hdep; omega)
                ⟨hX_nd, hYcur_nd.filter _, hX_len, fun y hy => hY_len y (hYcur_sub y (List.mem_filter.mp hy).1),
                  Nat.le_trans hDefX (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (kortenK_mono_step ℓ r))),
                  Nat.le_trans hYs_def (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk_step_le)),
                  Or.inr fun y hy => hYcur_lim y (List.mem_filter.mp hy).1⟩
                hnM_next
                (fun x hx => by
                  have hx_v := hsepX x hx; rw [(hor x).1] at hx_v
                  cases hsx : evalAtIdx C x s
                  · rfl
                  · rw [List.any_eq_true.mpr ⟨s, hs_in, hsx⟩] at hx_v; cases hx_v)
                (fun y hy => (List.mem_filter.mp hy).2)

/-- **Quantitative Korten (`ECCC TR26-221`) Top-Down `AC^0` Parity Lower Bound (`[propext, Quot.sound]`):**
any depth-`≤ d` pure `AC^0` circuit with `C.gates.length ≤ 2 ^ ℓ` computing `PARITY_n`
forces `n < (2048 * (ℓ + 10)) ^ (2 ^ d)`, i.e. size `≥ 2 ^ (Ω_d(n^{2^{-d}}))`. -/
theorem korten_top_down_ac0_parity_lower_bound_quantitative (d ℓ n : Nat)
    (hn : (2048 * (ℓ + 10)) ^ (2 ^ d) ≤ n)
    (C : PNP.AC0ParityLowerBound.AC0Circuit) (hwf : C.WellFormed) (hpure : IsPureAC0 C)
    (hvc : C.varCount = n) (hdep : C.depth ≤ d) (hsize : C.gates.length ≤ 2 ^ ℓ) :
    ¬ ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
      C.eval x = PNP.AC0ParityLowerBound.parityWord x := by
  intro hcomp
  let P0 := kortenProdD ℓ d
  have hP0_eq : kortenSuffixProdD ℓ 0 d = P0 := kortenSuffixProdD_zero_eq ℓ d
  have h8P0 : 8 * P0 ≤ n := Nat.le_trans (eight_mul_kortenProdD_le ℓ d) hn
  have hP0_pos : 1 ≤ P0 := by rw [← hP0_eq]; exact kortenSuffixProdD_pos ℓ 0 d
  let M_d := n / (4 * P0)
  have hMd : 2 ≤ M_d :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 4 * P0)).mpr (by omega)
  let M0 := M_d * kortenSuffixProdD ℓ 0 d
  have hM0_eq : M0 = M_d * P0 := by dsimp only [M0]; rw [hP0_eq]
  have h2M0 : 2 * M0 ≤ n := by
    have h4 : 4 * M0 ≤ n := by
      rw [hM0_eq, ← Nat.mul_assoc, Nat.mul_comm 4 M_d, Nat.mul_assoc]
      exact Nat.div_mul_le_self n (4 * P0)
    omega
  have hM0_pos : 1 ≤ M0 := by
    rw [hM0_eq]; exact Nat.mul_pos (by omega) hP0_pos
  have hM0_2 : 2 ≤ M0 := by
    rw [hM0_eq]
    calc 2 ≤ M_d := hMd
      _ = M_d * 1 := (Nat.mul_one _).symm
      _ ≤ M_d * P0 := Nat.mul_le_mul_left _ hP0_pos
  have hnM0 : n / M0 ≤ kortenK ℓ 0 := by
    have hlt_n : n < (M_d + 1) * (4 * P0) := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (by omega : 0 < 4 * P0)
    have h4P0_le : 4 * P0 ≤ 2 * M0 := by
      rw [hM0_eq]; have : 2 ≤ M_d := hMd
      calc 4 * P0 = 2 * (2 * P0) := by omega
        _ ≤ M_d * (2 * P0) := Nat.mul_le_mul_right _ this
        _ = 2 * (M_d * P0) := by ac_rfl
    have hn_lt_6M0 : n < 6 * M0 := by
      calc n < M_d * (4 * P0) + 1 * (4 * P0) := by rw [← Nat.add_mul]; exact hlt_n
        _ = 4 * M0 + 4 * P0 := by rw [hM0_eq, Nat.one_mul]; ac_rfl
        _ ≤ 4 * M0 + 2 * M0 := Nat.add_le_add_left h4P0_le _
        _ = 6 * M0 := by omega
    have hdiv_mul : (n / M0) * M0 ≤ n := Nat.div_mul_le_self n M0
    have hnM0_lt6 : n / M0 < 6 := nat_lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hdiv_mul hn_lt_6M0)
    simp only [kortenK]; omega
  have hn1 : 1 ≤ n := by omega
  let X0 := PNP.AC0ParityLowerBound.parityWords false n
  let Y0 := PNP.AC0ParityLowerBound.parityWords true n
  have hX0_nd : X0.Nodup := (PNP.ConstructiveKarpLipton.wordsOfLen_nodup n).filter _
  have hY0_nd : Y0.Nodup := (PNP.ConstructiveKarpLipton.wordsOfLen_nodup n).filter _
  have hX0_len : ∀ x ∈ X0, x.length = n := fun x hx => (mem_parityWords_iff.mp hx).1
  have hY0_len : ∀ y ∈ Y0, y.length = n := fun y hy => (mem_parityWords_iff.mp hy).1
  have hpar_def : ∀ b : Bool, 2 ^ n ≤ 2 ^ kortenK ℓ 0 * (PNP.AC0ParityLowerBound.parityWords b n).length := fun b => by
    rw [PNP.AC0ParityLowerBound.parityWords_length hn1 b]
    have hk1 : 1 ≤ kortenK ℓ 0 := Nat.le_add_left 1 _
    calc 2 ^ n = 2 ^ (1 + (n - 1)) := congrArg (2 ^ ·) (Nat.add_sub_cancel' hn1).symm
      _ = 2 ^ 1 * 2 ^ (n - 1) := Nat.pow_add 2 1 (n - 1)
      _ ≤ 2 ^ kortenK ℓ 0 * 2 ^ (n - 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos 1) hk1)
  have hX0_def := hpar_def false
  have hY0_def := hpar_def true
  have hX0_lim : ∀ x ∈ X0, IsMLimit n M0 Y0 x := fun x hx => by
    rcases mem_parityWords_iff.mp hx with ⟨hx_len, hx_par⟩
    exact parityWords_isMLimit n M0 hM0_2 h2M0 false x hx_len hx_par
  have hsepX : ∀ x ∈ X0, evalAtIdx C x C.output = false := fun x hx => by
    rcases mem_parityWords_iff.mp hx with ⟨hx_len, hx_par⟩
    have hx_mem : x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n :=
      (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mpr hx_len
    rw [← ac0Circuit_eval_eq_evalAtIdx, hcomp x hx_mem, hx_par]
  have hsepY : ∀ y ∈ Y0, evalAtIdx C y C.output = true := fun y hy => by
    rcases mem_parityWords_iff.mp hy with ⟨hy_len, hy_par⟩
    have hy_mem : y ∈ PNP.ConstructiveKarpLipton.wordsOfLen n :=
      (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n y).mpr hy_len
    rw [← ac0Circuit_eval_eq_evalAtIdx, hcomp y hy_mem, hy_par]
  exact korten_adversary_walk C hwf hpure hvc hsize M_d hMd d 0 C.output X0 Y0 hwf.1
    (Nat.le_trans (gateDepthAt_le_depth C C.output hwf.1) hdep)
    ⟨hX0_nd, hY0_nd, hX0_len, hY0_len, hX0_def, hY0_def, Or.inl hX0_lim⟩ hnM0 hsepX hsepY

/-- **Korten (`ECCC TR26-221`) Pure Top-Down `AC^0` Parity Lower Bound (`[propext, Quot.sound]`):**
matching the existential shape of `AC0ParityLowerBound.parity_ac0_exponential_lower_bound`,
every constant depth `d` and exponent `ℓ ≥ 1` has an explicit threshold `n` beyond which
every well-formed pure `AC^0` circuit of size `≤ 2 ^ ℓ` fails on `PARITY_n`. -/
theorem korten_top_down_ac0_parity_lower_bound (d ℓ : Nat) (_hℓ : 1 ≤ ℓ) :
    ∃ n, 2 ≤ n ∧ ∀ (C : PNP.AC0ParityLowerBound.AC0Circuit),
      C.WellFormed → IsPureAC0 C → C.varCount = n → C.depth ≤ d → C.gates.length ≤ 2 ^ ℓ →
      ¬ ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        C.eval x = PNP.AC0ParityLowerBound.parityWord x := by
  let n := (2048 * (ℓ + 10)) ^ (2 ^ d)
  have hn2 : 2 ≤ n := by
    have : 2 ≤ 2048 * (ℓ + 10) := by omega
    calc 2 ≤ 2048 * (ℓ + 10) := this
      _ = (2048 * (ℓ + 10)) ^ 1 := (Nat.pow_one _).symm
      _ ≤ n := Nat.pow_le_pow_right (by omega) (Nat.pow_pos (by decide))
  exact ⟨n, hn2, fun C hwf hpure hvc hdep hsize =>
    korten_top_down_ac0_parity_lower_bound_quantitative d ℓ n (Nat.le_refl n)
      C hwf hpure hvc hdep hsize⟩

/-- **Pure `AC^0` Impossibility of `PARITY` via Korten's Top-Down Proof (`[propext, Quot.sound]`):**
no polynomial-size family of constant-depth pure `AC^0` circuits can compute `PARITY`. -/
theorem korten_parity_not_in_AC0 (d A k : Nat)
    (C : Nat → PNP.AC0ParityLowerBound.AC0Circuit)
    (hwf : ∀ n, (C n).WellFormed) (hpure : ∀ n, IsPureAC0 (C n))
    (hvc : ∀ n, (C n).varCount = n) (hdep : ∀ n, (C n).depth ≤ d)
    (hsize : ∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) :
    ¬ ∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
      (C n).eval x = PNP.AC0ParityLowerBound.parityWord x := by
  intro hall
  let e := k * 2 ^ d
  let E := e + 1
  let B := A * (4096 ^ e)
  let r := B + 2 * E + 10
  let ℓ := 2 * E * r
  let n := (2048 * (ℓ + 10)) ^ (2 ^ d)
  have hp1 : 1 ≤ 2 ^ d := Nat.pow_pos (Nat.succ_pos 1)
  have h2_base : 2 ≤ 2048 * (ℓ + 10) := Nat.le_trans (by decide) (Nat.mul_le_mul_left 2048 (Nat.le_add_left 10 ℓ))
  have h2_le_n : 2 ≤ n :=
    Nat.le_trans h2_base (by rw [← Nat.pow_one (2048 * (ℓ + 10))]; exact Nat.pow_le_pow_right (Nat.le_of_lt h2_base) hp1)
  have hn2_le : n + 2 ≤ (4096 * (ℓ + 10)) ^ (2 ^ d) := by
    have h2_pow : 2 ≤ 2 ^ (2 ^ d) := by rw [← Nat.pow_one 2]; exact Nat.pow_le_pow_right (Nat.succ_pos 1) hp1
    have h4096 : 2 * n ≤ (4096 * (ℓ + 10)) ^ (2 ^ d) := by
      calc 2 * n ≤ 2 ^ (2 ^ d) * (2048 * (ℓ + 10)) ^ (2 ^ d) := Nat.mul_le_mul_right _ h2_pow
        _ = (2 * (2048 * (ℓ + 10))) ^ (2 ^ d) := (Nat.mul_pow 2 _ (2 ^ d)).symm
        _ = (4096 * (ℓ + 10)) ^ (2 ^ d) := by rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.two_mul n ▸ Nat.add_le_add_left h2_le_n n) h4096
  have hpoly : A * (n + 2) ^ k ≤ B * (ℓ + 10) ^ e := by
    calc A * (n + 2) ^ k ≤ A * ((4096 * (ℓ + 10)) ^ (2 ^ d)) ^ k := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hn2_le k)
      _ = A * (4096 * (ℓ + 10)) ^ e := by rw [← Nat.pow_mul, Nat.mul_comm (2 ^ d) k]
      _ = B * (ℓ + 10) ^ e := by rw [Nat.mul_pow, Nat.mul_assoc]
  have hr_le : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
  have hB_le : B ≤ 2 ^ (2 * r) :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right B _) (Nat.le_add_right _ 10))
      (Nat.le_trans hr_le (Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.two_mul r ▸ Nat.le_add_right r r)))
  have hbase_le : ℓ + 10 ≤ 2 ^ (2 * r) := by
    have hE : 2 * E + 1 ≤ r := by dsimp only [r]; clear * -; omega
    have h10 : 10 ≤ r := Nat.le_add_left 10 _
    have hsq : ℓ + 10 ≤ r * r :=
      calc ℓ + 10 ≤ 2 * E * r + r := Nat.add_le_add_left h10 _
        _ = (2 * E + 1) * r := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ r * r := Nat.mul_le_mul_right r hE
    exact Nat.le_trans hsq (by rw [Nat.two_mul, Nat.pow_add]; exact Nat.mul_le_mul hr_le hr_le)
  have hbound_2l : B * (ℓ + 10) ^ e ≤ 2 ^ ℓ := by
    calc B * (ℓ + 10) ^ e ≤ 2 ^ (2 * r) * (2 ^ (2 * r)) ^ e := Nat.mul_le_mul hB_le (Nat.pow_le_pow_left hbase_le e)
      _ = (2 ^ (2 * r)) ^ (e + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ = 2 ^ ℓ := by rw [← Nat.pow_mul]; exact congrArg (2 ^ ·) (Nat.mul_right_comm 2 r E)
  exact korten_top_down_ac0_parity_lower_bound_quantitative d ℓ n (Nat.le_refl n)
    (C n) (hwf n) (hpure n) (hvc n) (hdep n) (Nat.le_trans (hsize n) (Nat.le_trans hpoly hbound_2l))
    (hall n)

/-- **Structural Contrast Between Korten (`TR26-221`) Pure Top-Down `AC^0` and Razborov–Smolensky (`AC^0[⊕_3]`):**
1. **Strict gate separation (`PureAC0 ⊊ AC^0[⊕_3]`):** `.mod3` is well-formed in `AC0ParityLowerBound.AC0Circuit`
   yet rejected by `IsPureAC0`.
2. **Korten pure top-down lower bounds (`[propext, Quot.sound]`):** depth-2 `2 ^ (n - 1)` gate bound,
   arbitrary constant-depth `d` exponential bound, and `PARITY ∉ PureAC0` proved via top-down sensitive-input
   isolation, Pajor's lemma, and symmetric `M`-limit mirror sets (zero `𝔽₃` polynomials or random restrictions).
3. **Razborov–Smolensky dual (`AC0ParityLowerBound`):** exponential and super-polynomial `PARITY` lower bounds
   over full `AC0Circuit` (including `.mod3`), paired with the `LargeDensity (≥ 1/2)` and `UsefulAgainstAC0`
   natural-proofs discriminator `rsApproxProp`. -/
theorem korten_vs_g8_structural_contrast :
    (∃ C : PNP.AC0ParityLowerBound.AC0Circuit, C.WellFormed ∧ ¬ IsPureAC0 C) ∧
    (∀ (n : Nat), 2 ≤ n → ∀ (C : PNP.AC0ParityLowerBound.AC0Circuit),
      C.WellFormed → IsPureAC0 C → C.varCount = n → C.depth ≤ 2 →
      (∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        C.eval x = PNP.AC0ParityLowerBound.parityWord x) →
      2 ^ (n - 1) ≤ C.gates.length) ∧
    (∀ (d ℓ : Nat), 1 ≤ ℓ → ∃ n, 2 ≤ n ∧ ∀ (C : PNP.AC0ParityLowerBound.AC0Circuit),
      C.WellFormed → IsPureAC0 C → C.varCount = n → C.depth ≤ d → C.gates.length ≤ 2 ^ ℓ →
      ¬ ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        C.eval x = PNP.AC0ParityLowerBound.parityWord x) ∧
    (∀ (d A k : Nat) (C : Nat → PNP.AC0ParityLowerBound.AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, IsPureAC0 (C n)) →
      (∀ n, (C n).varCount = n) → (∀ n, (C n).depth ≤ d) →
      (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ ∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        (C n).eval x = PNP.AC0ParityLowerBound.parityWord x) ∧
    (∀ (d ℓ : Nat), 1 ≤ ℓ → ∃ n, ∀ (C : PNP.AC0ParityLowerBound.AC0Circuit),
      C.WellFormed → C.varCount = n → C.depth ≤ d → 4 * C.gates.length < 3 ^ ℓ →
      ¬ ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        C.eval x = PNP.AC0ParityLowerBound.parityWord x) ∧
    (∀ (d A k : Nat) (C : Nat → PNP.AC0ParityLowerBound.AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ ∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        (C n).eval x = PNP.AC0ParityLowerBound.parityWord x) ∧
    (PNP.NaturalProofsBarrier.LargeDensity PNP.AC0ParityLowerBound.rsApproxProp (fun _ => 2) ∧
      ∀ (d A k : Nat), PNP.AC0ParityLowerBound.UsefulAgainstAC0
        PNP.AC0ParityLowerBound.rsApproxProp d (fun n => A * (n + 2) ^ k)) := by
  refine ⟨?_, korten_depth2_top_down_lower_bound, korten_top_down_ac0_parity_lower_bound,
    korten_parity_not_in_AC0, PNP.AC0ParityLowerBound.parity_ac0_exponential_lower_bound,
    PNP.AC0ParityLowerBound.parity_not_in_AC0,
    ⟨PNP.AC0ParityLowerBound.rsApproxProp_largeDensity,
      PNP.AC0ParityLowerBound.rsApproxProp_usefulAgainstAC0⟩⟩
  refine ⟨⟨0, [.mod3 []], 0⟩, ⟨Nat.zero_lt_one, fun _ => ?_⟩, fun hp => ?_⟩
  · simp [PNP.AC0ParityLowerBound.AC0GateOp.valid]
  · have hmod := hp (.mod3 []) (by simp)
    simp [AC0GateOp.isPure] at hmod

end L13c

/-! ## Unified Synthesis -/

/-- **Unified Synthesis (`AVOID`, Li–Tell Time–Space–Alternation Plasticity,
`nKt` Symmetry-of-Information Asymmetry, and Korten Pure Top-Down `AC^0` Lower Bounds):**
unifies the three main developments over concrete circuits, clocked programs, and `BinaryMachine`s:
1. **Range Avoidance & Plasticity (`TR26-233` Rev #1):** Choice-free `AVOID` totality (`avoid_always_has_solution`),
   `AVOID → explicit hard truth tables` (`avoid_solver_implies_explicit_hard_truth_table`),
   exact concrete time–space–alternation plasticity (`plasticity_time_to_space_alternation_tradeoff`),
   the `AVOID` hardness vs. plasticity/compression dichotomy (`avoid_hardness_vs_time_space_plasticity`),
   and the `barrierModel` model-sensitivity guard (`plasticity_model_sensitivity_guard`).
2. **Nondeterministic Levin Complexity (`TR26-290`):** Deterministic `Kt` pair subadditivity
   (`kt_pair_subadditive_upper_bound`), nondeterministic `nKt ≤ Kt` (`nKt_le_Kt`),
   unconditional `nKt` incompressibility (`nkt_counting_incompressibility`),
   exponential `nKt` vs. `Kt` Symmetry-of-Information asymmetry on injective generators
   (`nkt_symmetry_of_information_asymmetry`), and the unified meta-complexity & depth-3 `TC^0` PRF barrier
   (`a6_k12a_l13b_unified_meta_complexity_bridge`).
3. **Pure Top-Down `AC^0` (`TR26-221`):** Korten's choice-free pure top-down `AC^0` lower bounds for `PARITY`
   (depth-2 and arbitrary constant depth `d`) contrasted with Razborov–Smolensky `AC^0[⊕_3]` bounds
   (`korten_vs_g8_structural_contrast`). -/
theorem l13_range_avoidance_nkt_plasticity_synthesis :
    (∀ (G : MultiOutputCircuit), IsStretchingGenerator G → ∃ y, IsAvoidSolution G y) ∧
    (∀ (k s : Nat) (y : Word), IsAvoidSolution (universalTTGen k s) y →
      y.length = 2 ^ k ∧
      (¬ ∃ C : PNP.OracleCircuit.Circuit,
        IsPureCircuit C ∧ C.WellFormed ∧ C.varCount = k ∧ C.gates.length ≤ s ∧
        PNP.ConstructiveKarpLipton.circuitTable k C = y) ∧
      ¬ PureHasCircuitOfBitSize (PNP.ConstructiveKarpLipton.evalTable k y) k (3 * s)) ∧
    (∀ (p : PNP.BinaryMachine.Program) (S d b L : Nat) (c₀ c₁ : PNP.BinaryMachine.Config),
      AltWaypointCheck p S d b L c₀ c₁ ↔
        PNP.SATTimeSpaceTradeoff.stepPadSpace p S (b ^ d * L) c₀ = some c₁) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
    (∀ {x y : Word} {B₁ B₂ : Nat},
      HasSmallKt x B₁ → HasSmallKtAt x y B₂ → HasSmallKt (pairWord x y) (B₁ + B₂ + 8)) ∧
    (∀ {aux x : Word} {B : Nat}, HasSmallKtAt aux x B → HasSmallNKtAt aux x (B + 10)) ∧
    (∀ (aux : Word) (n B : Nat), B + 2 ≤ n → ∃ s : Word, s.length = n ∧ ¬ HasSmallNKtAt aux s B) ∧
    (∀ (G : MultiOutputCircuit), G.WellFormed → G.IsPure → IsInjectiveGenerator G →
      ∀ (s : Word), s.length = G.inLen → ∀ {B_seed B_inv Δ : Nat},
      ¬ HasSmallNKt s B_seed → ¬ HasSmallKtAt (evalMulti G s) s B_inv →
      genJointKtBudget G s + Δ + 10 +
          genPreservedOverhead G (genJointKtBudget G s + Δ + 10) - B_seed ≤ B_inv →
      HasSmallNKtAt (evalMulti G s) s (genInvBudget G) ∧
      ¬ HasSmallKtAt (evalMulti G s) s B_inv ∧ ¬ DetSoIHoldsAt (evalMulti G s) s Δ) ∧
    (∀ (d ℓ : Nat), 1 ≤ ℓ → ∃ n, 2 ≤ n ∧ ∀ (C : PNP.AC0ParityLowerBound.AC0Circuit),
      C.WellFormed → IsPureAC0 C → C.varCount = n → C.depth ≤ d → C.gates.length ≤ 2 ^ ℓ →
      ¬ ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        C.eval x = PNP.AC0ParityLowerBound.parityWord x) ∧
    (∀ (d A k : Nat) (C : Nat → PNP.AC0ParityLowerBound.AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, IsPureAC0 (C n)) →
      (∀ n, (C n).varCount = n) → (∀ n, (C n).depth ≤ d) →
      (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ ∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        (C n).eval x = PNP.AC0ParityLowerBound.parityWord x) :=
  ⟨avoid_always_has_solution,
   avoid_solver_implies_explicit_hard_truth_table,
   plasticity_time_to_space_alternation_tradeoff,
   plasticity_model_sensitivity_guard,
   fun hx hy => kt_pair_subadditive_upper_bound hx hy,
   fun h => nKt_le_Kt h,
   nkt_counting_incompressibility,
   nkt_symmetry_of_information_asymmetry,
   korten_top_down_ac0_parity_lower_bound,
   korten_parity_not_in_AC0⟩

end PNP.RangeAvoidanceAndNktAsymmetry
