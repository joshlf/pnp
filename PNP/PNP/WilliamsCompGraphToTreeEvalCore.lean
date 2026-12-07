/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WilliamsBlockRespectingTMCore
import PNP.TreeEvalCatalyticSpace

/-!
# From Computation Graphs to Catalytic Tree Evaluation

This module carries out the central reduction in R. Ryan Williams's *Simulating Time with
Square-Root Space* (STOC 2025; *J. ACM* 73(3), 2026): a `B`-phase run of a `k`-tape machine,
organized along a candidate computation graph, becomes a `TreeEval` instance of height `B` and
fan-in `2k + 1`. The instance is then evaluated by the Cook–Mertz catalytic compiler published
in `PNP.TreeEvalCatalyticSpace`.

1. **Height lifting (Section 1).** `TreeEvalTree` trees are full and leveled, so a child of
   smaller height is padded up with unary projection gates (`liftTo`), which preserves the
   value (`evalTree_liftTo`).
2. **Unwinding a computation graph (Section 2).** For a base table `m`, the summary of vertex
   `j` is `val j = gate j (summaries of predecessors)`, defined by well-founded recursion on
   the acyclic graph. `unwind j` is the corresponding `TreeEval` tree of height `j + 1`, and
   `evalTree (unwind j) = val j` (`evalTree_unwind`).
3. **Self-verification (Section 2).** Every summary carries a validity bit.
   `compGraph_treeEval_sound_and_complete` shows that the true base table yields a valid root
   that describes the true final configuration, and that *any* base table with a valid root
   respects the true run in every phase and yields the true final state.
4. **Catalytic evaluation (Section 3).** Summaries form a finite type, so they are encoded
   as `labelBits`-bit words (`encLabel`, `encodeTree`). Every output bit of the root is then
   computed by a reversible `CatProg` that restores all catalytic registers, using
   `compileBitTreeCoord_computesAndRestores` (`williams_catalytic_root_bit`).
5. **Search over candidate graphs (Section 4).** Trying every candidate table and returning
   the state of the first valid root (`williamsEval`) computes the state of the machine after
   `B · b` steps (`williamsEval_eq`). For halting machines this decides acceptance
   (`williamsAccepts_eq`).
-/

namespace PNP.WilliamsCompGraphToTreeEvalCore

open PNP.WilliamsBlockRespectingTMCore
open PNP.TreeEvalCatalyticSpace

/-! ## Section 1: Height Lifting for Leveled Trees -/

/-- Raise the height of a tree by one with a projection gate that copies child `0`. -/
def lift1 {n : ℕ} {V : Type} {h : ℕ} (t : TreeEvalTree (n + 1) V h) :
    TreeEvalTree (n + 1) V (h + 1) :=
  .node (fun v => v 0) (fun _ => t)

/-- Raise the height of a tree by `e` with `e` layers of projection gates. -/
def liftBy {n : ℕ} {V : Type} {h : ℕ} (t : TreeEvalTree (n + 1) V h) :
    (e : ℕ) → TreeEvalTree (n + 1) V (h + e)
  | 0 => t
  | e + 1 => lift1 (liftBy t e)

/-- Transport a tree along an equality of heights. -/
def castHeight {n : ℕ} {V : Type} {h h' : ℕ} (e : h = h') (t : TreeEvalTree n V h) :
    TreeEvalTree n V h' :=
  e ▸ t

/-- Raise the height of a tree from `h` to any `H ≥ h`. -/
def liftTo {n : ℕ} {V : Type} {h : ℕ} (t : TreeEvalTree (n + 1) V h) (H : ℕ) (hle : h ≤ H) :
    TreeEvalTree (n + 1) V H :=
  castHeight (Nat.add_sub_cancel' hle) (liftBy t (H - h))

/-- Lifting by `e` layers preserves the value of a tree. -/
theorem evalTree_liftBy {n : ℕ} {V : Type} {h : ℕ} (t : TreeEvalTree (n + 1) V h) :
    ∀ e, evalTree (liftBy t e) = evalTree t
  | 0 => rfl
  | e + 1 => by
      simp only [liftBy, lift1, evalTree]
      exact evalTree_liftBy t e

/-- Transport along a height equality preserves the value of a tree. -/
theorem evalTree_castHeight {n : ℕ} {V : Type} {h h' : ℕ} (e : h = h') (t : TreeEvalTree n V h) :
    evalTree (castHeight e t) = evalTree t := by
  subst e
  rfl

/-- Lifting to a larger height preserves the value of a tree. -/
theorem evalTree_liftTo {n : ℕ} {V : Type} {h : ℕ} (t : TreeEvalTree (n + 1) V h) (H : ℕ)
    (hle : h ≤ H) : evalTree (liftTo t H hle) = evalTree t := by
  unfold liftTo
  rw [evalTree_castHeight, evalTree_liftBy]

/-! ## Section 2: Unwinding the Computation Graph and Self-Verification -/

variable {k : ℕ} {Q Γ : Type}

/-- The filler summary used for absent predecessors. It is marked valid, so absent
predecessors never cause a check to fail. -/
def dummy (M : MultiTapeTM k Q Γ) {b : ℕ} (hb : 0 < b) : Summary k b Q Γ where
  valid := true
  state := M.start
  off _ := ⟨0, by omega⟩
  cells _ _ := M.blank

/-- The predecessor summaries of vertex `j`, given the summaries `f` of all earlier vertices. -/
def predVals (M : MultiTapeTM k Q Γ) {b : ℕ} (hb : 0 < b) (m : ℕ → Fin k → ℤ) (j : ℕ)
    (f : (j' : ℕ) → j' < j → Summary k b Q Γ) (i : Fin (2 * k + 1)) : Summary k b Q Γ :=
  match h : predIndex b m j i with
  | some j' => f j' (predIndex_lt h)
  | none => dummy M hb

/-- A present predecessor contributes the summary of that vertex. -/
theorem predVals_some (M : MultiTapeTM k Q Γ) {b : ℕ} (hb : 0 < b) (m : ℕ → Fin k → ℤ) {j : ℕ}
    (f : (j' : ℕ) → j' < j → Summary k b Q Γ) {i : Fin (2 * k + 1)} {j' : ℕ}
    (h : predIndex b m j i = some j') : predVals M hb m j f i = f j' (predIndex_lt h) := by
  unfold predVals
  split
  · rename_i j'' h''
    have e : j'' = j' := Option.some.inj (h''.symm.trans h)
    subst e
    rfl
  · rename_i h''
    rw [h] at h''
    cases h''

/-- An absent predecessor contributes the filler summary. -/
theorem predVals_none (M : MultiTapeTM k Q Γ) {b : ℕ} (hb : 0 < b) (m : ℕ → Fin k → ℤ) {j : ℕ}
    (f : (j' : ℕ) → j' < j → Summary k b Q Γ) {i : Fin (2 * k + 1)}
    (h : predIndex b m j i = none) : predVals M hb m j f i = dummy M hb := by
  unfold predVals
  split
  · rename_i j'' h''
    rw [h] at h''
    cases h''
  · rfl

/-- The summary of vertex `j` of the computation graph of base table `m`: the phase transition
applied to the summaries of its predecessors. -/
def val (M : MultiTapeTM k Q Γ) (c₀ : Config k Q Γ) {b : ℕ} (hb : 0 < b)
    (m : ℕ → Fin k → ℤ) (j : ℕ) : Summary k b Q Γ :=
  gate M c₀ b m hb j (predVals M hb m j fun j' _ => val M c₀ hb m j')
termination_by j

/-- Unfolding equation for `val`. -/
theorem val_eq (M : MultiTapeTM k Q Γ) (c₀ : Config k Q Γ) {b : ℕ} (hb : 0 < b)
    (m : ℕ → Fin k → ℤ) (j : ℕ) :
    val M c₀ hb m j = gate M c₀ b m hb j (predVals M hb m j fun j' _ => val M c₀ hb m j') := by
  rw [val]

/-- The child trees of vertex `j`, given trees `f` for all earlier vertices, each lifted to
height `j`. -/
def predTrees (M : MultiTapeTM k Q Γ) {b : ℕ} (hb : 0 < b) (m : ℕ → Fin k → ℤ) (j : ℕ)
    (f : (j' : ℕ) → j' < j → TreeEvalTree (2 * k + 1) (Summary k b Q Γ) (j' + 1))
    (i : Fin (2 * k + 1)) : TreeEvalTree (2 * k + 1) (Summary k b Q Γ) j :=
  match h : predIndex b m j i with
  | some j' => liftTo (f j' (predIndex_lt h)) j (predIndex_lt h)
  | none => liftTo (.leaf (dummy M hb)) j (Nat.zero_le j)

/-- **Unwinding** vertex `j` of the computation graph into a `TreeEval` tree of height `j + 1`
and fan-in `2k + 1`: the root gate is the phase transition of vertex `j`, and its children are
the (lifted) unwindings of the predecessors. -/
def unwind (M : MultiTapeTM k Q Γ) (c₀ : Config k Q Γ) {b : ℕ} (hb : 0 < b)
    (m : ℕ → Fin k → ℤ) (j : ℕ) : TreeEvalTree (2 * k + 1) (Summary k b Q Γ) (j + 1) :=
  .node (gate M c₀ b m hb j) (predTrees M hb m j fun j' _ => unwind M c₀ hb m j')
termination_by j

/-- The unwound tree of vertex `j` evaluates to the summary of vertex `j`. -/
theorem evalTree_unwind (M : MultiTapeTM k Q Γ) (c₀ : Config k Q Γ) {b : ℕ} (hb : 0 < b)
    (m : ℕ → Fin k → ℤ) (j : ℕ) : evalTree (unwind M c₀ hb m j) = val M c₀ hb m j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [unwind, val_eq, evalTree]
    congr 1
    funext i
    cases h : predIndex b m j i with
    | some j' =>
      rw [predVals_some M hb m _ h]
      unfold predTrees
      split
      · rename_i j'' h''
        have e : j'' = j' := Option.some.inj (h''.symm.trans h)
        subst e
        rw [evalTree_liftTo, ih j'' (predIndex_lt h)]
      · rename_i h''
        rw [h] at h''
        cases h''
    | none =>
      rw [predVals_none M hb m _ h]
      unfold predTrees
      split
      · rename_i j'' h''
        rw [h] at h''
        cases h''
      · rw [evalTree_liftTo]
        rfl

/-- **Reduction from a computation graph to `TreeEval`:** for every base table `m` and vertex
`J`, the unwound tree has height `J + 1` and fan-in `2k + 1`, and its value is the summary
of vertex `J`, which is the phase transition of `J` applied to the summaries of its
predecessors. -/
theorem compGraph_to_treeEval (M : MultiTapeTM k Q Γ) (c₀ : Config k Q Γ) {b : ℕ} (hb : 0 < b)
    (m : ℕ → Fin k → ℤ) (J : ℕ) :
    evalTree (unwind M c₀ hb m J) =
      gate M c₀ b m hb J (predVals M hb m J fun j' _ => val M c₀ hb m j') := by
  rw [evalTree_unwind, val_eq]

/-- **Soundness of self-verification:** if the summary of vertex `j` is valid, then every
phase `i ≤ j` of the true run respects the base table, and the summary represents the true
configuration at time `(j + 1) b`. -/
theorem val_sound (M : MultiTapeTM k Q Γ) (c₀ : Config k Q Γ) {b : ℕ} (hb : 0 < b)
    (m : ℕ → Fin k → ℤ) (j : ℕ) (hv : (val M c₀ hb m j).valid = true) :
    Represents M.blank (val M c₀ hb m j) (m j) (M.run c₀ ((j + 1) * b)) ∧
      ∀ i ≤ j, PhaseOK M c₀ b m i := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    set P := predVals M hb m j fun j' _ => val M c₀ hb m j' with hP
    have hvj : val M c₀ hb m j = gate M c₀ b m hb j P := val_eq M c₀ hb m j
    rw [hvj] at hv ⊢
    obtain ⟨hall, hcheck⟩ := (gate_valid M c₀ b m hb j P).mp hv
    have hp0 : ∀ hj : j ≠ 0, P slot0 = val M c₀ hb m (j - 1) := fun hj =>
      predVals_some M hb m _ (by simp [predIndex_slot0, hj])
    have hih0 : ∀ hj : j ≠ 0, Represents M.blank (val M c₀ hb m (j - 1)) (m (j - 1))
        (M.run c₀ ((j - 1 + 1) * b)) ∧ ∀ i ≤ j - 1, PhaseOK M c₀ b m i := fun hj => by
      have hvalid := hall slot0
      rw [hp0 hj] at hvalid
      exact ih (j - 1) (by omega) hvalid
    have hprev : ∀ i < j, PhaseOK M c₀ b m i := fun i hi =>
      (hih0 (by omega)).2 i (by omega)
    have hstart : j ≠ 0 → Represents M.blank (P slot0) (m (j - 1)) (M.run c₀ (j * b)) := by
      intro hj
      have h := (hih0 hj).1
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)] at h
      rwa [hp0 hj]
    have hslot : ∀ r σ j', predIndex b m j (slotIdx r σ) = some j' →
        Represents M.blank (P (slotIdx r σ)) (m j') (M.run c₀ ((j' + 1) * b)) := by
      intro r σ j' h
      have hvalid := hall (slotIdx r σ)
      rw [hP, predVals_some M hb m _ h] at hvalid ⊢
      exact (ih j' (predIndex_lt h) hvalid).1
    have hag := localConfig_agree M c₀ hb j P hstart hslot hprev
    obtain ⟨hiff, hrep⟩ := phase_summary_eq_local_step M c₀ hb j P hag
    have hokj := hiff.mp hcheck
    refine ⟨hrep hokj, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with h | h
    · exact hprev i h
    · exact h ▸ hokj

/-- **Completeness of self-verification:** if every phase `i ≤ J` of the true run respects the
base table, then every vertex `j ≤ J` has a valid summary that represents the true
configuration at time `(j + 1) b`. -/
theorem val_complete (M : MultiTapeTM k Q Γ) (c₀ : Config k Q Γ) {b : ℕ} (hb : 0 < b)
    (m : ℕ → Fin k → ℤ) (J : ℕ) (hok : ∀ i ≤ J, PhaseOK M c₀ b m i) :
    ∀ j ≤ J, (val M c₀ hb m j).valid = true ∧
      Represents M.blank (val M c₀ hb m j) (m j) (M.run c₀ ((j + 1) * b)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjJ
    set P := predVals M hb m j fun j' _ => val M c₀ hb m j' with hP
    have hvj : val M c₀ hb m j = gate M c₀ b m hb j P := val_eq M c₀ hb m j
    rw [hvj]
    have hprev : ∀ i < j, PhaseOK M c₀ b m i := fun i hi => hok i (by omega)
    have hstart : j ≠ 0 → Represents M.blank (P slot0) (m (j - 1)) (M.run c₀ (j * b)) := by
      intro hj
      have h := (ih (j - 1) (by omega) (by omega)).2
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)] at h
      rwa [hP, predVals_some M hb m _ (j' := j - 1) (by simp [predIndex_slot0, hj])]
    have hslot : ∀ r σ j', predIndex b m j (slotIdx r σ) = some j' →
        Represents M.blank (P (slotIdx r σ)) (m j') (M.run c₀ ((j' + 1) * b)) := by
      intro r σ j' h
      rw [hP, predVals_some M hb m _ h]
      exact (ih j' (predIndex_lt h) (by have := predIndex_lt h; omega)).2
    have hall : ∀ i, (P i).valid = true := by
      intro i
      cases h : predIndex b m j i with
      | some j' =>
        rw [hP, predVals_some M hb m _ h]
        exact (ih j' (predIndex_lt h) (by have := predIndex_lt h; omega)).1
      | none =>
        rw [hP, predVals_none M hb m _ h]
        rfl
    have hag := localConfig_agree M c₀ hb j P hstart hslot hprev
    obtain ⟨hiff, hrep⟩ := phase_summary_eq_local_step M c₀ hb j P hag
    have hokj := hok j hjJ
    exact ⟨(gate_valid M c₀ b m hb j P).mpr ⟨hall, hiff.mpr hokj⟩, hrep hokj⟩

/-- **Soundness and completeness of the reduction to `TreeEval`.**

1. For the true base table, every phase respects the table, and the unwound tree of vertex
   `J` evaluates to a valid summary whose state is the true state at time `(J + 1) b`.
2. For *any* base table `m`, if the unwound tree of vertex `J` evaluates to a valid summary,
   then every phase `i ≤ J` of the true run respects `m`, and the state of that summary is the
   true state at time `(J + 1) b`. -/
theorem compGraph_treeEval_sound_and_complete (M : MultiTapeTM k Q Γ) (c₀ : Config k Q Γ)
    {b : ℕ} (hb : 0 < b) (J : ℕ) :
    ((∀ i, PhaseOK M c₀ b (trueBase M c₀ b) i) ∧
      (evalTree (unwind M c₀ hb (trueBase M c₀ b) J)).valid = true ∧
      (evalTree (unwind M c₀ hb (trueBase M c₀ b) J)).state = (M.run c₀ ((J + 1) * b)).state) ∧
    ∀ m : ℕ → Fin k → ℤ, (evalTree (unwind M c₀ hb m J)).valid = true →
      (∀ i ≤ J, PhaseOK M c₀ b m i) ∧
      (evalTree (unwind M c₀ hb m J)).state = (M.run c₀ ((J + 1) * b)).state := by
  have htrue := fun i => phaseOK_trueBase M c₀ hb i
  refine ⟨⟨htrue, ?_⟩, fun m hv => ?_⟩
  · have h := val_complete M c₀ hb (trueBase M c₀ b) J (fun i _ => htrue i) J (le_refl J)
    rw [evalTree_unwind]
    exact ⟨h.1, h.2.1⟩
  · rw [evalTree_unwind] at hv ⊢
    have h := val_sound M c₀ hb m J hv
    exact ⟨h.2, h.1.1⟩

/-! ## Section 3: Bit Encoding and Cook–Mertz Catalytic Evaluation -/

/-- Number of bits used to encode an element of the finite type `V`. -/
def labelBits (V : Type) [Fintype V] : ℕ := Nat.log 2 (Fintype.card V) + 1

/-- Every element of `V` fits in `labelBits V` bits. -/
theorem card_lt_two_pow_labelBits (V : Type) [Fintype V] :
    Fintype.card V < 2 ^ labelBits V :=
  Nat.lt_pow_succ_log_self (b := 2) (by norm_num) _

/-- An injective encoding of `V` into `labelBits V`-bit words. -/
noncomputable def encLabel {V : Type} [Fintype V] (v : V) : Fin (2 ^ labelBits V) :=
  Fin.castLE (le_of_lt (card_lt_two_pow_labelBits V)) (Fintype.equivFin V v)

/-- The label encoding is injective. -/
theorem encLabel_injective {V : Type} [Fintype V] : Function.Injective (encLabel (V := V)) :=
  fun _ _ h => (Fintype.equivFin V).injective (Fin.castLE_injective _ h)

/-- Decoding of label words, sending words outside the image of `encLabel` to `d`. -/
noncomputable def decLabel {V : Type} [Fintype V] (d : V) (w : Fin (2 ^ labelBits V)) : V := by
  classical exact if h : ∃ v, encLabel v = w then h.choose else d

/-- Decoding inverts encoding. -/
theorem decLabel_encLabel {V : Type} [Fintype V] (d v : V) : decLabel d (encLabel v) = v := by
  have h : ∃ v', encLabel v' = encLabel v := ⟨v, rfl⟩
  unfold decLabel
  simp only [h, ↓reduceDIte]
  exact encLabel_injective h.choose_spec

/-- Encode a `TreeEval` tree over a finite value type as a tree over `labelBits`-bit words:
leaves are encoded, and each gate decodes its inputs, applies the original gate, and encodes
the result. -/
noncomputable def encodeTree {n : ℕ} {V : Type} [Fintype V] (d : V) :
    {h : ℕ} → TreeEvalTree n V h → TreeEvalBits n h (labelBits V)
  | 0, .leaf v => .leaf (encLabel v)
  | _ + 1, .node g ch =>
      .node (fun w => encLabel (g fun i => decLabel d (w i))) fun i => encodeTree d (ch i)

/-- The encoded tree evaluates to the encoding of the value of the original tree. -/
theorem evalTree_encodeTree {n : ℕ} {V : Type} [Fintype V] (d : V) :
    ∀ {h : ℕ} (t : TreeEvalTree n V h), evalTree (encodeTree d t) = encLabel (evalTree t)
  | 0, .leaf _ => rfl
  | _ + 1, .node g ch => by
      have hch : ∀ i, evalTree (encodeTree d (ch i)) = encLabel (evalTree (ch i)) :=
        fun i => evalTree_encodeTree d (ch i)
      simp only [encodeTree, evalTree, hch, decLabel_encLabel]

/-- **Cook–Mertz catalytic evaluation of the unwound computation graph.** Fix a prime modulus
`q > (2k + 1) · labelBits` (summary width times fan-in). For every bit position `r` of the
encoded root summary, the published Cook–Mertz compiler produces a reversible catalytic program
over `Fin q` that writes bit `r` of the encoding of `val J` into the clean output register and
restores every catalytic register to its initial value. -/
theorem williams_catalytic_root_bit [Fintype Q] [Fintype Γ] (M : MultiTapeTM k Q Γ)
    (c₀ : Config k Q Γ) {b : ℕ} (hb : 0 < b) (m : ℕ → Fin k → ℤ) (J q : ℕ)
    (hq : IsPrimeModulus q) (hDq : (2 * k + 1) * labelBits (Summary k b Q Γ) < q)
    (r : Fin (labelBits (Summary k b Q Γ))) :
    let L := primeFieldLagrange q ((2 * k + 1) * labelBits (Summary k b Q Γ)) hq hDq
    CatComputesAndRestores L.toCatRing
      (compileCatRoot L (bitTreeCoordToPolyTree L.toCatRing
        (encodeTree (dummy M hb) (unwind M c₀ hb m J)) r))
      (if Nat.testBit (encLabel (val M c₀ hb m J)).val r.val then L.one else L.zero) := by
  have h := compileBitTreeCoord_computesAndRestores hq hDq
    (encodeTree (dummy M hb) (unwind M c₀ hb m J)) r
  rwa [evalTree_encodeTree, evalTree_unwind] at h

/-- The output bits determine the encoded root: any `labelBits`-bit word whose bits agree with
the bits written by the catalytic programs is the encoding of the root summary, and decoding
it returns the root summary. -/
theorem root_of_output_bits {V : Type} [Fintype V] (d v : V) (w : Fin (2 ^ labelBits V))
    (hw : ∀ r < labelBits V, Nat.testBit w.val r = Nat.testBit (encLabel v).val r) :
    w = encLabel v ∧ decLabel d w = v := by
  have e : w = encLabel v := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < labelBits V
    · exact hw r hr
    · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by norm_num)
        (le_of_not_gt hr)))
      have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (encLabel v).isLt
        (Nat.pow_le_pow_right (by norm_num) (le_of_not_gt hr)))
      rw [h1, h2]
  exact ⟨e, e ▸ decLabel_encLabel d v⟩

/-! ## Section 4: Searching Over Candidate Computation Graphs -/

/-- **Williams's evaluator:** try every candidate table for `B` phases and return the final
state of the first one whose root summary is valid (or the initial state if none is). -/
noncomputable def williamsEval (M : MultiTapeTM k Q Γ) (c₀ : Config k Q Γ) {b : ℕ} (hb : 0 < b)
    (B : ℕ) : Q := by
  classical exact
    if h : ∃ G : CandTable k B, (val M c₀ hb (toBase G) (B - 1)).valid = true then
      (val M c₀ hb (toBase h.choose) (B - 1)).state
    else c₀.state

/-- **Correctness of the search:** if every head starts at cell `0` and `B ≥ 1`, Williams's
evaluator returns the state of the machine after `B · b` steps. -/
theorem williamsEval_eq (M : MultiTapeTM k Q Γ) (c₀ : Config k Q Γ) {b : ℕ} (hb : 0 < b)
    (hc₀ : ∀ r, c₀.head r = 0) {B : ℕ} (hB : 1 ≤ B) :
    williamsEval M c₀ hb B = (M.run c₀ (B * b)).state := by
  obtain ⟨G, hG⟩ := exists_candTable (trueBase M c₀ b)
    fun j hj r => trueBase_bounds M c₀ hc₀ hb hj r
  have hok : ∀ i ≤ B - 1, PhaseOK M c₀ b (toBase G) i := fun i hi => by
    have hiB : i < B := by omega
    exact (phaseOK_congr M c₀ b (hG i hiB)).mpr (phaseOK_trueBase M c₀ hb i)
  have hval := (val_complete M c₀ hb (toBase G) (B - 1) hok (B - 1) (le_refl _)).1
  have hex : ∃ G : CandTable k B, (val M c₀ hb (toBase G) (B - 1)).valid = true := ⟨G, hval⟩
  have hsound := (val_sound M c₀ hb (toBase hex.choose) (B - 1) hex.choose_spec).1.1
  rw [Nat.sub_add_cancel hB] at hsound
  unfold williamsEval
  simp only [hex, ↓reduceDIte]
  exact hsound

/-- The number of phases `⌈T / b⌉` needed to cover `T` steps with phases of length `b`. -/
def blocksFor (T b : ℕ) : ℕ := (T + b - 1) / b

/-- `⌈T / b⌉` phases of length `b` cover at least `T` steps. -/
theorem le_blocksFor_mul {T b : ℕ} (hb : 0 < b) : T ≤ blocksFor T b * b := by
  unfold blocksFor
  have h1 := Nat.div_add_mod (T + b - 1) b
  have h2 := Nat.mod_lt (T + b - 1) hb
  rw [Nat.mul_comm] at h1
  omega

/-- At least one phase is needed for `T ≥ 1` steps. -/
theorem one_le_blocksFor {T b : ℕ} (hb : 0 < b) (hT : 1 ≤ T) : 1 ≤ blocksFor T b := by
  unfold blocksFor
  exact (Nat.le_div_iff_mul_le hb).mpr (by omega)

/-- `⌈T / b⌉ ≤ T / b + 1`. -/
theorem blocksFor_le {T b : ℕ} (hb : 0 < b) : blocksFor T b ≤ T / b + 1 := by
  unfold blocksFor
  rw [Nat.div_le_iff_le_mul_add_pred hb]
  have h1 := Nat.div_add_mod T b
  have h2 := Nat.mod_lt T hb
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Acceptance by Williams's evaluator after `⌈T / b⌉` phases, for an acceptance predicate on
control states. -/
noncomputable def williamsAccepts (M : MultiTapeTM k Q Γ) (acc : Q → Bool) (x : List Γ)
    {b : ℕ} (hb : 0 < b) (T : ℕ) : Bool :=
  acc (williamsEval M (M.initConfig x) hb (blocksFor T b))

/-- **Williams's evaluator decides halting machines:** if the run of `M` on input `x` has
halted by time `T ≥ 1`, then for every block length `b ≥ 1` the evaluator accepts exactly when
the state of `M` at time `T` is accepting. -/
theorem williamsAccepts_eq (M : MultiTapeTM k Q Γ) (acc : Q → Bool) (x : List Γ) {b : ℕ}
    (hb : 0 < b) {T : ℕ} (hT : 1 ≤ T) (hhalt : M.Halted (M.run (M.initConfig x) T)) :
    williamsAccepts M acc x hb T = acc (M.run (M.initConfig x) T).state := by
  unfold williamsAccepts
  rw [williamsEval_eq M _ hb (fun _ => rfl) (one_le_blocksFor hb hT),
    M.run_eq_of_halted _ (le_blocksFor_mul hb) hhalt]

end PNP.WilliamsCompGraphToTreeEvalCore
