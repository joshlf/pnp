/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ResKSwitchingCore

/-!
# The Relativized Weak Pigeonhole Principle `relWPHPCNF m r n`

This module sets up the relativized weak pigeonhole principle studied by Atserias, Müller, and
Oliva (*Lower Bounds for DNF-Refutations of a Relativized Weak Pigeonhole Principle*,
*J. Symbolic Logic* 80(2):450–476, 2015; conference version *CCC 2013*). The formula states that
`m` witness pigeons can be mapped injectively into a relativized set `R ⊆ [r]` of resting places
and that `R` can in turn be mapped injectively into `n` holes. In the paper's main instance
`m = 2 * n` and `r = n ^ 2`: "if at least `2n` out of `n²` pigeons fly into `n` holes, then some
hole is doubly occupied".

## Variables and clauses

There are three families of variables (`RelVar m r n`):
- `p i j` (`pig i j`): witness pigeon `i : Fin m` is sent to resting place `j : Fin r`;
- `R j` (`act j`): resting place `j` belongs to the relativized set `R`;
- `q j k` (`hole j k`): resting place `j` is sent to hole `k : Fin n`.

The CNF `relWPHPCNF m r n` consists of five clause families:
1. `⋁_j p i j` for every pigeon `i` (`pigeonClause`);
2. `¬p i j ∨ ¬p i' j` for `i < i'` (`pigInjClause`);
3. `¬p i j ∨ R j` (`landClause`);
4. `¬R j ∨ ⋁_k q j k` (`slotClause`);
5. `¬R j ∨ ¬R j' ∨ ¬q j k ∨ ¬q j' k` for `j < j'` (`holeInjClause`).

## Main results

1. **Exact satisfiability (`relWPHPCNF_satisfiable_iff`, `relWPHPCNF_unsat_iff`):** the formula is
   satisfiable iff `m ≤ n` and `m ≤ r`; in particular, for `m ≤ r` it is unsatisfiable iff
   `n < m`, independently of how large the resting universe `r` is.
2. **Size and width (`relWPHPCNF_length`, `relWPHPCNF_clause_length_le`, `cnfWidth_relWPHPCNF_le`):**
   exactly `m + r * C(m, 2) + m * r + r + n * C(r, 2)` clauses, each of length at most
   `max r (n + 1) + 4`.
3. **`Res(k)` soundness (`relWPHP_resK_sound`):** a `Res(k)` refutation of `relWPHPCNF m r n` exists
   only if `n < m` or `r < m`.
4. **AMO partial-matching restrictions (`AMOStructure`, `AMORestriction`):** a partial structure
   decides some pigeons (sending each to a resting place) and some resting places (declaring each
   inactive, or active with a hole), injectively on both levels. Its induced partial assignment
   `AMOStructure.toRes` is the restriction format used in the matching-restriction arguments of
   Atserias–Müller–Oliva. We prove that every good structure leaves no clause of `relWPHPCNF`
   falsified (`AMOStructure.toRes_not_falsify`), compute the canonical `t`-matching
   (`amoCanonical`), and characterize satisfiability of its residual formula
   (`amoCanonical_residual_satisfiable_iff`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RelativizedWPHPResting

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingCore hiding countTrue sumMap

/-! ## Section 1: Variables, Encoding, and Decoding -/

/-- Number of propositional variables of `relWPHPCNF m r n`: `m * r` pigeon variables, `r`
activity variables, and `r * n` hole variables. -/
def relVarCount (m r n : Nat) : Nat :=
  m * r + r + r * n

/-- The three kinds of variables of the relativized weak pigeonhole principle. -/
inductive RelVar (m r n : Nat) where
  -- `p i j`: witness pigeon `i` is sent to resting place `j`.
  | pig (i : Fin m) (j : Fin r)
  -- `R j`: resting place `j` belongs to the relativized set.
  | act (j : Fin r)
  -- `q j k`: resting place `j` is sent to hole `k`.
  | hole (j : Fin r) (k : Fin n)
  deriving DecidableEq, Repr

/-- Index of the pigeon variable `p i j`. -/
def pVar {m r n : Nat} (i : Fin m) (j : Fin r) : Fin (relVarCount m r n) :=
  ⟨i.val * r + j.val, by
    have hi := i.isLt
    have hj := j.isLt
    have h1 : i.val * r + j.val < (i.val + 1) * r := by rw [Nat.succ_mul]; omega
    have h2 : (i.val + 1) * r ≤ m * r := Nat.mul_le_mul_right r hi
    dsimp only [relVarCount]
    omega⟩

/-- Index of the activity variable `R j`. -/
def aVar {m r n : Nat} (j : Fin r) : Fin (relVarCount m r n) :=
  ⟨m * r + j.val, by
    have hj := j.isLt
    dsimp only [relVarCount]
    omega⟩

/-- Index of the hole variable `q j k`. -/
def qVar {m r n : Nat} (j : Fin r) (k : Fin n) : Fin (relVarCount m r n) :=
  ⟨m * r + r + (j.val * n + k.val), by
    have hj := j.isLt
    have hk := k.isLt
    have h1 : j.val * n + k.val < (j.val + 1) * n := by rw [Nat.succ_mul]; omega
    have h2 : (j.val + 1) * n ≤ r * n := Nat.mul_le_mul_right n hj
    dsimp only [relVarCount]
    omega⟩

/-- Encode a structured variable as its index. -/
def RelVar.encode {m r n : Nat} : RelVar m r n → Fin (relVarCount m r n)
  | .pig i j => pVar i j
  | .act j => aVar j
  | .hole j k => qVar j k

/-- A strict bound `a < b * c` forces `0 < c`. -/
theorem pos_of_lt_mul_right' {a b c : Nat} (h : a < b * c) : 0 < c := by
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc; simp at h
  · exact hc

/-- Offset bound for hole variables. -/
theorem relDecode_hole_bound {m r n : Nat} (v : Fin (relVarCount m r n)) (h2 : ¬ v.val < m * r + r) :
    v.val - m * r - r < r * n := by
  have := v.isLt
  dsimp only [relVarCount] at this
  omega

/-- Decode a variable index into its structured form. -/
def relDecode {m r n : Nat} (v : Fin (relVarCount m r n)) : RelVar m r n :=
  if h1 : v.val < m * r then
    .pig ⟨v.val / r, (Nat.div_lt_iff_lt_mul (pos_of_lt_mul_right' h1)).mpr h1⟩
      ⟨v.val % r, Nat.mod_lt _ (pos_of_lt_mul_right' h1)⟩
  else if h2 : v.val < m * r + r then
    .act ⟨v.val - m * r, by omega⟩
  else
    .hole ⟨(v.val - m * r - r) / n,
        (Nat.div_lt_iff_lt_mul (pos_of_lt_mul_right' (relDecode_hole_bound v h2))).mpr
          (relDecode_hole_bound v h2)⟩
      ⟨(v.val - m * r - r) % n, Nat.mod_lt _ (pos_of_lt_mul_right' (relDecode_hole_bound v h2))⟩

/-- Decoding the pigeon variable `p i j` recovers `pig i j`. -/
@[simp] theorem relDecode_pVar {m r n : Nat} (i : Fin m) (j : Fin r) :
    relDecode (pVar (n := n) i j) = .pig i j := by
  have hi := i.isLt
  have hj := j.isLt
  have hr : 0 < r := by omega
  have hlt : i.val * r + j.val < m * r := by
    have h1 : i.val * r + j.val < (i.val + 1) * r := by rw [Nat.succ_mul]; omega
    have h2 : (i.val + 1) * r ≤ m * r := Nat.mul_le_mul_right r hi
    omega
  unfold relDecode
  split
  case isFalse h => exact absurd (show (pVar (n := n) i j).val < m * r from hlt) h
  congr 1
  · apply Fin.ext
    change (i.val * r + j.val) / r = i.val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hj, Nat.zero_add]
  · apply Fin.ext
    change (i.val * r + j.val) % r = j.val
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- Decoding the activity variable `R j` recovers `act j`. -/
@[simp] theorem relDecode_aVar {m r n : Nat} (j : Fin r) :
    relDecode (aVar (m := m) (n := n) j) = .act j := by
  have hj := j.isLt
  unfold relDecode
  split
  case isTrue h => exact absurd (show (aVar (m := m) (n := n) j).val < m * r from h) (by
    change ¬ (m * r + j.val < m * r); omega)
  split
  case isFalse h => exact absurd (show (aVar (m := m) (n := n) j).val < m * r + r by
    change m * r + j.val < m * r + r; omega) h
  congr 1
  apply Fin.ext
  change m * r + j.val - m * r = j.val
  omega

/-- Decoding the hole variable `q j k` recovers `hole j k`. -/
@[simp] theorem relDecode_qVar {m r n : Nat} (j : Fin r) (k : Fin n) :
    relDecode (qVar (m := m) j k) = .hole j k := by
  have hk := k.isLt
  have hn : 0 < n := by omega
  unfold relDecode
  split
  case isTrue h => exact absurd (show (qVar (m := m) j k).val < m * r from h) (by
    change ¬ (m * r + r + (j.val * n + k.val) < m * r); omega)
  split
  case isTrue h => exact absurd (show (qVar (m := m) j k).val < m * r + r from h) (by
    change ¬ (m * r + r + (j.val * n + k.val) < m * r + r); omega)
  have hw : m * r + r + (j.val * n + k.val) - m * r - r = j.val * n + k.val := by omega
  congr 1
  · apply Fin.ext
    change (m * r + r + (j.val * n + k.val) - m * r - r) / n = j.val
    rw [hw, Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hk, Nat.zero_add]
  · apply Fin.ext
    change (m * r + r + (j.val * n + k.val) - m * r - r) % n = k.val
    rw [hw, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

/-- Decoding inverts encoding. -/
@[simp] theorem relDecode_encode {m r n : Nat} (x : RelVar m r n) : relDecode x.encode = x := by
  cases x <;> simp [RelVar.encode]

/-- Encoding is injective. -/
theorem RelVar.encode_injective {m r n : Nat} : Function.Injective (@RelVar.encode m r n) :=
  fun x y h => by rw [← relDecode_encode x, h, relDecode_encode]

/-- Pigeon variables are injective in their indices. -/
theorem pVar_inj {m r n : Nat} {i i' : Fin m} {j j' : Fin r}
    (h : pVar (n := n) i j = pVar i' j') : i = i' ∧ j = j' := by
  have h' := congrArg relDecode h
  simp only [relDecode_pVar, RelVar.pig.injEq] at h'
  exact h'

/-- Hole variables are injective in their indices. -/
theorem qVar_inj {m r n : Nat} {j j' : Fin r} {k k' : Fin n}
    (h : qVar (m := m) j k = qVar j' k') : j = j' ∧ k = k' := by
  have h' := congrArg relDecode h
  simp only [relDecode_qVar, RelVar.hole.injEq] at h'
  exact h'

/-- Activity variables are injective in their index. -/
theorem aVar_inj {m r n : Nat} {j j' : Fin r}
    (h : aVar (m := m) (n := n) j = aVar j') : j = j' := by
  have h' := congrArg relDecode h
  simp only [relDecode_aVar, RelVar.act.injEq] at h'
  exact h'

/-- Pigeon and activity variables are distinct. -/
theorem pVar_ne_aVar {m r n : Nat} (i : Fin m) (j j' : Fin r) :
    pVar (n := n) i j ≠ aVar j' := fun h => by
  have h' := congrArg relDecode h
  simp at h'

/-- Pigeon and hole variables are distinct. -/
theorem pVar_ne_qVar {m r n : Nat} (i : Fin m) (j j' : Fin r) (k : Fin n) :
    pVar i j ≠ qVar j' k := fun h => by
  have h' := congrArg relDecode h
  simp at h'

/-- Activity and hole variables are distinct. -/
theorem aVar_ne_qVar {m r n : Nat} (j j' : Fin r) (k : Fin n) :
    aVar (m := m) j ≠ qVar j' k := fun h => by
  have h' := congrArg relDecode h
  simp at h'

/-! ## Section 2: The Five Clause Families and the CNF `relWPHPCNF m r n` -/

/-- Pigeon clause `⋁_{j < r} p i j`: witness pigeon `i` is sent somewhere. -/
def pigeonClause {m r : Nat} (n : Nat) (i : Fin m) : Clause (relVarCount m r n) :=
  (List.finRange r).map (fun j => ⟨pVar i j, true⟩)

/-- Pigeon injectivity clause `¬p i j ∨ ¬p i' j`. -/
def pigInjClause {m r : Nat} (n : Nat) (i i' : Fin m) (j : Fin r) : Clause (relVarCount m r n) :=
  [⟨pVar i j, false⟩, ⟨pVar i' j, false⟩]

/-- Landing clause `¬p i j ∨ R j`: a pigeon only rests at places of the relativized set. -/
def landClause {m r : Nat} (n : Nat) (i : Fin m) (j : Fin r) : Clause (relVarCount m r n) :=
  [⟨pVar i j, false⟩, ⟨aVar j, true⟩]

/-- Slot clause `¬R j ∨ ⋁_{k < n} q j k`: every active resting place is sent to a hole. -/
def slotClause {m r n : Nat} (j : Fin r) : Clause (relVarCount m r n) :=
  ⟨aVar j, false⟩ :: (List.finRange n).map (fun k => ⟨qVar j k, true⟩)

/-- Hole injectivity clause `¬R j ∨ ¬R j' ∨ ¬q j k ∨ ¬q j' k`. -/
def holeInjClause {m r n : Nat} (j j' : Fin r) (k : Fin n) : Clause (relVarCount m r n) :=
  [⟨aVar j, false⟩, ⟨aVar j', false⟩, ⟨qVar j k, false⟩, ⟨qVar j' k, false⟩]

/-- The relativized weak pigeonhole principle `rWPHP^m_{r, n}` as a CNF over
`relVarCount m r n` variables. -/
def relWPHPCNF (m r n : Nat) : CNF (relVarCount m r n) :=
  (List.finRange m).map (pigeonClause n) ++
  (List.finRange m).flatMap (fun i =>
    ((List.finRange m).filter (fun i' => decide (i.val < i'.val))).flatMap (fun i' =>
      (List.finRange r).map (pigInjClause n i i'))) ++
  (List.finRange m).flatMap (fun i => (List.finRange r).map (landClause n i)) ++
  (List.finRange r).map (slotClause (m := m) (n := n)) ++
  (List.finRange r).flatMap (fun j =>
    ((List.finRange r).filter (fun j' => decide (j.val < j'.val))).flatMap (fun j' =>
      (List.finRange n).map (holeInjClause (m := m) j j')))

/-- Membership in `relWPHPCNF m r n` is exactly membership in one of the five families. -/
theorem mem_relWPHPCNF_iff {m r n : Nat} {c : Clause (relVarCount m r n)} :
    c ∈ relWPHPCNF m r n ↔
      (∃ i, c = pigeonClause n i) ∨
      (∃ i i' j, i.val < i'.val ∧ c = pigInjClause n i i' j) ∨
      (∃ i j, c = landClause n i j) ∨
      (∃ j, c = slotClause j) ∨
      (∃ j j' k, j.val < j'.val ∧ c = holeInjClause j j' k) := by
  simp only [relWPHPCNF, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ((((⟨i, rfl⟩ | ⟨i, i', hlt, j, rfl⟩) | ⟨i, j, rfl⟩) | ⟨j, rfl⟩) |
      ⟨j, j', hlt, k, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨i, i', j, hlt, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, j, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, j', k, hlt, rfl⟩)))
  · rintro (⟨i, rfl⟩ | ⟨i, i', j, hlt, rfl⟩ | ⟨i, j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, j', k, hlt, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, i', hlt, j, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨i, j, rfl⟩))
    · exact Or.inl (Or.inr ⟨j, rfl⟩)
    · exact Or.inr ⟨j, j', hlt, k, rfl⟩

/-- Every pigeon clause belongs to `relWPHPCNF m r n`. -/
theorem pigeonClause_mem {m r n : Nat} (i : Fin m) : pigeonClause n i ∈ relWPHPCNF m r n :=
  mem_relWPHPCNF_iff.mpr (Or.inl ⟨i, rfl⟩)

/-- Every ordered pigeon injectivity clause belongs to `relWPHPCNF m r n`. -/
theorem pigInjClause_mem {m r n : Nat} {i i' : Fin m} (h : i.val < i'.val) (j : Fin r) :
    pigInjClause n i i' j ∈ relWPHPCNF m r n :=
  mem_relWPHPCNF_iff.mpr (Or.inr (Or.inl ⟨i, i', j, h, rfl⟩))

/-- Every landing clause belongs to `relWPHPCNF m r n`. -/
theorem landClause_mem {m r n : Nat} (i : Fin m) (j : Fin r) : landClause n i j ∈ relWPHPCNF m r n :=
  mem_relWPHPCNF_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl⟩)))

/-- Every slot clause belongs to `relWPHPCNF m r n`. -/
theorem slotClause_mem {m r n : Nat} (j : Fin r) : slotClause j ∈ relWPHPCNF m r n :=
  mem_relWPHPCNF_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))))

/-- Every ordered hole injectivity clause belongs to `relWPHPCNF m r n`. -/
theorem holeInjClause_mem {m r n : Nat} {j j' : Fin r} (h : j.val < j'.val) (k : Fin n) :
    holeInjClause j j' k ∈ relWPHPCNF m r n :=
  mem_relWPHPCNF_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, j', k, h, rfl⟩))))

/-! ## Section 3: Exact Semantic Satisfiability and Unsatisfiability -/

/-- Constructive search: extract the first element of `l` satisfying `p` from a proof that one
exists. -/
private def findWitness {α : Type} :
    (l : List α) → (p : α → Bool) → (∃ x ∈ l, p x = true) → { x : α // x ∈ l ∧ p x = true }
  | [], _, h => absurd h (by rintro ⟨_, hx, _⟩; cases hx)
  | x :: xs, p, h =>
      if hpx : p x = true then
        ⟨x, List.mem_cons_self, hpx⟩
      else
        let w := findWitness xs p (by
          rcases h with ⟨y, hy, hpy⟩
          rcases List.mem_cons.mp hy with rfl | hys
          · exact absurd hpy hpx
          · exact ⟨y, hys, hpy⟩)
        ⟨w.1, List.mem_cons_of_mem x w.2.1, w.2.2⟩

/-- Identity-embedding satisfying assignment for `relWPHPCNF m r n` when `m ≤ n` and `m ≤ r`. -/
def relIdentityAssign {m r n : Nat} : Assignment (relVarCount m r n) :=
  fun v =>
    match relDecode v with
    | .pig i j => decide (i.val = j.val)
    | .act j => decide (j.val < m)
    | .hole j k => decide (j.val < m ∧ j.val = k.val)

/-- Under `relIdentityAssign`, `pVar i j` holds iff `i.val = j.val`. -/
@[simp] theorem relIdentityAssign_pVar {m r n : Nat} (i : Fin m) (j : Fin r) :
    relIdentityAssign (n := n) (pVar i j) = decide (i.val = j.val) := by
  dsimp only [relIdentityAssign]; rw [relDecode_pVar]

/-- Under `relIdentityAssign`, `aVar j` holds iff `j.val < m`. -/
@[simp] theorem relIdentityAssign_aVar {m r n : Nat} (j : Fin r) :
    relIdentityAssign (m := m) (n := n) (aVar j) = decide (j.val < m) := by
  dsimp only [relIdentityAssign]; rw [relDecode_aVar]

/-- Under `relIdentityAssign`, `qVar j k` holds iff `j.val < m ∧ j.val = k.val`. -/
@[simp] theorem relIdentityAssign_qVar {m r n : Nat} (j : Fin r) (k : Fin n) :
    relIdentityAssign (m := m) (qVar j k) = decide (j.val < m ∧ j.val = k.val) := by
  dsimp only [relIdentityAssign]; rw [relDecode_qVar]

/-- `relIdentityAssign` satisfies `relWPHPCNF m r n` whenever `m ≤ n` and `m ≤ r`. -/
theorem relIdentityAssign_eval_true {m r n : Nat} (hmn : m ≤ n) (hmr : m ≤ r) :
    (relWPHPCNF m r n).eval (relIdentityAssign (m := m) (r := r) (n := n)) = true := by
  refine (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_
  rcases mem_relWPHPCNF_iff.mp hc with
    ⟨i, rfl⟩ | ⟨i, i', j, hlt, rfl⟩ | ⟨i, j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, j', k, hlt, rfl⟩
  · refine (Clause.eval_eq_true_iff _ _).mpr ?_
    refine ⟨⟨pVar i ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmr⟩, true⟩,
      List.mem_map.mpr ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hmr⟩, List.mem_finRange _, rfl⟩, ?_⟩
    simp [Lit.eval]
  · refine (Clause.eval_eq_true_iff _ _).mpr ?_
    by_cases h1 : i.val = j.val
    · refine ⟨⟨pVar i' j, false⟩, by simp [pigInjClause], ?_⟩
      simp [Lit.eval]
      omega
    · refine ⟨⟨pVar i j, false⟩, by simp [pigInjClause], ?_⟩
      simp [Lit.eval, h1]
  · refine (Clause.eval_eq_true_iff _ _).mpr ?_
    by_cases h1 : i.val = j.val
    · refine ⟨⟨aVar j, true⟩, by simp [landClause], ?_⟩
      simp [Lit.eval]
      omega
    · refine ⟨⟨pVar i j, false⟩, by simp [landClause], ?_⟩
      simp [Lit.eval, h1]
  · refine (Clause.eval_eq_true_iff _ _).mpr ?_
    by_cases h1 : j.val < m
    · refine ⟨⟨qVar j ⟨j.val, Nat.lt_of_lt_of_le h1 hmn⟩, true⟩,
        List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨⟨j.val, Nat.lt_of_lt_of_le h1 hmn⟩, List.mem_finRange _, rfl⟩), ?_⟩
      simp [Lit.eval, h1]
    · refine ⟨⟨aVar j, false⟩, List.mem_cons_self, ?_⟩
      simp [Lit.eval, h1]
  · refine (Clause.eval_eq_true_iff _ _).mpr ?_
    by_cases h1 : j.val < m ∧ j.val = k.val
    · refine ⟨⟨qVar j' k, false⟩, by simp [holeInjClause], ?_⟩
      simp [Lit.eval]
      omega
    · refine ⟨⟨qVar j k, false⟩, by simp [holeInjClause], ?_⟩
      simp [Lit.eval, h1]

/-- Any satisfying assignment of `relWPHPCNF m r n` forces `m ≤ n` and `m ≤ r`. -/
theorem relWPHPCNF_le_of_eval_true {m r n : Nat} {a : Assignment (relVarCount m r n)}
    (ha : (relWPHPCNF m r n).eval a = true) : m ≤ n ∧ m ≤ r := by
  have hall := (CNF.eval_eq_true_iff _ _).mp ha
  have hpig : ∀ i : Fin m, ∃ j ∈ List.finRange r, a (pVar (n := n) i j) = true := fun i => by
    have hc := (Clause.eval_eq_true_iff _ _).mp (hall _ (pigeonClause_mem i))
    rcases hc with ⟨l, hl, hlev⟩
    rcases List.mem_map.mp hl with ⟨j, hj, rfl⟩
    exact ⟨j, hj, by simpa [Lit.eval] using hlev⟩
  let f : Fin m → Fin r := fun i => (findWitness (List.finRange r) (fun j => a (pVar i j)) (hpig i)).1
  have hf_true : ∀ i : Fin m, a (pVar (n := n) i (f i)) = true := fun i =>
    (findWitness (List.finRange r) (fun j => a (pVar i j)) (hpig i)).2.2
  have hf_inj : ∀ i₁ i₂ : Fin m, f i₁ = f i₂ → i₁ = i₂ := by
    intro i₁ i₂ heq
    by_contra hne
    have hlt_or : i₁.val < i₂.val ∨ i₂.val < i₁.val := by
      have : i₁.val ≠ i₂.val := fun hv => hne (Fin.ext hv)
      omega
    rcases hlt_or with hlt | hlt
    · have hc := (Clause.eval_eq_true_iff _ _).mp (hall _ (pigInjClause_mem hlt (f i₁)))
      rcases hc with ⟨l, hl, hlev⟩
      simp only [pigInjClause, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simp [Lit.eval, hf_true i₁] at hlev
      · have h2 := hf_true i₂; rw [← heq] at h2; simp [Lit.eval, h2] at hlev
    · have hc := (Clause.eval_eq_true_iff _ _).mp (hall _ (pigInjClause_mem hlt (f i₂)))
      rcases hc with ⟨l, hl, hlev⟩
      simp only [pigInjClause, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simp [Lit.eval, hf_true i₂] at hlev
      · have h1 := hf_true i₁; rw [heq] at h1; simp [Lit.eval, h1] at hlev
  have hact : ∀ i : Fin m, a (aVar (m := m) (n := n) (f i)) = true := fun i => by
    have hc := (Clause.eval_eq_true_iff _ _).mp (hall _ (landClause_mem i (f i)))
    rcases hc with ⟨l, hl, hlev⟩
    simp only [landClause, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · simp [Lit.eval, hf_true i] at hlev
    · simpa [Lit.eval] using hlev
  have hhole : ∀ i : Fin m, ∃ k ∈ List.finRange n, a (qVar (m := m) (f i) k) = true := fun i => by
    have hc := (Clause.eval_eq_true_iff _ _).mp (hall _ (slotClause_mem (m := m) (n := n) (f i)))
    rcases hc with ⟨l, hl, hlev⟩
    rcases List.mem_cons.mp hl with rfl | hl'
    · simp [Lit.eval, hact i] at hlev
    · rcases List.mem_map.mp hl' with ⟨k, hk, rfl⟩
      exact ⟨k, hk, by simpa [Lit.eval] using hlev⟩
  let g : Fin m → Fin n := fun i =>
    (findWitness (List.finRange n) (fun k => a (qVar (m := m) (f i) k)) (hhole i)).1
  have hg_true : ∀ i : Fin m, a (qVar (m := m) (f i) (g i)) = true := fun i =>
    (findWitness (List.finRange n) (fun k => a (qVar (m := m) (f i) k)) (hhole i)).2.2
  have hg_inj : ∀ i₁ i₂ : Fin m, g i₁ = g i₂ → i₁ = i₂ := by
    intro i₁ i₂ heq
    by_contra hne
    have hfne : f i₁ ≠ f i₂ := fun hf => hne (hf_inj i₁ i₂ hf)
    have hlt_or : (f i₁).val < (f i₂).val ∨ (f i₂).val < (f i₁).val := by
      have : (f i₁).val ≠ (f i₂).val := fun hv => hfne (Fin.ext hv)
      omega
    rcases hlt_or with hlt | hlt
    · have hc := (Clause.eval_eq_true_iff _ _).mp (hall _ (holeInjClause_mem hlt (g i₁)))
      rcases hc with ⟨l, hl, hlev⟩
      simp only [holeInjClause, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · simp [Lit.eval, hact i₁] at hlev
      · simp [Lit.eval, hact i₂] at hlev
      · simp [Lit.eval, hg_true i₁] at hlev
      · have h2 := hg_true i₂; rw [← heq] at h2; simp [Lit.eval, h2] at hlev
    · have hc := (Clause.eval_eq_true_iff _ _).mp (hall _ (holeInjClause_mem hlt (g i₂)))
      rcases hc with ⟨l, hl, hlev⟩
      simp only [holeInjClause, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · simp [Lit.eval, hact i₂] at hlev
      · simp [Lit.eval, hact i₁] at hlev
      · simp [Lit.eval, hg_true i₂] at hlev
      · have h1 := hg_true i₁; rw [heq] at h1; simp [Lit.eval, h1] at hlev
  have hnd_r : ((List.finRange m).map f).Nodup :=
    List.Nodup.map (fun _ _ h => hf_inj _ _ h) (List.nodup_finRange m)
  have hnd_n : ((List.finRange m).map g).Nodup :=
    List.Nodup.map (fun _ _ h => hg_inj _ _ h) (List.nodup_finRange m)
  have hmr : m ≤ r := by
    have h := nodup_length_le_of_subset ((List.finRange m).map f) (List.finRange r) hnd_r
      (fun _ _ => List.mem_finRange _)
    simpa [List.length_map, List.length_finRange] using h
  have hmn : m ≤ n := by
    have h := nodup_length_le_of_subset ((List.finRange m).map g) (List.finRange n) hnd_n
      (fun _ _ => List.mem_finRange _)
    simpa [List.length_map, List.length_finRange] using h
  exact ⟨hmn, hmr⟩

/-- **Exact Satisfiability of `relWPHPCNF m r n`:**
`relWPHPCNF m r n` is satisfiable iff `m ≤ n ∧ m ≤ r`. -/
theorem relWPHPCNF_satisfiable_iff (m r n : Nat) :
    (∃ a : Assignment (relVarCount m r n), (relWPHPCNF m r n).eval a = true) ↔ m ≤ n ∧ m ≤ r := by
  constructor
  · rintro ⟨a, ha⟩
    exact relWPHPCNF_le_of_eval_true ha
  · rintro ⟨hmn, hmr⟩
    exact ⟨relIdentityAssign, relIdentityAssign_eval_true hmn hmr⟩

/-- **General Unsatisfiability Characterization:**
`relWPHPCNF m r n` is unsatisfiable iff `n < m ∨ r < m`. -/
theorem relWPHPCNF_unsat_iff_gen (m r n : Nat) :
    (relWPHPCNF m r n).Unsatisfiable ↔ n < m ∨ r < m := by
  constructor
  · intro hunsat
    by_contra hnot
    have hmn : m ≤ n := by omega
    have hmr : m ≤ r := by omega
    have ht := relIdentityAssign_eval_true (m := m) (r := r) (n := n) hmn hmr
    have hf := hunsat relIdentityAssign
    rw [ht] at hf; cases hf
  · intro hor a
    cases ha : (relWPHPCNF m r n).eval a with
    | false => rfl
    | true =>
        have ⟨hmn, hmr⟩ := relWPHPCNF_le_of_eval_true ha
        omega

/-- **Exact Semantic Unsatisfiability (`relWPHPCNF_unsat_iff`):**
Whenever the resting universe is large enough (`m ≤ r`), `relWPHPCNF m r n` is unsatisfiable
iff `n < m`, independently of the resting-set size `r`. -/
theorem relWPHPCNF_unsat_iff {m r n : Nat} (hmr : m ≤ r) :
    (relWPHPCNF m r n).Unsatisfiable ↔ n < m := by
  rw [relWPHPCNF_unsat_iff_gen]
  omega

/-- Direct unsatisfiability when `n < m` (for any `r`). -/
theorem relWPHPCNF_unsat_of_lt {m r n : Nat} (hnm : n < m) :
    (relWPHPCNF m r n).Unsatisfiable :=
  (relWPHPCNF_unsat_iff_gen m r n).mpr (Or.inl hnm)

/-! ## Section 4: Exact Clause Count, Clause Width, and `Res(k)` Baseline -/

private theorem length_filter_gt_range :
    ∀ (N k : Nat), ((List.range N).filter (fun x => decide (k < x))).length = N - (k + 1)
  | 0, _ => by simp
  | N + 1, k => by
      rw [List.range_succ, List.filter_append, List.length_append, length_filter_gt_range N k]
      simp only [List.filter_cons, List.filter_nil]
      by_cases hk : k < N
      · simp [hk]; omega
      · simp [hk]; omega

private theorem map_val_finRange (N : Nat) : (List.finRange N).map Fin.val = List.range N := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private theorem length_filter_gt_finRange (N : Nat) (i : Fin N) :
    ((List.finRange N).filter (fun i' => decide (i.val < i'.val))).length = N - (i.val + 1) := by
  have hmap : ((List.finRange N).filter (fun i' => decide (i.val < i'.val))).map Fin.val =
      (List.range N).filter (fun x => decide (i.val < x)) := by
    have hfr : (List.finRange N).map Fin.val = List.range N := map_val_finRange N
    rw [← hfr, List.filter_map]
    rfl
  rw [← List.length_map (f := Fin.val), hmap, length_filter_gt_range]

private theorem sum_sub_succ_range :
    ∀ N : Nat, ((List.range N).map (fun k => N - (k + 1))).sum = N * (N - 1) / 2
  | 0 => rfl
  | N + 1 => by
      have h1 : ∀ k ∈ List.range N, N + 1 - (k + 1) = (N - (k + 1)) + 1 := by
        intro k hk
        have hlt := List.mem_range.mp hk
        omega
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton, Nat.sub_self, Nat.add_zero]
      have hmap : (List.range N).map (fun k => N + 1 - (k + 1)) =
          (List.range N).map (fun k => (N - (k + 1)) + 1) :=
        List.map_congr_left h1
      rw [hmap]
      have hsum_add : ∀ (l : List Nat) (f : Nat → Nat),
          (l.map (fun k => f k + 1)).sum = (l.map f).sum + l.length := by
        intro l f
        induction l with
        | nil => simp
        | cons x xs ih => simp [ih]; omega
      rw [hsum_add, sum_sub_succ_range N, List.length_range]
      have hmul : (N + 1) * N = N * (N - 1) + 2 * N := by
        cases N with
        | zero => rfl
        | succ m =>
            change (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1)
            ring
      have heven : N * (N - 1) % 2 = 0 := by
        cases N with
        | zero => decide
        | succ m =>
            change (m + 1) * m % 2 = 0
            rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
            · have h2 : (m + 1) * m = 2 * ((m + 1) * t) := by rw [ht]; ring
              rw [h2]; omega
            · have h2 : (m + 1) * m = 2 * ((t + 1) * m) := by rw [ht]; ring
              rw [h2]; omega
      change N * (N - 1) / 2 + N = (N + 1) * N / 2
      rw [hmul]
      omega

private theorem length_ordered_pairs (N c : Nat) (g : Fin N → Fin N → List (Clause c))
    (M : Nat) (hg : ∀ i i' : Fin N, (g i i').length = M) :
    ((List.finRange N).flatMap (fun i =>
      ((List.finRange N).filter (fun i' => decide (i.val < i'.val))).flatMap (fun i' =>
        g i i'))).length = M * (N * (N - 1) / 2) := by
  have hfm : ∀ (α β : Type) (l : List α) (f : α → List β) (k : Nat),
      (∀ x ∈ l, (f x).length = k) → (l.flatMap f).length = l.length * k := by
    intro α β l f k hk
    induction l with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        rw [hk x List.mem_cons_self, ih (fun y hy => hk y (List.mem_cons_of_mem x hy))]
        ring
  have h1 : ∀ (l : List (Fin N)),
      (l.flatMap (fun i =>
        ((List.finRange N).filter (fun i' => decide (i.val < i'.val))).flatMap (fun i' =>
          g i i'))).length =
      M * (l.map (fun i => N - (i.val + 1))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons]
        have hin := hfm _ _
          ((List.finRange N).filter (fun i' => decide (x.val < i'.val)))
          (fun i' => g x i') M (fun i' _ => hg x i')
        rw [hin, length_filter_gt_finRange]
        ring
  rw [h1 (List.finRange N)]
  have hmap : (List.finRange N).map (fun i => N - (i.val + 1)) =
      (List.range N).map (fun k => N - (k + 1)) := by
    rw [← map_val_finRange N, List.map_map]
    rfl
  rw [hmap, sum_sub_succ_range]

/-- **Exact Clause Count of `relWPHPCNF m r n`:**
`m` pigeon clauses, `r * C(m, 2)` pigeon-injectivity clauses, `m * r` landing clauses, `r` slot
clauses, and `n * C(r, 2)` hole-injectivity clauses. -/
theorem relWPHPCNF_length (m r n : Nat) :
    (relWPHPCNF m r n).length =
      m + r * (m * (m - 1) / 2) + m * r + r + n * (r * (r - 1) / 2) := by
  unfold relWPHPCNF
  simp only [List.length_append, List.length_map, List.length_finRange]
  have h1 := length_ordered_pairs m (relVarCount m r n)
    (fun i i' => (List.finRange r).map (pigInjClause n i i')) r
    (fun _ _ => by simp)
  have h2 : ((List.finRange m).flatMap (fun i => (List.finRange r).map (landClause n i))).length =
      m * r := by
    have haux : ∀ (l : List (Fin m)),
        (l.flatMap (fun i => (List.finRange r).map (landClause n i))).length = l.length * r := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
            List.length_cons, ih]
          ring
    rw [haux, List.length_finRange]
  have h3 := length_ordered_pairs r (relVarCount m r n)
    (fun j j' => (List.finRange n).map (holeInjClause (m := m) j j')) n
    (fun _ _ => by simp)
  rw [h1, h2, h3]

/-- Every clause of `relWPHPCNF m r n` has length at most `max (max r (n + 1)) 4`. -/
theorem relWPHPCNF_clause_length_le {m r n : Nat} {c : Clause (relVarCount m r n)}
    (hc : c ∈ relWPHPCNF m r n) : c.length ≤ max (max r (n + 1)) 4 := by
  rcases mem_relWPHPCNF_iff.mp hc with
    ⟨i, rfl⟩ | ⟨i, i', j, _, rfl⟩ | ⟨i, j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, j', k, _, rfl⟩
  · simp only [pigeonClause, List.length_map, List.length_finRange]; omega
  · simp only [pigInjClause, List.length_cons, List.length_nil]; omega
  · simp only [landClause, List.length_cons, List.length_nil]; omega
  · simp only [slotClause, List.length_cons, List.length_map, List.length_finRange]; omega
  · simp only [holeInjClause, List.length_cons, List.length_nil]; omega

/-- Clause width upper bound for `relWPHPCNF m r n`. -/
theorem cnfWidth_relWPHPCNF_le (m r n : Nat) :
    cnfWidth (relWPHPCNF m r n) ≤ max (max r (n + 1)) 4 := by
  refine cnfWidth_le_of_all fun c hc => ?_
  have h1 : clauseWidth c ≤ c.length := length_dedupLits_le c
  exact Nat.le_trans h1 (relWPHPCNF_clause_length_le hc)

/-- **`Res(k)` Soundness Baseline for `relWPHPCNF m r n`:**
Every `ResKProof k (relWPHPCNF m r n)` certifies `n < m ∨ r < m`. -/
theorem relWPHP_resK_sound {k m r n : Nat} (π : ResKProof k (relWPHPCNF m r n)) :
    n < m ∨ r < m :=
  (relWPHPCNF_unsat_iff_gen m r n).mp (resK_sound π)

/-- When `m ≤ r`, every `Res(k)` refutation of `relWPHPCNF m r n` certifies `n < m`. -/
theorem relWPHP_resK_sound_of_le {k m r n : Nat} (hmr : m ≤ r)
    (π : ResKProof k (relWPHPCNF m r n)) : n < m :=
  (relWPHPCNF_unsat_iff hmr).mp (resK_sound π)

/-- Every `Res(k)` refutation of `relWPHPCNF m r n` has `1 ≤ π.lineCount < π.symbolSize` and
`2 ≤ π.symbolSize`. -/
theorem relWPHP_resK_size_baseline {k m r n : Nat} (π : ResKProof k (relWPHPCNF m r n)) :
    1 ≤ π.lineCount ∧ π.lineCount < π.symbolSize ∧ 2 ≤ π.symbolSize :=
  ⟨π.one_le_lineCount, π.lineCount_lt_symbolSize, π.two_le_symbolSize⟩

/-! ## Section 5: AMO Structured Partial-Matching Restrictions -/

/-- A partial matching structure for `relWPHPCNF m r n`:
- `pig i = some j` assigns witness pigeon `i` to resting place `j`;
- `slot j = none` leaves resting place `j` undecided;
- `slot j = some none` marks resting place `j` inactive (`R_j = false`);
- `slot j = some (some k)` marks resting place `j` active (`R_j = true`) and maps it to hole `k`. -/
structure AMOStructure (m r n : Nat) where
  pig : Fin m → Option (Fin r)
  slot : Fin r → Option (Option (Fin n))

/-- Consistency (partial-matching injectivity) invariant for an `AMOStructure m r n`. -/
def AMOStructure.Good {m r n : Nat} (S : AMOStructure m r n) : Prop :=
  (∀ i j, S.pig i = some j → ∃ k, S.slot j = some (some k)) ∧
  (∀ i₁ i₂ j, S.pig i₁ = some j → S.pig i₂ = some j → i₁ = i₂) ∧
  (∀ j₁ j₂ k, S.slot j₁ = some (some k) → S.slot j₂ = some (some k) → j₁ = j₂)

/-- The empty AMO partial-matching structure. -/
def AMOStructure.empty (m r n : Nat) : AMOStructure m r n where
  pig := fun _ => none
  slot := fun _ => none

/-- The empty AMO structure is good. -/
theorem AMOStructure.empty_good (m r n : Nat) : (AMOStructure.empty m r n).Good := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ h; cases h
  · intro _ _ _ h _; cases h
  · intro _ _ _ h _; cases h

/-- List of pigeons decided by `S`. -/
def AMOStructure.decidedPigs {m r n : Nat} (S : AMOStructure m r n) : List (Fin m) :=
  (List.finRange m).filter (fun i => (S.pig i).isSome)

/-- List of resting places decided (active or inactive) by `S`. -/
def AMOStructure.decidedSlots {m r n : Nat} (S : AMOStructure m r n) : List (Fin r) :=
  (List.finRange r).filter (fun j => (S.slot j).isSome)

/-- List of resting places declared active by `S`. -/
def AMOStructure.activeSlots {m r n : Nat} (S : AMOStructure m r n) : List (Fin r) :=
  (List.finRange r).filter (fun j => match S.slot j with | some (some _) => true | _ => false)

/-- List of holes occupied by active resting places of `S`. -/
def AMOStructure.usedHoles {m r n : Nat} (S : AMOStructure m r n) : List (Fin n) :=
  (List.finRange n).filter (fun k =>
    (List.finRange r).any (fun j => decide (S.slot j = some (some k))))

/-- Total number of decided pigeons plus decided resting places in `S`. -/
def AMOStructure.size {m r n : Nat} (S : AMOStructure m r n) : Nat :=
  S.decidedPigs.length + S.decidedSlots.length

/-- The empty structure has size `0`. -/
@[simp] theorem AMOStructure.empty_size (m r n : Nat) : (AMOStructure.empty m r n).size = 0 := by
  dsimp only [AMOStructure.size, AMOStructure.decidedPigs, AMOStructure.decidedSlots,
    AMOStructure.empty]
  have h1 : ∀ (α : Type) (l : List α), (l.filter (fun _ => false)).length = 0 := fun _ l => by
    induction l with | nil => rfl | cons _ _ ih => exact ih
  simp [h1]

/-- Number of used holes is bounded by number of decided slots for any `AMOStructure`. -/
theorem AMOStructure.usedHoles_length_le_decidedSlots {m r n : Nat} (S : AMOStructure m r n) :
    S.usedHoles.length ≤ S.decidedSlots.length := by
  have hpick : ∀ k ∈ S.usedHoles, ∃ j ∈ S.decidedSlots, S.slot j = some (some k) := by
    intro k hk
    have hfilt := (List.mem_filter.mp hk).2
    rcases List.any_eq_true.mp hfilt with ⟨j, _, hj⟩
    have hjeq : S.slot j = some (some k) := of_decide_eq_true hj
    refine ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by rw [hjeq]; rfl⟩, hjeq⟩
  let mapSlot : Fin r → Option (Fin n) := fun j =>
    match S.slot j with
    | some (some k) => some k
    | _ => none
  have hsub : ∀ k ∈ S.usedHoles, k ∈ S.decidedSlots.filterMap mapSlot := by
    intro k hk
    rcases hpick k hk with ⟨j, hj, hjeq⟩
    refine List.mem_filterMap.mpr ⟨j, hj, ?_⟩
    dsimp only [mapSlot]; rw [hjeq]
  have hnd : S.usedHoles.Nodup := List.Nodup.filter _ (List.nodup_finRange n)
  have hle := nodup_length_le_of_subset S.usedHoles (S.decidedSlots.filterMap mapSlot) hnd hsub
  have hfm : ∀ (l : List (Fin r)), (l.filterMap mapSlot).length ≤ l.length := fun l => by
    induction l with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
        dsimp only [List.filterMap]
        cases mapSlot x with
        | none => exact Nat.le_trans ih (Nat.le_succ _)
        | some _ => exact Nat.succ_le_succ ih
  exact Nat.le_trans hle (hfm S.decidedSlots)

/-- Used holes are bounded by `S.size`. -/
theorem AMOStructure.usedHoles_length_le_size {m r n : Nat} (S : AMOStructure m r n) :
    S.usedHoles.length ≤ S.size :=
  Nat.le_trans S.usedHoles_length_le_decidedSlots (Nat.le_add_left _ _)

/-- Decided slots are bounded by `S.size`. -/
theorem AMOStructure.decidedSlots_length_le_size {m r n : Nat} (S : AMOStructure m r n) :
    S.decidedSlots.length ≤ S.size :=
  Nat.le_add_left _ _

/-- Extension partial order on AMO partial-matching structures. -/
def AMOStructure.Le {m r n : Nat} (S₁ S₂ : AMOStructure m r n) : Prop :=
  (∀ i j, S₁.pig i = some j → S₂.pig i = some j) ∧
  (∀ j o, S₁.slot j = some o → S₂.slot j = some o)

/-- Reflexivity of `AMOStructure.Le`. -/
theorem AMOStructure.Le.refl {m r n : Nat} (S : AMOStructure m r n) : S.Le S :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

/-- Transitivity of `AMOStructure.Le`. -/
theorem AMOStructure.Le.trans {m r n : Nat} {S₁ S₂ S₃ : AMOStructure m r n}
    (h12 : S₁.Le S₂) (h23 : S₂.Le S₃) : S₁.Le S₃ :=
  ⟨fun i j h => h23.1 i j (h12.1 i j h), fun j o h => h23.2 j o (h12.2 j o h)⟩

/-- Every structure extends `AMOStructure.empty`. -/
theorem AMOStructure.empty_le {m r n : Nat} (S : AMOStructure m r n) :
    (AMOStructure.empty m r n).Le S := by
  refine ⟨?_, ?_⟩
  · intro _ _ h; cases h
  · intro _ _ h; cases h

/-- Partial propositional restriction induced by an `AMOStructure m r n`. -/
def AMOStructure.toRes {m r n : Nat} (S : AMOStructure m r n) : PartialRes (relVarCount m r n) :=
  fun v =>
    match relDecode v with
    | .pig i j =>
        match S.pig i with
        | some j' => some (decide (j' = j))
        | none =>
            if (List.finRange m).any (fun i' => decide (S.pig i' = some j)) then some false
            else if S.slot j = some none then some false
            else none
    | .act j =>
        match S.slot j with
        | none => none
        | some none => some false
        | some (some _) => some true
    | .hole j k =>
        match S.slot j with
        | some (some k') => some (decide (k' = k))
        | some none => some false
        | none =>
            if (List.finRange r).any (fun j' => decide (S.slot j' = some (some k))) then
              some false
            else none

/-- `AMOStructure.toRes` is monotone under structure extension into any good structure. -/
theorem AMOStructure.toRes_mono {m r n : Nat} {S₁ S₂ : AMOStructure m r n}
    (hle : S₁.Le S₂) (hG₂ : S₂.Good) {v : Fin (relVarCount m r n)} {b : Bool}
    (h : S₁.toRes v = some b) : S₂.toRes v = some b := by
  dsimp only [AMOStructure.toRes] at h ⊢
  cases hv : relDecode v with
  | pig i j =>
      rw [hv] at h; dsimp only at h ⊢
      cases hp1 : S₁.pig i with
      | some j' =>
          rw [hp1] at h; dsimp only at h
          rw [hle.1 i j' hp1]
          exact h
      | none =>
          rw [hp1] at h; dsimp only at h
          split at h
          case isTrue hany =>
            rcases List.any_eq_true.mp hany with ⟨i', _, hi'⟩
            have h2i' : S₂.pig i' = some j := hle.1 i' j (of_decide_eq_true hi')
            cases hp2 : S₂.pig i with
            | some j' =>
                have hne : j' ≠ j := fun heq => by
                  subst heq
                  have hii' := hG₂.2.1 i i' j' hp2 h2i'
                  subst hii'
                  rw [of_decide_eq_true hi'] at hp1; cases hp1
                simpa [hne] using h
            | none =>
                have hany2 : (List.finRange m).any (fun i'' => decide (S₂.pig i'' = some j)) = true :=
                  List.any_eq_true.mpr ⟨i', List.mem_finRange i', decide_eq_true h2i'⟩
                simpa [hany2] using h
          case isFalse hna =>
            split at h
            case isTrue hsn =>
              have hsn2 : S₂.slot j = some none := hle.2 j none hsn
              cases hp2 : S₂.pig i with
              | some j' =>
                  have hne : j' ≠ j := fun heq => by
                    subst heq
                    obtain ⟨k, hk⟩ := hG₂.1 i j' hp2
                    rw [hsn2] at hk; cases hk
                  simpa [hne] using h
              | none =>
                  by_cases hany2 : (List.finRange m).any (fun i'' => decide (S₂.pig i'' = some j)) = true
                  · simpa [hany2] using h
                  · simpa [hany2, hsn2] using h
            case isFalse => cases h
  | act j =>
      rw [hv] at h; dsimp only at h ⊢
      cases hs1 : S₁.slot j with
      | none => rw [hs1] at h; cases h
      | some o =>
          rw [hs1] at h
          rw [hle.2 j o hs1]
          exact h
  | hole j k =>
      rw [hv] at h; dsimp only at h ⊢
      cases hs1 : S₁.slot j with
      | some o =>
          rw [hs1] at h
          rw [hle.2 j o hs1]
          cases o <;> exact h
      | none =>
          rw [hs1] at h; dsimp only at h
          split at h
          case isTrue hany =>
            rcases List.any_eq_true.mp hany with ⟨j', _, hj'⟩
            have h2j' : S₂.slot j' = some (some k) := hle.2 j' (some k) (of_decide_eq_true hj')
            cases hs2 : S₂.slot j with
            | some o =>
                cases o with
                | none => exact h
                | some k' =>
                    have hne : k' ≠ k := fun heq => by
                      subst heq
                      have hjj' := hG₂.2.2 j j' k' hs2 h2j'
                      subst hjj'
                      rw [of_decide_eq_true hj'] at hs1; cases hs1
                    simpa [hne] using h
            | none =>
                have hany2 :
                    (List.finRange r).any (fun j'' => decide (S₂.slot j'' = some (some k))) = true :=
                  List.any_eq_true.mpr ⟨j', List.mem_finRange j', decide_eq_true h2j'⟩
                simpa [hany2] using h
          case isFalse => cases h

/-- `AMOStructure.empty` induces the completely free partial restriction `fun _ => none`. -/
@[simp] theorem AMOStructure.empty_toRes (m r n : Nat) (v : Fin (relVarCount m r n)) :
    (AMOStructure.empty m r n).toRes v = none := by
  dsimp only [AMOStructure.toRes, AMOStructure.empty]
  cases relDecode v with
  | pig i j =>
      have hf : (List.finRange m).any (fun _ => false) = false := by
        induction List.finRange m with | nil => rfl | cons _ _ ih => exact ih
      simp [hf]
  | act j => rfl
  | hole j k =>
      have hf : (List.finRange r).any (fun _ => false) = false := by
        induction List.finRange r with | nil => rfl | cons _ _ ih => exact ih
      simp [hf]

/-- A valid AMO structured partial-matching restriction on `relWPHPCNF m r n`. -/
abbrev AMORestriction (m r n : Nat) := { S : AMOStructure m r n // S.Good }

/-- The empty `AMORestriction`. -/
def AMORestriction.empty (m r n : Nat) : AMORestriction m r n :=
  ⟨AMOStructure.empty m r n, AMOStructure.empty_good m r n⟩

/-- Finding an undecided resting place when `S.decidedSlots.length < r`. -/
theorem AMOStructure.exists_free_slot {m r n : Nat} (S : AMOStructure m r n)
    (hlt : S.decidedSlots.length < r) : ∃ j : Fin r, S.slot j = none := by
  by_contra hnone
  have hall : ∀ j : Fin r, (S.slot j).isSome = true := fun j => by
    cases hs : S.slot j with
    | none => exact absurd ⟨j, hs⟩ hnone
    | some _ => rfl
  have hsub : ∀ j ∈ List.finRange r, j ∈ S.decidedSlots := fun j hj =>
    List.mem_filter.mpr ⟨hj, hall j⟩
  have hle := nodup_length_le_of_subset (List.finRange r) S.decidedSlots (List.nodup_finRange r) hsub
  rw [List.length_finRange] at hle
  omega

/-- Finding an unoccupied hole when `S.usedHoles.length < n`. -/
theorem AMOStructure.exists_free_hole {m r n : Nat} (S : AMOStructure m r n)
    (hlt : S.usedHoles.length < n) : ∃ k : Fin n, ∀ j : Fin r, S.slot j ≠ some (some k) := by
  by_contra hnone
  have hall : ∀ k : Fin n,
      (List.finRange r).any (fun j => decide (S.slot j = some (some k))) = true := fun k => by
    by_contra hnot
    have hf : ∀ j : Fin r, S.slot j ≠ some (some k) := fun j heq =>
      hnot (List.any_eq_true.mpr ⟨j, List.mem_finRange j, decide_eq_true heq⟩)
    exact hnone ⟨k, hf⟩
  have hsub : ∀ k ∈ List.finRange n, k ∈ S.usedHoles := fun k hk =>
    List.mem_filter.mpr ⟨hk, hall k⟩
  have hle := nodup_length_le_of_subset (List.finRange n) S.usedHoles (List.nodup_finRange n) hsub
  rw [List.length_finRange] at hle
  omega

/-- No good `AMOStructure` with at least one undecided resting place falsifies any clause of
`relWPHPCNF m r n`. -/
theorem AMOStructure.toRes_not_falsify {m r n : Nat} {S : AMOStructure m r n}
    (hG : S.Good) (hfree : S.decidedSlots.length < r)
    {c : Clause (relVarCount m r n)} (hc : c ∈ relWPHPCNF m r n) :
    applyResClause S.toRes c ≠ some [] := by
  intro heq
  dsimp only [applyResClause] at heq
  split at heq
  case isTrue => cases heq
  case isFalse hnsat =>
    have hfilt : c.filter (fun l => !(litKilledBy S.toRes l)) = [] := Option.some.inj heq
    have hall_kill : ∀ l ∈ c, litKilledBy S.toRes l = true := fun l hl => by
      by_contra hnk
      have hnt : (!(litKilledBy S.toRes l)) = true := by
        cases hlk : litKilledBy S.toRes l with
        | false => rfl
        | true => exact absurd hlk hnk
      have hmem : l ∈ c.filter (fun l => !(litKilledBy S.toRes l)) := List.mem_filter.mpr ⟨hl, hnt⟩
      rw [hfilt] at hmem; cases hmem
    have hkill_eq : ∀ (v : Fin (relVarCount m r n)) (b : Bool),
        ⟨v, b⟩ ∈ c → S.toRes v = some (!b) := fun v b hmem => by
      have hk := hall_kill ⟨v, b⟩ hmem
      dsimp only [litKilledBy] at hk
      cases hr : S.toRes v with
      | none => rw [hr] at hk; cases hk
      | some b' =>
          rw [hr] at hk
          cases b <;> cases b' <;> simp at hk ⊢
    rcases mem_relWPHPCNF_iff.mp hc with
      ⟨i, rfl⟩ | ⟨i, i', j, hlt, rfl⟩ | ⟨i, j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, j', k, hlt, rfl⟩
    · cases hp : S.pig i with
      | some j =>
          have hk := hkill_eq (pVar i j) true
            (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
          dsimp only [AMOStructure.toRes] at hk
          rw [relDecode_pVar] at hk; dsimp only at hk; rw [hp] at hk
          simp at hk
      | none =>
          obtain ⟨j, hjfree⟩ := S.exists_free_slot hfree
          have hk := hkill_eq (pVar i j) true
            (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
          dsimp only [AMOStructure.toRes] at hk
          rw [relDecode_pVar] at hk; dsimp only at hk; rw [hp] at hk
          have hno : (List.finRange m).any (fun i' => decide (S.pig i' = some j)) = false := by
            cases hany : (List.finRange m).any (fun i' => decide (S.pig i' = some j)) with
            | false => rfl
            | true =>
                rcases List.any_eq_true.mp hany with ⟨i', _, hi'⟩
                obtain ⟨k', hk'⟩ := hG.1 i' j (of_decide_eq_true hi')
                rw [hjfree] at hk'; cases hk'
          simp [hno, hjfree] at hk
    · have hk1 := hkill_eq (pVar i j) false (by simp [pigInjClause])
      have hk2 := hkill_eq (pVar i' j) false (by simp [pigInjClause])
      dsimp only [AMOStructure.toRes] at hk1 hk2
      rw [relDecode_pVar] at hk1 hk2; dsimp only at hk1 hk2
      cases hp1 : S.pig i with
      | none =>
          rw [hp1] at hk1; dsimp only at hk1
          by_cases h1 : (List.finRange m).any (fun i'' => decide (S.pig i'' = some j)) = true
          · simp [h1] at hk1
          · by_cases h2 : S.slot j = some none <;> simp [h1, h2] at hk1
      | some j1 =>
          rw [hp1] at hk1; dsimp only at hk1
          have hj1 : j1 = j := of_decide_eq_true (Option.some.inj hk1)
          subst hj1
          cases hp2 : S.pig i' with
          | none =>
              rw [hp2] at hk2; dsimp only at hk2
              by_cases h1 : (List.finRange m).any (fun i'' => decide (S.pig i'' = some j1)) = true
              · simp [h1] at hk2
              · by_cases h2 : S.slot j1 = some none <;> simp [h1, h2] at hk2
          | some j2 =>
              rw [hp2] at hk2; dsimp only at hk2
              have hj2 : j2 = j1 := of_decide_eq_true (Option.some.inj hk2)
              rw [hj2] at hp2
              have hii' := hG.2.1 i i' j1 hp1 hp2
              subst hii'; omega
    · have hk1 := hkill_eq (pVar i j) false (by simp [landClause])
      have hk2 := hkill_eq (aVar j) true (by simp [landClause])
      dsimp only [AMOStructure.toRes] at hk1 hk2
      rw [relDecode_pVar] at hk1; rw [relDecode_aVar] at hk2; dsimp only at hk1 hk2
      cases hp : S.pig i with
      | none =>
          rw [hp] at hk1; dsimp only at hk1
          by_cases h1 : (List.finRange m).any (fun i'' => decide (S.pig i'' = some j)) = true
          · simp [h1] at hk1
          · by_cases h2 : S.slot j = some none <;> simp [h1, h2] at hk1
      | some j1 =>
          rw [hp] at hk1; dsimp only at hk1
          have hj1 : j1 = j := of_decide_eq_true (Option.some.inj hk1)
          subst hj1
          obtain ⟨k, hkslot⟩ := hG.1 i j1 hp
          rw [hkslot] at hk2; cases hk2
    · have hk1 := hkill_eq (aVar j) false List.mem_cons_self
      dsimp only [AMOStructure.toRes] at hk1
      rw [relDecode_aVar] at hk1; dsimp only at hk1
      cases hs : S.slot j with
      | none => rw [hs] at hk1; cases hk1
      | some o =>
          cases o with
          | none => rw [hs] at hk1; cases hk1
          | some k =>
              have hk2 := hkill_eq (qVar j k) true
                (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
              dsimp only [AMOStructure.toRes] at hk2
              rw [relDecode_qVar] at hk2; dsimp only at hk2; rw [hs] at hk2
              simp at hk2
    · have hk3 := hkill_eq (qVar j k) false (by simp [holeInjClause])
      have hk4 := hkill_eq (qVar j' k) false (by simp [holeInjClause])
      dsimp only [AMOStructure.toRes] at hk3 hk4
      rw [relDecode_qVar] at hk3 hk4; dsimp only at hk3 hk4
      cases hs1 : S.slot j with
      | none =>
          rw [hs1] at hk3; dsimp only at hk3
          by_cases h1 : (List.finRange r).any (fun j'' => decide (S.slot j'' = some (some k))) = true <;>
            simp [h1] at hk3
      | some o1 =>
          cases o1 with
          | none => rw [hs1] at hk3; cases hk3
          | some k1 =>
              rw [hs1] at hk3; dsimp only at hk3
              have heq1 : k1 = k := of_decide_eq_true (Option.some.inj hk3)
              subst heq1
              cases hs2 : S.slot j' with
              | none =>
                  rw [hs2] at hk4; dsimp only at hk4
                  by_cases h1 :
                      (List.finRange r).any (fun j'' => decide (S.slot j'' = some (some k1))) = true <;>
                    simp [h1] at hk4
              | some o2 =>
                  cases o2 with
                  | none => rw [hs2] at hk4; cases hk4
                  | some k2 =>
                      rw [hs2] at hk4; dsimp only at hk4
                      have heq2 : k2 = k1 := of_decide_eq_true (Option.some.inj hk4)
                      rw [heq2] at hs2
                      have hjj' := hG.2.2 j j' k1 hs1 hs2
                      subst hjj'; omega

/-- Canonical `t`-matching AMO structure matching pigeon `i < t` to resting place `i` and hole
`i`, leaving the remaining `(m - t, r - t, n - t)` coordinates completely free. -/
def amoCanonicalStruct (m r n t : Nat) (ht_r : t ≤ r) (ht_n : t ≤ n) : AMOStructure m r n where
  pig := fun i => if h : i.val < t then some ⟨i.val, Nat.lt_of_lt_of_le h ht_r⟩ else none
  slot := fun j => if h : j.val < t then some (some ⟨j.val, Nat.lt_of_lt_of_le h ht_n⟩) else none

/-- `amoCanonicalStruct` is a valid good AMO partial matching. -/
theorem amoCanonicalStruct_good (m r n t : Nat) (ht_r : t ≤ r) (ht_n : t ≤ n) :
    (amoCanonicalStruct m r n t ht_r ht_n).Good := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hp
    dsimp only [amoCanonicalStruct] at hp ⊢
    split at hp
    case isTrue hi =>
      have hj : j = ⟨i.val, Nat.lt_of_lt_of_le hi ht_r⟩ := (Option.some.inj hp).symm
      subst hj
      exact ⟨⟨i.val, Nat.lt_of_lt_of_le hi ht_n⟩, by simp [hi]⟩
    case isFalse => cases hp
  · intro i₁ i₂ j h1 h2
    dsimp only [amoCanonicalStruct] at h1 h2
    split at h1
    case isFalse => cases h1
    case isTrue hi1 =>
      split at h2
      case isFalse => cases h2
      case isTrue hi2 =>
        have e1 := Option.some.inj h1
        have e2 := Option.some.inj h2
        have hv : i₁.val = i₂.val := by
          have := congrArg Fin.val (e1.trans e2.symm)
          simpa using this
        exact Fin.ext hv
  · intro j₁ j₂ k h1 h2
    dsimp only [amoCanonicalStruct] at h1 h2
    split at h1
    case isFalse => cases h1
    case isTrue hj1 =>
      split at h2
      case isFalse => cases h2
      case isTrue hj2 =>
        have e1 := Option.some.inj (Option.some.inj h1)
        have e2 := Option.some.inj (Option.some.inj h2)
        have hv : j₁.val = j₂.val := by
          have := congrArg Fin.val (e1.trans e2.symm)
          simpa using this
        exact Fin.ext hv

/-- Packaged canonical `t`-matching `AMORestriction`. -/
def amoCanonical (m r n t : Nat) (ht_r : t ≤ r) (ht_n : t ≤ n) : AMORestriction m r n :=
  ⟨amoCanonicalStruct m r n t ht_r ht_n, amoCanonicalStruct_good m r n t ht_r ht_n⟩

/-- Exact size bound of `amoCanonical`: at most `2 * t`. -/
theorem amoCanonical_size_le (m r n t : Nat) (ht_r : t ≤ r) (ht_n : t ≤ n) :
    (amoCanonical m r n t ht_r ht_n).val.size ≤ 2 * t := by
  have hcount : ∀ (N : Nat),
      ((List.finRange N).filter (fun i => decide (i.val < t))).length ≤ t := fun N => by
    have hnd : (((List.finRange N).filter (fun i => decide (i.val < t))).map Fin.val).Nodup :=
      List.Nodup.map (fun _ _ h => Fin.ext h) (List.Nodup.filter _ (List.nodup_finRange N))
    have hsub : ∀ x ∈ ((List.finRange N).filter (fun i => decide (i.val < t))).map Fin.val,
        x ∈ List.range t := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      exact List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp hi).2)
    have hle := nodup_length_le_of_subset _ (List.range t) hnd hsub
    simpa [List.length_map, List.length_range] using hle
  have h1 : (amoCanonical m r n t ht_r ht_n).val.decidedPigs.length ≤ t := by
    have heq : (amoCanonical m r n t ht_r ht_n).val.decidedPigs =
        (List.finRange m).filter (fun i => decide (i.val < t)) := by
      dsimp only [AMOStructure.decidedPigs, amoCanonical, amoCanonicalStruct]
      congr 1; funext i; by_cases h : i.val < t <;> simp [h]
    rw [heq]; exact hcount m
  have h2 : (amoCanonical m r n t ht_r ht_n).val.decidedSlots.length ≤ t := by
    have heq : (amoCanonical m r n t ht_r ht_n).val.decidedSlots =
        (List.finRange r).filter (fun j => decide (j.val < t)) := by
      dsimp only [AMOStructure.decidedSlots, amoCanonical, amoCanonicalStruct]
      congr 1; funext j; by_cases h : j.val < t <;> simp [h]
    rw [heq]; exact hcount r
  dsimp only [AMOStructure.size]
  omega

/-- Applying a partial restriction never increases clause width. -/
theorem cnfWidth_applyResCNF_le {N : Nat} (ρ : PartialRes N) (cnf : CNF N) :
    cnfWidth (applyResCNF ρ cnf) ≤ cnfWidth cnf := by
  refine cnfWidth_le_of_all fun c' hc' => ?_
  rcases List.mem_filterMap.mp hc' with ⟨c, hc, hres⟩
  dsimp only [applyResClause] at hres
  split at hres
  case isTrue => cases hres
  case isFalse =>
    have hc'eq : c' = c.filter (fun l => !(litKilledBy ρ l)) := (Option.some.inj hres).symm
    subst hc'eq
    exact Nat.le_trans (clauseWidth_filter_le c _) (clauseWidth_le_cnfWidth hc)

/-- Applying `amoCanonical` preserves the `relWPHPCNF` clause-width bound. -/
theorem amoCanonical_residual_width_le (m r n t : Nat) (ht_r : t ≤ r) (ht_n : t ≤ n) :
    cnfWidth (applyResCNF (amoCanonical m r n t ht_r ht_n).val.toRes (relWPHPCNF m r n)) ≤
      max (max r (n + 1)) 4 :=
  Nat.le_trans (cnfWidth_applyResCNF_le _ _) (cnfWidth_relWPHPCNF_le m r n)

/-- **Residual Satisfiability under `amoCanonical`:**
Under `amoCanonical m r n t`, the residual CNF `applyResCNF ρ (relWPHPCNF m r n)` is satisfiable
iff `m - t ≤ n - t ∧ m - t ≤ r - t` (equisatisfiable with `relWPHPCNF (m - t) (r - t) (n - t)`). -/
theorem amoCanonical_residual_satisfiable_iff (m r n t : Nat)
    (ht_m : t ≤ m) (ht_r : t ≤ r) (ht_n : t ≤ n) :
    (∃ a : Assignment (relVarCount m r n),
      (applyResCNF (amoCanonical m r n t ht_r ht_n).val.toRes (relWPHPCNF m r n)).eval a = true) ↔
    m - t ≤ n - t ∧ m - t ≤ r - t := by
  let ρ := (amoCanonical m r n t ht_r ht_n).val.toRes
  constructor
  · rintro ⟨a, ha⟩
    have hfull : (relWPHPCNF m r n).eval (patchAssign ρ a) = true := by
      rwa [applyResCNF_eval] at ha
    have ⟨hmn, hmr⟩ := relWPHPCNF_le_of_eval_true hfull
    omega
  · rintro ⟨hmn', hmr'⟩
    have hmn : m ≤ n := by omega
    have hmr : m ≤ r := by omega
    refine ⟨relIdentityAssign, ?_⟩
    rw [applyResCNF_eval]
    have hpatch : patchAssign ρ relIdentityAssign = relIdentityAssign := by
      funext v
      dsimp only [patchAssign, ρ, AMOStructure.toRes, amoCanonical, amoCanonicalStruct,
        relIdentityAssign]
      cases hv : relDecode v with
      | pig i j =>
          by_cases hi : i.val < t
          · simp only [hi, dite_true, Option.getD_some]
            by_cases hij : i.val = j.val
            · have heq : (⟨i.val, Nat.lt_of_lt_of_le hi ht_r⟩ : Fin r) = j := Fin.ext hij
              simp [heq, hij]
            · have hne : (⟨i.val, Nat.lt_of_lt_of_le hi ht_r⟩ : Fin r) ≠ j :=
                fun heq => hij (congrArg Fin.val heq)
              simp [hne, hij]
          · simp only [hi, dite_false]
            by_cases hj : j.val < t
            · have hany : (List.finRange m).any (fun i' =>
                  decide ((if h : i'.val < t then some ⟨i'.val, Nat.lt_of_lt_of_le h ht_r⟩
                    else none) = some j)) = true := by
                refine List.any_eq_true.mpr
                  ⟨⟨j.val, Nat.lt_of_lt_of_le hj ht_m⟩, List.mem_finRange _, ?_⟩
                simp [hj]
              rw [hany]
              simp only [ite_true, Option.getD_some]
              symm; apply decide_eq_false; omega
            · have hno : (List.finRange m).any (fun i' =>
                  decide ((if h : i'.val < t then some ⟨i'.val, Nat.lt_of_lt_of_le h ht_r⟩
                    else none) = some j)) = false := by
                cases hany : (List.finRange m).any (fun i' =>
                  decide ((if h : i'.val < t then some ⟨i'.val, Nat.lt_of_lt_of_le h ht_r⟩
                    else none) = some j)) with
                | false => rfl
                | true =>
                    rcases List.any_eq_true.mp hany with ⟨i', _, hi'⟩
                    have h' := of_decide_eq_true hi'
                    split at h'
                    case isFalse => cases h'
                    case isTrue hi't =>
                      have := congrArg Fin.val (Option.some.inj h')
                      dsimp at this; omega
              rw [hno]
              simp [hj]
      | act j =>
          by_cases hj : j.val < t
          · simp only [hj, dite_true, Option.getD_some]
            symm; apply decide_eq_true; omega
          · simp [hj]
      | hole j k =>
          by_cases hj : j.val < t
          · simp only [hj, dite_true, Option.getD_some]
            have hjm : j.val < m := Nat.lt_of_lt_of_le hj ht_m
            by_cases hjk : j.val = k.val
            · simp [Fin.ext_iff, hjm, hjk]; omega
            · simp [Fin.ext_iff, hjm, hjk]
          · simp only [hj, dite_false]
            by_cases hk : k.val < t
            · have hany : (List.finRange r).any (fun j' =>
                  decide ((if h : j'.val < t then some (some ⟨j'.val, Nat.lt_of_lt_of_le h ht_n⟩)
                    else none) = some (some k))) = true := by
                refine List.any_eq_true.mpr
                  ⟨⟨k.val, Nat.lt_of_lt_of_le hk ht_r⟩, List.mem_finRange _, ?_⟩
                simp [hk]
              rw [hany]
              simp only [ite_true, Option.getD_some]
              symm; apply decide_eq_false; omega
            · have hno : (List.finRange r).any (fun j' =>
                  decide ((if h : j'.val < t then some (some ⟨j'.val, Nat.lt_of_lt_of_le h ht_n⟩)
                    else none) = some (some k))) = false := by
                cases hany : (List.finRange r).any (fun j' =>
                  decide ((if h : j'.val < t then some (some ⟨j'.val, Nat.lt_of_lt_of_le h ht_n⟩)
                    else none) = some (some k))) with
                | false => rfl
                | true =>
                    rcases List.any_eq_true.mp hany with ⟨j', _, hj'⟩
                    have h' := of_decide_eq_true hj'
                    split at h'
                    case isFalse => cases h'
                    case isTrue hj't =>
                      have := congrArg Fin.val (Option.some.inj (Option.some.inj h'))
                      dsimp at this; omega
              rw [hno]
              rfl
    rw [hpatch]
    exact relIdentityAssign_eval_true hmn hmr

/-- Deterministic resting-layer collapse restriction (`m ≤ r`): fixes `p_{i, j} := (i = j)`,
activates resting places `j < m`, deactivates `j ≥ m`, and leaves `q_{j, k}` free for `j < m`. -/
def amoCollapseRes {m r n : Nat} (_hmr : m ≤ r) : PartialRes (relVarCount m r n) :=
  fun v =>
    match relDecode v with
    | .pig i j => some (decide (i.val = j.val))
    | .act j => some (decide (j.val < m))
    | .hole j _ => if j.val < m then none else some false

end PNP.RelativizedWPHPResting
