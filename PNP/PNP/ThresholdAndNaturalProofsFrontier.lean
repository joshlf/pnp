import PNP.AC0ParityLowerBound

/-!
# `TC^0` Threshold Circuits, Exponential `IP_2` Depth-2 Lower Bound, & Discrepancy Natural-Proofs Frontier (`PNP.ThresholdAndNaturalProofsFrontier`)

This module develops a choice-free (`[propext, Quot.sound]`) formalization of
bounded-depth threshold circuits (`TC^0`), an exponential lower bound for
inner-product mod 2 (`IP_2`) against depth-2 `MAJ ∘ LTF` circuits, and the
Razborov–Rudich natural-proofs barrier for discrepancy:

1. **Formal `TC^0` Circuits & Strict Separation `PARITY ∈ TC^0 \ AC^0[3]`**:
   - Defines unbounded-fan-in `LTFGate n`, majority (`MAJ`), and bounded-depth
     threshold circuits `TC0Circuit` (`InTC0`, `InAC03`).
   - Constructs an explicit depth-2, `≤ 2 * n + 3`-gate, unit-weight circuit
     `parityTC0Circuit n` computing `parityWord` (`parity_in_TC0_depth2`,
     `parity_in_TC0`), and combines it with `AC0ParityLowerBound.parity_not_in_AC0`
     to obtain `parity_separates_TC0_from_AC0_3`.
2. **Exponential Depth-2 `TC^0` (`MAJ ∘ LTF`) Lower Bound for `IP_2` (Pure `Int`)**:
   - Defines `ip2` (`2n`-bit inner product mod 2) and signed Walsh–Hadamard
     entries `hadamardEntry`.
   - Proves row orthogonality (`ip2_row_orthogonality`), pure-`Int`
     Cauchy–Schwarz, Lindsey's lemma (`lindsey_lemma_ip2`), single-threshold
     correlation bounds (`ltf_ip2_correlation_bound`) via `2 * W + 1` prefix
     slicing, the discriminator lemma (`maj_discriminator_lemma`), and the
     exponential lower bound `ip2_depth2_tc0_exp_lower_bound`
     (`2 ^ (n / 2) ≤ (s + 1) * (2 * W + 1)`), contrasted with an explicit
     depth-`≤ 3`, linear-size, unit-weight `TC^0` circuit (`ip2_in_TC0_depth3`).
3. **Discrepancy Naturalization & Depth-3 `TC^0` Frontier**:
   - Defines `highDiscrepancyProp` checking combinatorial-rectangle correlation
     across `(m / 2, m - m / 2)`, proves the exact second-moment identity
     `rectCorr_second_moment`, and derives `LargeDensity highDiscrepancyProp (fun _ => 2)`.
   - Proves usefulness against depth-2 `MAJ ∘ LTF` and small `OracleCircuit`s,
     shows `IP_2` passes `highDiscrepancyProp` (hence depth-3 `TC^0` breaks
     discrepancy), and connects to `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`
     in `discrepancy_razborov_rudich_barrier` and `discrepancy_naturalizes_against_prf`.
-/

namespace PNP.ThresholdAndNaturalProofsFrontier

open PNP.BinaryMachine PNP.OracleCircuit PNP.SATCertificate
open PNP.ConstructiveKarpLipton PNP.NaturalProofsBarrier PNP.AC0ParityLowerBound

/-- Binary word type `List Bool`, aliased from `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Pure `Int` / `Nat` Summation, Cauchy–Schwarz, & Splitting Helpers -/

/-- Sum of an `Int`-valued function over a list. -/
def intSum {α : Type} (l : List α) (f : α → Int) : Int := l.foldl (fun acc a => acc + f a) 0
/-- Sum of a `Nat`-valued function over a list. -/
def natSum {α : Type} (l : List α) (f : α → Nat) : Nat := l.foldl (fun acc a => acc + f a) 0

private theorem intSum_shift {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc a => acc + f a) init = init + intSum l f := by
  induction l generalizing init with | nil => exact (Int.add_zero init).symm | cons a l ih =>
    simp only [intSum, List.foldl_cons, Int.zero_add] at ih ⊢; rw [ih (init + f a), ih (f a), Int.add_assoc]

/-- `intSum` over the empty list is `0`. -/
@[simp] theorem intSum_nil {α : Type} (f : α → Int) : intSum [] f = 0 := rfl
/-- `intSum` splits off the head element `a` of `a :: l`. -/
@[simp] theorem intSum_cons {α : Type} (a : α) (l : List α) (f : α → Int) : intSum (a :: l) f = f a + intSum l f := by
  simp only [intSum, List.foldl_cons, Int.zero_add]; exact intSum_shift l f (f a)
/-- `intSum` distributes over list concatenation `l₁ ++ l₂`. -/
theorem intSum_append {α : Type} (l₁ l₂ : List α) (f : α → Int) : intSum (l₁ ++ l₂) f = intSum l₁ f + intSum l₂ f := by
  induction l₁ with | nil => simp only [List.nil_append, intSum_nil, Int.zero_add] | cons _ _ ih => simp only [List.cons_append, intSum_cons, ih, Int.add_assoc]
/-- `intSum` over a mapped list `l.map g` equals summing `f ∘ g` over `l`. -/
theorem intSum_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) : intSum (l.map g) f = intSum l (fun a => f (g a)) := by
  induction l with | nil => rfl | cons _ _ ih => simp only [List.map_cons, intSum_cons, ih]
/-- Extensionality for `intSum`: functions agreeing on every element of `l` have equal sums. -/
theorem intSum_congr {α : Type} {l : List α} {f g : α → Int} (h : ∀ a ∈ l, f a = g a) : intSum l f = intSum l g := by
  induction l with | nil => rfl | cons a _ ih => simp only [intSum_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem a hb)]
/-- Additivity of `intSum` in the summand. -/
theorem intSum_add {α : Type} (l : List α) (f g : α → Int) : intSum l (fun a => f a + g a) = intSum l f + intSum l g := by
  induction l with | nil => rfl | cons _ _ ih => simp only [intSum_cons, ih, Int.add_left_comm, Int.add_assoc]
/-- Subtraction law for `intSum`. -/
theorem intSum_sub {α : Type} (l : List α) (f g : α → Int) : intSum l (fun a => f a - g a) = intSum l f - intSum l g := by
  induction l with | nil => rfl | cons _ _ ih => simp only [intSum_cons, ih]; omega
/-- Negation pulls out of `intSum`. -/
theorem intSum_neg {α : Type} (l : List α) (f : α → Int) : intSum l (fun a => -f a) = -intSum l f := by
  induction l with | nil => rfl | cons _ _ ih => simp only [intSum_cons, ih, Int.neg_add]
/-- Left scalar multiplication pulls out of `intSum`. -/
theorem intSum_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) : c * intSum l f = intSum l (fun a => c * f a) := by
  induction l with | nil => simp only [intSum_nil, Int.mul_zero] | cons _ _ ih => simp only [intSum_cons, Int.mul_add, ih]
/-- Right scalar multiplication pulls out of `intSum`. -/
theorem intSum_mul_right {α : Type} (l : List α) (c : Int) (f : α → Int) : intSum l f * c = intSum l (fun a => f a * c) := by
  rw [Int.mul_comm, intSum_mul_left]; exact intSum_congr fun a _ => Int.mul_comm c (f a)
/-- Summing a constant `c` over `l` yields `l.length * c`. -/
theorem intSum_const {α : Type} (l : List α) (c : Int) : intSum l (fun _ => c) = (l.length : Int) * c := by
  induction l with | nil => simp only [intSum_nil, List.length_nil, Int.natCast_zero, Int.zero_mul] | cons _ _ ih => simp only [intSum_cons, List.length_cons, Int.natCast_add, Int.natCast_one, ih, Int.add_mul, Int.one_mul, Int.add_comm]
/-- Fubini/commutation law exchanging two nested finite `intSum`s. -/
theorem intSum_comm {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Int) :
    intSum l₁ (fun a => intSum l₂ (f a)) = intSum l₂ (fun b => intSum l₁ (fun a => f a b)) := by
  induction l₁ with | nil => simp only [intSum_nil, intSum_const, Int.mul_zero] | cons _ _ ih => simp only [intSum_cons, ih, intSum_add]
/-- Pointwise monotonicity of `intSum`. -/
theorem intSum_le_intSum {α : Type} {l : List α} {f g : α → Int} (h : ∀ a ∈ l, f a ≤ g a) : intSum l f ≤ intSum l g := by
  induction l with | nil => exact Int.le_refl 0 | cons a _ ih => simp only [intSum_cons]; exact Int.add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))
/-- Non-negativity of `intSum` for non-negative summands. -/
theorem intSum_nonneg {α : Type} {l : List α} {f : α → Int} (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ intSum l f :=
  (Int.mul_zero (l.length : Int) ▸ intSum_const l 0) ▸ intSum_le_intSum h
/-- Splits off the final term `f n` from `intSum (List.range (n + 1)) f`. -/
theorem intSum_range_succ (n : Nat) (f : Nat → Int) : intSum (List.range (n + 1)) f = intSum (List.range n) f + f n := by
  unfold intSum; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem natSum_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc a => acc + f a) init = init + natSum l f := by
  induction l generalizing init with | nil => exact (Nat.add_zero init).symm | cons a l ih =>
    simp only [natSum, List.foldl_cons, Nat.zero_add] at ih ⊢; rw [ih (init + f a), ih (f a), Nat.add_assoc]

/-- `natSum` over the empty list is `0`. -/
@[simp] theorem natSum_nil {α : Type} (f : α → Nat) : natSum [] f = 0 := rfl
/-- `natSum` splits off the head element `a` of `a :: l`. -/
@[simp] theorem natSum_cons {α : Type} (a : α) (l : List α) (f : α → Nat) : natSum (a :: l) f = f a + natSum l f := by
  simp only [natSum, List.foldl_cons, Nat.zero_add]; exact natSum_shift l f (f a)
/-- `natSum` distributes over list concatenation `l₁ ++ l₂`. -/
theorem natSum_append {α : Type} (l₁ l₂ : List α) (f : α → Nat) : natSum (l₁ ++ l₂) f = natSum l₁ f + natSum l₂ f := by
  induction l₁ with | nil => simp only [List.nil_append, natSum_nil, Nat.zero_add] | cons _ _ ih => simp only [List.cons_append, natSum_cons, ih, Nat.add_assoc]
/-- Pointwise monotonicity of `natSum`. -/
theorem natSum_le_natSum {α : Type} {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a ≤ g a) : natSum l f ≤ natSum l g := by
  induction l with | nil => exact Nat.le_refl 0 | cons a _ ih => simp only [natSum_cons]; exact Nat.add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))
/-- Summing a constant `c : Nat` over `l` yields `l.length * c`. -/
theorem natSum_const {α : Type} (l : List α) (c : Nat) : natSum l (fun _ => c) = l.length * c := by
  induction l with | nil => simp only [natSum_nil, List.length_nil, Nat.zero_mul] | cons _ _ ih => simp only [natSum_cons, List.length_cons, Nat.add_mul, Nat.one_mul, ih, Nat.add_comm]
/-- Left scalar multiplication pulls out of `natSum`. -/
theorem natSum_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) : c * natSum l f = natSum l (fun a => c * f a) := by
  induction l with | nil => simp only [natSum_nil, Nat.mul_zero] | cons _ _ ih => simp only [natSum_cons, Nat.mul_add, ih]
/-- Additivity of `natSum` in the summand. -/
theorem natSum_add {α : Type} (l : List α) (f g : α → Nat) : natSum l (fun a => f a + g a) = natSum l f + natSum l g := by
  induction l with | nil => rfl | cons _ _ ih => simp only [natSum_cons, ih, Nat.add_left_comm, Nat.add_assoc]
/-- Extensionality for `natSum`. -/
theorem natSum_congr {α : Type} {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a = g a) : natSum l f = natSum l g := by
  induction l with | nil => rfl | cons a _ ih => simp only [natSum_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem a hb)]
/-- `natSum` over a mapped list `l.map g` equals summing `f ∘ g` over `l`. -/
theorem natSum_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) : natSum (l.map g) f = natSum l (fun a => f (g a)) := by
  induction l with | nil => rfl | cons _ _ ih => simp only [List.map_cons, natSum_cons, ih]
/-- Casting `natSum` to `Int` agrees with `intSum` of the cast summand. -/
theorem intSum_natCast {α : Type} (l : List α) (f : α → Nat) : intSum l (fun a => (f a : Int)) = (natSum l f : Int) := by
  induction l with | nil => rfl | cons _ _ ih => simp only [intSum_cons, natSum_cons, Int.natCast_add, ih]

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n => exact (show (Int.negSucc n) * (Int.negSucc n) = (((n + 1) * (n + 1) : Nat) : Int) by rw [Int.negSucc_mul_negSucc]; rfl) ▸ Int.natCast_nonneg _

/-- **Pure-Integer Cauchy–Schwarz Inequality (`[propext, Quot.sound]`):**
`(∑_{y ∈ l} u y * v y)^2 ≤ (∑_{y ∈ l} (u y)^2) * (∑_{y ∈ l} (v y)^2)` without `Real` or `ring`. -/
theorem intSum_cauchy_schwarz {α : Type} (l : List α) (u v : α → Int) :
    intSum l (fun y => u y * v y) * intSum l (fun y => u y * v y) ≤
      intSum l (fun y => u y * u y) * intSum l (fun y => v y * v y) := by
  induction l with
  | nil => simp only [intSum_nil, Int.mul_zero, Int.le_refl]
  | cons a l ih =>
      let D := intSum l (fun y => u y * v y); let U := intSum l (fun y => u y * u y); let V := intSum l (fun y => v y * v y)
      have hQ : 0 ≤ (u a * u a) * V - 2 * ((u a * v a) * D) + (v a * v a) * U := by
        have hpt : ∀ y : α, (u a * v y - v a * u y) * (u a * v y - v a * u y) =
            (u a * u a) * (v y * v y) - 2 * ((u a * v a) * (u y * v y)) + (v a * v a) * (u y * u y) := fun y => by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, show (u a * v y) * (u a * v y) = (u a * u a) * (v y * v y) by ac_rfl,
            show (v a * u y) * (v a * u y) = (v a * v a) * (u y * u y) by ac_rfl,
            show (u a * v y) * (v a * u y) = (u a * v a) * (u y * v y) by ac_rfl,
            show (v a * u y) * (u a * v y) = (u a * v a) * (u y * v y) by ac_rfl]; omega
        have hnn := intSum_nonneg (l := l) fun y _ => int_mul_self_nonneg (u a * v y - v a * u y)
        rwa [intSum_congr (fun y _ => hpt y), intSum_add, intSum_sub, ← intSum_mul_left l (u a * u a),
          ← intSum_mul_left l 2, ← intSum_mul_left l (u a * v a), ← intSum_mul_left l (v a * v a)] at hnn
      have hLHS : (u a * v a + D) * (u a * v a + D) = (u a * v a) * (u a * v a) + 2 * ((u a * v a) * D) + D * D := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm D (u a * v a)]; omega
      have hRHS : (u a * u a + U) * (v a * v a + V) = (u a * v a) * (u a * v a) + (u a * u a) * V + (v a * v a) * U + U * V := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, show (u a * u a) * (v a * v a) = (u a * v a) * (u a * v a) by ac_rfl, Int.mul_comm U (v a * v a)]; omega
      simp only [intSum_cons]; change (u a * v a + D) * (u a * v a + D) ≤ (u a * u a + U) * (v a * v a + V)
      rw [hLHS, hRHS]; dsimp only [U, V, D] at hQ ⊢; omega

/-- Monotonicity inverse for squaring on `Nat`: `a ^ 2 ≤ b ^ 2 → a ≤ b`. -/
theorem nat_sq_le_iff {a b : Nat} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := Decidable.byContradiction fun hlt => by
  have hba := Nat.lt_of_not_ge hlt
  have hsq : b ^ 2 < a ^ 2 := by simp only [Nat.pow_two]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left b (Nat.le_of_lt hba)) (Nat.mul_lt_mul_of_pos_right hba (Nat.zero_lt_of_lt hba))
  omega

/-- Splits an `intSum` over `wordsOfLen (a + b)` into nested sums over `wordsOfLen a` and `wordsOfLen b`. -/
theorem intSum_wordsOfLen_add (a b : Nat) (f : Word → Int) :
    intSum (wordsOfLen (a + b)) f = intSum (wordsOfLen a) (fun x => intSum (wordsOfLen b) (fun y => f (x ++ y))) := by
  induction a generalizing f with
  | zero => simp only [Nat.zero_add, wordsOfLen, intSum_cons, intSum_nil, List.nil_append, Int.add_zero]
  | succ a ih =>
      rw [Nat.add_right_comm a 1 b, wordsOfLen, wordsOfLen,
        intSum_append, intSum_map, intSum_map, intSum_append, intSum_map, intSum_map,
        ih (fun w => f (false :: w)), ih (fun w => f (true :: w))]; simp only [List.cons_append]

/-- Kronecker-delta collapsing for `intSum` over a duplicate-free list `l` containing `a`. -/
theorem intSum_ite_eq_of_nodup_mem {α : Type} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) {a : α} (ha : a ∈ l) (f : α → Int) : intSum l (fun x => if a = x then f x else 0) = f a := by
  induction l with | nil => cases ha | cons x xs ih =>
    obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd; simp only [intSum_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · have h0 : intSum xs (fun y => if a = y then f y else 0) = 0 := by
        rw [intSum_congr (l := xs) (g := fun _ => 0) fun y hy => by simp only [show a ≠ y from fun h => hx_not (h ▸ hy), ↓reduceIte], intSum_const, Int.mul_zero]
      simp only [↓reduceIte, h0, Int.add_zero]
    · simp only [show a ≠ x from fun h => hx_not (h ▸ hmem), ↓reduceIte, Int.zero_add, ih hxs_nd hmem]

private theorem finRange_map_eq_range (m : Nat) : (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem (by simp only [List.length_map, List.length_finRange, List.length_range]); intro _ _ _; simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Fin.val_cast]
/-- Reindexes an `intSum` over `List.finRange m` as an `intSum` over `List.range m`. -/
theorem finRange_intSum_eq_range (m : Nat) (f : Fin m → Int) :
    intSum (List.finRange m) f = intSum (List.range m) (fun k => if h : k < m then f ⟨k, h⟩ else 0) := by
  rw [← finRange_map_eq_range m, intSum_map]; exact intSum_congr fun i _ => by simp only [i.isLt, ↓reduceDIte, Fin.eta]
/-- Reindexes a `natSum` over `List.finRange m` as a `natSum` over `List.range m`. -/
theorem finRange_natSum_eq_range (m : Nat) (f : Fin m → Nat) :
    natSum (List.finRange m) f = natSum (List.range m) (fun k => if h : k < m then f ⟨k, h⟩ else 0) := by
  rw [← finRange_map_eq_range m, natSum_map]; exact natSum_congr fun i _ => by simp only [i.isLt, ↓reduceDIte, Fin.eta]
/-- Splits an `intSum` over `List.finRange (a + b)` into prefix `a` and suffix `b` sums. -/
theorem finRange_add_intSum (a b : Nat) (f : Fin (a + b) → Int) :
    intSum (List.finRange (a + b)) f = intSum (List.finRange a) (fun i => f ⟨i.val, by omega⟩) + intSum (List.finRange b) (fun j => f ⟨a + j.val, by omega⟩) := by
  rw [finRange_intSum_eq_range (a + b), finRange_intSum_eq_range a, finRange_intSum_eq_range b, List.range_add, intSum_append, intSum_map]; congr 1
  · exact intSum_congr fun k hk => by have hka := List.mem_range.mp hk; simp only [hka, show k < a + b by omega, ↓reduceDIte]
  · exact intSum_congr fun k hk => by have hkb := List.mem_range.mp hk; simp only [hkb, show a + k < a + b by omega, ↓reduceDIte]

private theorem count_true_cons (b : Bool) (l : List Bool) : (b :: l).count true = l.count true + if b then 1 else 0 := by
  cases b <;> simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
private theorem two_pow_lt_two_pow {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have hpos := Nat.pow_pos (a := 2) (n := a) Nat.zero_lt_two; have hle := Nat.pow_le_pow_right (n := 2) Nat.zero_lt_two h; rw [Nat.pow_succ] at hle; omega
private theorem nodup_range_cf (m : Nat) : (List.range m).Nodup := by
  induction m with | zero => exact List.nodup_nil | succ m ih =>
    exact (List.range_succ (n := m)).symm ▸ List.nodup_append.mpr ⟨ih, List.nodup_singleton m, fun _ hx _ hy h => Nat.ne_of_lt (List.mem_range.mp hx) (h ▸ List.mem_singleton.mp hy)⟩
private theorem take_append_left_eq {α : Type} {x y : List α} {n : Nat} (h : x.length = n) : (x ++ y).take n = x := by
  rw [← h, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
private theorem drop_append_left_eq {α : Type} {x y : List α} {n : Nat} (h : x.length = n) : (x ++ y).drop n = y := by
  rw [← h, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]


/-! ## Section 2: Formal `TC^0` Circuits & Strict Separation `PARITY ∈ TC^0 \ AC^0[3]` -/

/-- Unbounded-fan-in linear threshold gate over `n` Boolean inputs: evaluates to `true` iff
`∑_{i < n} weights i * (if x i then 1 else 0) ≥ threshold`. -/
structure LTFGate (n : Nat) where
  weights : Fin n → Int
  threshold : Int
/-- Linear weighted sum `∑_{i < n} (if x i then g.weights i else 0)` of an `LTFGate`. -/
def LTFGate.weightedSum {n : Nat} (g : LTFGate n) (x : Fin n → Bool) : Int := intSum (List.finRange n) (fun i => if x i then g.weights i else 0)
/-- Boolean output of `LTFGate`: `true` iff `g.threshold ≤ g.weightedSum x`. -/
def LTFGate.eval {n : Nat} (g : LTFGate n) (x : Fin n → Bool) : Bool := decide (g.threshold ≤ g.weightedSum x)
/-- Evaluates `LTFGate` on a binary word `w` via `wordAssignment`. -/
def LTFGate.evalWord {n : Nat} (g : LTFGate n) (w : Word) : Bool := g.eval (wordAssignment (m := n) w)
/-- Total `L¹` weight sum `∑_{i < n} |g.weights i|` of an `LTFGate`. -/
def LTFGate.weightSum {n : Nat} (g : LTFGate n) : Nat := natSum (List.finRange n) (fun i => (g.weights i).natAbs)

/-- Unbounded-fan-in `TC^0` gate operations (`const`, `input`, `neg`, `maj`, `ltf`). -/
inductive TC0GateOp where
  | const (b : Bool) | input (idx : Nat) | neg (src : Nat) | maj (srcs : List Nat) | ltf (srcs : List Nat) (weights : List Int) (threshold : Int)
  deriving DecidableEq, Repr

/-- Constant-depth unbounded-fan-in threshold circuit (`TC^0`). -/
structure TC0Circuit where
  varCount : Nat
  gates : List TC0GateOp
  output : Nat
  deriving DecidableEq, Repr

/-- Weighted sum of previous wire outputs `prev` along `(srcs, weights)` for a `TC0GateOp.ltf` gate. -/
def ltfWireSum (prev : List Bool) (srcs : List Nat) (weights : List Int) : Int :=
  intSum (srcs.zip weights) (fun pr => if OracleCircuit.lookup prev pr.1 then pr.2 else 0)
/-- Single-gate evaluation semantics of `TC0GateOp` given input `x` and prior wire values `prev`. -/
def TC0GateOp.eval (x : Word) (prev : List Bool) : TC0GateOp → Bool
  | .const b => b | .input idx => OracleCircuit.lookup x idx | .neg s => !(OracleCircuit.lookup prev s)
  | .maj srcs => decide (srcs.length + 1 ≤ 2 * (srcs.filter (OracleCircuit.lookup prev)).length)
  | .ltf srcs weights threshold => decide (threshold ≤ ltfWireSum prev srcs weights)
/-- Evaluates a topologically ordered list of `TC0GateOp` gates sequentially. -/
def tc0EvalGates (x : Word) (gs : List TC0GateOp) (prev : List Bool) : List Bool := gs.foldl (fun acc g => acc ++ [g.eval x acc]) prev
/-- Evaluates a `TC0Circuit` on input word `x` by reading wire `C.output`. -/
def TC0Circuit.eval (C : TC0Circuit) (x : Word) : Bool := OracleCircuit.lookup (tc0EvalGates x C.gates []) C.output
/-- Local wire-index validity of a `TC0GateOp` with `vc` inputs and `prev` preceding gates. -/
def TC0GateOp.valid (vc prev : Nat) : TC0GateOp → Bool
  | .const _ => true | .input idx => decide (idx < vc) | .neg s => decide (s < prev)
  | .maj srcs => srcs.all (fun s => decide (s < prev)) | .ltf srcs weights _ => decide (srcs.length = weights.length) && srcs.all (fun s => decide (s < prev))
/-- Well-formedness of a `TC0Circuit`: valid output index and every gate references only earlier wires. -/
def TC0Circuit.WellFormed (C : TC0Circuit) : Prop :=
  C.output < C.gates.length ∧ ∀ i : Fin C.gates.length, (C.gates[i.val]).valid C.varCount i.val = true
/-- Threshold-layer depth of a `TC0GateOp` given prior wire depths `ds` (`const`/`input` = `0`, `neg` preserves depth, `maj`/`ltf` add `1`). -/
def tc0GateDepth (ds : List Nat) : TC0GateOp → Nat
  | .const _ | .input _ => 0 | .neg s => ds.getD s 0 | .maj srcs | .ltf srcs _ _ => 1 + srcs.foldl (fun acc s => max acc (ds.getD s 0)) 0
/-- Computes the per-wire threshold depth list for `gs`. -/
def tc0Depths (gs : List TC0GateOp) : List Nat := gs.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) []
/-- Maximum threshold depth of a `TC0Circuit`. -/
def TC0Circuit.depth (C : TC0Circuit) : Nat := (tc0Depths C.gates).foldl max 0
/-- Maximum absolute weight occurring in any `.ltf` gate of a `TC0Circuit`. -/
def TC0Circuit.maxAbsWeight (C : TC0Circuit) : Nat :=
  C.gates.foldl (fun acc g => match g with | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0) | _ => acc) 0

/-- Language class `TC^0` (constant-depth polynomial-size polynomial-weight threshold circuits). -/
def InTC0 (L : Word → Bool) : Prop :=
  ∃ (d A k : Nat) (C : Nat → TC0Circuit), (∀ n, (C n).WellFormed) ∧ (∀ n, (C n).varCount = n) ∧ (∀ n, (C n).depth ≤ d) ∧
    (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) ∧ (∀ n, (C n).maxAbsWeight ≤ A * (n + 2) ^ k) ∧ (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = L x)

/-- Language class `AC^0[3]` (constant-depth polynomial-size `AND`/`OR`/`NOT`/`MOD3` circuits). -/
def InAC0_3 (L : Word → Bool) : Prop :=
  ∃ (d A k : Nat) (C : Nat → AC0Circuit), (∀ n, (C n).WellFormed) ∧ (∀ n, (C n).varCount = n) ∧ (∀ n, (C n).depth ≤ d) ∧
    (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) ∧ (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = L x)

private theorem tc0EvalGates_append (x : Word) (gs₁ gs₂ : List TC0GateOp) (prev : List Bool) :
    tc0EvalGates x (gs₁ ++ gs₂) prev = tc0EvalGates x gs₂ (tc0EvalGates x gs₁ prev) := List.foldl_append
private theorem tc0EvalGates_inputs (x : Word) (n : Nat) :
    tc0EvalGates x ((List.range n).map TC0GateOp.input) [] = (List.range n).map (OracleCircuit.lookup x) := by
  induction n with | zero => rfl | succ n ih => rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, tc0EvalGates_append, ih, List.map_append]; rfl
private theorem tc0GateOp_valid_mono {vc p₁ p₂ : Nat} (hp : p₁ ≤ p₂) (g : TC0GateOp) (h : g.valid vc p₁ = true) : g.valid vc p₂ = true := by
  cases g with
  | const _ | input _ => exact h
  | neg _ => exact decide_eq_true (Nat.lt_of_lt_of_le (decide_eq_true_eq.mp h) hp)
  | maj _ => simp only [TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at h ⊢; exact fun s hs => Nat.lt_of_lt_of_le (h s hs) hp
  | ltf _ _ _ => simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢; exact ⟨h.1, fun s hs => Nat.lt_of_lt_of_le (h.2 s hs) hp⟩
private theorem getElem_append3 {α : Type} (a b c : List α) (i : Nat) (hi : i < (a ++ b ++ c).length) :
    let abc := a ++ b ++ c
    (i < a.length → ∃ ha : i < a.length, abc[i]'hi = a[i]'ha) ∧
    (a.length ≤ i → i < a.length + b.length → ∃ hb : i - a.length < b.length, abc[i]'hi = b[i - a.length]'hb) ∧
    (a.length + b.length ≤ i → ∃ hc : i - (a.length + b.length) < c.length, abc[i]'hi = c[i - (a.length + b.length)]'hc) := by
  have hab : (a ++ b).length = a.length + b.length := List.length_append
  refine ⟨fun h => ⟨h, by rw [List.getElem_append_left (by omega), List.getElem_append_left h]⟩,
    fun h1 h2 => ⟨by omega, by rw [List.getElem_append_left (by omega), List.getElem_append_right h1]⟩,
    fun h1 => ⟨by simp only [List.length_append] at hi; omega, by rw [List.getElem_append_right (by rw [hab]; exact h1)]; congr 1; rw [hab]⟩⟩

private def shiftedParitySliceGate (off n k : Nat) : TC0GateOp :=
  if (k + 1) % 2 = 1 then .ltf ((List.range n).map (fun j => off + j)) (List.replicate n (1 : Int)) ((k + 1 : Nat) : Int)
  else .ltf ((List.range n).map (fun j => off + j)) (List.replicate n (-1 : Int)) (-((k : Nat) : Int))
private def shiftedParityBottomGates (off n : Nat) : List TC0GateOp := (List.range n).map (shiftedParitySliceGate off n) ++ (if n % 2 = 0 then [.ltf [] [] 1] else [])
private theorem map_zero_add_range (n : Nat) : (List.range n).map (fun j => 0 + j) = List.range n := by
  apply List.ext_getElem (by simp only [List.length_map]); intro _ _ _; simp only [List.getElem_map, List.getElem_range, Nat.zero_add]

/-- Slice detector gate for `parityTC0Circuit`: `[|x| ≥ k + 1]` for odd `k + 1` and `[|x| ≤ k]` (i.e. `[-|x| ≥ -k]`) for even `k + 1`. -/
def paritySliceGate (n k : Nat) : TC0GateOp :=
  if (k + 1) % 2 = 1 then .ltf (List.range n) (List.replicate n (1 : Int)) ((k + 1 : Nat) : Int)
  else .ltf (List.range n) (List.replicate n (-1 : Int)) (-((k : Nat) : Int))
/-- Bottom layer of `parityTC0Circuit n`: `n` slice detectors plus one constant-`false` `LTF` gate when `n` is even, keeping top `MAJ` fan-in odd (`2 * (n / 2) + 1`). -/
def parityBottomGates (n : Nat) : List TC0GateOp := (List.range n).map (paritySliceGate n) ++ (if n % 2 = 0 then [.ltf [] [] 1] else [])
/-- Explicit depth-2, `≤ 2 * n + 3`-gate, unit-weight `MAJ ∘ LTF` circuit computing `parityWord`. -/
def parityTC0Circuit (n : Nat) : TC0Circuit :=
  { varCount := n, gates := (List.range n).map TC0GateOp.input ++ parityBottomGates n ++ [TC0GateOp.maj ((List.range (parityBottomGates n).length).map (fun j => n + j))],
    output := n + (parityBottomGates n).length }

private theorem parityBottomGates_eq_shifted (n : Nat) : parityBottomGates n = shiftedParityBottomGates 0 n := by
  unfold parityBottomGates shiftedParityBottomGates; congr 1; apply List.map_congr_left; intro k _; unfold paritySliceGate shiftedParitySliceGate; rw [map_zero_add_range]
private theorem shiftedParityBottomGates_length (off n : Nat) : (shiftedParityBottomGates off n).length = 2 * (n / 2) + 1 := by
  unfold shiftedParityBottomGates; rw [List.length_append, List.length_map, List.length_range]; split_ifs <;> simp only [List.length_singleton, List.length_nil] <;> omega
private theorem parityBottomGates_length (n : Nat) : (parityBottomGates n).length = 2 * (n / 2) + 1 := by rw [parityBottomGates_eq_shifted, shiftedParityBottomGates_length]

private theorem shiftedParityBottomGates_mem_spec (off n : Nat) :
    ∀ g ∈ shiftedParityBottomGates off n, ∃ srcs ws th, g = TC0GateOp.ltf srcs ws th ∧
      srcs.length = ws.length ∧ (∀ s ∈ srcs, off ≤ s ∧ s < off + n) ∧ (∀ w ∈ ws, w.natAbs ≤ 1) := by
  intro g hg; rcases List.mem_append.mp hg with hm | hm
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm; unfold shiftedParitySliceGate
    split_ifs <;> refine ⟨_, _, _, rfl, by simp only [List.length_map, List.length_range, List.length_replicate],
      (fun s hs => by obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs; have := List.mem_range.mp hj; exact ⟨by omega, by omega⟩),
      (fun w hw => by simp only [List.mem_replicate] at hw; rw [hw.2]; decide)⟩
  · split_ifs at hm <;> [ (simp only [List.mem_singleton] at hm; exact ⟨[], [], 1, hm, rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩); cases hm ]
private theorem parityBottomGates_mem_spec (n : Nat) :
    ∀ g ∈ parityBottomGates n, ∃ srcs ws th, g = TC0GateOp.ltf srcs ws th ∧ srcs.length = ws.length ∧ (∀ s ∈ srcs, s < n) ∧ (∀ w ∈ ws, w.natAbs ≤ 1) := by
  intro g hg; rw [parityBottomGates_eq_shifted] at hg; obtain ⟨srcs, ws, th, heq, hl, hs, hw⟩ := shiftedParityBottomGates_mem_spec 0 n g hg
  exact ⟨srcs, ws, th, heq, hl, (fun s h => by have := (hs s h).2; omega), hw⟩

/-- `parityTC0Circuit n` is well-formed for every `n`. -/
theorem parityTC0Circuit_wellFormed (n : Nat) : (parityTC0Circuit n).WellFormed := by
  refine ⟨by simp only [parityTC0Circuit, List.length_append, List.length_map, List.length_range, List.length_singleton]; omega, fun ⟨i, hi⟩ => ?_⟩
  unfold parityTC0Circuit at hi ⊢
  obtain ⟨h1, h2, h3⟩ := getElem_append3 ((List.range n).map TC0GateOp.input) (parityBottomGates n) [TC0GateOp.maj ((List.range (parityBottomGates n).length).map (fun j => n + j))] i hi
  have hinp_len : ((List.range n).map TC0GateOp.input).length = n := by simp only [List.length_map, List.length_range]
  by_cases hin : i < n
  · obtain ⟨_, hget⟩ := h1 (by rw [hinp_len]; exact hin); rw [hget]; simp only [List.getElem_map, List.getElem_range, TC0GateOp.valid, decide_eq_true hin]
  · by_cases hbot : i < n + (parityBottomGates n).length
    · obtain ⟨hb, hget⟩ := h2 (by rw [hinp_len]; exact Nat.le_of_not_lt hin) (by rw [hinp_len]; exact hbot); rw [hget]
      obtain ⟨srcs, ws, th, heq, hlen, hsrcs, _⟩ := parityBottomGates_mem_spec n _ (List.getElem_mem hb)
      rw [heq]; simp only [TC0GateOp.valid, decide_eq_true hlen, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
      exact fun s hs => Nat.lt_of_lt_of_le (hsrcs s hs) (Nat.le_of_not_lt hin)
    · obtain ⟨hc, hget⟩ := h3 (by rw [hinp_len]; exact Nat.le_of_not_lt hbot)
      have hcz : i - (((List.range n).map TC0GateOp.input).length + (parityBottomGates n).length) = 0 := by simp only [List.length_singleton] at hc; omega
      rw [hget]; simp only [hcz, List.getElem_cons_zero, TC0GateOp.valid, List.all_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq]; rintro _ ⟨_, _, rfl⟩; omega

private theorem tc0Depths_append (gs₁ gs₂ : List TC0GateOp) : tc0Depths (gs₁ ++ gs₂) = gs₂.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) (tc0Depths gs₁) := List.foldl_append
private theorem tc0Depths_inputs (n : Nat) : tc0Depths ((List.range n).map TC0GateOp.input) = List.replicate n 0 := by
  induction n with | zero => rfl | succ n ih => rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, tc0Depths_append, ih]; simp only [List.foldl_cons, List.foldl_nil, tc0GateDepth, List.replicate_succ']
private theorem foldl_max_fun_le {α : Type} (l : List α) (f : α → Nat) (init d : Nat) (hi : init ≤ d) (hl : ∀ x ∈ l, f x ≤ d) :
    l.foldl (fun acc x => max acc (f x)) init ≤ d := by
  induction l generalizing init with | nil => exact hi | cons a _ ih => simp only [List.foldl_cons]; exact ih _ (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩) (fun b hb => hl b (List.mem_cons_of_mem a hb))
private theorem foldl_max_fun_eq_one {α : Type} (l : List α) (f : α → Nat) (init : Nat) (hi : init ≤ 1) (hl : ∀ x ∈ l, f x = 1) (hne : l ≠ []) :
    l.foldl (fun acc x => max acc (f x)) init = 1 := by
  induction l generalizing init with
  | nil => exact absurd rfl hne
  | cons a l ih => have ha := hl a List.mem_cons_self; simp only [List.foldl_cons, show max init (f a) = 1 by omega]
                   cases l with | nil => rfl | cons b l' => exact ih 1 (Nat.le_refl 1) (fun x hx => hl x (List.mem_cons_of_mem a hx)) (List.cons_ne_nil b l')
private theorem tc0Depths_inputs_ltf_one (n : Nat) (gs : List TC0GateOp) (hgs : ∀ g ∈ gs, ∃ srcs ws th, g = TC0GateOp.ltf srcs ws th ∧ ∀ s ∈ srcs, s < n) :
    tc0Depths ((List.range n).map TC0GateOp.input ++ gs) = List.replicate n 0 ++ List.replicate gs.length 1 := by
  induction gs using List.reverseRecOn with
  | nil => simp only [List.append_nil, List.length_nil, List.replicate_zero, tc0Depths_inputs]
  | append_singleton gs' g ih =>
      have ih' := ih fun g' hg' => hgs g' (List.mem_append_left _ hg'); obtain ⟨srcs, ws, th, rfl, hsrcs⟩ := hgs g (List.mem_append_right _ List.mem_cons_self)
      rw [← List.append_assoc, tc0Depths_append, ih']; simp only [List.foldl_cons, List.foldl_nil, tc0GateDepth, List.length_append, List.length_singleton, List.replicate_succ', ← List.append_assoc]; congr 2
      have hfold : srcs.foldl (fun acc s => max acc ((List.replicate n 0 ++ List.replicate gs'.length 1).getD s 0)) 0 ≤ 0 :=
        foldl_max_fun_le srcs _ 0 0 (Nat.le_refl 0) fun s hs => by
          have hsn := hsrcs s hs; rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_replicate]; exact hsn)]; simp only [List.getElem?_replicate, hsn, ↓reduceIte, Option.getD_some, Nat.le_refl]
      omega
private theorem tc0Depths_ltf_layer_mem_le (pre gs : List TC0GateOp) (D : Nat) (hpre : ∀ x ∈ tc0Depths pre, x ≤ D)
    (hgs : ∀ g ∈ gs, ∃ srcs ws th, g = TC0GateOp.ltf srcs ws th ∧ ∀ s ∈ srcs, s < (tc0Depths pre).length) :
    ∃ rest : List Nat, rest.length = gs.length ∧ (∀ x ∈ rest, x ≤ D + 1) ∧ tc0Depths (pre ++ gs) = tc0Depths pre ++ rest := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨[], rfl, (fun _ h => by cases h), by simp only [List.append_nil]⟩
  | append_singleton gs' g ih =>
      obtain ⟨rest, hlen, hle, heq⟩ := ih fun g' hg' => hgs g' (List.mem_append_left _ hg'); obtain ⟨srcs, ws, th, rfl, hsrcs⟩ := hgs g (List.mem_append_right _ List.mem_cons_self)
      have hfold : srcs.foldl (fun acc s => max acc ((tc0Depths pre ++ rest).getD s 0)) 0 ≤ D :=
        foldl_max_fun_le srcs _ 0 D (Nat.zero_le D) fun s hs => by
          have hsl := hsrcs s hs; rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hsl, List.getElem?_eq_getElem hsl, Option.getD_some]; exact hpre _ (List.getElem_mem hsl)
      refine ⟨rest ++ [tc0GateDepth (tc0Depths pre ++ rest) (.ltf srcs ws th)], by rw [List.length_append, List.length_singleton, hlen, List.length_append, List.length_singleton],
        fun x hx => ?_, by rw [← List.append_assoc, tc0Depths_append, heq]; simp only [List.foldl_cons, List.foldl_nil, List.append_assoc]⟩
      rcases List.mem_append.mp hx with hm | hm
      · exact hle x hm
      · simp only [List.mem_singleton] at hm; subst hm; change 1 + srcs.foldl _ 0 ≤ D + 1; omega
private theorem tc0Depth_append_maj_le (pre : List TC0GateOp) (srcs : List Nat) (D : Nat) (hpre : ∀ x ∈ tc0Depths pre, x ≤ D) :
    (tc0Depths (pre ++ [TC0GateOp.maj srcs])).foldl max 0 ≤ D + 1 := by
  rw [tc0Depths_append, List.foldl_cons, List.foldl_nil, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have h1 : (tc0Depths pre).foldl max 0 ≤ D := foldl_max_fun_le _ id 0 D (Nat.zero_le D) hpre
  have h2 : tc0GateDepth (tc0Depths pre) (.maj srcs) ≤ D + 1 := by
    change 1 + srcs.foldl (fun acc s => max acc ((tc0Depths pre).getD s 0)) 0 ≤ D + 1
    have hfold : srcs.foldl (fun acc s => max acc ((tc0Depths pre).getD s 0)) 0 ≤ D :=
      foldl_max_fun_le srcs _ 0 D (Nat.zero_le D) fun s _ => by
        rw [List.getD_eq_getElem?_getD]; by_cases hlt : s < (tc0Depths pre).length
        · rw [List.getElem?_eq_getElem hlt, Option.getD_some]; exact hpre _ (List.getElem_mem hlt)
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]; exact Nat.zero_le D
    omega
  exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_succ D), h2⟩

/-- `parityTC0Circuit n` has exact threshold depth `2`. -/
theorem parityTC0Circuit_depth (n : Nat) : (parityTC0Circuit n).depth = 2 := by
  let inputs := (List.range n).map TC0GateOp.input; let bottom := parityBottomGates n; let top := TC0GateOp.maj ((List.range bottom.length).map (fun j => n + j))
  have hds_pre : tc0Depths (inputs ++ bottom) = List.replicate n 0 ++ List.replicate bottom.length 1 :=
    tc0Depths_inputs_ltf_one n bottom fun g hg => let ⟨srcs, ws, th, heq, _, hsrcs, _⟩ := parityBottomGates_mem_spec n g hg; ⟨srcs, ws, th, heq, hsrcs⟩
  have hbot_pos : 0 < bottom.length := by change 0 < (parityBottomGates n).length; rw [parityBottomGates_length]; omega
  have hne_srcs : ((List.range bottom.length).map (fun j => n + j)) ≠ [] := fun h => by have := congrArg List.length h; simp only [List.length_map, List.length_range, List.length_nil] at this; omega
  have htop_depth : tc0GateDepth (tc0Depths (inputs ++ bottom)) top = 2 := by
    rw [hds_pre]; dsimp only [top, tc0GateDepth]
    rw [foldl_max_fun_eq_one ((List.range bottom.length).map (fun j => n + j)) _ 0 (Nat.zero_le 1) (fun s hs => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs; have hjlt := List.mem_range.mp hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_replicate]; exact Nat.le_add_right n j), List.length_replicate, Nat.add_sub_cancel_left, List.getElem?_replicate]
      simp only [hjlt, ↓reduceIte, Option.getD_some]) hne_srcs]
  unfold TC0Circuit.depth parityTC0Circuit; change (tc0Depths ((inputs ++ bottom) ++ [top])).foldl max 0 = 2
  have hz_rep : (List.replicate n 0).foldl max 0 = 0 := Nat.eq_zero_of_le_zero (foldl_max_fun_le _ (fun x => x) 0 0 (Nat.le_refl 0) fun _ hx => by rw [List.eq_of_mem_replicate hx])
  have hne_rep : List.replicate bottom.length 1 ≠ [] := fun h => by have := congrArg List.length h; simp only [List.length_replicate, List.length_nil] at this; omega
  have ho_rep : (List.replicate bottom.length 1).foldl max 0 = 1 := foldl_max_fun_eq_one _ (fun x => x) 0 (Nat.zero_le 1) (fun _ hx => List.eq_of_mem_replicate hx) hne_rep
  rw [tc0Depths_append, List.foldl_cons, List.foldl_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, htop_depth, hds_pre, List.foldl_append, hz_rep, ho_rep]; rfl

/-- `parityTC0Circuit n` has at most `2 * n + 3` gates. -/
theorem parityTC0Circuit_size_le (n : Nat) : (parityTC0Circuit n).gates.length ≤ 2 * n + 3 := by
  simp only [parityTC0Circuit, List.length_append, List.length_map, List.length_range, List.length_singleton, parityBottomGates_length]; omega

private theorem tc0MaxAbsWeight_le_one (C : TC0Circuit) (hgs : ∀ g ∈ C.gates, ∀ srcs ws th, g = TC0GateOp.ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ 1) : C.maxAbsWeight ≤ 1 := by
  suffices h : ∀ (gs : List TC0GateOp) (init : Nat), init ≤ 1 → (∀ g ∈ gs, ∀ srcs ws th, g = .ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ 1) →
      gs.foldl (fun acc g => match g with | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0) | _ => acc) init ≤ 1 from h C.gates 0 (Nat.zero_le 1) hgs
  intro gs; induction gs with
  | nil => intro init hi _; exact hi
  | cons g _ ih => intro init hi hg; simp only [List.foldl_cons]; apply ih _ _ (fun g' hg' => hg g' (List.mem_cons_of_mem g hg'))
                   cases g with | const _ | input _ | neg _ | maj _ => exact hi | ltf srcs ws th => exact Nat.max_le.mpr ⟨hi, foldl_max_fun_le ws Int.natAbs 0 1 (Nat.zero_le 1) (hg _ List.mem_cons_self srcs ws th rfl)⟩

/-- Every `.ltf` weight in `parityTC0Circuit n` has magnitude at most `1`. -/
theorem parityTC0Circuit_maxAbsWeight_le (n : Nat) : (parityTC0Circuit n).maxAbsWeight ≤ 1 := by
  apply tc0MaxAbsWeight_le_one; intro g hg srcs ws th hltf w hw; simp only [parityTC0Circuit, List.mem_append, List.mem_singleton] at hg
  rcases hg with (hm | hg) | h
  · obtain ⟨_, _, h⟩ := List.mem_map.mp hm; rw [← h] at hltf; cases hltf
  · rw [parityBottomGates_eq_shifted] at hg; obtain ⟨_, _, _, heq, _, _, hws⟩ := shiftedParityBottomGates_mem_spec 0 n g hg; rw [heq] at hltf; cases hltf; exact hws w hw
  · rw [h] at hltf; cases hltf

private theorem tc0EvalGates_ltf_layer (x : Word) (gs₁ gs : List TC0GateOp)
    (hgs : ∀ g ∈ gs, ∃ srcs ws th, g = TC0GateOp.ltf srcs ws th ∧ ∀ s ∈ srcs, s < (tc0EvalGates x gs₁ []).length) :
    tc0EvalGates x (gs₁ ++ gs) [] = tc0EvalGates x gs₁ [] ++ gs.map (fun g => g.eval x (tc0EvalGates x gs₁ [])) := by
  induction gs using List.reverseRecOn with
  | nil => simp only [List.append_nil, List.map_nil]
  | append_singleton gs' g ih =>
      have ih' := ih fun g' hg' => hgs g' (List.mem_append_left _ hg'); obtain ⟨srcs, ws, th, rfl, hsrcs⟩ := hgs g (List.mem_append_right _ List.mem_cons_self)
      rw [← List.append_assoc, tc0EvalGates_append, ih', List.map_append, List.map_cons, List.map_nil]
      have hsum : ltfWireSum (tc0EvalGates x gs₁ [] ++ List.map (fun g => g.eval x (tc0EvalGates x gs₁ [])) gs') srcs ws = ltfWireSum (tc0EvalGates x gs₁ []) srcs ws := by
        unfold ltfWireSum; apply intSum_congr; intro pr hpr; simp only [OracleCircuit.lookup, List.getElem?_append_left (hsrcs pr.1 (List.of_mem_zip hpr).1)]; rfl
      have hev : (TC0GateOp.ltf srcs ws th).eval x (tc0EvalGates x gs₁ [] ++ List.map (fun g => g.eval x (tc0EvalGates x gs₁ [])) gs') =
          (TC0GateOp.ltf srcs ws th).eval x (tc0EvalGates x gs₁ []) := congrArg (fun z => decide (th ≤ z)) hsum
      change _ ++ [TC0GateOp.eval _ _ _] = _; rw [hev, List.append_assoc]

private theorem filter_length_eq_count_map {α : Type} (l : List α) (p : α → Bool) : (l.filter p).length = (l.map p).count true := by
  induction l with | nil => rfl | cons a _ ih => simp only [List.filter_cons, List.map_cons, count_true_cons]; cases p a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, ih, Nat.add_zero]

private theorem tc0Eval_ltf_then_maj (x : Word) (pre bot : List TC0GateOp) (pv : List Bool) (off : Nat) (hpv : tc0EvalGates x pre [] = pv) (hlen : pv.length = off)
    (hbot : ∀ g ∈ bot, ∃ srcs ws th, g = TC0GateOp.ltf srcs ws th ∧ ∀ s ∈ srcs, s < off) :
    OracleCircuit.lookup (tc0EvalGates x (pre ++ bot ++ [TC0GateOp.maj ((List.range bot.length).map (fun j => off + j))]) []) (off + bot.length) =
      decide (bot.length + 1 ≤ 2 * (bot.filter (fun g => g.eval x pv)).length) := by
  have hpre : tc0EvalGates x (pre ++ bot) [] = pv ++ bot.map (fun g => g.eval x pv) := by rw [tc0EvalGates_ltf_layer x pre bot (by rw [hpv, hlen]; exact hbot), hpv]
  let top := TC0GateOp.maj ((List.range bot.length).map (fun j => off + j))
  have htop : OracleCircuit.lookup (tc0EvalGates x (pre ++ bot ++ [top]) []) (off + bot.length) = top.eval x (pv ++ bot.map (fun g => g.eval x pv)) := by
    rw [tc0EvalGates_append, hpre]; simp only [tc0EvalGates, List.foldl_cons, List.foldl_nil, OracleCircuit.lookup]
    have hlen' : (pv ++ bot.map (fun g => g.eval x pv)).length = off + bot.length := by simp only [List.length_append, List.length_map, hlen]
    rw [List.getElem?_append_right (by rw [hlen']), hlen', Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hfilt : (((List.range bot.length).map (fun j => off + j)).filter (OracleCircuit.lookup (pv ++ bot.map (fun g => g.eval x pv)))).length = (bot.filter (fun g => g.eval x pv)).length := by
    rw [filter_length_eq_count_map, filter_length_eq_count_map]; refine congrArg (fun l : List Bool => l.count true) ?_
    apply List.ext_getElem (by simp only [List.length_map, List.length_range]); intro i hi1 _
    have hibt : i < bot.length := by simpa only [List.length_map, List.length_range] using hi1
    simp only [List.getElem_map, List.getElem_range, OracleCircuit.lookup]
    rw [List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_right off i), hlen, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hibt, Option.map_some, Option.getD_some]
  rw [htop]; dsimp only [top, TC0GateOp.eval]; rw [List.length_map, List.length_range]; exact congrArg (fun k => decide (bot.length + 1 ≤ 2 * k)) hfilt

private theorem ltfWireSum_shift_replicate (pre vals : Word) (off k : Nat) (w : Int) (hoff : pre.length = off) (hk : k ≤ vals.length) :
    ltfWireSum (pre ++ vals) ((List.range k).map (fun j => off + j)) (List.replicate k w) = w * ((vals.take k).count true : Int) := by
  induction k with
  | zero => simp only [List.range_zero, List.map_nil, List.replicate_zero, ltfWireSum, List.zip_nil_left, intSum_nil, List.take_zero, List.count_nil, Int.natCast_zero, Int.mul_zero]
  | succ k ih =>
      unfold ltfWireSum; rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.replicate_succ',
        List.zip_append (by simp only [List.length_map, List.length_range, List.length_replicate]), intSum_append, ← ltfWireSum, ih (Nat.le_of_lt hk)]
      have hget : OracleCircuit.lookup (pre ++ vals) (off + k) = vals[k] := by
        unfold OracleCircuit.lookup; rw [List.getElem?_append_right (by rw [hoff]; exact Nat.le_add_right off k), hoff, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk]; rfl
      have htail : intSum (List.zip [off + k] [w]) (fun pr => if OracleCircuit.lookup (pre ++ vals) pr.1 then pr.2 else 0) = if vals[k] then w else 0 := by
        simp only [List.zip_cons_cons, List.zip_nil_right, intSum_cons, intSum_nil, Int.add_zero, hget]
      rw [htail, List.take_succ_eq_append_getElem hk, List.count_append]
      cases vals[k]
      · have h0 : ([false].count true : Nat) = 0 := rfl; simp only [h0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Int.add_zero]
      · have h1 : ([true].count true : Nat) = 1 := rfl; simp only [h1, ↓reduceIte, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]

private theorem parity_filter_odd_count (t : Nat) : ((List.range t).filter (fun k => decide ((k + 1) % 2 = 1))).length = (t + 1) / 2 := by
  induction t with | zero => rfl | succ t ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]; simp only [List.filter_cons, List.filter_nil]
    by_cases ho : (t + 1) % 2 = 1 <;> [simp only [decide_eq_true ho, ↓reduceIte, List.length_singleton]; simp only [decide_eq_false ho, Bool.false_eq_true, ↓reduceIte, List.length_nil]] <;> (clear * - ho; omega)
private theorem parity_slice_filter_full (m : Nat) :
    ((List.range m).filter (fun k => if (k + 1) % 2 = 1 then decide (k + 1 ≤ m) else decide (m ≤ k))).length = m / 2 + m % 2 := by
  cases m with | zero => rfl | succ m =>
    have hcongr : (List.range m).filter (fun k => if (k + 1) % 2 = 1 then decide (k + 1 ≤ m + 1) else decide (m + 1 ≤ k)) = (List.range m).filter (fun k => decide ((k + 1) % 2 = 1)) :=
      List.filter_congr fun k hk => by
        have hkm := List.mem_range.mp hk
        by_cases ho : (k + 1) % 2 = 1 <;> [simp only [ho, ↓reduceIte, decide_eq_true (Nat.le_succ_of_le hkm)]; simp only [ho, ↓reduceIte, decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_of_lt hkm))]] <;> rfl
    rw [List.range_succ, List.filter_append, List.length_append, hcongr, parity_filter_odd_count m]; simp only [List.filter_cons, List.filter_nil]
    by_cases ho : (m + 1) % 2 = 1
    · simp only [ho, ↓reduceIte, decide_eq_true (Nat.le_refl (m + 1)), List.length_singleton]
    · simp only [ho, ↓reduceIte, decide_eq_false (Nat.not_succ_le_self m), Bool.false_eq_true, List.length_nil]; clear * - ho; omega
private theorem parity_slice_filter_count (n c : Nat) (hc : c ≤ n) :
    ((List.range n).filter (fun k => if (k + 1) % 2 = 1 then decide (k + 1 ≤ c) else decide (c ≤ k))).length = n / 2 + c % 2 := by
  induction n generalizing c with
  | zero => have hc0 : c = 0 := (by omega); subst hc0; rfl
  | succ n ih =>
      by_cases hcn : c ≤ n
      · rw [List.range_succ, List.filter_append, List.length_append, ih c hcn]; simp only [List.filter_cons, List.filter_nil]
        by_cases ho : (n + 1) % 2 = 1 <;> [ (simp only [ho, ↓reduceIte, decide_eq_false (by omega : ¬ (n + 1 ≤ c)), Bool.false_eq_true, List.length_nil]; omega); (simp only [ho, ↓reduceIte, decide_eq_true hcn, List.length_singleton]; omega) ]
      · have hcn1 : c = n + 1 := (by omega); subst hcn1; exact parity_slice_filter_full (n + 1)
private theorem shiftedParityBottom_filter (x pre vals : Word) (off n : Nat) (hoff : pre.length = off) (hvals : vals.length = n) :
    ((shiftedParityBottomGates off n).filter (fun g => g.eval x (pre ++ vals))).length = n / 2 + vals.count true % 2 := by
  unfold shiftedParityBottomGates; rw [List.filter_append, List.length_append]
  have hdum : ((if n % 2 = 0 then [TC0GateOp.ltf [] [] 1] else []).filter (fun g => g.eval x (pre ++ vals))).length = 0 := by split_ifs <;> rfl
  rw [hdum, Nat.add_zero, List.filter_map, List.length_map]
  have hcongr : (List.range n).filter ((fun g => g.eval x (pre ++ vals)) ∘ shiftedParitySliceGate off n) =
      (List.range n).filter (fun k => if (k + 1) % 2 = 1 then decide (k + 1 ≤ vals.count true) else decide (vals.count true ≤ k)) := by
    apply List.filter_congr; intro k _; dsimp only [Function.comp_def]; unfold shiftedParitySliceGate; split_ifs <;> simp only [TC0GateOp.eval]
    · rw [ltfWireSum_shift_replicate pre vals off n 1 hoff (by omega), ← hvals, List.take_length, Int.one_mul]; exact decide_eq_decide.mpr Int.ofNat_le
    · rw [ltfWireSum_shift_replicate pre vals off n (-1) hoff (by omega), ← hvals, List.take_length]; exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  rw [hcongr]; exact parity_slice_filter_count n (vals.count true) (by rw [← hvals]; exact List.count_le_length)
private theorem decide_maj_parity_eq (n c : Nat) : decide ((2 * (n / 2) + 1) + 1 ≤ 2 * (n / 2 + c % 2)) = decide (c % 2 = 1) := by
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; constructor <;> intro <;> omega
private theorem parityWord_iff_count_odd (x : Word) : parityWord x = decide (x.count true % 2 = 1) := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
      rw [parityWord_cons, ih, count_true_cons]; cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.false_xor]
      · simp only [↓reduceIte, Bool.true_xor]; rw [Nat.add_mod]; cases hmod : xs.count true % 2 with
        | zero => rfl
        | succ k => have hm := Nat.mod_lt (xs.count true) Nat.zero_lt_two; rw [hmod] at hm; obtain rfl : k = 0 := (by clear * - hm; omega); rfl

/-- **Depth-2 Unit-Weight `TC^0` Circuit for `PARITY` (`[propext, Quot.sound]`):**
`parityTC0Circuit n` is a well-formed depth-2 `MAJ ∘ LTF` (`TC^0`) circuit of
size `≤ 2 * n + 3` with unit weights (`|w| ≤ 1`) computing `parityWord` on all
`n`-bit inputs. -/
theorem parity_in_TC0_depth2 (n : Nat) :
    (parityTC0Circuit n).WellFormed ∧ (parityTC0Circuit n).varCount = n ∧ (parityTC0Circuit n).depth = 2 ∧
    (parityTC0Circuit n).gates.length ≤ 2 * n + 3 ∧ (parityTC0Circuit n).maxAbsWeight ≤ 1 ∧
    (∀ x : Word, x.length = n → (parityTC0Circuit n).eval x = parityWord x) := by
  refine ⟨parityTC0Circuit_wellFormed n, rfl, parityTC0Circuit_depth n, parityTC0Circuit_size_le n, parityTC0Circuit_maxAbsWeight_le n, fun x hx => ?_⟩
  let inputs := (List.range n).map TC0GateOp.input
  have hinp : tc0EvalGates x inputs [] = x := by rw [tc0EvalGates_inputs, ← hx]; exact OracleCircuit.lookup_range x
  have hbot : ∀ g ∈ parityBottomGates n, ∃ srcs ws th, g = .ltf srcs ws th ∧ ∀ s ∈ srcs, s < n := fun g hg => by
    rw [parityBottomGates_eq_shifted] at hg; obtain ⟨srcs, ws, th, heq, _, hsrcs, _⟩ := shiftedParityBottomGates_mem_spec 0 n g hg
    exact ⟨srcs, ws, th, heq, fun s hs => by have := (hsrcs s hs).2; omega⟩
  have hev : (parityTC0Circuit n).eval x = decide ((parityBottomGates n).length + 1 ≤ 2 * ((parityBottomGates n).filter (fun g => g.eval x x)).length) :=
    tc0Eval_ltf_then_maj x inputs (parityBottomGates n) x n hinp hx hbot
  have hfc : ((parityBottomGates n).filter (fun g => g.eval x x)).length = n / 2 + x.count true % 2 := by
    rw [parityBottomGates_eq_shifted]; exact shiftedParityBottom_filter x [] x 0 n rfl hx
  rw [hfc, parityBottomGates_length] at hev; rw [hev, parityWord_iff_count_odd, decide_maj_parity_eq]

/-- **`PARITY ∈ TC^0`** (`[propext, Quot.sound]`): `parityTC0Circuit` places `parityWord` in
constant-depth linear-size unit-weight `TC^0`. -/
theorem parity_in_TC0 : InTC0 parityWord :=
  ⟨2, 2, 1, parityTC0Circuit, parityTC0Circuit_wellFormed, fun _ => rfl, fun _ => Nat.le_of_eq (parityTC0Circuit_depth _),
    fun n => by have := parityTC0Circuit_size_le n; rw [Nat.pow_one]; omega,
    fun n => by have := parityTC0Circuit_maxAbsWeight_le n; rw [Nat.pow_one]; omega,
    fun n x hx => (parity_in_TC0_depth2 n).2.2.2.2.2 x ((mem_wordsOfLen_iff n x).mp hx)⟩

/-- **`PARITY ∉ AC^0[3]`** (`[propext, Quot.sound]`): direct wrapper around `AC0ParityLowerBound.parity_not_in_AC0`. -/
theorem parity_not_in_AC0_3 : ¬ InAC0_3 parityWord := fun ⟨d, A, k, C, hwf, hvc, hd, hsz, hcomp⟩ =>
  AC0ParityLowerBound.parity_not_in_AC0 d A k C hwf hvc hd hsz hcomp

/-- **Strict Separation `PARITY ∈ TC^0 \ AC^0[3]` (`[propext, Quot.sound]`):**
`PARITY` is computable by explicit depth-2 linear-size unit-weight `TC^0`
circuits (`parityTC0Circuit`) while admitting no constant-depth polynomial-size
`AC^0[3]` circuit family. -/
theorem parity_separates_TC0_from_AC0_3 :
    InTC0 parityWord ∧ ¬ InAC0_3 parityWord ∧
      (∀ n, (parityTC0Circuit n).WellFormed ∧ (parityTC0Circuit n).depth = 2 ∧
        (parityTC0Circuit n).gates.length ≤ 2 * n + 3 ∧ (parityTC0Circuit n).maxAbsWeight ≤ 1 ∧
        ∀ x ∈ wordsOfLen n, (parityTC0Circuit n).eval x = parityWord x) :=
  ⟨parity_in_TC0, parity_not_in_AC0_3, fun n => let h := parity_in_TC0_depth2 n; ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun x hx => h.2.2.2.2.2 x ((mem_wordsOfLen_iff n x).mp hx)⟩⟩

/-! ## Section 3: Exponential Depth-2 `TC^0` Lower Bound for `IP_2` -/

private theorem int_neg_natAbs_le (w : Int) : -(w.natAbs : Int) ≤ w ∧ w ≤ (w.natAbs : Int) := by
  cases w with | ofNat k => exact ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg k)) (Int.natCast_nonneg k), Int.le_refl _⟩ | negSucc k => change -(((k + 1 : Nat) : Int)) ≤ -((k + 1 : Nat) : Int) ∧ -((k + 1 : Nat) : Int) ≤ ((k + 1 : Nat) : Int); exact ⟨Int.le_refl _, by omega⟩
private theorem int_mul_le_mul_nonneg_left {a b c : Int} (ha : 0 ≤ a) (h : b ≤ c) : a * b ≤ a * c :=
  Int.sub_nonneg.mp (Int.mul_sub a c b ▸ Int.mul_nonneg ha (Int.sub_nonneg.mpr h))
private theorem int_mul_le_mul_nonneg_right {a b c : Int} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c :=
  Int.mul_comm a c ▸ Int.mul_comm b c ▸ int_mul_le_mul_nonneg_left hc h
private theorem nat_pow_mul_two (n : Nat) : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← Nat.pow_add, ← Nat.two_mul]
private theorem intSum_pair_gate_comm {α : Type} (l₁ l₂ : List Word) (gs : List α) (a : α → Word → Word → Int) (b : Word → Word → Int) :
    intSum l₁ (fun x => intSum l₂ (fun y => intSum gs (fun g => a g x y) * b x y)) = intSum gs (fun g => intSum l₁ (fun x => intSum l₂ (fun y => a g x y * b x y))) := by
  rw [intSum_congr (fun x _ => intSum_congr (fun y _ => intSum_mul_right gs (b x y) (fun g => a g x y))),
    intSum_congr (fun x _ => intSum_comm l₂ gs (fun y g => a g x y * b x y)), intSum_comm]

/-- Binary inner product mod 2 of `x` and `y`: `⨁_i (x_i ∧ y_i)`. -/
def ip2 : Word → Word → Bool | [], _ | _, [] => false | a :: xs, b :: ys => xor (a && b) (ip2 xs ys)
/-- `IP_2` on a single word `z`: inner product of first `z.length / 2` bits with remaining bits. -/
def ip2Word (z : Word) : Bool := ip2 (z.take (z.length / 2)) (z.drop (z.length / 2))
/-- Signed Walsh–Hadamard matrix entry `H(x, y) = (-1)^{IP_2(x, y)}`. -/
def hadamardEntry (x y : Word) : Int := if ip2 x y then -1 else 1

/-- `ip2Word (x ++ y)` equals `ip2 x y` whenever `x` and `y` both have length `n`. -/
theorem ip2Word_append_eq {n : Nat} {x y : Word} (hx : x.length = n) (hy : y.length = n) : ip2Word (x ++ y) = ip2 x y := by
  have hlen : (x ++ y).length / 2 = n := by rw [List.length_append, hx, hy]; omega
  unfold ip2Word; rw [hlen, take_append_left_eq hx, drop_append_left_eq hx]
private theorem ip2_replicate_false (n : Nat) (y : Word) : ip2 (List.replicate n false) y = false := by
  induction n generalizing y with | zero => cases y <;> rfl | succ n ih =>
    cases y with | nil => rfl | cons _ ys => simp only [List.replicate_succ, ip2, Bool.false_and, Bool.false_xor, ih ys]
private theorem hadamard_replicate_false (n : Nat) (y : Word) : hadamardEntry (List.replicate n false) y = 1 := by
  simp only [hadamardEntry, ip2_replicate_false, Bool.false_eq_true, ↓reduceIte]

/-- **Walsh–Hadamard Row Orthogonality (`[propext, Quot.sound]`):**
`∑_{y ∈ {0,1}^n} H(x₁, y) * H(x₂, y) = if x₁ = x₂ then 2^n else 0`. -/
theorem ip2_row_orthogonality (n : Nat) {x₁ x₂ : Word} (hx₁ : x₁.length = n) (hx₂ : x₂.length = n) :
    intSum (wordsOfLen n) (fun y => hadamardEntry x₁ y * hadamardEntry x₂ y) = if x₁ = x₂ then ((2 ^ n : Nat) : Int) else 0 := by
  induction n generalizing x₁ x₂ with
  | zero => obtain rfl := List.length_eq_zero_iff.mp hx₁; obtain rfl := List.length_eq_zero_iff.mp hx₂; rfl
  | succ n ih =>
      rcases x₁ with _ | ⟨a, xs⟩; · cases hx₁
      rcases x₂ with _ | ⟨b, ys⟩; · cases hx₂
      rw [wordsOfLen, intSum_append, intSum_map, intSum_map]
      have hf : intSum (wordsOfLen n) (fun w => hadamardEntry (a :: xs) (false :: w) * hadamardEntry (b :: ys) (false :: w)) =
          intSum (wordsOfLen n) (fun w => hadamardEntry xs w * hadamardEntry ys w) :=
        intSum_congr fun w _ => by cases h1 : ip2 xs w <;> cases h2 : ip2 ys w <;> simp only [hadamardEntry, ip2, h1, h2] <;> cases a <;> cases b <;> rfl
      have ht : intSum (wordsOfLen n) (fun w => hadamardEntry (a :: xs) (true :: w) * hadamardEntry (b :: ys) (true :: w)) =
          (if a = b then (1 : Int) else -1) * intSum (wordsOfLen n) (fun w => hadamardEntry xs w * hadamardEntry ys w) := by
        rw [intSum_mul_left]; exact intSum_congr fun w _ => by cases h1 : ip2 xs w <;> cases h2 : ip2 ys w <;> simp only [hadamardEntry, ip2, h1, h2] <;> cases a <;> cases b <;> rfl
      rw [hf, ht, ih (Nat.succ.inj hx₁) (Nat.succ.inj hx₂)]
      by_cases hab : a = b
      · subst hab; by_cases hxy : xs = ys
        · subst hxy; simp only [↓reduceIte, Int.one_mul, Nat.pow_succ, Nat.mul_two, Int.natCast_add]
        · simp only [↓reduceIte, hxy, show (a :: xs) ≠ (a :: ys) from fun h => hxy (List.cons.inj h).2, Int.mul_zero, Int.add_zero]
      · simp only [hab, ↓reduceIte, show (a :: xs) ≠ (b :: ys) from fun h => hab (List.cons.inj h).1, Int.neg_one_mul, Int.add_neg_eq_sub, Int.sub_self]

/-- Row sum of the Walsh–Hadamard matrix: `2 ^ n` on the all-`false` row and `0` on all other rows. -/
theorem hadamard_row_sum (n : Nat) {x : Word} (hx : x.length = n) :
    intSum (wordsOfLen n) (fun y => hadamardEntry x y) = if List.replicate n false = x then ((2 ^ n : Nat) : Int) else 0 := by
  have h := ip2_row_orthogonality n (x₁ := List.replicate n false) (x₂ := x) List.length_replicate hx
  rwa [intSum_congr fun y _ => by rw [hadamard_replicate_false, Int.one_mul]] at h

/-- Total sum of all entries of the `2^n × 2^n` Walsh–Hadamard matrix equals `2 ^ n`. -/
theorem hadamard_total_sum (n : Nat) : intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => hadamardEntry x y)) = ((2 ^ n : Nat) : Int) := by
  rw [intSum_congr fun x hx => hadamard_row_sum n ((mem_wordsOfLen_iff n x).mp hx)]
  exact intSum_ite_eq_of_nodup_mem (wordsOfLen_nodup n) ((mem_wordsOfLen_iff n _).mpr List.length_replicate) (fun _ => ((2 ^ n : Nat) : Int))

/-- **Pure-Integer Lindsey's Lemma (`[propext, Quot.sound]`):**
For any `A B : Word → Int`, `(∑_{x,y} A(x) B(y) H(x,y))^2 ≤ (∑_x A(x)^2) * (∑_y B(y)^2) * 2^n`. -/
theorem lindsey_lemma_ip2 (n : Nat) (A B : Word → Int) :
    let S := intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => A x * B y * hadamardEntry x y))
    S * S ≤ intSum (wordsOfLen n) (fun x => A x * A x) * intSum (wordsOfLen n) (fun y => B y * B y) * ((2 ^ n : Nat) : Int) := by
  intro S; let u : Word → Int := fun y => intSum (wordsOfLen n) (fun x => A x * hadamardEntry x y)
  have hS : S = intSum (wordsOfLen n) (fun y => B y * u y) := by
    dsimp only [S]; rw [intSum_comm]; refine intSum_congr fun y _ => ?_; dsimp only [u]; rw [intSum_mul_left]; exact intSum_congr fun x _ => by ac_rfl
  have hu2 : intSum (wordsOfLen n) (fun y => u y * u y) = ((2 ^ n : Nat) : Int) * intSum (wordsOfLen n) (fun x => A x * A x) := by
    have hexp : ∀ y : Word, u y * u y = intSum (wordsOfLen n) (fun x₁ => A x₁ * intSum (wordsOfLen n) (fun x₂ => A x₂ * (hadamardEntry x₁ y * hadamardEntry x₂ y))) := fun y => by
      dsimp only [u]; rw [intSum_mul_right]; refine intSum_congr fun x₁ _ => ?_
      rw [intSum_mul_left (wordsOfLen n) (A x₁ * hadamardEntry x₁ y), intSum_mul_left (wordsOfLen n) (A x₁)]; exact intSum_congr fun x₂ _ => by ac_rfl
    rw [intSum_congr (fun y _ => hexp y), intSum_comm]
    have hstep : intSum (wordsOfLen n) (fun x₁ => intSum (wordsOfLen n) (fun y => A x₁ * intSum (wordsOfLen n) (fun x₂ => A x₂ * (hadamardEntry x₁ y * hadamardEntry x₂ y)))) =
        intSum (wordsOfLen n) (fun x₁ => ((2 ^ n : Nat) : Int) * (A x₁ * A x₁)) := by
      refine intSum_congr fun x₁ hx₁ => ?_; rw [← intSum_mul_left, intSum_comm]
      have hfact : intSum (wordsOfLen n) (fun x₂ => intSum (wordsOfLen n) (fun y => A x₂ * (hadamardEntry x₁ y * hadamardEntry x₂ y))) =
          intSum (wordsOfLen n) (fun x₂ => if x₁ = x₂ then A x₂ * ((2 ^ n : Nat) : Int) else 0) :=
        intSum_congr fun x₂ hx₂ => by
          rw [← intSum_mul_left, ip2_row_orthogonality n ((mem_wordsOfLen_iff n x₁).mp hx₁) ((mem_wordsOfLen_iff n x₂).mp hx₂)]; split_ifs <;> simp only [Int.mul_zero]
      rw [hfact, intSum_ite_eq_of_nodup_mem (wordsOfLen_nodup n) hx₁ (fun z => A z * ((2 ^ n : Nat) : Int))]; ac_rfl
    rw [hstep, intSum_mul_left]
  rw [hS]; have hBnn := intSum_nonneg (l := wordsOfLen n) fun y _ => int_mul_self_nonneg (B y)
  have hcomm : intSum (wordsOfLen n) (fun y => B y * B y) * (((2 ^ n : Nat) : Int) * intSum (wordsOfLen n) (fun x => A x * A x)) =
      intSum (wordsOfLen n) (fun x => A x * A x) * intSum (wordsOfLen n) (fun y => B y * B y) * ((2 ^ n : Nat) : Int) := by ac_rfl
  exact Int.le_trans (intSum_cauchy_schwarz (wordsOfLen n) B u) (hcomm ▸ int_mul_le_mul_nonneg_left hBnn (le_of_eq hu2))

/-- Boolean indicator specialization of Lindsey's lemma: squared rectangle correlation is at most `2 ^ (3 * n)`. -/
theorem lindsey_lemma_ip2_bool (n : Nat) (A B : Word → Bool) :
    let S := intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => (if A x && B y then hadamardEntry x y else 0)))
    S * S ≤ ((2 ^ (3 * n) : Nat) : Int) := by
  let Ai : Word → Int := fun x => if A x then 1 else 0; let Bi : Word → Int := fun y => if B y then 1 else 0
  have hS : intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => if A x && B y then hadamardEntry x y else 0)) =
      intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => Ai x * Bi y * hadamardEntry x y)) :=
    intSum_congr fun x _ => intSum_congr fun y _ => by dsimp only [Ai, Bi]; cases A x <;> cases B y <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.one_mul]
  have hBoolSq : ∀ P : Word → Bool, intSum (wordsOfLen n) (fun w => (if P w then (1 : Int) else 0) * (if P w then 1 else 0)) ≤ ((2 ^ n : Nat) : Int) := fun P =>
    Int.le_trans (intSum_le_intSum (g := fun _ => (1 : Int)) fun w _ => by cases P w <;> decide) (by rw [intSum_const, wordsOfLen_length, Int.mul_one])
  have hmul := int_mul_le_mul_nonneg_right (Int.natCast_nonneg (2 ^ n))
    (Int.le_trans (int_mul_le_mul_nonneg_right (intSum_nonneg (l := wordsOfLen n) fun y _ => int_mul_self_nonneg (Bi y)) (hBoolSq A)) (int_mul_le_mul_nonneg_left (Int.natCast_nonneg (2 ^ n)) (hBoolSq B)))
  have hpow : ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) = ((2 ^ (3 * n) : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, ← Nat.pow_add, ← Nat.pow_add, ← Nat.two_mul, ← Nat.succ_mul 2 n]
  rw [hS]; exact Int.le_trans (lindsey_lemma_ip2 n Ai Bi) (hpow ▸ hmul)

/-- Signed output `{-1, +1}` of an `LTFGate (2 * n)` on `(x, y)`. -/
def ltfSigned (n : Nat) (g : LTFGate (2 * n)) (x y : Word) : Int := if g.eval (wordAssignment (m := 2 * n) (x ++ y)) then -1 else 1
/-- Correlation `∑_{x,y ∈ {0,1}^n} ltfSigned(g, x, y) * H(x, y)`. -/
def ip2Corr (n : Nat) (g : LTFGate (2 * n)) : Int := intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => ltfSigned n g x y * hadamardEntry x y))
private def ltfPrefixSum (n : Nat) (g : LTFGate (2 * n)) (x : Word) : Int := intSum (List.finRange n) (fun i => if wordAssignment (m := n) x i then g.weights ⟨i.val, by omega⟩ else 0)
private def ltfSuffixSum (n : Nat) (g : LTFGate (2 * n)) (y : Word) : Int := intSum (List.finRange n) (fun j => if wordAssignment (m := n) y j then g.weights ⟨n + j.val, by omega⟩ else 0)

private theorem ltf_weightedSum_split (n : Nat) (g : LTFGate (2 * n)) {x y : Word} (hx : x.length = n) (_hy : y.length = n) :
    g.weightedSum (wordAssignment (m := 2 * n) (x ++ y)) = ltfPrefixSum n g x + ltfSuffixSum n g y := by
  have hrange : List.range (2 * n) = List.range n ++ (List.range n).map (n + ·) := by rw [show 2 * n = n + n by omega, List.range_add]
  unfold LTFGate.weightedSum ltfPrefixSum ltfSuffixSum; rw [finRange_intSum_eq_range (2 * n), finRange_intSum_eq_range n, finRange_intSum_eq_range n, hrange, intSum_append, intSum_map]; congr 1
  · refine intSum_congr fun k hk => ?_; have hkn := List.mem_range.mp hk
    simp only [hkn, show k < 2 * n by omega, ↓reduceDIte, wordAssignment, OracleCircuit.lookup, List.getElem?_append_left (by rw [hx]; exact hkn)]; rfl
  · refine intSum_congr fun k hk => ?_; have hkn := List.mem_range.mp hk
    have hwa : wordAssignment (m := 2 * n) (x ++ y) ⟨n + k, by omega⟩ = wordAssignment (m := n) y ⟨k, hkn⟩ := by
      simp only [wordAssignment, OracleCircuit.lookup]; rw [List.getElem?_append_right (by rw [hx]; exact Nat.le_add_right n k), hx, Nat.add_sub_cancel_left]
    simp only [hkn, show n + k < 2 * n by omega, ↓reduceDIte, hwa]

private theorem ltf_prefixSum_bounds (n : Nat) (g : LTFGate (2 * n)) (x : Word) : -(g.weightSum : Int) ≤ ltfPrefixSum n g x ∧ ltfPrefixSum n g x ≤ (g.weightSum : Int) := by
  let wAbs : Int := (natSum (List.finRange n) (fun i => (g.weights ⟨i.val, by omega⟩).natAbs) : Int)
  have hwAbs_le : natSum (List.finRange n) (fun i => (g.weights ⟨i.val, by omega⟩).natAbs) ≤ g.weightSum := by
    unfold LTFGate.weightSum; rw [finRange_natSum_eq_range n, finRange_natSum_eq_range (2 * n),
      show List.range (2 * n) = List.range n ++ (List.range n).map (n + ·) by rw [show 2 * n = n + n by omega, List.range_add], natSum_append]
    exact Nat.le_trans (natSum_le_natSum fun k hk => by have hkn := List.mem_range.mp hk; simp only [hkn, show k < 2 * n by omega, ↓reduceDIte, Nat.le_refl]) (Nat.le_add_right _ _)
  have hw_eq : wAbs = intSum (List.finRange n) (fun i => ((g.weights ⟨i.val, by omega⟩).natAbs : Int)) := by dsimp only [wAbs]; rw [intSum_natCast]
  have hlo : -wAbs ≤ ltfPrefixSum n g x := by
    rw [hw_eq, ← intSum_neg]; exact intSum_le_intSum fun i _ => by have := (int_neg_natAbs_le (g.weights ⟨i.val, by omega⟩)).1; cases wordAssignment (m := n) x i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hhi : ltfPrefixSum n g x ≤ wAbs := by
    rw [hw_eq]; exact intSum_le_intSum fun i _ => by have := (int_neg_natAbs_le (g.weights ⟨i.val, by omega⟩)).2; cases wordAssignment (m := n) x i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  exact ⟨by omega, by omega⟩

private theorem ltf_prefix_k0 (n : Nat) (g : LTFGate (2 * n)) {x y : Word} (hx : x ∈ wordsOfLen n) (hy : y ∈ wordsOfLen n) :
    ∃ k0 < 2 * g.weightSum + 1, ltfPrefixSum n g x = (k0 : Int) - (g.weightSum : Int) ∧
      g.eval (wordAssignment (m := 2 * n) (x ++ y)) = decide (g.threshold ≤ ((k0 : Int) - (g.weightSum : Int)) + ltfSuffixSum n g y) := by
  obtain ⟨_, _⟩ := ltf_prefixSum_bounds n g x; let k0 : Nat := (ltfPrefixSum n g x + (g.weightSum : Int)).toNat
  have hk0_eq : ltfPrefixSum n g x = (k0 : Int) - (g.weightSum : Int) := by dsimp only [k0]; omega
  refine ⟨k0, by omega, hk0_eq, ?_⟩; simp only [LTFGate.eval, ltf_weightedSum_split n g ((mem_wordsOfLen_iff n x).mp hx) ((mem_wordsOfLen_iff n y).mp hy), ← hk0_eq]

private theorem ltf_slice_select (n : Nat) (g : LTFGate (2 * n)) (x : Word) (f : Nat → Int) :
    intSum (List.range (2 * g.weightSum + 1)) (fun k => (if ltfPrefixSum n g x = (k : Int) - (g.weightSum : Int) then (1 : Int) else 0) * f k) =
      f (ltfPrefixSum n g x + (g.weightSum : Int)).toNat := by
  obtain ⟨_, _⟩ := ltf_prefixSum_bounds n g x; let k0 := (ltfPrefixSum n g x + (g.weightSum : Int)).toNat
  have hk0 : ltfPrefixSum n g x = (k0 : Int) - (g.weightSum : Int) := by dsimp only [k0]; omega
  have hcon : intSum (List.range (2 * g.weightSum + 1)) (fun k => (if ltfPrefixSum n g x = (k : Int) - (g.weightSum : Int) then (1 : Int) else 0) * f k) =
      intSum (List.range (2 * g.weightSum + 1)) (fun k => if k0 = k then f k else 0) :=
    intSum_congr fun k _ => by by_cases hk : k0 = k <;> [ (subst hk; simp only [hk0, ↓reduceIte, Int.one_mul]); simp only [hk, show ltfPrefixSum n g x ≠ (k : Int) - (g.weightSum : Int) by omega, ↓reduceIte, Int.zero_mul] ]
  rw [hcon]; exact intSum_ite_eq_of_nodup_mem (nodup_range_cf _) (List.mem_range.mpr (by dsimp only [k0]; omega)) f

private theorem ltf_signed_eq_one_sub_two_slices (n : Nat) (g : LTFGate (2 * n)) {x y : Word} (hx : x ∈ wordsOfLen n) (hy : y ∈ wordsOfLen n) :
    let W := g.weightSum; let sA : Nat → Word → Bool := fun k w => decide (ltfPrefixSum n g w = (k : Int) - (W : Int))
    let sB : Nat → Word → Bool := fun k w => decide (g.threshold ≤ ((k : Int) - (W : Int)) + ltfSuffixSum n g w)
    ltfSigned n g x y = 1 - 2 * intSum (List.range (2 * W + 1)) (fun k => if sA k x && sB k y then (1 : Int) else 0) := by
  intro W sA sB; obtain ⟨k0, _, hk0_eq, hev⟩ := ltf_prefix_k0 n g hx hy
  have hba : ∀ a b : Bool, (if (a && b) = true then (1 : Int) else 0) = (if a = true then (1 : Int) else 0) * (if b = true then (1 : Int) else 0) := fun a b => by cases a <;> cases b <;> rfl
  have hsel : intSum (List.range (2 * W + 1)) (fun k => if sA k x && sB k y then (1 : Int) else 0) = (if sB (ltfPrefixSum n g x + (g.weightSum : Int)).toNat y then (1 : Int) else 0) := by
    dsimp only [W]; rw [intSum_congr (fun k _ => hba (sA k x) (sB k y)), intSum_congr (g := fun k : Nat =>
      (if ltfPrefixSum n g x = (k : Int) - (g.weightSum : Int) then (1 : Int) else 0) * (if sB k y then (1 : Int) else 0)) (fun k _ => by dsimp only [sA, W]; simp only [decide_eq_true_eq])]
    exact ltf_slice_select n g x (fun k => if sB k y then (1 : Int) else 0)
  rw [hsel, show (ltfPrefixSum n g x + (g.weightSum : Int)).toNat = k0 by rw [hk0_eq]; omega]
  dsimp only [ltfSigned, sB, W]; rw [hev]; simp only [decide_eq_true_eq]
  by_cases h : g.threshold ≤ ((k0 : Int) - (g.weightSum : Int)) + ltfSuffixSum n g y <;> (simp only [h, ↓reduceIte]; decide)

/-- **Single-Threshold-Gate Discrepancy Bound (`[propext, Quot.sound]`):**
Every LTF gate of weight sum `W` on `2n` variables has squared correlation `corr^2 ≤ (2 * W + 1) * 2^(3n)`
(and `≤ (2 * W + 1)^2 * 2^(3n)`) with `H = (-1)^{IP_2}`. -/
theorem ltf_ip2_correlation_sq_bound (n : Nat) (g : LTFGate (2 * n)) :
    ip2Corr n g * ip2Corr n g ≤ ((2 * g.weightSum + 1 : Nat) : Int) * ((2 ^ (3 * n) : Nat) : Int) := by
  let W := g.weightSum; let sliceA : Nat → Word → Int := fun k x => if ltfPrefixSum n g x = (k : Int) - (W : Int) then 1 else 0
  let sliceB : Nat → Word → Int := fun k y => if g.threshold ≤ ((k : Int) - (W : Int)) + ltfSuffixSum n g y then -1 else 1
  let sliceCorr : Nat → Int := fun k => intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => sliceA k x * sliceB k y * hadamardEntry x y))
  have hpoint : ∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, ltfSigned n g x y = intSum (List.range (2 * W + 1)) (fun k => sliceA k x * sliceB k y) := by
    intro x hx y hy; obtain ⟨k0, _, hk0_eq, hev⟩ := ltf_prefix_k0 n g hx hy
    rw [show intSum (List.range (2 * W + 1)) (fun k => sliceA k x * sliceB k y) = sliceB (ltfPrefixSum n g x + (g.weightSum : Int)).toNat y from
      ltf_slice_select n g x (fun k => sliceB k y), show (ltfPrefixSum n g x + (g.weightSum : Int)).toNat = k0 by rw [hk0_eq]; omega]
    dsimp only [sliceB, ltfSigned, W]; rw [hev]; simp only [decide_eq_true_eq]
  have hsplit : ip2Corr n g = intSum (List.range (2 * W + 1)) sliceCorr := by
    unfold ip2Corr; rw [intSum_congr fun x hx => intSum_congr fun y hy => by rw [hpoint x hx y hy, intSum_mul_right], intSum_congr fun x _ => intSum_comm (wordsOfLen n) (List.range (2 * W + 1)) _, intSum_comm]
  have hsum_slices : intSum (List.range (2 * W + 1)) (fun k => sliceCorr k * sliceCorr k) ≤ ((2 ^ (3 * n) : Nat) : Int) := by
    have hpt : ∀ k : Nat, sliceCorr k * sliceCorr k ≤ intSum (wordsOfLen n) (fun x => sliceA k x) * ((2 ^ (2 * n) : Nat) : Int) := fun k => by
      have hlind := lindsey_lemma_ip2 n (sliceA k) (sliceB k)
      have hA2 : intSum (wordsOfLen n) (fun x => sliceA k x * sliceA k x) = intSum (wordsOfLen n) (fun x => sliceA k x) := intSum_congr fun x _ => by dsimp only [sliceA]; split_ifs <;> rfl
      have hB2 : intSum (wordsOfLen n) (fun y => sliceB k y * sliceB k y) = ((2 ^ n : Nat) : Int) := by
        rw [intSum_congr (g := fun _ => (1 : Int)) fun y _ => by dsimp only [sliceB]; split_ifs <;> rfl, intSum_const, wordsOfLen_length, Int.mul_one]
      rw [hA2, hB2, Int.mul_assoc, ← Int.natCast_mul, nat_pow_mul_two] at hlind; exact hlind
    have hsum1 := intSum_le_intSum (l := List.range (2 * W + 1)) fun k _ => hpt k; rw [← intSum_mul_right, intSum_comm] at hsum1
    have hAx_one : intSum (wordsOfLen n) (fun x => intSum (List.range (2 * W + 1)) (fun k => sliceA k x)) = ((2 ^ n : Nat) : Int) := by
      have hrow : ∀ x : Word, intSum (List.range (2 * W + 1)) (fun k => sliceA k x) = 1 := fun x => by
        rw [intSum_congr (g := fun k => sliceA k x * 1) fun _ _ => (Int.mul_one _).symm]; exact ltf_slice_select n g x (fun _ => 1)
      rw [intSum_congr fun x _ => hrow x, intSum_const, wordsOfLen_length, Int.mul_one]
    rw [hAx_one, ← Int.natCast_mul, ← Nat.pow_add, show n + 2 * n = 3 * n by omega] at hsum1; exact hsum1
  have hcs := intSum_cauchy_schwarz (List.range (2 * W + 1)) (fun _ => (1 : Int)) sliceCorr
  rw [intSum_congr fun k _ => Int.one_mul (sliceCorr k), ← hsplit, intSum_const, List.length_range, Int.one_mul, Int.mul_one] at hcs
  exact Int.le_trans hcs (int_mul_le_mul_nonneg_left (Int.natCast_nonneg (2 * W + 1)) hsum_slices)

/-- Squared correlation of any `LTFGate (2 * n)` with `IP_2` is at most `(2 * g.weightSum + 1)^2 * 2^(3 * n)`. -/
theorem ltf_ip2_correlation_bound (n : Nat) (g : LTFGate (2 * n)) :
    ip2Corr n g * ip2Corr n g ≤ ((2 * g.weightSum + 1 : Nat) : Int) * ((2 * g.weightSum + 1 : Nat) : Int) * ((2 ^ (3 * n) : Nat) : Int) := by
  have hW : ((2 * g.weightSum + 1 : Nat) : Int) ≤ ((2 * g.weightSum + 1 : Nat) : Int) * ((2 * g.weightSum + 1 : Nat) : Int) :=
    Int.natCast_mul _ (2 * g.weightSum + 1) ▸ Int.ofNat_le.mpr (Nat.le_mul_self _)
  exact Int.le_trans (ltf_ip2_correlation_sq_bound n g) (int_mul_le_mul_nonneg_right (Int.natCast_nonneg _) hW)

/-- Explicit depth-2 `MAJ ∘ LTF` circuit: top strict majority over `gs : List (LTFGate m)`. -/
structure Depth2MAJLTFCircuit (m : Nat) where gates : List (LTFGate m)
/-- Evaluates a depth-2 `MAJ ∘ LTF` circuit by taking strict majority over its bottom `LTFGate` list. -/
def Depth2MAJLTFCircuit.eval {m : Nat} (C : Depth2MAJLTFCircuit m) (w : Word) : Bool :=
  decide (C.gates.length + 1 ≤ 2 * (C.gates.filter (fun g => g.eval (wordAssignment (m := m) w))).length)
/-- Maximum `L¹` weight sum across all bottom `LTFGate`s of a `Depth2MAJLTFCircuit`. -/
def Depth2MAJLTFCircuit.maxWeight {m : Nat} (C : Depth2MAJLTFCircuit m) : Nat := C.gates.foldl (fun acc g => max acc g.weightSum) 0

private theorem intSum_ltfSigned_eq (n : Nat) (gs : List (LTFGate (2 * n))) (x y : Word) :
    intSum gs (fun g => ltfSigned n g x y) = (gs.length : Int) - 2 * ((gs.filter (fun g => g.eval (wordAssignment (m := 2 * n) (x ++ y)))).length : Int) := by
  induction gs with | nil => rfl | cons g _ ih =>
    rw [intSum_cons, ih]; simp only [List.length_cons, List.filter_cons, ltfSigned]
    cases g.eval (wordAssignment (m := 2 * n) (x ++ y)) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

private theorem exists_mem_of_not_forall_lt {α : Type} (l : List α) (h : α → Int) (B : Int) (hlt : ¬ ∀ a ∈ l, h a < B) : ∃ a ∈ l, B ≤ h a := by
  induction l with | nil => exact absurd (fun _ hmem => by cases hmem) hlt | cons a _ ih =>
    by_cases ha : B ≤ h a
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨x, hx, hbx⟩ := ih fun hall => hlt fun x hx => by rcases List.mem_cons.mp hx with rfl | hx' <;> [omega; exact hall x hx']
      exact ⟨x, List.mem_cons_of_mem a hx, hbx⟩

private theorem maj_corr_sum_ge_general (n : Nat) (C : Depth2MAJLTFCircuit (2 * n)) (f : Word → Word → Bool)
    (hcomp : ∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, C.eval (x ++ y) = f x y) :
    let F := fun x y => if f x y then (-1 : Int) else 1
    ((2 ^ (2 * n) : Nat) : Int) - (if C.gates.length % 2 = 0 then intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => F x y)) else 0) ≤
      intSum C.gates (fun g => intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => ltfSigned n g x y * F x y))) := by
  intro F; rw [← intSum_pair_gate_comm]
  have hagree : ∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, (if C.gates.length % 2 = 0 then 1 - F x y else (1 : Int)) ≤ intSum C.gates (fun g => ltfSigned n g x y) * F x y := by
    intro x hx y hy; have hev := hcomp x hx y hy; rw [intSum_ltfSigned_eq]; dsimp only [Depth2MAJLTFCircuit.eval] at hev
    change decide (C.gates.length + 1 ≤ 2 * (C.gates.filter (fun g => g.eval (wordAssignment (m := 2 * n) (x ++ y)))).length) = f x y at hev
    cases hf : f x y <;> rw [hf] at hev
    · have := of_decide_eq_false hev; dsimp only [F]; simp only [hf, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
    · have := of_decide_eq_true hev; dsimp only [F]; simp only [hf, ↓reduceIte]; split_ifs <;> omega
  have hsum := intSum_le_intSum (l := wordsOfLen n) fun x hx => intSum_le_intSum (l := wordsOfLen n) fun y hy => hagree x hx y hy
  by_cases hpar : C.gates.length % 2 = 0
  · have hLHS : intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => if C.gates.length % 2 = 0 then 1 - F x y else (1 : Int))) =
        ((2 ^ (2 * n) : Nat) : Int) - intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => F x y)) := by
      simp only [hpar, ↓reduceIte]; rw [intSum_congr fun x _ => by rw [intSum_sub, intSum_const, wordsOfLen_length, Int.mul_one], intSum_sub, intSum_const, wordsOfLen_length, ← Int.natCast_mul, nat_pow_mul_two]
    simp only [hpar, ↓reduceIte]; exact hLHS ▸ hsum
  · have hLHS : intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => if C.gates.length % 2 = 0 then 1 - F x y else (1 : Int))) = ((2 ^ (2 * n) : Nat) : Int) := by
      simp only [hpar, ↓reduceIte, intSum_const, wordsOfLen_length, Int.mul_one, ← Int.natCast_mul, nat_pow_mul_two]
    simp only [hpar, ↓reduceIte, Int.sub_zero]; exact hLHS ▸ hsum

/-- **Discriminator Lemma (`[propext, Quot.sound]`):**
If a depth-2 `MAJ ∘ LTF` circuit of `s` gates computes `IP_2` and `s + 1 ≤ 2^n` (with `1 ≤ n`),
some bottom `LTFGate` has correlation `(s + 1) * corr(g, H) ≥ 2^(2n)`. -/
theorem maj_correlation_sum_ge (n : Nat) (C : Depth2MAJLTFCircuit (2 * n)) (hcomp : ∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, C.eval (x ++ y) = ip2 x y) :
    ((2 ^ (2 * n) : Nat) : Int) - ((2 ^ n : Nat) : Int) ≤ intSum C.gates (ip2Corr n) := by
  have h := maj_corr_sum_ge_general n C ip2 hcomp; dsimp only at h
  change ((2 ^ (2 * n) : Nat) : Int) - (if C.gates.length % 2 = 0 then intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => hadamardEntry x y)) else 0) ≤ intSum C.gates (ip2Corr n) at h
  rw [hadamard_total_sum] at h; split_ifs at h
  · exact h
  · have h2nn : (0 : Int) ≤ ((2 ^ n : Nat) : Int) := Int.natCast_nonneg _; omega

/-- Hajnal–Maass–Pudlák–Szegedy–Turán discriminator lemma for `Depth2MAJLTFCircuit` computing `IP_2`. -/
theorem maj_discriminator_lemma (n : Nat) (hn : 1 ≤ n) (C : Depth2MAJLTFCircuit (2 * n)) (hcomp : ∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, C.eval (x ++ y) = ip2 x y) :
    (2 ^ n < C.gates.length + 1) ∨ (1 ≤ C.gates.length ∧ ∃ g ∈ C.gates, ((2 ^ (2 * n) : Nat) : Int) ≤ ((C.gates.length + 1 : Nat) : Int) * ip2Corr n g) := by
  by_cases hbig : 2 ^ n < C.gates.length + 1
  · exact Or.inl hbig
  · have hle : C.gates.length + 1 ≤ 2 ^ n := Nat.le_of_not_lt hbig
    have hne : 1 ≤ C.gates.length := Decidable.byContradiction fun h0 => by
      have hnil : C.gates = [] := List.length_eq_zero_iff.mp (by omega); let e0 : Word := true :: List.replicate (n - 1) false
      have hev := hcomp e0 ((mem_wordsOfLen_iff n e0).mpr (by simp only [e0, List.length_cons, List.length_replicate]; omega)) e0 ((mem_wordsOfLen_iff n e0).mpr (by simp only [e0, List.length_cons, List.length_replicate]; omega))
      have hfalse : C.eval (e0 ++ e0) = false := by dsimp only [Depth2MAJLTFCircuit.eval]; rw [hnil]; rfl
      have htrue : ip2 e0 e0 = true := by dsimp only [e0, ip2]; rw [ip2_replicate_false]; rfl
      rw [hfalse, htrue] at hev; cases hev
    refine Or.inr ⟨hne, exists_mem_of_not_forall_lt C.gates (fun g => ((C.gates.length + 1 : Nat) : Int) * ip2Corr n g) ((2 ^ (2 * n) : Nat) : Int) fun hall => ?_⟩
    have hup : ((C.gates.length + 1 : Nat) : Int) * intSum C.gates (ip2Corr n) ≤ (C.gates.length : Int) * (((2 ^ (2 * n) : Nat) : Int) - 1) := by
      rw [intSum_mul_left]; exact Int.le_trans (intSum_le_intSum fun g hg => by have := hall g hg; omega) (le_of_eq (intSum_const C.gates (((2 ^ (2 * n) : Nat) : Int) - 1)))
    have hcomb := Int.le_trans (int_mul_le_mul_nonneg_left (Int.natCast_nonneg (C.gates.length + 1)) (maj_correlation_sum_ge n C hcomp)) hup
    have h1 : ((C.gates.length + 1 : Nat) : Int) * ((2 ^ n : Nat) : Int) ≤ ((2 ^ (2 * n) : Nat) : Int) := by
      rw [show ((2 ^ (2 * n) : Nat) : Int) = ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) by rw [← Int.natCast_mul, nat_pow_mul_two]]
      exact int_mul_le_mul_nonneg_right (Int.natCast_nonneg _) (Int.ofNat_le.mpr hle)
    rw [Int.mul_sub, show ((C.gates.length + 1 : Nat) : Int) * ((2 ^ (2 * n) : Nat) : Int) = (C.gates.length : Int) * ((2 ^ (2 * n) : Nat) : Int) + ((2 ^ (2 * n) : Nat) : Int) by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul], Int.mul_sub, Int.mul_one] at hcomb
    have : (1 : Int) ≤ (C.gates.length : Int) := Int.ofNat_le.mpr hne; omega

/-- **Exponential Depth-2 `TC^0` Lower Bound for `IP_2` (`[propext, Quot.sound]`):**
Every depth-2 `MAJ ∘ LTF` circuit of `s` gates and max weight sum `≤ W`
computing `IP_2` satisfies `2^n ≤ (s + 1)^2 * (2 * W + 1)^2` and
`2^(n / 2) ≤ (s + 1) * (2 * W + 1)`. -/
theorem ip2_depth2_tc0_exp_lower_bound (n W : Nat) (C : Depth2MAJLTFCircuit (2 * n))
    (hW : ∀ g ∈ C.gates, g.weightSum ≤ W) (hcomp : ∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, C.eval (x ++ y) = ip2 x y) :
    2 ^ n ≤ (C.gates.length + 1) ^ 2 * (2 * W + 1) ^ 2 ∧ 2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1) := by
  have hsq : 2 ^ n ≤ (C.gates.length + 1) ^ 2 * (2 * W + 1) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
    · rcases maj_discriminator_lemma n hn C hcomp with hbig | ⟨_, g, hg, hcorr⟩
      · exact Nat.le_trans (Nat.le_of_lt hbig) (Nat.le_trans (Nat.pow_two _ ▸ Nat.le_mul_self _) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))))
      · have hWg : ((2 * g.weightSum + 1 : Nat) : Int) ≤ ((2 * W + 1 : Nat) : Int) := Int.ofNat_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hW g hg)) 1)
        have hltfW := Int.le_trans (ltf_ip2_correlation_bound n g) (int_mul_le_mul_nonneg_right (Int.natCast_nonneg _)
          (Int.le_trans (int_mul_le_mul_nonneg_right (Int.natCast_nonneg _) hWg) (int_mul_le_mul_nonneg_left (Int.natCast_nonneg _) hWg)))
        have hsq1 := Int.le_trans (int_mul_le_mul_nonneg_left (Int.natCast_nonneg _) hcorr) (int_mul_le_mul_nonneg_right (Int.le_trans (Int.natCast_nonneg _) hcorr) hcorr)
        have hsq2 : (((C.gates.length + 1 : Nat) : Int) * ip2Corr n g) * (((C.gates.length + 1 : Nat) : Int) * ip2Corr n g) =
            ((C.gates.length + 1 : Nat) : Int) * ((C.gates.length + 1 : Nat) : Int) * (ip2Corr n g * ip2Corr n g) := by ac_rfl
        have hsq3 := Int.le_trans hsq1 (hsq2 ▸ int_mul_le_mul_nonneg_left (Int.natCast_nonneg ((C.gates.length + 1) * (C.gates.length + 1))) hltfW)
        rw [show ((2 ^ (2 * n) : Nat) : Int) * ((2 ^ (2 * n) : Nat) : Int) = ((2 ^ (4 * n) : Nat) : Int) by rw [← Int.natCast_mul, ← Nat.pow_add, show 2 * n + 2 * n = 4 * n by clear * -; omega],
          show (((C.gates.length + 1) * (C.gates.length + 1) : Nat) : Int) * (((2 * W + 1 : Nat) : Int) * ((2 * W + 1 : Nat) : Int) * ((2 ^ (3 * n) : Nat) : Int)) =
            (((C.gates.length + 1) ^ 2 * (2 * W + 1) ^ 2 * 2 ^ (3 * n) : Nat) : Int) by simp only [Nat.pow_two, Int.natCast_mul]; ac_rfl,
          Int.ofNat_le, show 4 * n = n + 3 * n by clear * -; omega, Nat.pow_add] at hsq3
        exact Nat.le_of_mul_le_mul_right hsq3 (Nat.pow_pos Nat.zero_lt_two)
  refine ⟨hsq, nat_sq_le_iff ?_⟩
  calc (2 ^ (n / 2)) ^ 2 = 2 ^ (2 * (n / 2)) := by rw [Nat.pow_two, ← Nat.pow_add, ← Nat.two_mul]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_div_le n 2)
    _ ≤ (C.gates.length + 1) ^ 2 * (2 * W + 1) ^ 2 := hsq
    _ = ((C.gates.length + 1) * (2 * W + 1)) ^ 2 := by simp only [Nat.pow_two]; ac_rfl

/-- Corollary for polynomial weights `W ≤ A * (n + 2) ^ k`. -/
theorem ip2_depth2_polyweight_requires_exp_size (n A k : Nat) (C : Depth2MAJLTFCircuit (2 * n))
    (hW : ∀ g ∈ C.gates, g.weightSum ≤ A * (n + 2) ^ k) (hcomp : ∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, C.eval (x ++ y) = ip2 x y) :
    2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * A * (n + 2) ^ k + 1) :=
  Nat.mul_assoc 2 A ((n + 2) ^ k) ▸ (ip2_depth2_tc0_exp_lower_bound n (A * (n + 2) ^ k) C hW hcomp).2

private def ip2AndGates (n : Nat) : List TC0GateOp := (List.range n).map (fun i => .ltf [i, n + i] [1, 1] 2)

/-- Explicit depth-`≤ 3`, linear-size (`≤ 2 * m + 2`), unit-weight `TC^0` circuit computing `ip2Word`. -/
def ip2TC0Depth3Circuit (m : Nat) : TC0Circuit :=
  let n := m / 2; let bot := shiftedParityBottomGates m n
  { varCount := m, gates := (List.range m).map TC0GateOp.input ++ ip2AndGates n ++ bot ++ [TC0GateOp.maj ((List.range bot.length).map (fun j => m + n + j))], output := m + n + bot.length }

private theorem ip2_eq_parityWord_and (xs ys : Word) :
    ip2 xs ys = parityWord ((List.range (min xs.length ys.length)).map (fun i => OracleCircuit.lookup xs i && OracleCircuit.lookup ys i)) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons _ xs ih => cases ys with | nil => rfl | cons _ ys => rw [ip2, show min (_ :: xs).length (_ :: ys).length = min xs.length ys.length + 1 by simp only [List.length_cons]; omega, List.range_succ_eq_map, List.map_cons, parityWord_cons, List.map_map, ih ys]; rfl

private theorem ip2Word_eq_parityWord_and {m : Nat} {z : Word} (hz : z.length = m) :
    ip2Word z = parityWord ((List.range (m / 2)).map (fun i => OracleCircuit.lookup z i && OracleCircuit.lookup z (m / 2 + i))) := by
  unfold ip2Word; rw [hz, ip2_eq_parityWord_and, show min (z.take (m / 2)).length (z.drop (m / 2)).length = m / 2 by rw [List.length_take, List.length_drop, hz]; omega]
  congr 1; apply List.map_congr_left; intro i hi; have him := List.mem_range.mp hi; simp only [OracleCircuit.lookup, List.getElem?_take, him, ↓reduceIte, List.getElem?_drop]

private theorem ip2TC0Depth3Circuit_wellFormed (m : Nat) : (ip2TC0Depth3Circuit m).WellFormed := by
  let n := m / 2; let inputs := (List.range m).map TC0GateOp.input; let ands := ip2AndGates n; let bot := shiftedParityBottomGates m n
  let top := TC0GateOp.maj ((List.range bot.length).map (fun j => m + n + j))
  have hinp_len : inputs.length = m := by simp only [inputs, List.length_map, List.length_range]
  have hand_len : ands.length = n := by simp only [ands, ip2AndGates, List.length_map, List.length_range]
  have hlen2 : (inputs ++ ands).length = m + n := by rw [List.length_append, hinp_len, hand_len]
  refine ⟨by simp only [ip2TC0Depth3Circuit, List.length_append, List.length_map, List.length_range, ip2AndGates, List.length_singleton]; clear * -; omega, fun ⟨i, hi⟩ => ?_⟩
  have hi' : i < (inputs ++ ands ++ bot ++ [top]).length := hi
  change TC0GateOp.valid m i (GetElem.getElem (inputs ++ ands ++ bot ++ [top]) i hi') = true
  obtain ⟨h12, h3, h4⟩ := getElem_append3 (inputs ++ ands) bot [top] i hi'
  by_cases hi1 : i < m
  · rw [(h12 (hlen2 ▸ Nat.lt_of_lt_of_le hi1 (Nat.le_add_right _ _))).2, List.getElem_append_left (hinp_len ▸ hi1)]
    simp only [inputs, List.getElem_map, List.getElem_range, TC0GateOp.valid, decide_eq_true hi1]
  · by_cases hi2 : i < m + n
    · rw [(h12 (hlen2 ▸ hi2)).2, List.getElem_append_right (hinp_len ▸ Nat.le_of_not_lt hi1)]
      have hlt' : i - inputs.length < n := by rw [hinp_len]; clear * - hi1 hi2; omega
      simp only [ands, ip2AndGates, hinp_len, List.getElem_map, List.getElem_range, TC0GateOp.valid, List.length_cons, List.length_nil,
        List.all_cons, List.all_nil, Bool.and_true, decide_eq_true (by omega : i - m < i), decide_eq_true (by omega : n + (i - m) < i)]; rfl
    · by_cases hi3 : i < m + n + bot.length
      · obtain ⟨hb, hget⟩ := h3 (hlen2 ▸ Nat.le_of_not_lt hi2) (hlen2 ▸ hi3); rw [hget]
        obtain ⟨srcs, ws, th, heq, hlen, hsrcs, _⟩ := shiftedParityBottomGates_mem_spec m n _ (List.getElem_mem hb)
        exact tc0GateOp_valid_mono (Nat.le_of_not_lt hi2) _ (heq ▸ by simp only [TC0GateOp.valid, decide_eq_true hlen, Bool.true_and, List.all_eq_true, decide_eq_true_eq]; exact fun s hs => (hsrcs s hs).2)
      · obtain ⟨ht, hget⟩ := h4 (hlen2 ▸ Nat.le_of_not_lt hi3); rw [hget]
        have hz : i - ((inputs ++ ands).length + bot.length) = 0 := by simp only [List.length_singleton] at ht; clear * - ht; omega
        simp only [hz, List.getElem_cons_zero, top, TC0GateOp.valid, List.all_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq]
        rintro _ ⟨_, _, rfl⟩; omega

private theorem ip2TC0Depth3Circuit_depth_le (m : Nat) : (ip2TC0Depth3Circuit m).depth ≤ 3 := by
  let n := m / 2; let inputs := (List.range m).map TC0GateOp.input; let ands := ip2AndGates n; let bot := shiftedParityBottomGates m n
  have hand_ds : tc0Depths (inputs ++ ands) = List.replicate m 0 ++ List.replicate n 1 := by
    have hand_spec : ∀ g ∈ ands, ∃ srcs ws th, g = .ltf srcs ws th ∧ ∀ s ∈ srcs, s < m := fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi
      exact ⟨[i, n + i], [1, 1], 2, rfl, fun s hs => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl <;> omega⟩
    rw [show n = ands.length by simp only [ands, ip2AndGates, List.length_map, List.length_range]]; exact tc0Depths_inputs_ltf_one m ands hand_spec
  have hpre_ds : ∀ x ∈ tc0Depths (inputs ++ ands), x ≤ 1 := fun x hx => by
    rw [hand_ds] at hx; rcases List.mem_append.mp hx with hm | hm
    · rw [List.eq_of_mem_replicate hm]; exact Nat.zero_le 1
    · rw [List.eq_of_mem_replicate hm]
  have hbot_spec : ∀ g ∈ bot, ∃ srcs ws th, g = .ltf srcs ws th ∧ ∀ s ∈ srcs, s < (tc0Depths (inputs ++ ands)).length := fun g hg =>
    let ⟨srcs, ws, th, heq, _, hsrcs, _⟩ := shiftedParityBottomGates_mem_spec m n g hg
    ⟨srcs, ws, th, heq, fun s hs => by rw [hand_ds, List.length_append, List.length_replicate, List.length_replicate]; exact (hsrcs s hs).2⟩
  obtain ⟨rest, _, hrest_le, hpre_eq⟩ := tc0Depths_ltf_layer_mem_le (inputs ++ ands) bot 1 hpre_ds hbot_spec
  exact tc0Depth_append_maj_le (inputs ++ ands ++ bot) _ 2 fun x hx => by
    rw [hpre_eq] at hx; rcases List.mem_append.mp hx with hm | hm <;> [exact Nat.le_trans (hpre_ds x hm) (Nat.le_succ 1); exact hrest_le x hm]

private theorem ip2TC0Depth3Circuit_size_le (m : Nat) : (ip2TC0Depth3Circuit m).gates.length ≤ 2 * m + 2 := by
  simp only [ip2TC0Depth3Circuit, List.length_append, List.length_map, List.length_range, ip2AndGates, shiftedParityBottomGates_length, List.length_singleton]; omega

private theorem ip2TC0Depth3Circuit_maxAbsWeight_le (m : Nat) : (ip2TC0Depth3Circuit m).maxAbsWeight ≤ 1 := by
  apply tc0MaxAbsWeight_le_one; intro g hg srcs ws th hltf w hw
  dsimp only [ip2TC0Depth3Circuit] at hg; simp only [List.mem_append, List.mem_singleton] at hg
  rcases hg with ((hm | ha) | hb) | ht
  · obtain ⟨_, _, h⟩ := List.mem_map.mp hm; rw [← h] at hltf; cases hltf
  · obtain ⟨_, _, h⟩ := List.mem_map.mp ha; rw [← h] at hltf; cases hltf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> decide
  · obtain ⟨_, _, _, heq, _, _, hws⟩ := shiftedParityBottomGates_mem_spec m (m / 2) g hb; rw [heq] at hltf; cases hltf; exact hws w hw
  · rw [ht] at hltf; cases hltf

/-- **`IP_2 ∈ TC^0` at Depth `≤ 3` (`ip2_in_TC0_depth3`, `[propext, Quot.sound]`):**
Contrasts sharply with `ip2_depth2_tc0_exp_lower_bound`: adding one threshold layer drops the
required size from `2^{Ω(n)}` to linear `≤ 2 * m + 2` (`≤ 4 * n + 2`) with unit weights. -/
theorem ip2_in_TC0_depth3 (m : Nat) :
    (ip2TC0Depth3Circuit m).WellFormed ∧ (ip2TC0Depth3Circuit m).varCount = m ∧ (ip2TC0Depth3Circuit m).depth ≤ 3 ∧
    (ip2TC0Depth3Circuit m).gates.length ≤ 2 * m + 2 ∧ (ip2TC0Depth3Circuit m).maxAbsWeight ≤ 1 ∧
    (∀ z : Word, z.length = m → (ip2TC0Depth3Circuit m).eval z = ip2Word z) := by
  refine ⟨ip2TC0Depth3Circuit_wellFormed m, rfl, ip2TC0Depth3Circuit_depth_le m, ip2TC0Depth3Circuit_size_le m, ip2TC0Depth3Circuit_maxAbsWeight_le m, fun z hz => ?_⟩
  let n := m / 2; let inputs := (List.range m).map TC0GateOp.input; let ands := ip2AndGates n; let bot := shiftedParityBottomGates m n
  let andVals : Word := (List.range n).map (fun i => OracleCircuit.lookup z i && OracleCircuit.lookup z (n + i))
  have hinp : tc0EvalGates z inputs [] = z := by rw [tc0EvalGates_inputs, ← hz]; exact OracleCircuit.lookup_range z
  have hand_eval : ∀ k ≤ n, tc0EvalGates z (inputs ++ (List.range k).map (fun i => .ltf [i, n + i] [1, 1] 2)) [] =
      z ++ (List.range k).map (fun i => OracleCircuit.lookup z i && OracleCircuit.lookup z (n + i)) := by
    intro k hk; induction k with
    | zero => simp only [List.range_zero, List.map_nil, List.append_nil, hinp]
    | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, tc0EvalGates_append, ih (Nat.le_of_lt hk)]
        simp only [tc0EvalGates, List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons, List.map_nil, List.append_assoc]; congr 2
        have hk_lt : k < z.length := by clear * - hk hz; omega
        have hnk_lt : n + k < z.length := by clear * - hk hz; omega
        have hsum : ltfWireSum (z ++ (List.range k).map (fun i => OracleCircuit.lookup z i && OracleCircuit.lookup z (n + i))) [k, n + k] [1, 1] =
            (if OracleCircuit.lookup z k then (1 : Int) else 0) + (if OracleCircuit.lookup z (n + k) then (1 : Int) else 0) := by
          cases h1 : z[k]?.getD false <;> cases h2 : z[n + k]?.getD false <;>
            simp only [ltfWireSum, List.zip_cons_cons, List.zip_nil_right, intSum_cons, intSum_nil, Int.add_zero,
              OracleCircuit.lookup, List.getElem?_append_left hk_lt, List.getElem?_append_left hnk_lt, h1, h2]
        have hdec : decide ((2 : Int) ≤ (if OracleCircuit.lookup z k then (1 : Int) else 0) + (if OracleCircuit.lookup z (n + k) then (1 : Int) else 0)) =
            (OracleCircuit.lookup z k && OracleCircuit.lookup z (n + k)) := by cases OracleCircuit.lookup z k <;> cases OracleCircuit.lookup z (n + k) <;> rfl
        change [TC0GateOp.eval _ _ _] = [_]; simp only [TC0GateOp.eval, hsum, hdec]
  have hbot_spec : ∀ g ∈ bot, ∃ srcs ws th, g = .ltf srcs ws th ∧ ∀ s ∈ srcs, s < m + n := fun g hg =>
    let ⟨srcs, ws, th, heq, _, hsrcs, _⟩ := shiftedParityBottomGates_mem_spec m n g hg; ⟨srcs, ws, th, heq, fun s hs => (hsrcs s hs).2⟩
  have handVals_len : andVals.length = n := by simp only [andVals, List.length_map, List.length_range]
  have hev : (ip2TC0Depth3Circuit m).eval z = decide (bot.length + 1 ≤ 2 * (bot.filter (fun g => g.eval z (z ++ andVals))).length) :=
    tc0Eval_ltf_then_maj z (inputs ++ ands) bot (z ++ andVals) (m + n) (hand_eval n (Nat.le_refl n)) (by simp only [List.length_append, hz, handVals_len]) hbot_spec
  rw [shiftedParityBottom_filter z z andVals m n hz handVals_len, shiftedParityBottomGates_length] at hev
  rw [hev, ip2Word_eq_parityWord_and hz, parityWord_iff_count_odd]; dsimp only [andVals, n]; rw [decide_maj_parity_eq]

/-- `ip2Word` belongs to `InTC0` (witnessed by `ip2TC0Depth3Circuit` of depth `≤ 3` and unit weights). -/
theorem ip2Word_in_TC0 : InTC0 ip2Word :=
  ⟨3, 2, 1, ip2TC0Depth3Circuit, ip2TC0Depth3Circuit_wellFormed, fun _ => rfl, ip2TC0Depth3Circuit_depth_le,
    fun m => by have := ip2TC0Depth3Circuit_size_le m; rw [Nat.pow_one]; omega,
    fun m => by have := ip2TC0Depth3Circuit_maxAbsWeight_le m; rw [Nat.pow_one]; omega,
    fun m z hz => (ip2_in_TC0_depth3 m).2.2.2.2.2 z ((mem_wordsOfLen_iff m z).mp hz)⟩

/-! ## Section 4: Discrepancy Naturalization & Depth-3 `TC^0` Frontier -/

private theorem int_natAbs_le_of_bounds {x : Int} {K : Nat} (h1 : -(K : Int) ≤ x) (h2 : x ≤ (K : Int)) : x.natAbs ≤ K := by
  cases x with | ofNat _ => exact Int.ofNat_le.mp h2 | negSucc k => have h' : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl; change k + 1 ≤ K; rw [h'] at h1; exact Int.ofNat_le.mp (by omega)
private theorem int_natAbs_add_le (x y : Int) : (x + y).natAbs ≤ x.natAbs + y.natAbs := by
  have := int_neg_natAbs_le x; have := int_neg_natAbs_le y; exact int_natAbs_le_of_bounds (by omega) (by omega)
private theorem int_natAbs_sub_le (x y : Int) : (x - y).natAbs ≤ x.natAbs + y.natAbs := by
  have := int_neg_natAbs_le x; have := int_neg_natAbs_le y; exact int_natAbs_le_of_bounds (by omega) (by omega)
private theorem int_natAbs_sum_le {α : Type} (l : List α) (f : α → Int) : (intSum l f).natAbs ≤ natSum l (fun a => (f a).natAbs) := by
  induction l with | nil => exact Nat.zero_le 0 | cons _ _ ih => simp only [intSum_cons, natSum_cons]; exact Nat.le_trans (int_natAbs_add_le _ _) (Nat.add_le_add_left ih _)
private theorem int_natAbs_lt_of_sq_lt {x : Int} {K : Nat} (h : x * x < ((K * K : Nat) : Int)) : x.natAbs < K :=
  Decidable.byContradiction fun hge => by
    have hxsq : ((x.natAbs * x.natAbs : Nat) : Int) = x * x := by
      cases x with | ofNat _ => rfl | negSucc k => change (((k + 1) * (k + 1) : Nat) : Int) = _; rw [Int.negSucc_mul_negSucc]; rfl
    have := hxsq ▸ Int.ofNat_le.mpr (Nat.mul_le_mul (Nat.le_of_not_lt hge) (Nat.le_of_not_lt hge)); omega
private theorem evalTable_map_of_mem {k : Nat} (f : Word → Bool) {z : Word} (hz : z ∈ wordsOfLen k) :
    evalTable k ((wordsOfLen k).map f) z = f z := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
  have hi1 : i < ((wordsOfLen k).map (evalTable k ((wordsOfLen k).map f))).length := by rw [List.length_map]; exact hi
  have hi2 : i < ((wordsOfLen k).map f).length := by rw [List.length_map]; exact hi
  have hget := congrArg (fun l => l[i]?) (map_evalTable_eq_of_length (n := k) (T := (wordsOfLen k).map f) (by simp only [List.length_map, wordsOfLen_length]))
  simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, List.getElem_map] at hget; exact Option.some.inj hget

/-- Base discrepancy scaling parameter `2 ^ (m / 4 + 4)` on `m`-bit truth tables. -/
def rectR (m : Nat) : Nat := 2 ^ (m / 4 + 4)
/-- Quadratic discrepancy parameter `2 ^ (2 * (m / 4))`. -/
def rectQ (m : Nat) : Nat := 2 ^ (2 * (m / 4))
/-- Union-bound factor `rectQ m + 2^(m / 2) + 2^(m - m / 2) + 3` controlling the number of combinatorial rectangles. -/
def rectV (m : Nat) : Nat := rectQ m + 2 ^ (m / 2) + 2 ^ (m - m / 2) + 3
/-- Exact discrepancy correlation threshold `rectV m * rectR m` used by `highDiscrepancyProp`. -/
def rectThresh (m : Nat) : Nat := rectV m * rectR m

/-- Signed correlation `∑_{x ∈ A, y ∈ B} (-1)^{T(x ++ y)}` of truth table `T` on rectangle `(A, B)`. -/
def rectCorr (m₁ m₂ : Nat) (T : Word) (A B : Word → Bool) : Int :=
  intSum (wordsOfLen m₁) (fun x => intSum (wordsOfLen m₂) (fun y => if A x && B y then (if evalTable (m₁ + m₂) T (x ++ y) then -1 else 1) else 0))

/-- High-discrepancy truth-table property: every combinatorial rectangle `(A, B)` across `(m / 2, m - m / 2)` has correlation `< rectThresh m`. -/
def highDiscrepancyProp : TruthTableProperty := fun m T =>
  let m₁ := m / 2; let m₂ := m - m₁
  (allTruthTables m₁).all fun maskA => (allTruthTables m₂).all fun maskB =>
    decide ((rectCorr m₁ m₂ T (evalTable m₁ maskA) (evalTable m₂ maskB)).natAbs < rectThresh m)

/-- `highDiscrepancyProp m T = true` iff every combinatorial rectangle `(A, B)` has `|rectCorr| < rectThresh m`. -/
theorem highDiscrepancyProp_iff_forall {m : Nat} {T : Word} :
    highDiscrepancyProp m T = true ↔ ∀ A B : Word → Bool, (rectCorr (m / 2) (m - m / 2) T A B).natAbs < rectThresh m := by
  let m₁ := m / 2; let m₂ := m - m₁; constructor
  · intro h A B
    have hA : (wordsOfLen m₁).map A ∈ allTruthTables m₁ := (mem_allTruthTables_iff m₁ _).mpr (by simp only [List.length_map, wordsOfLen_length])
    have hB : (wordsOfLen m₂).map B ∈ allTruthTables m₂ := (mem_allTruthTables_iff m₂ _).mpr (by simp only [List.length_map, wordsOfLen_length])
    have h2 := decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ hA) _ hB)
    rwa [show rectCorr m₁ m₂ T (evalTable m₁ ((wordsOfLen m₁).map A)) (evalTable m₂ ((wordsOfLen m₂).map B)) = rectCorr m₁ m₂ T A B from
      intSum_congr fun x hx => intSum_congr fun y hy => by rw [evalTable_map_of_mem A hx, evalTable_map_of_mem B hy]] at h2
  · intro h; unfold highDiscrepancyProp; rw [List.all_eq_true]; intro _ _; rw [List.all_eq_true]; intro _ _; exact decide_eq_true (h _ _)

/-- Bitmask indexing `(x, y) ∈ A × B` across `wordsOfLen (m₁ + m₂)`. -/
def rectMask (m₁ m₂ : Nat) (A B : Word → Bool) : Word := (wordsOfLen (m₁ + m₂)).map (fun z => A (z.take m₁) && B (z.drop m₁))
/-- Signed correlation of truth table `T` against Boolean mask `mask`. -/
def maskedSum : Word → Word → Int | [], _ | _, [] => 0 | a :: as, t :: ts => (if a then (if t then -1 else 1) else 0) + maskedSum as ts
/-- Number of `+1` positions (`mask = true`, `T = false`) in `(mask, T)`. -/
def maskedPos : Word → Word → Nat | [], _ | _, [] => 0 | true :: as, false :: ts => 1 + maskedPos as ts | _ :: as, _ :: ts => maskedPos as ts

private theorem rectMask_length (m₁ m₂ : Nat) (A B : Word → Bool) : (rectMask m₁ m₂ A B).length = 2 ^ (m₁ + m₂) := by
  simp only [rectMask, List.length_map, wordsOfLen_length]
private theorem intSum_eq_maskedSum (xs : List Word) (p q : Word → Bool) :
    intSum xs (fun z => if p z then (if q z then (-1 : Int) else 1) else 0) = maskedSum (xs.map p) (xs.map q) := by
  induction xs with | nil => rfl | cons _ _ ih => simp only [List.map_cons, intSum_cons, maskedSum, ih]
private theorem intSum_ite_one_eq_count (xs : List Word) (p : Word → Bool) :
    intSum xs (fun z => if p z then (1 : Int) else 0) = ((xs.map p).count true : Int) := by
  induction xs with
  | nil => rfl
  | cons z _ ih => simp only [List.map_cons, intSum_cons, ih, count_true_cons]; cases p z <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Int.zero_add, Int.natCast_add, Int.natCast_one]; omega

/-- Rewrites `rectCorr m₁ m₂ T A B` as the flat masked sum `maskedSum (rectMask m₁ m₂ A B) T`. -/
theorem rectCorr_eq_maskedSum (m₁ m₂ : Nat) (T : Word) (hT : T.length = 2 ^ (m₁ + m₂)) (A B : Word → Bool) :
    rectCorr m₁ m₂ T A B = maskedSum (rectMask m₁ m₂ A B) T := by
  have h1 : rectCorr m₁ m₂ T A B = intSum (wordsOfLen (m₁ + m₂)) (fun z => if A (z.take m₁) && B (z.drop m₁) then (if evalTable (m₁ + m₂) T z then -1 else 1) else 0) := by
    rw [intSum_wordsOfLen_add m₁ m₂]; refine intSum_congr fun x hx => intSum_congr fun y _ => ?_
    rw [take_append_left_eq ((mem_wordsOfLen_iff m₁ x).mp hx), drop_append_left_eq ((mem_wordsOfLen_iff m₁ x).mp hx)]
  rw [h1, intSum_eq_maskedSum]; unfold rectMask; rw [map_evalTable_eq_of_length hT]

private theorem count_rectMask_eq (m₁ m₂ : Nat) (A B : Word → Bool) :
    (rectMask m₁ m₂ A B).count true = ((wordsOfLen m₁).filter A).length * ((wordsOfLen m₂).filter B).length := by
  have h1 : ((rectMask m₁ m₂ A B).count true : Int) = intSum (wordsOfLen (m₁ + m₂)) (fun z => if A (z.take m₁) && B (z.drop m₁) then (1 : Int) else 0) := by
    unfold rectMask; rw [intSum_ite_one_eq_count]
  have hcon : ∀ (k : Nat) (P : Word → Bool), intSum (wordsOfLen k) (fun z => if P z then (1 : Int) else 0) = (((wordsOfLen k).filter P).length : Int) := fun k P => by
    rw [intSum_ite_one_eq_count, filter_length_eq_count_map]
  have h2 : intSum (wordsOfLen (m₁ + m₂)) (fun z => if A (z.take m₁) && B (z.drop m₁) then (1 : Int) else 0) = ((wordsOfLen m₁).filter A).length * ((wordsOfLen m₂).filter B).length := by
    rw [intSum_wordsOfLen_add m₁ m₂]
    have hin : intSum (wordsOfLen m₁) (fun x => intSum (wordsOfLen m₂) (fun y => if A ((x ++ y).take m₁) && B ((x ++ y).drop m₁) then (1 : Int) else 0)) =
        intSum (wordsOfLen m₁) (fun x => (if A x then (1 : Int) else 0) * (((wordsOfLen m₂).filter B).length : Int)) := by
      refine intSum_congr fun x hx => ?_; rw [← hcon m₂ B, intSum_mul_left]; refine intSum_congr fun y _ => ?_
      rw [take_append_left_eq ((mem_wordsOfLen_iff m₁ x).mp hx), drop_append_left_eq ((mem_wordsOfLen_iff m₁ x).mp hx)]; cases A x <;> cases B y <;> rfl
    rw [hin, ← intSum_mul_right, hcon m₁ A, ← Int.natCast_mul]
  exact Int.ofNat.inj (h1.trans h2)

private theorem intSum_maskedSum_moments (mask : Word) :
    intSum (wordsOfLen mask.length) (fun T => maskedSum mask T) = 0 ∧
      intSum (wordsOfLen mask.length) (fun T => maskedSum mask T * maskedSum mask T) = ((mask.count true * 2 ^ mask.length : Nat) : Int) := by
  induction mask with
  | nil => exact ⟨rfl, rfl⟩
  | cons a rest ih =>
      obtain ⟨ih1, ih2⟩ := ih; simp only [List.length_cons, wordsOfLen, intSum_append, intSum_map]
      cases a
      · have h0 : ∀ b ts, maskedSum (false :: rest) (b :: ts) = maskedSum rest ts := fun _ _ => by simp only [maskedSum, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
        have hc : (false :: rest).count true = rest.count true := by simp only [count_true_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hf2 : ∀ b, intSum (wordsOfLen rest.length) (fun ts => maskedSum (false :: rest) (b :: ts) * maskedSum (false :: rest) (b :: ts)) =
            ((rest.count true * 2 ^ rest.length : Nat) : Int) := fun b => by rw [intSum_congr (g := fun ts => maskedSum rest ts * maskedSum rest ts) (fun ts _ => by rw [h0 b ts]), ih2]
        refine ⟨by rw [intSum_congr (g := fun ts => maskedSum rest ts) (fun ts _ => h0 false ts), intSum_congr (g := fun ts => maskedSum rest ts) (fun ts _ => h0 true ts), ih1, Int.add_zero], ?_⟩
        rw [hf2 false, hf2 true, hc, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (rest.count true * 2 ^ rest.length) 2, Nat.two_mul, Int.natCast_add]
      · have hf : ∀ ts, maskedSum (true :: rest) (false :: ts) = 1 + maskedSum rest ts := fun _ => rfl
        have ht : ∀ ts, maskedSum (true :: rest) (true :: ts) = -1 + maskedSum rest ts := fun _ => rfl
        have hc : (true :: rest).count true = rest.count true + 1 := by simp only [count_true_cons, ↓reduceIte]
        have hsum : intSum (wordsOfLen rest.length) (fun ts => maskedSum (true :: rest) (false :: ts)) + intSum (wordsOfLen rest.length) (fun ts => maskedSum (true :: rest) (true :: ts)) = 0 := by
          rw [← intSum_add, intSum_congr (g := fun ts => 2 * maskedSum rest ts) (fun ts _ => by rw [hf ts, ht ts]; clear * -; omega), ← intSum_mul_left, ih1, Int.mul_zero]
        have hsq : intSum (wordsOfLen rest.length) (fun ts => maskedSum (true :: rest) (false :: ts) * maskedSum (true :: rest) (false :: ts)) +
            intSum (wordsOfLen rest.length) (fun ts => maskedSum (true :: rest) (true :: ts) * maskedSum (true :: rest) (true :: ts)) = (((true :: rest).count true * 2 ^ (rest.length + 1) : Nat) : Int) := by
          have hpt : ∀ ts : Word, maskedSum (true :: rest) (false :: ts) * maskedSum (true :: rest) (false :: ts) +
              maskedSum (true :: rest) (true :: ts) * maskedSum (true :: rest) (true :: ts) = 2 + 2 * (maskedSum rest ts * maskedSum rest ts) := fun ts => by
            rw [hf ts, ht ts, Int.add_mul 1, Int.add_mul (-1), Int.mul_add (maskedSum rest ts) 1, Int.mul_add (maskedSum rest ts) (-1),
              Int.one_mul, Int.mul_one, show (-1 : Int) * (-1 + maskedSum rest ts) = 1 - maskedSum rest ts by clear * -; omega, show maskedSum rest ts * (-1 : Int) = -maskedSum rest ts by clear * -; omega]; clear * -; omega
          rw [← intSum_add, intSum_congr (fun ts _ => hpt ts), intSum_add, intSum_const, wordsOfLen_length, ← intSum_mul_left, ih2, hc, Nat.pow_succ, show (2 : Int) = ((2 : Nat) : Int) from rfl, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_add]
          congr 1; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ rest.length) 2, Nat.mul_left_comm (rest.count true) 2 (2 ^ rest.length)]; clear * -; omega
        exact ⟨hsum, hsq⟩

/-- **Exact Second-Moment Identity (`rectCorr_second_moment`, `[propext, Quot.sound]`):**
`∑_{T ∈ {0,1}^{2^m}} rectCorr(T, A, B)^2 = |A| * |B| * 2^(2^m) ≤ 2^m * 2^(2^m)`. -/
theorem rectCorr_second_moment (m₁ m₂ : Nat) (A B : Word → Bool) :
    intSum (allTruthTables (m₁ + m₂)) (fun T => rectCorr m₁ m₂ T A B * rectCorr m₁ m₂ T A B) =
      ((((wordsOfLen m₁).filter A).length * ((wordsOfLen m₂).filter B).length * 2 ^ (2 ^ (m₁ + m₂)) : Nat) : Int) ∧
    intSum (allTruthTables (m₁ + m₂)) (fun T => rectCorr m₁ m₂ T A B * rectCorr m₁ m₂ T A B) ≤ ((2 ^ (m₁ + m₂) * 2 ^ (2 ^ (m₁ + m₂)) : Nat) : Int) := by
  let mask := rectMask m₁ m₂ A B; have hmlen := rectMask_length m₁ m₂ A B
  have hcongr : intSum (allTruthTables (m₁ + m₂)) (fun T => rectCorr m₁ m₂ T A B * rectCorr m₁ m₂ T A B) = intSum (wordsOfLen mask.length) (fun T => maskedSum mask T * maskedSum mask T) := by
    unfold allTruthTables; rw [hmlen]; exact intSum_congr fun T hT => by rw [rectCorr_eq_maskedSum m₁ m₂ T ((mem_wordsOfLen_iff _ _).mp hT) A B]
  have hm := (intSum_maskedSum_moments mask).2; rw [hmlen] at hcongr hm; rw [count_rectMask_eq] at hm; rw [hcongr, hm]
  refine ⟨rfl, Int.ofNat_le.mpr (Nat.mul_le_mul_right _ ?_)⟩; rw [← count_rectMask_eq, ← hmlen]; exact List.count_le_length

private theorem maskedPos_false_cons (rest : Word) (b : Bool) (ts : Word) : maskedPos (false :: rest) (b :: ts) = maskedPos rest ts := by cases b <;> rfl
private theorem maskedPos_le_and_sum (mask T : Word) (h : T.length = mask.length) :
    maskedPos mask T ≤ mask.count true ∧ maskedSum mask T = 2 * (maskedPos mask T : Int) - (mask.count true : Int) := by
  induction mask generalizing T with
  | nil => cases T with | nil => exact ⟨Nat.le_refl 0, rfl⟩ | cons => cases h
  | cons a as ih => cases T with | nil => cases h | cons t ts =>
      obtain ⟨ihle, ihsum⟩ := ih ts (Nat.succ.inj h)
      cases a <;> cases t <;> simp only [maskedPos, maskedSum, Bool.false_eq_true, ↓reduceIte, Int.zero_add, count_true_cons, Nat.add_zero] <;>
        first | exact ⟨ihle, ihsum⟩ | exact ⟨by clear * - ihle; omega, by clear * - ihsum; omega⟩

private theorem natSum_maskedPos_weight (w₀ w₁ : Nat) (mask : Word) :
    natSum (wordsOfLen mask.length) (fun T => w₀ ^ (maskedPos mask T) * w₁ ^ (mask.count true - maskedPos mask T)) = 2 ^ (mask.length - mask.count true) * (w₀ + w₁) ^ mask.count true := by
  induction mask with
  | nil => rfl
  | cons a rest ih =>
      have hcnt_le : rest.count true ≤ rest.length := List.count_le_length
      simp only [List.length_cons, wordsOfLen, natSum_append, natSum_map]
      cases a
      · have hc : (false :: rest).count true = rest.count true := by simp only [count_true_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hf : ∀ b, natSum (wordsOfLen rest.length) (fun ts => w₀ ^ maskedPos (false :: rest) (b :: ts) * w₁ ^ ((false :: rest).count true - maskedPos (false :: rest) (b :: ts))) =
            2 ^ (rest.length - rest.count true) * (w₀ + w₁) ^ rest.count true := fun b => by rw [natSum_congr (fun ts _ => by rw [maskedPos_false_cons, hc]), ih]
        rw [hf false, hf true, hc, Nat.sub_add_comm hcnt_le, Nat.pow_succ, Nat.mul_comm (2 ^ (rest.length - rest.count true)) 2, Nat.mul_assoc, Nat.two_mul]
      · have hc : (true :: rest).count true = rest.count true + 1 := by simp only [count_true_cons, ↓reduceIte]
        have hf : natSum (wordsOfLen rest.length) (fun ts => w₀ ^ maskedPos (true :: rest) (false :: ts) * w₁ ^ ((true :: rest).count true - maskedPos (true :: rest) (false :: ts))) =
            w₀ * (2 ^ (rest.length - rest.count true) * (w₀ + w₁) ^ rest.count true) := by
          rw [← ih, natSum_mul_left]; refine natSum_congr fun ts _ => ?_
          change w₀ ^ (1 + maskedPos rest ts) * w₁ ^ ((true :: rest).count true - (1 + maskedPos rest ts)) = _
          rw [hc, Nat.add_comm (rest.count true) 1, Nat.add_sub_add_left 1, Nat.add_comm 1 (maskedPos rest ts), Nat.pow_succ, Nat.mul_comm (w₀ ^ maskedPos rest ts) w₀, Nat.mul_assoc]
        have ht : natSum (wordsOfLen rest.length) (fun ts => w₀ ^ maskedPos (true :: rest) (true :: ts) * w₁ ^ ((true :: rest).count true - maskedPos (true :: rest) (true :: ts))) =
            w₁ * (2 ^ (rest.length - rest.count true) * (w₀ + w₁) ^ rest.count true) := by
          rw [← ih, natSum_mul_left]; refine natSum_congr fun ts hts => ?_
          have hle := (maskedPos_le_and_sum rest ts ((mem_wordsOfLen_iff _ _).mp hts)).1; change w₀ ^ maskedPos rest ts * w₁ ^ ((true :: rest).count true - maskedPos rest ts) = _
          rw [hc, Nat.sub_add_comm hle, Nat.pow_succ, Nat.mul_comm (w₁ ^ (rest.count true - maskedPos rest ts)) w₁]; ac_rfl
        rw [hf, ht, hc, Nat.add_sub_add_right rest.length 1 (rest.count true), ← Nat.add_mul, Nat.pow_succ, Nat.mul_comm ((w₀ + w₁) ^ rest.count true) (w₀ + w₁)]; ac_rfl

private theorem bernoulli_sub_one (B j : Nat) (hj : 2 * j ≤ B) : B ^ j * (B - 2 * j) ≤ (B - 1) ^ j * B := by
  induction j with
  | zero => simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.sub_zero, Nat.le_refl]
  | succ j ih =>
      have ih' := ih (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_succ j)) hj)
      have hB1 : 1 ≤ B := Nat.le_trans (by clear * -; omega) hj
      have hstep : B * (B - 2 * (j + 1)) ≤ (B - 2 * j) * (B - 1) := by
        have ha : B * (B - 2 * (j + 1)) + B * (2 * j + 2) = B * B := by rw [← Nat.mul_add]; congr 1; clear * - hj; omega
        have h1 : (B - 2 * j) * (B - 1) + 2 * j * (B - 1) = B * (B - 1) := by rw [← Nat.add_mul]; congr 1; clear * - hj; omega
        have h1' : B * (B - 1) + B = B * B := by rw [show B * (B - 1) + B = B * (B - 1) + B * 1 by rw [Nat.mul_one], ← Nat.mul_add, Nat.sub_add_cancel hB1]
        have hcmp : 2 * j * (B - 1) + B ≤ B * (2 * j + 2) := by
          have := Nat.mul_le_mul_left (2 * j) (Nat.sub_le B 1); rw [Nat.mul_comm (2 * j) B] at this; rw [Nat.mul_add]; clear * - this; omega
        clear * - ha h1 h1' hcmp; omega
      calc B ^ (j + 1) * (B - 2 * (j + 1)) = B ^ j * (B * (B - 2 * (j + 1))) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ B ^ j * ((B - 2 * j) * (B - 1)) := Nat.mul_le_mul_left _ hstep
        _ ≤ (B - 1) ^ j * B * (B - 1) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ih'
        _ = (B - 1) ^ (j + 1) * B := by rw [Nat.pow_succ]; ac_rfl

private theorem bernoulli_chunk (B L q a : Nat) (hB : 2 ≤ B) (hL : 4 * L ≤ B) (ha : a ≤ q * L) : B ^ a ≤ 2 ^ q * (B - 1) ^ a := by
  have hbase : B ^ L ≤ 2 * (B - 1) ^ L := Nat.le_of_mul_le_mul_right (by
    rw [Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : B ≤ 2 * (B - 2 * L)))
      (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left 2 (bernoulli_sub_one B L (by omega)))) (by omega)
  have hpow : ∀ q' : Nat, B ^ (q' * L) ≤ 2 ^ q' * (B - 1) ^ (q' * L) := fun q' => by
    induction q' with | zero => simp only [Nat.zero_mul, Nat.pow_zero, Nat.one_mul, Nat.le_refl] | succ q' ih =>
      rw [Nat.succ_mul, Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_one]
      exact (show 2 ^ q' * (B - 1) ^ (q' * L) * (2 * (B - 1) ^ L) = 2 ^ q' * 2 * ((B - 1) ^ (q' * L) * (B - 1) ^ L) by ac_rfl) ▸ Nat.mul_le_mul ih hbase
  have hmul : B ^ a * (B - 1) ^ (q * L - a) ≤ (2 ^ q * (B - 1) ^ a) * (B - 1) ^ (q * L - a) := calc
    B ^ a * (B - 1) ^ (q * L - a) ≤ B ^ a * B ^ (q * L - a) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le B 1) _)
    _ = B ^ (q * L) := by rw [← Nat.pow_add, Nat.add_sub_cancel' ha]
    _ ≤ 2 ^ q * (B - 1) ^ (q * L) := hpow q
    _ = (2 ^ q * (B - 1) ^ a) * (B - 1) ^ (q * L - a) := by rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' ha]
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))

private theorem one_add_inv_pow_ge_two (R : Nat) (hR : 1 ≤ R) : 2 * R ^ R ≤ (R + 1) ^ R := by
  have hgen : ∀ j : Nat, R ^ j * (R + j) ≤ (R + 1) ^ j * R := fun j => by
    induction j with | zero => simp only [Nat.pow_zero, Nat.add_zero, Nat.one_mul, Nat.le_refl] | succ j ih =>
      have hstep : R * (R + (j + 1)) ≤ (R + j) * (R + 1) := by simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_comm j R]; omega
      calc R ^ (j + 1) * (R + (j + 1)) = R ^ j * (R * (R + (j + 1))) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ R ^ j * ((R + j) * (R + 1)) := Nat.mul_le_mul_left _ hstep
        _ ≤ (R + 1) ^ j * R * (R + 1) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ih
        _ = (R + 1) ^ (j + 1) * R := by rw [Nat.pow_succ]; ac_rfl
  have hR' := hgen R; rw [show R + R = 2 * R by omega, ← Nat.mul_assoc, Nat.mul_comm (R ^ R) 2] at hR'; exact Nat.le_of_mul_le_mul_right hR' hR

private theorem pow_two_mul_ge (R V d : Nat) (hR : 1 ≤ R) (hd : V * R ≤ d) : 2 ^ V * R ^ d ≤ (R + 1) ^ d := by
  have h1 : ∀ V' : Nat, 2 ^ V' * R ^ (V' * R) ≤ (R + 1) ^ (V' * R) := fun V' => by
    induction V' with | zero => simp only [Nat.zero_mul, Nat.pow_zero, Nat.one_mul, Nat.le_refl] | succ V' ih =>
      rw [Nat.succ_mul, Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_one]
      exact (show 2 ^ V' * R ^ (V' * R) * (2 * R ^ R) = 2 ^ V' * 2 * (R ^ (V' * R) * R ^ R) by ac_rfl) ▸ Nat.mul_le_mul ih (one_add_inv_pow_ge_two R hR)
  calc 2 ^ V * R ^ d = (2 ^ V * R ^ (V * R)) * R ^ (d - V * R) := by rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' hd]
    _ ≤ (R + 1) ^ (V * R) * (R + 1) ^ (d - V * R) := Nat.mul_le_mul (h1 V) (Nat.pow_le_pow_left (Nat.le_succ R) _)
    _ = (R + 1) ^ d := by rw [← Nat.pow_add, Nat.add_sub_cancel' hd]

private theorem natSum_ite_filter {α : Type} (l : List α) (p : α → Bool) (C : Nat) : natSum l (fun a => if p a then C else 0) = (l.filter p).length * C := by
  induction l with | nil => exact (Nat.zero_mul C).symm | cons a _ ih =>
    simp only [natSum_cons, List.filter_cons, ih]; cases p a <;> [simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; simp only [↓reduceIte, List.length_cons, Nat.succ_mul, Nat.add_comm]]

private theorem filter_length_le_add_of_imp {α : Type} (l : List α) (p p₁ p₂ : α → Bool) (himp : ∀ a ∈ l, p a = true → p₁ a = true ∨ p₂ a = true) :
    (l.filter p).length ≤ (l.filter p₁).length + (l.filter p₂).length := by
  induction l with | nil => rfl | cons a l ih =>
    have ih' := ih fun x hx => himp x (List.mem_cons_of_mem a hx)
    have hle : ∀ q : α → Bool, (l.filter q).length ≤ (if q a = true then a :: l.filter q else l.filter q).length := fun q => by
      cases q a <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.le_refl, List.length_cons]; exact Nat.le_succ _
    have h1 := hle p₁; have h2 := hle p₂; simp only [List.filter_cons]; cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, List.length_cons]; rcases himp a List.mem_cons_self hp with ha | ha <;> simp only [ha, ↓reduceIte, List.length_cons] <;> omega

private theorem maskedSum_upper_gen (m k c : Nat) (hck : c ≤ k) (ha_le : k - c ≤ 2 ^ m) (htail : k + rectThresh m ≤ 2 * c) :
    2 ^ (rectV m - rectQ m) * rectR m ^ k ≤ (rectR m + 1) ^ c * (rectR m - 1) ^ (k - c) := by
  let R := rectR m; let q := rectQ m; let V := rectV m; let L := 2 ^ (2 * (m / 4) + 6); let a := k - c; let d := 2 * c - k
  have hR_pos : 1 ≤ R := Nat.pow_pos Nat.zero_lt_two
  have hR2 : 2 ≤ R := Nat.le_trans (by decide : 2 ≤ 2 ^ 4) (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_left 4 _))
  have h4L : 4 * L ≤ R * R := Nat.le_of_eq (by dsimp only [R, rectR, L]; rw [← Nat.pow_add, show 4 * _ = 2 ^ 2 * _ from rfl, ← Nat.pow_add, show 2 + (2 * (m / 4) + 6) = m / 4 + 4 + (m / 4 + 4) by clear * -; omega])
  have hqL : 2 ^ m ≤ q * L := by dsimp only [q, rectQ, L]; rw [← Nat.pow_add]; exact Nat.pow_le_pow_right Nat.zero_lt_two (by clear * -; omega)
  have hbern := bernoulli_chunk (R * R) L q a (Nat.le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul hR2 hR2)) h4L (Nat.le_trans ha_le hqL)
  have hdiff : R * R - 1 = (R + 1) * (R - 1) := by
    obtain ⟨k₀, hRk⟩ : ∃ k₀, R = k₀ + 1 := ⟨R - 1, (Nat.sub_add_cancel hR_pos).symm⟩
    rw [hRk]; simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; clear * -; omega
  rw [hdiff, Nat.mul_pow] at hbern
  have hcomb := Nat.mul_le_mul hbern (pow_two_mul_ge R V d hR_pos (by change rectThresh m ≤ d; dsimp only [d]; clear * - htail; omega))
  have hV_q : V = q + (V - q) := (Nat.add_sub_cancel' (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))).symm
  rw [show R ^ a * R ^ a * (2 ^ V * R ^ d) = 2 ^ V * R ^ k by rw [← Nat.mul_pow, Nat.mul_left_comm, ← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add, show 2 * a + d = k by dsimp only [a, d]; clear * - hck htail; omega],
    Nat.mul_assoc (2 ^ q), Nat.mul_pow (R + 1) (R - 1) a,
    show (R + 1) ^ a * (R - 1) ^ a * (R + 1) ^ d = (R + 1) ^ c * (R - 1) ^ (k - c) by rw [Nat.mul_right_comm, ← Nat.pow_add, show a + d = c by dsimp only [a, d]; clear * - hck htail; omega],
    hV_q, Nat.pow_add, Nat.mul_assoc] at hcomb
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos Nat.zero_lt_two)

private theorem maskedSum_tail_bound (m : Nat) (mask : Word) (hlen : mask.length = 2 ^ m) :
    ((wordsOfLen (2 ^ m)).filter (fun T => decide (rectThresh m ≤ (maskedSum mask T).natAbs))).length * 2 ^ (rectV m - rectQ m) ≤ 2 * 2 ^ (2 ^ m) := by
  let k := mask.count true
  have hfilt := filter_length_le_add_of_imp (wordsOfLen (2 ^ m)) (fun T => decide (rectThresh m ≤ (maskedSum mask T).natAbs))
    (fun T => decide (k + rectThresh m ≤ 2 * maskedPos mask T)) (fun T => decide (2 * maskedPos mask T + rectThresh m ≤ k)) fun T hT hbad => by
      have hsum := (maskedPos_le_and_sum mask T (hlen ▸ (mem_wordsOfLen_iff _ _).mp hT)).2
      have hbd := decide_eq_true_eq.mp hbad; rw [decide_eq_true_eq, decide_eq_true_eq]
      rcases Nat.le_total k (2 * maskedPos mask T) with hcmp | hcmp
      · left; rw [show (maskedSum mask T).natAbs = 2 * maskedPos mask T - k by rw [show maskedSum mask T = ((2 * maskedPos mask T - k : Nat) : Int) by clear * - hsum hcmp; omega, Int.natAbs_natCast]] at hbd; clear * - hbd hcmp; omega
      · right; rw [show (maskedSum mask T).natAbs = k - 2 * maskedPos mask T by rw [show maskedSum mask T = -((k - 2 * maskedPos mask T : Nat) : Int) by clear * - hsum hcmp; omega, Int.natAbs_neg, Int.natAbs_natCast]] at hbd; clear * - hbd hcmp; omega
  let R := rectR m; have hR_pos : 1 ≤ R := Nat.pow_pos Nat.zero_lt_two; have hk_le : k ≤ 2 ^ m := hlen ▸ List.count_le_length
  have htail_one : ∀ (w₀ w₁ : Nat) (_ : w₀ + w₁ = 2 * R) (hp : Word → Bool),
      (∀ T ∈ wordsOfLen (2 ^ m), hp T = true → 2 ^ (rectV m - rectQ m) * R ^ k ≤ w₀ ^ (maskedPos mask T) * w₁ ^ (k - maskedPos mask T)) →
      natSum (wordsOfLen (2 ^ m)) (fun T => w₀ ^ (maskedPos mask T) * w₁ ^ (k - maskedPos mask T)) = 2 ^ (2 ^ m - k) * (w₀ + w₁) ^ k →
      ((wordsOfLen (2 ^ m)).filter hp).length * 2 ^ (rectV m - rectQ m) ≤ 2 ^ (2 ^ m) := fun w₀ w₁ hsumw hp hmono hwsum => by
    have h1 := Nat.le_trans (le_of_eq (natSum_ite_filter _ hp _).symm) (natSum_le_natSum fun T hT => by
      by_cases hpT : hp T = true <;> [ (simp only [hpT, ↓reduceIte]; exact hmono T hT hpT); simp only [Bool.eq_false_iff.mpr hpT, Bool.false_eq_true, ↓reduceIte, Nat.zero_le] ])
    rw [hwsum, hsumw, Nat.mul_pow, ← Nat.mul_assoc (2 ^ (2 ^ m - k)), ← Nat.pow_add, Nat.sub_add_cancel hk_le, ← Nat.mul_assoc] at h1
    exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos hR_pos)
  have h2R : (R + 1) + (R - 1) = 2 * R := by clear * - hR_pos; omega
  have hup := htail_one (R + 1) (R - 1) h2R (fun T => decide (k + rectThresh m ≤ 2 * maskedPos mask T))
    (fun T hT hpT => maskedSum_upper_gen m k (maskedPos mask T) ((maskedPos_le_and_sum mask T (hlen ▸ (mem_wordsOfLen_iff _ _).mp hT)).1) (Nat.le_trans (Nat.sub_le _ _) hk_le) (decide_eq_true_eq.mp hpT))
    (hlen ▸ natSum_maskedPos_weight (R + 1) (R - 1) mask)
  have hlo := htail_one (R - 1) (R + 1) (Nat.add_comm (R - 1) (R + 1) ▸ h2R) (fun T => decide (2 * maskedPos mask T + rectThresh m ≤ k))
    (fun T hT hpT => by
      have hck := (maskedPos_le_and_sum mask T (hlen ▸ (mem_wordsOfLen_iff _ _).mp hT)).1; have hdt := decide_eq_true_eq.mp hpT
      have hu := maskedSum_upper_gen m k (k - maskedPos mask T) (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) hk_le) (by clear * - hck hdt; omega)
      rw [Nat.sub_sub_self hck] at hu; rwa [Nat.mul_comm ((R + 1) ^ (k - maskedPos mask T)) ((R - 1) ^ maskedPos mask T)] at hu)
    (hlen ▸ natSum_maskedPos_weight (R - 1) (R + 1) mask)
  calc ((wordsOfLen (2 ^ m)).filter _).length * 2 ^ (rectV m - rectQ m) ≤ _ := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hfilt
    _ ≤ 2 ^ (2 ^ m) + 2 ^ (2 ^ m) := Nat.add_le_add hup hlo
    _ = 2 * 2 ^ (2 ^ m) := (Nat.two_mul _).symm

private theorem natSum_add_one_of_mem {α : Type} (xs : List α) (f g : α → Nat) (a₀ : α)
    (ha₀ : a₀ ∈ xs) (hle : ∀ a ∈ xs, f a ≤ g a) (hinc : f a₀ + 1 ≤ g a₀) : natSum xs f + 1 ≤ natSum xs g := by
  induction xs with | nil => cases ha₀ | cons a _ ih =>
    simp only [natSum_cons]; rcases List.mem_cons.mp ha₀ with rfl | hmem
    · have := natSum_le_natSum fun b hb => hle b (List.mem_cons_of_mem a₀ hb); omega
    · have := hle a List.mem_cons_self; have := ih hmem (fun b hb => hle b (List.mem_cons_of_mem a hb)); omega

private theorem filter_length_le_natSum_of_exists {α β : Type} (xs : List α) (q : α → β → Bool) (l : List β) (p : β → Bool)
    (hcov : ∀ b ∈ l, p b = true → ∃ a ∈ xs, q a b = true) : (l.filter p).length ≤ natSum xs (fun a => (l.filter (q a)).length) := by
  induction l with | nil => simp only [List.filter_nil, List.length_nil, natSum_const, Nat.mul_zero, Nat.le_refl] | cons b l ih =>
    have ih' := ih fun x hx => hcov x (List.mem_cons_of_mem b hx); simp only [List.filter_cons]
    have hstep : ∀ a ∈ xs, (l.filter (q a)).length ≤ (if q a b = true then b :: l.filter (q a) else l.filter (q a)).length := fun a _ => by
      cases q a b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.le_refl, List.length_cons]; omega
    cases hp : p b
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_trans ih' (natSum_le_natSum hstep)
    · simp only [↓reduceIte, List.length_cons]; obtain ⟨a₀, ha₀, hqa₀⟩ := hcov b List.mem_cons_self hp
      exact Nat.le_trans (Nat.add_le_add_right ih' 1) (natSum_add_one_of_mem xs _ _ a₀ ha₀ hstep (by simp only [hqa₀, ↓reduceIte, List.length_cons]; omega))

private theorem filter_all_eq_false_mem {α : Type} (l : List α) (f : α → Bool) : l.all f = false → ∃ a ∈ l, f a = false := by
  induction l with | nil => intro h; cases h | cons a _ ih =>
    simp only [List.all_cons, Bool.and_eq_false_iff]; rintro (ha | hl)
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨x, hx, hfx⟩ := ih hl; exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

/-- **Large Density of `highDiscrepancyProp` (`[propext, Quot.sound]`):**
At least half (`invDenom = 2`) of all `2^(2^m)` truth tables satisfy
`highDiscrepancyProp` for every `m`. -/
theorem highDiscrepancyProp_largeDensity : LargeDensity highDiscrepancyProp (fun _ => 2) := by
  intro m; let m₁ := m / 2; let m₂ := m - m₁; let failList := (allTruthTables m).filter (fun T => !(highDiscrepancyProp m T))
  have hcov : ∀ T ∈ allTruthTables m, (!highDiscrepancyProp m T) = true → ∃ maskA ∈ allTruthTables m₁, ∃ maskB ∈ allTruthTables m₂,
      decide (rectThresh m ≤ (rectCorr m₁ m₂ T (evalTable m₁ maskA) (evalTable m₂ maskB)).natAbs) = true := fun T _ hfail => by
    have hf : highDiscrepancyProp m T = false := by cases h : highDiscrepancyProp m T <;> [rfl; (rw [h] at hfail; cases hfail)]
    unfold highDiscrepancyProp at hf; obtain ⟨maskA, hA, hf1⟩ := filter_all_eq_false_mem (allTruthTables m₁) _ hf
    obtain ⟨maskB, hB, hf2⟩ := filter_all_eq_false_mem (allTruthTables m₂) _ hf1
    exact ⟨maskA, hA, maskB, hB, decide_eq_true (Nat.le_of_not_lt (decide_eq_false_iff_not.mp hf2))⟩
  have hbound1 := Nat.le_trans (filter_length_le_natSum_of_exists (allTruthTables m₁)
    (fun maskA T => (allTruthTables m₂).any (fun maskB => decide (rectThresh m ≤ (rectCorr m₁ m₂ T (evalTable m₁ maskA) (evalTable m₂ maskB)).natAbs)))
    (allTruthTables m) (fun T => !(highDiscrepancyProp m T)) fun T hT hf =>
      let ⟨maskA, hA, maskB, hB, hbad⟩ := hcov T hT hf; ⟨maskA, hA, List.any_eq_true.mpr ⟨maskB, hB, hbad⟩⟩)
    (natSum_le_natSum fun maskA _ => filter_length_le_natSum_of_exists (allTruthTables m₂)
      (fun maskB T => decide (rectThresh m ≤ (rectCorr m₁ m₂ T (evalTable m₁ maskA) (evalTable m₂ maskB)).natAbs))
      (allTruthTables m) _ (fun T _ h => List.any_eq_true.mp h))
  have hm12 : m₁ + m₂ = m := Nat.add_sub_cancel' (Nat.div_le_self m 2)
  have hpair : ∀ maskA maskB, ((allTruthTables m).filter (fun T =>
      decide (rectThresh m ≤ (rectCorr m₁ m₂ T (evalTable m₁ maskA) (evalTable m₂ maskB)).natAbs))).length * 2 ^ (rectV m - rectQ m) ≤ 2 * 2 ^ (2 ^ m) := fun maskA maskB => by
    let mask := rectMask m₁ m₂ (evalTable m₁ maskA) (evalTable m₂ maskB)
    rw [show (allTruthTables m).filter (fun T => decide (rectThresh m ≤ (rectCorr m₁ m₂ T (evalTable m₁ maskA) (evalTable m₂ maskB)).natAbs)) =
        (wordsOfLen (2 ^ m)).filter (fun T => decide (rectThresh m ≤ (maskedSum mask T).natAbs)) from
      List.filter_congr fun T hT => by rw [rectCorr_eq_maskedSum m₁ m₂ T (hm12.symm ▸ (mem_wordsOfLen_iff _ _).mp hT)]]
    exact maskedSum_tail_bound m mask (by rw [rectMask_length, hm12])
  have hmul_sum : failList.length * 2 ^ (rectV m - rectQ m) ≤ 2 ^ (2 ^ m₁) * 2 ^ (2 ^ m₂) * (2 * 2 ^ (2 ^ m)) := calc
    failList.length * 2 ^ (rectV m - rectQ m) ≤ _ := Nat.mul_le_mul_right _ hbound1
    _ = natSum (allTruthTables m₁) (fun maskA => natSum (allTruthTables m₂) (fun maskB => ((allTruthTables m).filter _).length * 2 ^ (rectV m - rectQ m))) := by
        rw [Nat.mul_comm _ (2 ^ (rectV m - rectQ m)), natSum_mul_left]; exact natSum_congr fun _ _ => by rw [natSum_mul_left]; exact natSum_congr fun _ _ => Nat.mul_comm _ _
    _ ≤ natSum (allTruthTables m₁) (fun _ => natSum (allTruthTables m₂) (fun _ => 2 * 2 ^ (2 ^ m))) := natSum_le_natSum fun _ _ => natSum_le_natSum fun _ _ => hpair _ _
    _ = 2 ^ (2 ^ m₁) * 2 ^ (2 ^ m₂) * (2 * 2 ^ (2 ^ m)) := by simp only [natSum_const, allTruthTables_length]; ac_rfl
  rw [show rectV m - rectQ m = 2 ^ m₁ + 2 ^ m₂ + 3 by dsimp only [rectV, m₁, m₂]; rw [Nat.add_assoc (rectQ m), Nat.add_assoc (rectQ m), Nat.add_sub_cancel_left],
    Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc] at hmul_sum
  have h8 : failList.length * 2 ^ 3 ≤ 2 * 2 ^ (2 ^ m) := by
    rw [Nat.mul_comm failList.length _, Nat.mul_assoc] at hmul_sum; exact Nat.le_of_mul_le_mul_left hmul_sum (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (Nat.pow_pos Nat.zero_lt_two))
  have hsplit : uniformHits highDiscrepancyProp m + failList.length = 2 ^ (2 ^ m) := by
    unfold uniformHits failList; clear * -; rw [← allTruthTables_length m]
    induction allTruthTables m with | nil => rfl | cons T _ ih =>
      simp only [List.filter_cons, List.length_cons]; cases highDiscrepancyProp m T <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> (clear * - ih; omega)
  dsimp only; clear * - h8 hsplit; omega

/-- Truth table of `IP_2` on `2 * n` variables. -/
def ip2Table (n : Nat) : Word := (wordsOfLen (2 * n)).map ip2Word
/-- `ip2Table n` has exact bit-length `2 ^ (2 * n)`. -/
theorem ip2Table_length (n : Nat) : (ip2Table n).length = 2 ^ (2 * n) := by simp only [ip2Table, List.length_map, wordsOfLen_length]

/-- **`IP_2` Passes `highDiscrepancyProp` at Every `n` (`[propext, Quot.sound]`):**
By `lindsey_lemma_ip2_bool`, every rectangle on `2 * n` variables has correlation `≤ 2^(3n/2) < rectThresh (2*n)`. -/
theorem ip2_satisfies_highDiscrepancyProp (n : Nat) : highDiscrepancyProp (2 * n) (ip2Table n) = true := by
  have hn2 : (2 * n) / 2 = n := Nat.mul_div_right n Nat.zero_lt_two
  have hm2 : 2 * n - n = n := (Nat.two_mul n).symm ▸ Nat.add_sub_cancel n n
  rw [highDiscrepancyProp_iff_forall]; intro A B; rw [hn2, hm2]
  have hcorr : rectCorr n n (ip2Table n) A B = intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => if A x && B y then hadamardEntry x y else 0)) := by
    refine intSum_congr fun x hx => intSum_congr fun y hy => ?_
    have hxl := (mem_wordsOfLen_iff n x).mp hx; have hyl := (mem_wordsOfLen_iff n y).mp hy
    rw [show evalTable (n + n) (ip2Table n) (x ++ y) = ip2 x y from by
      rw [show ip2Table n = (wordsOfLen (n + n)).map ip2Word by rw [← Nat.two_mul]; rfl,
        evalTable_map_of_mem ip2Word ((mem_wordsOfLen_iff (n + n) (x ++ y)).mpr (by rw [List.length_append, hxl, hyl])), ip2Word_append_eq hxl hyl]]; rfl
  have hlind := hcorr ▸ lindsey_lemma_ip2_bool n A B
  have hR : rectR (2 * n) = 2 ^ (n / 2 + 4) := by dsimp only [rectR]; rw [show 2 * n / 4 = n / 2 by omega]
  have hV : 2 ^ (n + 1) ≤ rectV (2 * n) := by dsimp only [rectV]; rw [hn2, hm2, Nat.pow_succ]; omega
  have hT : 2 ^ (n + n / 2 + 5) ≤ rectThresh (2 * n) := by
    dsimp only [rectThresh]; rw [show n + n / 2 + 5 = (n + 1) + (n / 2 + 4) by omega, Nat.pow_add, ← hR]; exact Nat.mul_le_mul_right _ hV
  exact int_natAbs_lt_of_sq_lt (Int.lt_of_le_of_lt hlind (Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le
    (two_pow_lt_two_pow (by omega : 3 * n < (n + n / 2 + 5) + (n + n / 2 + 5))) ((Nat.pow_add _ _ _).symm ▸ Nat.mul_le_mul hT hT))))

/-- **Depth-3 `TC^0` Breaks Discrepancy (`highDiscrepancyProp_fails_at_depth3_TC0`, `[propext, Quot.sound]`):**
`ip2TC0Depth3Circuit (2 * n)` is a well-formed depth-`≤ 3` linear-size unit-weight `TC^0` circuit
computing `ip2Table n`, yet `highDiscrepancyProp (2 * n) (ip2Table n) = true`. -/
theorem highDiscrepancyProp_fails_at_depth3_TC0 (n : Nat) :
    (ip2TC0Depth3Circuit (2 * n)).WellFormed ∧ (ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
    (ip2TC0Depth3Circuit (2 * n)).gates.length ≤ 4 * n + 2 ∧ (ip2TC0Depth3Circuit (2 * n)).maxAbsWeight ≤ 1 ∧
    (∀ z ∈ wordsOfLen (2 * n), (ip2TC0Depth3Circuit (2 * n)).eval z = evalTable (2 * n) (ip2Table n) z) ∧
    highDiscrepancyProp (2 * n) (ip2Table n) = true :=
  let h3 := ip2_in_TC0_depth3 (2 * n)
  ⟨h3.1, h3.2.2.1, (Nat.mul_assoc 2 2 n).symm ▸ h3.2.2.2.1, h3.2.2.2.2.1,
    fun z hz => Eq.trans (h3.2.2.2.2.2 z ((mem_wordsOfLen_iff _ _).mp hz)) (evalTable_map_of_mem ip2Word hz).symm,
    ip2_satisfies_highDiscrepancyProp n⟩

/-- **Usefulness of `highDiscrepancyProp` Against `MAJ ∘ LTF`:**
Every truth table `T` accepted by `highDiscrepancyProp` on `2 * n` bits cannot
be computed by any depth-2 `MAJ ∘ LTF` circuit of `s` gates and weight `≤ W`
unless `2^(2n) ≤ (1 + s * (4*W + 3)) * rectThresh (2*n)`. -/
theorem highDiscrepancyProp_useful_against_depth2_tc0 (n W : Nat) (T : Word)
    (_hT : T.length = 2 ^ (2 * n)) (hP : highDiscrepancyProp (2 * n) T = true)
    (C : Depth2MAJLTFCircuit (2 * n)) (hW : ∀ g ∈ C.gates, g.weightSum ≤ W)
    (hcomp : ∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, C.eval (x ++ y) = evalTable (2 * n) T (x ++ y)) :
    2 ^ (2 * n) ≤ (1 + C.gates.length * (4 * W + 3)) * rectThresh (2 * n) := by
  have hrect := highDiscrepancyProp_iff_forall.mp hP
  have hn2 : (2 * n) / 2 = n := Nat.mul_div_right n Nat.zero_lt_two
  rw [hn2, show 2 * n - n = n from (Nat.two_mul n).symm ▸ Nat.add_sub_cancel n n] at hrect
  let tSigned : Word → Word → Int := fun x y => if evalTable (2 * n) T (x ++ y) then -1 else 1
  have hall : rectCorr n n T (fun _ => true) (fun _ => true) = intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => tSigned x y)) :=
    intSum_congr fun _ _ => intSum_congr fun _ _ => by dsimp only [tSigned]; simp only [Bool.true_and, ↓reduceIte, ← Nat.two_mul]
  have hltf_corr : ∀ g ∈ C.gates, (intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => ltfSigned n g x y * tSigned x y))).natAbs ≤ (4 * W + 3) * rectThresh (2 * n) := fun g hg => by
    let sA : Nat → Word → Bool := fun k w => decide (ltfPrefixSum n g w = (k : Int) - (g.weightSum : Int))
    let sB : Nat → Word → Bool := fun k w => decide (g.threshold ≤ ((k : Int) - (g.weightSum : Int)) + ltfSuffixSum n g w)
    have hpt : ∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n,
        ltfSigned n g x y * tSigned x y = tSigned x y - 2 * intSum (List.range (2 * g.weightSum + 1)) (fun k => if sA k x && sB k y then tSigned x y else 0) := fun x hx y hy => by
      rw [ltf_signed_eq_one_sub_two_slices n g hx hy, Int.sub_mul, Int.one_mul, Int.mul_assoc, intSum_mul_right]
      exact congrArg (fun z => tSigned x y - 2 * z) (intSum_congr fun k _ => by split_ifs <;> simp only [Int.one_mul, Int.zero_mul])
    have hsplit : intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => ltfSigned n g x y * tSigned x y)) =
        rectCorr n n T (fun _ => true) (fun _ => true) - 2 * intSum (List.range (2 * g.weightSum + 1)) (fun k => rectCorr n n T (sA k) (sB k)) := by
      rw [intSum_congr fun x hx => intSum_congr fun y hy => hpt x hx y hy, intSum_congr fun x _ => by rw [intSum_sub, ← intSum_mul_left], intSum_sub, ← intSum_mul_left, hall]
      congr 2; rw [intSum_congr fun x _ => intSum_comm (wordsOfLen n) (List.range (2 * g.weightSum + 1)) _, intSum_comm]
      exact intSum_congr fun _ _ => intSum_congr fun _ _ => intSum_congr fun _ _ => by dsimp only [tSigned]; rw [← Nat.two_mul]
    have hbsum : (intSum (List.range (2 * g.weightSum + 1)) (fun k => rectCorr n n T (sA k) (sB k))).natAbs ≤ (2 * g.weightSum + 1) * rectThresh (2 * n) :=
      Nat.le_trans (int_natAbs_sum_le _ _) <| Nat.le_trans (natSum_le_natSum fun k _ => Nat.le_of_lt (hrect (sA k) (sB k))) (by rw [natSum_const, List.length_range])
    rw [hsplit]
    calc (rectCorr n n T _ _ - 2 * intSum _ _).natAbs ≤ (rectCorr n n T _ _).natAbs + (2 * intSum _ _).natAbs := int_natAbs_sub_le _ _
      _ ≤ rectThresh (2 * n) + 2 * ((2 * g.weightSum + 1) * rectThresh (2 * n)) := Nat.add_le_add (Nat.le_of_lt (hrect (fun _ => true) (fun _ => true))) (by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left 2 hbsum)
      _ = (4 * g.weightSum + 3) * rectThresh (2 * n) := by rw [show 4 * g.weightSum + 3 = 1 + 2 * (2 * g.weightSum + 1) by clear * -; omega, Nat.add_mul 1, Nat.one_mul, Nat.mul_assoc]
      _ ≤ (4 * W + 3) * rectThresh (2 * n) := Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (hW g hg)) 3)
  have hmaj := maj_corr_sum_ge_general n C (fun x y => evalTable (2 * n) T (x ++ y)) hcomp
  have htotal_le : (if C.gates.length % 2 = 0 then intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => tSigned x y)) else 0) ≤
      ((rectCorr n n T (fun _ => true) (fun _ => true)).natAbs : Int) := by rw [← hall]; split_ifs <;> [exact (int_neg_natAbs_le _).2; exact Int.natCast_nonneg _]
  have hsum_le : intSum C.gates (fun g => intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => ltfSigned n g x y * tSigned x y))) ≤
      ((natSum C.gates (fun g => (intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => ltfSigned n g x y * tSigned x y))).natAbs) : Nat) : Int) :=
    Int.le_trans (int_neg_natAbs_le _).2 (Int.ofNat_le.mpr (int_natAbs_sum_le C.gates _))
  have h2n_le : 2 ^ (2 * n) ≤ (rectCorr n n T (fun _ => true) (fun _ => true)).natAbs +
      natSum C.gates (fun g => (intSum (wordsOfLen n) (fun x => intSum (wordsOfLen n) (fun y => ltfSigned n g x y * tSigned x y))).natAbs) := by
    rw [← Int.ofNat_le, Int.natCast_add]
    have hcomb : ∀ {a b c d e : Int}, a - b ≤ c → b ≤ d → c ≤ e → a ≤ d + e := fun h1 h2 h3 => by omega
    exact hcomb hmaj htotal_le hsum_le
  calc 2 ^ (2 * n) ≤ (rectCorr n n T (fun _ => true) (fun _ => true)).natAbs + natSum C.gates _ := h2n_le
    _ ≤ rectThresh (2 * n) + C.gates.length * ((4 * W + 3) * rectThresh (2 * n)) :=
        Nat.add_le_add (Nat.le_of_lt (hrect (fun _ => true) (fun _ => true))) (Nat.le_trans (natSum_le_natSum hltf_corr) (le_of_eq (natSum_const C.gates _)))
    _ = (1 + C.gates.length * (4 * W + 3)) * rectThresh (2 * n) := by rw [Nat.add_mul 1, Nat.one_mul, Nat.mul_assoc]

private theorem unary_length (n : Nat) : (OracleCircuit.unary n).length = n + 1 := by
  simp only [OracleCircuit.unary, List.length_append, List.length_replicate, List.length_singleton]
private theorem encodeGate_length_le_encodeGates (g : OracleCircuit.Gate) (gs : List OracleCircuit.Gate) (h : g ∈ gs) :
    (OracleCircuit.encodeGate g).length ≤ (OracleCircuit.encodeGates gs).length := by
  induction gs with | nil => cases h | cons g' gs ih =>
    simp only [OracleCircuit.encodeGates, List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | hmem <;> [exact Nat.le_add_right _ _; exact Nat.le_trans (ih hmem) (Nat.le_add_left _ _)]
private theorem evalGates_eq_of_lt {A : Word → Bool} {a₁ a₂ : List Bool} {k : Nat}
    (ha : ∀ i < k, OracleCircuit.lookup a₁ i = OracleCircuit.lookup a₂ i)
    (gs : List OracleCircuit.Gate) (vals : List Bool) (hgs : ∀ i, OracleCircuit.Gate.input i ∈ gs → i < k) :
    OracleCircuit.evalGates A a₁ gs vals = OracleCircuit.evalGates A a₂ gs vals := by
  induction gs generalizing vals with | nil => rfl | cons g gs ih =>
    have hg : g.eval A a₁ vals = g.eval A a₂ vals := by cases g with | falsum | verum | neg _ | conj _ _ | oracle _ => rfl | input i => exact ha i (hgs i List.mem_cons_self)
    rw [OracleCircuit.evalGates, OracleCircuit.evalGates, hg]; exact ih _ fun i hi => hgs i (List.mem_cons_of_mem g hi)
private theorem rectThresh_double_lt (m : Nat) (hm : 36 ≤ m) : 2 * rectThresh m < 2 ^ m := by
  have h1 : rectV m ≤ 5 * 2 ^ (m / 2) := by
    have hq : rectQ m ≤ 2 ^ (m / 2) := by dsimp only [rectQ]; exact Nat.pow_le_pow_right Nat.zero_lt_two (by clear * -; omega)
    have h2 : 2 ^ (m - m / 2) ≤ 2 * 2 ^ (m / 2) := by rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right Nat.zero_lt_two (by clear * -; omega)
    have h3 : 3 ≤ 2 ^ (m / 2) := Nat.le_trans (show 3 ≤ 2 ^ 2 from Nat.le_succ 3) (Nat.pow_le_pow_right Nat.zero_lt_two (by clear * - hm; omega))
    dsimp only [rectV]; clear * - hq h2 h3; omega
  have hV : rectV m ≤ 2 ^ (m / 2 + 3) := Nat.le_trans h1 (by rw [Nat.pow_add, Nat.mul_comm (2 ^ (m / 2)) (2 ^ 3)]; exact Nat.mul_le_mul_right _ (by decide : 5 ≤ 2 ^ 3))
  have hm_lt : 2 * rectThresh m ≤ 2 ^ (m / 2 + m / 4 + 8) := calc
    2 * (rectV m * rectR m) ≤ 2 * (2 ^ (m / 2 + 3) * 2 ^ (m / 4 + 4)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hV (Nat.le_refl _))
    _ = 2 ^ (m / 2 + m / 4 + 8) := by rw [← Nat.pow_add, show 2 * _ = 2 ^ 1 * _ from rfl, ← Nat.pow_add]; congr 1; clear * -; omega
  exact Nat.lt_of_le_of_lt hm_lt (two_pow_lt_two_pow (by clear * - hm; omega))

/-- **Usefulness Against `OracleCircuit` Bit-Size (`[propext, Quot.sound]`):**
`highDiscrepancyProp` rejects all well-formed circuits of encoded bit-size
`≤ m + m / 4`. -/
theorem highDiscrepancyProp_usefulAgainstBitSize : UsefulAgainstBitSize highDiscrepancyProp (fun m => m + m / 4) := by
  refine ⟨36, fun m hm C _ hvc henc => ?_⟩; dsimp only at henc
  have henc_gates : (OracleCircuit.encodeGates C.gates).length ≤ m / 4 := by
    have hl : (OracleCircuit.encode C).length = (OracleCircuit.unary C.varCount).length + (OracleCircuit.unary C.gates.length).length + (OracleCircuit.unary C.output).length + (OracleCircuit.encodeGates C.gates).length := by
      simp only [OracleCircuit.encode, List.length_append, Nat.add_assoc]
    rw [hl, hvc, unary_length, unary_length, unary_length] at henc; clear * - henc; omega
  have hinputs : ∀ i, OracleCircuit.Gate.input i ∈ C.gates → i < m / 2 := fun i hi => by
    have hg := encodeGate_length_le_encodeGates (.input i) C.gates hi
    have hgi : (OracleCircuit.encodeGate (.input i)).length = 3 + (i + 1) := by simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil, unary_length]
    clear * - hg hgi henc_gates hm; omega
  let m₁ := m / 2; let m₂ := m - m₁; let zeros := List.replicate m₂ false
  have hindep : ∀ x y : Word, x.length = m₁ → y.length = m₂ → evalTable m (circuitTable m C) (x ++ y) = evalPure C (x ++ zeros) := fun x y hx hy => by
    rw [show circuitTable m C = (wordsOfLen m).map (evalPure C) from rfl, evalTable_map_of_mem (evalPure C) ((mem_wordsOfLen_iff m (x ++ y)).mpr (by rw [List.length_append, hx, hy]; omega))]
    unfold evalPure OracleCircuit.evaluate; congr 1
    exact evalGates_eq_of_lt (fun i hi => by simp only [OracleCircuit.lookup, List.getElem?_append_left (by rw [hx]; exact hi)]) C.gates [] hinputs
  let A₀ : Word → Bool := fun x => !(evalPure C (x ++ zeros)); let A₁ : Word → Bool := fun x => evalPure C (x ++ zeros); let B_all : Word → Bool := fun _ => true
  have hdiff : rectCorr m₁ m₂ (circuitTable m C) A₀ B_all - rectCorr m₁ m₂ (circuitTable m C) A₁ B_all = ((2 ^ m : Nat) : Int) := by
    have hm12 : m₁ + m₂ = m := Nat.add_sub_cancel' (Nat.div_le_self m 2)
    unfold rectCorr; rw [← intSum_sub]
    have hpt : ∀ x ∈ wordsOfLen m₁, intSum (wordsOfLen m₂) (fun y => if A₀ x && B_all y then (if evalTable (m₁ + m₂) (circuitTable m C) (x ++ y) then -1 else 1) else 0) -
        intSum (wordsOfLen m₂) (fun y => if A₁ x && B_all y then (if evalTable (m₁ + m₂) (circuitTable m C) (x ++ y) then -1 else 1) else 0) = ((2 ^ m₂ : Nat) : Int) := fun x hx => by
      have hbool_id : ∀ b : Bool,
          (if (!b && true) = true then (if b = true then (-1 : Int) else 1) else 0) -
          (if (b && true) = true then (if b = true then (-1 : Int) else 1) else 0) = 1 := fun b => by cases b <;> rfl
      rw [← intSum_sub, show intSum (wordsOfLen m₂) _ = intSum (wordsOfLen m₂) (fun _ => (1 : Int)) from intSum_congr fun y hy => by
        rw [hm12, hindep x y ((mem_wordsOfLen_iff m₁ x).mp hx) ((mem_wordsOfLen_iff m₂ y).mp hy)]
        dsimp only [A₀, A₁, B_all]; exact hbool_id _, intSum_const, wordsOfLen_length, Int.mul_one]
    rw [intSum_congr (l := wordsOfLen m₁) hpt, intSum_const, wordsOfLen_length, ← Int.natCast_mul, ← Nat.pow_add, hm12]
  exact Decidable.byContradiction fun hne => by
    have htrue : highDiscrepancyProp m (circuitTable m C) = true := by cases h : highDiscrepancyProp m (circuitTable m C) <;> [exact absurd h hne; rfl]
    have hrect := highDiscrepancyProp_iff_forall.mp htrue
    have hbd := int_natAbs_sub_le (rectCorr m₁ m₂ (circuitTable m C) A₀ B_all) (rectCorr m₁ m₂ (circuitTable m C) A₁ B_all); rw [hdiff] at hbd
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans hbd (Nat.le_trans (Nat.add_le_add (Nat.le_of_lt (hrect A₀ B_all)) (Nat.le_of_lt (hrect A₁ B_all))) (Nat.le_of_eq (Nat.two_mul _).symm))) (rectThresh_double_lt m hm))

/-- Constant-depth bounded-weight `TC^0` PRF ensemble (mirroring `AC0PRFEnsemble`). -/
structure TC0PRFEnsemble (d A k : Nat) where
  seedCount : Nat → Nat
  seedCount_pos : ∀ n : Nat, 0 < seedCount n
  fn : ∀ n : Nat, Fin (seedCount n) → TC0Circuit
  wellFormed : ∀ (n : Nat) (s : Fin (seedCount n)), (fn n s).WellFormed
  varCount_eq : ∀ (n : Nat) (s : Fin (seedCount n)), (fn n s).varCount = n
  depth_le : ∀ (n : Nat) (s : Fin (seedCount n)), (fn n s).depth ≤ d
  size_le : ∀ (n : Nat) (s : Fin (seedCount n)), (fn n s).gates.length ≤ A * (n + 2) ^ k
  maxAbsWeight_le : ∀ (n : Nat) (s : Fin (seedCount n)), (fn n s).maxAbsWeight ≤ A * (n + 2) ^ k

/-- **Constructive Razborov–Rudich Barrier for Discrepancy (`[propext, Quot.sound]`):**
`highDiscrepancyProp` is `LargeDensity` (`invDenom = 2`), useful against
`m + m / 4` circuits and depth-2 `MAJ ∘ LTF`, broken at depth-3 `TC^0`
(`ip2TC0Depth3Circuit`), and distinguishes any `PRFEnsemble` with zero false
positives, barring any PRF-secure `IsEasy` class, contrasted with the anti-large
diagonal witness `firstHardTable_useful_yet_anti_large`. -/
theorem discrepancy_razborov_rudich_barrier (S : Nat → Nat)
    (hS : ∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) :
    LargeDensity highDiscrepancyProp (fun _ => 2) ∧ UsefulAgainstBitSize highDiscrepancyProp (fun m => m + m / 4) ∧
    (∀ n W T (C : Depth2MAJLTFCircuit (2 * n)), T.length = 2 ^ (2 * n) → highDiscrepancyProp (2 * n) T = true →
      (∀ g ∈ C.gates, g.weightSum ≤ W) → (∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, C.eval (x ++ y) = evalTable (2 * n) T (x ++ y)) →
      2 ^ (2 * n) ≤ (1 + C.gates.length * (4 * W + 3)) * rectThresh (2 * n)) ∧
    (∀ n, (ip2TC0Depth3Circuit (2 * n)).WellFormed ∧ (ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
      (ip2TC0Depth3Circuit (2 * n)).gates.length ≤ 4 * n + 2 ∧ (ip2TC0Depth3Circuit (2 * n)).maxAbsWeight ≤ 1 ∧
      highDiscrepancyProp (2 * n) (ip2Table n) = true) ∧
    (∀ (F : PRFEnsemble (fun m => m + m / 4)), ∃ n₀ : Nat, ∀ n ≥ n₀, DistinguishesPRFWithInvAdvantage F highDiscrepancyProp (fun _ => 2) n) ∧
    (∀ (F : PRFEnsemble S) (IsEasy : TruthTableProperty → Prop),
      (∀ D, IsEasy D → ¬ ∃ n₀, ∀ n ≥ n₀, DistinguishesPRFWithInvAdvantage F D (fun _ => 2) n) →
      UsefulAgainstBitSize highDiscrepancyProp S → ¬ IsEasy highDiscrepancyProp) ∧
    (UsefulAgainstBitSize (isFirstHardProp S) S ∧ (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1) ∧
      ∀ invDenom : Nat → Nat, (∃ n, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) → ¬ LargeDensity (isFirstHardProp S) invDenom) :=
  ⟨highDiscrepancyProp_largeDensity, highDiscrepancyProp_usefulAgainstBitSize,
    fun n W T C hT hP => highDiscrepancyProp_useful_against_depth2_tc0 n W T hT hP C,
    fun n => let h := highDiscrepancyProp_fails_at_depth3_TC0 n; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩,
    fun F => let ⟨n₀, hn₀⟩ := useful_and_large_distinguishes_prf_with_zero_false_positives F highDiscrepancyProp_usefulAgainstBitSize highDiscrepancyProp_largeDensity; ⟨n₀, fun n hn => (hn₀ n hn).2.2⟩,
    fun F IsEasy hSec hUse hEasy => razborov_rudich_barrier F IsEasy hSec highDiscrepancyProp ⟨hEasy, highDiscrepancyProp_largeDensity, hUse⟩,
    firstHardTable_useful_yet_anti_large S hS⟩

/-- **Natural-Proofs Synthesis for Discrepancy:**
Wires `discrepancy_razborov_rudich_barrier` directly into
`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` and
`compileTableauWord_non_extensional`. -/
theorem discrepancy_naturalizes_against_prf (S : Nat → Nat)
    (hS : ∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) :
    LargeDensity highDiscrepancyProp (fun _ => 2) ∧ UsefulAgainstBitSize highDiscrepancyProp (fun m => m + m / 4) ∧
    (∀ n W T (C : Depth2MAJLTFCircuit (2 * n)), T.length = 2 ^ (2 * n) → highDiscrepancyProp (2 * n) T = true →
      (∀ g ∈ C.gates, g.weightSum ≤ W) → (∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, C.eval (x ++ y) = evalTable (2 * n) T (x ++ y)) →
      2 ^ (2 * n) ≤ (1 + C.gates.length * (4 * W + 3)) * rectThresh (2 * n)) ∧
    (∀ n, (ip2TC0Depth3Circuit (2 * n)).WellFormed ∧ (ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
      (ip2TC0Depth3Circuit (2 * n)).gates.length ≤ 4 * n + 2 ∧ (ip2TC0Depth3Circuit (2 * n)).maxAbsWeight ≤ 1 ∧
      highDiscrepancyProp (2 * n) (ip2Table n) = true) ∧
    (∀ (F : PRFEnsemble (fun m => m + m / 4)),
      (∃ n₀ : Nat, ∀ n ≥ n₀, DistinguishesPRFWithInvAdvantage F highDiscrepancyProp (fun _ => 2) n) ∧
      (PRFSecure F (fun _ => 2) → ¬ ConstructiveProperty highDiscrepancyProp)) ∧
    (∀ (F : PRFEnsemble S) (IsEasy : TruthTableProperty → Prop),
      (∀ D, IsEasy D → ¬ ∃ n₀, ∀ n ≥ n₀, DistinguishesPRFWithInvAdvantage F D (fun _ => 2) n) →
      UsefulAgainstBitSize highDiscrepancyProp S → ¬ IsEasy highDiscrepancyProp) ∧
    (UsefulAgainstBitSize (isFirstHardProp S) S ∧ (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1) ∧
      ∀ invDenom : Nat → Nat, (∃ n, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) → ¬ LargeDensity (isFirstHardProp S) invDenom) ∧
    (∃ p₁ p₂ : BinaryMachine.Program,
      (∀ (x : Word) (m T : Nat) (w : Word), w.length = m → BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ m : Nat, 1 ≤ m → ∀ T : Nat, ∃ w : Word, w.length = m ∧ BinaryMachine.evaluate p₁ w T = some true) ∧
      ∀ (x : Word) (m T : Nat), compileTableauWord p₁ x m T ≠ compileTableauWord p₂ x m T) :=
  let hb := discrepancy_razborov_rudich_barrier S hS
  ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, fun F => ⟨hb.2.2.2.2.1 F, fun hSec hCons => razborov_rudich_natural_proofs_barrier F hSec highDiscrepancyProp ⟨hCons, hb.1, hb.2.1⟩⟩, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2, compileTableauWord_non_extensional⟩

end PNP.ThresholdAndNaturalProofsFrontier
