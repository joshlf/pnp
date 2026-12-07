/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Vi0AC0Elim

/-!
# `V⁰` Polarity Witness Extraction (`vi0_extract` & Length Invariant)

Defines polarity slots (`inSlots`/`outSlots`), sequent witness combinators, and the total
constructive `ViProof 0` witness extractor `vi0_extract` with its exact output-length invariant
`vi0_extract_length`:

1. **Section 1 — Polarity Slots & Combinators**:
   - Classifies `IsSigmaOrPiB 1` formulas into `Σ^B_0`, strict `Σ^B_1`, and strict `Π^B_1`,
     partitions sequents into `inSlots`/`outSlots`, and builds combinators (`listSwapAt`,
     `rotateFrontTo`, `rotateFrom`, `disjCheck0`, `combineTwoBranches`, `liftHVal0Wrappers`).
2. **Section 2 — Total Witness Extractor (`vi0_extract`) & Length Invariant (`vi0_extract_length`)**:
   - Implements `vi0_extract` across all 28 `ViProof 0` constructors and proves `vi0_extract_length`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.SecondOrderBoundedArith

/-! ## Section 1: Polarity Slots, Maximum Bounds & Sequent Combinators -/

/-- Exact characterization of `Σ^B_1 ∩ Π^B_1`: a formula lies in both `IsSigmaB 1` and
    `IsPiB 1` if and only if it is string-quantifier-free (`hasNoStrQuant φ = true`). -/
theorem isSigmaPiB_1_both_iff_hasNoStrQuant :
    ∀ φ : SOFormula, (IsSigmaB 1 φ = true ∧ IsPiB 1 φ = true) ↔ hasNoStrQuant φ = true
  | .s0 _ => ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  | .neg ψ => by
      simp only [isSigmaB_neg, isPiB_neg, hasNoStrQuant]
      rw [and_comm]
      exact isSigmaPiB_1_both_iff_hasNoStrQuant ψ
  | .and a b | .or a b => by
      simp only [isSigmaB_succ_and, isPiB_succ_and, isSigmaB_succ_or, isPiB_succ_or,
        hasNoStrQuant, Bool.and_eq_true]
      have ha := isSigmaPiB_1_both_iff_hasNoStrQuant a
      have hb := isSigmaPiB_1_both_iff_hasNoStrQuant b
      tauto
  | .imp a b => by
      simp only [isSigmaB_succ_imp, isPiB_succ_imp, hasNoStrQuant, Bool.and_eq_true]
      have ha := isSigmaPiB_1_both_iff_hasNoStrQuant a
      have hb := isSigmaPiB_1_both_iff_hasNoStrQuant b
      tauto
  | .bAll _ _ ψ | .bEx _ _ ψ => isSigmaPiB_1_both_iff_hasNoStrQuant ψ
  | .exStr _ _ _ => ⟨fun h => Bool.noConfusion h.2, fun h => Bool.noConfusion h⟩
  | .allStr _ _ _ => ⟨fun h => Bool.noConfusion h.1, fun h => Bool.noConfusion h⟩

/-- Strict `Σ^B_1` predicate (`IsSigmaB 1 φ && !hasNoStrQuant φ`). -/
def isStrictSigmaB1 (φ : SOFormula) : Bool :=
  IsSigmaB 1 φ && !hasNoStrQuant φ

/-- Strict `Π^B_1` predicate (`IsPiB 1 φ && !hasNoStrQuant φ`). -/
def isStrictPiB1 (φ : SOFormula) : Bool :=
  IsPiB 1 φ && !hasNoStrQuant φ

/-- Any `IsSigmaOrPiB 1` formula with `hasNoStrQuant = false` is either strict `Σ^B_1` or
    strict `Π^B_1`, never both. -/
theorem strictSigma_not_strictPi {φ : SOFormula} :
    isStrictSigmaB1 φ = true → isStrictPiB1 φ = false := by
  intro hs
  simp only [isStrictSigmaB1, Bool.and_eq_true, Bool.not_eq_true'] at hs
  cases hp : isStrictPiB1 φ
  · rfl
  · simp only [isStrictPiB1, Bool.and_eq_true, Bool.not_eq_true'] at hp
    have hns := (isSigmaPiB_1_both_iff_hasNoStrQuant φ).mp ⟨hs.1, hp.1⟩
    rw [hs.2] at hns
    cases hns

/-- Negation flips strict `Σ^B_1` and strict `Π^B_1`. -/
@[simp] theorem isStrictSigmaB1_neg (φ : SOFormula) :
    isStrictSigmaB1 (.neg φ) = isStrictPiB1 φ := rfl

/-- Negation flips strict `Π^B_1` and strict `Σ^B_1`. -/
@[simp] theorem isStrictPiB1_neg (φ : SOFormula) :
    isStrictPiB1 (.neg φ) = isStrictSigmaB1 φ := rfl

/-- Left-hand formula slot for inputs: `some (true, φ)` iff `φ` is strict `Σ^B_1`. -/
def inLeftSlot (φ : SOFormula) : Option (Bool × SOFormula) :=
  if isStrictSigmaB1 φ then some (true, φ) else none

/-- Right-hand formula slot for inputs: `some (false, φ)` iff `φ` is strict `Π^B_1`. -/
def inRightSlot (φ : SOFormula) : Option (Bool × SOFormula) :=
  if isStrictPiB1 φ then some (false, φ) else none

/-- Right-hand formula slot for outputs: `some (true, φ)` iff `φ` is NOT strict `Π^B_1`. -/
def outRightSlot (φ : SOFormula) : Option (Bool × SOFormula) :=
  if isStrictPiB1 φ then none else some (true, φ)

/-- Left-hand formula slot for outputs: `some (false, φ)` iff `φ` is NOT strict `Σ^B_1`. -/
def outLeftSlot (φ : SOFormula) : Option (Bool × SOFormula) :=
  if isStrictSigmaB1 φ then none else some (false, φ)

/-- Active input `checkH0` obligations for a sequent `Γ ⊢ Δ`. -/
def inSlots (Γ Δ : List SOFormula) : List (Bool × SOFormula) :=
  Γ.filterMap inLeftSlot ++ Δ.filterMap inRightSlot

/-- Active output `checkH0` obligations for a sequent `Γ ⊢ Δ` (`Δ` first, then `Γ`). -/
def outSlots (Γ Δ : List SOFormula) : List (Bool × SOFormula) :=
  Δ.filterMap outRightSlot ++ Γ.filterMap outLeftSlot

/-- Every input slot has `hasNoStrQuant = false` and matching `IsSigmaB 1` / `IsPiB 1` rank. -/
theorem inSlots_spec {Γ Δ : List SOFormula} {p : Bool × SOFormula}
    (hp : p ∈ inSlots Γ Δ) :
    hasNoStrQuant p.2 = false ∧ (if p.1 then IsSigmaB 1 p.2 else IsPiB 1 p.2) = true := by
  simp only [inSlots, List.mem_append, List.mem_filterMap] at hp
  rcases hp with ⟨γ, _, heq⟩ | ⟨δ, _, heq⟩
  · dsimp only [inLeftSlot] at heq
    split_ifs at heq with hs
    cases heq
    simp only [isStrictSigmaB1, Bool.and_eq_true, Bool.not_eq_true'] at hs
    exact ⟨hs.2, hs.1⟩
  · dsimp only [inRightSlot] at heq
    split_ifs at heq with hp'
    cases heq
    simp only [isStrictPiB1, Bool.and_eq_true, Bool.not_eq_true'] at hp'
    exact ⟨hp'.2, hp'.1⟩

/-- Every output slot in a rank-1 sequent satisfies `IsSigmaB 1` (for `true`) or `IsPiB 1` (for `false`). -/
theorem outSlots_rank {Γ Δ : List SOFormula}
    (hΓ : AllSigmaOrPiB 1 Γ = true) (hΔ : AllSigmaOrPiB 1 Δ = true)
    {p : Bool × SOFormula} (hp : p ∈ outSlots Γ Δ) :
    (if p.1 then IsSigmaB 1 p.2 else IsPiB 1 p.2) = true := by
  simp only [outSlots, List.mem_append, List.mem_filterMap] at hp
  rcases hp with ⟨δ, hδ, heq⟩ | ⟨γ, hγ, heq⟩
  · dsimp only [outRightSlot] at heq
    split_ifs at heq with hpi
    cases heq
    simp only [AllSigmaOrPiB, List.all_eq_true] at hΔ
    have h1 := hΔ δ hδ
    simp only [IsSigmaOrPiB, Bool.or_eq_true] at h1
    rcases h1 with hs | hp'
    · exact hs
    · cases hns : hasNoStrQuant δ
      · simp [isStrictPiB1, hp', hns] at hpi
      · exact ((isSigmaPiB_1_both_iff_hasNoStrQuant δ).mpr hns).1
  · dsimp only [outLeftSlot] at heq
    split_ifs at heq with hsig
    cases heq
    simp only [AllSigmaOrPiB, List.all_eq_true] at hΓ
    have h1 := hΓ γ hγ
    simp only [IsSigmaOrPiB, Bool.or_eq_true] at h1
    rcases h1 with hs | hp'
    · cases hns : hasNoStrQuant γ
      · simp [isStrictSigmaB1, hs, hns] at hsig
      · exact ((isSigmaPiB_1_both_iff_hasNoStrQuant γ).mpr hns).2
    · exact hp'

/-- Maximum over a list of `Nat`s. -/
def listMaxNat : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMaxNat xs)

/-- Every element of a list is bounded by `listMaxNat`. -/
theorem le_listMaxNat {x : Nat} : ∀ {xs : List Nat}, x ∈ xs → x ≤ listMaxNat xs
  | _ :: _, .head _ => Nat.le_max_left _ _
  | _ :: _xs, .tail _ h => Nat.le_trans (le_listMaxNat h) (Nat.le_max_right _ _)

/-- Maximum numeric variable occurring in a length context `L`. -/
def maxLenCtxNum (L : List (Nat × NumTerm)) : Nat :=
  listMaxNat (L.map fun p => p.2.maxVar)

/-- Maximum string variable occurring in a length context `L`. -/
def maxLenCtxStr (L : List (Nat × NumTerm)) : Nat :=
  listMaxNat (L.map fun p => max p.1 (numTermMaxStrVar p.2))

/-- Maximum numeric variable across a list of formulas. -/
def maxListNum (Γ : List SOFormula) : Nat :=
  listMaxNat (Γ.map SOFormula.maxNumVar)

/-- Maximum string capacity across a list of formulas. -/
def maxListStrCap (Γ : List SOFormula) : Nat :=
  listMaxNat (Γ.map SOFormula.strCap)

/-- Maximum numeric variable across a list of `HVal0`s. -/
def maxListHVar (hs : List HVal0) : Nat :=
  listMaxNat (hs.map HVal0.maxVar)

/-- Maximum string variable across a list of `HVal0`s. -/
def maxListHStr (hs : List HVal0) : Nat :=
  listMaxNat (hs.map HVal0.maxStrVar)

/-- Maximum numeric variable in checked `SymBool0`s for `(slots, hs)`. -/
def maxCheckH0Num : List (Bool × SOFormula) → List HVal0 → Nat
  | p :: ps, h :: hs => max (checkH0 p.1 p.2 h).maxVar (maxCheckH0Num ps hs)
  | _, _ => 0

/-- Maximum string variable in checked `SymBool0`s for `(slots, hs)`. -/
def maxCheckH0Str : List (Bool × SOFormula) → List HVal0 → Nat
  | p :: ps, h :: hs => max (checkH0 p.1 p.2 h).maxStrVar (maxCheckH0Str ps hs)
  | _, _ => 0

/-- Membership bound for `maxListNum`. -/
theorem maxNumVar_le_maxListNum {φ : SOFormula} {Γ : List SOFormula} (h : φ ∈ Γ) :
    φ.maxNumVar ≤ maxListNum Γ :=
  le_listMaxNat (List.mem_map_of_mem h)

/-- Membership bound for `maxListStrCap`. -/
theorem strCap_le_maxListStrCap {φ : SOFormula} {Γ : List SOFormula} (h : φ ∈ Γ) :
    φ.strCap ≤ maxListStrCap Γ :=
  le_listMaxNat (List.mem_map_of_mem h)

/-- Membership bound for `maxListHVar`. -/
theorem maxVar_le_maxListHVar {h : HVal0} {hs : List HVal0} (hm : h ∈ hs) :
    h.maxVar ≤ maxListHVar hs :=
  le_listMaxNat (List.mem_map_of_mem hm)

/-- Membership bound for `maxListHStr`. -/
theorem maxStrVar_le_maxListHStr {h : HVal0} {hs : List HVal0} (hm : h ∈ hs) :
    h.maxStrVar ≤ maxListHStr hs :=
  le_listMaxNat (List.mem_map_of_mem hm)

/-- Any pair `(p, h) ∈ ps.zip hs` has `(checkH0 p.1 p.2 h).maxVar ≤ maxCheckH0Num ps hs`. -/
theorem checkH0_maxVar_le_maxCheckH0Num :
    ∀ {ps : List (Bool × SOFormula)} {hs : List HVal0} {q : (Bool × SOFormula) × HVal0},
      q ∈ ps.zip hs → (checkH0 q.1.1 q.1.2 q.2).maxVar ≤ maxCheckH0Num ps hs
  | p :: ps, h :: hs, _, .head _ => Nat.le_max_left _ _
  | _ :: ps, _ :: hs, _q, .tail _ hq =>
      Nat.le_trans (checkH0_maxVar_le_maxCheckH0Num hq) (Nat.le_max_right _ _)

/-- Any pair `(p, h) ∈ ps.zip hs` has `(checkH0 p.1 p.2 h).maxStrVar ≤ maxCheckH0Str ps hs`. -/
theorem checkH0_maxStrVar_le_maxCheckH0Str :
    ∀ {ps : List (Bool × SOFormula)} {hs : List HVal0} {q : (Bool × SOFormula) × HVal0},
      q ∈ ps.zip hs → (checkH0 q.1.1 q.1.2 q.2).maxStrVar ≤ maxCheckH0Str ps hs
  | p :: ps, h :: hs, _, .head _ => Nat.le_max_left _ _
  | _ :: ps, _ :: hs, _q, .tail _ hq =>
      Nat.le_trans (checkH0_maxStrVar_le_maxCheckH0Str hq) (Nat.le_max_right _ _)

/-- Swap elements at positions `k` and `k + 1` in a list. -/
def listSwapAt {α : Type _} : Nat → List α → List α
  | 0, x :: y :: xs => y :: x :: xs
  | k + 1, x :: xs => x :: listSwapAt k xs
  | _, xs => xs

/-- Length preservation for `listSwapAt`. -/
theorem listSwapAt_length {α : Type _} :
    ∀ (k : Nat) (xs : List α), (listSwapAt k xs).length = xs.length
  | 0, [] | 0, [_] => rfl
  | 0, _ :: _ :: _ => rfl
  | _k + 1, [] => rfl
  | k + 1, _ :: xs => congrArg Nat.succ (listSwapAt_length k xs)

/-- Action of `listSwapAt a.length` on `a ++ x :: y :: b`. -/
theorem listSwapAt_append {α : Type _} :
    ∀ (a : List α) (x y : α) (b : List α),
      listSwapAt a.length (a ++ x :: y :: b) = a ++ y :: x :: b
  | [], _, _, _ => rfl
  | z :: a, x, y, b => congrArg (z :: ·) (listSwapAt_append a x y b)

/-- Move head element to index `k` (`x :: xs ↦ xs.take k ++ x :: xs.drop k`). -/
def rotateFrontTo {α : Type _} : Nat → List α → List α
  | k, x :: xs => xs.take k ++ x :: xs.drop k
  | _, [] => []

/-- Length preservation for `rotateFrontTo`. -/
theorem rotateFrontTo_length {α : Type _} :
    ∀ (k : Nat) (xs : List α), k ≤ xs.length - 1 → (rotateFrontTo k xs).length = xs.length
  | _, [], _ => rfl
  | k, _ :: xs, hk => by
      dsimp only [rotateFrontTo]
      rw [List.length_append, List.length_cons, List.length_take, List.length_drop, List.length_cons]
      simp only [List.length_cons, Nat.add_sub_cancel] at hk
      rw [Nat.min_eq_left hk]
      omega

/-- Move element at index `k` to head (`a ++ x :: b ↦ x :: a ++ b`). -/
def rotateFrom {α : Type _} : Nat → List α → List α
  | 0, xs => xs
  | k + 1, x :: xs =>
      match rotateFrom k xs with
      | y :: ys => y :: x :: ys
      | [] => [x]
  | _ + 1, [] => []

/-- Action of `rotateFrontTo a.length` on `x :: a ++ b`. -/
theorem rotateFrontTo_append {α : Type _} (x : α) (a b : List α) :
    rotateFrontTo a.length (x :: (a ++ b)) = a ++ x :: b := by
  dsimp only [rotateFrontTo]
  rw [List.take_left' rfl, List.drop_left' rfl]

/-- Action of `rotateFrom a.length` on `a ++ x :: b`. -/
theorem rotateFrom_append {α : Type _} :
    ∀ (a : List α) (x : α) (b : List α),
      rotateFrom a.length (a ++ x :: b) = x :: a ++ b
  | [], _, _ => rfl
  | z :: a, x, b => by
      dsimp only [List.length_cons, List.cons_append, rotateFrom]
      rw [rotateFrom_append a x b]
      rfl

/-- Symbolic disjunction checking at least one `(p, w) ∈ ts.zip ws` passes `checkH0`. -/
def disjCheck0 : List (Bool × SOFormula) → List HVal0 → SymBool0
  | p :: ps, w :: ws => .or (checkH0 p.1 p.2 w) (disjCheck0 ps ws)
  | _, _ => .form (.const false)

/-- Exact semantic equivalence of `evalSymBool0 ρ σ (disjCheck0 ts ws) = true`. -/
theorem evalSymBool0_disjCheck0_iff (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ {ts : List (Bool × SOFormula)} {ws : List HVal0},
      ts.length = ws.length →
      (evalSymBool0 ρ σ (disjCheck0 ts ws) = true ↔
        ∃ p ∈ ts.zip ws, evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true)
  | [], [], _ => by simp [disjCheck0, evalSymBool0, satSigmaB0]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | t :: ts, w :: ws, h => by
      have ih := evalSymBool0_disjCheck0_iff ρ σ (Nat.succ.inj h)
      simp only [disjCheck0, evalSymBool0, Bool.or_eq_true, List.zip_cons_cons, List.mem_cons,
        exists_eq_or_imp, ih]

private theorem numTerm_eval_updateNum_unused (x k : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ t : NumTerm, numTermHasVar x t = false → t.eval (updateEnv ρ x k) σ = t.eval ρ σ
  | .var _, h => by
      simp only [numTermHasVar, decide_eq_false_iff_not] at h
      exact updateEnv_ne ρ k h
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h => by
      simp only [numTermHasVar, Bool.or_eq_false_iff] at h
      change (a.eval (updateEnv ρ x k) σ + b.eval (updateEnv ρ x k) σ) =
        (a.eval ρ σ + b.eval ρ σ)
      rw [numTerm_eval_updateNum_unused x k ρ σ a h.1,
        numTerm_eval_updateNum_unused x k ρ σ b h.2]
  | .mul a b, h => by
      simp only [numTermHasVar, Bool.or_eq_false_iff] at h
      change (a.eval (updateEnv ρ x k) σ * b.eval (updateEnv ρ x k) σ) =
        (a.eval ρ σ * b.eval ρ σ)
      rw [numTerm_eval_updateNum_unused x k ρ σ a h.1,
        numTerm_eval_updateNum_unused x k ρ σ b h.2]

private theorem list_find_range_succ_loc (P : Nat → Bool) (n : Nat) :
    (List.range (n + 1)).find? P =
      match (List.range n).find? P with
      | some k => some k
      | none => if P n then some n else none := by
  rw [List.range_succ, List.find?_append]
  cases (List.range n).find? P with
  | some k => rfl
  | none =>
      by_cases hPn : P n = true
      · simp [hPn]
      · simp [hPn]

private theorem firstIdx0_spec_loc (bound : Nat) (P : Nat → Bool) :
    (∃ k < bound, P k = true) →
      firstIdx0 bound P < bound ∧ P (firstIdx0 bound P) = true ∧
      ∀ m < firstIdx0 bound P, P m = false := by
  induction bound with
  | zero => rintro ⟨k, hk, _⟩; omega
  | succ n ih =>
      rintro ⟨k, hk, hPk⟩
      dsimp only [firstIdx0]
      rw [list_find_range_succ_loc]
      cases hfind : (List.range n).find? P with
      | some k₀ =>
          have hex : ∃ m < n, P m = true :=
            ⟨k₀, List.mem_range.mp (List.mem_of_find?_eq_some hfind), List.find?_some hfind⟩
          have ih' := ih hex
          dsimp only [firstIdx0] at ih'
          rw [hfind] at ih'
          exact ⟨Nat.lt_succ_of_lt ih'.1, ih'.2.1, ih'.2.2⟩
      | none =>
          have hno : ∀ m < n, P m = false := by
            intro m hm
            have hn := List.find?_eq_none.mp hfind m (List.mem_range.mpr hm)
            cases hPm : P m with
            | false => rfl
            | true => exact False.elim (hn hPm)
          have hkn : k = n := by
            by_contra hne
            have hklt : k < n := by omega
            rw [hno k hklt] at hPk; cases hPk
          subst hkn
          have hget : (if P k = true then some k else none).getD 0 = k := by
            cases hPk' : P k <;> simp_all
          rw [hget]
          exact ⟨Nat.lt_succ_self _, hPk, hno⟩

/-- Decidable `SymBool0` encoding of bounded existential `∃ m < b, P(m)`. -/
def symExistsLt (u : Nat) (b : NumTerm) (P : SymBool0) : SymBool0 :=
  .letMin u b P (.and (.ltNum (.term (.var u)) (.term b)) P)

/-- Exact semantic characterization of `symExistsLt u b P` when `u` is not in `b`. -/
theorem evalSymBool0_symExistsLt_iff (u : Nat) (b : NumTerm) (P : SymBool0)
    (ρ : Nat → Nat) (σ : Nat → Word) (hub : numTermHasVar u b = false) :
    evalSymBool0 ρ σ (symExistsLt u b P) = true ↔
      ∃ m < b.eval ρ σ, evalSymBool0 (updateEnv ρ u m) σ P = true := by
  dsimp only [symExistsLt, evalSymBool0]
  set k := firstIdx0 (b.eval ρ σ) fun m => evalSymBool0 (updateEnv ρ u m) σ P
  have hb : b.eval (updateEnv ρ u k) σ = b.eval ρ σ :=
    numTerm_eval_updateNum_unused u k ρ σ b hub
  have hvar : evalSymNum0 (updateEnv ρ u k) σ (.term (.var u)) = k := by
    simp [evalSymNum0, NumTerm.eval, updateEnv]
  have htermb : evalSymNum0 (updateEnv ρ u k) σ (.term b) = b.eval ρ σ := by
    simpa [evalSymNum0] using hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, hvar, htermb]
  constructor
  · rintro ⟨hk, hP⟩
    exact ⟨k, hk, hP⟩
  · intro hex
    have hs := firstIdx0_spec_loc (b.eval ρ σ) (fun m => evalSymBool0 (updateEnv ρ u m) σ P) hex
    exact ⟨hs.1, hs.2.1⟩

/-- Build the `letNum z' (.var z) (.letNum z (.var z'') body)` wrapper pair. -/
def wrapSaveNumBind (z z' z'' : Nat) (h : HVal0) : HVal0 :=
  .letNum z' (.term (.var z)) (.letNum z (.term (.var z'')) h)

/-- Build the `letNum z' (.var z) (.letNum z n body)` wrapper pair. -/
def wrapSaveNumVal (z z' : Nat) (n : SymNum0) (h : HVal0) : HVal0 :=
  .letNum z' (.term (.var z)) (.letNum z n h)

/-- Build the `letStr Z' (copyStr0 Z) (.letStr Z g body)` wrapper pair. -/
def wrapSaveStrVal (Z Z' : Nat) (g : SymStr0) (h : HVal0) : HVal0 :=
  .letStr Z' (copyStr0 Z) (.letStr Z g h)

/-- Evaluate `checkH0 pol φ (wrapSaveNumVal z z' n h)` when `z, z'` are not free in `φ`. -/
theorem checkH0_wrapSaveNumVal (pol : Bool) (φ : SOFormula) (z z' : Nat) (n : SymNum0) (h : HVal0)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hz : soHasFreeNumVar z φ = false) (hz' : soHasFreeNumVar z' φ = false)
    (_hzz' : z ≠ z') (hnz' : n.maxVar < z') :
    evalSymBool0 ρ σ (checkH0 pol φ (wrapSaveNumVal z z' n h)) =
      evalSymBool0 (updateEnv (updateEnv ρ z' (ρ z)) z (evalSymNum0 ρ σ n)) σ (checkH0 pol φ h) := by
  dsimp only [wrapSaveNumVal]
  have hvarz : evalSymNum0 ρ σ (.term (.var z)) = ρ z := by
    simp [evalSymNum0, NumTerm.eval]
  have hn_eq : evalSymNum0 (updateEnv ρ z' (ρ z)) σ n = evalSymNum0 ρ σ n :=
    evalSymNum0_updateNum_unused_max z' (ρ z) n ρ σ hnz'
  by_cases hns : hasNoStrQuant φ = true
  · rw [checkH0_eq_of_hasNoStrQuant hns _ h]
    rw [checkH0_updateNum_unused z _ hns hz h _ σ,
      checkH0_updateNum_unused z' (ρ z) hns hz' h ρ σ]
  · have hnsf : hasNoStrQuant φ = false := Bool.eq_false_iff.mpr hns
    rw [checkH0.eq_def]
    simp only [hnsf, hz', Bool.false_eq_true, ↓reduceIte, evalSymBool0, hvarz]
    rw [checkH0.eq_def]
    simp only [hnsf, hz, Bool.false_eq_true, ↓reduceIte, evalSymBool0, hn_eq]

/-- Evaluate `checkH0 pol φ (wrapSaveNumBind z z' z'' h)` when `z, z'` are not free in `φ` and `z'' ≠ z'`. -/
theorem checkH0_wrapSaveNumBind (pol : Bool) (φ : SOFormula) (z z' z'' : Nat) (h : HVal0)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hz : soHasFreeNumVar z φ = false) (hz' : soHasFreeNumVar z' φ = false)
    (_hzz' : z ≠ z') (hzz'' : z'' ≠ z') :
    evalSymBool0 ρ σ (checkH0 pol φ (wrapSaveNumBind z z' z'' h)) =
      evalSymBool0 (updateEnv (updateEnv ρ z' (ρ z)) z (ρ z'')) σ (checkH0 pol φ h) := by
  dsimp only [wrapSaveNumBind]
  have hvarz : evalSymNum0 ρ σ (.term (.var z)) = ρ z := by
    simp [evalSymNum0, NumTerm.eval]
  have hvarz'' : evalSymNum0 (updateEnv ρ z' (ρ z)) σ (.term (.var z'')) = ρ z'' := by
    simp [evalSymNum0, NumTerm.eval, updateEnv_ne ρ (ρ z) hzz'']
  by_cases hns : hasNoStrQuant φ = true
  · rw [checkH0_eq_of_hasNoStrQuant hns _ h]
    rw [checkH0_updateNum_unused z _ hns hz h _ σ,
      checkH0_updateNum_unused z' (ρ z) hns hz' h ρ σ]
  · have hnsf : hasNoStrQuant φ = false := Bool.eq_false_iff.mpr hns
    rw [checkH0.eq_def]
    simp only [hnsf, hz', Bool.false_eq_true, ↓reduceIte, evalSymBool0, hvarz]
    rw [checkH0.eq_def]
    simp only [hnsf, hz, Bool.false_eq_true, ↓reduceIte, evalSymBool0, hvarz'']

/-- Evaluate `checkH0 pol φ (wrapSaveStrVal Z Z' g h)` when `Z, Z'` are not free in `φ`. -/
theorem checkH0_wrapSaveStrVal (pol : Bool) (φ : SOFormula) (Z Z' : Nat) (g : SymStr0) (h : HVal0)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hZ : φ.hasFreeStrVar Z = false) (hZ' : φ.hasFreeStrVar Z' = false)
    (_hZZ' : Z ≠ Z') (hgZ' : g.maxStrVar < Z') :
    evalSymBool0 ρ σ (checkH0 pol φ (wrapSaveStrVal Z Z' g h)) =
      evalSymBool0 ρ (updateEnv (updateEnv σ Z' (σ Z)) Z (evalSymStr0 ρ σ g)) (checkH0 pol φ h) := by
  dsimp only [wrapSaveStrVal]
  have hcopy : evalSymStr0 ρ σ (copyStr0 Z) = σ Z := evalSymStr0_copyStr0 Z ρ σ
  have hg_eq : evalSymStr0 ρ (updateEnv σ Z' (σ Z)) g = evalSymStr0 ρ σ g :=
    evalSymStr0_updateStr_unused_max Z' (σ Z) g ρ σ hgZ'
  by_cases hns : hasNoStrQuant φ = true
  · rw [checkH0_eq_of_hasNoStrQuant hns _ h]
    rw [checkH0_updateStr_unused Z _ hns hZ h ρ _,
      checkH0_updateStr_unused Z' (σ Z) hns hZ' h ρ σ]
  · have hnsf : hasNoStrQuant φ = false := Bool.eq_false_iff.mpr hns
    rw [checkH0.eq_def]
    simp only [hnsf, hZ', Bool.false_eq_true, ↓reduceIte, evalSymBool0, hcopy]
    rw [checkH0.eq_def]
    simp only [hnsf, hZ, Bool.false_eq_true, ↓reduceIte, evalSymBool0, hg_eq]

/-- Exact equivalence for `checkH0` on string-quantifier-free (`Σ^B_0`) formulas. -/
theorem checkH0_hasNoStrQuant_iff {pol : Bool} {φ : SOFormula} (hns : hasNoStrQuant φ = true)
    (h : HVal0) (ρ : Nat → Nat) (σ : Nat → Word) :
    evalSymBool0 ρ σ (checkH0 pol φ h) = true ↔ (if pol then satSO ρ σ φ else ¬ satSO ρ σ φ) := by
  rw [checkH0.eq_def]
  simp only [hns, ↓reduceIte]
  cases pol <;> simp only [↓reduceIte, Bool.false_eq_true, evalSymBool0]
  · rw [← evalSOBool_iff_satSO, satSigmaB0_toSigmaB0 φ ρ σ hns]
    simp only [Bool.not_eq_true']
    cases evalSOBool ρ σ φ <;> decide
  · rw [← evalSOBool_iff_satSO, satSigmaB0_toSigmaB0 φ ρ σ hns]

/-- Combine two witnesses `w₁, w₂` for the same obligation `(pol, φ)` using `ite`. -/
def mergeSame (pol : Bool) (φ : SOFormula) (w₁ w₂ : HVal0) : HVal0 :=
  .ite (checkH0 pol φ w₁) w₁ w₂

/-- Semantic soundness of `mergeSame`: passes iff at least one of `w₁, w₂` passes. -/
theorem checkH0_mergeSame_iff (pol : Bool) (φ : SOFormula) (w₁ w₂ : HVal0)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    evalSymBool0 ρ σ (checkH0 pol φ (mergeSame pol φ w₁ w₂)) = true ↔
      (evalSymBool0 ρ σ (checkH0 pol φ w₁) = true ∨
       evalSymBool0 ρ σ (checkH0 pol φ w₂) = true) := by
  by_cases hns : hasNoStrQuant φ = true
  · rw [checkH0_eq_of_hasNoStrQuant hns _ w₁, checkH0_eq_of_hasNoStrQuant hns _ w₂]
    tauto
  · have hnsf : hasNoStrQuant φ = false := Bool.eq_false_iff.mpr hns
    dsimp only [mergeSame]
    rw [checkH0.eq_def]
    simp only [hnsf, Bool.false_eq_true, ↓reduceIte, evalSymBool0, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true']
    cases evalSymBool0 ρ σ (checkH0 pol φ w₁) <;>
      cases evalSymBool0 ρ σ (checkH0 pol φ w₂) <;> decide

/-- Pointwise selector combining two witness lists `ws₁, ws₂` for the same slot list `ts`. -/
def combineTwoBranches (ts : List (Bool × SOFormula)) (ws₁ ws₂ : List HVal0) : List HVal0 :=
  List.zipWith (HVal0.ite (disjCheck0 ts ws₁)) ws₁ ws₂

/-- Length preservation for `combineTwoBranches`. -/
theorem combineTwoBranches_length (ts : List (Bool × SOFormula)) (ws₁ ws₂ : List HVal0)
    (h1 : ws₁.length = ts.length) (h2 : ws₂.length = ts.length) :
    (combineTwoBranches ts ws₁ ws₂).length = ts.length := by
  dsimp only [combineTwoBranches]
  rw [List.length_zipWith, h1, h2, Nat.min_self]

/-- Semantic soundness for `combineTwoBranches`: if either `ws₁` or `ws₂` witnesses a slot in `ts`,
    so does `combineTwoBranches ts ws₁ ws₂`. -/
theorem combineTwoBranches_sound (ρ : Nat → Nat) (σ : Nat → Word)
    (ts : List (Bool × SOFormula)) (ws₁ ws₂ : List HVal0)
    (h1 : ws₁.length = ts.length) (h2 : ws₂.length = ts.length)
    (hor : (∃ p ∈ ts.zip ws₁, evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true) ∨
           (∃ p ∈ ts.zip ws₂, evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true)) :
    ∃ p ∈ ts.zip (combineTwoBranches ts ws₁ ws₂),
      evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true := by
  have hc_eval :
      ∀ (p : Bool × SOFormula) (w₁ w₂ : HVal0),
        evalSymBool0 ρ σ (checkH0 p.1 p.2 (.ite (disjCheck0 ts ws₁) w₁ w₂)) = true ↔
          (if evalSymBool0 ρ σ (disjCheck0 ts ws₁) then
             evalSymBool0 ρ σ (checkH0 p.1 p.2 w₁) = true
           else
             evalSymBool0 ρ σ (checkH0 p.1 p.2 w₂) = true) := by
    intro p w₁ w₂
    by_cases hns : hasNoStrQuant p.2 = true
    · rw [checkH0_eq_of_hasNoStrQuant hns _ w₁, checkH0_eq_of_hasNoStrQuant hns _ w₂]
      split_ifs <;> exact Iff.rfl
    · have hnsf : hasNoStrQuant p.2 = false := Bool.eq_false_iff.mpr hns
      rw [checkH0.eq_def]
      simp only [hnsf, Bool.false_eq_true, ↓reduceIte, evalSymBool0, Bool.or_eq_true,
        Bool.and_eq_true, Bool.not_eq_true']
      cases evalSymBool0 ρ σ (disjCheck0 ts ws₁) <;> simp
  have hmem :
      ∀ (ts' : List (Bool × SOFormula)) (xs₁ xs₂ : List HVal0),
        xs₁.length = ts'.length → xs₂.length = ts'.length →
        ((if evalSymBool0 ρ σ (disjCheck0 ts ws₁) then
            ∃ p ∈ ts'.zip xs₁, evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true
          else
            ∃ p ∈ ts'.zip xs₂, evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true) →
          ∃ p ∈ ts'.zip (List.zipWith (HVal0.ite (disjCheck0 ts ws₁)) xs₁ xs₂),
            evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true) := by
    intro ts'
    induction ts' with
    | nil =>
        intro xs₁ xs₂ hx₁ hx₂ hex
        split_ifs at hex <;> simp at hex
    | cons t ts' ih =>
        intro xs₁ xs₂ hx₁ hx₂ hex
        cases xs₁ with
        | nil => simp at hx₁
        | cons x₁ xs₁' =>
            cases xs₂ with
            | nil => simp at hx₂
            | cons x₂ xs₂' =>
                dsimp only [List.zipWith_cons_cons]
                by_cases hdisj : evalSymBool0 ρ σ (disjCheck0 ts ws₁) = true
                · simp only [hdisj, ↓reduceIte] at hex
                  rcases hex with ⟨p, hpm, hpe⟩
                  rw [List.zip_cons_cons, List.mem_cons] at hpm
                  rcases hpm with rfl | htail
                  · refine ⟨(t, HVal0.ite (disjCheck0 ts ws₁) x₁ x₂), ?_, ?_⟩
                    · rw [List.zip_cons_cons]; exact List.mem_cons_self
                    · exact (hc_eval t x₁ x₂).mpr (by simpa [hdisj] using hpe)
                  · obtain ⟨q, hqm, hqe⟩ := ih xs₁' xs₂' (Nat.succ.inj hx₁) (Nat.succ.inj hx₂)
                      (by simp only [hdisj, ↓reduceIte]; exact ⟨p, htail, hpe⟩)
                    refine ⟨q, ?_, hqe⟩
                    rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hqm
                · simp only [hdisj, Bool.false_eq_true, ↓reduceIte] at hex
                  rcases hex with ⟨p, hpm, hpe⟩
                  rw [List.zip_cons_cons, List.mem_cons] at hpm
                  rcases hpm with rfl | htail
                  · refine ⟨(t, HVal0.ite (disjCheck0 ts ws₁) x₁ x₂), ?_, ?_⟩
                    · rw [List.zip_cons_cons]; exact List.mem_cons_self
                    · exact (hc_eval t x₁ x₂).mpr (by simpa [hdisj] using hpe)
                  · obtain ⟨q, hqm, hqe⟩ := ih xs₁' xs₂' (Nat.succ.inj hx₁) (Nat.succ.inj hx₂)
                      (by simp only [hdisj, Bool.false_eq_true, ↓reduceIte]; exact ⟨p, htail, hpe⟩)
                    refine ⟨q, ?_, hqe⟩
                    rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hqm
  refine hmem ts ws₁ ws₂ h1 h2 ?_
  by_cases hdisj : evalSymBool0 ρ σ (disjCheck0 ts ws₁) = true
  · simp only [hdisj, ↓reduceIte]
    exact (evalSymBool0_disjCheck0_iff ρ σ h1.symm).mp hdisj
  · simp only [hdisj, Bool.false_eq_true, ↓reduceIte]
    rcases hor with hleft | hright
    · exact False.elim (hdisj ((evalSymBool0_disjCheck0_iff ρ σ h1.symm).mpr hleft))
    · exact hright

/-- Insert an element at index `k` (`xs.take k ++ x :: xs.drop k`). -/
def insertAt {α : Type _} (k : Nat) (x : α) (xs : List α) : List α :=
  xs.take k ++ x :: xs.drop k

/-- Remove the element at index `k` (`xs.take k ++ xs.drop (k + 1)`). -/
def removeAt {α : Type _} (k : Nat) (xs : List α) : List α :=
  xs.take k ++ xs.drop (k + 1)

/-- Length of `insertAt k x xs` when `k ≤ xs.length`. -/
theorem insertAt_length {α : Type _} (k : Nat) (x : α) (xs : List α) (hk : k ≤ xs.length) :
    (insertAt k x xs).length = xs.length + 1 := by
  dsimp only [insertAt]
  rw [List.length_append, List.length_cons, List.length_take, List.length_drop, Nat.min_eq_left hk]
  omega

/-- Length of `removeAt k xs` when `k < xs.length`. -/
theorem removeAt_length {α : Type _} (k : Nat) (xs : List α) (hk : k < xs.length) :
    (removeAt k xs).length = xs.length - 1 := by
  dsimp only [removeAt]
  rw [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_of_lt hk)]
  omega

/-- Action of `insertAt a.length` on `a ++ b`. -/
theorem insertAt_append {α : Type _} (x : α) (a b : List α) :
    insertAt a.length x (a ++ b) = a ++ x :: b := by
  dsimp only [insertAt]
  rw [List.take_left' rfl, List.drop_left' rfl]

/-- Action of `removeAt a.length` on `a ++ x :: b`. -/
theorem removeAt_append {α : Type _} (x : α) :
    ∀ (a b : List α), removeAt a.length (a ++ x :: b) = a ++ b
  | [], _ => rfl
  | z :: a, b => congrArg (z :: ·) (removeAt_append x a b)

/-- Lookup `getD` at `a.length` in `a ++ x :: b`. -/
theorem getD_append_right {α : Type _} (x d : α) (a b : List α) :
    (a ++ x :: b).getD a.length d = x := by
  induction a with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Fresh variable bounds on `soHasFreeNumVar` from `maxNumVar`. -/
theorem soHasFreeNumVar_of_maxNumVar_lt {φ : SOFormula} {x : Nat} (hx : φ.maxNumVar < x) :
    soHasFreeNumVar x φ = false :=
  soHasFreeNumVar_false_of_hasAnyNumVar_false φ (soHasAnyNumVar_of_gt φ hx)

/-- Fresh variable bounds on `SOFormula.hasFreeStrVar` from `strCap`. -/
theorem soHasFreeStrVar_of_strCap_lt {φ : SOFormula} {Z : Nat} (hZ : φ.strCap < Z) :
    φ.hasFreeStrVar Z = false :=
  SOFormula.hasFreeStrVar_false_of_hasStrVar_false φ
    (SOFormula.hasStrVar_of_gt φ (Nat.lt_of_le_of_lt (soMaxStrVar_le_strCap φ) hZ))

/-- Numeric bound propagation for every slot produced by `inSlots Γ Δ` or `outSlots Γ Δ`. -/
theorem slots_maxNumVar_le {Γ Δ : List SOFormula} {p : Bool × SOFormula}
    (hp : p ∈ inSlots Γ Δ ∨ p ∈ outSlots Γ Δ) :
    p.2.maxNumVar ≤ max (maxListNum Γ) (maxListNum Δ) := by
  rcases hp with h | h
  · simp only [inSlots, List.mem_append, List.mem_filterMap] at h
    rcases h with ⟨γ, hγ, heq⟩ | ⟨δ, hδ, heq⟩
    · dsimp only [inLeftSlot] at heq; split_ifs at heq; cases heq
      exact Nat.le_trans (maxNumVar_le_maxListNum hγ) (Nat.le_max_left _ _)
    · dsimp only [inRightSlot] at heq; split_ifs at heq; cases heq
      exact Nat.le_trans (maxNumVar_le_maxListNum hδ) (Nat.le_max_right _ _)
  · simp only [outSlots, List.mem_append, List.mem_filterMap] at h
    rcases h with ⟨δ, hδ, heq⟩ | ⟨γ, hγ, heq⟩
    · dsimp only [outRightSlot] at heq; split_ifs at heq; cases heq
      exact Nat.le_trans (maxNumVar_le_maxListNum hδ) (Nat.le_max_right _ _)
    · dsimp only [outLeftSlot] at heq; split_ifs at heq; cases heq
      exact Nat.le_trans (maxNumVar_le_maxListNum hγ) (Nat.le_max_left _ _)

/-- String-capacity bound propagation for every slot produced by `inSlots Γ Δ` or `outSlots Γ Δ`. -/
theorem slots_strCap_le {Γ Δ : List SOFormula} {p : Bool × SOFormula}
    (hp : p ∈ inSlots Γ Δ ∨ p ∈ outSlots Γ Δ) :
    p.2.strCap ≤ max (maxListStrCap Γ) (maxListStrCap Δ) := by
  rcases hp with h | h
  · simp only [inSlots, List.mem_append, List.mem_filterMap] at h
    rcases h with ⟨γ, hγ, heq⟩ | ⟨δ, hδ, heq⟩
    · dsimp only [inLeftSlot] at heq; split_ifs at heq; cases heq
      exact Nat.le_trans (strCap_le_maxListStrCap hγ) (Nat.le_max_left _ _)
    · dsimp only [inRightSlot] at heq; split_ifs at heq; cases heq
      exact Nat.le_trans (strCap_le_maxListStrCap hδ) (Nat.le_max_right _ _)
  · simp only [outSlots, List.mem_append, List.mem_filterMap] at h
    rcases h with ⟨δ, hδ, heq⟩ | ⟨γ, hγ, heq⟩
    · dsimp only [outRightSlot] at heq; split_ifs at heq; cases heq
      exact Nat.le_trans (strCap_le_maxListStrCap hδ) (Nat.le_max_right _ _)
    · dsimp only [outLeftSlot] at heq; split_ifs at heq; cases heq
      exact Nat.le_trans (strCap_le_maxListStrCap hγ) (Nat.le_max_left _ _)

/-- Every input witness list passes `checkH0` on `ts`. -/
def AllCheckH0 (ρ : Nat → Nat) (σ : Nat → Word) (ts : List (Bool × SOFormula))
    (hs : List HVal0) : Prop :=
  hs.length = ts.length ∧
  ∀ p ∈ ts.zip hs, evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true

/-- Updating a fresh numeric variable above `ts` and `hs` preserves `AllCheckH0`. -/
theorem allCheckH0_updateNum_fresh {ρ : Nat → Nat} {σ : Nat → Word}
    {ts : List (Bool × SOFormula)} {hs : List HVal0} {x v : Nat}
    (hAll : AllCheckH0 ρ σ ts hs)
    (hhx : maxCheckH0Num ts hs < x) :
    AllCheckH0 (updateEnv ρ x v) σ ts hs := by
  refine ⟨hAll.1, fun q hq => ?_⟩
  have hm := hAll.2 q hq
  have hmx : (checkH0 q.1.1 q.1.2 q.2).maxVar < x :=
    Nat.lt_of_le_of_lt (checkH0_maxVar_le_maxCheckH0Num hq) hhx
  rw [evalSymBool0_updateNum_unused_max x v _ ρ σ hmx]
  exact hm

/-- Updating a fresh string variable above `ts` and `hs` preserves `AllCheckH0`. -/
theorem allCheckH0_updateStr_fresh {ρ : Nat → Nat} {σ : Nat → Word}
    {ts : List (Bool × SOFormula)} {hs : List HVal0} {Z : Nat} {w : Word}
    (hAll : AllCheckH0 ρ σ ts hs)
    (hZ : maxCheckH0Str ts hs < Z) :
    AllCheckH0 ρ (updateEnv σ Z w) ts hs := by
  refine ⟨hAll.1, fun q hq => ?_⟩
  have hm := hAll.2 q hq
  have hmZ : (checkH0 q.1.1 q.1.2 q.2).maxStrVar < Z :=
    Nat.lt_of_le_of_lt (checkH0_maxStrVar_le_maxCheckH0Str hq) hZ
  rw [evalSymBool0_updateStr_unused_max Z w _ ρ σ hmZ]
  exact hm

/-- Fresh numeric bound for lifting wrappers off an active formula `φ₀` in sequent `(L, Γ, Δ)`. -/
def freshNSequent (L : List (Nat × NumTerm)) (φ₀ : SOFormula) (Γ Δ : List SOFormula)
    (inTs : List (Bool × SOFormula)) (h : HVal0) (hsSide : List HVal0) : Nat :=
  max (max (maxLenCtxNum L) φ₀.maxNumVar)
    (max (max (maxListNum Γ) (maxListNum Δ))
      (max h.maxVar (max (maxListHVar hsSide) (maxCheckH0Num inTs hsSide)))) + 1

/-- Fresh string bound for lifting wrappers off an active formula `φ₀` in sequent `(L, Γ, Δ)`. -/
def freshSSequent (L : List (Nat × NumTerm)) (φ₀ : SOFormula) (Γ Δ : List SOFormula)
    (inTs : List (Bool × SOFormula)) (h : HVal0) (hsSide : List HVal0) : Nat :=
  max (max (maxLenCtxStr L) φ₀.strCap)
    (max (max (maxListStrCap Γ) (maxListStrCap Δ))
      (max h.maxStrVar (max (maxListHStr hsSide) (maxCheckH0Str inTs hsSide)))) + 1

/-- Specialized `checkH0_liftHVal0Wrappers` for any sequent input/output partition. -/
theorem checkH0_liftHVal0Wrappers_sequent
    (L : List (Nat × NumTerm)) (pol₀ : Bool) (φ₀ : SOFormula)
    (Γ Δ : List SOFormula) (inTs outTs : List (Bool × SOFormula))
    (h : HVal0) (hsSide : List HVal0) (leaf : HVal0 → List HVal0)
    (hns₀ : hasNoStrQuant φ₀ = false)
    (hout_num : ∀ t ∈ outTs, t.2.maxNumVar ≤ max (maxListNum Γ) (maxListNum Δ))
    (hout_cap : ∀ t ∈ outTs, t.2.strCap ≤ max (maxListStrCap Γ) (maxListStrCap Δ))
    (hleaf_len : ∀ h', (leaf h').length = outTs.length)
    (hleaf_ok : ∀ ρ σ h',
      satSOLenCtx ρ σ L → AllCheckH0 ρ σ inTs hsSide →
      (∀ c p q, h' ≠ .ite c p q) → (∀ y n body, h' ≠ .letNum y n body) →
      (∀ y t c body, h' ≠ .letMin y t c body) → (∀ Z g body, h' ≠ .letStr Z g body) →
      evalSymBool0 ρ σ (checkH0 pol₀ φ₀ h') = true →
      ∃ p ∈ outTs.zip (leaf h'), evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hL : satSOLenCtx ρ σ L) (hSide : AllCheckH0 ρ σ inTs hsSide)
    (hcheck : evalSymBool0 ρ σ (checkH0 pol₀ φ₀ h) = true) :
    ∃ p ∈ outTs.zip (liftHVal0Wrappers φ₀
      (freshNSequent L φ₀ Γ Δ inTs h hsSide)
      (freshSSequent L φ₀ Γ Δ inTs h hsSide)
      outTs.length leaf h),
      evalSymBool0 ρ σ (checkH0 p.1.1 p.1.2 p.2) = true := by
  let fN := freshNSequent L φ₀ Γ Δ inTs h hsSide
  let fS := freshSSequent L φ₀ Γ Δ inTs h hsSide
  have hfN_L : ∀ p ∈ L, p.2.maxVar < fN := fun p hp => by
    have hmem : p.2.maxVar ≤ maxLenCtxNum L := le_listMaxNat (List.mem_map_of_mem hp)
    dsimp only [fN, freshNSequent]
    omega
  have hfN_φ : φ₀.maxNumVar < fN := by
    dsimp only [fN, freshNSequent]; omega
  have hfN_h : h.maxVar < fN := by
    dsimp only [fN, freshNSequent]; omega
  have hfN_chk : maxCheckH0Num inTs hsSide < fN := by
    dsimp only [fN, freshNSequent]; omega
  have hfN_gd : max (maxListNum Γ) (maxListNum Δ) < fN := by
    dsimp only [fN, freshNSequent]; omega
  have hfS_L : ∀ p ∈ L, max p.1 (numTermMaxStrVar p.2) < fS := fun p hp => by
    have hmp : max p.1 (numTermMaxStrVar p.2) ≤ maxLenCtxStr L :=
      le_listMaxNat (List.mem_map_of_mem hp)
    dsimp only [fS, freshSSequent]; omega
  have hfS_φ : φ₀.strCap < fS := by
    dsimp only [fS, freshSSequent]; omega
  have hfS_h : h.maxStrVar < fS := by
    dsimp only [fS, freshSSequent]; omega
  have hfS_chk : maxCheckH0Str inTs hsSide < fS := by
    dsimp only [fS, freshSSequent]; omega
  have hfS_gd : max (maxListStrCap Γ) (maxListStrCap Δ) < fS := by
    dsimp only [fS, freshSSequent]; omega
  refine checkH0_liftHVal0Wrappers pol₀ φ₀ fN fS outTs
    (fun ρ' σ' => satSOLenCtx ρ' σ' L ∧ AllCheckH0 ρ' σ' inTs hsSide)
    leaf hns₀ hfN_φ hfS_φ ?_ ?_ ?_ ?_ hleaf_len ?_ h ρ σ hfN_h hfS_h ⟨hL, hSide⟩ hcheck
  · intro t ht x hx
    exact soHasFreeNumVar_of_maxNumVar_lt (Nat.lt_of_le_of_lt (hout_num t ht) (Nat.lt_of_lt_of_le hfN_gd hx))
  · intro t ht Z hZ
    exact soHasFreeStrVar_of_strCap_lt (Nat.lt_of_le_of_lt (hout_cap t ht) (Nat.lt_of_lt_of_le hfS_gd hZ))
  · intro ρ' σ' x v hx ⟨hL', hS'⟩
    refine ⟨?_, allCheckH0_updateNum_fresh hS' (Nat.lt_of_lt_of_le hfN_chk hx)⟩
    intro p hp
    rw [SecondOrderPSpaceExpArith.eval_update_fresh x v ρ' σ' p.2 (Nat.lt_of_lt_of_le (hfN_L p hp) hx)]
    exact hL' p hp
  · intro ρ' σ' Z w hZ ⟨hL', hS'⟩
    refine ⟨?_, allCheckH0_updateStr_fresh hS' (Nat.lt_of_lt_of_le hfS_chk hZ)⟩
    intro p hp
    have hlt1 := hfS_L p hp
    have hne' : p.1 ≠ Z := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hlt1) hZ)
    have hhas' : p.2.hasStrVar Z = false :=
      numTerm_hasStrVar_of_gt p.2 (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hlt1) hZ)
    rw [updateEnv_ne σ' w hne', SecondOrderPSpaceExpArith.eval_updateStr_unused Z w ρ' σ' p.2 hhas']
    exact hL' p hp
  · intro ρ' σ' h' ⟨hL', hS'⟩ hn1 hn2 hn3 hn4 hc
    exact hleaf_ok ρ' σ' h' hL' hS' hn1 hn2 hn3 hn4 hc

/-! ## Section 2: Constructive `V⁰` Witness Extraction & General Witnessing -/

/-- Contract two adjacent witnesses at indices `k` and `k + 1` using `mergeSame`. -/
def contractAt (k : Nat) (pol : Bool) (φ : SOFormula) (ws : List HVal0) : List HVal0 :=
  ws.take k ++ mergeSame pol φ (ws.getD k .unit) (ws.getD (k + 1) .unit) :: ws.drop (k + 2)

/-- Replace a single witness at index `k`. -/
def replaceAt (k : Nat) (w : HVal0) (ws : List HVal0) : List HVal0 :=
  ws.take k ++ w :: ws.drop (k + 1)

/-- Replace two adjacent witnesses at indices `k, k + 1` with a single combined witness `w`. -/
def replaceTwoAt (k : Nat) (w : HVal0) (ws : List HVal0) : List HVal0 :=
  ws.take k ++ w :: ws.drop (k + 2)

/-- Length of `contractAt k pol φ ws` when `k + 1 < ws.length`. -/
theorem contractAt_length (k : Nat) (pol : Bool) (φ : SOFormula) (ws : List HVal0)
    (hk : k + 1 < ws.length) :
    (contractAt k pol φ ws).length = ws.length - 1 := by
  dsimp only [contractAt]
  rw [List.length_append, List.length_cons, List.length_take, List.length_drop,
    Nat.min_eq_left (by omega)]
  omega

/-- Length of `replaceAt k w ws` when `k < ws.length`. -/
theorem replaceAt_length (k : Nat) (w : HVal0) (ws : List HVal0) (hk : k < ws.length) :
    (replaceAt k w ws).length = ws.length := by
  dsimp only [replaceAt]
  rw [List.length_append, List.length_cons, List.length_take, List.length_drop,
    Nat.min_eq_left (Nat.le_of_lt hk)]
  omega

/-- Length of `replaceTwoAt k w ws` when `k + 1 < ws.length`. -/
theorem replaceTwoAt_length (k : Nat) (w : HVal0) (ws : List HVal0) (hk : k + 1 < ws.length) :
    (replaceTwoAt k w ws).length = ws.length - 1 := by
  dsimp only [replaceTwoAt]
  rw [List.length_append, List.length_cons, List.length_take, List.length_drop,
    Nat.min_eq_left (by omega)]
  omega

/-- Length of `rotateFrom k xs`. -/
theorem rotateFrom_length {α : Type _} :
    ∀ (k : Nat) (xs : List α), (rotateFrom k xs).length = xs.length
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, x :: xs => by
      dsimp only [rotateFrom]
      have ih := rotateFrom_length k xs
      cases h : rotateFrom k xs with
      | nil => simp only [h, List.length_nil] at ih; simp [← ih]
      | cons y ys => simp only [h, List.length_cons] at ih ⊢; omega

/-- Max numeric variable bound on the term returned by `elimNum0`. -/
theorem elimNum0_maxVar_le (h : HVal0) :
    (elimNum0 h).1.maxVar ≤ h.maxVar ∧ (elimNum0 h).2.maxVar ≤ h.maxVar := by
  cases h <;> simp [elimNum0, HVal0.maxVar, SymNum0.maxVar, NumTerm.maxVar]

/-- Max string variable bound on the string expression returned by `elimStr0`. -/
theorem elimStr0_maxStrVar_le (h : HVal0) :
    (elimStr0 h).1.maxStrVar ≤ h.maxStrVar ∧ (elimStr0 h).2.maxStrVar ≤ h.maxStrVar := by
  cases h with
  | str g r => exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  | unit | pair _ _ | num _ _ | ite _ _ _ | letNum _ _ _ | letMin _ _ _ _
  | letStr _ _ _ | lamBAll _ _ =>
      simp [elimStr0, HVal0.maxStrVar, SymStr0.maxStrVar, copyStr0, strDefMaxStrVar,
        numTermMaxStrVar, sigmaB0MaxStrVar]

/-- `AllSigmaOrPiB` preserves conjunction elimination (`Γ₁ ++ Γ₂` and `cons`). -/
theorem allSigmaOrPiB_hd {i : Nat} {φ : SOFormula} {Γ : List SOFormula} :
    AllSigmaOrPiB i (φ :: Γ) = true ↔ IsSigmaOrPiB i φ = true ∧ AllSigmaOrPiB i Γ = true := by
  simp [AllSigmaOrPiB, List.all_cons, Bool.and_eq_true]

/-- `AllSigmaOrPiB` across list append. -/
theorem allSigmaOrPiB_append {i : Nat} {Γ₁ Γ₂ : List SOFormula} :
    AllSigmaOrPiB i (Γ₁ ++ Γ₂) = true ↔ AllSigmaOrPiB i Γ₁ = true ∧ AllSigmaOrPiB i Γ₂ = true := by
  simp [AllSigmaOrPiB, List.all_append, Bool.and_eq_true]

/-- Mapping `.s0` yields `AllSigmaOrPiB i`. -/
theorem allSigmaOrPiB_map_s0 (i : Nat) :
    ∀ Γ : List SigmaB0Form, AllSigmaOrPiB i (Γ.map .s0) = true
  | [] => rfl
  | φ :: Γ => by
      simp only [List.map_cons, allSigmaOrPiB_hd, IsSigmaOrPiB, isSigmaB_s0, Bool.true_or]
      exact ⟨trivial, allSigmaOrPiB_map_s0 i Γ⟩

/-- Total constructive Herbrand witness extractor for arbitrary `ViProof 0 L Γ Δ` derivations,
mapping witnesses for strict `Σ^B_1` left formulas and strict `Π^B_1` right formulas (`inSlots Γ Δ`)
to witnesses for `outSlots Γ Δ`. -/
def vi0_extract :
    {L : List (Nat × NumTerm)} → {Γ Δ : List SOFormula} →
    ViProof 0 L Γ Δ → List HVal0 → List HVal0
  | _, _, _, @ViProof.ofV0 _ _ Γ Δ _, _ =>
      List.replicate (outSlots (Γ.map .s0) (Δ.map .s0)).length .unit
  | _, _, _, @ViProof.ofV0Ext _ _ Γ Δ _, _ =>
      List.replicate (outSlots (Γ.map .s0) (Δ.map .s0)).length .unit
  | _, _, _, @ViProof.ax _ _ φ, hsIn =>
      if isStrictSigmaB1 φ || isStrictPiB1 φ then [hsIn.headD .unit] else [.unit, .unit]
  | _, _, _, @ViProof.lenAx _ _ Γ Δ X t _, _ =>
      List.replicate (outSlots Γ (.s0 (.eq (.len X) t) :: Δ)).length .unit
  | _, _, _, @ViProof.weakLen _ _ _ _ _ d, hsIn => vi0_extract d hsIn
  | _, _, _, @ViProof.weakL _ _ _ Δ φ d, hsIn =>
      if isStrictSigmaB1 φ then vi0_extract d (hsIn.drop 1)
      else insertAt (Δ.filterMap outRightSlot).length .unit (vi0_extract d hsIn)
  | _, _, _, @ViProof.weakR _ _ Γ _ φ d, hsIn =>
      if isStrictPiB1 φ then vi0_extract d (removeAt (Γ.filterMap inLeftSlot).length hsIn)
      else .unit :: vi0_extract d hsIn
  | _, _, _, @ViProof.contrL _ _ _ Δ φ d, hsIn =>
      if isStrictSigmaB1 φ then vi0_extract d (hsIn.headD .unit :: hsIn)
      else contractAt (Δ.filterMap outRightSlot).length false φ (vi0_extract d hsIn)
  | _, _, _, @ViProof.contrR _ _ Γ _ φ d, hsIn =>
      if isStrictPiB1 φ then
        let k := (Γ.filterMap inLeftSlot).length
        vi0_extract d (insertAt k (hsIn.getD k .unit) hsIn)
      else contractAt 0 true φ (vi0_extract d hsIn)
  | _, _, _, @ViProof.exchL _ _ Γ₁ _ Δ φ ψ d, hsIn =>
      if isStrictSigmaB1 φ && isStrictSigmaB1 ψ then
        vi0_extract d (listSwapAt (Γ₁.filterMap inLeftSlot).length hsIn)
      else if !isStrictSigmaB1 φ && !isStrictSigmaB1 ψ then
        listSwapAt ((Δ.filterMap outRightSlot).length + (Γ₁.filterMap outLeftSlot).length)
          (vi0_extract d hsIn)
      else vi0_extract d hsIn
  | _, _, _, @ViProof.exchR _ _ Γ Δ₁ _ φ ψ d, hsIn =>
      if isStrictPiB1 φ && isStrictPiB1 ψ then
        vi0_extract d (listSwapAt ((Γ.filterMap inLeftSlot).length + (Δ₁.filterMap inRightSlot).length) hsIn)
      else if !isStrictPiB1 φ && !isStrictPiB1 ψ then
        listSwapAt (Δ₁.filterMap outRightSlot).length (vi0_extract d hsIn)
      else vi0_extract d hsIn
  | _, _, _, @ViProof.s0LiftL _ _ _ _ _ _ _ d, hsIn => vi0_extract d hsIn
  | _, _, _, @ViProof.s0UnliftL _ _ _ _ _ _ _ d, hsIn => vi0_extract d hsIn
  | _, _, _, @ViProof.s0LiftR _ _ _ _ _ _ _ d, hsIn => vi0_extract d hsIn
  | _, _, _, @ViProof.s0UnliftR _ _ _ _ _ _ _ d, hsIn => vi0_extract d hsIn
  | _, _, _, @ViProof.negL _ _ Γ Δ φ d, hsIn =>
      if isStrictSigmaB1 (.neg φ) then
        vi0_extract d (rotateFrontTo (Γ.filterMap inLeftSlot).length hsIn)
      else rotateFrontTo (Δ.filterMap outRightSlot).length (vi0_extract d hsIn)
  | _, _, _, @ViProof.negR _ _ Γ Δ φ d, hsIn =>
      if isStrictPiB1 (.neg φ) then
        vi0_extract d (rotateFrom (Γ.filterMap inLeftSlot).length hsIn)
      else rotateFrom (Δ.filterMap outRightSlot).length (vi0_extract d hsIn)
  | _, _, _, @ViProof.andL _ L Γ Δ φ ψ d, hsIn =>
      let outΔLen := (Δ.filterMap outRightSlot).length
      if isStrictSigmaB1 (.and φ ψ) then
        let h := hsIn.headD .unit
        let hsSide := hsIn.drop 1
        let leaf : HVal0 → List HVal0 := fun h₀ =>
          let (hφ, hψ) := elimPair0 h₀
          let hs₁ := if isStrictSigmaB1 ψ then hψ :: hsSide else hsSide
          let hs₂ := if isStrictSigmaB1 φ then hφ :: hs₁ else hs₁
          let ws := vi0_extract d hs₂
          let ws₁ := if isStrictSigmaB1 φ then ws else removeAt outΔLen ws
          if isStrictSigmaB1 ψ then ws₁ else removeAt outΔLen ws₁
        liftHVal0Wrappers (.and φ ψ)
          (freshNSequent L (.and φ ψ) Γ Δ (inSlots Γ Δ) h hsSide)
          (freshSSequent L (.and φ ψ) Γ Δ (inSlots Γ Δ) h hsSide)
          (outSlots (.and φ ψ :: Γ) Δ).length leaf h
      else
        let ws := vi0_extract d hsIn
        let w := if hasNoStrQuant (.and φ ψ) then .unit
                 else .pair (ws.getD outΔLen .unit) (ws.getD (outΔLen + 1) .unit)
        replaceTwoAt outΔLen w ws
  | _, _, _, @ViProof.andR _ L Γ Δ φ ψ d1 d2, hsIn =>
      if isStrictPiB1 (.and φ ψ) then
        let inLLen := (Γ.filterMap inLeftSlot).length
        let h := hsIn.getD inLLen .unit
        let hsSide := removeAt inLLen hsIn
        let inSide := inSlots Γ Δ
        let leaf : HVal0 → List HVal0 := fun h₀ =>
          let (hφ, hψ) := elimPair0 h₀
          let ws₁ :=
            let ws := vi0_extract d1 (if isStrictPiB1 φ then insertAt inLLen hφ hsSide else hsSide)
            if isStrictPiB1 φ then ws else ws.drop 1
          let ws₂ :=
            let ws := vi0_extract d2 (if isStrictPiB1 ψ then insertAt inLLen hψ hsSide else hsSide)
            if isStrictPiB1 ψ then ws else ws.drop 1
          combineTwoBranches (outSlots Γ Δ) ws₁ ws₂
        liftHVal0Wrappers (.and φ ψ)
          (freshNSequent L (.and φ ψ) Γ Δ inSide h hsSide)
          (freshSSequent L (.and φ ψ) Γ Δ inSide h hsSide)
          (outSlots Γ (.and φ ψ :: Δ)).length leaf h
      else
        let ws₁ := vi0_extract d1 hsIn
        let ws₂ := vi0_extract d2 hsIn
        let w := if hasNoStrQuant (.and φ ψ) then .unit
                 else .pair (ws₁.headD .unit) (ws₂.headD .unit)
        w :: combineTwoBranches (outSlots Γ Δ) (ws₁.drop 1) (ws₂.drop 1)
  | _, _, _, @ViProof.orL _ L Γ Δ φ ψ d1 d2, hsIn =>
      let outΔLen := (Δ.filterMap outRightSlot).length
      if isStrictSigmaB1 (.or φ ψ) then
        let h := hsIn.headD .unit
        let hsSide := hsIn.drop 1
        let leaf : HVal0 → List HVal0 := fun h₀ =>
          let (hφ, hψ) := elimPair0 h₀
          let ws₁ :=
            let ws := vi0_extract d1 (if isStrictSigmaB1 φ then hφ :: hsSide else hsSide)
            if isStrictSigmaB1 φ then ws else removeAt outΔLen ws
          let ws₂ :=
            let ws := vi0_extract d2 (if isStrictSigmaB1 ψ then hψ :: hsSide else hsSide)
            if isStrictSigmaB1 ψ then ws else removeAt outΔLen ws
          combineTwoBranches (outSlots Γ Δ) ws₁ ws₂
        liftHVal0Wrappers (.or φ ψ)
          (freshNSequent L (.or φ ψ) Γ Δ (inSlots Γ Δ) h hsSide)
          (freshSSequent L (.or φ ψ) Γ Δ (inSlots Γ Δ) h hsSide)
          (outSlots (.or φ ψ :: Γ) Δ).length leaf h
      else
        let ws₁ := vi0_extract d1 hsIn
        let ws₂ := vi0_extract d2 hsIn
        let w := if hasNoStrQuant (.or φ ψ) then .unit
                 else .pair (ws₁.getD outΔLen .unit) (ws₂.getD outΔLen .unit)
        insertAt outΔLen w
          (combineTwoBranches (outSlots Γ Δ) (removeAt outΔLen ws₁) (removeAt outΔLen ws₂))
  | _, _, _, @ViProof.orR _ L Γ Δ φ ψ d, hsIn =>
      if isStrictPiB1 (.or φ ψ) then
        let inLLen := (Γ.filterMap inLeftSlot).length
        let h := hsIn.getD inLLen .unit
        let hsSide := removeAt inLLen hsIn
        let inSide := inSlots Γ Δ
        let leaf : HVal0 → List HVal0 := fun h₀ =>
          let (hφ, hψ) := elimPair0 h₀
          let hs₁ := if isStrictPiB1 ψ then insertAt inLLen hψ hsSide else hsSide
          let hs₂ := if isStrictPiB1 φ then insertAt inLLen hφ hs₁ else hs₁
          let ws := vi0_extract d hs₂
          let ws₁ := if isStrictPiB1 φ then ws else ws.drop 1
          if isStrictPiB1 ψ then ws₁ else ws₁.drop 1
        liftHVal0Wrappers (.or φ ψ)
          (freshNSequent L (.or φ ψ) Γ Δ inSide h hsSide)
          (freshSSequent L (.or φ ψ) Γ Δ inSide h hsSide)
          (outSlots Γ (.or φ ψ :: Δ)).length leaf h
      else
        let ws := vi0_extract d hsIn
        let w := if hasNoStrQuant (.or φ ψ) then .unit
                 else .pair (ws.getD 0 .unit) (ws.getD 1 .unit)
        replaceTwoAt 0 w ws
  | _, _, _, @ViProof.impL _ L Γ Δ φ ψ d1 d2, hsIn =>
      let outΔLen := (Δ.filterMap outRightSlot).length
      if isStrictSigmaB1 (.imp φ ψ) then
        let h := hsIn.headD .unit
        let hsSide := hsIn.drop 1
        let inLLen := (Γ.filterMap inLeftSlot).length
        let leaf : HVal0 → List HVal0 := fun h₀ =>
          let (hφ, hψ) := elimPair0 h₀
          let ws₁ :=
            let ws := vi0_extract d1 (if isStrictPiB1 φ then insertAt inLLen hφ hsSide else hsSide)
            if isStrictPiB1 φ then ws else ws.drop 1
          let ws₂ :=
            let ws := vi0_extract d2 (if isStrictSigmaB1 ψ then hψ :: hsSide else hsSide)
            if isStrictSigmaB1 ψ then ws else removeAt outΔLen ws
          combineTwoBranches (outSlots Γ Δ) ws₁ ws₂
        liftHVal0Wrappers (.imp φ ψ)
          (freshNSequent L (.imp φ ψ) Γ Δ (inSlots Γ Δ) h hsSide)
          (freshSSequent L (.imp φ ψ) Γ Δ (inSlots Γ Δ) h hsSide)
          (outSlots (.imp φ ψ :: Γ) Δ).length leaf h
      else
        let ws₁ := vi0_extract d1 hsIn
        let ws₂ := vi0_extract d2 hsIn
        let w := if hasNoStrQuant (.imp φ ψ) then .unit
                 else .pair (ws₁.headD .unit) (ws₂.getD outΔLen .unit)
        insertAt outΔLen w
          (combineTwoBranches (outSlots Γ Δ) (ws₁.drop 1) (removeAt outΔLen ws₂))
  | _, _, _, @ViProof.impR _ L Γ Δ φ ψ d, hsIn =>
      let outΔLen := (Δ.filterMap outRightSlot).length
      if isStrictPiB1 (.imp φ ψ) then
        let inLLen := (Γ.filterMap inLeftSlot).length
        let h := hsIn.getD inLLen .unit
        let hsSide := removeAt inLLen hsIn
        let inSide := inSlots Γ Δ
        let leaf : HVal0 → List HVal0 := fun h₀ =>
          let (hφ, hψ) := elimPair0 h₀
          let hs₁ := if isStrictSigmaB1 φ then hφ :: hsSide else hsSide
          let inPremL := ((φ :: Γ).filterMap inLeftSlot).length
          let hs₂ := if isStrictPiB1 ψ then insertAt inPremL hψ hs₁ else hs₁
          let ws := vi0_extract d hs₂
          let ws₁ := if isStrictPiB1 ψ then ws else ws.drop 1
          if isStrictSigmaB1 φ then ws₁ else removeAt outΔLen ws₁
        liftHVal0Wrappers (.imp φ ψ)
          (freshNSequent L (.imp φ ψ) Γ Δ inSide h hsSide)
          (freshSSequent L (.imp φ ψ) Γ Δ inSide h hsSide)
          (outSlots Γ (.imp φ ψ :: Δ)).length leaf h
      else
        let ws := vi0_extract d hsIn
        let wψ := ws.getD 0 .unit
        let wφ := ws.getD (1 + outΔLen) .unit
        let w := if hasNoStrQuant (.imp φ ψ) then .unit else .pair wφ wψ
        w :: removeAt outΔLen (ws.drop 1)
  | _, _, _, @ViProof.bAllL _ L Γ Δ x b s φ d, hsIn =>
      let outΔLen := (Δ.filterMap outRightSlot).length
      if isStrictSigmaB1 (.bAll x b φ) then
        let h := hsIn.headD .unit
        let hsSide := hsIn.drop 1
        let leaf : HVal0 → List HVal0 := fun h₀ =>
          insertAt outΔLen .unit (vi0_extract d (elimLamBAllSubst x s φ h₀ :: hsSide))
        liftHVal0Wrappers (.bAll x b φ)
          (freshNSequent L (.bAll x b φ) (.s0 (.lt s b) :: Γ) Δ (inSlots Γ Δ) h hsSide)
          (freshSSequent L (.bAll x b φ) (.s0 (.lt s b) :: Γ) Δ (inSlots Γ Δ) h hsSide)
          (outSlots (.s0 (.lt s b) :: .bAll x b φ :: Γ) Δ).length leaf h
      else
        let ws := vi0_extract d hsIn
        let w := if hasNoStrQuant φ then .unit else wrapNumSubstTerm x s φ (ws.getD outΔLen .unit)
        insertAt outΔLen .unit (replaceAt outΔLen w ws)
  | _, _, _, @ViProof.bAllR _ L Γ Δ x z b φ _ _ _ d, hsIn =>
      let outΔLen := (Δ.filterMap outRightSlot).length
      let inLLen := (Γ.filterMap inLeftSlot).length
      let inTs := inSlots Γ Δ
      if isStrictPiB1 (.bAll x b φ) then
        let h := hsIn.getD inLLen .unit
        let hsSide := removeAt inLLen hsIn
        let leaf : HVal0 → List HVal0 := fun h₀ =>
          let (n, r) := elimNum0 h₀
          let v := max x (max φ.maxNumVar r.maxVar) + 1
          let z' := max z (max v (max h₀.maxVar
            (max (maxListHVar hsSide) (maxCheckH0Num inTs hsSide)))) + 1
          let r' := adaptSubstNumVarSave x v z z' φ r
          let hsSide' := (inTs.zip hsSide).map fun p => adaptInputNumSave p.1.2 z z' p.2
          let wsPrem := vi0_extract d (insertAt inLLen r' hsSide')
          (removeAt outΔLen wsPrem).map (wrapSaveNumVal z z' n)
        liftHVal0Wrappers (.bAll x b φ)
          (freshNSequent L (.bAll x b φ) Γ Δ inTs h hsSide)
          (freshSSequent L (.bAll x b φ) Γ Δ inTs h hsSide)
          (outSlots Γ (.bAll x b φ :: Δ)).length leaf h
      else
        let z' := max z (max (maxListHVar hsIn) (maxCheckH0Num inTs hsIn)) + 1
        let hsIn' := (inTs.zip hsIn).map fun p => adaptInputNumSave p.1.2 z z' p.2
        let wsPrem := vi0_extract d hsIn'
        let wψ := wsPrem.headD .unit
        let wsRest := removeAt outΔLen (wsPrem.drop 1)
        let z'' := max z' (max b.maxVar
          (max (maxCheckH0Num inTs hsIn') (maxCheckH0Num (outSlots Γ Δ) wsRest))) + 1
        let wsWrapped := wsRest.map (wrapSaveNumBind z z' z'')
        let cond := disjCheck0 (outSlots Γ Δ) wsWrapped
        let wOut := if hasNoStrQuant φ then .unit else .letNum z' (.term (.var z)) (.lamBAll z wψ)
        wOut :: wsRest.map fun w => .letMin z'' b cond (wrapSaveNumBind z z' z'' w)
  | _, _, _, @ViProof.bExL _ L Γ Δ x z b φ _ _ _ d, hsIn =>
      let outΔLen := (Δ.filterMap outRightSlot).length
      let inTs := inSlots Γ Δ
      if isStrictSigmaB1 (.bEx x b φ) then
        let h := hsIn.headD .unit
        let hsSide := hsIn.drop 1
        let leaf : HVal0 → List HVal0 := fun h₀ =>
          let (n, r) := elimNum0 h₀
          let v := max x (max φ.maxNumVar r.maxVar) + 1
          let z' := max z (max v (max h₀.maxVar
            (max (maxListHVar hsSide) (maxCheckH0Num inTs hsSide)))) + 1
          let r' := adaptSubstNumVarSave x v z z' φ r
          let hsSide' := (inTs.zip hsSide).map fun p => adaptInputNumSave p.1.2 z z' p.2
          let wsPrem := vi0_extract d (r' :: hsSide')
          (removeAt outΔLen wsPrem).map (wrapSaveNumVal z z' n)
        liftHVal0Wrappers (.bEx x b φ)
          (freshNSequent L (.bEx x b φ) Γ Δ inTs h hsSide)
          (freshSSequent L (.bEx x b φ) Γ Δ inTs h hsSide)
          (outSlots (.bEx x b φ :: Γ) Δ).length leaf h
      else
        let z' := max z (max (maxListHVar hsIn) (maxCheckH0Num inTs hsIn)) + 1
        let hsIn' := (inTs.zip hsIn).map fun p => adaptInputNumSave p.1.2 z z' p.2
        let wsPrem := vi0_extract d hsIn'
        let wφ := wsPrem.getD (outΔLen + 1) .unit
        let wsRest := removeAt outΔLen (removeAt outΔLen wsPrem)
        let z'' := max z' (max b.maxVar
          (max (maxCheckH0Num inTs hsIn') (maxCheckH0Num (outSlots Γ Δ) wsRest))) + 1
        let wsWrapped := wsRest.map (wrapSaveNumBind z z' z'')
        let cond := disjCheck0 (outSlots Γ Δ) wsWrapped
        let wOut := if hasNoStrQuant φ then .unit else .letNum z' (.term (.var z)) (.lamBAll z wφ)
        insertAt outΔLen wOut
          (wsRest.map fun w => .letMin z'' b cond (wrapSaveNumBind z z' z'' w))
  | _, _, _, @ViProof.bExR _ L Γ Δ x b s φ d, hsIn =>
      let outΔLen := (Δ.filterMap outRightSlot).length
      if isStrictPiB1 (.bEx x b φ) then
        let inLLen := (Γ.filterMap inLeftSlot).length
        let h := hsIn.getD inLLen .unit
        let hsSide := removeAt inLLen hsIn
        let inSide := inSlots Γ Δ
        let leaf : HVal0 → List HVal0 := fun h₀ =>
          insertAt outΔLen .unit (vi0_extract d (insertAt inLLen (elimLamBAllSubst x s φ h₀) hsSide))
        liftHVal0Wrappers (.bEx x b φ)
          (freshNSequent L (.bEx x b φ) (.s0 (.lt s b) :: Γ) Δ inSide h hsSide)
          (freshSSequent L (.bEx x b φ) (.s0 (.lt s b) :: Γ) Δ inSide h hsSide)
          (outSlots (.s0 (.lt s b) :: Γ) (.bEx x b φ :: Δ)).length leaf h
      else
        let ws := vi0_extract d hsIn
        let w := if hasNoStrQuant φ then .unit else wrapNumSubstTerm x s φ (ws.headD .unit)
        insertAt (1 + outΔLen) .unit (w :: ws.drop 1)
  | _, _, _, @ViProof.exStrR _ _ _ _ Y t φ F _ d, hsIn =>
      let ws := vi0_extract d hsIn
      wrapSubstStr Y t φ F (ws.headD .unit) :: ws.drop 1
  | _, _, _, @ViProof.exStrRename _ _ _ _ Y Z t φ _ _ d, hsIn =>
      let ws := vi0_extract d hsIn
      wrapRenameStr Y Z t φ (ws.headD .unit) :: ws.drop 1
  | _, _, _, @ViProof.exStrL _ L Γ Δ Y Z t φ _ _ _ _ _ d, hsIn =>
      let outΔLen := (Δ.filterMap outRightSlot).length
      let h := hsIn.headD .unit
      let hsSide := hsIn.drop 1
      let inSide := inSlots Γ Δ
      let leaf : HVal0 → List HVal0 := fun h₀ =>
        let (g, r) := elimStr0 h₀
        let Z' := max Z (max Y (max (max (maxLenCtxStr L) (numTermMaxStrVar t))
          (max φ.strCap (max (maxListStrCap Γ) (max (maxListStrCap Δ)
            (max h₀.maxStrVar (max r.maxStrVar
              (max (maxListHStr hsSide) (maxCheckH0Str inSide hsSide))))))))) + 1
        let r' := adaptRenameStrSave φ Y Z Z' r
        let hsSide' := (inSide.zip hsSide).map fun p => adaptInputStrSave p.1.2 Z Z' p.2
        let wsPrem := vi0_extract d
          (if isStrictSigmaB1 (φ.renameStr Y Z) then r' :: hsSide' else hsSide')
        let wsRest :=
          if isStrictSigmaB1 (φ.renameStr Y Z) then wsPrem else removeAt outΔLen wsPrem
        wsRest.map (wrapSaveStrVal Z Z' g)
      liftHVal0Wrappers (.exStr Y t φ)
        (freshNSequent L (.exStr Y t φ) Γ Δ inSide h hsSide)
        (freshSSequent L (.exStr Y t φ) Γ Δ inSide h hsSide)
        (outSlots (.exStr Y t φ :: Γ) Δ).length leaf h
  | _, _, _, @ViProof.allStrL _ _ _ Δ Y t φ F _ d, hsIn =>
      let outΔLen := (Δ.filterMap outRightSlot).length
      let ws := vi0_extract d hsIn
      replaceAt outΔLen (wrapSubstStr Y t φ F (ws.getD outΔLen .unit)) ws
  | _, _, _, @ViProof.allStrRename _ _ _ Δ Y Z t φ _ _ d, hsIn =>
      let outΔLen := (Δ.filterMap outRightSlot).length
      let ws := vi0_extract d hsIn
      replaceAt outΔLen (wrapRenameStr Y Z t φ (ws.getD outΔLen .unit)) ws
  | _, _, _, @ViProof.allStrR _ L Γ Δ Y Z t φ _ _ _ _ _ d, hsIn =>
      let inLLen := (Γ.filterMap inLeftSlot).length
      let h := hsIn.getD inLLen .unit
      let hsSide := removeAt inLLen hsIn
      let inSide := inSlots Γ Δ
      let leaf : HVal0 → List HVal0 := fun h₀ =>
        let (g, r) := elimStr0 h₀
        let Z' := max Z (max Y (max (max (maxLenCtxStr L) (numTermMaxStrVar t))
          (max φ.strCap (max (maxListStrCap Γ) (max (maxListStrCap Δ)
            (max h₀.maxStrVar (max r.maxStrVar
              (max (maxListHStr hsSide) (maxCheckH0Str inSide hsSide))))))))) + 1
        let r' := adaptRenameStrSave φ Y Z Z' r
        let hsSide' := (inSide.zip hsSide).map fun p => adaptInputStrSave p.1.2 Z Z' p.2
        let hsPrem := if isStrictPiB1 (φ.renameStr Y Z) then insertAt inLLen r' hsSide' else hsSide'
        let wsPrem := vi0_extract d hsPrem
        let wsRest := if isStrictPiB1 (φ.renameStr Y Z) then wsPrem else wsPrem.drop 1
        wsRest.map (wrapSaveStrVal Z Z' g)
      liftHVal0Wrappers (.allStr Y t φ)
        (freshNSequent L (.allStr Y t φ) Γ Δ inSide h hsSide)
        (freshSSequent L (.allStr Y t φ) Γ Δ inSide h hsSide)
        (outSlots Γ (.allStr Y t φ :: Δ)).length leaf h
  | _, _, _, @ViProof.comp _ _ Γ Δ _ t ψ x _ _ _, _ =>
      .str (.ofDef ⟨t, x, ψ⟩) .unit :: List.replicate (outSlots Γ Δ).length .unit
  | _, _, _, @ViProof.cut _ _ Γ Δ φ _ d1 d2, hsIn =>
      if isStrictSigmaB1 φ then
        let ws₁ := vi0_extract d1 hsIn
        let ws₂ := vi0_extract d2 (ws₁.headD .unit :: hsIn)
        combineTwoBranches (outSlots Γ Δ) (ws₁.drop 1) ws₂
      else if isStrictPiB1 φ then
        let outΔLen := (Δ.filterMap outRightSlot).length
        let inLLen := (Γ.filterMap inLeftSlot).length
        let ws₂ := vi0_extract d2 hsIn
        let ws₁ := vi0_extract d1 (insertAt inLLen (ws₂.getD outΔLen .unit) hsIn)
        combineTwoBranches (outSlots Γ Δ) (removeAt outΔLen ws₂) ws₁
      else
        let outΔLen := (Δ.filterMap outRightSlot).length
        let ws₁ := vi0_extract d1 hsIn
        let ws₂ := vi0_extract d2 hsIn
        combineTwoBranches (outSlots Γ Δ) (ws₁.drop 1) (removeAt outΔLen ws₂)
  | _, _, _, @ViProof.ind _ _ Γ Δ x t φ _ _ _ _ dBase dStep, hsIn =>
      let outΔLen := (Δ.filterMap outRightSlot).length
      let inTs := inSlots Γ Δ
      let x' := max (max x (max t.maxVar φ.maxNumVar))
        (max (max (maxListNum Γ) (maxListNum Δ))
          (max (maxListHVar hsIn) (maxCheckH0Num inTs hsIn))) + 1
      let hsIn' := (inTs.zip hsIn).map fun p => adaptInputNumSave p.1.2 x x' p.2
      let wsBase := (vi0_extract dBase hsIn).drop 1
      let wsStep := removeAt outΔLen (removeAt outΔLen ((vi0_extract dStep hsIn').drop 1))
      let cond₀ : SymBool0 := .not (.form (φ.substNum x .zero).toSigmaB0)
      let condStep : SymBool0 := .and (.form φ.toSigmaB0)
        (.not (.form (φ.substNum x (.add (.var x) .one)).toSigmaB0))
      let wsComb := List.zipWith (fun wB wS =>
        .ite cond₀ wB (.letNum x' (.term (.var x)) (.letMin x t condStep wS))) wsBase wsStep
      .unit :: wsComb

/-- Split a list matching `(a ++ b).length` into matching prefix and suffix. -/
theorem list_split_two {α β : Type _} (a b : List α) (ws : List β)
    (h : ws.length = (a ++ b).length) :
    ∃ ws₁ ws₂, ws = ws₁ ++ ws₂ ∧ ws₁.length = a.length ∧ ws₂.length = b.length := by
  refine ⟨ws.take a.length, ws.drop a.length, (List.take_append_drop a.length ws).symm, ?_, ?_⟩
  · rw [List.length_take, h, List.length_append]; omega
  · rw [List.length_drop, h, List.length_append]; omega

/-- Split a list matching `(a ++ x :: b).length` into `ws₁ ++ w :: ws₂`. -/
theorem list_split_cons {α β : Type _} (a : List α) (x : α) (b : List α) (ws : List β)
    (h : ws.length = (a ++ x :: b).length) :
    ∃ ws₁ w ws₂, ws = ws₁ ++ w :: ws₂ ∧ ws₁.length = a.length ∧ ws₂.length = b.length := by
  have h1 : ws.length = (a ++ (x :: b)).length := h
  obtain ⟨ws₁, rest, rfl, hlen₁, hlenR⟩ := list_split_two a (x :: b) ws h1
  cases rest with
  | nil => simp at hlenR
  | cons w ws₂ =>
      exact ⟨ws₁, w, ws₂, rfl, hlen₁, Nat.succ.inj hlenR⟩

/-- Split a list matching `(a ++ x :: y :: b).length` into `ws₁ ++ w₁ :: w₂ :: ws₂`. -/
theorem list_split_cons2 {α β : Type _} (a : List α) (x y : α) (b : List α) (ws : List β)
    (h : ws.length = (a ++ x :: y :: b).length) :
    ∃ ws₁ w₁ w₂ ws₂, ws = ws₁ ++ w₁ :: w₂ :: ws₂ ∧ ws₁.length = a.length ∧ ws₂.length = b.length := by
  obtain ⟨ws₁, w₁, rest, rfl, hlen₁, hlenR⟩ := list_split_cons a x (y :: b) ws h
  cases rest with
  | nil => simp at hlenR
  | cons w₂ ws₂ =>
      exact ⟨ws₁, w₁, w₂, ws₂, rfl, hlen₁, Nat.succ.inj hlenR⟩

/-- Action of `contractAt a.length` on `a ++ w₁ :: w₂ :: b`. -/
theorem contractAt_append (pol : Bool) (φ : SOFormula) (a : List HVal0) (w₁ w₂ : HVal0)
    (b : List HVal0) :
    contractAt a.length pol φ (a ++ w₁ :: w₂ :: b) = a ++ mergeSame pol φ w₁ w₂ :: b := by
  dsimp only [contractAt]
  rw [List.take_left' rfl, getD_append_right w₁ .unit a (w₂ :: b)]
  have h1 : (a ++ w₁ :: w₂ :: b).getD (a.length + 1) .unit = w₂ := by
    have h0 := getD_append_right w₂ .unit (a ++ [w₁]) b
    simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
      List.singleton_append] at h0
    exact h0
  have h2 : List.drop (a.length + 2) (a ++ w₁ :: w₂ :: b) = b := by
    have ha : (a ++ [w₁, w₂]).length = a.length + 2 := by simp
    rw [← ha]
    have heq : a ++ w₁ :: w₂ :: b = (a ++ [w₁, w₂]) ++ b := by simp [List.append_assoc]
    rw [heq, List.drop_left' rfl]
  rw [h1, h2]

/-- Action of `replaceAt a.length` on `a ++ w :: b`. -/
theorem replaceAt_append (w' : HVal0) (a : List HVal0) (w : HVal0) (b : List HVal0) :
    replaceAt a.length w' (a ++ w :: b) = a ++ w' :: b := by
  dsimp only [replaceAt]
  rw [List.take_left' rfl]
  have ha : (a ++ [w]).length = a.length + 1 := by simp
  have heq : a ++ w :: b = (a ++ [w]) ++ b := by simp
  rw [← ha, heq, List.drop_left' rfl]

/-- Action of `replaceTwoAt a.length` on `a ++ w₁ :: w₂ :: b`. -/
theorem replaceTwoAt_append (w' : HVal0) (a : List HVal0) (w₁ w₂ : HVal0) (b : List HVal0) :
    replaceTwoAt a.length w' (a ++ w₁ :: w₂ :: b) = a ++ w' :: b := by
  dsimp only [replaceTwoAt]
  rw [List.take_left' rfl]
  have ha : (a ++ [w₁, w₂]).length = a.length + 2 := by simp
  have heq : a ++ w₁ :: w₂ :: b = (a ++ [w₁, w₂]) ++ b := by simp
  rw [← ha, heq, List.drop_left' rfl]

/-- Number-term substitution preserves absence of string quantifiers. -/
@[simp] theorem hasNoStrQuant_substNum (x : Nat) (s : NumTerm) (φ : SOFormula) :
    hasNoStrQuant (φ.substNum x s) = hasNoStrQuant φ :=
  isSigmaB_substNum 0 x s φ

/-- Any `Π^B_1` formula cannot be strictly `Σ^B_1`. -/
theorem isStrictSigmaB1_false_of_isPiB1 {φ : SOFormula} (h : IsPiB 1 φ = true) :
    isStrictSigmaB1 φ = false := by
  by_cases hs : isStrictSigmaB1 φ = true
  · have hp := strictSigma_not_strictPi hs
    have hns : hasNoStrQuant φ = false := by
      simp only [isStrictSigmaB1, Bool.and_eq_true, Bool.not_eq_true'] at hs; exact hs.2
    simp [isStrictPiB1, h, hns] at hp
  · exact Bool.eq_false_iff.mpr hs

/-- Any `Σ^B_1` formula cannot be strictly `Π^B_1`. -/
theorem isStrictPiB1_false_of_isSigmaB1 {φ : SOFormula} (h : IsSigmaB 1 φ = true) :
    isStrictPiB1 φ = false := by
  by_cases hp : isStrictPiB1 φ = true
  · have hns : hasNoStrQuant φ = false := by
      simp only [isStrictPiB1, Bool.and_eq_true, Bool.not_eq_true'] at hp; exact hp.2
    have hsp := strictSigma_not_strictPi (by simp [isStrictSigmaB1, h, hns] : isStrictSigmaB1 φ = true)
    rw [hp] at hsp; cases hsp
  · exact Bool.eq_false_iff.mpr hp

/-- Unfolding `outLeftSlot` across a cons-headed antecedent list. -/
@[simp] theorem filterMap_outLeftSlot_cons (φ : SOFormula) (Γ : List SOFormula) :
    (φ :: Γ).filterMap outLeftSlot =
      (if isStrictSigmaB1 φ then [] else [(false, φ)]) ++ Γ.filterMap outLeftSlot := by
  simp only [List.filterMap_cons, outLeftSlot]; split_ifs <;> simp

/-- Unfolding `outRightSlot` across a cons-headed succedent list. -/
@[simp] theorem filterMap_outRightSlot_cons (φ : SOFormula) (Δ : List SOFormula) :
    (φ :: Δ).filterMap outRightSlot =
      (if isStrictPiB1 φ then [] else [(true, φ)]) ++ Δ.filterMap outRightSlot := by
  simp only [List.filterMap_cons, outRightSlot]; split_ifs <;> simp

/-- Unfolding `inSlots` when prepending a formula to the antecedent `Γ`. -/
@[simp] theorem inSlots_cons_left (φ : SOFormula) (Γ Δ : List SOFormula) :
    inSlots (φ :: Γ) Δ = (if isStrictSigmaB1 φ then [(true, φ)] else []) ++ inSlots Γ Δ := by
  simp only [inSlots, List.filterMap_cons, inLeftSlot]
  split_ifs <;> simp

/-- Unfolding `inSlots` when prepending a formula to the succedent `Δ`. -/
@[simp] theorem inSlots_cons_right (φ : SOFormula) (Γ Δ : List SOFormula) :
    inSlots Γ (φ :: Δ) =
      Γ.filterMap inLeftSlot ++ (if isStrictPiB1 φ then [(false, φ)] else []) ++
        Δ.filterMap inRightSlot := by
  simp only [inSlots, List.filterMap_cons, inRightSlot]
  split_ifs <;> simp [List.append_assoc]

/-- Unfolding `outSlots` when prepending a formula to the succedent `Δ`. -/
@[simp] theorem outSlots_cons_right (φ : SOFormula) (Γ Δ : List SOFormula) :
    outSlots Γ (φ :: Δ) = (if isStrictPiB1 φ then [] else [(true, φ)]) ++ outSlots Γ Δ := by
  simp only [outSlots, List.filterMap_cons, outRightSlot]
  split_ifs <;> simp

/-- Unfolding `outSlots` when prepending a formula to the antecedent `Γ`. -/
@[simp] theorem outSlots_cons_left (φ : SOFormula) (Γ Δ : List SOFormula) :
    outSlots (φ :: Γ) Δ =
      Δ.filterMap outRightSlot ++ (if isStrictSigmaB1 φ then [] else [(false, φ)]) ++
        Γ.filterMap outLeftSlot := by
  simp only [outSlots, List.filterMap_cons, outLeftSlot]
  split_ifs <;> simp [List.append_assoc]

/-- Exact output-list length invariant for `vi0_extract` on all `IsSigmaOrPiB 1` sequents. -/
theorem vi0_extract_length :
    {L : List (Nat × NumTerm)} → {Γ Δ : List SOFormula} →
    (π : ViProof 0 L Γ Δ) →
    AllSigmaOrPiB 1 Γ = true → AllSigmaOrPiB 1 Δ = true →
    ∀ (hsIn : List HVal0), (vi0_extract π hsIn).length = (outSlots Γ Δ).length
  | _, _, _, @ViProof.ofV0 _ _ _ _ _, _, _, _ => by simp [vi0_extract]
  | _, _, _, @ViProof.ofV0Ext _ _ _ _ _, _, _, _ => by simp [vi0_extract]
  | _, _, _, @ViProof.ax _ _ φ, _, _, hsIn => by
      dsimp only [vi0_extract, outSlots, List.filterMap_cons, List.filterMap_nil,
        outRightSlot, outLeftSlot]
      by_cases hs : isStrictSigmaB1 φ = true
      · have hp := strictSigma_not_strictPi hs
        simp [hs, hp]
      · simp only [Bool.not_eq_true] at hs
        cases hp : isStrictPiB1 φ <;> simp [hs, hp]
  | _, _, _, @ViProof.lenAx _ _ _ _ _ _ _, _, _, _ => by simp [vi0_extract]
  | _, _, _, @ViProof.weakLen _ _ _ _ _ d, hΓ, hΔ, hsIn => by
      dsimp only [vi0_extract]; exact vi0_extract_length d hΓ hΔ hsIn
  | _, _, _, @ViProof.weakL _ _ Γ Δ φ d, hΓ, hΔ, hsIn => by
      obtain ⟨_, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      dsimp only [vi0_extract]
      by_cases hs : isStrictSigmaB1 φ = true
      · simp only [hs, ↓reduceIte]
        rw [vi0_extract_length d hΓ' hΔ _]
        simp [outSlots, hs]
      · have hsf : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr hs
        simp only [hsf, Bool.false_eq_true, ↓reduceIte, outSlots_cons_left, List.append_assoc]
        have hlen := vi0_extract_length d hΓ' hΔ hsIn
        rw [insertAt_length _ _ _ (by rw [hlen]; simp [outSlots]), hlen]
        simp [outSlots]; omega
  | _, _, _, @ViProof.weakR _ _ Γ Δ φ d, hΓ, hΔ, hsIn => by
      obtain ⟨_, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      dsimp only [vi0_extract]
      by_cases hp : isStrictPiB1 φ = true
      · simp only [hp, ↓reduceIte]
        rw [vi0_extract_length d hΓ hΔ' _]
        simp [outSlots, hp]
      · have hpf : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr hp
        simp [hpf, vi0_extract_length d hΓ hΔ' hsIn]
  | _, _, _, @ViProof.contrL _ _ Γ Δ φ d, hΓ, hΔ, hsIn => by
      obtain ⟨hφ, _⟩ := allSigmaOrPiB_hd.mp hΓ
      have hΓ'' : AllSigmaOrPiB 1 (φ :: φ :: Γ) = true := allSigmaOrPiB_hd.mpr ⟨hφ, hΓ⟩
      dsimp only [vi0_extract]
      by_cases hs : isStrictSigmaB1 φ = true
      · simp only [hs, ↓reduceIte]
        rw [vi0_extract_length d hΓ'' hΔ _]
        simp [outSlots, hs]
      · have hsf : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr hs
        simp only [hsf, Bool.false_eq_true, ↓reduceIte, outSlots, filterMap_outLeftSlot_cons,
          List.nil_append, List.singleton_append, List.append_assoc, List.length_append,
          List.length_cons]
        have hlen := vi0_extract_length d hΓ'' hΔ hsIn
        simp only [outSlots, hsf, Bool.false_eq_true, ↓reduceIte, filterMap_outLeftSlot_cons,
          List.nil_append, List.singleton_append, List.append_assoc, List.length_append,
          List.length_cons] at hlen
        rw [contractAt_length _ _ _ _ (by omega), hlen]
        omega
  | _, _, _, @ViProof.contrR _ _ Γ Δ φ d, hΓ, hΔ, hsIn => by
      obtain ⟨hφ, _⟩ := allSigmaOrPiB_hd.mp hΔ
      have hΔ'' : AllSigmaOrPiB 1 (φ :: φ :: Δ) = true := allSigmaOrPiB_hd.mpr ⟨hφ, hΔ⟩
      dsimp only [vi0_extract]
      by_cases hp : isStrictPiB1 φ = true
      · simp only [hp, ↓reduceIte]
        rw [vi0_extract_length d hΓ hΔ'' _]
        simp [outSlots, hp]
      · have hpf : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr hp
        have hlen := vi0_extract_length d hΓ hΔ'' hsIn
        simp only [outSlots, hpf, Bool.false_eq_true, ↓reduceIte, filterMap_outRightSlot_cons,
          List.nil_append, List.singleton_append, List.length_cons, List.length_append] at hlen
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        rw [contractAt_length _ _ _ _ (by omega), hlen]
        simp only [outSlots, hpf, Bool.false_eq_true, ↓reduceIte, filterMap_outRightSlot_cons,
          List.nil_append, List.singleton_append, List.length_cons, List.length_append]; omega
  | _, _, _, @ViProof.exchL _ _ Γ₁ Γ₂ Δ φ ψ d, hΓ, hΔ, hsIn => by
      simp only [allSigmaOrPiB_append, allSigmaOrPiB_hd] at hΓ
      rcases hΓ with ⟨hΓ₁, hψ, hφ, hΓ₂⟩
      have hΓp : AllSigmaOrPiB 1 (Γ₁ ++ φ :: ψ :: Γ₂) = true :=
        allSigmaOrPiB_append.mpr ⟨hΓ₁, allSigmaOrPiB_hd.mpr ⟨hφ, allSigmaOrPiB_hd.mpr ⟨hψ, hΓ₂⟩⟩⟩
      have hlen := vi0_extract_length d hΓp hΔ
      dsimp only [vi0_extract]
      split_ifs
      · rw [hlen]
        simp only [outSlots, List.filterMap_append, filterMap_outLeftSlot_cons, List.length_append,
          List.length_nil]
        by_cases h1 : isStrictSigmaB1 φ = true <;> by_cases h2 : isStrictSigmaB1 ψ = true <;>
          simp_all
      · rw [listSwapAt_length, hlen]
        simp only [outSlots, List.filterMap_append, filterMap_outLeftSlot_cons, List.length_append,
          List.length_nil]
        by_cases h1 : isStrictSigmaB1 φ = true <;> by_cases h2 : isStrictSigmaB1 ψ = true <;>
          simp_all
      · rw [hlen]
        simp only [outSlots, List.filterMap_append, filterMap_outLeftSlot_cons, List.length_append,
          List.length_nil]
        by_cases h1 : isStrictSigmaB1 φ = true <;> by_cases h2 : isStrictSigmaB1 ψ = true <;>
          simp_all
  | _, _, _, @ViProof.exchR _ _ Γ Δ₁ Δ₂ φ ψ d, hΓ, hΔ, hsIn => by
      simp only [allSigmaOrPiB_append, allSigmaOrPiB_hd] at hΔ
      rcases hΔ with ⟨hΔ₁, hψ, hφ, hΔ₂⟩
      have hΔp : AllSigmaOrPiB 1 (Δ₁ ++ φ :: ψ :: Δ₂) = true :=
        allSigmaOrPiB_append.mpr ⟨hΔ₁, allSigmaOrPiB_hd.mpr ⟨hφ, allSigmaOrPiB_hd.mpr ⟨hψ, hΔ₂⟩⟩⟩
      have hlen := vi0_extract_length d hΓ hΔp
      dsimp only [vi0_extract]
      split_ifs
      · rw [hlen]
        simp only [outSlots, List.filterMap_append, filterMap_outRightSlot_cons, List.length_append,
          List.length_nil]
        by_cases h1 : isStrictPiB1 φ = true <;> by_cases h2 : isStrictPiB1 ψ = true <;>
          simp_all
      · rw [listSwapAt_length, hlen]
        simp only [outSlots, List.filterMap_append, filterMap_outRightSlot_cons, List.length_append,
          List.length_nil]
        by_cases h1 : isStrictPiB1 φ = true <;> by_cases h2 : isStrictPiB1 ψ = true <;>
          simp_all
      · rw [hlen]
        simp only [outSlots, List.filterMap_append, filterMap_outRightSlot_cons, List.length_append,
          List.length_nil]
        by_cases h1 : isStrictPiB1 φ = true <;> by_cases h2 : isStrictPiB1 ψ = true <;>
          simp_all
  | _, _, _, @ViProof.s0LiftL _ _ Γ Δ φ ψ hl d, hΓ, hΔ, hsIn => by
      obtain ⟨_, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      have hΓp : AllSigmaOrPiB 1 (ψ :: Γ) = true := allSigmaOrPiB_hd.mpr ⟨hl.isSigmaOrPiB 1, hΓ'⟩
      have hns : hasNoStrQuant ψ = true := by cases hl <;> rfl
      have hs1 : isStrictSigmaB1 (.s0 φ) = false := rfl
      have hs2 : isStrictSigmaB1 ψ = false := by simp [isStrictSigmaB1, hns]
      rw [vi0_extract, vi0_extract_length d hΓp hΔ hsIn]
      simp [outSlots, hs1, hs2]
  | _, _, _, @ViProof.s0UnliftL _ _ Γ Δ φ ψ hl d, hΓ, hΔ, hsIn => by
      obtain ⟨_, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      have hΓp : AllSigmaOrPiB 1 (.s0 φ :: Γ) = true :=
        allSigmaOrPiB_hd.mpr ⟨by simp [IsSigmaOrPiB], hΓ'⟩
      have hns : hasNoStrQuant ψ = true := by cases hl <;> rfl
      have hs1 : isStrictSigmaB1 (.s0 φ) = false := rfl
      have hs2 : isStrictSigmaB1 ψ = false := by simp [isStrictSigmaB1, hns]
      rw [vi0_extract, vi0_extract_length d hΓp hΔ hsIn]
      simp [outSlots, hs1, hs2]
  | _, _, _, @ViProof.s0LiftR _ _ Γ Δ φ ψ hl d, hΓ, hΔ, hsIn => by
      obtain ⟨_, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have hΔp : AllSigmaOrPiB 1 (ψ :: Δ) = true := allSigmaOrPiB_hd.mpr ⟨hl.isSigmaOrPiB 1, hΔ'⟩
      have hns : hasNoStrQuant ψ = true := by cases hl <;> rfl
      have hp1 : isStrictPiB1 (.s0 φ) = false := rfl
      have hp2 : isStrictPiB1 ψ = false := by simp [isStrictPiB1, hns]
      rw [vi0_extract, vi0_extract_length d hΓ hΔp hsIn]
      simp [outSlots, hp1, hp2]
  | _, _, _, @ViProof.s0UnliftR _ _ Γ Δ φ ψ hl d, hΓ, hΔ, hsIn => by
      obtain ⟨_, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have hΔp : AllSigmaOrPiB 1 (.s0 φ :: Δ) = true :=
        allSigmaOrPiB_hd.mpr ⟨by simp [IsSigmaOrPiB], hΔ'⟩
      have hns : hasNoStrQuant ψ = true := by cases hl <;> rfl
      have hp1 : isStrictPiB1 (.s0 φ) = false := rfl
      have hp2 : isStrictPiB1 ψ = false := by simp [isStrictPiB1, hns]
      rw [vi0_extract, vi0_extract_length d hΓ hΔp hsIn]
      simp [outSlots, hp1, hp2]
  | _, _, _, @ViProof.negL _ _ Γ Δ φ d, hΓ, hΔ, hsIn => by
      obtain ⟨hneg, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      have hφ : IsSigmaOrPiB 1 φ = true := by simpa using hneg
      have hΔp := allSigmaOrPiB_hd.mpr ⟨hφ, hΔ⟩
      dsimp only [vi0_extract]
      by_cases hs : isStrictSigmaB1 (.neg φ) = true
      · have hp : isStrictPiB1 φ = true := hs
        simp only [hs, ↓reduceIte]
        rw [vi0_extract_length d hΓ' hΔp]
        simp [outSlots, hs, hp]
      · have hsf : isStrictSigmaB1 (.neg φ) = false := Bool.eq_false_iff.mpr hs
        have hpf : isStrictPiB1 φ = false := hsf
        have hlen := vi0_extract_length d hΓ' hΔp hsIn
        simp only [outSlots, hpf, Bool.false_eq_true, ↓reduceIte, filterMap_outRightSlot_cons,
          List.singleton_append, List.length_cons, List.length_append] at hlen
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        rw [rotateFrontTo_length _ _ (by rw [hlen]; simp [outSlots]), hlen]
        simp [outSlots, hsf, List.length_append]; try omega
  | _, _, _, @ViProof.negR _ _ Γ Δ φ d, hΓ, hΔ, hsIn => by
      obtain ⟨hneg, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have hφ : IsSigmaOrPiB 1 φ = true := by simpa using hneg
      have hΓp := allSigmaOrPiB_hd.mpr ⟨hφ, hΓ⟩
      dsimp only [vi0_extract]
      by_cases hp : isStrictPiB1 (.neg φ) = true
      · have hs : isStrictSigmaB1 φ = true := hp
        simp only [hp, ↓reduceIte]
        rw [vi0_extract_length d hΓp hΔ']
        simp [outSlots, hp, hs]
      · have hpf : isStrictPiB1 (.neg φ) = false := Bool.eq_false_iff.mpr hp
        have hsf : isStrictSigmaB1 φ = false := hpf
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        rw [rotateFrom_length, vi0_extract_length d hΓp hΔ' hsIn]
        simp [outSlots, hpf, hsf, List.length_append]; try omega
  | _, _, _, @ViProof.andL _ _ Γ Δ φ ψ d, hΓ, hΔ, hsIn => by
      obtain ⟨hand, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      obtain ⟨hφ, hψ⟩ := isSigmaOrPiB_and_elim hand
      have hΓp : AllSigmaOrPiB 1 (φ :: ψ :: Γ) = true :=
        allSigmaOrPiB_hd.mpr ⟨hφ, allSigmaOrPiB_hd.mpr ⟨hψ, hΓ'⟩⟩
      dsimp only [vi0_extract]
      by_cases hs : isStrictSigmaB1 (.and φ ψ) = true
      · simp only [hs, ↓reduceIte]
        rw [liftHVal0Wrappers_length]
        intro h₀
        have hlen := vi0_extract_length d hΓp hΔ
        by_cases h1 : isStrictSigmaB1 φ = true <;> by_cases h2 : isStrictSigmaB1 ψ = true
        · simp only [h1, h2, ↓reduceIte]
          rw [hlen]; simp [outSlots, hs, h1, h2]
        · have h2f : isStrictSigmaB1 ψ = false := Bool.eq_false_iff.mpr h2
          simp only [h1, h2f, Bool.false_eq_true, ↓reduceIte]
          rw [removeAt_length _ _ (by rw [hlen]; simp [outSlots, h2f]), hlen]
          simp [outSlots, hs, h1, h2f]; try omega
        · have h1f : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr h1
          simp only [h1f, h2, Bool.false_eq_true, ↓reduceIte]
          rw [removeAt_length _ _ (by rw [hlen]; simp [outSlots, h1f]), hlen]
          simp [outSlots, hs, h1f, h2]; try omega
        · have h1f : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr h1
          have h2f : isStrictSigmaB1 ψ = false := Bool.eq_false_iff.mpr h2
          simp only [h1f, h2f, Bool.false_eq_true, ↓reduceIte]
          rw [removeAt_length _ _ (by
              rw [removeAt_length _ _ (by rw [hlen]; simp [outSlots, h1f, h2f]), hlen]
              simp [outSlots, h1f, h2f]),
            removeAt_length _ _ (by rw [hlen]; simp [outSlots, h1f, h2f]), hlen]
          simp [outSlots, hs, h1f, h2f]
      · have hsf : isStrictSigmaB1 (.and φ ψ) = false := Bool.eq_false_iff.mpr hs
        have hpi : IsPiB 1 (.and φ ψ) = true := by
          simp only [IsSigmaOrPiB, Bool.or_eq_true] at hand
          rcases hand with hs' | hp'
          · cases hns : hasNoStrQuant (.and φ ψ)
            · simp [isStrictSigmaB1, hs', hns] at hsf
            · exact ((isSigmaPiB_1_both_iff_hasNoStrQuant _).mpr hns).2
          · exact hp'
        have h1f : isStrictSigmaB1 φ = false :=
          isStrictSigmaB1_false_of_isPiB1 (Bool.and_eq_true _ _ ▸ hpi).1
        have h2f : isStrictSigmaB1 ψ = false :=
          isStrictSigmaB1_false_of_isPiB1 (Bool.and_eq_true _ _ ▸ hpi).2
        have hlen := vi0_extract_length d hΓp hΔ hsIn
        simp only [outSlots, h1f, h2f, Bool.false_eq_true, ↓reduceIte, filterMap_outLeftSlot_cons,
          List.append_assoc, List.length_append, List.length_cons] at hlen
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        rw [replaceTwoAt_length _ _ _ (by omega), hlen]
        simp [outSlots, hsf, List.length_append]; try omega
  | _, _, _, @ViProof.andR _ _ Γ Δ φ ψ d1 d2, hΓ, hΔ, hsIn => by
      obtain ⟨hand, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      obtain ⟨hφ, hψ⟩ := isSigmaOrPiB_and_elim hand
      dsimp only [vi0_extract]
      by_cases hp : isStrictPiB1 (.and φ ψ) = true
      · simp only [hp, ↓reduceIte]
        rw [liftHVal0Wrappers_length]
        intro h₀
        rw [combineTwoBranches_length]
        · simp [outSlots, hp]
        · have hlen1 := vi0_extract_length d1 hΓ (allSigmaOrPiB_hd.mpr ⟨hφ, hΔ'⟩)
          by_cases h1 : isStrictPiB1 φ = true
          · simp only [h1, ↓reduceIte]; rw [hlen1]; simp [outSlots, h1]
          · have h1f : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr h1
            simp only [h1f, Bool.false_eq_true, ↓reduceIte]
            rw [List.length_drop, hlen1]; simp [outSlots, h1f]
        · have hlen2 := vi0_extract_length d2 hΓ (allSigmaOrPiB_hd.mpr ⟨hψ, hΔ'⟩)
          by_cases h2 : isStrictPiB1 ψ = true
          · simp only [h2, ↓reduceIte]; rw [hlen2]; simp [outSlots, h2]
          · have h2f : isStrictPiB1 ψ = false := Bool.eq_false_iff.mpr h2
            simp only [h2f, Bool.false_eq_true, ↓reduceIte]
            rw [List.length_drop, hlen2]; simp [outSlots, h2f]
      · have hpf : isStrictPiB1 (.and φ ψ) = false := Bool.eq_false_iff.mpr hp
        have hsig : IsSigmaB 1 (.and φ ψ) = true := by
          simp only [IsSigmaOrPiB, Bool.or_eq_true] at hand
          rcases hand with hs' | hp'
          · exact hs'
          · cases hns : hasNoStrQuant (.and φ ψ)
            · simp [isStrictPiB1, hp', hns] at hpf
            · exact ((isSigmaPiB_1_both_iff_hasNoStrQuant _).mpr hns).1
        have h1f : isStrictPiB1 φ = false :=
          isStrictPiB1_false_of_isSigmaB1 (Bool.and_eq_true _ _ ▸ hsig).1
        have h2f : isStrictPiB1 ψ = false :=
          isStrictPiB1_false_of_isSigmaB1 (Bool.and_eq_true _ _ ▸ hsig).2
        have hlen1 := vi0_extract_length d1 hΓ (allSigmaOrPiB_hd.mpr ⟨hφ, hΔ'⟩) hsIn
        have hlen2 := vi0_extract_length d2 hΓ (allSigmaOrPiB_hd.mpr ⟨hψ, hΔ'⟩) hsIn
        simp only [outSlots, h1f, h2f, Bool.false_eq_true, ↓reduceIte, filterMap_outRightSlot_cons,
          List.singleton_append, List.length_cons, List.length_append] at hlen1 hlen2
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        rw [List.length_cons, combineTwoBranches_length]
        · simp [outSlots, hpf, List.length_append]
        · rw [List.length_drop, hlen1]; simp [outSlots]
        · rw [List.length_drop, hlen2]; simp [outSlots]
  | _, _, _, @ViProof.orL _ _ Γ Δ φ ψ d1 d2, hΓ, hΔ, hsIn => by
      obtain ⟨hor, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      obtain ⟨hφ, hψ⟩ := isSigmaOrPiB_or_elim hor
      dsimp only [vi0_extract]
      by_cases hs : isStrictSigmaB1 (.or φ ψ) = true
      · simp only [hs, ↓reduceIte]
        rw [liftHVal0Wrappers_length]
        intro h₀
        rw [combineTwoBranches_length]
        · simp [outSlots, hs]
        · have hlen1 := vi0_extract_length d1 (allSigmaOrPiB_hd.mpr ⟨hφ, hΓ'⟩) hΔ
          by_cases h1 : isStrictSigmaB1 φ = true
          · simp only [h1, ↓reduceIte]; rw [hlen1]; simp [outSlots, h1]
          · have h1f : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr h1
            simp only [h1f, Bool.false_eq_true, ↓reduceIte]
            rw [removeAt_length _ _ (by rw [hlen1]; simp [outSlots, h1f]), hlen1]
            simp [outSlots, h1f]; try omega
        · have hlen2 := vi0_extract_length d2 (allSigmaOrPiB_hd.mpr ⟨hψ, hΓ'⟩) hΔ
          by_cases h2 : isStrictSigmaB1 ψ = true
          · simp only [h2, ↓reduceIte]; rw [hlen2]; simp [outSlots, h2]
          · have h2f : isStrictSigmaB1 ψ = false := Bool.eq_false_iff.mpr h2
            simp only [h2f, Bool.false_eq_true, ↓reduceIte]
            rw [removeAt_length _ _ (by rw [hlen2]; simp [outSlots, h2f]), hlen2]
            simp [outSlots, h2f]; try omega
      · have hsf : isStrictSigmaB1 (.or φ ψ) = false := Bool.eq_false_iff.mpr hs
        have hpi : IsPiB 1 (.or φ ψ) = true := by
          simp only [IsSigmaOrPiB, Bool.or_eq_true] at hor
          rcases hor with hs' | hp'
          · cases hns : hasNoStrQuant (.or φ ψ)
            · simp [isStrictSigmaB1, hs', hns] at hsf
            · exact ((isSigmaPiB_1_both_iff_hasNoStrQuant _).mpr hns).2
          · exact hp'
        have h1f : isStrictSigmaB1 φ = false :=
          isStrictSigmaB1_false_of_isPiB1 (Bool.and_eq_true _ _ ▸ hpi).1
        have h2f : isStrictSigmaB1 ψ = false :=
          isStrictSigmaB1_false_of_isPiB1 (Bool.and_eq_true _ _ ▸ hpi).2
        have hlen1 := vi0_extract_length d1 (allSigmaOrPiB_hd.mpr ⟨hφ, hΓ'⟩) hΔ hsIn
        have hlen2 := vi0_extract_length d2 (allSigmaOrPiB_hd.mpr ⟨hψ, hΓ'⟩) hΔ hsIn
        simp only [outSlots, h1f, h2f, Bool.false_eq_true, ↓reduceIte, filterMap_outLeftSlot_cons,
          List.append_assoc, List.length_append, List.length_cons] at hlen1 hlen2
        have hc_len : (combineTwoBranches (outSlots Γ Δ)
            (removeAt (Δ.filterMap outRightSlot).length (vi0_extract d1 hsIn))
            (removeAt (Δ.filterMap outRightSlot).length (vi0_extract d2 hsIn))).length =
            (outSlots Γ Δ).length := by
          apply combineTwoBranches_length
          · rw [removeAt_length _ _ (by omega), hlen1]; simp [outSlots]; omega
          · rw [removeAt_length _ _ (by omega), hlen2]; simp [outSlots]; omega
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        rw [insertAt_length _ _ _ (by rw [hc_len]; simp [outSlots]), hc_len]
        simp [outSlots, hsf, List.length_append]; try omega
  | _, _, _, @ViProof.orR _ _ Γ Δ φ ψ d, hΓ, hΔ, hsIn => by
      obtain ⟨hor, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      obtain ⟨hφ, hψ⟩ := isSigmaOrPiB_or_elim hor
      have hΔp := allSigmaOrPiB_hd.mpr ⟨hφ, allSigmaOrPiB_hd.mpr ⟨hψ, hΔ'⟩⟩
      dsimp only [vi0_extract]
      by_cases hp : isStrictPiB1 (.or φ ψ) = true
      · simp only [hp, ↓reduceIte]
        rw [liftHVal0Wrappers_length]
        intro h₀
        have hlen := vi0_extract_length d hΓ hΔp
        by_cases h1 : isStrictPiB1 φ = true <;> by_cases h2 : isStrictPiB1 ψ = true
        · simp only [h1, h2, ↓reduceIte]; rw [hlen]; simp [outSlots, hp, h1, h2]
        · have h2f : isStrictPiB1 ψ = false := Bool.eq_false_iff.mpr h2
          simp only [h1, h2f, Bool.false_eq_true, ↓reduceIte]
          rw [List.length_drop, hlen]; simp [outSlots, hp, h1, h2f]
        · have h1f : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr h1
          simp only [h1f, h2, Bool.false_eq_true, ↓reduceIte]
          rw [List.length_drop, hlen]; simp [outSlots, hp, h1f, h2]
        · have h1f : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr h1
          have h2f : isStrictPiB1 ψ = false := Bool.eq_false_iff.mpr h2
          simp only [h1f, h2f, Bool.false_eq_true, ↓reduceIte]
          rw [List.length_drop, List.length_drop, hlen]; simp [outSlots, hp, h1f, h2f]
      · have hpf : isStrictPiB1 (.or φ ψ) = false := Bool.eq_false_iff.mpr hp
        have hsig : IsSigmaB 1 (.or φ ψ) = true := by
          simp only [IsSigmaOrPiB, Bool.or_eq_true] at hor
          rcases hor with hs' | hp'
          · exact hs'
          · cases hns : hasNoStrQuant (.or φ ψ)
            · simp [isStrictPiB1, hp', hns] at hpf
            · exact ((isSigmaPiB_1_both_iff_hasNoStrQuant _).mpr hns).1
        have h1f : isStrictPiB1 φ = false :=
          isStrictPiB1_false_of_isSigmaB1 (Bool.and_eq_true _ _ ▸ hsig).1
        have h2f : isStrictPiB1 ψ = false :=
          isStrictPiB1_false_of_isSigmaB1 (Bool.and_eq_true _ _ ▸ hsig).2
        have hlen := vi0_extract_length d hΓ hΔp hsIn
        simp only [outSlots, h1f, h2f, Bool.false_eq_true, ↓reduceIte, filterMap_outRightSlot_cons,
          List.singleton_append, List.length_cons, List.length_append] at hlen
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        rw [replaceTwoAt_length _ _ _ (by omega), hlen]
        simp [outSlots, hpf, List.length_append]; omega
  | _, _, _, @ViProof.impL _ _ Γ Δ φ ψ d1 d2, hΓ, hΔ, hsIn => by
      obtain ⟨himp, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      obtain ⟨hφ, hψ⟩ := isSigmaOrPiB_imp_elim himp
      dsimp only [vi0_extract]
      by_cases hs : isStrictSigmaB1 (.imp φ ψ) = true
      · simp only [hs, ↓reduceIte]
        rw [liftHVal0Wrappers_length]
        intro h₀
        rw [combineTwoBranches_length]
        · simp [outSlots, hs]
        · have hlen1 := vi0_extract_length d1 hΓ' (allSigmaOrPiB_hd.mpr ⟨hφ, hΔ⟩)
          by_cases h1 : isStrictPiB1 φ = true
          · simp only [h1, ↓reduceIte]; rw [hlen1]; simp [outSlots, h1]
          · have h1f : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr h1
            simp only [h1f, Bool.false_eq_true, ↓reduceIte]
            rw [List.length_drop, hlen1]; simp [outSlots, h1f]
        · have hlen2 := vi0_extract_length d2 (allSigmaOrPiB_hd.mpr ⟨hψ, hΓ'⟩) hΔ
          by_cases h2 : isStrictSigmaB1 ψ = true
          · simp only [h2, ↓reduceIte]; rw [hlen2]; simp [outSlots, h2]
          · have h2f : isStrictSigmaB1 ψ = false := Bool.eq_false_iff.mpr h2
            simp only [h2f, Bool.false_eq_true, ↓reduceIte]
            rw [removeAt_length _ _ (by rw [hlen2]; simp [outSlots, h2f]), hlen2]
            simp [outSlots, h2f]; try omega
      · have hsf : isStrictSigmaB1 (.imp φ ψ) = false := Bool.eq_false_iff.mpr hs
        have hpi : IsPiB 1 (.imp φ ψ) = true := by
          simp only [IsSigmaOrPiB, Bool.or_eq_true] at himp
          rcases himp with hs' | hp'
          · cases hns : hasNoStrQuant (.imp φ ψ)
            · simp [isStrictSigmaB1, hs', hns] at hsf
            · exact ((isSigmaPiB_1_both_iff_hasNoStrQuant _).mpr hns).2
          · exact hp'
        have h1f : isStrictPiB1 φ = false :=
          isStrictPiB1_false_of_isSigmaB1 (Bool.and_eq_true _ _ ▸ hpi).1
        have h2f : isStrictSigmaB1 ψ = false :=
          isStrictSigmaB1_false_of_isPiB1 (Bool.and_eq_true _ _ ▸ hpi).2
        have hlen1 := vi0_extract_length d1 hΓ' (allSigmaOrPiB_hd.mpr ⟨hφ, hΔ⟩) hsIn
        have hlen2 := vi0_extract_length d2 (allSigmaOrPiB_hd.mpr ⟨hψ, hΓ'⟩) hΔ hsIn
        simp only [outSlots, h1f, Bool.false_eq_true, ↓reduceIte, filterMap_outRightSlot_cons,
          List.singleton_append, List.length_cons, List.length_append] at hlen1
        simp only [outSlots, h2f, Bool.false_eq_true, ↓reduceIte, filterMap_outLeftSlot_cons,
          List.append_assoc, List.length_append, List.length_cons] at hlen2
        have hc_len : (combineTwoBranches (outSlots Γ Δ)
            ((vi0_extract d1 hsIn).drop 1)
            (removeAt (Δ.filterMap outRightSlot).length (vi0_extract d2 hsIn))).length =
            (outSlots Γ Δ).length := by
          apply combineTwoBranches_length
          · rw [List.length_drop, hlen1]; simp [outSlots]
          · rw [removeAt_length _ _ (by omega), hlen2]; simp [outSlots]; omega
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        rw [insertAt_length _ _ _ (by rw [hc_len]; simp [outSlots]), hc_len]
        simp [outSlots, hsf, List.length_append]; try omega
  | _, _, _, @ViProof.impR _ _ Γ Δ φ ψ d, hΓ, hΔ, hsIn => by
      obtain ⟨himp, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      obtain ⟨hφ, hψ⟩ := isSigmaOrPiB_imp_elim himp
      have hΓp := allSigmaOrPiB_hd.mpr ⟨hφ, hΓ⟩
      have hΔp := allSigmaOrPiB_hd.mpr ⟨hψ, hΔ'⟩
      dsimp only [vi0_extract]
      by_cases hp : isStrictPiB1 (.imp φ ψ) = true
      · simp only [hp, ↓reduceIte]
        rw [liftHVal0Wrappers_length]
        intro h₀
        have hlen := vi0_extract_length d hΓp hΔp
        by_cases h2 : isStrictPiB1 ψ = true <;> by_cases h1 : isStrictSigmaB1 φ = true
        · simp only [h2, h1, ↓reduceIte]; rw [hlen]; simp [outSlots, hp, h1, h2]
        · have h1f : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr h1
          simp only [h2, h1f, ↓reduceIte, Bool.false_eq_true]
          rw [removeAt_length _ _ (by rw [hlen]; simp [outSlots, h1f, h2]), hlen]
          simp [outSlots, hp, h1f, h2]; try omega
        · have h2f : isStrictPiB1 ψ = false := Bool.eq_false_iff.mpr h2
          simp only [h2f, h1, ↓reduceIte, Bool.false_eq_true]
          rw [List.length_drop, hlen]; simp [outSlots, hp, h1, h2f]
        · have h1f : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr h1
          have h2f : isStrictPiB1 ψ = false := Bool.eq_false_iff.mpr h2
          simp only [h2f, h1f, Bool.false_eq_true, ↓reduceIte]
          rw [removeAt_length _ _ (by
              rw [List.length_drop, hlen]; simp [outSlots, h1f, h2f]),
            List.length_drop, hlen]
          simp [outSlots, hp, h1f, h2f]
      · have hpf : isStrictPiB1 (.imp φ ψ) = false := Bool.eq_false_iff.mpr hp
        have hsig : IsSigmaB 1 (.imp φ ψ) = true := by
          simp only [IsSigmaOrPiB, Bool.or_eq_true] at himp
          rcases himp with hs' | hp'
          · exact hs'
          · cases hns : hasNoStrQuant (.imp φ ψ)
            · simp [isStrictPiB1, hp', hns] at hpf
            · exact ((isSigmaPiB_1_both_iff_hasNoStrQuant _).mpr hns).1
        have h1f : isStrictSigmaB1 φ = false :=
          isStrictSigmaB1_false_of_isPiB1 (Bool.and_eq_true _ _ ▸ hsig).1
        have h2f : isStrictPiB1 ψ = false :=
          isStrictPiB1_false_of_isSigmaB1 (Bool.and_eq_true _ _ ▸ hsig).2
        have hlen := vi0_extract_length d hΓp hΔp hsIn
        simp only [outSlots, h2f, h1f, Bool.false_eq_true, ↓reduceIte,
          filterMap_outRightSlot_cons, filterMap_outLeftSlot_cons, List.singleton_append,
          List.append_assoc, List.length_cons, List.length_append] at hlen
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        rw [List.length_cons, removeAt_length _ _ (by rw [List.length_drop, hlen]; omega),
          List.length_drop, hlen]
        simp [outSlots, hpf, List.length_append]; try omega
  | _, _, _, @ViProof.bAllL _ _ Γ Δ x b s φ d, hΓ, hΔ, hsIn => by
      obtain ⟨_, h1⟩ := allSigmaOrPiB_hd.mp hΓ
      obtain ⟨hbAll, hΓ'⟩ := allSigmaOrPiB_hd.mp h1
      have hφ := isSigmaOrPiB_bAll_elim hbAll
      have hφs : IsSigmaOrPiB 1 (φ.substNum x s) = true := by simpa using hφ
      have hΓp : AllSigmaOrPiB 1 (φ.substNum x s :: Γ) = true := allSigmaOrPiB_hd.mpr ⟨hφs, hΓ'⟩
      have hltf : isStrictSigmaB1 (.s0 (.lt s b)) = false := rfl
      dsimp only [vi0_extract]
      by_cases hs : isStrictSigmaB1 (.bAll x b φ) = true
      · simp only [hs, ↓reduceIte]
        rw [liftHVal0Wrappers_length]
        intro h₀
        have hs' : isStrictSigmaB1 (φ.substNum x s) = true := by
          simpa [isStrictSigmaB1, hasNoStrQuant, hasNoStrQuant_substNum] using hs
        have hlen := vi0_extract_length d hΓp hΔ
        rw [insertAt_length _ _ _ (by rw [hlen]; simp [outSlots, hs']), hlen]
        simp [outSlots, hltf, hs, hs', List.length_append]; try omega
      · have hsf : isStrictSigmaB1 (.bAll x b φ) = false := Bool.eq_false_iff.mpr hs
        have hsf' : isStrictSigmaB1 (φ.substNum x s) = false := by
          simpa [isStrictSigmaB1, hasNoStrQuant, hasNoStrQuant_substNum] using hsf
        have hlen := vi0_extract_length d hΓp hΔ hsIn
        simp only [outSlots, hsf', Bool.false_eq_true, ↓reduceIte, filterMap_outLeftSlot_cons,
          List.nil_append, List.singleton_append, List.append_assoc, List.length_append,
          List.length_cons] at hlen
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        rw [insertAt_length _ _ _ (by rw [replaceAt_length _ _ _ (by omega), hlen]; omega),
          replaceAt_length _ _ _ (by omega), hlen]
        simp [outSlots, hltf, hsf, List.length_append]; try omega
  | _, _, _, @ViProof.bAllR _ _ Γ Δ x z b φ _ _ _ d, hΓ, hΔ, hsIn => by
      obtain ⟨hbAll, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have hφ := isSigmaOrPiB_bAll_elim hbAll
      have hφz : IsSigmaOrPiB 1 (φ.substNum x (.var z)) = true := by simpa using hφ
      have hΓp : AllSigmaOrPiB 1 (.s0 (.lt (.var z) b) :: Γ) = true :=
        allSigmaOrPiB_hd.mpr ⟨by simp [IsSigmaOrPiB], hΓ⟩
      have hΔp : AllSigmaOrPiB 1 (φ.substNum x (.var z) :: Δ) = true :=
        allSigmaOrPiB_hd.mpr ⟨hφz, hΔ'⟩
      have hltf : isStrictSigmaB1 (.s0 (.lt (.var z) b)) = false := rfl
      dsimp only [vi0_extract]
      by_cases hp : isStrictPiB1 (.bAll x b φ) = true
      · simp only [hp, ↓reduceIte]
        rw [liftHVal0Wrappers_length]
        intro h₀
        have hp' : isStrictPiB1 (φ.substNum x (.var z)) = true := by
          simpa [isStrictPiB1, hasNoStrQuant, hasNoStrQuant_substNum] using hp
        have hlen := vi0_extract_length d hΓp hΔp
        rw [List.length_map, removeAt_length _ _ (by rw [hlen]; simp [outSlots, hp', hltf]), hlen]
        simp [outSlots, hp, hp', hltf, List.length_append]; try omega
      · have hpf : isStrictPiB1 (.bAll x b φ) = false := Bool.eq_false_iff.mpr hp
        have hpf' : isStrictPiB1 (φ.substNum x (.var z)) = false := by
          simpa [isStrictPiB1, hasNoStrQuant, hasNoStrQuant_substNum] using hpf
        have hlen := vi0_extract_length d hΓp hΔp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        rw [List.length_cons, List.length_map,
          removeAt_length _ _ (by rw [List.length_drop, hlen]; simp [outSlots, hpf', hltf]),
          List.length_drop, hlen]
        simp [outSlots, hpf, hpf', hltf, List.length_append]; try omega
  | _, _, _, @ViProof.bExL _ _ Γ Δ x z b φ _ _ _ d, hΓ, hΔ, hsIn => by
      obtain ⟨hbEx, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      have hφ := isSigmaOrPiB_bEx_elim hbEx
      have hφz : IsSigmaOrPiB 1 (φ.substNum x (.var z)) = true := by simpa using hφ
      have hΓp : AllSigmaOrPiB 1 (.s0 (.lt (.var z) b) :: φ.substNum x (.var z) :: Γ) = true :=
        allSigmaOrPiB_hd.mpr ⟨by simp [IsSigmaOrPiB], allSigmaOrPiB_hd.mpr ⟨hφz, hΓ'⟩⟩
      have hltf : isStrictSigmaB1 (.s0 (.lt (.var z) b)) = false := rfl
      dsimp only [vi0_extract]
      by_cases hs : isStrictSigmaB1 (.bEx x b φ) = true
      · simp only [hs, ↓reduceIte]
        rw [liftHVal0Wrappers_length]
        intro h₀
        have hs' : isStrictSigmaB1 (φ.substNum x (.var z)) = true := by
          simpa [isStrictSigmaB1, hasNoStrQuant, hasNoStrQuant_substNum] using hs
        have hlen := vi0_extract_length d hΓp hΔ
        rw [List.length_map, removeAt_length _ _ (by rw [hlen]; simp [outSlots, hs', hltf]), hlen]
        simp [outSlots, hs, hs', hltf, List.length_append]; try omega
      · have hsf : isStrictSigmaB1 (.bEx x b φ) = false := Bool.eq_false_iff.mpr hs
        have hsf' : isStrictSigmaB1 (φ.substNum x (.var z)) = false := by
          simpa [isStrictSigmaB1, hasNoStrQuant, hasNoStrQuant_substNum] using hsf
        have hlen := vi0_extract_length d hΓp hΔ
        have hrm2 : ∀ ws : List HVal0,
            ws.length = (outSlots (.s0 (.lt (.var z) b) :: φ.substNum x (.var z) :: Γ) Δ).length →
            (removeAt (Δ.filterMap outRightSlot).length
              (removeAt (Δ.filterMap outRightSlot).length ws)).length =
            (outSlots Γ Δ).length := by
          intro ws hws
          simp only [outSlots, hltf, hsf', Bool.false_eq_true, ↓reduceIte, filterMap_outLeftSlot_cons,
            List.nil_append, List.singleton_append, List.append_assoc, List.length_append,
            List.length_cons] at hws
          rw [removeAt_length _ _ (by rw [removeAt_length _ _ (by omega), hws]; omega),
            removeAt_length _ _ (by omega), hws]
          simp [outSlots]
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        rw [insertAt_length _ _ _ (by rw [List.length_map, hrm2 _ (hlen _)]; simp [outSlots]),
          List.length_map, hrm2 _ (hlen _)]
        simp [outSlots, hsf, List.length_append]; try omega
  | _, _, _, @ViProof.bExR _ _ Γ Δ x b s φ d, hΓ, hΔ, hsIn => by
      obtain ⟨_, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      obtain ⟨hbEx, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have hφ := isSigmaOrPiB_bEx_elim hbEx
      have hφs : IsSigmaOrPiB 1 (φ.substNum x s) = true := by simpa using hφ
      have hΔp : AllSigmaOrPiB 1 (φ.substNum x s :: Δ) = true := allSigmaOrPiB_hd.mpr ⟨hφs, hΔ'⟩
      have hltf : isStrictSigmaB1 (.s0 (.lt s b)) = false := rfl
      dsimp only [vi0_extract]
      by_cases hp : isStrictPiB1 (.bEx x b φ) = true
      · simp only [hp, ↓reduceIte]
        rw [liftHVal0Wrappers_length]
        intro h₀
        have hp' : isStrictPiB1 (φ.substNum x s) = true := by
          simpa [isStrictPiB1, hasNoStrQuant, hasNoStrQuant_substNum] using hp
        have hlen := vi0_extract_length d hΓ' hΔp
        rw [insertAt_length _ _ _ (by rw [hlen]; simp [outSlots, hp']), hlen]
        simp [outSlots, hp, hp', hltf, List.length_append]; try omega
      · have hpf : isStrictPiB1 (.bEx x b φ) = false := Bool.eq_false_iff.mpr hp
        have hpf' : isStrictPiB1 (φ.substNum x s) = false := by
          simpa [isStrictPiB1, hasNoStrQuant, hasNoStrQuant_substNum] using hpf
        have hlen := vi0_extract_length d hΓ' hΔp hsIn
        simp only [outSlots, hpf', Bool.false_eq_true, ↓reduceIte, filterMap_outRightSlot_cons,
          List.nil_append, List.singleton_append, List.length_cons, List.length_append] at hlen
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        rw [insertAt_length _ _ _ (by rw [List.length_cons, List.length_drop, hlen]; simp [outSlots]; omega),
          List.length_cons, List.length_drop, hlen]
        simp [outSlots, hltf, hpf, List.length_append]; try omega
  | _, _, _, @ViProof.exStrR _ _ Γ Δ Y t φ F _ d, hΓ, hΔ, hsIn => by
      obtain ⟨hex, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have hφ := isSigmaOrPiB_exStr_elim hex
      have hφF : IsSigmaOrPiB 1 (φ.substStr Y F) = true := by simpa using hφ
      have hΔp : AllSigmaOrPiB 1 (φ.substStr Y F :: Δ) = true := allSigmaOrPiB_hd.mpr ⟨hφF, hΔ'⟩
      have hpi_ex : isStrictPiB1 (.exStr Y t φ) = false := by simp [isStrictPiB1]
      have hpi_sub : isStrictPiB1 (φ.substStr Y F) = false := by
        have hs1 : IsSigmaB 1 (.exStr Y t φ) = true := by
          simp only [IsSigmaOrPiB, Bool.or_eq_true] at hex
          rcases hex with hs | hp; exact hs; simp [hasNoStrQuant] at hp
        have hsf : IsSigmaB 1 (φ.substStr Y F) = true := by simpa using hs1
        exact isStrictPiB1_false_of_isSigmaB1 hsf
      have hlen := vi0_extract_length d hΓ hΔp hsIn
      dsimp only [vi0_extract]
      simp only [outSlots, hpi_sub, Bool.false_eq_true, ↓reduceIte, filterMap_outRightSlot_cons,
        List.nil_append, List.singleton_append, List.length_cons, List.length_append] at hlen
      rw [List.length_cons, List.length_drop, hlen]
      simp [outSlots, hpi_ex, List.length_append]
  | _, _, _, @ViProof.exStrRename _ _ Γ Δ Y Z t φ _ _ d, hΓ, hΔ, hsIn => by
      obtain ⟨hex, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have hφ := isSigmaOrPiB_exStr_elim hex
      have hφZ : IsSigmaOrPiB 1 (φ.renameStr Y Z) = true := by simpa using hφ
      have hΔp : AllSigmaOrPiB 1 (φ.renameStr Y Z :: Δ) = true := allSigmaOrPiB_hd.mpr ⟨hφZ, hΔ'⟩
      have hpi_ex : isStrictPiB1 (.exStr Y t φ) = false := by simp [isStrictPiB1]
      have hpi_ren : isStrictPiB1 (φ.renameStr Y Z) = false := by
        have hs1 : IsSigmaB 1 (.exStr Y t φ) = true := by
          simp only [IsSigmaOrPiB, Bool.or_eq_true] at hex
          rcases hex with hs | hp; exact hs; simp [hasNoStrQuant] at hp
        have hsf : IsSigmaB 1 (φ.renameStr Y Z) = true := by simpa using hs1
        exact isStrictPiB1_false_of_isSigmaB1 hsf
      have hlen := vi0_extract_length d hΓ hΔp hsIn
      dsimp only [vi0_extract]
      simp only [outSlots, hpi_ren, Bool.false_eq_true, ↓reduceIte, filterMap_outRightSlot_cons,
        List.nil_append, List.singleton_append, List.length_cons, List.length_append] at hlen
      rw [List.length_cons, List.length_drop, hlen]
      simp [outSlots, hpi_ex, List.length_append]
  | _, _, _, @ViProof.exStrL _ _ Γ Δ Y Z t φ _ _ _ _ _ d, hΓ, hΔ, hsIn => by
      obtain ⟨hex, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      have hφ := isSigmaOrPiB_exStr_elim hex
      have hφZ : IsSigmaOrPiB 1 (φ.renameStr Y Z) = true := by simpa using hφ
      have hΓp : AllSigmaOrPiB 1 (φ.renameStr Y Z :: Γ) = true := allSigmaOrPiB_hd.mpr ⟨hφZ, hΓ'⟩
      have hsig_ex : isStrictSigmaB1 (.exStr Y t φ) = true := by
        simp only [IsSigmaOrPiB, Bool.or_eq_true] at hex
        rcases hex with hs | hp
        · simp [isStrictSigmaB1, hs, hasNoStrQuant]
        · simp [hasNoStrQuant] at hp
      dsimp only [vi0_extract]
      rw [liftHVal0Wrappers_length]
      intro h₀
      rw [List.length_map]
      have hlen := vi0_extract_length d hΓp hΔ
      by_cases h1 : isStrictSigmaB1 (φ.renameStr Y Z) = true
      · simp only [h1, ↓reduceIte]; rw [hlen]; simp [outSlots, hsig_ex, h1]
      · have h1f : isStrictSigmaB1 (φ.renameStr Y Z) = false := Bool.eq_false_iff.mpr h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte]
        rw [removeAt_length _ _ (by rw [hlen]; simp [outSlots, h1f]), hlen]
        simp [outSlots, hsig_ex, h1f, List.length_append]; try omega
  | _, _, _, @ViProof.allStrL _ _ Γ Δ Y t φ F _ d, hΓ, hΔ, hsIn => by
      obtain ⟨hall, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      have hφ := isSigmaOrPiB_allStr_elim hall
      have hφF : IsSigmaOrPiB 1 (φ.substStr Y F) = true := by simpa using hφ
      have hΓp : AllSigmaOrPiB 1 (φ.substStr Y F :: Γ) = true := allSigmaOrPiB_hd.mpr ⟨hφF, hΓ'⟩
      have hsig_all : isStrictSigmaB1 (.allStr Y t φ) = false := by simp [isStrictSigmaB1]
      have hsig_sub : isStrictSigmaB1 (φ.substStr Y F) = false := by
        have hp1 : IsPiB 1 (.allStr Y t φ) = true := by
          simp only [IsSigmaOrPiB, Bool.or_eq_true] at hall
          rcases hall with hs | hp; simp [hasNoStrQuant] at hs; exact hp
        have hpf : IsPiB 1 (φ.substStr Y F) = true := by simpa using hp1
        exact isStrictSigmaB1_false_of_isPiB1 hpf
      have hlen := vi0_extract_length d hΓp hΔ hsIn
      dsimp only [vi0_extract]
      simp only [outSlots, hsig_sub, Bool.false_eq_true, ↓reduceIte, filterMap_outLeftSlot_cons,
        List.nil_append, List.singleton_append, List.append_assoc, List.length_append,
        List.length_cons] at hlen
      rw [replaceAt_length _ _ _ (by omega), hlen]
      simp [outSlots, hsig_all, List.length_append]
  | _, _, _, @ViProof.allStrRename _ _ Γ Δ Y Z t φ _ _ d, hΓ, hΔ, hsIn => by
      obtain ⟨hall, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      have hφ := isSigmaOrPiB_allStr_elim hall
      have hφZ : IsSigmaOrPiB 1 (φ.renameStr Y Z) = true := by simpa using hφ
      have hΓp : AllSigmaOrPiB 1 (φ.renameStr Y Z :: Γ) = true := allSigmaOrPiB_hd.mpr ⟨hφZ, hΓ'⟩
      have hsig_all : isStrictSigmaB1 (.allStr Y t φ) = false := by simp [isStrictSigmaB1]
      have hsig_ren : isStrictSigmaB1 (φ.renameStr Y Z) = false := by
        have hp1 : IsPiB 1 (.allStr Y t φ) = true := by
          simp only [IsSigmaOrPiB, Bool.or_eq_true] at hall
          rcases hall with hs | hp; simp [hasNoStrQuant] at hs; exact hp
        have hpf : IsPiB 1 (φ.renameStr Y Z) = true := by simpa using hp1
        exact isStrictSigmaB1_false_of_isPiB1 hpf
      have hlen := vi0_extract_length d hΓp hΔ hsIn
      dsimp only [vi0_extract]
      simp only [outSlots, hsig_ren, Bool.false_eq_true, ↓reduceIte, filterMap_outLeftSlot_cons,
        List.nil_append, List.singleton_append, List.append_assoc, List.length_append,
        List.length_cons] at hlen
      rw [replaceAt_length _ _ _ (by omega), hlen]
      simp [outSlots, hsig_all, List.length_append]
  | _, _, _, @ViProof.allStrR _ _ Γ Δ Y Z t φ _ _ _ _ _ d, hΓ, hΔ, hsIn => by
      obtain ⟨hall, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have hφ := isSigmaOrPiB_allStr_elim hall
      have hφZ : IsSigmaOrPiB 1 (φ.renameStr Y Z) = true := by simpa using hφ
      have hΔp : AllSigmaOrPiB 1 (φ.renameStr Y Z :: Δ) = true := allSigmaOrPiB_hd.mpr ⟨hφZ, hΔ'⟩
      have hpi_all : isStrictPiB1 (.allStr Y t φ) = true := by
        simp only [IsSigmaOrPiB, Bool.or_eq_true] at hall
        rcases hall with hs | hp
        · simp [hasNoStrQuant] at hs
        · simp [isStrictPiB1, hp, hasNoStrQuant]
      dsimp only [vi0_extract]
      rw [liftHVal0Wrappers_length]
      intro h₀
      rw [List.length_map]
      have hlen := vi0_extract_length d hΓ hΔp
      by_cases h1 : isStrictPiB1 (φ.renameStr Y Z) = true
      · simp only [h1, ↓reduceIte]; rw [hlen]; simp [outSlots, hpi_all, h1]
      · have h1f : isStrictPiB1 (φ.renameStr Y Z) = false := Bool.eq_false_iff.mpr h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte]
        rw [List.length_drop, hlen]; simp [outSlots, hpi_all, h1f]
  | _, _, _, @ViProof.comp _ _ Γ Δ Y t ψ x _ _ _, _, _, _ => by
      have hpi : isStrictPiB1 (.exStr Y t (.s0 (.bAll x t (.iff (.mem (.var x) Y) ψ)))) = false := by
        simp [isStrictPiB1]
      simp [vi0_extract, outSlots, hpi]
  | _, _, _, @ViProof.cut _ _ Γ Δ φ hcut d1 d2, hΓ, hΔ, hsIn => by
      have hcut' : IsSigmaOrPiB 1 φ = true := hcut
      have hΔp := allSigmaOrPiB_hd.mpr ⟨hcut', hΔ⟩
      have hΓp := allSigmaOrPiB_hd.mpr ⟨hcut', hΓ⟩
      dsimp only [vi0_extract]
      by_cases hs : isStrictSigmaB1 φ = true
      · simp only [hs, ↓reduceIte]
        rw [combineTwoBranches_length]
        · have hlen1 := vi0_extract_length d1 hΓ hΔp hsIn
          have hp := strictSigma_not_strictPi hs
          simp only [outSlots, hp, Bool.false_eq_true, ↓reduceIte, filterMap_outRightSlot_cons,
            List.nil_append, List.singleton_append, List.length_cons, List.length_append] at hlen1
          rw [List.length_drop, hlen1]; simp [outSlots]; try omega
        · rw [vi0_extract_length d2 hΓp hΔ]; simp [outSlots, hs]
      · have hsf : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr hs
        by_cases hp : isStrictPiB1 φ = true
        · simp only [hsf, hp, Bool.false_eq_true, ↓reduceIte]
          rw [combineTwoBranches_length]
          · have hlen2 := vi0_extract_length d2 hΓp hΔ hsIn
            simp only [outSlots, hsf, Bool.false_eq_true, ↓reduceIte, filterMap_outLeftSlot_cons,
              List.nil_append, List.singleton_append, List.append_assoc, List.length_append,
              List.length_cons] at hlen2
            rw [removeAt_length _ _ (by omega), hlen2]
            simp [outSlots]; try omega
          · rw [vi0_extract_length d1 hΓ hΔp]; simp [outSlots, hp]
        · have hpf : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr hp
          simp only [hsf, hpf, Bool.false_eq_true, ↓reduceIte]
          rw [combineTwoBranches_length]
          · have hlen1 := vi0_extract_length d1 hΓ hΔp hsIn
            simp only [outSlots, hpf, Bool.false_eq_true, ↓reduceIte, filterMap_outRightSlot_cons,
              List.nil_append, List.singleton_append, List.length_cons, List.length_append] at hlen1
            rw [List.length_drop, hlen1]; simp [outSlots]; try omega
          · have hlen2 := vi0_extract_length d2 hΓp hΔ hsIn
            simp only [outSlots, hsf, Bool.false_eq_true, ↓reduceIte, filterMap_outLeftSlot_cons,
              List.nil_append, List.singleton_append, List.append_assoc, List.length_append,
              List.length_cons] at hlen2
            rw [removeAt_length _ _ (by omega), hlen2]
            simp [outSlots]; try omega
  | _, _, _, @ViProof.ind _ _ Γ Δ x t φ hφrank _ _ _ dBase dStep, hΓ, hΔ, hsIn => by
      obtain ⟨_, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have hnsφ : hasNoStrQuant φ = true := hφrank
      have hφ : IsSigmaOrPiB 1 φ = true := by
        simp [IsSigmaOrPiB, isSigmaB_mono (Nat.zero_le 1) φ hφrank]
      have hφ0 : IsSigmaOrPiB 1 (φ.substNum x .zero) = true := by simpa using hφ
      have hφ1 : IsSigmaOrPiB 1 (φ.substNum x (.add (.var x) .one)) = true := by simpa using hφ
      have hΔb : AllSigmaOrPiB 1 (φ.substNum x .zero :: Δ) = true :=
        allSigmaOrPiB_hd.mpr ⟨hφ0, hΔ'⟩
      have hΓs : AllSigmaOrPiB 1 (.s0 (.lt (.var x) t) :: φ :: Γ) = true :=
        allSigmaOrPiB_hd.mpr ⟨by simp [IsSigmaOrPiB], allSigmaOrPiB_hd.mpr ⟨hφ, hΓ⟩⟩
      have hΔs : AllSigmaOrPiB 1 (φ.substNum x (.add (.var x) .one) :: Δ) = true :=
        allSigmaOrPiB_hd.mpr ⟨hφ1, hΔ'⟩
      have hp0 : isStrictPiB1 (φ.substNum x .zero) = false := by
        simp [isStrictPiB1, hasNoStrQuant_substNum, hnsφ]
      have hpt : isStrictPiB1 (φ.substNum x t) = false := by
        simp [isStrictPiB1, hasNoStrQuant_substNum, hnsφ]
      have hp1 : isStrictPiB1 (φ.substNum x (.add (.var x) .one)) = false := by
        simp [isStrictPiB1, hasNoStrQuant_substNum, hnsφ]
      have hsf : isStrictSigmaB1 φ = false := by simp [isStrictSigmaB1, hnsφ]
      have hltf : isStrictSigmaB1 (.s0 (.lt (.var x) t)) = false := rfl
      have hlenB := vi0_extract_length dBase hΓ hΔb hsIn
      simp only [outSlots, hp0, Bool.false_eq_true, ↓reduceIte, filterMap_outRightSlot_cons,
        List.nil_append, List.singleton_append, List.length_cons, List.length_append] at hlenB
      have hlenS := vi0_extract_length dStep hΓs hΔs
      have hlenS0 : ∀ hs, (vi0_extract dStep hs).length =
          (Δ.filterMap outRightSlot).length + 1 + (2 + (Γ.filterMap outLeftSlot).length) := by
        intro hs; rw [hlenS hs]; simp [outSlots, hp1, hltf, hsf, List.length_append]; omega
      dsimp only [vi0_extract]
      rw [List.length_cons, List.length_zipWith]
      have hS_len : ∀ hs, (removeAt (Δ.filterMap outRightSlot).length
          (removeAt (Δ.filterMap outRightSlot).length ((vi0_extract dStep hs).drop 1))).length =
          (outSlots Γ Δ).length := by
        intro hs
        rw [removeAt_length _ _ (by
            rw [removeAt_length _ _ (by rw [List.length_drop, hlenS0 hs]; omega),
              List.length_drop, hlenS0 hs]; omega),
          removeAt_length _ _ (by rw [List.length_drop, hlenS0 hs]; omega),
          List.length_drop, hlenS0 hs]
        simp [outSlots]; omega
      rw [List.length_drop, hlenB, hS_len _]
      simp only [outSlots, hpt, Bool.false_eq_true, ↓reduceIte, filterMap_outRightSlot_cons,
        List.nil_append, List.singleton_append, List.length_cons, List.length_append]
      omega

end PNP.SecondOrderPHHierarchy
