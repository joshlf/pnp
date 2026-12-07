import PNP.OracleComplexityClasses
import PNP.NaturalProofsBarrier
import PNP.WilliamsPolynomialMethod
import PNP.OraclePhysicalTransducer
import PNP.SelfReduciblePSPACE
import PNP.OracleCounterexample
import Mathlib.Data.ZMod.Defs

/-!
# Algebrization Barrier, Multilinear Extensions, Sumcheck, and the Three-Barriers Synthesis

This module formalizes the **Aaronson–Wigderson (2009) Algebrization Barrier** and
integrates it with Baker–Gill–Solovay relativization and Razborov–Rudich natural proofs:

1. **Constructive Prime Fields, Univariate Division, and Schwartz–Zippel:**
   Defines prime moduli `IsPrimeModulus p` and constructive inverse `zmodInv` on `ZMod p`,
   implements univariate synthetic division `uPolyDivLinear` with `univar_root_count_le`,
   builds the recursive multivariate tower `PolyTower p n`, and proves the
   **Schwartz–Zippel lemma** (`schwartzZippel_count_le`: `≤ d * p ^ (n - 1)` roots).
2. **Multilinear Oracle Extensions (`mleExt` / `mlePoly`):**
   Proves Boolean agreement (`mleExt_agrees_bool`), coordinate multilinearity
   (`mleExt_multilinear`), uniqueness (`mleExt_unique` and `mleExt_unique_poly`),
   pair-oracle linearity, and the odd-prime midpoint identity (`mleExt_half_sum`).
3. **Algebraic Query Complexity and Sumcheck Algebrization:**
   Defines algebraic decision trees `AlgQueryTree` over `(ZMod p)^n`, formalizes
   interactive Sumcheck (`sumcheckVerify`) over black-box `V` (`sumcheck_completeness` and
   `sumcheck_soundness_count`), and mechanizes Shamir's QBF arithmetization (`arithQBF_correct`).
4. **Aaronson–Wigderson Collapse and Separation Barriers:**
   - *Collapse:* Constructs `algExtOracle algFixOracle`, `algExtOracle bstar`, and
     `algExtOracle bstarQBF` collapsing `InNPA (algExtOracle algFixOracle)` to `InPA`
     (`algebrizing_collapse_np_subseteq_p_tilde`, `algebrizing_collapse_pspace_qbf`).
   - *Query & Separation Barriers:* Proves `2^(2^n) ≤ p^(2*d)` for `AlgQueryTree`
     (`algebrizing_disj_query_lower_bound`), degree-`n` walls `andPoly_degree_ge` /
     `orPoly_degree_ge`, and constructs `sepOracle` separating both `NP^{sepOracle} ⊈
     P^{\tilde{sepOracle}}` and `NP^{\tilde{sepOracle}} ⊈ P^{sepOracle}`
     (`algebrizing_separation_np_not_in_p_tilde`).
5. **Unified Three Classical Barriers Theorem (`three_barriers_p_vs_np_synthesis`):**
   Packages Baker–Gill–Solovay Relativization, Razborov–Rudich Natural Proofs, and
   Aaronson–Wigderson Algebrization in a single unified theorem (plus
   `three_barriers_with_nonextensional_counterexample` under `[Consistent Peano]`).

**Scope boundary.** All complexity separations and collapses here are relativized,
algebraically relativized, or in restricted query/polynomial models. Unrelativized
`P vs NP` remains open and is not claimed.
-/

namespace PNP.AlgebrizationBarrier

open PNP.OracleCircuit PNP.OracleTapeMachine PNP.CircuitClosureOracle PNP.CircuitClosureCollapse
open PNP.OracleComplexityClasses PNP.OracleCircuitVerifier PNP.OraclePhysicalTransducer
open PNP.NaturalProofsBarrier PNP.WilliamsPolynomialMethod PNP.SelfReduciblePSPACE

/-! ## Section 1: Constructive Prime Fields, Univariate Roots, and Schwartz–Zippel -/

/-- Constructive characterization of a prime modulus `p ≥ 2` as a finite integral
domain modulus: `0 ≠ 1` and no nonzero `a, b < p` satisfy `(a * b) % p = 0`. -/
def IsPrimeModulus (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, a < p → b < p → (a * b) % p = 0 → a = 0 ∨ b = 0

/-- Boolean decision procedure checking `IsPrimeModulus p`. -/
def isPrimeModulusBool (p : Nat) : Bool :=
  decide (2 ≤ p) &&
    (List.range p).all fun a =>
      (List.range p).all fun b => decide ((a * b) % p ≠ 0 ∨ a = 0 ∨ b = 0)

/-- Exact equivalence between `isPrimeModulusBool p = true` and `IsPrimeModulus p`. -/
theorem isPrimeModulusBool_eq_true_iff (p : Nat) :
    isPrimeModulusBool p = true ↔ IsPrimeModulus p := by
  unfold isPrimeModulusBool IsPrimeModulus
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨fun ⟨hp, hall⟩ => ⟨hp, fun a b ha hb hmod => ?_⟩, fun ⟨hp, hall⟩ => ⟨hp, fun a ha b hb => ?_⟩⟩
  · rcases hall a ha b hb with hne | rfl | rfl <;> [exact absurd hmod hne; exact Or.inl rfl; exact Or.inr rfl]
  · by_cases h0 : (a * b) % p = 0
    · rcases hall a b ha hb h0 with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
    · exact Or.inl h0

/-- Concrete prime witness `2`. -/
theorem isPrimeModulus_2 : IsPrimeModulus 2 := (isPrimeModulusBool_eq_true_iff 2).mp (by decide)

/-- Concrete prime witness `3`. -/
theorem isPrimeModulus_3 : IsPrimeModulus 3 := (isPrimeModulusBool_eq_true_iff 3).mp (by decide)

/-- Concrete prime witness `5`. -/
theorem isPrimeModulus_5 : IsPrimeModulus 5 := (isPrimeModulusBool_eq_true_iff 5).mp (by decide)

/-- Concrete prime witness `17`. -/
theorem isPrimeModulus_17 : IsPrimeModulus 17 := (isPrimeModulusBool_eq_true_iff 17).mp (by decide)

/-- Helper proving `1 ≠ 0` in `ZMod p` whenever `2 ≤ p`. -/
theorem zmod_one_ne_zero {p : Nat} (hp : 2 ≤ p) : (1 : ZMod p) ≠ 0 := by
  cases p with
  | zero => omega
  | succ m =>
      intro h; have hv : (1 : Fin (m + 1)).val = (0 : Fin (m + 1)).val := congrArg Fin.val h
      rw [show (1 : Fin (m + 1)).val = 1 % (m + 1) from rfl, Nat.mod_eq_of_lt hp, Fin.val_zero] at hv
      exact Nat.one_ne_zero hv

/-- Integral-domain cancellation law over `ZMod p` for any `IsPrimeModulus p`. -/
theorem zmod_mul_eq_zero {p : Nat} (hp : IsPrimeModulus p) (x y : ZMod p) (hxy : x * y = 0) :
    x = 0 ∨ y = 0 := by
  cases p with
  | zero => exact absurd hp.1 (by omega)
  | succ m =>
      rcases hp.2 x.val y.val x.isLt y.isLt (congrArg Fin.val hxy) with hx | hy
      · exact Or.inl (Fin.ext hx)
      · exact Or.inr (Fin.ext hy)

/-- Enumeration of all elements of `ZMod p` (`[]` for `p = 0`, `List.finRange p` for `p ≥ 1`). -/
def zmodList : (p : Nat) → List (ZMod p)
  | 0 => []
  | m + 1 => List.finRange (m + 1)

/-- Length of `zmodList p` equals `p` for every `1 ≤ p`. -/
theorem zmodList_length {p : Nat} (hp : 1 ≤ p) : (zmodList p).length = p :=
  match p, hp with | _ + 1, _ => List.length_finRange

/-- Every element of `ZMod p` occurs in `zmodList p` when `1 ≤ p`. -/
theorem mem_zmodList {p : Nat} (hp : 1 ≤ p) (x : ZMod p) : x ∈ zmodList p :=
  match p, hp with | _ + 1, _ => List.mem_finRange x

/-- `zmodList p` contains no duplicate elements. -/
theorem zmodList_nodup : ∀ p : Nat, (zmodList p).Nodup
  | 0 => List.nodup_nil
  | m + 1 => List.nodup_finRange (m + 1)

/-- Constructive multiplicative inverse on `ZMod p` under `IsPrimeModulus p`,
computed by searching `zmodList p` without `Classical.choice`. -/
def zmodInv (p : Nat) (x : ZMod p) : ZMod p :=
  ((zmodList p).find? fun y => decide (x * y = 1)).getD 0

private def eraseOne {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | y :: ys => if y = a then ys else y :: eraseOne a ys

private theorem mem_eraseOne_of_ne {α : Type} [DecidableEq α] {a b : α} (hne : b ≠ a) :
    ∀ {l : List α}, b ∈ l → b ∈ eraseOne a l
  | [], h => by cases h
  | y :: ys, h => by
      simp only [eraseOne]; by_cases hy : y = a
      · subst hy; simpa [hne] using h
      · simp only [hy, ↓reduceIte]
        rcases List.mem_cons.mp h with rfl | hys
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (mem_eraseOne_of_ne hne hys)

private theorem length_eraseOne_mem {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → (eraseOne a l).length + 1 = l.length
  | [], h => by cases h
  | y :: _, h => by
      simp only [eraseOne]; by_cases hy : y = a
      · simp [hy]
      · simp only [hy, ↓reduceIte, List.length_cons]
        exact congrArg Nat.succ (length_eraseOne_mem ((List.mem_cons.mp h).resolve_left (Ne.symm hy)))

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, l₂, hl₁, hs => by
      obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hl₁
      have ih := nodup_length_le_of_subset tl (eraseOne a l₂) htl_nd fun x hx =>
        mem_eraseOne_of_ne (fun heq => ha_not (by subst heq; exact hx)) (hs x (List.mem_cons_of_mem a hx))
      have her := length_eraseOne_mem (hs a List.mem_cons_self); rw [List.length_cons]; omega

/-- Exact inverse identity `x * zmodInv p x = 1` for every nonzero `x : ZMod p`
when `IsPrimeModulus p`. -/
theorem zmod_mul_inv_cancel {p : Nat} (hp : IsPrimeModulus p) {x : ZMod p} (hx : x ≠ 0) :
    x * zmodInv p x = 1 := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hinj : Function.Injective (fun y : ZMod p => x * y) := fun y₁ y₂ heq =>
    sub_eq_zero.mp ((zmod_mul_eq_zero hp x (y₁ - y₂)
      (by change x * y₁ = x * y₂ at heq; rw [mul_sub, heq, sub_self])).resolve_left hx)
  let mapped := (zmodList p).map (fun y : ZMod p => x * y)
  have hone_mem : (1 : ZMod p) ∈ mapped := by
    by_cases hm : (1 : ZMod p) ∈ mapped
    · exact hm
    · have hlen := nodup_length_le_of_subset ((1 : ZMod p) :: mapped) (zmodList p)
        (List.nodup_cons.mpr ⟨hm, (zmodList_nodup p).map hinj⟩) (fun z _ => mem_zmodList hp1 z)
      simp only [List.length_cons, List.length_map, zmodList_length hp1, mapped] at hlen; omega
  obtain ⟨y₀, _, hy₀⟩ := List.mem_map.mp hone_mem
  cases hf : (zmodList p).find? fun z => decide (x * z = 1) with
  | none => exact absurd trivial (by simpa [hy₀] using List.find?_eq_none.mp hf y₀ (mem_zmodList hp1 y₀))
  | some _ =>
      simp [zmodInv, hf, of_decide_eq_true (List.find?_some (p := fun z : ZMod p => decide (x * z = 1)) hf)]

/-- Non-dependent vector prepend `consVec a t : Fin (n + 1) → α`. -/
def consVec {α : Type} {n : Nat} (a : α) (t : Fin n → α) : Fin (n + 1) → α :=
  fun i => Fin.cases a t i

/-- Head coordinate of `consVec a t` equals `a`. -/
@[simp] theorem consVec_zero {α : Type} {n : Nat} (a : α) (t : Fin n → α) :
    consVec a t 0 = a := rfl

/-- Tail coordinate `j.succ` of `consVec a t` equals `t j`. -/
@[simp] theorem consVec_succ {α : Type} {n : Nat} (a : α) (t : Fin n → α) (j : Fin n) :
    consVec a t j.succ = t j := rfl

/-- `Fin.tail (consVec a t)` equals `t`. -/
@[simp] theorem tail_consVec {α : Type} {n : Nat} (a : α) (t : Fin n → α) :
    Fin.tail (consVec a t) = t := rfl

/-- Injectivity of `consVec` in both head and tail arguments. -/
theorem consVec_inj {α : Type} {n : Nat} {a₁ a₂ : α} {t₁ t₂ : Fin n → α}
    (h : consVec a₁ t₁ = consVec a₂ t₂) : a₁ = a₂ ∧ t₁ = t₂ :=
  ⟨congrFun h 0, funext fun j => congrFun h j.succ⟩

/-- Reconstructing any vector `x : Fin (n + 1) → α` from its head and tail. -/
theorem consVec_self_tail {α : Type} {n : Nat} (x : Fin (n + 1) → α) :
    consVec (x 0) (Fin.tail x) = x := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

/-- Coordinate update helper `updateFin x i t` setting coordinate `i` to `t`. -/
def updateFin {α : Type} {n : Nat} (x : Fin n → α) (i : Fin n) (t : α) : Fin n → α :=
  fun j => if j = i then t else x j

/-- Updating coordinate `0` of `consVec a xt` produces `consVec t xt`. -/
theorem updateFin_consVec_zero {α : Type} {n : Nat} (a t : α) (xt : Fin n → α) :
    updateFin (consVec a xt) 0 t = consVec t xt :=
  funext (Fin.cases (by simp [updateFin]) fun j => by simp [updateFin, Fin.succ_ne_zero])

/-- Updating coordinate `k.succ` of `consVec a xt` updates `xt` at `k`. -/
theorem updateFin_consVec_succ {α : Type} {n : Nat} (a t : α) (xt : Fin n → α) (k : Fin n) :
    updateFin (consVec a xt) k.succ t = consVec a (updateFin xt k t) :=
  funext (Fin.cases (by simp [updateFin, (Fin.succ_ne_zero k).symm])
    fun j => by simp [updateFin, Fin.succ_inj])

/-- Constructive enumeration of all `p ^ n` field vectors in `Fin n → ZMod p`. -/
def allFieldPoints (p : Nat) : (n : Nat) → List (Fin n → ZMod p)
  | 0 => [Fin.elim0]
  | n + 1 => (zmodList p).flatMap fun x0 => (allFieldPoints p n).map fun xt => consVec x0 xt

private theorem list_sum_replicate_nat (k c : Nat) : (List.replicate k c).sum = k * c := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- Exact length `(allFieldPoints p n).length = p ^ n` for `1 ≤ p`. -/
theorem allFieldPoints_length {p : Nat} (hp : 1 ≤ p) : ∀ n : Nat, (allFieldPoints p n).length = p ^ n
  | 0 => rfl
  | n + 1 => by
      simp only [allFieldPoints, List.length_flatMap, List.length_map,
        allFieldPoints_length hp n, List.map_const', zmodList_length hp,
        list_sum_replicate_nat, Nat.pow_succ']

private theorem nodup_flatMap_pair {α β γ : Type} (l₁ : List α) (l₂ : List β) (f : α → β → γ)
    (hl₁ : l₁.Nodup) (hl₂ : l₂.Nodup)
    (hf : ∀ a₁ b₁ a₂ b₂, f a₁ b₁ = f a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    (l₁.flatMap fun a => l₂.map (f a)).Nodup := by
  induction l₁ with
  | nil => exact List.nodup_nil
  | cons a _ ih =>
      obtain ⟨ha, htl⟩ := List.nodup_cons.mp hl₁
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hl₂.map (fun _ _ h => (hf a _ a _ h).2), ih htl, fun x hx₁ y hy heq => ?_⟩
      subst heq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
      obtain ⟨a', ha', hx₂⟩ := List.mem_flatMap.mp hy
      obtain ⟨_, _, heq'⟩ := List.mem_map.mp hx₂
      exact ha ((hf a' _ a _ heq').1 ▸ ha')

/-- `allFieldPoints p n` contains no duplicates. -/
theorem allFieldPoints_nodup (p : Nat) : ∀ n : Nat, (allFieldPoints p n).Nodup
  | 0 => List.nodup_singleton _
  | n + 1 => nodup_flatMap_pair (zmodList p) (allFieldPoints p n) consVec
      (zmodList_nodup p) (allFieldPoints_nodup p n) (fun _ _ _ _ h => consVec_inj h)

/-- Every vector `x : Fin n → ZMod p` appears in `allFieldPoints p n` when `1 ≤ p`. -/
theorem mem_allFieldPoints {p : Nat} (hp : 1 ≤ p) :
    ∀ {n : Nat} (x : Fin n → ZMod p), x ∈ allFieldPoints p n
  | 0, x => by rw [show x = Fin.elim0 from funext fun i => Fin.elim0 i]; exact List.mem_singleton.mpr rfl
  | _ + 1, x => by
      rw [← consVec_self_tail x]
      exact List.mem_flatMap.mpr ⟨x 0, mem_zmodList hp _,
        List.mem_map.mpr ⟨Fin.tail x, mem_allFieldPoints hp _, rfl⟩⟩

/-- Exact count of points `x ∈ (ZMod p)^n` where `f x = 0`. -/
def fieldZeroCount (p n : Nat) (f : (Fin n → ZMod p) → ZMod p) : Nat :=
  ((allFieldPoints p n).filter fun x => decide (f x = 0)).length

/-- Upper bound `fieldZeroCount p n f ≤ p ^ n` for any `1 ≤ p`. -/
theorem fieldZeroCount_le_pow {p : Nat} (hp : 1 ≤ p) (n : Nat)
    (f : (Fin n → ZMod p) → ZMod p) : fieldZeroCount p n f ≤ p ^ n :=
  Nat.le_trans (List.length_filter_le _ _) (by rw [allFieldPoints_length hp n])

/-- Convert a Boolean bit to `0` or `1` in `ZMod p`. -/
def boolToZMod (p : Nat) (b : Bool) : ZMod p := if b then 1 else 0

/-- Embed a Boolean tuple `Fin n → Bool` into `Fin n → ZMod p`. -/
def boolVec (p : Nat) {n : Nat} (b : Fin n → Bool) : Fin n → ZMod p :=
  fun i => boolToZMod p (b i)

/-- Enumeration of all `2 ^ n` Boolean tuples `Fin n → Bool`. -/
def allBoolVecs : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 => (allBoolVecs n).map (consVec false) ++ (allBoolVecs n).map (consVec true)

/-- `allBoolVecs n` has exact length `2 ^ n`. -/
@[simp] theorem allBoolVecs_length : ∀ n : Nat, (allBoolVecs n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by simp only [allBoolVecs, List.length_append, List.length_map, allBoolVecs_length n,
      Nat.pow_succ, Nat.mul_two]

/-- Every Boolean tuple `b : Fin n → Bool` appears in `allBoolVecs n`. -/
theorem mem_allBoolVecs : ∀ {n : Nat} (b : Fin n → Bool), b ∈ allBoolVecs n
  | 0, b => by rw [show b = Fin.elim0 from funext fun i => Fin.elim0 i]; exact List.mem_singleton.mpr rfl
  | _ + 1, b => by
      rw [← consVec_self_tail b]; cases b 0
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨Fin.tail b, mem_allBoolVecs _, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨Fin.tail b, mem_allBoolVecs _, rfl⟩)

/-- `allBoolVecs n` contains no duplicates. -/
theorem allBoolVecs_nodup : ∀ n : Nat, (allBoolVecs n).Nodup
  | 0 => List.nodup_singleton _
  | n + 1 => by
      rw [allBoolVecs, List.nodup_append]
      refine ⟨(allBoolVecs_nodup n).map (fun _ _ h => (consVec_inj h).2),
        (allBoolVecs_nodup n).map (fun _ _ h => (consVec_inj h).2), fun _ hx _ hy hxy => ?_⟩
      subst hxy; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; obtain ⟨_, _, heq⟩ := List.mem_map.mp hy
      cases (consVec_inj heq).1

/-! ### Univariate Polynomials, Synthetic Division, and Root Counting -/

/-- Univariate polynomial over `ZMod p` stored in ascending coefficient order
`[c₀, c₁, ..., cₖ]`, denoting `∑ i, cᵢ * X ^ i`. -/
abbrev UPoly (p : Nat) := List (ZMod p)

/-- Horner evaluation of a univariate polynomial `UPoly p` at `x : ZMod p`. -/
def evalUPoly (p : Nat) : UPoly p → ZMod p → ZMod p
  | [], _ => 0
  | c :: cs, x => c + x * evalUPoly p cs x

/-- Strip trailing zero coefficients from a `UPoly p`. -/
def uPolyTrim (p : Nat) : UPoly p → UPoly p
  | [] => []
  | c :: cs =>
      let t := uPolyTrim p cs
      if t.isEmpty && decide (c = 0) then [] else c :: t

/-- Structural nonzero check on `UPoly p` (`true` iff all coefficients vanish). -/
def uPolyIsZero (p : Nat) (P : UPoly p) : Bool :=
  (uPolyTrim p P).isEmpty

/-- Degree of a `UPoly p` (`0` on `[]` or `[c]`, and `k` on a trimmed list of length `k + 1`). -/
def uPolyDeg (p : Nat) (P : UPoly p) : Nat :=
  (uPolyTrim p P).length - 1

/-- Pointwise addition of univariate polynomials over `ZMod p`. -/
def uPolyAdd (p : Nat) : UPoly p → UPoly p → UPoly p
  | [], Q => Q
  | P, [] => P
  | a :: P, b :: Q => (a + b) :: uPolyAdd p P Q

/-- Negation of a univariate polynomial over `ZMod p`. -/
def uPolyNeg (p : Nat) (P : UPoly p) : UPoly p :=
  P.map (- ·)

/-- Subtraction of univariate polynomials over `ZMod p`. -/
def uPolySub (p : Nat) (P Q : UPoly p) : UPoly p :=
  uPolyAdd p P (uPolyNeg p Q)

/-- Evaluating `uPolyTrim p P` yields the exact same function as `evalUPoly p P`. -/
theorem evalUPoly_trim (p : Nat) : ∀ (P : UPoly p) (x : ZMod p),
    evalUPoly p (uPolyTrim p P) x = evalUPoly p P x
  | [], _ => rfl
  | c :: cs, x => by
      simp only [uPolyTrim]; split
      next h =>
        simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
        have ih := evalUPoly_trim p cs x; rw [h.1] at ih
        simp only [evalUPoly] at ih ⊢; rw [h.2, ← ih, mul_zero, add_zero]
      next => simp only [evalUPoly, evalUPoly_trim p cs x]

/-- Length of `uPolyTrim p P` is at most `P.length`. -/
theorem uPolyTrim_length_le (p : Nat) : ∀ P : UPoly p, (uPolyTrim p P).length ≤ P.length
  | [] => Nat.le_refl 0
  | _ :: cs => by
      have ih := uPolyTrim_length_le p cs
      simp only [uPolyTrim]; split
      · exact Nat.zero_le _
      · simp only [List.length_cons]; omega

/-- Evaluation of `uPolyAdd` is pointwise addition. -/
theorem evalUPoly_add (p : Nat) :
    ∀ (P Q : UPoly p) (x : ZMod p),
      evalUPoly p (uPolyAdd p P Q) x = evalUPoly p P x + evalUPoly p Q x
  | [], Q, _ => by simp [uPolyAdd, evalUPoly]
  | _ :: _, [], _ => by simp [uPolyAdd, evalUPoly]
  | a :: P, b :: Q, x => by simp only [uPolyAdd, evalUPoly, evalUPoly_add p P Q x]; ring

/-- Evaluation of `uPolyNeg` is pointwise negation. -/
theorem evalUPoly_neg (p : Nat) :
    ∀ (P : UPoly p) (x : ZMod p), evalUPoly p (uPolyNeg p P) x = -evalUPoly p P x
  | [], _ => by simp [uPolyNeg, evalUPoly]
  | a :: P, x => by
      change (-a) + x * evalUPoly p (uPolyNeg p P) x = -(a + x * evalUPoly p P x)
      rw [evalUPoly_neg p P x]; ring

/-- Evaluation of `uPolySub` is pointwise subtraction. -/
theorem evalUPoly_sub (p : Nat) (P Q : UPoly p) (x : ZMod p) :
    evalUPoly p (uPolySub p P Q) x = evalUPoly p P x - evalUPoly p Q x := by
  rw [uPolySub, evalUPoly_add, evalUPoly_neg, sub_eq_add_neg]

private theorem uPolyAdd_length_le (p : Nat) :
    ∀ P Q : UPoly p, (uPolyAdd p P Q).length ≤ max P.length Q.length
  | [], _ => Nat.le_max_right _ _
  | _ :: _, [] => Nat.le_max_left _ _
  | _ :: P, _ :: Q => by
      simp only [uPolyAdd, List.length_cons, Nat.succ_max_succ]
      exact Nat.succ_le_succ (uPolyAdd_length_le p P Q)

/-- Degree bound for `uPolySub`. -/
theorem uPolyDeg_sub_le (p : Nat) (P Q : UPoly p) :
    uPolyDeg p (uPolySub p P Q) ≤ max (P.length - 1) (Q.length - 1) := by
  have h1 := uPolyTrim_length_le p (uPolyAdd p P (uPolyNeg p Q))
  have h2 := uPolyAdd_length_le p P (uPolyNeg p Q)
  rw [show (uPolyNeg p Q).length = Q.length from List.length_map _] at h2
  unfold uPolyDeg uPolySub; omega

private theorem uPolyTrim_getLast_ne_zero (p : Nat) :
    ∀ (P : UPoly p) (h : uPolyTrim p P ≠ []), (uPolyTrim p P).getLast h ≠ 0
  | [], h => absurd rfl h
  | c :: cs, h => by
      simp only [uPolyTrim] at h ⊢; split at h
      · exact absurd rfl h
      · next hn =>
        split
        · contradiction
        · by_cases he : uPolyTrim p cs = []
          · simp only [he, List.isEmpty_nil, Bool.true_and, decide_eq_true_eq] at hn
            simpa [he] using hn
          · rw [List.getLast_cons he]; exact uPolyTrim_getLast_ne_zero p cs he

/-- Horner synthetic division of `P : UPoly p` by `(X - r)`, returning `(quotient, remainder)`. -/
def uPolyDivLinear (p : Nat) : UPoly p → ZMod p → UPoly p × ZMod p
  | [], _ => ([], 0)
  | c :: cs, r => let qr := uPolyDivLinear p cs r; (qr.2 :: qr.1, c + r * qr.2)

private theorem uPolyDivLinear_len (p : Nat) (r : ZMod p) :
    ∀ P : UPoly p, (uPolyDivLinear p P r).1.length = P.length
  | [] => rfl
  | _ :: cs => by simp [uPolyDivLinear, uPolyDivLinear_len p r cs]

private theorem uPolyDivLinear_eval (p : Nat) (r : ZMod p) :
    ∀ (P : UPoly p) (x : ZMod p),
      evalUPoly p P x = (x - r) * evalUPoly p (uPolyDivLinear p P r).1 x + (uPolyDivLinear p P r).2
  | [], _ => by simp [uPolyDivLinear, evalUPoly]
  | c :: cs, x => by
      have ih := uPolyDivLinear_eval p r cs x
      simp only [evalUPoly, uPolyDivLinear]; rw [ih]; ring

private theorem mem_eraseOne_imp {α : Type} [DecidableEq α] {r x : α} :
    ∀ {S : List α}, x ∈ eraseOne r S → x ∈ S
  | [], h => by cases h
  | y :: ys, h => by
      simp only [eraseOne] at h; split at h
      · exact List.mem_cons_of_mem _ h
      · rcases List.mem_cons.mp h with rfl | htl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_eraseOne_imp htl)

private theorem eraseOne_nodup {α : Type} [DecidableEq α] (r : α) :
    ∀ {S : List α}, S.Nodup → (eraseOne r S).Nodup
  | [], _ => List.nodup_nil
  | y :: ys, hS => by
      obtain ⟨hy_not, hys⟩ := List.nodup_cons.mp hS
      simp only [eraseOne]; split
      · exact hys
      · exact List.nodup_cons.mpr ⟨fun hm => hy_not (mem_eraseOne_imp hm), eraseOne_nodup r hys⟩

private theorem not_mem_eraseOne_of_nodup {α : Type} [DecidableEq α] (r : α) :
    ∀ {S : List α}, S.Nodup → r ∉ eraseOne r S
  | [], _ => by simp [eraseOne]
  | y :: ys, hS => by
      obtain ⟨hy_not, hys⟩ := List.nodup_cons.mp hS
      simp only [eraseOne]; by_cases hy : y = r
      · subst hy; simpa using hy_not
      · simp only [hy, ↓reduceIte, List.mem_cons]
        rintro (rfl | hm) <;> [exact hy rfl; exact not_mem_eraseOne_of_nodup r hys hm]

private theorem uPolyDivLinear_last_zero (p : Nat) (r : ZMod p) :
    ∀ (P : UPoly p) (h : (uPolyDivLinear p P r).1 ≠ []),
      (uPolyDivLinear p P r).1.getLast h = 0
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: d :: cs, _ => by
      have hne : (uPolyDivLinear p (d :: cs) r).1 ≠ [] := fun he => by
        have hl := congrArg List.length he; rw [uPolyDivLinear_len] at hl; cases hl
      change ((uPolyDivLinear p (d :: cs) r).2 :: (uPolyDivLinear p (d :: cs) r).1).getLast _ = 0
      rw [List.getLast_cons hne]; exact uPolyDivLinear_last_zero p r (d :: cs) hne

private theorem evalUPoly_dropLast_of_last_zero (p : Nat) (x : ZMod p) :
    ∀ (Q : UPoly p) (h : Q ≠ []), Q.getLast h = 0 → evalUPoly p Q.dropLast x = evalUPoly p Q x
  | [], h, _ => absurd rfl h
  | [a], _, ha => by have h0 : a = 0 := ha; subst h0; simp [evalUPoly]
  | _ :: b :: cs, _, hlast => by
      have hne : b :: cs ≠ [] := List.cons_ne_nil _ _
      simp only [List.dropLast_cons_of_ne_nil hne, evalUPoly,
        evalUPoly_dropLast_of_last_zero p x (b :: cs) hne (by simpa [List.getLast_cons hne] using hlast)]

private theorem uPolyDivLinear_dropLast_getLast (p : Nat) (r : ZMod p) :
    ∀ (a b : ZMod p) (cs : UPoly p)
      (h1 : (uPolyDivLinear p (a :: b :: cs) r).1.dropLast ≠ []),
      (a :: b :: cs).getLast (List.cons_ne_nil _ _) ≠ 0 →
      ((uPolyDivLinear p (a :: b :: cs) r).1.dropLast).getLast h1 =
        (a :: b :: cs).getLast (List.cons_ne_nil _ _)
  | _, b, [], _, _ => by
      have hne : [b] ≠ [] := List.cons_ne_nil _ _
      simp only [uPolyDivLinear, mul_zero, add_zero,
        List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
        List.dropLast_singleton, List.getLast_singleton, List.getLast_cons hne]
  | a, b, c :: cs, h1, h2 => by
      have hlen_q : (uPolyDivLinear p (b :: c :: cs) r).1.length = cs.length + 2 := by
        rw [uPolyDivLinear_len]; rfl
      have hne_dl : (uPolyDivLinear p (b :: c :: cs) r).1.dropLast ≠ [] := fun he => by
        have hl := congrArg List.length he; rw [List.length_dropLast, hlen_q, List.length_nil] at hl; omega
      have hres := uPolyDivLinear_dropLast_getLast p r b c cs hne_dl
        (by simpa [List.getLast_cons (List.cons_ne_nil b (c :: cs))] using h2)
      have hne_full : (uPolyDivLinear p (b :: c :: cs) r).2 ::
          (uPolyDivLinear p (b :: c :: cs) r).1.dropLast ≠ [] := List.cons_ne_nil _ _
      rw [show ((uPolyDivLinear p (a :: b :: c :: cs) r).1.dropLast).getLast h1 =
          ((uPolyDivLinear p (b :: c :: cs) r).2 ::
            (uPolyDivLinear p (b :: c :: cs) r).1.dropLast).getLast hne_full from by congr 1]
      rw [List.getLast_cons hne_dl, hres, List.getLast_cons (List.cons_ne_nil b (c :: cs))]

private theorem filter_eraseOne_length_le {α : Type} [DecidableEq α] (r : α) (f : α → Bool) :
    ∀ (S : List α), (S.filter f).length ≤ 1 + ((eraseOne r S).filter f).length
  | [] => Nat.zero_le _
  | y :: ys => by
      simp only [eraseOne]
      by_cases hy : y = r
      · subst hy
        simp only [↓reduceIte, List.filter_cons]
        cases f y with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
        | true => simp only [↓reduceIte, List.length_cons]; omega
      · simp only [hy, ↓reduceIte, List.filter_cons]
        have ih := filter_eraseOne_length_le r f ys
        cases f y with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
        | true => simp only [↓reduceIte, List.length_cons]; omega

private theorem filter_length_le_of_pointwise {α : Type} (p q : α → Bool) :
    ∀ (l : List α),
      (∀ x ∈ l, (if p x then 1 else 0) ≤ (if q x then 1 else 0)) →
      (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.le_refl 0
  | x :: xs, hsub => by
      have hx := hsub x List.mem_cons_self
      have hxs := filter_length_le_of_pointwise p q xs fun y hy => hsub y (List.mem_cons_of_mem _ hy)
      simp only [List.filter_cons]; cases hp : p x <;> cases hq : q x <;> simp_all; omega

private theorem filter_nodup_root_bound {p : Nat} (hp : IsPrimeModulus p) :
    ∀ (k : Nat) (P : UPoly p) (hP : P.length = k + 1),
      P.getLast (by intro he; rw [he] at hP; cases hP) ≠ 0 →
      ∀ (S : List (ZMod p)), S.Nodup →
      (S.filter fun x => decide (evalUPoly p P x = 0)).length ≤ k
  | 0, P, hP, hlast, S, _ => by
      rcases P with _ | ⟨_, _ | _⟩
      · cases hP
      · rw [List.filter_eq_nil_iff.mpr fun x _ => by
            simpa [evalUPoly, decide_eq_true_eq] using hlast]; rfl
      · simp only [List.length_cons] at hP; omega
  | k + 1, P, hP, hlast, S, hS => by
      rcases P with _ | ⟨a, _ | ⟨b, cs⟩⟩
      · cases hP
      · simp at hP
      · cases hf : (S.filter fun x => decide (evalUPoly p (a :: b :: cs) x = 0)) with
        | nil => exact Nat.zero_le _
        | cons r _ =>
            have hr_mem : r ∈ S.filter fun x => decide (evalUPoly p (a :: b :: cs) x = 0) := by
              rw [hf]; exact List.mem_cons_self
            have hr0 : evalUPoly p (a :: b :: cs) r = 0 :=
              of_decide_eq_true (List.mem_filter.mp hr_mem).2
            let qr := uPolyDivLinear p (a :: b :: cs) r
            have hrem0 : qr.2 = 0 := by
              have hev := uPolyDivLinear_eval p r (a :: b :: cs) r
              rw [hr0, sub_self, zero_mul, zero_add] at hev; exact hev.symm
            let Q := qr.1.dropLast
            have hQ_len : Q.length = k + 1 := by
              dsimp only [Q, qr]; rw [List.length_dropLast, uPolyDivLinear_len, hP]; omega
            have hne1 : qr.1 ≠ [] := fun he => by
              have hl := congrArg List.length he; dsimp only [qr] at hl
              rw [uPolyDivLinear_len] at hl; cases hl
            have hQ_ne : Q ≠ [] := fun he => by rw [he] at hQ_len; cases hQ_len
            have hQ_last : Q.getLast hQ_ne ≠ 0 := by
              dsimp only [Q, qr]; rw [uPolyDivLinear_dropLast_getLast p r a b cs hQ_ne hlast]; exact hlast
            have h_ih := filter_nodup_root_bound hp k Q hQ_len hQ_last (eraseOne r S) (eraseOne_nodup r hS)
            have h_le : ((eraseOne r S).filter fun x => decide (evalUPoly p (a :: b :: cs) x = 0)).length ≤
                ((eraseOne r S).filter fun x => decide (evalUPoly p Q x = 0)).length := by
              refine filter_length_le_of_pointwise _ _ _ fun x hx => ?_
              have hxr : x ≠ r := fun hEq => not_mem_eraseOne_of_nodup x hS (hEq ▸ hx)
              by_cases hPx : evalUPoly p (a :: b :: cs) x = 0
              · have hev := uPolyDivLinear_eval p r (a :: b :: cs) x
                rw [hrem0, add_zero, ← evalUPoly_dropLast_of_last_zero p x qr.1 hne1
                  (uPolyDivLinear_last_zero p r _ hne1)] at hev
                rcases zmod_mul_eq_zero hp (x - r) (evalUPoly p Q x) (hev.symm.trans hPx) with h1 | h2
                · exact absurd (sub_eq_zero.mp h1) hxr
                · simp only [h2, decide_true, ↓reduceIte]; split <;> omega
              · simp [hPx]
            have h_all := filter_eraseOne_length_le r
              (fun x => decide (evalUPoly p (a :: b :: cs) x = 0)) S
            rw [hf] at h_all; exact Nat.le_trans h_all (by omega)

/-- **Constructive Univariate Root Bound (`univar_root_count_le`):**
For any prime modulus `p` (`IsPrimeModulus p`), any nonzero univariate polynomial
`P : UPoly p` (`uPolyIsZero p P = false`), and any duplicate-free list `S`,
`P` has at most `uPolyDeg p P` roots in `S`. -/
theorem univar_root_count_le {p : Nat} (hp : IsPrimeModulus p) (P : UPoly p)
    (hP : uPolyIsZero p P = false) (S : List (ZMod p)) (hS : S.Nodup) :
    (S.filter fun x => decide (evalUPoly p P x = 0)).length ≤ uPolyDeg p P := by
  let T := uPolyTrim p P
  have hT_ne : T ≠ [] := fun h => by simp [uPolyIsZero, T, h] at hP
  have hT_len : T.length = (T.length - 1) + 1 := by
    cases h : T with | nil => exact absurd h hT_ne | cons _ _ => simp
  rw [show S.filter (fun x => decide (evalUPoly p P x = 0)) =
      S.filter (fun x => decide (evalUPoly p T x = 0)) from
    List.filter_congr fun x _ => by rw [evalUPoly_trim]]
  exact filter_nodup_root_bound hp (T.length - 1) T hT_len (uPolyTrim_getLast_ne_zero p P hT_ne) S hS

/-! ### Multivariate Polynomial Tower (`PolyTower`) and Schwartz–Zippel -/

/-- Recursive univariate-tower representation of multivariate polynomials in `n`
variables over `ZMod p`. At `0` variables a polynomial is a scalar `ZMod p`; at
`n + 1` variables it is a coefficient list `List (PolyTower p n)` representing
`∑ j, coeffs[j](x₁, ..., xₙ) * x₀ ^ j`. -/
@[reducible] def PolyTower (p : Nat) : Nat → Type
  | 0 => ZMod p
  | n + 1 => List (PolyTower p n)

/-- Constant polynomial in `0` variables. -/
abbrev PolyTower.scalar {p : Nat} (c : ZMod p) : PolyTower p 0 := c

/-- Polynomial in `n + 1` variables stored as ascending powers of variable `0`. -/
abbrev PolyTower.poly {p n : Nat} (coeffs : List (PolyTower p n)) : PolyTower p (n + 1) := coeffs

/-- Extract the coefficient list of a `PolyTower p (n + 1)`. -/
def PolyTower.coeffs {p n : Nat} (P : PolyTower p (n + 1)) : List (PolyTower p n) := P

/-- Evaluate a list of `PolyTower p n` polynomials as a univariate polynomial in `x0`. -/
def PolyTower.evalList {p n : Nat}
    (evalSub : PolyTower p n → (Fin n → ZMod p) → ZMod p) :
    List (PolyTower p n) → (Fin (n + 1) → ZMod p) → ZMod p
  | [], _ => 0
  | P₀ :: Ps, x => evalSub P₀ (Fin.tail x) + x 0 * PolyTower.evalList evalSub Ps x

/-- Evaluate a `PolyTower p n` at `x : Fin n → ZMod p`. -/
def PolyTower.eval {p : Nat} : {n : Nat} → PolyTower p n → (Fin n → ZMod p) → ZMod p
  | 0, c, _ => c
  | _ + 1, cs, x => PolyTower.evalList PolyTower.eval cs x

/-- Evaluation of `PolyTower.scalar c` returns `c`. -/
@[simp] theorem PolyTower.eval_scalar {p : Nat} (c : ZMod p) (x : Fin 0 → ZMod p) :
    PolyTower.eval (PolyTower.scalar c) x = c := rfl

/-- Evaluation of `PolyTower.poly cs` reduces to `PolyTower.evalList PolyTower.eval cs`. -/
@[simp] theorem PolyTower.eval_poly {p n : Nat} (cs : List (PolyTower p n)) (x : Fin (n + 1) → ZMod p) :
    PolyTower.eval (PolyTower.poly cs) x = PolyTower.evalList PolyTower.eval cs x := rfl

/-- Evaluation of `evalList` on `[]` is `0`. -/
@[simp] theorem PolyTower.evalList_nil {p n : Nat}
    (evalSub : PolyTower p n → (Fin n → ZMod p) → ZMod p) (x : Fin (n + 1) → ZMod p) :
    PolyTower.evalList evalSub ([] : List (PolyTower p n)) x = 0 := rfl

/-- Evaluation of `evalList` on `P₀ :: Ps` satisfies Horner's rule. -/
@[simp] theorem PolyTower.evalList_cons {p n : Nat}
    (evalSub : PolyTower p n → (Fin n → ZMod p) → ZMod p)
    (P₀ : PolyTower p n) (Ps : List (PolyTower p n)) (x : Fin (n + 1) → ZMod p) :
    PolyTower.evalList evalSub (P₀ :: Ps) x =
      evalSub P₀ (Fin.tail x) + x 0 * PolyTower.evalList evalSub Ps x := rfl

/-- Structural zero test on `PolyTower p n` (`true` iff all monomial coefficients vanish). -/
def PolyTower.isZero {p : Nat} : {n : Nat} → PolyTower p n → Bool
  | 0, c => decide ((c : ZMod p) = 0)
  | n + 1, Ps => (Ps : List (PolyTower p n)).all (fun Q => PolyTower.isZero Q)

/-- Canonical trimming of a coefficient list `List (PolyTower p n)`. -/
def PolyTower.trimList {p n : Nat} (trimSub : PolyTower p n → PolyTower p n) :
    List (PolyTower p n) → List (PolyTower p n)
  | [] => []
  | P₀ :: Ps =>
      let Q₀ := trimSub P₀; let Qs := PolyTower.trimList trimSub Ps
      if Qs.isEmpty && Q₀.isZero then [] else Q₀ :: Qs

/-- Canonical trimming of `PolyTower p n`, dropping trailing structurally zero layers. -/
def PolyTower.trim {p : Nat} : {n : Nat} → PolyTower p n → PolyTower p n
  | 0, c => c
  | _ + 1, Ps => PolyTower.trimList PolyTower.trim Ps

/-- Total degree helper over a list of `PolyTower p n` coefficients starting at `x₀`-power `j`. -/
def PolyTower.listTotalDeg {p n : Nat} (subDeg : PolyTower p n → Nat) :
    Nat → List (PolyTower p n) → Nat
  | _, [] => 0
  | j, Q :: Qs =>
      let rest := PolyTower.listTotalDeg subDeg (j + 1) Qs
      if Q.isZero then rest else max (j + subDeg Q) rest

/-- Total degree of `P : PolyTower p n` (`0` on constants or zero polynomials). -/
def PolyTower.totalDeg {p : Nat} : {n : Nat} → PolyTower p n → Nat
  | 0, _ => 0
  | _ + 1, Ps => PolyTower.listTotalDeg PolyTower.totalDeg 0 Ps

/-- Structural multilinearity of `P : PolyTower p n`: after trimming, every variable
has individual degree at most `1`. -/
def PolyTower.IsMultilinear {p : Nat} : {n : Nat} → PolyTower p n → Prop
  | 0, _ => True
  | n + 1, Ps => (PolyTower.trim (PolyTower.poly Ps)).coeffs.length ≤ 2 ∧
      ∀ Q : PolyTower p n, Q ∈ (Ps : List (PolyTower p n)) → Q.IsMultilinear

/-- Constant polynomial in `PolyTower p n`. -/
def PolyTower.const (p : Nat) : (n : Nat) → ZMod p → PolyTower p n
  | 0, c => PolyTower.scalar c
  | n + 1, c => PolyTower.poly (if c = 0 then [] else [PolyTower.const p n c])

/-- Coordinate variable `xᵢ` in `PolyTower p n`. -/
def PolyTower.var (p : Nat) : {n : Nat} → Fin n → PolyTower p n
  | 0, i => Fin.elim0 i
  | n + 1, i => Fin.cases (PolyTower.poly [PolyTower.const p n 0, PolyTower.const p n 1])
      (fun j => PolyTower.poly [PolyTower.var p j]) i

/-- Pointwise addition of `PolyTower p n` coefficient lists. -/
def PolyTower.addList {p n : Nat} (addSub : PolyTower p n → PolyTower p n → PolyTower p n) :
    List (PolyTower p n) → List (PolyTower p n) → List (PolyTower p n)
  | [], Qs => Qs
  | Ps, [] => Ps
  | P₀ :: Ps, Q₀ :: Qs => addSub P₀ Q₀ :: PolyTower.addList addSub Ps Qs

/-- Pointwise addition on `PolyTower p n`. -/
def PolyTower.add {p : Nat} : {n : Nat} → PolyTower p n → PolyTower p n → PolyTower p n
  | 0, a, b => (a : ZMod p) + (b : ZMod p)
  | _ + 1, Ps, Qs => PolyTower.addList PolyTower.add Ps Qs

/-- Pointwise negation on `PolyTower p n`. -/
def PolyTower.neg {p : Nat} : {n : Nat} → PolyTower p n → PolyTower p n
  | 0, a => -(a : ZMod p)
  | n + 1, Ps => (Ps : List (PolyTower p n)).map (fun Q => PolyTower.neg Q)

/-- Pointwise subtraction on `PolyTower p n`. -/
def PolyTower.sub {p : Nat} {n : Nat} (P Q : PolyTower p n) : PolyTower p n :=
  PolyTower.add P (PolyTower.neg Q)

/-- Scalar multiplication on `PolyTower p n`. -/
def PolyTower.scale {p : Nat} (c : ZMod p) : {n : Nat} → PolyTower p n → PolyTower p n
  | 0, a => c * (a : ZMod p)
  | n + 1, Ps => (Ps : List (PolyTower p n)).map (fun Q => PolyTower.scale c Q)

/-- Multiplication of coefficient lists using `mulSub` and `addSub`. -/
def PolyTower.mulList {p n : Nat}
    (mulSub : PolyTower p n → PolyTower p n → PolyTower p n)
    (addSub : PolyTower p n → PolyTower p n → PolyTower p n) :
    List (PolyTower p n) → List (PolyTower p n) → List (PolyTower p n)
  | [], _ => []
  | P₀ :: Ps, Q =>
      PolyTower.addList addSub (Q.map (mulSub P₀))
        (PolyTower.const p n 0 :: PolyTower.mulList mulSub addSub Ps Q)

/-- Multiplication of `PolyTower p n` polynomials. -/
def PolyTower.mul {p : Nat} : {n : Nat} → PolyTower p n → PolyTower p n → PolyTower p n
  | 0, a, b => (a : ZMod p) * (b : ZMod p)
  | _ + 1, Ps, Qs => PolyTower.mulList PolyTower.mul PolyTower.add Ps Qs

/-- Evaluation of `P : PolyTower p (n + 1)` at `consVec x0 xt` equals univariate
evaluation of `P.coeffs.map (·.eval xt)` at `x0`. -/
theorem PolyTower.eval_eq_evalUPoly {p n : Nat} (P : PolyTower p (n + 1))
    (x0 : ZMod p) (xt : Fin n → ZMod p) :
    P.eval (consVec x0 xt) = evalUPoly p (P.coeffs.map fun Q => Q.eval xt) x0 := by
  let cs : List (PolyTower p n) := P
  change (PolyTower.poly cs).eval (consVec x0 xt) = evalUPoly p (cs.map fun Q => Q.eval xt) x0
  simp only [PolyTower.eval_poly]
  induction cs with
  | nil => rfl
  | cons P₀ Ps ih =>
      simp only [PolyTower.evalList_cons, consVec_zero, tail_consVec, List.map_cons, evalUPoly]
      rw [ih]

/-- Evaluation of `PolyTower.const p n c` is identically `c`. -/
theorem PolyTower.eval_const {p : Nat} :
    ∀ (n : Nat) (c : ZMod p) (x : Fin n → ZMod p), (PolyTower.const p n c).eval x = c
  | 0, _, _ => rfl
  | n + 1, c, x => by
      simp only [PolyTower.const, PolyTower.eval_poly]
      by_cases hc : c = 0
      · subst hc; simp
      · simp only [hc, ↓reduceIte, PolyTower.evalList_cons, PolyTower.evalList_nil, mul_zero,
          add_zero]
        exact PolyTower.eval_const n c (Fin.tail x)

/-- Evaluation of `PolyTower.var p i` equals `x i`. -/
theorem PolyTower.eval_var {p : Nat} :
    ∀ {n : Nat} (i : Fin n) (x : Fin n → ZMod p), (PolyTower.var p i).eval x = x i
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, x => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [PolyTower.var, PolyTower.eval_const]
      · simp only [PolyTower.var, Fin.cases_succ, PolyTower.eval_poly, PolyTower.evalList_cons,
          PolyTower.evalList_nil, mul_zero, add_zero]
        exact PolyTower.eval_var j (Fin.tail x)

private theorem PolyTower.evalList_addList {p n : Nat}
    (addSub : PolyTower p n → PolyTower p n → PolyTower p n)
    (hadd : ∀ P Q y, (addSub P Q).eval y = P.eval y + Q.eval y) :
    ∀ (Ps Qs : List (PolyTower p n)) (x : Fin (n + 1) → ZMod p),
      PolyTower.evalList PolyTower.eval (PolyTower.addList addSub Ps Qs) x =
        PolyTower.evalList PolyTower.eval Ps x + PolyTower.evalList PolyTower.eval Qs x
  | [], Qs, x => by simp [PolyTower.addList]
  | P₀ :: Ps, [], x => by simp [PolyTower.addList]
  | P₀ :: Ps, Q₀ :: Qs, x => by
      simp only [PolyTower.addList, PolyTower.evalList_cons, hadd P₀ Q₀ (Fin.tail x),
        PolyTower.evalList_addList addSub hadd Ps Qs x]
      ring

/-- Evaluation of `PolyTower.add` is pointwise addition. -/
theorem PolyTower.eval_add {p : Nat} :
    ∀ {n : Nat} (P Q : PolyTower p n) (x : Fin n → ZMod p),
      (PolyTower.add P Q).eval x = P.eval x + Q.eval x
  | 0, _, _, _ => rfl
  | _ + 1, Ps, Qs, x =>
      PolyTower.evalList_addList PolyTower.add (fun P Q y => PolyTower.eval_add P Q y) Ps Qs x

private theorem PolyTower.evalList_map_scale {p n : Nat} (f : PolyTower p n → PolyTower p n)
    (c : ZMod p) (x : Fin (n + 1) → ZMod p)
    (hf : ∀ Q, (f Q).eval (Fin.tail x) = c * Q.eval (Fin.tail x)) :
    ∀ Rs : List (PolyTower p n),
      PolyTower.evalList PolyTower.eval (Rs.map f) x = c * PolyTower.evalList PolyTower.eval Rs x
  | [] => by simp
  | r₀ :: rs => by
      simp only [List.map_cons, PolyTower.evalList_cons, hf r₀,
        PolyTower.evalList_map_scale f c x hf rs, mul_add, mul_left_comm c (x 0)]

/-- Evaluation of `PolyTower.neg` is pointwise negation. -/
theorem PolyTower.eval_neg {p : Nat} :
    ∀ {n : Nat} (P : PolyTower p n) (x : Fin n → ZMod p), (PolyTower.neg P).eval x = -P.eval x
  | 0, _, _ => rfl
  | _ + 1, Ps, x => by
      change PolyTower.evalList PolyTower.eval ((Ps : List _).map PolyTower.neg) x = -_
      simpa [neg_one_mul] using PolyTower.evalList_map_scale PolyTower.neg (-1) x
        (fun Q => by rw [PolyTower.eval_neg Q, neg_one_mul]) Ps

/-- Evaluation of `PolyTower.sub` is pointwise subtraction. -/
theorem PolyTower.eval_sub {p : Nat} {n : Nat} (P Q : PolyTower p n) (x : Fin n → ZMod p) :
    (PolyTower.sub P Q).eval x = P.eval x - Q.eval x := by
  rw [PolyTower.sub, PolyTower.eval_add, PolyTower.eval_neg, sub_eq_add_neg]

/-- Evaluation of `PolyTower.scale` is scalar multiplication. -/
theorem PolyTower.eval_scale {p : Nat} (c : ZMod p) :
    ∀ {n : Nat} (P : PolyTower p n) (x : Fin n → ZMod p), (PolyTower.scale c P).eval x = c * P.eval x
  | 0, _, _ => rfl
  | _ + 1, Ps, x =>
      PolyTower.evalList_map_scale (PolyTower.scale c) c x (fun Q => PolyTower.eval_scale c Q _) Ps

/-- Evaluation of `PolyTower.mul` is pointwise multiplication. -/
theorem PolyTower.eval_mul {p : Nat} :
    ∀ {n : Nat} (P Q : PolyTower p n) (x : Fin n → ZMod p), (PolyTower.mul P Q).eval x = P.eval x * Q.eval x
  | 0, _, _, _ => rfl
  | n + 1, Ps, Qs, x => by
      change PolyTower.evalList PolyTower.eval (PolyTower.mulList PolyTower.mul PolyTower.add Ps Qs) x =
        PolyTower.evalList PolyTower.eval Ps x * PolyTower.evalList PolyTower.eval Qs x
      induction (Ps : List (PolyTower p n)) with
      | nil => simp [PolyTower.mulList]
      | cons P₀ _ ih =>
          have hmap := PolyTower.evalList_map_scale (PolyTower.mul P₀) (P₀.eval (Fin.tail x)) x
            (fun r => PolyTower.eval_mul P₀ r (Fin.tail x)) Qs
          simp only [PolyTower.mulList, PolyTower.evalList_addList PolyTower.add
            (fun A B y => PolyTower.eval_add A B y), hmap, PolyTower.evalList_cons,
            PolyTower.eval_const, zero_add, ih]
          rw [add_mul, mul_assoc (x 0)]

/-- Structural zero implies pointwise zero evaluation. -/
theorem PolyTower.eval_eq_zero_of_isZero {p : Nat} :
    ∀ {n : Nat} {P : PolyTower p n}, P.isZero = true → ∀ x : Fin n → ZMod p, P.eval x = 0
  | 0, c, hc, _ => by simpa [PolyTower.isZero] using hc
  | n + 1, Ps, hP, x => by
      change (Ps : List (PolyTower p n)).all PolyTower.isZero = true at hP
      change PolyTower.evalList PolyTower.eval Ps x = 0
      induction (Ps : List (PolyTower p n)) with
      | nil => rfl
      | cons P₀ _ ih =>
          simp only [List.all_cons, Bool.and_eq_true] at hP
          simp only [PolyTower.evalList_cons, PolyTower.eval_eq_zero_of_isZero hP.1,
            ih hP.2, mul_zero, add_zero]

/-- Trimming preserves polynomial evaluation everywhere. -/
theorem PolyTower.eval_trim {p : Nat} :
    ∀ {n : Nat} (P : PolyTower p n) (x : Fin n → ZMod p), (PolyTower.trim P).eval x = P.eval x
  | 0, _, _ => rfl
  | n + 1, Ps, x => by
      change PolyTower.evalList PolyTower.eval (PolyTower.trimList PolyTower.trim Ps) x =
        PolyTower.evalList PolyTower.eval Ps x
      induction (Ps : List (PolyTower p n)) with
      | nil => rfl
      | cons P₀ Ps ih =>
          simp only [PolyTower.trimList]; split
          next h =>
            simp only [Bool.and_eq_true, List.isEmpty_iff] at h
            have h0 := (PolyTower.eval_trim P₀ _).symm.trans
              (PolyTower.eval_eq_zero_of_isZero h.2 (Fin.tail x))
            have hs : PolyTower.evalList PolyTower.eval Ps x = 0 := by rw [← ih, h.1]; rfl
            simp only [PolyTower.evalList_cons, h0, hs, mul_zero, add_zero, PolyTower.evalList_nil]
          next => simp only [PolyTower.evalList_cons, PolyTower.eval_trim P₀, ih]

private theorem PolyTower.isZero_trim_iff {p : Nat} :
    ∀ {n : Nat} (P : PolyTower p n), (PolyTower.trim P).isZero = P.isZero
  | 0, _ => rfl
  | n + 1, Ps => by
      change (PolyTower.trimList PolyTower.trim Ps).all PolyTower.isZero =
        (Ps : List (PolyTower p n)).all PolyTower.isZero
      induction (Ps : List (PolyTower p n)) with
      | nil => rfl
      | cons P₀ Ps ih =>
          have ih0 := PolyTower.isZero_trim_iff P₀
          simp only [PolyTower.trimList]; split
          next h =>
            simp only [Bool.and_eq_true, List.isEmpty_iff] at h
            have hs : Ps.all PolyTower.isZero = true := by rw [← ih, h.1]; rfl
            simp [List.all_cons, ih0 ▸ h.2, hs]
          next => simp only [List.all_cons, ih0, ih]

private theorem PolyTower.trimList_nil_iff {p n : Nat} (Ps : List (PolyTower p n)) :
    PolyTower.trimList PolyTower.trim Ps = [] ↔ Ps.all PolyTower.isZero = true := by
  induction Ps with
  | nil => simp [PolyTower.trimList]
  | cons P₀ Ps ih =>
      simp only [PolyTower.trimList, List.all_cons]; split
      next h =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at h
        simp [(PolyTower.isZero_trim_iff P₀).symm.trans h.2, ih.mp h.1]
      next h =>
        simp only [Bool.and_eq_true, List.isEmpty_iff, not_and] at h
        constructor
        · intro he; cases he
        · intro hb
          simp only [Bool.and_eq_true] at hb
          exact False.elim (h (ih.mpr hb.2) ((PolyTower.isZero_trim_iff P₀).trans hb.1))

private theorem list_getLast_congr {α : Type} :
    ∀ {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), l₁ = l₂ → l₁.getLast h₁ = l₂.getLast h₂
  | _, _, _, _, rfl => rfl

private theorem PolyTower.trimList_getLast_not_isZero {p n : Nat} :
    ∀ (Ps : List (PolyTower p n)) (h : PolyTower.trimList PolyTower.trim Ps ≠ []),
      ((PolyTower.trimList PolyTower.trim Ps).getLast h).isZero = false
  | [], h => absurd rfl h
  | P₀ :: Ps, h => by
      let Qs := PolyTower.trimList PolyTower.trim Ps
      by_cases hQ : Qs = []
      · have hP0 : P₀.trim.isZero = false := by
          simp only [PolyTower.trimList] at h
          change (if Qs.isEmpty && P₀.trim.isZero then [] else P₀.trim :: Qs) ≠ [] at h
          rw [hQ, List.isEmpty_nil, Bool.true_and] at h
          cases hz : P₀.trim.isZero <;> [rfl; simp [hz] at h]
        have htrim : PolyTower.trimList PolyTower.trim (P₀ :: Ps) = [P₀.trim] := by
          simp only [PolyTower.trimList]
          change (if Qs.isEmpty && P₀.trim.isZero then [] else P₀.trim :: Qs) = [P₀.trim]
          rw [hQ, List.isEmpty_nil, Bool.true_and, hP0]; rfl
        rw [list_getLast_congr h (List.cons_ne_nil _ _) htrim, List.getLast_singleton]; exact hP0
      · have htrim : PolyTower.trimList PolyTower.trim (P₀ :: Ps) = P₀.trim :: Qs := by
          simp only [PolyTower.trimList]
          change (if Qs.isEmpty && P₀.trim.isZero then [] else P₀.trim :: Qs) = P₀.trim :: Qs
          have he : Qs.isEmpty = false := by cases hqs : Qs <;> simp_all
          rw [he, Bool.false_and]; rfl
        rw [list_getLast_congr h (List.cons_ne_nil _ _) htrim, List.getLast_cons hQ]
        exact PolyTower.trimList_getLast_not_isZero Ps hQ

private theorem PolyTower.listTotalDeg_trim_le {p : Nat} :
    ∀ {n : Nat} (j : Nat) (Ps : List (PolyTower p n)),
      PolyTower.listTotalDeg PolyTower.totalDeg j (PolyTower.trimList PolyTower.trim Ps) ≤
        PolyTower.listTotalDeg PolyTower.totalDeg j Ps
  | _, _, [] => Nat.le_refl 0
  | n, j, P₀ :: Ps => by
      have h0_le : (PolyTower.trim P₀).totalDeg ≤ P₀.totalDeg :=
        match n with
        | 0 => Nat.le_refl 0
        | _ + 1 => PolyTower.listTotalDeg_trim_le 0 P₀
      have ihs := PolyTower.listTotalDeg_trim_le (n := n) (j + 1) Ps
      simp only [PolyTower.trimList]; split
      · exact Nat.zero_le _
      · simp only [PolyTower.listTotalDeg, PolyTower.isZero_trim_iff]; split
        · exact ihs
        · exact max_le_max (by omega) ihs

private theorem PolyTower.listTotalDeg_getLast_le {p n : Nat} (j : Nat) :
    ∀ (Ps : List (PolyTower p n)) (h : Ps ≠ []), (Ps.getLast h).isZero = false →
      j + (Ps.length - 1) + (Ps.getLast h).totalDeg ≤ PolyTower.listTotalDeg PolyTower.totalDeg j Ps
  | [], h, _ => absurd rfl h
  | [Q], _, hl => by
      rw [List.getLast_singleton] at hl
      simp only [List.length_singleton, Nat.sub_self, Nat.add_zero, List.getLast_singleton,
        PolyTower.listTotalDeg, hl, Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_max_left _ _
  | _ :: Q₁ :: Qs, _, hl => by
      have hne : Q₁ :: Qs ≠ [] := List.cons_ne_nil _ _
      have ih := PolyTower.listTotalDeg_getLast_le (j + 1) (Q₁ :: Qs) hne
        (by simpa [List.getLast_cons hne] using hl)
      simp only [List.length_cons, List.getLast_cons hne] at ih ⊢
      have hle : j + (Q₁ :: Qs).length + ((Q₁ :: Qs).getLast hne).totalDeg ≤
          PolyTower.listTotalDeg PolyTower.totalDeg (j + 1) (Q₁ :: Qs) := by
        simp only [List.length_cons]; omega
      simp only [PolyTower.listTotalDeg]; split
      · exact hle
      · exact Nat.le_trans hle (Nat.le_max_right _ _)

private theorem list_count_of_nodup {α : Type} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → ∀ x : α, l.count x = if x ∈ l then 1 else 0
  | [], _, _ => by simp
  | a :: l, hnd, x => by
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
      have ih := list_count_of_nodup hl x
      simp only [List.count_cons, List.mem_cons]
      by_cases hax : a = x
      · subst hax; simp [List.count_eq_zero.mpr ha]
      · simp [beq_iff_eq, hax, Ne.symm hax, ih]

private theorem flatMap_filter_cons_le {p n : Nat}
    (P : PolyTower p (n + 1)) (pred : (Fin n → ZMod p) → Bool)
    (K : Nat) (hK : ∀ xt ∈ allFieldPoints p n, pred xt = false →
      ((zmodList p).filter fun x0 => decide (P.eval (consVec x0 xt) = 0)).length ≤ K) :
    fieldZeroCount p (n + 1) P.eval ≤
      p * ((allFieldPoints p n).filter pred).length + K * (allFieldPoints p n).length := by
  unfold fieldZeroCount
  have hall : allFieldPoints p (n + 1) =
      (zmodList p).flatMap fun x0 => (allFieldPoints p n).map fun xt => consVec x0 xt := rfl
  have h1 : (((zmodList p).flatMap fun x0 => (allFieldPoints p n).map fun xt => consVec x0 xt).filter
      fun x => decide (P.eval x = 0)).length =
      (((allFieldPoints p n).flatMap fun xt => (zmodList p).map fun x0 => consVec x0 xt).filter
      fun x => decide (P.eval x = 0)).length := by
    refine List.Perm.length_eq (List.Perm.filter _ (List.perm_iff_count.mpr fun y => ?_))
    have hnd1 := allFieldPoints_nodup p (n + 1); rw [hall] at hnd1
    have hnd2 := nodup_flatMap_pair (allFieldPoints p n) (zmodList p) (fun xt x0 => consVec x0 xt)
      (allFieldPoints_nodup p n) (zmodList_nodup p) (fun _ _ _ _ h => let h' := consVec_inj h; ⟨h'.2, h'.1⟩)
    rw [list_count_of_nodup hnd1 y, list_count_of_nodup hnd2 y]
    have hmem : y ∈ (zmodList p).flatMap (fun x0 => (allFieldPoints p n).map fun xt => consVec x0 xt) ↔
        y ∈ (allFieldPoints p n).flatMap (fun xt => (zmodList p).map fun x0 => consVec x0 xt) := by
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨b, hb, a, ha, e⟩, fun ⟨b, hb, a, ha, e⟩ => ⟨a, ha, b, hb, e⟩⟩
    split <;> split <;> simp_all
  have hsum : ∀ xs : List (Fin n → ZMod p),
      ((xs.flatMap fun xt => (zmodList p).map fun x0 => consVec x0 xt).filter
        fun x => decide (P.eval x = 0)).length =
      (xs.map fun xt =>
        ((zmodList p).filter fun x0 => decide (P.eval (consVec x0 xt) = 0)).length).sum := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ _ ih =>
        simp only [List.flatMap_cons, List.filter_append, List.length_append, ih,
          List.map_cons, List.sum_cons, List.filter_map, List.length_map]; rfl
  have h_main : ∀ xs : List (Fin n → ZMod p),
      (∀ xt ∈ xs, pred xt = false →
        ((zmodList p).filter fun x0 => decide (P.eval (consVec x0 xt) = 0)).length ≤ K) →
      (xs.map fun xt => ((zmodList p).filter fun x0 => decide (P.eval (consVec x0 xt) = 0)).length).sum ≤
        p * (xs.filter pred).length + K * xs.length := by
    intro xs; induction xs with
    | nil => intro _; simp
    | cons xt rest ih =>
        intro hxs; have hrest := ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
        simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
        cases hp0 : pred xt
        · have hle := hxs xt List.mem_cons_self hp0
          simp only [Bool.false_eq_true, ↓reduceIte]; rw [Nat.mul_add, Nat.mul_one]; omega
        · have hle : ((zmodList p).filter fun x0 => decide (P.eval (consVec x0 xt) = 0)).length ≤ p :=
            if hp1 : 1 ≤ p then Nat.le_trans (List.length_filter_le _ _) (by rw [zmodList_length hp1])
            else Nat.le_trans (List.length_filter_le _ _) (by rw [show p = 0 from by omega]; simp [zmodList])
          simp only [↓reduceIte, List.length_cons]
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]; omega
  rw [hall, h1, hsum]; exact h_main (allFieldPoints p n) hK

private theorem list_getLast_map {α β : Type} (f : α → β) :
    ∀ (l : List α) (h : l ≠ []) (hm : l.map f ≠ []), (l.map f).getLast hm = f (l.getLast h)
  | [], h, _ => absurd rfl h
  | [_], _, _ => rfl
  | _ :: b :: cs, _, _ =>
      list_getLast_map f (b :: cs) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

/-- **Schwartz–Zippel Root-Counting Lemma (`schwartzZippel_count_le`):**
For any prime modulus `p` (`IsPrimeModulus p`) and any structurally nonzero
multivariate polynomial `P : PolyTower p n` (`P.isZero = false`), the number of
roots of `P` in `(ZMod p)^n` is at most `P.totalDeg * p ^ (n - 1)`. -/
theorem schwartzZippel_count_le {p : Nat} (hp : IsPrimeModulus p) :
    ∀ {n : Nat} (P : PolyTower p n), P.isZero = false →
      fieldZeroCount p n P.eval ≤ P.totalDeg * p ^ (n - 1)
  | 0, c, hc => by
      have hc0 : (c : ZMod p) ≠ 0 := by simpa [PolyTower.isZero] using hc
      simp [fieldZeroCount, allFieldPoints, hc0]
  | n + 1, Ps, hPs => by
      have hp1 : 1 ≤ p := by have := hp.1; omega
      let Ts := PolyTower.trimList PolyTower.trim Ps
      have hT_ne : Ts ≠ [] := fun he => by
        have hz := (PolyTower.trimList_nil_iff Ps).mp he
        change (Ps : List (PolyTower p n)).all PolyTower.isZero = false at hPs
        rw [hz] at hPs; cases hPs
      let Pk : PolyTower p n := Ts.getLast hT_ne
      have hPk_nz : Pk.isZero = false := PolyTower.trimList_getLast_not_isZero Ps hT_ne
      let k := Ts.length - 1
      have hdeg_sum : k + Pk.totalDeg ≤ (PolyTower.poly Ps).totalDeg := by
        have h1 := PolyTower.listTotalDeg_getLast_le 0 Ts hT_ne hPk_nz
        simp only [Nat.zero_add] at h1
        exact Nat.le_trans h1 (PolyTower.listTotalDeg_trim_le 0 Ps)
      rw [show fieldZeroCount p (n + 1) (PolyTower.eval (PolyTower.poly Ps)) =
          fieldZeroCount p (n + 1) (PolyTower.eval (PolyTower.poly Ts)) from
        congrArg List.length (List.filter_congr fun x _ => by
          have htr := PolyTower.eval_trim (PolyTower.poly Ps) x
          change (PolyTower.poly Ts).eval x = (PolyTower.poly Ps).eval x at htr; rw [htr])]
      have h_split := flatMap_filter_cons_le (PolyTower.poly Ts)
        (fun xt => decide (Pk.eval xt = 0)) k (fun xt _ hfalse => by
        let U : UPoly p := Ts.map fun Q => Q.eval xt
        have hU_len : U.length = k + 1 := by
          dsimp only [U, k]; rw [List.length_map]
          cases hT : Ts with | nil => exact absurd hT hT_ne | cons _ _ => simp
        have hU_ne : U ≠ [] := fun he => by rw [he] at hU_len; cases hU_len
        have hU_last : U.getLast hU_ne ≠ 0 := by
          rw [show U.getLast hU_ne = Pk.eval xt from
            list_getLast_map (fun Q : PolyTower p n => Q.eval xt) Ts hT_ne _]
          simpa using hfalse
        rw [show ((zmodList p).filter fun x0 =>
              decide ((PolyTower.poly Ts).eval (consVec x0 xt) = 0)) =
            (zmodList p).filter (fun x0 => decide (evalUPoly p U x0 = 0)) from
          List.filter_congr fun x0 _ => by
            rw [PolyTower.eval_eq_evalUPoly (PolyTower.poly Ts) x0 xt]; rfl]
        exact filter_nodup_root_bound hp k U hU_len hU_last (zmodList p) (zmodList_nodup p))
      have h_first : p * ((allFieldPoints p n).filter fun xt => decide (Pk.eval xt = 0)).length ≤
          Pk.totalDeg * p ^ n := by
        have ih := schwartzZippel_count_le hp Pk hPk_nz
        change p * fieldZeroCount p n Pk.eval ≤ _
        cases n with
        | zero =>
            have hc0 : (Pk : ZMod p) ≠ 0 := by simpa [PolyTower.isZero] using hPk_nz
            have hz0 : fieldZeroCount p 0 (PolyTower.eval (PolyTower.scalar (p := p) Pk)) = 0 := by
              simp [fieldZeroCount, allFieldPoints, hc0]
            change fieldZeroCount p 0 Pk.eval = 0 at hz0; rw [hz0]; simp
        | succ m =>
            have hm := Nat.mul_le_mul_left p ih
            rw [show (m + 1) - 1 = m from rfl, Nat.mul_left_comm, ← Nat.pow_succ'] at hm; exact hm
      rw [allFieldPoints_length hp1 n] at h_split
      have h_tot : p * ((allFieldPoints p n).filter fun xt => decide (Pk.eval xt = 0)).length +
          k * p ^ n ≤ (k + Pk.totalDeg) * p ^ n := by rw [Nat.add_mul]; omega
      exact Nat.le_trans h_split (Nat.le_trans h_tot (Nat.mul_le_mul_right _ hdeg_sum))

/-- Any structurally nonzero `P : PolyTower p n` of total degree `< p` has at least
one non-root in `(ZMod p)^n` (`n ≥ 1`, or `n = 0` with `2 ≤ p`). -/
theorem schwartzZippel_exists_nonzero_of_deg_lt {p : Nat} (hp : IsPrimeModulus p)
    {n : Nat} (P : PolyTower p n) (hP : P.isZero = false) (hdeg : P.totalDeg < p) :
    ∃ x : Fin n → ZMod p, P.eval x ≠ 0 := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hcnt : fieldZeroCount p n P.eval < p ^ n := by
    have hsz := schwartzZippel_count_le hp P hP
    cases n with
    | zero =>
        have hc0 : (P : ZMod p) ≠ 0 := by simpa [PolyTower.isZero] using hP
        simp [fieldZeroCount, allFieldPoints, PolyTower.eval, hc0]
    | succ m =>
        have hpos : 0 < p ^ m := Nat.pow_pos hp1
        have hlt := Nat.mul_lt_mul_of_pos_right hdeg hpos
        rw [← Nat.pow_succ'] at hlt; exact lt_of_le_of_lt hsz hlt
  cases hf : (allFieldPoints p n).find? fun x => decide (P.eval x ≠ 0) with
  | some x =>
      exact ⟨x, of_decide_eq_true (List.find?_some (p := fun x => decide (P.eval x ≠ 0)) hf)⟩
  | none =>
      exfalso
      have hfilt : ((allFieldPoints p n).filter fun x => decide (P.eval x = 0)) = allFieldPoints p n :=
        List.filter_eq_self.mpr fun x hx => decide_eq_true (by
          have hno := List.find?_eq_none.mp hf x hx
          by_cases he : P.eval x = 0
          · exact he
          · simp [he] at hno)
      unfold fieldZeroCount at hcnt; rw [hfilt, allFieldPoints_length hp1 n] at hcnt
      exact Nat.lt_irrefl _ hcnt

/-! ## Section 2: Finite-Field Multilinear Oracle Extensions (`mleExt`) -/

/-- Product of `f i` over `i : Fin n` in `ZMod p`, defined constructively without `Classical.choice`. -/
def prodFin (p : Nat) : {n : Nat} → (Fin n → ZMod p) → ZMod p
  | 0, _ => 1
  | _ + 1, f => f 0 * prodFin p (Fin.tail f)

/-- Lagrange basis polynomial `∏_{i} (b_i * x_i + (1 - b_i) * (1 - x_i))` in `ZMod p`. -/
def lagrangeBasis (p : Nat) {n : Nat} (b : Fin n → Bool) (x : Fin n → ZMod p) : ZMod p :=
  prodFin p fun i => boolToZMod p (b i) * x i + (1 - boolToZMod p (b i)) * (1 - x i)

/-- **Exact Multilinear Extension (`mleExt`):**
Unique multilinear polynomial over `ZMod p` extending Boolean oracle
`A : (Fin n → Bool) → Bool`:
`∑_{b ∈ {0,1}^n} A(b) * ∏_{i} (b_i x_i + (1 - b_i)(1 - x_i))`. -/
def mleExt (p : Nat) {n : Nat} (A : (Fin n → Bool) → Bool) (x : Fin n → ZMod p) : ZMod p :=
  ((allBoolVecs n).map fun b => boolToZMod p (A b) * lagrangeBasis p b x).sum

/-- Constructive `PolyTower p n` realizing `mleExt p A`. -/
def mlePoly (p : Nat) : {n : Nat} → ((Fin n → Bool) → Bool) → PolyTower p n
  | 0, A => .scalar (boolToZMod p (A Fin.elim0))
  | _ + 1, A =>
      let P₀ := mlePoly p (fun b' => A (consVec false b'))
      let P₁ := mlePoly p (fun b' => A (consVec true b'))
      .poly [P₀, PolyTower.sub P₁ P₀]

/-- `lagrangeBasis` splits across `consVec` at coordinate `0`. -/
theorem lagrangeBasis_cons (p : Nat) {n : Nat} (b0 : Bool) (bt : Fin n → Bool)
    (x0 : ZMod p) (xt : Fin n → ZMod p) :
    lagrangeBasis p (consVec b0 bt) (consVec x0 xt) =
      (boolToZMod p b0 * x0 + (1 - boolToZMod p b0) * (1 - x0)) *
        lagrangeBasis p bt xt := rfl

private theorem list_sum_map_mul_left (p : Nat) {α : Type} (c : ZMod p)
    (l : List α) (f : α → ZMod p) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

/-- `mlePoly` evaluates identically to `mleExt` at every field point `x : Fin n → ZMod p`. -/
theorem mlePoly_eval (p : Nat) :
    ∀ {n : Nat} (A : (Fin n → Bool) → Bool) (x : Fin n → ZMod p),
      (mlePoly p A).eval x = mleExt p A x
  | 0, _, _ => by simp [mlePoly, mleExt, allBoolVecs, lagrangeBasis, prodFin]
  | n + 1, A, x => by
      let A₀ : (Fin n → Bool) → Bool := fun b' => A (consVec false b')
      let A₁ : (Fin n → Bool) → Bool := fun b' => A (consVec true b')
      have ih₀ := mlePoly_eval p A₀ (Fin.tail x); have ih₁ := mlePoly_eval p A₁ (Fin.tail x)
      have hsplit (c : Bool) : ((allBoolVecs n).map fun bt =>
            boolToZMod p (A (consVec c bt)) * lagrangeBasis p (consVec c bt) x).sum =
          (if c then x 0 else 1 - x 0) * ((allBoolVecs n).map fun bt =>
            boolToZMod p (A (consVec c bt)) * lagrangeBasis p bt (Fin.tail x)).sum := by
        rw [← list_sum_map_mul_left]; congr 1
        refine List.map_congr_left fun bt _ => ?_
        conv_lhs => rw [← consVec_self_tail x, lagrangeBasis_cons]
        cases c <;> simp [boolToZMod]
      have h_rhs : mleExt p A x = (1 - x 0) * mleExt p A₀ (Fin.tail x) + x 0 * mleExt p A₁ (Fin.tail x) := by
        unfold mleExt; rw [allBoolVecs, List.map_append, List.sum_append, List.map_map, List.map_map]
        have hf := hsplit false; have ht := hsplit true; simp only [Bool.false_eq_true, ↓reduceIte] at hf ht
        change ((allBoolVecs n).map fun bt =>
            boolToZMod p (A (consVec false bt)) * lagrangeBasis p (consVec false bt) x).sum +
          ((allBoolVecs n).map fun bt =>
            boolToZMod p (A (consVec true bt)) * lagrangeBasis p (consVec true bt) x).sum = _
        rw [hf, ht]
      simp only [mlePoly, PolyTower.eval_poly, PolyTower.evalList_cons, PolyTower.evalList_nil,
        mul_zero, add_zero, PolyTower.eval_sub, h_rhs]
      dsimp only [A₀, A₁] at ih₀ ih₁; rw [ih₀, ih₁]; ring

/-- Splitting formula for `mleExt` along coordinate `0`. -/
theorem mleExt_split (p : Nat) {n : Nat} (A : (Fin (n + 1) → Bool) → Bool)
    (x : Fin (n + 1) → ZMod p) :
    mleExt p A x =
      (1 - x 0) * mleExt p (fun b' => A (consVec false b')) (Fin.tail x) +
      x 0 * mleExt p (fun b' => A (consVec true b')) (Fin.tail x) := by
  rw [← mlePoly_eval p A x]
  simp only [mlePoly, PolyTower.eval_poly, PolyTower.evalList_cons, PolyTower.evalList_nil,
    mul_zero, add_zero, PolyTower.eval_sub, mlePoly_eval]
  ring

/-- `mleExt_agrees_bool`: On every Boolean vector `boolVec p b`, `mleExt p A` equals
`boolToZMod p (A b)`. -/
theorem mleExt_agrees_bool (p : Nat) :
    ∀ {n : Nat} (A : (Fin n → Bool) → Bool) (b : Fin n → Bool),
      mleExt p A (boolVec p b) = boolToZMod p (A b)
  | 0, A, b => by
      rw [show b = Fin.elim0 from funext fun i => Fin.elim0 i]
      simp [mleExt, allBoolVecs, lagrangeBasis, prodFin]
  | n + 1, A, b => by
      rw [mleExt_split]
      have htail : Fin.tail (boolVec p b) = boolVec p (Fin.tail b) := rfl
      have h0 : boolVec p b 0 = boolToZMod p (b 0) := rfl
      rw [htail, h0]
      cases hb0 : b 0
      · simp only [boolToZMod, Bool.false_eq_true, ↓reduceIte, sub_zero, one_mul, zero_mul, add_zero]
        rw [mleExt_agrees_bool p _ (Fin.tail b),
          show consVec false (Fin.tail b) = b from by rw [← hb0]; exact consVec_self_tail b]; rfl
      · simp only [boolToZMod, ↓reduceIte, sub_self, zero_mul, one_mul, zero_add]
        rw [mleExt_agrees_bool p _ (Fin.tail b),
          show consVec true (Fin.tail b) = b from by rw [← hb0]; exact consVec_self_tail b]; rfl

/-- Coordinate-wise multilinearity (degree `≤ 1` in every coordinate): fixing any
`n - 1` coordinates, the restriction in coordinate `i` is affine `c₀ + c₁ * t`. -/
def IsCoordMultilinear (p : Nat) {n : Nat} (f : (Fin n → ZMod p) → ZMod p) : Prop :=
  ∀ (x : Fin n → ZMod p) (i : Fin n),
    ∃ c₀ c₁ : ZMod p, ∀ t : ZMod p, f (updateFin x i t) = c₀ + c₁ * t

private theorem PolyTower.trimList_length_le {p n : Nat} :
    ∀ Ps : List (PolyTower p n), (PolyTower.trimList PolyTower.trim Ps).length ≤ Ps.length
  | [] => Nat.le_refl 0
  | _ :: Ps => by
      have ih := PolyTower.trimList_length_le Ps
      simp only [PolyTower.trimList]
      split
      · exact Nat.zero_le _
      · simp only [List.length_cons]; omega

private theorem PolyTower.isZero_add {p : Nat} :
    ∀ {n : Nat} {P Q : PolyTower p n}, P.isZero = true → Q.isZero = true → (PolyTower.add P Q).isZero = true
  | 0, a, b, ha, hb => by
      simp only [PolyTower.isZero, decide_eq_true_eq] at ha hb ⊢
      change (a : ZMod p) + (b : ZMod p) = 0; rw [ha, hb, add_zero]
  | n + 1, Ps, Qs, hP, hQ => by
      have h_list : ∀ (As Bs : List (PolyTower p n)),
          As.all PolyTower.isZero = true → Bs.all PolyTower.isZero = true →
          (PolyTower.addList PolyTower.add As Bs).all PolyTower.isZero = true := by
        intro As; induction As with
        | nil => intro Bs _ hB; simpa [PolyTower.addList] using hB
        | cons A₀ As ih =>
            intro Bs hA hB; cases Bs with
            | nil => simpa [PolyTower.addList] using hA
            | cons B₀ Bs =>
                simp only [List.all_cons, Bool.and_eq_true] at hA hB
                simp only [PolyTower.addList, List.all_cons, Bool.and_eq_true]
                exact ⟨PolyTower.isZero_add hA.1 hB.1, ih Bs hA.2 hB.2⟩
      exact h_list Ps Qs hP hQ

private theorem PolyTower.isZero_neg {p : Nat} :
    ∀ {n : Nat} {P : PolyTower p n}, P.isZero = true → (PolyTower.neg P).isZero = true
  | 0, a, ha => by
      simp only [PolyTower.isZero, decide_eq_true_eq] at ha ⊢; change -(a : ZMod p) = 0; rw [ha, neg_zero]
  | n + 1, Ps, hP => by
      change ((Ps : List (PolyTower p n)).map PolyTower.neg).all PolyTower.isZero = true
      rw [List.all_map]
      exact List.all_eq_true.mpr fun Q hQ => PolyTower.isZero_neg (List.all_eq_true.mp hP Q hQ)

private theorem PolyTower.trimList_length_le_iff_drop {p n : Nat} :
    ∀ (k : Nat) (Ps : List (PolyTower p n)),
      (PolyTower.trimList PolyTower.trim Ps).length ≤ k ↔ ∀ Q ∈ Ps.drop k, Q.isZero = true
  | 0, Ps => by
      simp only [Nat.le_zero, List.length_eq_zero_iff, List.drop_zero,
        PolyTower.trimList_nil_iff, List.all_eq_true]
  | _ + 1, [] => by simp [PolyTower.trimList]
  | k + 1, _ :: Ps => by
      have ih := PolyTower.trimList_length_le_iff_drop k Ps
      simp only [PolyTower.trimList, List.drop_succ_cons]; split
      next h =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at h
        have hs := List.all_eq_true.mp ((PolyTower.trimList_nil_iff Ps).mp h.1)
        exact ⟨fun _ Q hQ => hs Q (List.mem_of_mem_drop hQ), fun _ => Nat.zero_le _⟩
      next => simpa only [List.length_cons, Nat.succ_le_succ_iff] using ih

private theorem PolyTower.drop_addList {p n : Nat} :
    ∀ (j : Nat) (As Bs : List (PolyTower p n)),
      (PolyTower.addList PolyTower.add As Bs).drop j =
        PolyTower.addList PolyTower.add (As.drop j) (Bs.drop j)
  | 0, _, _ => rfl
  | _ + 1, [], Bs => by cases Bs <;> rfl
  | j + 1, _ :: as, [] => by
      simp only [PolyTower.addList, List.drop_nil, List.drop_succ_cons]; cases as.drop j <;> rfl
  | j + 1, _ :: as, _ :: bs => by
      simp only [PolyTower.addList, List.drop_succ_cons, PolyTower.drop_addList j as bs]

private theorem PolyTower.all_isZero_addList {p n : Nat} :
    ∀ (As Bs : List (PolyTower p n)),
      (∀ A ∈ As, A.isZero = true) → (∀ B ∈ Bs, B.isZero = true) →
      ∀ R ∈ PolyTower.addList PolyTower.add As Bs, R.isZero = true
  | [], _, _, hB, R, hR => by simpa [PolyTower.addList] using hB R hR
  | _ :: _, [], ha, _, R, hR => by simpa [PolyTower.addList] using ha R hR
  | a :: as, b :: bs, ha, hb, R, hR => by
      simp only [PolyTower.addList, List.mem_cons] at hR
      rcases hR with rfl | htl
      · exact PolyTower.isZero_add (ha a List.mem_cons_self) (hb b List.mem_cons_self)
      · exact PolyTower.all_isZero_addList as bs (fun z hz => ha z (List.mem_cons_of_mem _ hz))
          (fun z hz => hb z (List.mem_cons_of_mem _ hz)) R htl

private theorem PolyTower.trimList_addList_length_le {p n : Nat} (k : Nat)
    (Ps Qs : List (PolyTower p n))
    (hP : (PolyTower.trimList PolyTower.trim Ps).length ≤ k)
    (hQ : (PolyTower.trimList PolyTower.trim Qs).length ≤ k) :
    (PolyTower.trimList PolyTower.trim (PolyTower.addList PolyTower.add Ps Qs)).length ≤ k := by
  rw [PolyTower.trimList_length_le_iff_drop, PolyTower.drop_addList]
  exact PolyTower.all_isZero_addList (Ps.drop k) (Qs.drop k)
    ((PolyTower.trimList_length_le_iff_drop k Ps).mp hP)
    ((PolyTower.trimList_length_le_iff_drop k Qs).mp hQ)

private theorem list_drop_map {α β : Type} (f : α → β) :
    ∀ (k : Nat) (l : List α), (l.map f).drop k = (l.drop k).map f
  | 0, _ | _ + 1, [] => rfl
  | k + 1, _ :: l => list_drop_map f k l

private theorem PolyTower.trimList_neg_length_le {p n : Nat} (k : Nat) (Ps : List (PolyTower p n))
    (hP : (PolyTower.trimList PolyTower.trim Ps).length ≤ k) :
    (PolyTower.trimList PolyTower.trim (Ps.map PolyTower.neg)).length ≤ k := by
  rw [PolyTower.trimList_length_le_iff_drop, list_drop_map]
  intro R hR; obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hR
  exact PolyTower.isZero_neg ((PolyTower.trimList_length_le_iff_drop k Ps).mp hP Q hQ)

private theorem PolyTower.isMultilinear_add_aux (p : Nat) :
    ∀ {n : Nat} (P Q : PolyTower p n), P.IsMultilinear → Q.IsMultilinear → (PolyTower.add P Q).IsMultilinear
  | 0, _, _, _, _ => trivial
  | n + 1, Ps, Qs, hP, hQ => by
      simp only [PolyTower.IsMultilinear, PolyTower.add, PolyTower.trim, PolyTower.coeffs] at hP hQ ⊢
      refine ⟨PolyTower.trimList_addList_length_le 2 Ps Qs hP.1 hQ.1, ?_⟩
      have h_list : ∀ (As Bs : List (PolyTower p n)),
          (∀ A ∈ As, A.IsMultilinear) → (∀ B ∈ Bs, B.IsMultilinear) →
          ∀ R ∈ PolyTower.addList PolyTower.add As Bs, R.IsMultilinear := by
        intro As; induction As with
        | nil => intro Bs _ hB R hR; simpa [PolyTower.addList] using hB R hR
        | cons A₀ As ih =>
            intro Bs hA hB R hR; cases Bs with
            | nil => simpa [PolyTower.addList] using hA R hR
            | cons B₀ Bs =>
                simp only [PolyTower.addList, List.mem_cons] at hR
                rcases hR with rfl | htl
                · exact PolyTower.isMultilinear_add_aux p A₀ B₀ (hA A₀ List.mem_cons_self)
                    (hB B₀ List.mem_cons_self)
                · exact ih Bs (fun A ha => hA A (List.mem_cons_of_mem _ ha))
                    (fun B hb => hB B (List.mem_cons_of_mem _ hb)) R htl
      exact h_list Ps Qs hP.2 hQ.2

private theorem PolyTower.isMultilinear_neg_aux (p : Nat) :
    ∀ {n : Nat} (P : PolyTower p n), P.IsMultilinear → (PolyTower.neg P).IsMultilinear
  | 0, _, _ => trivial
  | _ + 1, Ps, hP => by
      simp only [PolyTower.IsMultilinear, PolyTower.neg, PolyTower.trim, PolyTower.coeffs] at hP ⊢
      refine ⟨PolyTower.trimList_neg_length_le 2 Ps hP.1, fun R hR => ?_⟩
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hR
      exact PolyTower.isMultilinear_neg_aux p Q (hP.2 Q hQ)

/-- Subtraction preserves structural multilinearity `PolyTower.IsMultilinear`. -/
theorem PolyTower.isMultilinear_sub {p : Nat} {n : Nat} {P Q : PolyTower p n}
    (hP : P.IsMultilinear) (hQ : Q.IsMultilinear) : (PolyTower.sub P Q).IsMultilinear :=
  PolyTower.isMultilinear_add_aux p P (PolyTower.neg Q) hP (PolyTower.isMultilinear_neg_aux p Q hQ)

/-- `mlePoly p A` satisfies structural multilinearity (`PolyTower.IsMultilinear`). -/
theorem mlePoly_isMultilinear (p : Nat) :
    ∀ {n : Nat} (A : (Fin n → Bool) → Bool), (mlePoly p A).IsMultilinear
  | 0, _ => trivial
  | n + 1, A => by
      let P₀ := mlePoly p (fun b' => A (consVec false b'))
      let P₁ := mlePoly p (fun b' => A (consVec true b'))
      refine ⟨Nat.le_trans (PolyTower.trimList_length_le [P₀, PolyTower.sub P₁ P₀]) (Nat.le_refl 2),
        fun Q hQ => ?_⟩
      simp only [mlePoly, List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl
      · exact mlePoly_isMultilinear p _
      · exact PolyTower.isMultilinear_sub (mlePoly_isMultilinear p _) (mlePoly_isMultilinear p _)

/-- Coordinate-wise multilinearity of `PolyTower.eval` for any `PolyTower.IsMultilinear` polynomial. -/
theorem PolyTower.isCoordMultilinear_of_isMultilinear (p : Nat) :
    ∀ {n : Nat} (P : PolyTower p n), P.IsMultilinear → IsCoordMultilinear p P.eval
  | 0, _, _ => fun _ i => Fin.elim0 i
  | n + 1, Ps, hP => fun x i => by
      simp only [PolyTower.IsMultilinear, PolyTower.trim, PolyTower.coeffs] at hP
      let Ts := PolyTower.trimList PolyTower.trim Ps
      have hT_len : Ts.length ≤ 2 := hP.1
      have h_eq : ∀ y : Fin (n + 1) → ZMod p, (PolyTower.poly Ps).eval y =
          (Ts.getD 0 (PolyTower.const p n 0)).eval (Fin.tail y) +
            y 0 * (Ts.getD 1 (PolyTower.const p n 0)).eval (Fin.tail y) := fun y => by
        have htr := PolyTower.eval_trim (PolyTower.poly Ps) y
        change PolyTower.evalList PolyTower.eval Ts y = (PolyTower.poly Ps).eval y at htr
        rw [← htr]
        rcases hTs : Ts with _ | ⟨T₀, _ | ⟨T₁, _ | _⟩⟩
        · simp [PolyTower.eval_const]
        · simp [PolyTower.eval_const]
        · simp [PolyTower.evalList_cons, PolyTower.evalList_nil]
        · simp only [hTs, List.length_cons] at hT_len; omega
      refine Fin.cases ?_ (fun k => ?_) i
      · refine ⟨(Ts.getD 0 (PolyTower.const p n 0)).eval (Fin.tail x),
          (Ts.getD 1 (PolyTower.const p n 0)).eval (Fin.tail x), fun t => ?_⟩
        change (PolyTower.poly Ps).eval (updateFin x 0 t) = _; rw [h_eq]
        conv_lhs => rw [← consVec_self_tail x, updateFin_consVec_zero]
        simp only [tail_consVec, consVec_zero]; ring
      · have h_rec : ∀ (Qs : List (PolyTower p n)), (∀ Q ∈ Qs, IsCoordMultilinear p Q.eval) →
            ∀ (x0 : ZMod p) (xt : Fin n → ZMod p), ∃ c₀ c₁ : ZMod p, ∀ t : ZMod p,
              PolyTower.evalList PolyTower.eval Qs (consVec x0 (updateFin xt k t)) = c₀ + c₁ * t := by
          intro Qs hQs x0 xt; induction Qs with
          | nil => exact ⟨0, 0, fun _ => by simp⟩
          | cons Q₀ Qs ihQ =>
              obtain ⟨a₀, a₁, ha⟩ := hQs Q₀ List.mem_cons_self xt k
              obtain ⟨b₀, b₁, hb⟩ := ihQ (fun Q hQ => hQs Q (List.mem_cons_of_mem _ hQ))
              exact ⟨a₀ + x0 * b₀, a₁ + x0 * b₁, fun t => by
                simp only [PolyTower.evalList_cons, tail_consVec, consVec_zero, ha t, hb t]; ring⟩
        obtain ⟨c₀, c₁, hc⟩ := h_rec Ps
          (fun Q hQ => PolyTower.isCoordMultilinear_of_isMultilinear p Q (hP.2 Q hQ))
          (x 0) (Fin.tail x)
        exact ⟨c₀, c₁, fun t => by
          conv_lhs => rw [← consVec_self_tail x, updateFin_consVec_succ]; exact hc t⟩

/-- **`mleExt_multilinear`:** `mleExt p A` is multilinear in every coordinate `i : Fin n`
(degree `≤ 1` in each coordinate, both via `IsCoordMultilinear` and realized by `mlePoly p A`
satisfying `PolyTower.IsMultilinear`). -/
theorem mleExt_multilinear (p : Nat) {n : Nat} (A : (Fin n → Bool) → Bool) :
    IsCoordMultilinear p (mleExt p A) ∧ (mlePoly p A).IsMultilinear :=
  ⟨fun x i => let ⟨c₀, c₁, hc⟩ :=
      PolyTower.isCoordMultilinear_of_isMultilinear p (mlePoly p A) (mlePoly_isMultilinear p A) x i
    ⟨c₀, c₁, fun t => by rw [← mlePoly_eval, hc t]⟩, mlePoly_isMultilinear p A⟩

/-- Coordinate-wise affine agreement lemma: any two coordinate-wise multilinear
functions `f, g : (Fin n → ZMod p) → ZMod p` (`2 ≤ p`) that agree on `{0,1}^n`
agree everywhere on `(ZMod p)^n`. -/
theorem coordMultilinear_agree_of_bool_agree {p : Nat} (hp : 2 ≤ p) :
    ∀ {n : Nat} (f g : (Fin n → ZMod p) → ZMod p),
      IsCoordMultilinear p f → IsCoordMultilinear p g →
      (∀ b : Fin n → Bool, f (boolVec p b) = g (boolVec p b)) →
      ∀ x : Fin n → ZMod p, f x = g x
  | 0, f, g, _, _, hbool, x => by
      rw [show x = boolVec p Fin.elim0 from funext fun i => Fin.elim0 i]; exact hbool Fin.elim0
  | n + 1, f, g, hf, hg, hbool, x => by
      have hslice (b0 : Bool) : f (consVec (boolToZMod p b0) (Fin.tail x)) =
          g (consVec (boolToZMod p b0) (Fin.tail x)) :=
        coordMultilinear_agree_of_bool_agree hp
          (fun xt => f (consVec (boolToZMod p b0) xt)) (fun xt => g (consVec (boolToZMod p b0) xt))
          (fun xt k => let ⟨c₀, c₁, hc⟩ := hf (consVec (boolToZMod p b0) xt) k.succ
            ⟨c₀, c₁, fun t => by simpa only [updateFin_consVec_succ] using hc t⟩)
          (fun xt k => let ⟨c₀, c₁, hc⟩ := hg (consVec (boolToZMod p b0) xt) k.succ
            ⟨c₀, c₁, fun t => by simpa only [updateFin_consVec_succ] using hc t⟩)
          (fun b' => by
            rw [show consVec (boolToZMod p b0) (boolVec p b') = boolVec p (consVec b0 b') from
              funext fun i => Fin.cases rfl (fun _ => rfl) i]
            exact hbool (consVec b0 b')) (Fin.tail x)
      obtain ⟨af, bf, haf⟩ := hf x 0; obtain ⟨ag, bg, hag⟩ := hg x 0
      have hu (v : ZMod p) : updateFin x 0 v = consVec v (Fin.tail x) := by
        conv_lhs => rw [← consVec_self_tail x, updateFin_consVec_zero]
      have h0 : af = ag := by
        have hs := hslice false; simp only [boolToZMod, Bool.false_eq_true, ↓reduceIte] at hs
        have hfa := haf 0; have hga := hag 0; rw [hu] at hfa hga
        simp only [mul_zero, add_zero] at hfa hga; exact hfa.symm.trans (hs.trans hga)
      have h1 : af + bf = ag + bg := by
        have hs := hslice true; simp only [boolToZMod, ↓reduceIte] at hs
        have hfa := haf 1; have hga := hag 1; rw [hu] at hfa hga
        simp only [mul_one] at hfa hga; exact hfa.symm.trans (hs.trans hga)
      have hux : updateFin x 0 (x 0) = x := by
        funext j; simp only [updateFin]; split <;> [subst_vars; rfl]; rfl
      have hb : bf = bg := add_left_cancel (h0 ▸ h1)
      rw [← hux, haf (x 0), hag (x 0), h0, hb]

/-- **`mleExt_unique`:** For any prime/ring modulus `2 ≤ p`, any coordinate-wise
multilinear function `f : (Fin n → ZMod p) → ZMod p` agreeing with `A` on `{0,1}^n`
is pointwise equal to `mleExt p A` everywhere on `(ZMod p)^n`. -/
theorem mleExt_unique {p : Nat} (hp : 2 ≤ p) {n : Nat}
    (A : (Fin n → Bool) → Bool) (f : (Fin n → ZMod p) → ZMod p)
    (hf : IsCoordMultilinear p f)
    (hbool : ∀ b : Fin n → Bool, f (boolVec p b) = boolToZMod p (A b)) :
    ∀ x : Fin n → ZMod p, f x = mleExt p A x :=
  coordMultilinear_agree_of_bool_agree hp f (mleExt p A) hf (mleExt_multilinear p A).1
    (fun b => (hbool b).trans (mleExt_agrees_bool p A b).symm)

/-- **`mleExt_unique_poly`:** Every `PolyTower.IsMultilinear` polynomial `Q : PolyTower p n`
(`2 ≤ p`) agreeing with `A` on `{0,1}^n` evaluates identically to `mleExt p A` everywhere. -/
theorem mleExt_unique_poly {p : Nat} (hp : 2 ≤ p) {n : Nat}
    (A : (Fin n → Bool) → Bool) (Q : PolyTower p n) (hQ : Q.IsMultilinear)
    (hbool : ∀ b : Fin n → Bool, Q.eval (boolVec p b) = boolToZMod p (A b)) :
    ∀ x : Fin n → ZMod p, Q.eval x = mleExt p A x :=
  mleExt_unique hp A Q.eval (PolyTower.isCoordMultilinear_of_isMultilinear p Q hQ) hbool

/-- Pair-oracle combination on `n + 1` Boolean inputs: bit `0` selects `X` (`false`)
or `Y` (`true`) on the remaining `n` bits. -/
def pairOracle {n : Nat} (X Y : (Fin n → Bool) → Bool) : (Fin (n + 1) → Bool) → Bool :=
  fun b => if b 0 then Y (Fin.tail b) else X (Fin.tail b)

/-- **`mleExt_pairOracle`:** Over any modulus `p`, `mleExt p (pairOracle X Y)`
splits cleanly as a sum of an `X`-only term and a `Y`-only term. -/
theorem mleExt_pairOracle (p : Nat) {n : Nat} (X Y : (Fin n → Bool) → Bool)
    (x : Fin (n + 1) → ZMod p) :
    mleExt p (pairOracle X Y) x =
      (1 - x 0) * mleExt p X (Fin.tail x) + x 0 * mleExt p Y (Fin.tail x) := by
  rw [mleExt_split]
  rfl

/-- Exact Boolean support count `|{b ∈ {0,1}^n : A b = true}|`. -/
def boolSupportCount (n : Nat) (A : (Fin n → Bool) → Bool) : Nat :=
  ((allBoolVecs n).filter A).length

private theorem list_sum_boolToZMod_eq (p : Nat) {n : Nat} :
    ∀ (l : List (Fin n → Bool)) (A : (Fin n → Bool) → Bool),
      (l.map fun b => boolToZMod p (A b)).sum = (((l.filter A).length : Nat) : ZMod p)
  | [], _ => by simp
  | b :: bs, A => by
      have ih := list_sum_boolToZMod_eq p bs A
      rw [List.map_cons, List.sum_cons, List.filter_cons]; cases A b
      · simp only [boolToZMod, Bool.false_eq_true, ↓reduceIte, zero_add]; exact ih
      · simp only [↓reduceIte, List.length_cons]
        rw [show boolToZMod p true = 1 from rfl, ih, Nat.cast_add, Nat.cast_one, add_comm]

private theorem two_ne_zero_of_odd_prime {p : Nat} (hp : IsPrimeModulus p) (hodd : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  cases p with
  | zero => omega
  | succ m =>
      intro h; have hv : (2 : Fin (m + 1)).val = (0 : Fin (m + 1)).val := congrArg Fin.val h
      rw [show (2 : Fin (m + 1)).val = 2 % (m + 1) from rfl, Nat.mod_eq_of_lt hp3, Fin.val_zero] at hv
      exact Nat.succ_ne_zero 1 hv

/-- Evaluating `mleExt p A` at the midpoint `(2⁻¹, ..., 2⁻¹)` over any odd prime `p`
computes `2⁻ⁿ * |{b : A b = true}| (mod p)`. -/
theorem mleExt_half_sum {p : Nat} (hp : IsPrimeModulus p) (hodd : p ≠ 2)
    (n : Nat) (A : (Fin n → Bool) → Bool) :
    let half := zmodInv p 2
    (2 : ZMod p) ^ n * mleExt p A (fun _ => half) = ((boolSupportCount n A : Nat) : ZMod p) := by
  intro half
  have h2half := zmod_mul_inv_cancel hp (two_ne_zero_of_odd_prime hp hodd)
  have h1sub : (1 : ZMod p) - half = half := sub_eq_iff_eq_add.mpr (by rw [← two_mul]; exact h2half.symm)
  have hlag : ∀ (m : Nat) (b : Fin m → Bool), lagrangeBasis p b (fun _ => half) = half ^ m := by
    intro m; induction m with
    | zero => intro _; simp [lagrangeBasis, prodFin]
    | succ m ih =>
        intro b
        change (boolToZMod p (b 0) * half + (1 - boolToZMod p (b 0)) * (1 - half)) *
            lagrangeBasis p (Fin.tail b) (fun _ => half) = _
        rw [ih (Fin.tail b), h1sub]; cases b 0 <;> simp [boolToZMod, pow_succ']
  have hmle : mleExt p A (fun _ => half) = half ^ n * ((boolSupportCount n A : Nat) : ZMod p) := by
    unfold mleExt boolSupportCount
    rw [← list_sum_boolToZMod_eq p (allBoolVecs n) A, ← list_sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun b _ => by rw [hlag n b, mul_comm])
  rw [hmle, ← mul_assoc, ← mul_pow, h2half, one_pow, one_mul]

/-! ## Section 3: Algebraic Query Complexity and Sumcheck Algebrization -/

/-- Classical Boolean oracle decision tree querying a Boolean predicate `Fin n → Bool`
(`halt` returns a leaf bit; `query q next` queries `A q` and branches). -/
inductive BoolQueryTree (n : Nat) : Type where
  -- Terminates with a Boolean output.
  | halt : Bool → BoolQueryTree n
  -- Queries oracle `A` at Boolean vector `q` and branches on `A q`.
  | query : (Fin n → Bool) → (Bool → BoolQueryTree n) → BoolQueryTree n

/-- Evaluates a `BoolQueryTree n` against Boolean oracle `A : (Fin n → Bool) → Bool`. -/
def BoolQueryTree.eval {n : Nat} : BoolQueryTree n → ((Fin n → Bool) → Bool) → Bool
  | .halt b, _ => b
  | .query q next, A => (next (A q)).eval A

/-- Worst-case query depth of a `BoolQueryTree n`. -/
def BoolQueryTree.depth {n : Nat} : BoolQueryTree n → Nat
  | .halt _ => 0
  | .query _ next => 1 + max (next false).depth (next true).depth

/-- Algebraic oracle decision tree (`AlgQueryTree n p`) querying an algebraic oracle
`f : (Fin n → ZMod p) → ZMod p` at arbitrary finite-field points (`halt` returns a bit;
`query q next` queries `f q ∈ ZMod p` and branches). -/
inductive AlgQueryTree (n p : Nat) : Type where
  -- Terminates with a Boolean output.
  | halt : Bool → AlgQueryTree n p
  -- Queries field oracle `f` at `q : Fin n → ZMod p` and branches on `f q ∈ ZMod p`.
  | query : (Fin n → ZMod p) → (ZMod p → AlgQueryTree n p) → AlgQueryTree n p

/-- Evaluates an `AlgQueryTree n p` against a field oracle `f : (Fin n → ZMod p) → ZMod p`. -/
def AlgQueryTree.eval {n p : Nat} : AlgQueryTree n p → ((Fin n → ZMod p) → ZMod p) → Bool
  | .halt b, _ => b
  | .query q next, f => (next (f q)).eval f

/-- Query depth of an `AlgQueryTree n p` bounded over all field elements in `zmodList p`. -/
def AlgQueryTree.depth {n p : Nat} : AlgQueryTree n p → Nat
  | .halt _ => 0
  | .query _ next => 1 + (zmodList p).foldl (fun acc r => max acc (next r).depth) 0

private theorem Nat.le_foldl_max {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat), init ≤ l.foldl (fun acc x => max acc (f x)) init
  | [], _ => Nat.le_refl _
  | x :: xs, init => Nat.le_trans (Nat.le_max_left init (f x)) (Nat.le_foldl_max f xs _)

private theorem le_foldl_max_of_mem {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat) {a : α}, a ∈ l → f a ≤ l.foldl (fun acc x => max acc (f x)) init
  | [], _, _, ha => by cases ha
  | x :: xs, init, a, ha => by
      simp only [List.foldl_cons, List.mem_cons] at ha ⊢
      rcases ha with rfl | hxs
      · exact Nat.le_trans (Nat.le_max_right init (f a)) (Nat.le_foldl_max f xs _)
      · exact le_foldl_max_of_mem f xs (max init (f x)) hxs

/-- Upper bound `depth ≤ d` along all paths traced over `zmodList p`. -/
def AlgQueryTree.DepthLe {n p : Nat} (d : Nat) (T : AlgQueryTree n p) : Prop :=
  T.depth ≤ d

/-- Lift any Boolean query tree `BoolQueryTree n` to an `AlgQueryTree n p` by querying
Boolean vectors embedded as `{0,1}^n ⊆ (ZMod p)^n`. -/
def boolToAlgTree (p : Nat) {n : Nat} : BoolQueryTree n → AlgQueryTree n p
  | .halt b => .halt b
  | .query q next =>
      .query (boolVec p q) fun ans => boolToAlgTree p (next (decide (ans = 1)))

/-- Lifting a `BoolQueryTree` to `AlgQueryTree n p` preserves oracle evaluation whenever
`2 ≤ p` and the algebraic oracle agrees with `A` on `{0,1}^n` (such as `mleExt p A`). -/
theorem boolToAlgTree_eval {p : Nat} (hp : 2 ≤ p) {n : Nat}
    (T : BoolQueryTree n) (A : (Fin n → Bool) → Bool)
    (f : (Fin n → ZMod p) → ZMod p)
    (hagree : ∀ b : Fin n → Bool, f (boolVec p b) = boolToZMod p (A b)) :
    (boolToAlgTree p T).eval f = T.eval A := by
  induction T with
  | halt _ => rfl
  | query q next ih =>
      simp only [boolToAlgTree, AlgQueryTree.eval, BoolQueryTree.eval, hagree q]
      have h10 := (zmod_one_ne_zero hp).symm
      have hdec : decide (boolToZMod p (A q) = 1) = A q := by
        cases A q <;> simp [boolToZMod, h10]
      rw [hdec, ih]

/-- Sum over the Boolean hypercube `{0,1}^n` of a field function `V : (Fin n → ZMod p) → ZMod p`. -/
def sliceBoolSum (p : Nat) {n : Nat} (V : (Fin n → ZMod p) → ZMod p) : ZMod p :=
  ((allBoolVecs n).map fun b => V (boolVec p b)).sum

private theorem list_sum_map_bool_add {p : Nat} {α : Type} (f g : α → ZMod p) :
    ∀ l : List α, (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum
  | [] => by simp
  | a :: l => by simp only [List.map_cons, List.sum_cons, list_sum_map_bool_add f g l]; ring

private theorem list_sum_map_bool_sub {p : Nat} {α : Type} (f g : α → ZMod p) :
    ∀ l : List α, (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum
  | [] => by simp
  | a :: l => by simp only [List.map_cons, List.sum_cons, list_sum_map_bool_sub f g l]; ring

/-- Splitting formula for `sliceBoolSum` along variable `0`. -/
theorem sliceBoolSum_succ (p : Nat) {n : Nat} (V : (Fin (n + 1) → ZMod p) → ZMod p) :
    sliceBoolSum p V =
      sliceBoolSum p (fun xt => V (consVec 0 xt)) + sliceBoolSum p (fun xt => V (consVec 1 xt)) := by
  unfold sliceBoolSum
  rw [allBoolVecs.eq_2, List.map_append, List.sum_append, List.map_map, List.map_map]
  have hbv0 (bt : Fin n → Bool) :
      boolVec p (consVec false bt) = consVec (0 : ZMod p) (boolVec p bt) :=
    funext (Fin.cases rfl fun _ => rfl)
  have hbv1 (bt : Fin n → Bool) :
      boolVec p (consVec true bt) = consVec (1 : ZMod p) (boolVec p bt) :=
    funext (Fin.cases rfl fun _ => rfl)
  change ((allBoolVecs n).map fun bt => V (boolVec p (consVec false bt))).sum +
      ((allBoolVecs n).map fun bt => V (boolVec p (consVec true bt))).sum = _
  simp only [hbv0, hbv1]

/-- Boolean-hypercube sum of `mleExt p A` equals `boolSupportCount n A (mod p)`. -/
theorem sliceBoolSum_mleExt (p : Nat) {n : Nat} (A : (Fin n → Bool) → Bool) :
    sliceBoolSum p (mleExt p A) = ((boolSupportCount n A : Nat) : ZMod p) := by
  unfold sliceBoolSum boolSupportCount
  rw [← list_sum_boolToZMod_eq p (allBoolVecs n) A]
  exact congrArg List.sum (List.map_congr_left fun b _ => mleExt_agrees_bool p A b)

/-- Degree-`≤ d` predicate on a univariate polynomial `g : UPoly p`. -/
def uPolyHasDegLe (p d : Nat) (g : UPoly p) : Bool :=
  decide ((uPolyTrim p g).length ≤ d + 1)

/-- Interactive Sumcheck prover for `n` rounds over `ZMod p` (`done` at leaf;
`round g next` sends univariate polynomial `g` and reacts to verifier challenge `r₀`). -/
inductive SumcheckProver (p : Nat) : Nat → Type where
  -- Leaf prover after all `n` coordinates are fixed.
  | done : SumcheckProver p 0
  -- Sends univariate polynomial `g : UPoly p` and reacts to verifier challenge `r₀`.
  | round {n : Nat} (g : UPoly p) (next : ZMod p → SumcheckProver p n) : SumcheckProver p (n + 1)

/-- Verifies a `SumcheckProver p n` against algebraic oracle `V`, claimed sum `claim`,
degree bound `d`, and verifier challenge point `r : Fin n → ZMod p`. -/
def sumcheckVerify (p d : Nat) :
    {n : Nat} → ((Fin n → ZMod p) → ZMod p) → ZMod p →
      SumcheckProver p n → (Fin n → ZMod p) → Bool
  | 0, V, claim, .done, _ => decide (V Fin.elim0 = claim)
  | _ + 1, V, claim, .round g next, r =>
      uPolyHasDegLe p d g && decide (evalUPoly p g 0 + evalUPoly p g 1 = claim) &&
        sumcheckVerify p d (fun xt => V (consVec (r 0) xt))
          (evalUPoly p g (r 0)) (next (r 0)) (Fin.tail r)

/-- Canonical honest Sumcheck prover for multilinear / degree-`1` oracles `V`. -/
def honestSumcheckProver (p : Nat) :
    {n : Nat} → ((Fin n → ZMod p) → ZMod p) → SumcheckProver p n
  | 0, _ => .done
  | _ + 1, V =>
      let s0 := sliceBoolSum p fun xt => V (consVec 0 xt)
      let s1 := sliceBoolSum p fun xt => V (consVec 1 xt)
      .round [s0, s1 - s0] fun r0 => honestSumcheckProver p fun xt => V (consVec r0 xt)

private theorem isCoordMultilinear_consVec {p n : Nat} {V : (Fin (n + 1) → ZMod p) → ZMod p}
    (hV : IsCoordMultilinear p V) (r0 : ZMod p) : IsCoordMultilinear p (fun xt => V (consVec r0 xt)) :=
  fun xt k => let ⟨c0, c1, hc⟩ := hV (consVec r0 xt) k.succ
    ⟨c0, c1, fun t => by simpa only [updateFin_consVec_succ] using hc t⟩

private theorem sliceBoolSum_coordMultilinear {p n : Nat}
    {V : (Fin (n + 1) → ZMod p) → ZMod p} (hV : IsCoordMultilinear p V) (r0 : ZMod p) :
    sliceBoolSum p (fun xt => V (consVec r0 xt)) =
      sliceBoolSum p (fun xt => V (consVec 0 xt)) +
        (sliceBoolSum p (fun xt => V (consVec 1 xt)) -
          sliceBoolSum p (fun xt => V (consVec 0 xt))) * r0 := by
  have hpt (b : Fin n → Bool) : V (consVec r0 (boolVec p b)) = V (consVec 0 (boolVec p b)) +
      (V (consVec 1 (boolVec p b)) - V (consVec 0 (boolVec p b))) * r0 := by
    obtain ⟨c0, c1, hc⟩ := hV (consVec 0 (boolVec p b)) 0
    have h0 := hc 0; have h1 := hc 1; have hr := hc r0
    rw [updateFin_consVec_zero] at h0 h1 hr; rw [h0, h1, hr]; ring
  unfold sliceBoolSum
  rw [List.map_congr_left (f := fun b => V (consVec r0 (boolVec p b))) fun b _ => hpt b,
    list_sum_map_bool_add,
    show ((allBoolVecs n).map fun b => (V (consVec 1 (boolVec p b)) - V (consVec 0 (boolVec p b))) * r0) =
      ((allBoolVecs n).map fun b => r0 * (V (consVec 1 (boolVec p b)) - V (consVec 0 (boolVec p b)))) from
      List.map_congr_left fun _ _ => mul_comm _ _, list_sum_map_mul_left, list_sum_map_bool_sub]
  ring

/-- **Sumcheck Completeness (`sumcheck_completeness`):**
For any degree bound `d ≥ 1` and any coordinate-wise multilinear oracle `V`,
the honest prover `honestSumcheckProver p V` convinces `sumcheckVerify` on the exact
claim `sliceBoolSum p V` for **every** challenge vector `r : Fin n → ZMod p`. -/
theorem sumcheck_completeness {p d : Nat} (hd : 1 ≤ d) :
    ∀ {n : Nat} (V : (Fin n → ZMod p) → ZMod p),
      IsCoordMultilinear p V →
      ∀ r : Fin n → ZMod p,
        sumcheckVerify p d V (sliceBoolSum p V) (honestSumcheckProver p V) r = true
  | 0, V, _, _ => by
      have hbv : boolVec p Fin.elim0 = Fin.elim0 := funext fun i => Fin.elim0 i
      simp [sumcheckVerify, honestSumcheckProver, sliceBoolSum, allBoolVecs, hbv]
  | _ + 1, V, hV, r => by
      let s0 := sliceBoolSum p fun xt => V (consVec 0 xt)
      let s1 := sliceBoolSum p fun xt => V (consVec 1 xt)
      have hdeg : uPolyHasDegLe p d [s0, s1 - s0] = true :=
        decide_eq_true (Nat.le_trans (uPolyTrim_length_le p [s0, s1 - s0]) (by simp; omega))
      have hsum : evalUPoly p [s0, s1 - s0] 0 + evalUPoly p [s0, s1 - s0] 1 = sliceBoolSum p V := by
        rw [sliceBoolSum_succ]; simp only [evalUPoly, mul_zero, add_zero]; ring
      have hrec : evalUPoly p [s0, s1 - s0] (r 0) = sliceBoolSum p fun xt => V (consVec (r 0) xt) := by
        rw [sliceBoolSum_coordMultilinear hV (r 0)]; simp only [evalUPoly, mul_zero, add_zero]; ring
      have ih := sumcheck_completeness (p := p) hd (fun xt => V (consVec (r 0) xt))
        (isCoordMultilinear_consVec hV (r 0)) (Fin.tail r)
      simp only [sumcheckVerify, honestSumcheckProver, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hdeg, hsum⟩, ?_⟩
      change sumcheckVerify p d (fun xt => V (consVec (r 0) xt))
        (evalUPoly p [s0, s1 - s0] (r 0))
        (honestSumcheckProver p fun xt => V (consVec (r 0) xt)) (Fin.tail r) = true
      rw [hrec]; exact ih

/-- Inductive round-wise degree-`≤ d` partial-sum condition needed for Sumcheck soundness
(`zero` holds trivially on `0` variables; `succ` exhibits a degree-`≤ d` partial-sum
polynomial `H` and preserves `HasRoundDegLe p d` across all `r₀`-slices). -/
inductive HasRoundDegLe (p d : Nat) : {n : Nat} → ((Fin n → ZMod p) → ZMod p) → Prop where
  -- Every `0`-variable oracle satisfies any round degree bound.
  | zero (V : (Fin 0 → ZMod p) → ZMod p) : HasRoundDegLe p d V
  -- Variable `0`'s Boolean sum is realized by a degree-`≤ d` polynomial `H`, and slices recurse.
  | succ {n : Nat} (V : (Fin (n + 1) → ZMod p) → ZMod p) :
      (∃ H : UPoly p, uPolyHasDegLe p d H = true ∧
        ∀ r₀ : ZMod p, evalUPoly p H r₀ = sliceBoolSum p (fun xt => V (consVec r₀ xt))) →
      (∀ r₀ : ZMod p, HasRoundDegLe p d (fun xt => V (consVec r₀ xt))) →
      HasRoundDegLe p d V

/-- Every coordinate-wise multilinear function `V` (in particular `mleExt p A`)
satisfies `HasRoundDegLe p d V` for every `1 ≤ d`. -/
theorem hasRoundDegLe_of_coordMultilinear {p d : Nat} (hd : 1 ≤ d) :
    ∀ {n : Nat} (V : (Fin n → ZMod p) → ZMod p), IsCoordMultilinear p V → HasRoundDegLe p d V
  | 0, V, _ => HasRoundDegLe.zero V
  | _ + 1, V, hV => by
      refine HasRoundDegLe.succ V ?_ fun r₀ =>
        hasRoundDegLe_of_coordMultilinear hd _ (isCoordMultilinear_consVec hV r₀)
      let s0 := sliceBoolSum p fun xt => V (consVec 0 xt)
      let s1 := sliceBoolSum p fun xt => V (consVec 1 xt)
      refine ⟨[s0, s1 - s0],
        decide_eq_true (le_trans (uPolyTrim_length_le p [s0, s1 - s0]) (by simp; omega)),
        fun r₀ => by
          rw [sliceBoolSum_coordMultilinear hV r₀]; simp only [evalUPoly, mul_zero, add_zero]; ring⟩

private theorem evalUPoly_eq_zero_of_isZero (p : Nat) (P : UPoly p)
    (hP : uPolyIsZero p P = true) (x : ZMod p) : evalUPoly p P x = 0 := by
  have he : uPolyTrim p P = [] := by simpa [uPolyIsZero] using hP
  rw [← evalUPoly_trim, he, evalUPoly]

private theorem sumcheck_list_bound {α : Type} (bad : α → Bool) (cnt : α → Nat) (A B : Nat)
    (hA : ∀ x, bad x = true → cnt x ≤ A) (hB : ∀ x, bad x = false → cnt x ≤ B) :
    ∀ l : List α, (l.map cnt).sum ≤ (l.filter bad).length * A + l.length * B
  | [] => by simp
  | x :: xs => by
      have ih := sumcheck_list_bound bad cnt A B hA hB xs
      simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
      cases hbx : bad x
      · have := hB x hbx; simp only [Bool.false_eq_true, ↓reduceIte]; rw [Nat.add_mul, Nat.one_mul]; omega
      · have := hA x hbx; simp only [↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- **Sumcheck Soundness Bound (`sumcheck_soundness_count`):**
For any prime modulus `p` (`IsPrimeModulus p`), any oracle `V` with `HasRoundDegLe p d V`,
and any false claim `sliceBoolSum p V ≠ claim`, at most `n * d * p ^ (n - 1)` challenge
points `r ∈ (ZMod p)^n` cause `sumcheckVerify p d V claim P r` to accept. -/
theorem sumcheck_soundness_count {p : Nat} (hp : IsPrimeModulus p) (d : Nat) :
    ∀ {n : Nat} (V : (Fin n → ZMod p) → ZMod p), HasRoundDegLe p d V →
      ∀ (claim : ZMod p) (P : SumcheckProver p n), sliceBoolSum p V ≠ claim →
        ((allFieldPoints p n).filter fun r => sumcheckVerify p d V claim P r).length ≤
          n * d * p ^ (n - 1)
  | 0, V, _, claim, .done, hneq => by
      have hbv : boolVec p Fin.elim0 = Fin.elim0 := funext fun i => Fin.elim0 i
      have hv : V Fin.elim0 ≠ claim := by simpa [sliceBoolSum, allBoolVecs, hbv] using hneq
      simp [allFieldPoints, sumcheckVerify, hv]
  | n + 1, V, hdeg, claim, .round g next, hneq => by
      have hp1 : 1 ≤ p := by have := hp.1; omega
      cases hdeg with
      | succ _ hH hsub =>
          obtain ⟨H, hHdeg, hHeval⟩ := hH
          cases hgdeg : uPolyHasDegLe p d g
          · rw [List.filter_eq_nil_iff.mpr fun r _ => by simp [sumcheckVerify, hgdeg]]; exact Nat.zero_le _
          · cases hgsum : decide (evalUPoly p g 0 + evalUPoly p g 1 = claim)
            · rw [List.filter_eq_nil_iff.mpr fun r _ => by simp [sumcheckVerify, hgdeg, hgsum]]
              exact Nat.zero_le _
            · have hgsum_eq := of_decide_eq_true hgsum
              let Tg := uPolyTrim p g; let TH := uPolyTrim p H; let D := uPolySub p Tg TH
              have hD_nz : uPolyIsZero p D = false := by
                by_contra hnz
                have hz : uPolyIsZero p D = true := by cases hDz : uPolyIsZero p D <;> simp_all
                have hpt (t : ZMod p) : evalUPoly p g t = evalUPoly p H t := sub_eq_zero.mp (by
                  simpa only [D, Tg, TH, evalUPoly_sub, evalUPoly_trim] using
                    evalUPoly_eq_zero_of_isZero p D hz t)
                exact hneq (by rw [sliceBoolSum_succ, ← hHeval 0, ← hHeval 1, ← hpt 0, ← hpt 1, hgsum_eq])
              have hD_deg : uPolyDeg p D ≤ d := by
                have h1 : Tg.length ≤ d + 1 := of_decide_eq_true hgdeg
                have h2 : TH.length ≤ d + 1 := of_decide_eq_true hHdeg
                exact le_trans (uPolyDeg_sub_le p Tg TH) (max_le (by omega) (by omega))
              have hroots : ((zmodList p).filter fun r0 => decide (evalUPoly p D r0 = 0)).length ≤ d :=
                le_trans (univar_root_count_le hp D hD_nz (zmodList p) (zmodList_nodup p)) hD_deg
              have hD_iff (r0 : ZMod p) : decide (evalUPoly p D r0 = 0) =
                  decide (evalUPoly p g r0 = evalUPoly p H r0) := by
                simp only [D, Tg, TH, evalUPoly_sub, evalUPoly_trim, sub_eq_zero]
              have hsplit_len :
                  ((allFieldPoints p (n + 1)).filter fun r =>
                    sumcheckVerify p d V claim (.round g next) r).length =
                  ((zmodList p).map fun r0 =>
                    ((allFieldPoints p n).filter fun xt =>
                      sumcheckVerify p d V claim (.round g next) (consVec r0 xt)).length).sum := by
                change (((zmodList p).flatMap fun r0 =>
                    (allFieldPoints p n).map fun xt => consVec r0 xt).filter _).length = _
                clear hroots hD_deg hD_nz hgsum_eq hneq hHeval hHdeg
                induction (zmodList p) with
                | nil => rfl
                | cons _ _ ih => simp only [List.flatMap_cons, List.filter_append, List.length_append,
                    ih, List.map_cons, List.sum_cons, List.filter_map, List.length_map]; rfl
              rw [hsplit_len]
              have hbound := sumcheck_list_bound (fun r0 => decide (evalUPoly p D r0 = 0))
                (fun r0 => ((allFieldPoints p n).filter fun xt =>
                  sumcheckVerify p d V claim (.round g next) (consVec r0 xt)).length)
                (p ^ n) (n * d * p ^ (n - 1))
                (fun _ _ => le_trans (List.length_filter_le _ _) (by rw [allFieldPoints_length hp1 n]))
                (fun r0 hbad => by
                  have hne_gH : evalUPoly p g r0 ≠ evalUPoly p H r0 := by
                    rw [hD_iff r0] at hbad; simpa using hbad
                  have ih := sumcheck_soundness_count hp d (fun xt => V (consVec r0 xt))
                    (hsub r0) (evalUPoly p g r0) (next r0) (by rw [← hHeval r0]; exact hne_gH.symm)
                  rw [show (fun xt => sumcheckVerify p d V claim (.round g next) (consVec r0 xt)) =
                      (fun xt => sumcheckVerify p d (fun xt' => V (consVec r0 xt'))
                        (evalUPoly p g r0) (next r0) xt) from
                    funext fun xt => by simp [sumcheckVerify, hgdeg, hgsum]]
                  exact ih) (zmodList p)
              have hmul1 := Nat.mul_le_mul_right (p ^ n) hroots
              have hmul2 : (zmodList p).length * (n * d * p ^ (n - 1)) = n * d * p ^ n := by
                rw [zmodList_length hp1]
                cases n with
                | zero => simp
                | succ m =>
                    rw [show (m + 1) - 1 = m from rfl,
                      show p * ((m + 1) * d * p ^ m) = (m + 1) * d * (p * p ^ m) by ring,
                      ← Nat.pow_succ']
              have hcalc : (n + 1) * d * p ^ ((n + 1) - 1) = d * p ^ n + n * d * p ^ n := by
                change (n + 1) * d * p ^ n = d * p ^ n + n * d * p ^ n; ring
              omega

/-- Sumcheck verification over the multilinear extension `mleExt p A` **algebrizes**:
honest proofs verify `boolSupportCount n A` with zero error (`completeness = 1`), and any
prover claiming an incorrect sum succeeds on at most `n * p ^ (n - 1)` out of `p ^ n`
field challenges. -/
theorem sumcheck_oracle_mle_algebrizes {p : Nat} (hp : IsPrimeModulus p)
    {n : Nat} (A : (Fin n → Bool) → Bool) :
    (∀ r : Fin n → ZMod p,
      sumcheckVerify p 1 (mleExt p A) ((boolSupportCount n A : Nat) : ZMod p)
        (honestSumcheckProver p (mleExt p A)) r = true) ∧
    (∀ (claim : ZMod p) (P : SumcheckProver p n),
      claim ≠ ((boolSupportCount n A : Nat) : ZMod p) →
      ((allFieldPoints p n).filter fun r =>
        sumcheckVerify p 1 (mleExt p A) claim P r).length ≤ n * p ^ (n - 1)) := by
  refine ⟨fun r => ?_, fun claim P hneq => ?_⟩
  · rw [← sliceBoolSum_mleExt p A]
    exact sumcheck_completeness (Nat.le_refl 1) (mleExt p A) (mleExt_multilinear p A).1 r
  · simpa only [Nat.mul_one] using sumcheck_soundness_count hp 1 (mleExt p A)
      (hasRoundDegLe_of_coordMultilinear (Nat.le_refl 1) (mleExt p A) (mleExt_multilinear p A).1)
      claim P (by rw [sliceBoolSum_mleExt p A]; exact hneq.symm)

/-- Arithmetization of a propositional `FiniteSearch.Formula m` as an `m`-variate
`PolyTower p m` over `ZMod p`. -/
def arithFormula (p : Nat) : {m : Nat} → FiniteSearch.Formula m → PolyTower p m
  | _, .var i => PolyTower.var p i
  | m, .falsum => PolyTower.const p m 0
  | _, .conj f g => PolyTower.mul (arithFormula p f) (arithFormula p g)
  | m, .neg f => PolyTower.sub (PolyTower.const p m 1) (arithFormula p f)

/-- `arithFormula p f` agrees identically with `f.eval` on Boolean assignments `{0,1}^m`. -/
theorem arithFormula_agrees_bool (p : Nat) {m : Nat}
    (f : FiniteSearch.Formula m) (b : Fin m → Bool) :
    (arithFormula p f).eval (boolVec p b) = boolToZMod p (f.eval b) := by
  induction f with
  | var => simp [arithFormula, PolyTower.eval_var, boolVec, FiniteSearch.Formula.eval]
  | falsum => simp [arithFormula, PolyTower.eval_const, boolToZMod, FiniteSearch.Formula.eval]
  | conj f g ihf ihg =>
      simp only [arithFormula, PolyTower.eval_mul, ihf, ihg, FiniteSearch.Formula.eval]
      cases f.eval b <;> cases g.eval b <;> simp [boolToZMod]
  | neg f ih =>
      simp only [arithFormula, PolyTower.eval_sub, PolyTower.eval_const, ih, FiniteSearch.Formula.eval]
      cases f.eval b <;> simp [boolToZMod]

/-- Shamir's recursive QBF arithmetization operator over `ZMod p`: `∃` (`true`) becomes
`1 - (1 - a₀)(1 - a₁)` and `∀` (`false`) becomes `a₀ * a₁`. -/
def arithQBFRound (p : Nat) :
    (qs : List Bool) → ((Fin qs.length → ZMod p) → ZMod p) → ZMod p
  | [], V => V Fin.elim0
  | true :: qs, V =>
      let a0 := arithQBFRound p qs fun x => V (consVec 0 x)
      let a1 := arithQBFRound p qs fun x => V (consVec 1 x)
      1 - (1 - a0) * (1 - a1)
  | false :: qs, V =>
      arithQBFRound p qs (fun x => V (consVec 0 x)) *
        arithQBFRound p qs (fun x => V (consVec 1 x))

/-- Exact correctness of `arithQBFRound` on `arithFormula p f` for every quantified Boolean
formula `(qs, f)`: `arithQBFRound p qs (arithFormula p f).eval = boolToZMod p (evalQBF qs f)`. -/
theorem arithQBF_correct (p : Nat) :
    ∀ (qs : List Bool) (f : FiniteSearch.Formula qs.length),
      arithQBFRound p qs (arithFormula p f).eval = boolToZMod p (evalQBF qs f) := by
  have hbool : ∀ (qs : List Bool) (f : FiniteSearch.Formula qs.length)
      (V : (Fin qs.length → ZMod p) → ZMod p),
      (∀ b : Fin qs.length → Bool, V (boolVec p b) = boolToZMod p (f.eval b)) →
      arithQBFRound p qs V = boolToZMod p (evalQBF qs f) := by
    intro qs; induction qs with
    | nil =>
        intro f V hV
        have heq : f.eval Fin.elim0 = evalQBF [] f := rfl
        have hbv : boolVec p Fin.elim0 = Fin.elim0 := funext fun i => Fin.elim0 i
        simpa only [arithQBFRound, hbv, heq] using hV Fin.elim0
    | cons q qs ih =>
        intro f V hV
        have hs (c : Bool) (b : Fin qs.length → Bool) :
            V (consVec (boolToZMod p c) (boolVec p b)) = boolToZMod p ((f.restrict c).eval b) := by
          rw [show consVec (boolToZMod p c) (boolVec p b) = boolVec p (consVec c b) from
            funext (Fin.cases rfl fun _ => rfl), hV (consVec c b), FiniteSearch.Formula.eval_restrict]
          rfl
        have ih0 := ih (f.restrict false) (fun x => V (consVec 0 x)) (by simpa [boolToZMod] using hs false)
        have ih1 := ih (f.restrict true) (fun x => V (consVec 1 x)) (by simpa [boolToZMod] using hs true)
        cases q <;> simp only [arithQBFRound, evalQBF, ih0, ih1] <;>
          cases evalQBF qs (f.restrict false) <;> cases evalQBF qs (f.restrict true) <;> simp [boolToZMod]
  exact fun qs f => hbool qs f (arithFormula p f).eval (arithFormula_agrees_bool p f)

/-- Shamir's Sumcheck-based interactive SAT / `#SAT` verification over `mleExt p f.eval`:
honest provers always convince the verifier, while any wrong count is rejected except on
at most `n * p ^ (n - 1)` challenge points in `(ZMod p)^n`. -/
theorem sumcheck_sat_count_algebrizes {p : Nat} (hp : IsPrimeModulus p)
    {n : Nat} (f : FiniteSearch.Formula n) :
    (∀ r : Fin n → ZMod p,
      sumcheckVerify p 1 (mleExt p f.eval) ((boolSupportCount n f.eval : Nat) : ZMod p)
        (honestSumcheckProver p (mleExt p f.eval)) r = true) ∧
    (∀ (claim : ZMod p) (P : SumcheckProver p n),
      claim ≠ ((boolSupportCount n f.eval : Nat) : ZMod p) →
      ((allFieldPoints p n).filter fun r =>
        sumcheckVerify p 1 (mleExt p f.eval) claim P r).length ≤ n * p ^ (n - 1)) :=
  sumcheck_oracle_mle_algebrizes hp f.eval

/-! ## Section 4: Aaronson–Wigderson Collapse and Separation Barriers -/

/-! ### Part A: List Pigeonhole, Degree-`n` Wall, and Disjointness Query Lower Bound -/

/-- Constructive list pigeonhole principle (`list_pigeonhole_collision`): if `xs` is
duplicate-free, `f` maps `xs` into `ys`, and `ys.length < xs.length`, then `xs`
contains two distinct elements with the same `f`-image. -/
theorem list_pigeonhole_collision {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) :
    ∀ (xs : List α) (ys : List β),
      xs.Nodup → (∀ x ∈ xs, f x ∈ ys) → ys.length < xs.length →
      ∃ x₁ ∈ xs, ∃ x₂ ∈ xs, x₁ ≠ x₂ ∧ f x₁ = f x₂
  | [], _, _, _, hlen => by cases hlen
  | x :: xs, ys, hnd, hmap, hlen => by
      obtain ⟨hx_not, hxs⟩ := List.nodup_cons.mp hnd
      cases hhit : xs.find? fun x' => decide (f x' = f x) with
      | some x₂ =>
          have hx₂_mem := List.mem_of_find?_eq_some hhit
          exact ⟨x, List.mem_cons_self, x₂, List.mem_cons_of_mem _ hx₂_mem,
            fun he => hx_not (he ▸ hx₂_mem),
            (of_decide_eq_true (List.find?_some (p := fun x' => decide (f x' = f x)) hhit)).symm⟩
      | none =>
          have hnone : ∀ x' ∈ xs, f x' ≠ f x := fun x' hx' he => by
            have hne_none := List.find?_eq_none.mp hhit x' hx'
            rw [decide_eq_true he] at hne_none; exact absurd rfl hne_none
          have hlen_er := length_eraseOne_mem (hmap x List.mem_cons_self)
          obtain ⟨a, ha, b, hb, hne, heq⟩ := list_pigeonhole_collision f xs (eraseOne (f x) ys) hxs
            (fun x' hx' => mem_eraseOne_of_ne (hnone x' hx') (hmap x' (List.mem_cons_of_mem _ hx')))
            (by simp only [List.length_cons] at hlen; omega)
          exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hne, heq⟩

/-- Point-evaluation Boolean indicator `pointBool target b = decide (b = target)`. -/
def pointBool {n : Nat} (target b : Fin n → Bool) : Bool :=
  match n with
  | 0 => true
  | _ + 1 => (b 0 == target 0) && pointBool (Fin.tail target) (Fin.tail b)

/-- Conjunction `AND_n` on `Fin n → Bool`. -/
def andBool : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => true
  | _ + 1, b => b 0 && andBool (Fin.tail b)

/-- Disjunction `OR_n` on `Fin n → Bool`. -/
def orBool : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, b => b 0 || orBool (Fin.tail b)

private theorem andBool_eq_pointBool_true :
    ∀ {n : Nat} (b : Fin n → Bool), andBool b = pointBool (fun _ => true) b
  | 0, _ => rfl
  | _ + 1, b => by
      simp only [andBool, pointBool]; cases b 0 <;> [rfl; exact andBool_eq_pointBool_true (Fin.tail b)]

private theorem not_orBool_eq_pointBool_false :
    ∀ {n : Nat} (b : Fin n → Bool), (!orBool b) = pointBool (fun _ => false) b
  | 0, _ => rfl
  | _ + 1, b => by
      simp only [orBool, Bool.not_or, pointBool]
      cases b 0 <;> [exact not_orBool_eq_pointBool_false (Fin.tail b); rfl]

private theorem PolyTower.eval_add_foldl {p n : Nat} (acc : PolyTower p n)
    (rs : List (PolyTower p n)) (x : Fin n → ZMod p) :
    (rs.foldl PolyTower.add acc).eval x = acc.eval x + (rs.map (·.eval x)).sum := by
  induction rs generalizing acc with
  | nil => simp
  | cons _ _ ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, PolyTower.eval_add]; ring

private theorem PolyTower.evalList_consVec_one {p n : Nat} (rs : List (PolyTower p n))
    (xt : Fin n → ZMod p) :
    PolyTower.evalList PolyTower.eval rs (consVec 1 xt) = (rs.map (·.eval xt)).sum := by
  induction rs with
  | nil => simp
  | cons _ _ ih =>
      simp only [PolyTower.evalList_cons, consVec_zero, tail_consVec, one_mul, List.map_cons,
        List.sum_cons, ih]

private theorem PolyTower.totalDeg_eq_zero_of_isZero {p : Nat} :
    ∀ {n : Nat} {P : PolyTower p n}, P.isZero = true → P.totalDeg = 0
  | 0, _, _ => rfl
  | n + 1, Ps, hP => by
      have h_list : ∀ (j : Nat) (As : List (PolyTower p n)),
          As.all PolyTower.isZero = true →
          PolyTower.listTotalDeg PolyTower.totalDeg j As = 0 := by
        intro j As
        induction As generalizing j with
        | nil => intro _; rfl
        | cons A As ih =>
            intro hAs
            simp only [List.all_cons, Bool.and_eq_true] at hAs
            simp only [PolyTower.listTotalDeg, hAs.1, ↓reduceIte]
            exact ih (j + 1) hAs.2
      exact h_list 0 Ps hP

private theorem PolyTower.totalDeg_add_le {p : Nat} :
    ∀ {n : Nat} (P Q : PolyTower p n), (PolyTower.add P Q).totalDeg ≤ max P.totalDeg Q.totalDeg
  | 0, _, _ => Nat.le_refl 0
  | n + 1, Ps, Qs => by
      have h_list : ∀ (j : Nat) (As Bs : List (PolyTower p n)),
          PolyTower.listTotalDeg PolyTower.totalDeg j (PolyTower.addList PolyTower.add As Bs) ≤
            max (PolyTower.listTotalDeg PolyTower.totalDeg j As)
              (PolyTower.listTotalDeg PolyTower.totalDeg j Bs) := by
        intro j As; induction As generalizing j with
        | nil => intro Bs; simp only [PolyTower.addList]; exact Nat.le_max_right _ _
        | cons A₀ As ih =>
            intro Bs; cases Bs with
            | nil => simp only [PolyTower.addList]; exact Nat.le_max_left _ _
            | cons B₀ Bs =>
                simp only [PolyTower.addList, PolyTower.listTotalDeg]
                have htl := ih (j + 1) Bs; have hadd := PolyTower.totalDeg_add_le A₀ B₀
                cases hz : (PolyTower.add A₀ B₀).isZero
                · cases hzA : A₀.isZero <;> cases hzB : B₀.isZero <;>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                  · omega
                  · have := PolyTower.totalDeg_eq_zero_of_isZero hzB; omega
                  · have := PolyTower.totalDeg_eq_zero_of_isZero hzA; omega
                  · exact absurd (PolyTower.isZero_add hzA hzB) (by rw [hz]; decide)
                · simp only [↓reduceIte]; split <;> split <;> omega
      exact h_list 0 Ps Qs

private theorem PolyTower.totalDeg_neg {p : Nat} :
    ∀ {n : Nat} (P : PolyTower p n), (PolyTower.neg P).totalDeg ≤ P.totalDeg
  | 0, _ => Nat.le_refl 0
  | n + 1, Ps => by
      have h_list : ∀ (j : Nat) (As : List (PolyTower p n)),
          PolyTower.listTotalDeg PolyTower.totalDeg j (As.map PolyTower.neg) ≤
            PolyTower.listTotalDeg PolyTower.totalDeg j As := by
        intro j As; induction As generalizing j with
        | nil => exact Nat.le_refl 0
        | cons A As ih =>
            simp only [List.map_cons, PolyTower.listTotalDeg]
            have hneg := PolyTower.totalDeg_neg A; have htl := ih (j + 1)
            cases hzN : (PolyTower.neg A).isZero <;> cases hzA : A.isZero
            · simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · exact absurd (PolyTower.isZero_neg hzA) (by rw [hzN]; decide)
            · simp only [↓reduceIte, Bool.false_eq_true]; omega
            · simp only [↓reduceIte]; exact htl
      exact h_list 0 Ps

private theorem PolyTower.totalDeg_const (p : Nat) :
    ∀ (n : Nat) (c : ZMod p), (PolyTower.const p n c).totalDeg = 0
  | 0, _ => rfl
  | n + 1, c => by
      change PolyTower.listTotalDeg PolyTower.totalDeg 0 (if c = 0 then [] else [PolyTower.const p n c]) = 0
      split <;> simp [PolyTower.listTotalDeg, PolyTower.totalDeg_const p n c]

private theorem PolyTower.foldl_add_listTotalDeg {p n : Nat} (rs : List (PolyTower p n)) :
    let S := rs.foldl PolyTower.add (PolyTower.const p n 0)
    S.isZero = false → 1 + S.totalDeg ≤ PolyTower.listTotalDeg PolyTower.totalDeg 1 rs := by
  have hmem : ∀ (j : Nat) (As : List (PolyTower p n)), 1 ≤ j →
      ∀ R ∈ As, R.isZero = false → 1 + R.totalDeg ≤ PolyTower.listTotalDeg PolyTower.totalDeg j As := by
    intro j As hj R hR hnz; induction As generalizing j with
    | nil => cases hR
    | cons A As ih =>
        simp only [List.mem_cons, PolyTower.listTotalDeg] at hR ⊢
        rcases hR with rfl | htl
        · simp only [hnz, Bool.false_eq_true, ↓reduceIte]; exact le_trans (by omega) (Nat.le_max_left _ _)
        · have := ih (j + 1) (by omega) htl
          split <;> [exact this; exact le_trans this (Nat.le_max_right _ _)]
  have hfold : ∀ (B : Nat) (acc : PolyTower p n) (l : List (PolyTower p n)),
      (acc.isZero = false → 1 + acc.totalDeg ≤ B) → (∀ R ∈ l, R.isZero = false → 1 + R.totalDeg ≤ B) →
      (l.foldl PolyTower.add acc).isZero = false → 1 + (l.foldl PolyTower.add acc).totalDeg ≤ B := by
    intro B acc l hacc hl; induction l generalizing acc with
    | nil => exact hacc
    | cons R l ih =>
        intro hnz
        refine ih (PolyTower.add acc R) (fun hadd => ?_)
          (fun X hX => hl X (List.mem_cons_of_mem _ hX)) hnz
        have htd := PolyTower.totalDeg_add_le acc R
        cases hza : acc.isZero <;> cases hzr : R.isZero
        · have := hacc hza; have := hl R List.mem_cons_self hzr; omega
        · have := PolyTower.totalDeg_eq_zero_of_isZero hzr; have := hacc hza; omega
        · have := PolyTower.totalDeg_eq_zero_of_isZero hza; have := hl R List.mem_cons_self hzr; omega
        · exact absurd (PolyTower.isZero_add hza hzr) (by rw [hadd]; decide)
  exact hfold (PolyTower.listTotalDeg PolyTower.totalDeg 1 rs) (PolyTower.const p n 0) rs
    (fun h0 => by exfalso; cases n <;> simp [PolyTower.const, PolyTower.isZero] at h0)
    (fun R hR => hmem 1 rs (le_refl 1) R hR)

private theorem pointBool_self : ∀ {n : Nat} (t : Fin n → Bool), pointBool t t = true
  | 0, _ => rfl
  | _ + 1, t => by simp [pointBool, pointBool_self (Fin.tail t)]

private theorem pointBool_totalDeg_ge {p : Nat} (hp : 2 ≤ p) :
    ∀ {n : Nat} (target : Fin n → Bool) (c : ZMod p) (P : PolyTower p n),
      c ≠ 0 →
      (∀ b : Fin n → Bool, P.eval (boolVec p b) = c * boolToZMod p (pointBool target b)) →
      n ≤ P.totalDeg
  | 0, _, _, _, _, _ => Nat.zero_le _
  | n + 1, target, c, Ps, hc, hev => by
      let Ts := PolyTower.trimList PolyTower.trim Ps
      have hb0 (bt : Fin n → Bool) :
          consVec (0 : ZMod p) (boolVec p bt) = boolVec p (consVec false bt) :=
        funext fun i => Fin.cases rfl (fun _ => rfl) i
      have hb1 (bt : Fin n → Bool) :
          consVec (1 : ZMod p) (boolVec p bt) = boolVec p (consVec true bt) :=
        funext fun i => Fin.cases rfl (fun _ => rfl) i
      have h_absurd_eq : Ps.eval (consVec 0 (boolVec p (Fin.tail target))) =
          Ps.eval (consVec 1 (boolVec p (Fin.tail target))) → False := by
        intro heq; rw [hb0, hb1, hev, hev] at heq
        cases ht0 : target 0 <;>
          simp [pointBool, ht0, pointBool_self (Fin.tail target), boolToZMod] at heq
        · exact hc heq
        · exact hc heq.symm
      have htr (v : ZMod p) (bt : Fin n → Bool) :
          PolyTower.evalList PolyTower.eval Ts (consVec v (boolVec p bt)) =
            (PolyTower.poly Ps).eval (consVec v (boolVec p bt)) :=
        PolyTower.eval_trim (PolyTower.poly Ps) (consVec v (boolVec p bt))
      rcases hTs : Ts with _ | ⟨T₀, _ | ⟨T₁, rest⟩⟩
      · exact False.elim (h_absurd_eq (by
          have h0 := htr 0 (Fin.tail target); have h1 := htr 1 (Fin.tail target)
          rw [hTs] at h0 h1; rw [← h0, ← h1]; rfl))
      · exact False.elim (h_absurd_eq (by
          have h0 := htr 0 (Fin.tail target); have h1 := htr 1 (Fin.tail target)
          rw [hTs] at h0 h1
          simp only [PolyTower.evalList_cons, PolyTower.evalList_nil, tail_consVec, mul_zero,
            add_zero] at h0 h1
          rw [← h0, ← h1]))
      · have hT_ne : Ts ≠ [] := by rw [hTs]; exact List.cons_ne_nil _ _
        have h2 := PolyTower.listTotalDeg_trim_le 0 Ps
        change PolyTower.listTotalDeg PolyTower.totalDeg 0 Ts ≤ Ps.totalDeg at h2
        cases n with
        | zero =>
            have hg := PolyTower.listTotalDeg_getLast_le 0 Ts hT_ne
              (PolyTower.trimList_getLast_not_isZero Ps hT_ne)
            have hlen : 1 ≤ Ts.length - 1 := by simp [hTs]
            omega
        | succ m =>
            let S := (T₁ :: rest).foldl PolyTower.add (PolyTower.const p (m + 1) 0)
            have hS_eval (bt : Fin (m + 1) → Bool) : S.eval (boolVec p bt) =
                Ps.eval (consVec 1 (boolVec p bt)) - Ps.eval (consVec 0 (boolVec p bt)) := by
              have htr0 := htr 0 bt; have htr1 := htr 1 bt
              rw [hTs, PolyTower.evalList_cons, consVec_zero, tail_consVec, zero_mul, add_zero] at htr0
              rw [hTs, PolyTower.evalList_consVec_one, List.map_cons, List.sum_cons] at htr1
              dsimp only [S]
              rw [PolyTower.eval_add_foldl, PolyTower.eval_const, zero_add, ← htr0, ← htr1]; ring
            have hdeg_S : m + 1 ≤ S.totalDeg := by
              cases ht0 : target 0 <;>
                [apply pointBool_totalDeg_ge hp (Fin.tail target) (-c) S (neg_ne_zero.mpr hc);
                 apply pointBool_totalDeg_ge hp (Fin.tail target) c S hc] <;>
                (intro bt; rw [hS_eval bt, hb1, hb0, hev, hev]
                 change c * boolToZMod p ((true == target 0) && pointBool (Fin.tail target) bt) -
                   c * boolToZMod p ((false == target 0) && pointBool (Fin.tail target) bt) = _
                 rw [ht0]; cases hpb : pointBool (Fin.tail target) bt <;> simp [boolToZMod])
            have hSnz : S.isZero = false := by
              cases hsz : S.isZero
              · rfl
              · have := PolyTower.totalDeg_eq_zero_of_isZero hsz; omega
            have hfold := PolyTower.foldl_add_listTotalDeg (T₁ :: rest) hSnz
            have hstep : PolyTower.listTotalDeg PolyTower.totalDeg 1 (T₁ :: rest) ≤
                PolyTower.listTotalDeg PolyTower.totalDeg 0 Ts := by
              conv_rhs => rw [hTs, PolyTower.listTotalDeg]; simp only [Nat.zero_add]
              split <;> [exact Nat.le_refl _; exact Nat.le_max_right _ _]
            dsimp only [S] at hdeg_S; omega

/-- Exact degree-`n` wall for `AND_n` over every modulus `p ≥ 2`: any `P : PolyTower p n`
computing `andBool` on `{0,1}^n` has total degree at least `n`. -/
theorem andPoly_degree_ge {p : Nat} (hp : 2 ≤ p) {n : Nat} (P : PolyTower p n)
    (hP : ∀ b : Fin n → Bool, P.eval (boolVec p b) = boolToZMod p (andBool b)) :
    n ≤ P.totalDeg :=
  pointBool_totalDeg_ge hp (fun _ => true) 1 P (zmod_one_ne_zero hp)
    (fun b => by rw [hP b, one_mul, andBool_eq_pointBool_true])

/-- Exact degree-`n` wall for `OR_n` over every modulus `p ≥ 2`: any `P : PolyTower p n`
computing `orBool` on `{0,1}^n` has total degree at least `n`. -/
theorem orPoly_degree_ge {p : Nat} (hp : 2 ≤ p) {n : Nat} (P : PolyTower p n)
    (hP : ∀ b : Fin n → Bool, P.eval (boolVec p b) = boolToZMod p (orBool b)) :
    n ≤ P.totalDeg := by
  let Q := PolyTower.sub (PolyTower.const p n 1) P
  have hQ : n ≤ Q.totalDeg :=
    pointBool_totalDeg_ge hp (fun _ => false) 1 Q
      (by
        cases p with
        | zero => omega
        | succ m =>
            intro h
            have hv : (1 : Fin (m + 1)).val = (0 : Fin (m + 1)).val := congrArg Fin.val h
            have h1 : (1 : Fin (m + 1)).val = 1 % (m + 1) := rfl
            rw [h1, Nat.mod_eq_of_lt hp, Fin.val_zero] at hv
            cases hv)
      (fun b => by
        simp only [Q, PolyTower.eval_sub, PolyTower.eval_const, hP b, one_mul,
          ← not_orBool_eq_pointBool_false]
        cases orBool b <;> simp [boolToZMod])
  have htd : Q.totalDeg ≤ P.totalDeg := by
    have ha := PolyTower.totalDeg_add_le (PolyTower.const p n 1) (PolyTower.neg P)
    have hn := PolyTower.totalDeg_neg P
    have hc := PolyTower.totalDeg_const p n 1
    change Q.totalDeg ≤ _ at ha
    omega
  exact Nat.le_trans hQ htd

private def boolVecIdx : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, b => (if b 0 then 1 else 0) + 2 * boolVecIdx (Fin.tail b)

private def boolVecOfIdx : (n : Nat) → Nat → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | n + 1, k => consVec (decide (k % 2 = 1)) (boolVecOfIdx n (k / 2))

private theorem boolVecIdx_ofIdx :
    ∀ (n k : Nat), k < 2 ^ n → boolVecIdx (boolVecOfIdx n k) = k
  | 0, k, hk => by simp [boolVecIdx]; omega
  | n + 1, k, hk => by
      have hk2 : k / 2 < 2 ^ n := by rw [Nat.pow_succ'] at hk; omega
      have ih := boolVecIdx_ofIdx n (k / 2) hk2
      change (if decide (k % 2 = 1) then 1 else 0) + 2 * boolVecIdx (boolVecOfIdx n (k / 2)) = k
      rw [ih]
      by_cases hm : k % 2 = 1 <;> simp [hm] <;> omega

private theorem nat_eq_of_testBit_lt :
    ∀ {m a b : Nat}, a < 2 ^ m → b < 2 ^ m → (∀ k < m, a.testBit k = b.testBit k) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | m + 1, a, b, ha, hb, hbit => by
      have ha2 : a / 2 < 2 ^ m := by rw [Nat.pow_succ'] at ha; omega
      have hb2 : b / 2 < 2 ^ m := by rw [Nat.pow_succ'] at hb; omega
      have hdiv := nat_eq_of_testBit_lt ha2 hb2 fun k hk => by
        simpa [Nat.testBit_succ] using hbit (k + 1) (by omega)
      have hmod_iff : a % 2 = 1 ↔ b % 2 = 1 := by
        simpa [Nat.testBit_zero] using congrArg (· = true) (hbit 0 (Nat.zero_lt_succ m))
      omega

/-- Constructive truth-table decoder from index `idx < 2 ^ (2 ^ n)`. -/
def decodeBoolMap (n idx : Nat) (b : Fin n → Bool) : Bool :=
  Nat.testBit idx (boolVecIdx b)

/-- Constructive enumeration of all `2 ^ (2 ^ n)` distinct Boolean predicates `(Fin n → Bool) → Bool`. -/
def allBoolMaps (n : Nat) : List ((Fin n → Bool) → Bool) :=
  (List.range (2 ^ (2 ^ n))).map (decodeBoolMap n)

/-- Length `(allBoolMaps n).length = 2 ^ (2 ^ n)`. -/
theorem allBoolMaps_length (n : Nat) : (allBoolMaps n).length = 2 ^ (2 ^ n) := by simp [allBoolMaps]

/-- Every truth table in `allBoolMaps n` is distinct (`Nodup`). -/
theorem allBoolMaps_nodup (n : Nat) : (allBoolMaps n).Nodup :=
  List.Nodup.map_on (fun _ h₁ _ h₂ heq =>
    nat_eq_of_testBit_lt (List.mem_range.mp h₁) (List.mem_range.mp h₂) fun k hk => by
      simpa only [decodeBoolMap, boolVecIdx_ofIdx n k hk] using congrFun heq (boolVecOfIdx n k))
    List.nodup_range

/-- Constructive enumeration of all `p ^ (2 * d)` padded Alice–Bob field traces
`Fin d → ZMod p × ZMod p`. -/
def allTraceVecs (p d : Nat) : List (Fin d → ZMod p × ZMod p) :=
  (allFieldPoints p d).flatMap fun a => (allFieldPoints p d).map fun b i => (a i, b i)

/-- Length `(allTraceVecs p d).length = p ^ (2 * d)` for `1 ≤ p`. -/
theorem allTraceVecs_length {p : Nat} (hp : 1 ≤ p) (d : Nat) :
    (allTraceVecs p d).length = p ^ (2 * d) := by
  simp only [allTraceVecs, List.length_flatMap, List.length_map,
    allFieldPoints_length hp d, List.map_const', list_sum_replicate_nat, ← Nat.pow_add, Nat.two_mul]

/-- Every trace `τ : Fin d → ZMod p × ZMod p` appears in `allTraceVecs p d` for `1 ≤ p`. -/
theorem mem_allTraceVecs {p : Nat} (hp : 1 ≤ p) {d : Nat} (τ : Fin d → ZMod p × ZMod p) :
    τ ∈ allTraceVecs p d :=
  List.mem_flatMap.mpr ⟨fun i => (τ i).1, mem_allFieldPoints hp _,
    List.mem_map.mpr ⟨fun i => (τ i).2, mem_allFieldPoints hp _, rfl⟩⟩

/-- Disjointness predicate `DISJ_n(X, Y) = ∃ b ∈ {0,1}^n, X b ∧ Y b`. -/
def disjPred {n : Nat} (X Y : (Fin n → Bool) → Bool) : Bool :=
  (allBoolVecs n).any fun b => X b && Y b

/-- Padded Alice–Bob trace of length `d` generated by evaluating an `AlgQueryTree (n + 1) p`
against `mleExt p (pairOracle X Y)`. -/
def algTraceFixed (p : Nat) {n : Nat} :
    (d : Nat) → AlgQueryTree (n + 1) p →
    ((Fin n → Bool) → Bool) → ((Fin n → Bool) → Bool) → (Fin d → ZMod p × ZMod p)
  | 0, _, _, _ => Fin.elim0
  | _ + 1, .halt _, _, _ => fun _ => (0, 0)
  | d + 1, .query q next, X, Y =>
      consVec (mleExt p X (Fin.tail q), mleExt p Y (Fin.tail q))
        (algTraceFixed p d (next (mleExt p (pairOracle X Y) q)) X Y)

/-- **Rectangle Cut-and-Paste Lemma:** if two pairs `(X₁, Y₁)` and `(X₂, Y₂)` produce the
same Alice–Bob trace of length `d ≥ T.depth`, then `(X₁, Y₂)` follows the identical path
and produces the identical tree evaluation as `(X₁, Y₁)`. -/
theorem algTraceFixed_cut_paste {p : Nat} (hp : 1 ≤ p) {n : Nat} :
    ∀ (d : Nat) (T : AlgQueryTree (n + 1) p) (X₁ Y₁ X₂ Y₂ : (Fin n → Bool) → Bool),
      T.depth ≤ d → algTraceFixed p d T X₁ Y₁ = algTraceFixed p d T X₂ Y₂ →
      T.eval (mleExt p (pairOracle X₁ Y₂)) = T.eval (mleExt p (pairOracle X₁ Y₁))
  | _, .halt _, _, _, _, _, _, _ => rfl
  | 0, .query _ _, _, _, _, _, hdep, _ => by simp [AlgQueryTree.depth] at hdep
  | d + 1, .query q next, X₁, Y₁, X₂, Y₂, hdep, htr => by
      obtain ⟨hX, hY⟩ := Prod.mk.inj (by simpa [algTraceFixed, consVec_zero] using congrFun htr 0)
      have hans1 : mleExt p (pairOracle X₁ Y₂) q = mleExt p (pairOracle X₁ Y₁) q := by
        rw [mleExt_pairOracle, mleExt_pairOracle, hY]
      have hans2 : mleExt p (pairOracle X₂ Y₂) q = mleExt p (pairOracle X₁ Y₁) q := by
        rw [mleExt_pairOracle, mleExt_pairOracle, ← hX, hY]
      have htail : algTraceFixed p d (next (mleExt p (pairOracle X₁ Y₁) q)) X₁ Y₁ =
          algTraceFixed p d (next (mleExt p (pairOracle X₁ Y₁) q)) X₂ Y₂ :=
        funext fun i => by simpa [algTraceFixed, consVec_succ, hans2] using congrFun htr i.succ
      have hm := le_foldl_max_of_mem (fun r => (next r).depth) (zmodList p) 0
        (mem_zmodList hp (mleExt p (pairOracle X₁ Y₁) q))
      simp only [AlgQueryTree.depth] at hdep
      simp only [AlgQueryTree.eval, hans1]
      exact algTraceFixed_cut_paste hp d _ X₁ Y₁ X₂ Y₂ (by omega) htail

/-- **Exponential Algebraic Query Lower Bound (`algebrizing_disj_query_lower_bound`):**
Every deterministic `AlgQueryTree (n + 1) p` computing `disjPred` on `pairOracle X Y`
with depth `≤ d` (for `1 ≤ p`) must satisfy `2 ^ (2 ^ n) ≤ p ^ (2 * d)`. -/
theorem algebrizing_disj_query_lower_bound {p : Nat} (hp : 1 ≤ p) {n d : Nat}
    (T : AlgQueryTree (n + 1) p) (hdep : T.depth ≤ d)
    (heval : ∀ X Y : (Fin n → Bool) → Bool,
      T.eval (mleExt p (pairOracle X Y)) = disjPred X Y) :
    2 ^ (2 ^ n) ≤ p ^ (2 * d) := by
  by_cases hle : 2 ^ (2 ^ n) ≤ p ^ (2 * d)
  · exact hle
  · exfalso
    have hgt : (allTraceVecs p d).length < (allBoolMaps n).length := by
      rw [allTraceVecs_length hp d, allBoolMaps_length]; omega
    obtain ⟨S₁, _, S₂, _, hne, htr⟩ := list_pigeonhole_collision
      (fun S => algTraceFixed p d T S (fun b => !S b))
      (allBoolMaps n) (allTraceVecs p d) (allBoolMaps_nodup n) (fun _ _ => mem_allTraceVecs hp _) hgt
    have h_disj_eq (S : (Fin n → Bool) → Bool) : disjPred S (fun b => !S b) = false := by
      simp only [disjPred]; apply List.any_eq_false.mpr; intro b _; cases S b <;> simp
    have h_diff : ∃ b : Fin n → Bool, S₁ b ≠ S₂ b := by
      cases hfd : (allBoolVecs n).find? fun b => decide (S₁ b ≠ S₂ b) with
      | some b => exact ⟨b, of_decide_eq_true (List.find?_some (p := fun b => decide (S₁ b ≠ S₂ b)) hfd)⟩
      | none =>
          exfalso; apply hne; funext b
          have hnone := List.find?_eq_none.mp hfd b (mem_allBoolVecs b)
          cases hb1 : S₁ b <;> cases hb2 : S₂ b <;> simp_all
    obtain ⟨b₀, _⟩ := h_diff
    have hkill (A B : (Fin n → Bool) → Bool)
        (htrAB : algTraceFixed p d T A (fun b => !A b) = algTraceFixed p d T B (fun b => !B b))
        (hA : A b₀ = true) (hB : B b₀ = false) : False := by
      have htrue : disjPred A (fun b => !B b) = true :=
        List.any_eq_true.mpr ⟨b₀, mem_allBoolVecs b₀, by simp [hA, hB]⟩
      have hev2 : T.eval (mleExt p (pairOracle A (fun b => !B b))) = false := by
        rw [algTraceFixed_cut_paste hp d T A (fun b => !A b) B (fun b => !B b) hdep htrAB,
          heval, h_disj_eq A]
      rw [heval, htrue] at hev2; cases hev2
    cases hb1 : S₁ b₀
    · exact hkill S₂ S₁ htr.symm (by cases h : S₂ b₀ <;> simp_all) hb1
    · exact hkill S₁ S₂ htr hb1 (by cases h : S₂ b₀ <;> simp_all)

/-! ### Part B: Algebraic Extension Oracles, Collapse, and Diagonalized Separation -/

/-- Least-significant-bit-first binary representation of `k : Nat`. -/
def binBits (k : Nat) : List Bool :=
  match k with
  | 0 => []
  | n + 1 => decide ((n + 1) % 2 = 1) :: binBits ((n + 1) / 2)
termination_by k

/-- Decode an LSB-first binary word into `Nat`. -/
def ofBinBits : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofBinBits bs

private theorem ofBinBits_lt_pow : ∀ w : List Bool, ofBinBits w < 2 ^ w.length
  | [] => by simp [ofBinBits]
  | b :: bs => by have := ofBinBits_lt_pow bs; cases b <;> simp [ofBinBits, Nat.pow_succ'] <;> omega

/-- Self-delimiting binary encoding of a natural number: unary bit-length followed by LSB bits. -/
def encodeNatBin (k : Nat) : List Bool :=
  unary (binBits k).length ++ binBits k

/-- Decode a self-delimiting binary natural number from the head of a word. -/
def parseNatBin (w : List Bool) : Option (Nat × List Bool) :=
  match parseUnary w with
  | none => none
  | some (len, tail) =>
      if tail.length < len then none else some (ofBinBits (tail.take len), tail.drop len)

private theorem parseNatBin_bounds {w : List Bool} {k : Nat} {rest : List Bool}
    (h : parseNatBin w = some (k, rest)) : k < 2 ^ w.length ∧ rest.length + 1 ≤ w.length := by
  unfold parseNatBin at h
  cases hu : parseUnary w with
  | none => simp [hu] at h
  | some p =>
      rcases p with ⟨len, tail⟩; simp only [hu] at h
      split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        have hwl : w.length = len + 1 + tail.length := by
          rw [parseUnary_sound w len tail hu]; simp
        have htk : (tail.take len).length = len := List.length_take_of_le (by omega)
        exact ⟨h.1 ▸ lt_of_lt_of_le (by simpa [htk] using ofBinBits_lt_pow (tail.take len))
          (Nat.pow_le_pow_right (by decide) (by omega)), by rw [← h.2, List.length_drop]; omega⟩

/-- Decode `d` consecutive self-delimiting natural numbers. -/
def parseNatList : Nat → List Bool → Option (List Nat × List Bool)
  | 0, w => some ([], w)
  | d + 1, w =>
      match parseNatBin w with
      | none => none
      | some (x, r1) => match parseNatList d r1 with
        | none => none
        | some (xs, r2) => some (x :: xs, r2)

private theorem parseNatList_bounds :
    ∀ {d : Nat} {w : List Bool} {xs : List Nat} {rest : List Bool},
      parseNatList d w = some (xs, rest) → d + rest.length ≤ w.length
  | 0, _, _, _, h => by simp [parseNatList] at h; rw [← h.2]; simp
  | d + 1, w, _, _, h => by
      simp only [parseNatList] at h
      cases hp : parseNatBin w with
      | none => simp [hp] at h
      | some p => cases hl : parseNatList d p.2 with
        | none => simp [hp, hl] at h
        | some q =>
            simp only [hp, hl, Option.some.injEq, Prod.mk.injEq] at h
            have := (parseNatBin_bounds hp).2; have := parseNatList_bounds hl
            rw [← h.2]; omega

/-- Encode an algebraic oracle query `(p, d, xs, bitIdx)` as a `true`-prefixed binary word. -/
def encodeAlgQuery (p d : Nat) (xs : List Nat) (bitIdx : Nat) : List Bool :=
  true :: (encodeNatBin p ++ encodeNatBin d ++ xs.flatMap encodeNatBin ++ encodeNatBin bitIdx)

/-- Parse a `true`-query payload into `(p, d, xs, bitIdx)`. -/
def parseAlgPayload (w : List Bool) : Option (Nat × Nat × List Nat × Nat) :=
  match parseNatBin w with
  | none => none
  | some (p, r1) =>
      match parseNatBin r1 with
      | none => none
      | some (d, r2) =>
          match parseNatList d r2 with
          | none => none
          | some (xs, r3) =>
              match parseNatBin r3 with
              | none => none
              | some (bitIdx, _) => some (p, d, xs, bitIdx)

private theorem parseAlgPayload_bounds {w : List Bool} {p d bitIdx : Nat} {xs : List Nat}
    (h : parseAlgPayload w = some (p, d, xs, bitIdx)) : p < 2 ^ w.length ∧ d + 2 ≤ w.length := by
  unfold parseAlgPayload at h
  cases h1 : parseNatBin w; · simp [h1] at h
  rename_i a; simp only [h1] at h; cases h2 : parseNatBin a.2; · simp [h2] at h
  rename_i b; simp only [h2] at h; cases h3 : parseNatList b.1 b.2; · simp [h3] at h
  rename_i c; simp only [h3] at h; cases h4 : parseNatBin c.2; · simp [h4] at h
  simp only [h4, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  have := parseNatBin_bounds h1; have := (parseNatBin_bounds h2).2
  have := parseNatList_bounds h3; exact ⟨by omega, by omega⟩

/-- Encode a Boolean vector `b : Fin d → Bool` as a `List Bool` of length `d`. -/
def vecToWord : {d : Nat} → (Fin d → Bool) → List Bool
  | 0, _ => []
  | _ + 1, b => b 0 :: vecToWord (Fin.tail b)

/-- Length `(vecToWord b).length = d`. -/
@[simp] theorem vecToWord_length : ∀ {d : Nat} (b : Fin d → Bool), (vecToWord b).length = d
  | 0, _ => rfl
  | _ + 1, b => by simp [vecToWord, vecToWord_length (Fin.tail b)]

/-- **Algebraic Extension Oracle (`algExtOracle A`):** preserves `A` identically on all
`false`-prefixed queries (and `[]`), while on `true :: payload` decoding `(p, d, xs, bitIdx)`
with `IsPrimeModulus p` it returns bit `bitIdx` of `mleExt p (fun b => A (false :: vecToWord b)) xs`. -/
def algExtOracle (A : List Bool → Bool) : List Bool → Bool
  | [] => A []
  | false :: q => A (false :: q)
  | true :: payload =>
      match parseAlgPayload payload with
      | none => false
      | some (p, d, xs, bitIdx) =>
          match p with
          | 0 => false
          | m + 1 =>
              if isPrimeModulusBool (m + 1) then
                Nat.testBit
                  (mleExt (m + 1) (fun b : Fin d → Bool => A (false :: vecToWord b))
                    (fun i => ((xs.getD i.1 0 : Nat) : ZMod (m + 1)))).val
                  bitIdx
              else false

/-- `algExtOracle A` agrees identically with `A` on every `false`-prefixed query. -/
@[simp] theorem algExtOracle_false (A : List Bool → Bool) (q : List Bool) :
    algExtOracle A (false :: q) = A (false :: q) := rfl

private theorem algExtOracle_agree_lt {A B : List Bool → Bool} {T : Nat}
    (h : ∀ w : List Bool, w.length < T → A w = B w) :
    ∀ q : List Bool, q.length < T → algExtOracle A q = algExtOracle B q
  | [], hq => h [] hq
  | false :: q, hq => h (false :: q) hq
  | true :: payload, hq => by
      simp only [algExtOracle]
      cases hp : parseAlgPayload payload with
      | none => rfl
      | some res =>
          obtain ⟨p, d, xs, bitIdx⟩ := res
          have hd := (parseAlgPayload_bounds hp).2
          have hslice : (fun b : Fin d → Bool => A (false :: vecToWord b)) =
              fun b : Fin d → Bool => B (false :: vecToWord b) :=
            funext fun b => h _ (by simp only [List.length_cons, vecToWord_length] at hq ⊢; omega)
          cases p <;> simp [hslice]

/-- Length-stratified fixed point oracle whose `false`-prefixed packets decide
`OracleCircuit.Sat (algExtOracle (algFixPrefix n))` for strictly shorter circuits. -/
def algFixPrefix : Nat → List Bool → Bool
  | 0, _ | _ + 1, [] | _ + 1, true :: _ => false
  | n + 1, false :: z =>
      if (false :: z).length < n then algFixPrefix n (false :: z)
      else match BoundedAcceptance.parse (false :: z) with
        | some (_, x, 0) => PNP.CircuitClosureOracle.satBool (algExtOracle (algFixPrefix n)) x
        | _ => false

/-- Fixed-point base oracle `algFixOracle`: on every `false`-prefixed `BoundedAcceptance` packet
for circuit `x`, it evaluates `OracleCircuit.Sat (algExtOracle algFixOracle) x`. -/
def algFixOracle (y : List Bool) : Bool :=
  algFixPrefix (y.length + 1) y

private theorem algFixPrefix_agree :
    ∀ {n m : Nat} {y : List Bool}, n ≤ m → y.length < n → algFixPrefix m y = algFixPrefix n y
  | 0, _, _, _, hy => by omega
  | _ + 1, 0, _, hnm, _ => by omega
  | _ + 1, _ + 1, [], _, _ | _ + 1, _ + 1, true :: _, _, _ => by simp [algFixPrefix]
  | n + 1, m + 1, false :: z, hnm, hy => by
      by_cases heq : n = m
      · subst heq; rfl
      · conv_lhs => unfold algFixPrefix
        rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.lt_of_lt_of_le hy (by omega)))]
        exact algFixPrefix_agree (by omega) hy

private theorem algFixOracle_packet (x : List Bool) :
    algFixOracle (BoundedAcceptance.encode (PNP.HFSWordTable.encodeTableNat []) x 0) =
      PNP.CircuitClosureOracle.satBool (algExtOracle algFixOracle) x := by
  let y := BoundedAcceptance.encode (PNP.HFSWordTable.encodeTableNat []) x 0
  obtain ⟨z, hz⟩ : ∃ z, y = false :: z := ⟨_, rfl⟩
  have hparse : BoundedAcceptance.parse y = some (PNP.HFSWordTable.encodeTableNat [], x, 0) :=
    BoundedAcceptance.parse_encode _ x 0
  have hxy : x.length < y.length := by
    rw [BoundedAcceptance.parse_sound y _ x 0 hparse, BoundedAcceptance.encode_length]; omega
  change algFixPrefix (y.length + 1) y = _
  conv_lhs => rw [hz, algFixPrefix]
  rw [← hz]; simp only [Nat.lt_irrefl, ↓reduceIte, hparse]
  exact PNP.CircuitClosureOracle.satBool_congr_short (algExtOracle_agree_lt fun _ _ =>
    algFixPrefix_agree (by omega) (by omega))

private theorem solverCode_inPA_of_packet (A L : List Bool → Bool)
    (hpkt : ∀ x : List Bool,
      A (BoundedAcceptance.encode (PNP.HFSWordTable.encodeTableNat []) x 0) = L x) :
    InPA (algExtOracle A) L := by
  refine ⟨solverCode [], solverCoeff [], 1, fun x => ⟨L x, ?_, rfl⟩⟩
  have harb := (OracleOneQueryApplication.arbitrary_oracle (PNP.HFSWordTable.encodeTableNat []) 0 0
    (algExtOracle A) x).1
  have hc : OracleOneQueryReduction.coefficient (PNP.HFSWordTable.encodeTableNat []) 0 0 =
      solverCoeff [] := by simp [OracleOneQueryReduction.coefficient, solverCoeff]
  have heq : algExtOracle A
      (BoundedAcceptance.encode (PNP.HFSWordTable.encodeTableNat []) x 0) = L x := by
    obtain ⟨z, hz⟩ : ∃ z, BoundedAcceptance.encode (PNP.HFSWordTable.encodeTableNat []) x 0 =
        false :: z := ⟨_, rfl⟩
    rw [hz, algExtOracle_false, ← hz, hpkt]
  simpa only [solverCode, hc, Nat.zero_mul, Nat.add_zero, heq, Nat.pow_one] using harb

/-- **Aaronson–Wigderson Collapse (`algebrizing_collapse_np_subseteq_p_tilde`):**
Both parts of the algebrizing collapse hold constructively:
1. For `A = algFixOracle`, its algebraic extension `Ã = algExtOracle algFixOracle` collapses all
   of `NP^{Ã}` into `P^{Ã}` (`∀ L, InNPA Ã L → InPA Ã L`).
2. For `bstar`, its algebraic extension `algExtOracle bstar` decides `satBool bstar` (the
   `NP^{bstar}`-complete circuit satisfiability language to which every `InNPA bstar L`
   polynomial-time reduces via `PolyCircuitReduces bstar L`) in linear time (`1` query). -/
theorem algebrizing_collapse_np_subseteq_p_tilde :
    (∀ L : List Bool → Bool,
      InNPA (algExtOracle algFixOracle) L → InPA (algExtOracle algFixOracle) L) ∧
    (InPA (algExtOracle bstar) (satBool bstar) ∧
      ∀ L : List Bool → Bool, InNPA bstar L → PolyCircuitReduces bstar L) :=
  ⟨(inPA_satBool_iff (algExtOracle algFixOracle)).mp
      (solverCode_inPA_of_packet algFixOracle (satBool (algExtOracle algFixOracle)) algFixOracle_packet),
    solverCode_inPA_of_packet bstar (satBool bstar) fun x => (bstar_packet [] x).trans
      (congrArg (fun O => satBool O x) (funext fun q => by dsimp [finiteOracle]; exact Bool.or_false _)),
    fun _ hL => inNPA_imp_polyCircuitReduces hL⟩

/-- **Algebraic Collapse of Quantified Boolean Formulas (`algebrizing_collapse_pspace_qbf`):**
Relative to `bstarQBF`, `qbfOracleSatBool bstarQBF` (equivalent to `OracleQBF.Sat bstarQBF`)
is decidable in deterministic polynomial time with access to `algExtOracle bstarQBF`. -/
theorem algebrizing_collapse_pspace_qbf :
    InPA (algExtOracle bstarQBF) (qbfOracleSatBool bstarQBF) ∧
      ∀ x : List Bool, (qbfOracleSatBool bstarQBF x = true ↔ OracleQBF.Sat bstarQBF x) :=
  ⟨solverCode_inPA_of_packet bstarQBF (qbfOracleSatBool bstarQBF) fun x =>
      (bstarQBF_packet [] x).trans (congrArg (fun O => qbfOracleSatBool O x)
        (funext fun q => by dsimp [finiteOracle]; exact Bool.or_false _)),
    fun x => qbfOracleSatBool_iff_sat bstarQBF x⟩

/-! ### Part B2: Diagonalized Separation (`NP^B ⊈ P^{\tilde{B}}` and `NP^{\tilde{B}} ⊈ P^B`) -/

/-- Disjointness test circuit `disjTestCircuit n` with `n` input wires: evaluates
`A (false :: false :: z) && A (false :: true :: z)` on assignment `z : List Bool` of length `n`. -/
def disjTestCircuit (n : Nat) : OracleCircuit.Circuit where
  varCount := n
  gates := [OracleCircuit.Gate.falsum, OracleCircuit.Gate.verum] ++
    (List.range n).map OracleCircuit.Gate.input ++
    [OracleCircuit.Gate.oracle (0 :: 0 :: (List.range n).map (· + 2)),
     OracleCircuit.Gate.oracle (0 :: 1 :: (List.range n).map (· + 2)),
     OracleCircuit.Gate.conj (n + 2) (n + 3)]
  output := n + 4

/-- Explicit quadratic length bound `disjBound n = 32 * (n + 5) ^ 2` for `disjTestCircuit n`. -/
def disjBound (n : Nat) : Nat :=
  32 * (n + 5) ^ 2

private theorem disjTestCircuit_wellFormed (n : Nat) : (disjTestCircuit n).WellFormed := by
  rw [OracleCircuit.Circuit.WellFormed.eq_1]
  have hlen : (disjTestCircuit n).gates.length = n + 5 := by simp [disjTestCircuit]
  refine ⟨by simp [disjTestCircuit], fun ⟨k, hk⟩ => ?_⟩
  have hk5 : k < n + 5 := hlen ▸ hk
  rcases k with _ | _ | k
  · simp [disjTestCircuit, OracleCircuit.Gate.valid.eq_1]
  · simp [disjTestCircuit, OracleCircuit.Gate.valid]
  · change ((disjTestCircuit n).gates[k + 2]'hk).valid n (k + 2) = true
    simp only [disjTestCircuit, List.cons_append, List.nil_append, List.getElem_cons_succ]
    by_cases hkn : k < n
    · rw [List.getElem_append_left (by simp [hkn]), List.getElem_map, List.getElem_range]
      simp [OracleCircuit.Gate.valid, hkn]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range]
      rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hkn) with rfl | hgt
      · simp [OracleCircuit.Gate.valid]
      · rcases Nat.eq_or_lt_of_le hgt with rfl | _
        · simp [OracleCircuit.Gate.valid]; omega
        · have h2 : k = n + 2 := by omega
          subst h2; simp [OracleCircuit.Gate.valid]

private theorem evalGates_append (A : List Bool → Bool) (z acc : List Bool)
    (gs₁ gs₂ : List OracleCircuit.Gate) :
    OracleCircuit.evalGates A z (gs₁ ++ gs₂) acc =
      OracleCircuit.evalGates A z gs₂ (OracleCircuit.evalGates A z gs₁ acc) := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons _ _ ih => simp [OracleCircuit.evalGates.eq_2, ih]

private theorem evalGates_inputs (A : List Bool → Bool) (z : List Bool) :
    ∀ k ≤ z.length,
      OracleCircuit.evalGates A z ((List.range k).map OracleCircuit.Gate.input) [false, true] =
        [false, true] ++ z.take k
  | 0, _ => by simp [OracleCircuit.evalGates.eq_1]
  | k + 1, hk => by
      rw [List.range_succ, List.map_append, evalGates_append, evalGates_inputs A z k (by omega),
        List.map_singleton, OracleCircuit.evalGates.eq_2, OracleCircuit.evalGates.eq_1,
        OracleCircuit.Gate.eval.eq_3, OracleCircuit.lookup.eq_1, List.getElem?_eq_getElem hk,
        Option.getD_some, List.take_succ_eq_append_getElem hk, List.append_assoc]

private theorem disjTestCircuit_eval (A : List Bool → Bool) (n : Nat) (z : List Bool) (hz : z.length = n) :
    OracleCircuit.evaluate A (disjTestCircuit n) z = (A (false :: false :: z) && A (false :: true :: z)) := by
  have hpre : OracleCircuit.evalGates A z [OracleCircuit.Gate.falsum, OracleCircuit.Gate.verum] [] =
      [false, true] := by
    simp [OracleCircuit.evalGates.eq_2, OracleCircuit.evalGates.eq_1,
      OracleCircuit.Gate.eval.eq_1, OracleCircuit.Gate.eval.eq_2]
  have hmap_base (extra : List Bool) (c : Bool) :
      ((0 :: (if c then 1 else 0) :: (List.range n).map (· + 2)).map
        (OracleCircuit.lookup (([false, true] ++ z) ++ extra))) = false :: c :: z := by
    have htl : ((List.range n).map (· + 2)).map
        (OracleCircuit.lookup (([false, true] ++ z) ++ extra)) = z := by
      refine List.ext_getElem (by simp [hz]) fun i hi _ => ?_
      have hi' : i < z.length := by simpa [hz] using hi
      simp only [List.getElem_map, List.getElem_range]
      change OracleCircuit.lookup (false :: true :: (z ++ extra)) (i + 2) = z[i]
      simp [OracleCircuit.lookup.eq_1, List.getElem?_append_left hi', hi']
    have hl0 : OracleCircuit.lookup (([false, true] ++ z) ++ extra) 0 = false := rfl
    have hl1 : OracleCircuit.lookup (([false, true] ++ z) ++ extra) 1 = true := rfl
    cases c <;> simp only [List.map_cons, ↓reduceIte, Bool.false_eq_true, hl0, hl1, htl]
  have hm0 := hmap_base [] false; simp only [List.append_nil, Bool.false_eq_true, ↓reduceIte] at hm0
  have hm1 := hmap_base [A (false :: false :: z)] true; simp only [↓reduceIte] at hm1
  rw [OracleCircuit.evaluate.eq_1]
  simp only [disjTestCircuit, List.append_assoc, evalGates_append, hpre,
    evalGates_inputs A z n (by omega), show z.take n = z by rw [← hz, List.take_length]]
  rw [OracleCircuit.evalGates.eq_2, OracleCircuit.Gate.eval.eq_6, hm0,
    OracleCircuit.evalGates.eq_2, OracleCircuit.Gate.eval.eq_6, hm1,
    OracleCircuit.evalGates.eq_2, OracleCircuit.evalGates.eq_1, OracleCircuit.Gate.eval.eq_5]
  let v0 := [false, true] ++ z; let v1 := v0 ++ [A (false :: false :: z)]
  let v2 := v1 ++ [A (false :: true :: z)]
  have hl2 : OracleCircuit.lookup v2 (n + 2) = A (false :: false :: z) := by
    simp only [v2, v1, OracleCircuit.lookup.eq_1, List.append_assoc]
    rw [List.getElem?_append_right (by simp [v0, hz]), List.getElem?_append_left (by simp [v0, hz])]
    simp [v0, hz]
  have hl3 : OracleCircuit.lookup v2 (n + 3) = A (false :: true :: z) := by
    have hv1 : v1.length = n + 3 := by simp [v1, v0, hz]
    simp only [v2, OracleCircuit.lookup.eq_1]; rw [List.getElem?_append_right (by omega), hv1]; simp
  change OracleCircuit.lookup (v2 ++ [OracleCircuit.lookup v2 (n + 2) && OracleCircuit.lookup v2 (n + 3)])
    (n + 4) = _
  rw [OracleCircuit.lookup.eq_1, List.getElem?_append_right (by simp [v2, v1, v0, hz]),
    show v2.length = n + 4 by simp [v2, v1, v0, hz]]; simp [hl2, hl3]

private theorem disjTestCircuit_sat_iff (A : List Bool → Bool) (n : Nat) :
    OracleCircuit.Sat A (OracleCircuit.encode (disjTestCircuit n)) ↔
      ∃ z : List Bool, z.length = n ∧ A (false :: false :: z) = true ∧ A (false :: true :: z) = true := by
  rw [OracleCircuit.Sat.eq_1, OracleCircuit.parse_encode _ (disjTestCircuit_wellFormed n)]
  simp only [Option.some.injEq, exists_eq_left', OracleCircuit.Satisfiable.eq_1]
  refine ⟨fun ⟨z, hz, hev⟩ => ⟨z, hz, ?_⟩, fun ⟨z, hz, h0, h1⟩ => ⟨z, hz, ?_⟩⟩
  · have := (disjTestCircuit_eval A n z hz).symm.trans hev; simpa [Bool.and_eq_true] using this
  · rw [disjTestCircuit_eval A n z hz, h0, h1]; rfl

private theorem disjTestCircuit_size_bound (n : Nat) :
    (OracleCircuit.encode (disjTestCircuit n)).length ≤ disjBound n := by
  have hun := OracleCircuit.unary_length
  have hfields (l : List Nat) (hlen : l.length ≤ n + 2) (hl : ∀ i ∈ l, i ≤ n + 2) :
      (OracleCircuit.fields l).length ≤ (n + 5) ^ 2 := by
    have hsub : (OracleCircuit.fields l).length ≤ l.length * (n + 3) := by
      rw [OracleCircuit.fields.eq_1]; induction l with
      | nil => simp
      | cons a l ih =>
          have := hl a List.mem_cons_self
          have := ih (by simp at hlen; omega) fun i hi => hl i (List.mem_cons_of_mem _ hi)
          simp only [List.flatMap_cons, List.length_append, hun, List.length_cons]
          rw [Nat.add_mul, Nat.one_mul]; omega
    exact le_trans hsub (by rw [Nat.pow_two]; exact Nat.mul_le_mul (le_trans hlen (by omega)) (by omega))
  have hinp : (OracleCircuit.encodeGates ((List.range n).map OracleCircuit.Gate.input)).length ≤
      (n + 5) ^ 2 := by
    rw [OracleCircuit.encodeGates.eq_1]
    have haux : ∀ k ≤ n, (List.flatMap OracleCircuit.encodeGate
        ((List.range k).map OracleCircuit.Gate.input)).length ≤ k * (n + 4) := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
          rw [List.range_succ, List.map_append, List.flatMap_append, List.length_append]
          have := ih (by omega)
          simp only [List.map_singleton, List.flatMap_singleton, OracleCircuit.encodeGate.eq_3,
            List.length_append, List.length_cons, List.length_nil, hun]
          rw [Nat.add_mul, Nat.one_mul]; omega
    exact le_trans (haux n (le_refl n)) (by rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega))
  rw [OracleCircuit.encode.eq_1, disjTestCircuit, disjBound]
  simp only [List.length_append, hun, List.length_cons, List.length_nil, List.length_map,
    List.length_range, OracleCircuit.encodeGates.eq_1, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, OracleCircuit.encodeGate.eq_1, OracleCircuit.encodeGate.eq_2,
    OracleCircuit.encodeGate.eq_6, OracleCircuit.encodeGate.eq_5]
  have hf1 := hfields (0 :: 0 :: (List.range n).map (· + 2)) (by simp) fun i hi => by
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hi
    rcases hi with rfl | rfl | ⟨_, _, rfl⟩ <;> omega
  have hf2 := hfields (0 :: 1 :: (List.range n).map (· + 2)) (by simp) fun i hi => by
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hi
    rcases hi with rfl | rfl | ⟨_, _, rfl⟩ <;> omega
  rw [OracleCircuit.encodeGates.eq_1] at hinp
  have h3 : n + 25 ≤ (n + 5) ^ 2 := by
    rw [Nat.pow_two]; exact le_trans (by omega) (Nat.mul_le_mul_right (n + 5) (by omega : 5 ≤ n + 5))
  omega

/-- Stage bit-dimension exponent `M` ensuring strict oracle separation and `2 * T ^ 2 < 2 ^ (2 ^ M)`. -/
def stageExp (prevExp prevT c k : Nat) : Nat :=
  max 12 (max (prevExp + 1) (max prevT (2 * c + 18 * k + 10)))

private theorem two_mul_sq_lt_pow : ∀ m : Nat, 12 ≤ m → 2 * m ^ 2 < 2 ^ m
  | m, hm => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      induction k with
      | zero => decide
      | succ k ih =>
          have h12 : 12 ≤ k + 12 := by omega
          have := ih h12
          have hsq : (k + 1 + 12) ^ 2 = (k + 12) ^ 2 + 2 * (k + 12) + 1 := by ring
          have h2 : 12 * (k + 12) ≤ (k + 12) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ h12
          conv_rhs => rw [show k + 1 + 12 = (k + 12) + 1 by omega, Nat.pow_succ']
          omega

private theorem add_one_le_pow_two : ∀ c : Nat, c + 1 ≤ 2 ^ c
  | 0 => by simp
  | c + 1 => by have := add_one_le_pow_two c; rw [Nat.pow_succ']; omega

private theorem stageExp_margin (prevExp prevT c k : Nat) :
    let M := stageExp prevExp prevT c k
    let T := c * (disjBound (2 ^ M) + 1) ^ k + 1
    2 * T ^ 2 < 2 ^ (2 ^ M) := by
  intro M T
  have hM12 : 12 ≤ M := le_max_left _ _
  have hMck : 2 * c + 18 * k + 10 ≤ M :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h2M : 5 ≤ 2 ^ M := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hM12)
  have hdb : disjBound (2 ^ M) + 1 ≤ 2 ^ (2 * M + 8) := by
    have hsq : (2 ^ M + 5) ^ 2 ≤ 2 ^ (2 * M + 2) := le_trans
      (Nat.pow_le_pow_left (by rw [Nat.pow_succ']; omega : 2 ^ M + 5 ≤ 2 ^ (M + 1)) 2)
      (by rw [← Nat.pow_mul, show (M + 1) * 2 = 2 * M + 2 by omega])
    have hmul : 32 * (2 ^ M + 5) ^ 2 ≤ 2 ^ (2 * M + 7) := by
      rw [show 2 * M + 7 = 5 + (2 * M + 2) by omega, Nat.pow_add]; exact Nat.mul_le_mul_left 32 hsq
    have := Nat.one_le_pow (2 * M + 7) 2 (by decide)
    have hpow8 : 2 ^ (2 * M + 8) = 2 ^ (2 * M + 7) * 2 := by
      rw [show 2 * M + 8 = (2 * M + 7) + 1 by omega, Nat.pow_succ]
    dsimp [disjBound]; omega
  have hTle : T ≤ 2 ^ (c + (2 * M + 8) * k) := by
    have := Nat.one_le_pow k (disjBound (2 ^ M) + 1) (Nat.succ_pos _)
    have hc1 : T ≤ (c + 1) * (disjBound (2 ^ M) + 1) ^ k := by dsimp [T]; rw [Nat.add_mul, Nat.one_mul]; omega
    exact le_trans hc1 (le_trans (Nat.mul_le_mul (add_one_le_pow_two c) (Nat.pow_le_pow_left hdb k))
      (by rw [← Nat.pow_mul, ← Nat.pow_add]))
  have h2T : 2 * T ^ 2 ≤ 2 ^ (2 * c + 1 + (4 * M + 16) * k) := by
    have hsqT := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hTle 2)
    rwa [← Nat.pow_mul, ← Nat.pow_succ', Nat.succ_eq_add_one,
      show (c + (2 * M + 8) * k) * 2 + 1 = 2 * c + 1 + (4 * M + 16) * k by ring] at hsqT
  have hexp : 2 * c + 1 + (4 * M + 16) * k < 2 ^ M := by
    have hMk : (4 * M + 16) * k ≤ M ^ 2 := by
      rw [Nat.pow_two]; refine le_trans (Nat.mul_le_mul_right k (by omega : 4 * M + 16 ≤ 6 * M)) ?_
      rw [Nat.mul_comm 6 M, Nat.mul_assoc]; exact Nat.mul_le_mul_left M (by omega : 6 * k ≤ M)
    have hMsq : M ≤ M ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right M (by omega)
    exact lt_of_lt_of_le (by omega) (two_mul_sq_lt_pow M hM12)
  exact lt_of_le_of_lt h2T (Nat.pow_lt_pow_right (by decide) hexp)

/-- Splice two `n`-bit Boolean slices `(X, Y)` onto `base` at `false :: false :: z` and
`false :: true :: z`. -/
def mergeSlice (base : List Bool → Bool) (n : Nat) (X Y : (Fin n → Bool) → Bool)
    (w : List Bool) : Bool :=
  match w with
  | false :: false :: z => if h : z.length = n then X (fun i => z[i.1]'(by omega)) else base w
  | false :: true :: z => if h : z.length = n then Y (fun i => z[i.1]'(by omega)) else base w
  | _ => base w

/-- Oracle evaluation mode: algebraic extension `algExtOracle A` when `useAlg = true`,
plain `A` when `false`. -/
def evalMode (useAlg : Bool) (A : List Bool → Bool) : List Bool → Bool :=
  if useAlg then algExtOracle A else A

private theorem vecToWord_getElem :
    ∀ {d : Nat} (b : Fin d → Bool) (i : Fin d),
      let w := vecToWord b
      w[i.1]'(by simp [w, vecToWord_length]) = b i
  | 0, _, i => Fin.elim0 i
  | _ + 1, b, i => Fin.cases rfl (fun k => vecToWord_getElem (Fin.tail b) k) i

private theorem mergeSlice_pairOracle (base : List Bool → Bool) (n : Nat)
    (X Y : (Fin n → Bool) → Bool) :
    (fun b : Fin (n + 1) → Bool => mergeSlice base n X Y (false :: vecToWord b)) = pairOracle X Y := by
  funext b; cases hb0 : b 0 <;> simp only [mergeSlice, vecToWord, hb0, pairOracle, vecToWord_length,
    ↓reduceDIte, Bool.false_eq_true]
  · congr 1; funext i; exact vecToWord_getElem (Fin.tail b) i
  · congr 1; funext i; exact vecToWord_getElem (Fin.tail b) i

private def querySlice (tag useAlg : Bool) (n T : Nat) (q : List Bool)
    (F : (Fin n → Bool) → Bool) : ZMod (2 ^ T) :=
  match q with
  | false :: b1 :: z =>
      if b1 = tag then
        if h : z.length = n then (if F (fun i => z[i.1]'(by omega)) then 1 else 0) else 0
      else 0
  | true :: payload =>
      if useAlg then match parseAlgPayload payload with
        | some (m + 1, d, xs, _) =>
            if d = n + 1 ∧ isPrimeModulusBool (m + 1) = true then
              ((mleExt (m + 1) F
                (fun i => ((xs.getD (i.1 + 1) 0 : Nat) : ZMod (m + 1)))).val : ZMod (2 ^ T))
            else 0
        | _ => 0
      else 0
  | _ => 0

private theorem natCast_zmod_val (k : Nat) :
    ∀ a : Nat, Fin.val (a : ZMod (k + 1)) = a % (k + 1)
  | 0 => rfl
  | a + 1 => by
      have h1 : Fin.val (1 : ZMod (k + 1)) = 1 % (k + 1) := by cases k <;> rfl
      rw [Nat.cast_add, Nat.cast_one]
      erw [Fin.val_add, natCast_zmod_val k a, h1, ← Nat.add_mod]

private theorem natCast_zmod_inj {N a b : Nat} (ha : a < N) (hb : b < N)
    (h : ((a : Nat) : ZMod N) = ((b : Nat) : ZMod N)) : a = b := by
  rcases N with _ | k
  · omega
  · have hv := congrArg Fin.val h
    rw [natCast_zmod_val k a, natCast_zmod_val k b, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
    exact hv

private theorem evalMode_eq_of_querySlice {useAlg : Bool} {base : List Bool → Bool}
    {n T : Nat} (hT : 1 ≤ T) {q : List Bool} (hq : q.length < T)
    {X₁ Y₁ X₂ Y₂ : (Fin n → Bool) → Bool}
    (hA : querySlice false useAlg n T q X₁ = querySlice false useAlg n T q X₂)
    (hB : querySlice true useAlg n T q Y₁ = querySlice true useAlg n T q Y₂) :
    evalMode useAlg (mergeSlice base n X₁ Y₂) q = evalMode useAlg (mergeSlice base n X₁ Y₁) q ∧
    evalMode useAlg (mergeSlice base n X₂ Y₂) q = evalMode useAlg (mergeSlice base n X₁ Y₁) q := by
  have h10 : (1 : ZMod (2 ^ T)) ≠ 0 :=
    zmod_one_ne_zero (Nat.pow_le_pow_right (n := 2) (by decide) hT)
  rcases q with _ | ⟨_ | _, tl⟩
  · cases useAlg <;> exact ⟨rfl, rfl⟩
  · have hfx (A : List Bool → Bool) : evalMode useAlg A (false :: tl) = A (false :: tl) := by
      cases useAlg <;> rfl
    have hbinj (F G : (Fin n → Bool) → Bool) (b : Fin n → Bool)
        (hEq : (if F b then (1 : ZMod (2 ^ T)) else 0) = if G b then 1 else 0) : F b = G b := by
      cases h1 : F b <;> cases h2 : G b <;> simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hEq
      all_goals first | rfl | exact absurd hEq h10 | exact absurd hEq h10.symm
    rw [hfx, hfx, hfx]
    rcases tl with _ | ⟨_ | _, z⟩
    · simp [mergeSlice]
    · simp only [mergeSlice]; split
      · next h =>
          simp only [querySlice, ↓reduceIte, h, ↓reduceDIte] at hA
          exact ⟨trivial, (hbinj X₁ X₂ (fun i => z[i.1]'(by omega)) hA).symm⟩
      · simp
    · simp only [mergeSlice]; split
      · next h =>
          simp only [querySlice, ↓reduceIte, h, ↓reduceDIte] at hB
          have hY := (hbinj Y₁ Y₂ (fun i => z[i.1]'(by omega)) hB).symm
          exact ⟨hY, hY⟩
      · simp
  · cases useAlg
    · simp [evalMode, mergeSlice]
    · simp only [evalMode, ↓reduceIte, algExtOracle]
      cases hp : parseAlgPayload tl with
      | none => simp
      | some res =>
          rcases res with ⟨_ | m, d, xs, bitIdx⟩
          · simp
          · simp only; by_cases hpr : isPrimeModulusBool (m + 1) = true
            · by_cases hd : d = n + 1
              · subst hd
                have hm2 : m + 1 < 2 ^ T := lt_of_lt_of_le (parseAlgPayload_bounds hp).1
                  (Nat.pow_le_pow_right (n := 2) (by decide) (by simp at hq; omega))
                simp only [querySlice, ↓reduceIte, hp, hpr, and_self] at hA hB
                let pt : Fin n → ZMod (m + 1) :=
                  fun i => ((xs.getD (i.1 + 1) 0 : Nat) : ZMod (m + 1))
                have hmX : mleExt (m + 1) X₁ pt = mleExt (m + 1) X₂ pt :=
                  Fin.ext (natCast_zmod_inj (lt_trans (Fin.isLt _) hm2)
                    (lt_trans (Fin.isLt _) hm2) hA)
                have hmY : mleExt (m + 1) Y₁ pt = mleExt (m + 1) Y₂ pt :=
                  Fin.ext (natCast_zmod_inj (lt_trans (Fin.isLt _) hm2)
                    (lt_trans (Fin.isLt _) hm2) hB)
                simp only [hpr, ↓reduceIte, mergeSlice_pairOracle, mleExt_pairOracle,
                  show Fin.tail (fun i : Fin (n + 1) =>
                    ((xs.getD i.1 0 : Nat) : ZMod (m + 1))) = pt from rfl, hmX, hmY]
                exact ⟨trivial, trivial⟩
              · have hne (X Y : (Fin n → Bool) → Bool) (b : Fin d → Bool) :
                    mergeSlice base n X Y (false :: vecToWord b) = base (false :: vecToWord b) := by
                  have hlen : (false :: vecToWord b).length ≠ n + 2 := by
                    simp [vecToWord_length]; omega
                  rcases hv : vecToWord b with _ | ⟨_ | _, z⟩ <;> simp [mergeSlice] <;>
                    intro hz <;> simp [hv, hz] at hlen
                simp [hne]
            · simp [hpr]

private def qtDepth : ClockedOracle.QueryTree (List Bool) → Nat
  | .halt _ => 0
  | .query _ next => 1 + max (qtDepth (next false)) (qtDepth (next true))

private theorem unroll_qtDepth_le {C : Type} (M : OracleFuel.Machine C (List Bool)) :
    ∀ (fuel : Nat) (st : C), qtDepth (OracleFuel.unroll M fuel st) ≤ fuel
  | 0, _ => by simp [OracleFuel.unroll.eq_1, qtDepth]
  | fuel + 1, st => by
      rw [OracleFuel.unroll.eq_2]; cases M st with
      | halt _ => simp [qtDepth]
      | step st' => exact le_trans (unroll_qtDepth_le M fuel st') (Nat.le_succ _)
      | query _ f =>
          have h0 := unroll_qtDepth_le M fuel (f false)
          have h1 := unroll_qtDepth_le M fuel (f true)
          simp only [qtDepth]; omega

private def qtTraceAux (useAlg : Bool) (base : List Bool → Bool) (n T : Nat) :
    Nat → ClockedOracle.QueryTree (List Bool) → ((Fin n → Bool) → Bool) →
    ((Fin n → Bool) → Bool) → Fin T → ZMod (2 ^ T) × ZMod (2 ^ T)
  | _, .halt _, _, _ => fun _ => (0, 0)
  | idx, .query q next, X, Y =>
      let rest := qtTraceAux useAlg base n T (idx + 1)
        (next (evalMode useAlg (mergeSlice base n X Y) q)) X Y
      if h : idx < T then
        updateFin rest ⟨idx, h⟩ (querySlice false useAlg n T q X, querySlice true useAlg n T q Y)
      else rest

private theorem qtTraceAux_lt_zero (useAlg : Bool) (base : List Bool → Bool) (n T : Nat) :
    ∀ (idx : Nat) (qt : ClockedOracle.QueryTree (List Bool)) (X Y : (Fin n → Bool) → Bool)
      (j : Fin T), j.1 < idx → qtTraceAux useAlg base n T idx qt X Y j = (0, 0)
  | _, .halt _, _, _, _, _ => rfl
  | idx, .query q next, X, Y, j, hj => by
      simp only [qtTraceAux]; split
      · next h =>
          have hne : j ≠ ⟨idx, h⟩ := fun he => by have hv := congrArg Fin.val he; simp at hv; omega
          simp only [updateFin, hne, ↓reduceIte]
          exact qtTraceAux_lt_zero useAlg base n T (idx + 1) _ X Y j (by omega)
      · exact qtTraceAux_lt_zero useAlg base n T (idx + 1) _ X Y j (by omega)

private theorem qtTraceAux_cut_paste {useAlg : Bool} {base : List Bool → Bool} {n T : Nat}
    (hT : 1 ≤ T) :
    ∀ (idx : Nat) (qt : ClockedOracle.QueryTree (List Bool)) (X₁ Y₁ X₂ Y₂ : (Fin n → Bool) → Bool),
      idx + qtDepth qt ≤ T →
      (∀ w ∈ ClockedOracle.queries qt (evalMode useAlg (mergeSlice base n X₁ Y₁)), w.length < T) →
      qtTraceAux useAlg base n T idx qt X₁ Y₁ = qtTraceAux useAlg base n T idx qt X₂ Y₂ →
      ClockedOracle.outcome qt (evalMode useAlg (mergeSlice base n X₁ Y₂)) =
        ClockedOracle.outcome qt (evalMode useAlg (mergeSlice base n X₁ Y₁))
  | _, .halt _, _, _, _, _, _, _, _ => rfl
  | idx, .query q next, X₁, Y₁, X₂, Y₂, hdep, hq_lt, htr => by
      have hidx : idx < T := by simp [qtDepth] at hdep; omega
      have h0 := congrFun htr ⟨idx, hidx⟩
      simp only [qtTraceAux, hidx, ↓reduceDIte, updateFin, ↓reduceIte] at h0
      obtain ⟨hA, hB⟩ := Prod.mk.inj h0
      obtain ⟨hans12, hans22⟩ := evalMode_eq_of_querySlice hT (hq_lt q List.mem_cons_self) hA hB
      have htail : qtTraceAux useAlg base n T (idx + 1)
            (next (evalMode useAlg (mergeSlice base n X₁ Y₁) q)) X₁ Y₁ =
          qtTraceAux useAlg base n T (idx + 1)
            (next (evalMode useAlg (mergeSlice base n X₂ Y₂) q)) X₂ Y₂ := by
        funext j; by_cases hj : j.1 < idx + 1
        · rw [qtTraceAux_lt_zero _ _ _ _ _ _ _ _ _ hj, qtTraceAux_lt_zero _ _ _ _ _ _ _ _ _ hj]
        · have hne : j ≠ ⟨idx, hidx⟩ := fun he => by subst he; simp at hj
          have hjt := congrFun htr j
          simpa only [qtTraceAux, hidx, ↓reduceDIte, updateFin, hne, ↓reduceIte] using hjt
      rw [hans22] at htail
      have hsub_dep : idx + 1 + qtDepth (next (evalMode useAlg (mergeSlice base n X₁ Y₁) q)) ≤ T := by
        simp only [qtDepth] at hdep; cases evalMode useAlg (mergeSlice base n X₁ Y₁) q <;> omega
      change ClockedOracle.outcome (next (evalMode useAlg (mergeSlice base n X₁ Y₂) q)) _ =
        ClockedOracle.outcome (next (evalMode useAlg (mergeSlice base n X₁ Y₁) q)) _
      rw [hans12]
      exact qtTraceAux_cut_paste hT (idx + 1) _ X₁ Y₁ X₂ Y₂ hsub_dep
        (fun w hw => hq_lt w (List.mem_cons_of_mem _ hw)) htail

private theorem disjTestCircuit_sat_iff_mode (shift : Bool) (A : List Bool → Bool) (n : Nat) :
    OracleCircuit.Sat (evalMode shift A) (OracleCircuit.encode (disjTestCircuit n)) ↔
      ∃ z, z.length = n ∧ A (false :: false :: z) = true ∧ A (false :: true :: z) = true := by
  cases shift
  · exact disjTestCircuit_sat_iff A n
  · simpa [evalMode, algExtOracle_false] using disjTestCircuit_sat_iff (algExtOracle A) n

private theorem disjTestCircuit_sat_mergeSlice (shift : Bool) (base : List Bool → Bool) (n : Nat)
    (X Y : (Fin n → Bool) → Bool) :
    PNP.CircuitClosureOracle.satBool (evalMode shift (mergeSlice base n X Y))
        (OracleCircuit.encode (disjTestCircuit n)) = disjPred X Y := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [PNP.CircuitClosureOracle.satBool_iff_sat, disjTestCircuit_sat_iff_mode, disjPred,
    List.any_eq_true]
  constructor
  · rintro ⟨z, hz, hX, hY⟩
    simp only [mergeSlice, hz, ↓reduceDIte] at hX hY
    exact ⟨fun i => z[i.1]'(hz ▸ i.2), mem_allBoolVecs _, by simp [hX, hY]⟩
  · rintro ⟨b, _, hb⟩
    rw [Bool.and_eq_true] at hb
    let z := (List.finRange n).map b
    have heq : (fun i : Fin n => z[i.1]'(by simp [z])) = b := funext fun i => by simp [z]
    refine ⟨z, by simp [z], ?_, ?_⟩
    · simp only [mergeSlice, z, List.length_map, List.length_finRange, ↓reduceDIte, heq, hb.1]
    · simp only [mergeSlice, z, List.length_map, List.length_finRange, ↓reduceDIte, heq, hb.2]

private theorem evalMode_agree_lt {useAlg : Bool} {A B : List Bool → Bool} {T : Nat}
    (h : ∀ w : List Bool, w.length < T → A w = B w) :
    ∀ q : List Bool, q.length < T → evalMode useAlg A q = evalMode useAlg B q := by
  cases useAlg <;> [exact h; exact algExtOracle_agree_lt h]

private theorem evalCode_congr_lt {e : Nat} {A B : List Bool → Bool} {xs : List Bool} {fuel : Nat}
    (h : ∀ q : List Bool, q.length < fuel → A q = B q) :
    evalCode e A xs fuel = evalCode e B xs fuel := by
  rw [evalCode_corresponds, evalCode_corresponds]
  exact OracleFuel.eval_eq_of_transcript_agreement _ B A fuel _ fun q hq =>
    h q (transcriptCode_word_length_lt e B xs fuel q (by simpa only [transcriptCode_corresponds] using hq))

private def defeatsMachine (useAlg : Bool) (base : List Bool → Bool)
    (n e c k : Nat) (X Y : (Fin n → Bool) → Bool) : Bool :=
  let x := OracleCircuit.encode (disjTestCircuit n)
  evalCode e (evalMode useAlg (mergeSlice base n X Y)) x (c * (x.length + 1) ^ k) !=
    some (disjPred X Y)

private def findDefeatingPair (useAlg : Bool) (base : List Bool → Bool)
    (n e c k : Nat) : ((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool) :=
  ((allBoolMaps n).flatMap fun X => (allBoolMaps n).map fun S => (X, fun b => !S b)).find?
      (fun p => defeatsMachine useAlg base n e c k p.1 p.2)
    |>.getD (fun _ => false, fun _ => false)

private theorem find?_getD_spec {α : Type} (xs : List α) (p : α → Bool) (dflt : α)
    (hnone : xs.find? p = none → False) :
    p ((xs.find? p).getD dflt) = true := by
  cases h : xs.find? p with
  | some _ => exact List.find?_some h
  | none => exact False.elim (hnone h)

private theorem findDefeatingPair_spec (useAlg : Bool) (base : List Bool → Bool)
    (n e c k : Nat) (hmargin : 2 * (c * (disjBound n + 1) ^ k + 1) ^ 2 < 2 ^ n) :
    let P := findDefeatingPair useAlg base n e c k
    defeatsMachine useAlg base n e c k P.1 P.2 = true := by
  let pairs := (allBoolMaps n).flatMap fun X => (allBoolMaps n).map fun S => (X, fun b => !S b)
  refine find?_getD_spec pairs (fun p => defeatsMachine useAlg base n e c k p.1 p.2)
    (fun _ => false, fun _ => false) fun hf => ?_
  let x := OracleCircuit.encode (disjTestCircuit n); let T' := c * (x.length + 1) ^ k
  let T := c * (disjBound n + 1) ^ k + 1
  have hT1 : 1 ≤ T := Nat.le_add_left 1 _
  have hT'lt : T' < T := Nat.lt_succ_of_le (Nat.mul_le_mul_left c (Nat.pow_le_pow_left
    (Nat.succ_le_succ (disjTestCircuit_size_bound n)) k))
  let M := OracleTapeMachine.machine (OracleTapeMachine.decodeProgram e)
  let qt := OracleFuel.unroll M T' (OracleTapeMachine.initial x)
  have hall : ∀ X ∈ allBoolMaps n, ∀ S ∈ allBoolMaps n,
      ClockedOracle.outcome qt (evalMode useAlg (mergeSlice base n X (fun b => !S b))) =
        some (disjPred X (fun b => !S b)) ∧
      (∀ w ∈ ClockedOracle.queries qt (evalMode useAlg (mergeSlice base n X (fun b => !S b))),
        w.length < T) := fun X hX S hS => by
    have hfalse := Bool.eq_false_iff.mpr (List.find?_eq_none.mp hf (X, fun b => !S b)
      (List.mem_flatMap.mpr ⟨X, hX, List.mem_map.mpr ⟨S, hS, rfl⟩⟩))
    have heval : evalCode e (evalMode useAlg (mergeSlice base n X (fun b => !S b))) x T' =
        some (disjPred X (fun b => !S b)) := by
      simpa [defeatsMachine, x, T', bne_eq_false_iff_eq] using hfalse
    rw [evalCode_corresponds, ← OracleFuel.unroll_outcome] at heval
    refine ⟨heval, fun w hw => ?_⟩
    rw [OracleFuel.unroll_queries, ← transcriptCode_corresponds] at hw
    exact lt_trans (transcriptCode_word_length_lt e _ x T' w hw) hT'lt
  have hlen : (allTraceVecs (2 ^ T) T).length < (allBoolMaps n).length := by
    rw [allTraceVecs_length (Nat.one_le_pow T 2 (by decide)) T, allBoolMaps_length, ← Nat.pow_mul,
      show T * (2 * T) = 2 * T ^ 2 by rw [Nat.pow_two]; ring]
    exact Nat.pow_lt_pow_right (by decide) hmargin
  obtain ⟨S₁, hS1, S₂, hS2, hne, htr⟩ := list_pigeonhole_collision
    (fun S => qtTraceAux useAlg base n T 0 qt S (fun b => !S b))
    (allBoolMaps n) (allTraceVecs (2 ^ T) T) (allBoolMaps_nodup n)
    (fun _ _ => mem_allTraceVecs (Nat.one_le_pow T 2 (by decide)) _) hlen
  have hself (S : (Fin n → Bool) → Bool) : disjPred S (fun b => !S b) = false := by
    unfold disjPred; rw [List.any_eq_false]; intro b _; cases hSb : S b <;> simp [hSb]
  have hcut (Sₐ Sᵦ : (Fin n → Bool) → Bool) (hSa : Sₐ ∈ allBoolMaps n) (hSb : Sᵦ ∈ allBoolMaps n)
      (htr_ab : qtTraceAux useAlg base n T 0 qt Sₐ (fun b => !Sₐ b) =
        qtTraceAux useAlg base n T 0 qt Sᵦ (fun b => !Sᵦ b)) : disjPred Sₐ (fun b => !Sᵦ b) = false := by
    have hq := qtTraceAux_cut_paste hT1 0 qt Sₐ (fun b => !Sₐ b) Sᵦ (fun b => !Sᵦ b)
      (by simpa only [Nat.zero_add] using le_trans (unroll_qtDepth_le M T' _) hT'lt.le)
      (hall Sₐ hSa Sₐ hSa).2 htr_ab
    rw [(hall Sₐ hSa Sᵦ hSb).1, (hall Sₐ hSa Sₐ hSa).1, hself] at hq; exact Option.some.inj hq
  cases hany : (allBoolVecs n).any fun b => S₁ b != S₂ b
  · simp only [List.any_eq_false, bne_iff_ne, ne_eq, not_not] at hany
    exact hne (funext fun b => hany b (mem_allBoolVecs b))
  · obtain ⟨b, _, hb⟩ := List.any_eq_true.mp hany
    cases h1 : S₁ b <;> cases h2 : S₂ b <;> simp [h1, h2] at hb
    · have hdisj : disjPred S₂ (fun b => !S₁ b) = true :=
        List.any_eq_true.mpr ⟨b, mem_allBoolVecs b, by simp [h1, h2]⟩
      rw [hcut S₂ S₁ hS2 hS1 htr.symm] at hdisj; cases hdisj
    · have hdisj : disjPred S₁ (fun b => !S₂ b) = true :=
        List.any_eq_true.mpr ⟨b, mem_allBoolVecs b, by simp [h1, h2]⟩
      rw [hcut S₁ S₂ hS1 hS2 htr] at hdisj; cases hdisj

private def stageState : Nat → (List Bool → Bool) × Nat × Nat
  | 0 => (fun _ => false, 12, 1)
  | s + 1 =>
      let prev := stageState s
      let tri := CodedClockedFamily.enumerate (s / 3)
      let M := stageExp prev.2.1 prev.2.2 tri.2.1 tri.2.2
      let n := 2 ^ M
      let T := tri.2.1 * (disjBound n + 1) ^ tri.2.2 + 1
      let P := findDefeatingPair (decide (s % 3 = 0)) prev.1 n tri.1 tri.2.1 tri.2.2
      (mergeSlice prev.1 n P.1 P.2, M, T)

/-- Explicit diagonalizing oracle `sepOracle : List Bool → Bool` simultaneously
separating `NP^B` from `P^{\tilde{B}}`, `NP^{\tilde{B}}` from `P^B`, and `NP^B` from `P^B`. -/
def sepOracle (w : List Bool) : Bool :=
  (stageState (w.length + 1)).1 w

private theorem nat_lt_pow_two : ∀ m : Nat, m < 2 ^ m
  | 0 => by decide
  | m + 1 => by
      have ih := nat_lt_pow_two m
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [Nat.pow_succ, Nat.mul_two]; omega

private theorem stageState_step_bounds (r : Nat) :
    12 ≤ (stageState (r + 1)).2.1 ∧ (stageState r).2.1 + 1 ≤ (stageState (r + 1)).2.1 ∧
      (stageState r).2.2 ≤ (stageState (r + 1)).2.1 := by
  dsimp only [stageState, stageExp]
  exact ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)⟩

private theorem stageState_exp_ge : ∀ s : Nat, 12 + s ≤ (stageState s).2.1
  | 0 => Nat.le_refl 12
  | s + 1 => by have := (stageState_step_bounds s).2.1; have := stageState_exp_ge s; omega

private theorem stageState_tail_bounds (s : Nat) : ∀ d : Nat, 1 ≤ d →
    (stageState s).2.1 + d ≤ (stageState (s + d)).2.1 ∧ (stageState s).2.2 ≤ (stageState (s + d)).2.1
  | 0, hd => absurd hd (by omega)
  | 1, _ => (stageState_step_bounds s).2
  | d + 2, _ => by
      have ih := stageState_tail_bounds s (d + 1) (Nat.le_add_left 1 d)
      have hst := (stageState_step_bounds (s + (d + 1))).2.1
      rw [← Nat.add_assoc]
      exact ⟨le_trans (by omega) hst, le_trans ih.2 (le_trans (Nat.le_succ _) hst)⟩

private theorem mergeSlice_agree_ne_len (base : List Bool → Bool) (n : Nat)
    (X Y : (Fin n → Bool) → Bool) (w : List Bool) (hw : w.length ≠ n + 2) :
    mergeSlice base n X Y w = base w := by
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, z⟩⟩ <;> simp [mergeSlice]
  all_goals exact fun h => absurd (by simp [h]) hw

private theorem stageState_tail_agree (s : Nat) (w : List Bool)
    (hw : w.length < max (2 ^ (stageState (s + 1)).2.1 + 3) (stageState (s + 1)).2.2) :
    ∀ d : Nat, (stageState (s + 1 + d)).1 w = (stageState (s + 1)).1 w
  | 0 => rfl
  | d + 1 => by
      have htb := stageState_tail_bounds (s + 1) (d + 1) (Nat.zero_lt_succ d)
      have h12 : 12 ≤ (stageState (s + 1)).2.1 := by have := stageState_exp_ge (s + 1); omega
      have h3 : 3 ≤ 2 ^ (stageState (s + 1)).2.1 :=
        le_trans (by decide) (Nat.pow_le_pow_right (by decide) h12)
      have hpow : 2 ^ (stageState (s + 1)).2.1 + 3 ≤ 2 ^ (stageState (s + 1 + (d + 1))).2.1 := by
        have hadd : 2 ^ (stageState (s + 1)).2.1 + 3 ≤ 2 ^ ((stageState (s + 1)).2.1 + 1) := by
          rw [Nat.pow_succ, Nat.mul_two]; omega
        exact le_trans hadd (Nat.pow_le_pow_right (by decide) (by omega))
      have hlt2 : (stageState (s + 1)).2.2 < 2 ^ (stageState (s + 1 + (d + 1))).2.1 + 2 :=
        lt_of_le_of_lt htb.2 (lt_trans (nat_lt_pow_two _) (by omega))
      have hne : w.length ≠ 2 ^ (stageState (s + 1 + (d + 1))).2.1 + 2 := by omega
      exact (mergeSlice_agree_ne_len _ _ _ _ w hne).trans (stageState_tail_agree s w hw d)

private theorem stageState_frozen_from_len (w : List Bool) :
    ∀ d : Nat, (stageState (w.length + 1 + d)).1 w = sepOracle w
  | 0 => rfl
  | d + 1 => by
      have h12 := stageState_exp_ge (w.length + 1 + (d + 1))
      have hlt : w.length < 2 ^ (stageState (w.length + 1 + (d + 1))).2.1 + 2 :=
        lt_trans (by omega : w.length < (stageState (w.length + 1 + (d + 1))).2.1)
          (lt_trans (nat_lt_pow_two _) (Nat.lt_add_of_pos_right (by decide)))
      exact (mergeSlice_agree_ne_len _ _ _ _ w hlt.ne).trans (stageState_frozen_from_len w d)

private theorem sepOracle_agree_stage (s : Nat) (w : List Bool)
    (hw : w.length < max (2 ^ (stageState (s + 1)).2.1 + 3) (stageState (s + 1)).2.2) :
    sepOracle w = (stageState (s + 1)).1 w := by
  by_cases h : s + 1 ≤ w.length + 1
  · have heq : w.length + 1 = s + 1 + (w.length + 1 - (s + 1)) := by omega
    change (stageState (w.length + 1)).1 w = _; rw [heq]; exact stageState_tail_agree s w hw _
  · have heq : s + 1 = w.length + 1 + (s + 1 - (w.length + 1)) := by omega
    rw [heq, stageState_frozen_from_len w _]

private theorem stageState_succ_eq (s rem e' c' k' : Nat)
    (henum : CodedClockedFamily.enumerate (s / 3) = (e', c', k')) (hsmod : s % 3 = rem) :
    let prev := stageState s; let M := stageExp prev.2.1 prev.2.2 c' k'
    let n := 2 ^ M; let T := c' * (disjBound n + 1) ^ k' + 1
    let P := findDefeatingPair (decide (rem = 0)) prev.1 n e' c' k'
    (stageState (s + 1)).1 = mergeSlice prev.1 n P.1 P.2 ∧
      (stageState (s + 1)).2.1 = M ∧ (stageState (s + 1)).2.2 = T := by
  intro prev M n T P
  have h : stageState (s + 1) = (mergeSlice prev.1 n P.1 P.2, M, T) := by
    rw [stageState.eq_2, henum, hsmod]
  exact ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2) h⟩

private theorem sepOracle_defeats_mode (rem : Nat) (hrem : rem < 3) :
    ¬ InPA (evalMode (decide (rem = 0)) sepOracle)
      (PNP.CircuitClosureOracle.satBool (evalMode (decide (rem = 2)) sepOracle)) := by
  intro hPA
  rcases (inPA_iff_evalCode_eq _ _).mp hPA with ⟨e', c', k', hrun⟩
  let idx := CodedClockedFamily.index e' c' k'; let s := 3 * idx + rem
  have hsdiv : s / 3 = idx := by omega
  have hsmod : s % 3 = rem := by omega
  have henum : CodedClockedFamily.enumerate (s / 3) = (e', c', k') := by
    rw [hsdiv, CodedClockedFamily.enumerate_index]
  let prev := stageState s; let M := stageExp prev.2.1 prev.2.2 c' k'; let n := 2 ^ M
  let T := c' * (disjBound n + 1) ^ k' + 1
  let useAlg := decide (rem = 0); let shift := decide (rem = 2)
  let P := findDefeatingPair useAlg prev.1 n e' c' k'
  obtain ⟨h1, hM, hT⟩ := stageState_succ_eq s rem e' c' k' henum hsmod
  have hdef := findDefeatingPair_spec useAlg prev.1 n e' c' k'
    (by simpa [M, n] using stageExp_margin prev.2.1 prev.2.2 c' k')
  let x := OracleCircuit.encode (disjTestCircuit n); let T' := c' * (x.length + 1) ^ k'
  have hT'lt : T' < T := Nat.lt_succ_of_le (Nat.mul_le_mul_left c' (Nat.pow_le_pow_left
    (Nat.succ_le_succ (disjTestCircuit_size_bound n)) k'))
  have heval_eq : evalCode e' (evalMode useAlg sepOracle) x T' =
      evalCode e' (evalMode useAlg (mergeSlice prev.1 n P.1 P.2)) x T' := by
    rw [← h1]
    exact evalCode_congr_lt (evalMode_agree_lt fun w hw => sepOracle_agree_stage s w
      (by rw [hT]; exact lt_of_lt_of_le (lt_trans hw hT'lt) (le_max_right _ _)))
  have hsat_eq : PNP.CircuitClosureOracle.satBool (evalMode shift sepOracle) x =
      disjPred P.1 P.2 := by
    rw [← disjTestCircuit_sat_mergeSlice shift prev.1 n P.1 P.2, ← h1]
    refine Bool.eq_iff_iff.mpr ?_
    rw [PNP.CircuitClosureOracle.satBool_iff_sat, PNP.CircuitClosureOracle.satBool_iff_sat,
      disjTestCircuit_sat_iff_mode, disjTestCircuit_sat_iff_mode]
    have hlt (b : Bool) (z : List Bool) (hz : z.length = n) :
        (false :: b :: z).length <
          max (2 ^ (stageState (s + 1)).2.1 + 3) (stageState (s + 1)).2.2 := by
      rw [hM]; dsimp only [n, M, prev] at hz ⊢; simp only [List.length_cons, hz]
      exact lt_of_lt_of_le (by omega) (le_max_left _ _)
    constructor <;> rintro ⟨z, hz, hA, hB⟩ <;> refine ⟨z, hz, ?_, ?_⟩
    · rw [← sepOracle_agree_stage s (false :: false :: z) (hlt false z hz)]; exact hA
    · rw [← sepOracle_agree_stage s (false :: true :: z) (hlt true z hz)]; exact hB
    · rw [sepOracle_agree_stage s (false :: false :: z) (hlt false z hz)]; exact hA
    · rw [sepOracle_agree_stage s (false :: true :: z) (hlt true z hz)]; exact hB
  have hrun_x := hrun x
  rw [heval_eq, hsat_eq] at hrun_x
  simp only [defeatsMachine, bne_iff_ne, ne_eq] at hdef
  exact hdef hrun_x

/-- **Aaronson–Wigderson Separating Oracle (`algebrizing_separation_np_not_in_p_tilde`):**
Exhibits `sepOracle : List Bool → Bool` such that:
1. `NP^{sepOracle} ⊈ P^{\tilde{sepOracle}}` (`satBool sepOracle` is in `InNPA sepOracle` yet not in
   `InPA (algExtOracle sepOracle)`).
2. `NP^{\tilde{sepOracle}} ⊈ P^{sepOracle}` (`satBool (algExtOracle sepOracle)` is in
   `InNPA (algExtOracle sepOracle)` yet not in `InPA sepOracle`).
3. `NP^{sepOracle} ⊈ P^{sepOracle}` (recovering Baker–Gill–Solovay separation). -/
theorem algebrizing_separation_np_not_in_p_tilde :
    (InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
      ¬ InPA (algExtOracle sepOracle) (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
    (InNPA (algExtOracle sepOracle)
        (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
      ¬ InPA sepOracle (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle))) ∧
    ¬ InPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) :=
  ⟨⟨OracleCircuitVerifier.inNPA_satBool sepOracle,
      by simpa [evalMode] using sepOracle_defeats_mode 0 (by decide)⟩,
    ⟨OracleCircuitVerifier.inNPA_satBool (algExtOracle sepOracle),
      by simpa [evalMode] using sepOracle_defeats_mode 2 (by decide)⟩,
    by simpa [evalMode] using sepOracle_defeats_mode 1 (by decide)⟩

/-- **Aaronson–Wigderson Bidirectional Algebrization Barrier
(`algebrization_prevents_p_eq_np_and_p_neq_np`):**
Combines algebrizing collapse, algebrizing separation (`NP^B ⊈ P^{\tilde{B}}` and
`NP^{\tilde{B}} ⊈ P^B`), the exponential `DISJ_n` algebraic query lower bound, and the
degree-`n` polynomial walls for `AND_n` and `OR_n` to show that no algebrizing technique
can resolve `P = NP` or `P ≠ NP`. -/
theorem algebrization_prevents_p_eq_np_and_p_neq_np :
    ((∀ L : List Bool → Bool,
        InNPA (algExtOracle algFixOracle) L → InPA (algExtOracle algFixOracle) L) ∧
      InPA (algExtOracle bstarQBF) (qbfOracleSatBool bstarQBF)) ∧
    ((InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ InPA (algExtOracle sepOracle) (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
      (InNPA (algExtOracle sepOracle)
          (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
        ¬ InPA sepOracle (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)))) ∧
    (∀ {p n d : Nat}, 1 ≤ p → ∀ (T : AlgQueryTree (n + 1) p), T.depth ≤ d →
      (∀ X Y, T.eval (mleExt p (pairOracle X Y)) = disjPred X Y) → 2 ^ (2 ^ n) ≤ p ^ (2 * d)) ∧
    (∀ {p n : Nat}, 2 ≤ p → ∀ (P : PolyTower p n),
      ((∀ b, P.eval (boolVec p b) = boolToZMod p (andBool b)) ∨
       (∀ b, P.eval (boolVec p b) = boolToZMod p (orBool b))) → n ≤ P.totalDeg) :=
  ⟨⟨algebrizing_collapse_np_subseteq_p_tilde.1, algebrizing_collapse_pspace_qbf.1⟩,
    ⟨algebrizing_separation_np_not_in_p_tilde.1, algebrizing_separation_np_not_in_p_tilde.2.1⟩,
    fun hp T hdep heval => algebrizing_disj_query_lower_bound hp T hdep heval,
    fun hp P h => h.elim (andPoly_degree_ge hp P) (orPoly_degree_ge hp P)⟩

/-! ## Section 5: Unified Three Classical Barriers Synthesis -/

/-- **Unified Three Classical Barriers Theorem (`three_barriers_p_vs_np_synthesis`):**
Packages all three classical complexity-theoretic barriers in one unified statement:
1. **Baker–Gill–Solovay Relativization:** `bstar` collapses `NP^{bstar} ⊆ P^{bstar}`,
   `sepOracle` separates `NP^{sepOracle} ⊈ P^{sepOracle}`, and no uniform relativizing
   solver handles all collapsing oracles (`no_uniform_class_collapsing_solver_unconditional`).
2. **Razborov–Rudich Natural Proofs:** no constructive, large, `S`-useful property can
   exist against any secure `PRFEnsemble`, while `isFirstHardProp` and
   `compileTableauWord_non_extensional` evade largeness and truth-table extensionality.
3. **Aaronson–Wigderson Algebrization:** Sumcheck (`mleExt`) and Shamir's QBF
   arithmetization (`arithQBF_correct`) bypass relativization yet still algebrize, while
   algebrization simultaneously permits collapse (`NP^{\tilde{A}} ⊆ P^{\tilde{A}}`) and
   bi-directional algebraic separation (`NP^B ⊈ P^{\tilde{B}}`, `NP^{\tilde{B}} ⊈ P^B`). -/
theorem three_barriers_p_vs_np_synthesis :
    ((∀ L : List Bool → Bool, InNPA bstar L → InPA bstar L) ∧
      (InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ InPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
      (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
        (∀ L : List Bool → Bool, InNPA A L → InPA A L) →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ OracleCircuit.Sat A x))) ∧
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom → ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        UsefulAgainstBitSize (isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1)) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : List Bool) (m T : Nat) (w : List Bool), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : List Bool) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T))) ∧
    ((∀ {p : Nat}, IsPrimeModulus p → ∀ {n : Nat} (A : (Fin n → Bool) → Bool),
        (∀ r, sumcheckVerify p 1 (mleExt p A) ((boolSupportCount n A : Nat) : ZMod p)
          (honestSumcheckProver p (mleExt p A)) r = true) ∧
        (∀ claim P, claim ≠ ((boolSupportCount n A : Nat) : ZMod p) →
          ((allFieldPoints p n).filter fun r =>
            sumcheckVerify p 1 (mleExt p A) claim P r).length ≤ n * p ^ (n - 1))) ∧
      (∀ (p : Nat) (qs : List Bool) (f : FiniteSearch.Formula qs.length),
        arithQBFRound p qs (arithFormula p f).eval = boolToZMod p (evalQBF qs f)) ∧
      (∀ L : List Bool → Bool,
        InNPA (algExtOracle algFixOracle) L → InPA (algExtOracle algFixOracle) L) ∧
      (InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ InPA (algExtOracle sepOracle) (PNP.CircuitClosureOracle.satBool sepOracle))) := by
  refine ⟨⟨(PNP.OraclePhysicalTransducer.collapsingOracle_iff bstar).mp
      PNP.CircuitClosureCollapse.bstar_collapsing,
      ⟨algebrizing_separation_np_not_in_p_tilde.1.1, algebrizing_separation_np_not_in_p_tilde.2.2⟩,
      PNP.OraclePhysicalTransducer.no_uniform_class_collapsing_solver_unconditional⟩,
    ⟨fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
      fun S hS => ⟨(firstHardTable_useful_yet_anti_large S hS).1,
        (firstHardTable_useful_yet_anti_large S hS).2.1⟩,
      (fun ⟨p₁, p₂, hev, _, hne⟩ => ⟨p₁, p₂, hev, hne⟩) compileTableauWord_non_extensional⟩,
    ⟨fun {_} hp {_} A => sumcheck_oracle_mle_algebrizes hp A,
      fun p qs f => arithQBF_correct p qs f,
      algebrizing_collapse_np_subseteq_p_tilde.1,
      algebrizing_separation_np_not_in_p_tilde.1⟩⟩

/-- **Three Classical Barriers Plus `Peano`-Consistency Non-Extensional Counterexamples:**
Extends `three_barriers_p_vs_np_synthesis` under `[FFL.Entailment.Consistent Peano]` with
`OracleCounterexample.o05_same_oracle_counterexample`,
`OracleCounterexample.o08_extensional_equality_separation`, and
`NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat`. -/
theorem three_barriers_with_nonextensional_counterexample
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ L : List Bool → Bool, InNPA bstar L → InPA bstar L) ∧
      (InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ InPA (algExtOracle sepOracle) (PNP.CircuitClosureOracle.satBool sepOracle))) ∧
    InPA OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool OracleCounterexample.counterexampleOracle) ∧
    (∀ q : List Bool, OracleCounterexample.counterexampleOracle q = bstar q) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬ OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
      ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
        (PNP.ConstructiveKarpLipton.evalTable n (switchedHardTable n S)) n S) :=
  ⟨⟨three_barriers_p_vs_np_synthesis.1.1, algebrizing_separation_np_not_in_p_tilde.1⟩,
    OracleCounterexample.o05_same_oracle_counterexample.1,
    OracleCounterexample.o08_extensional_equality_separation.1,
    OracleCounterexample.o08_extensional_equality_separation.2.2.2.2.2.2.1,
    switchedHardTable_genuinely_hard_in_nat.2.2⟩

end PNP.AlgebrizationBarrier

