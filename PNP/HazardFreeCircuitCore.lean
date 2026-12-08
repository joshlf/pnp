/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedDepthFregeAndInterpolation
import PNP.GJS76PlanarAndDegreeGraphCore

/-!
# Hazard-Free Boolean DAG Circuits, Three-Valued Kleene Logic, & Formula Foundations

This module develops the semantic, complexity-theoretic, and formula-level foundations of
hazard-free Boolean circuits and formulas:

1. **Kleene Three-Valued Logic (`K3`) and Ternary Extensions (`hazardExt`):**
   - Defines `K3` (`zero`, `unk`, `one`), Boolean embedding `K3.ofBool`, subcube resolution
     (`ResolvesVec`), information ordering (`InfoLe`), and the ternary gate algebra (`K3.not`,
     `K3.and`, `K3.or`, `k3Consensus`, `maj3`, `mux1`), proving De Morgan laws, absorption,
     identities, and information-order monotonicity.
   - Defines the computable ternary hazard-free extension `hazardExt f` (`f^u : (Fin n → K3) → K3`)
     via `enumResolutions`, and proves `hazardExt_coarsest_sound`: `hazardExt f` is the unique
     coarsest information-monotone extension of `f`.
2. **Hazard-Free De Morgan and General DAG Circuits (`DeMorganCircuit`, `InterpCircuit`):**
   - Defines `DeMorganCircuit n` (binary `AND`/`OR` DAGs over literals `x_i, ¬x_i` and constants),
     its embedding `toInterpCircuit`, and three-valued evaluation `evalK3`.
   - Formalizes `HasHazardAt`, `IsHazardFreeFor`, `HasHazardFreeDeMorganSizeLe`, and
     `hazardFreeComplexity` (`L_u(f)`), proving `isHazardFree_iff_no_hazards`.
3. **Complexity of Hazard Detection (`FixedHazard` and `1-Hazard`):**
   - Formalizes prefix-free encodings of `(InterpCircuit n, x : Fin n → K3)` and `(InterpCircuit n)`,
     proving exact `NPVerifier` witnesses and polynomial-time `threeSATLang` many-one reductions
     for `noFixedHazardLang` (making `FixedHazard` `coNP`-complete, Komarath–Saurabh,
     *Inf. Process. Lett.* 2020, `doi:10.1016/j.ipl.2020.105980`) and `oneBitHazardLang`
     (making single-bit hazard detection `NP`-complete via an explicit $O(m^2)$-clause
     pairwise-resolution 1-bit hazard eliminator for 3-CNF formulas), plus `kBitHazardLang k`.
4. **Hazard-Free Formulas (`DeMorganFormula`), Extended Eichelberger, & `O(2^n / n)` DAG Upper Bound:**
   - Formalizes `DeMorganFormula n`, prime implicants and prime implicates, Classical Eichelberger
     (`dnf_hazardFree_iff_all_primeImplicants`), Jukna's (*SIAM J. Discrete Math.* 2021,
     `doi:10.1137/20M1355240`) Extended Eichelberger theorem
     (`formula_hazardFree_iff_prime_implicants_and_implicates`), and positive-literal formula
     substitution `F_+` (`toPositiveFormula`, `F_u(f) = F_+(f)` for monotone `f`).
   - Constructs a Lupanov–`MUX` hazard-free De Morgan DAG achieving `L_u(f) ≤ 64 * (2 ^ n / n)`
     for all `n ≥ 4` (`jukna_hazardFree_circuit_two_pow_div_n`) and `≤ 4 * 2 ^ n` for all `n`.

## References

- Christian Ikenmeyer, Balagopal Komarath, Christoph Lenzen, Vladimir Lysikov, Andrey Mokhov, and
  Karteek Sreenivasaiah, *STOC 2018* (`doi:10.1145/3188745.3188912`) and *J. ACM* 66(4), 2019
  (`doi:10.1145/3320123`).
- Stasys Jukna, *SIAM J. Discrete Math.* 35(2):868–882, 2021 (`doi:10.1137/20M1355240`).
- Balagopal Komarath and Nitin Saurabh, *Inf. Process. Lett.*, 2020
  (`doi:10.1016/j.ipl.2020.105980`).
-/

set_option autoImplicit false

namespace PNP.HazardFreeCircuitCore

open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation
  (InterpWire InterpGate InterpCircuit evalInterpGates evalInterpGates_append evalInterpGates_length
   evalInterpGates_getElem?_prefix evalInterpGates_singleton evalInterpGates_snoc_getD)
open PNP.Fortune79 (Word PolyBound langCompl encNat decNat encNat_length decNat_encNat_append
  encList decList decList_encList_append PolyManyOneRed)
open PNP.GJS76PlanarAndDegreeGraphCore (GJS2Lit evalGJS2Lit GJS3Clause evalGJS3Clause GJS3SAT
  IsSat3SAT dec3SAT threeSATLang NPVerifier decodeBoolAssign encodeBoolAssign
  decodeBoolAssign_encodeBoolAssign encodeBoolAssign_length)

/-! ## Section 1: Kleene Three-Valued Logic (`K3`) and Ternary Extensions -/

/-- Kleene three-valued logic `{0, u, 1}` representing definite Boolean values (`zero`, `one`)
and transitional uncertainty (`unk`). -/
inductive K3 where
  | zero
  | unk
  | one
  deriving DecidableEq, Repr

/-- Fintype instance for `K3` (`3` elements). -/
instance : Fintype K3 where
  elems := {.zero, .unk, .one}
  complete x := by cases x <;> simp

/-- Cardinality of `K3` equals `3`. -/
@[simp] theorem card_K3 : Fintype.card K3 = 3 := by decide

/-- Embed a Boolean truth value into `K3`. -/
def K3.ofBool : Bool → K3
  | false => .zero
  | true => .one

/-- `K3.ofBool` is injective. -/
theorem K3.ofBool_injective : Function.Injective K3.ofBool := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

/-- Check whether `x : K3` can resolve to Boolean value `b` (`unk` resolves to both). -/
def K3.resolves (x : K3) (b : Bool) : Bool :=
  match x with
  | .zero => !b
  | .unk => true
  | .one => b

/-- Every `x : K3` resolves to its own Boolean lift `K3.ofBool b`. -/
@[simp] theorem K3.resolves_ofBool (a b : Bool) : (K3.ofBool a).resolves b = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- Kleene strong negation on `K3`. -/
def K3.not : K3 → K3
  | .zero => .one
  | .unk => .unk
  | .one => .zero

/-- Kleene strong conjunction on `K3`. -/
def K3.and : K3 → K3 → K3
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .unk, .unk => .unk

/-- Kleene strong disjunction on `K3`. -/
def K3.or : K3 → K3 → K3
  | .one, _ => .one
  | _, .one => .one
  | .zero, y => y
  | x, .zero => x
  | .unk, .unk => .unk

/-- Information/resolution order on `K3`: `unk ≤ zero`, `unk ≤ one`, and `x ≤ x`. -/
def K3.InfoLe (x y : K3) : Prop :=
  x = .unk ∨ x = y

/-- Decidability of `K3.InfoLe`. -/
instance (x y : K3) : Decidable (K3.InfoLe x y) :=
  inferInstanceAs (Decidable (x = .unk ∨ x = y))

/-- Superposition / consensus meet on `K3` in the information ordering (`x ⊓ x = x`, else `.unk`). -/
def k3Consensus (x y : K3) : K3 :=
  match x, y with
  | .zero, .zero => .zero
  | .one, .one => .one
  | _, _ => .unk

/-- Ternary majority `MAJ_3` in `K3`: `(a ∧ b) ∨ (b ∧ c) ∨ (a ∧ c)`. -/
def k3Maj3 (a b c : K3) : K3 :=
  K3.or (K3.and a b) (K3.or (K3.and b c) (K3.and a c))

/-- Hazard-free 1-bit multiplexer in `K3`: `(d₀ ∧ (¬s ∨ d₁)) ∨ (s ∧ d₁)`. -/
def k3Mux1 (s d₀ d₁ : K3) : K3 :=
  K3.or (K3.and d₀ (K3.or (K3.not s) d₁)) (K3.and s d₁)

/-- `K3.not` is an involution. -/
@[simp] theorem K3.not_not (x : K3) : x.not.not = x := by cases x <;> rfl
/-- `K3.not` commutes with `K3.ofBool`. -/
@[simp] theorem K3.not_ofBool (b : Bool) : (K3.ofBool b).not = K3.ofBool (!b) := by cases b <;> rfl
/-- `K3.and` commutes with `K3.ofBool`. -/
@[simp] theorem K3.and_ofBool (a b : Bool) : K3.and (K3.ofBool a) (K3.ofBool b) = K3.ofBool (a && b) := by
  cases a <;> cases b <;> rfl
/-- `K3.or` commutes with `K3.ofBool`. -/
@[simp] theorem K3.or_ofBool (a b : Bool) : K3.or (K3.ofBool a) (K3.ofBool b) = K3.ofBool (a || b) := by
  cases a <;> cases b <;> rfl
/-- Commutativity of `K3.and`. -/
theorem K3.and_comm (x y : K3) : K3.and x y = K3.and y x := by cases x <;> cases y <;> rfl
/-- Associativity of `K3.and`. -/
theorem K3.and_assoc (x y z : K3) : K3.and (K3.and x y) z = K3.and x (K3.and y z) := by
  cases x <;> cases y <;> cases z <;> rfl
/-- Idempotence of `K3.and`. -/
@[simp] theorem K3.and_self (x : K3) : K3.and x x = x := by cases x <;> rfl
/-- Commutativity of `K3.or`. -/
theorem K3.or_comm (x y : K3) : K3.or x y = K3.or y x := by cases x <;> cases y <;> rfl
/-- Associativity of `K3.or`. -/
theorem K3.or_assoc (x y z : K3) : K3.or (K3.or x y) z = K3.or x (K3.or y z) := by
  cases x <;> cases y <;> cases z <;> rfl
/-- Idempotence of `K3.or`. -/
@[simp] theorem K3.or_self (x : K3) : K3.or x x = x := by cases x <;> rfl
/-- De Morgan law for `K3.not` over `K3.and`. -/
theorem K3.not_and (x y : K3) : (K3.and x y).not = K3.or x.not y.not := by cases x <;> cases y <;> rfl
/-- De Morgan law for `K3.not` over `K3.or`. -/
theorem K3.not_or (x y : K3) : (K3.or x y).not = K3.and x.not y.not := by cases x <;> cases y <;> rfl
/-- Kleene disjunction-conjunction absorption law: `K3.or (K3.and x y) y = y`. -/
@[simp] theorem K3.or_and_absorb (x y : K3) : K3.or (K3.and x y) y = y := by cases x <;> cases y <;> rfl
/-- Characterization of `K3.and x y = .one`. -/
@[simp] theorem K3.and_eq_one_iff (x y : K3) : K3.and x y = .one ↔ x = .one ∧ y = .one := by
  cases x <;> cases y <;> simp [K3.and]
/-- Characterization of `K3.and x y = .zero`. -/
@[simp] theorem K3.and_eq_zero_iff (x y : K3) : K3.and x y = .zero ↔ x = .zero ∨ y = .zero := by
  cases x <;> cases y <;> simp [K3.and]
/-- Characterization of `K3.or x y = .one`. -/
@[simp] theorem K3.or_eq_one_iff (x y : K3) : K3.or x y = .one ↔ x = .one ∨ y = .one := by
  cases x <;> cases y <;> simp [K3.or]
/-- Characterization of `K3.or x y = .zero`. -/
@[simp] theorem K3.or_eq_zero_iff (x y : K3) : K3.or x y = .zero ↔ x = .zero ∧ y = .zero := by
  cases x <;> cases y <;> simp [K3.or]

/-- `K3.InfoLe x y` holds iff every Boolean resolution of `y` is a resolution of `x`. -/
theorem K3.infoLe_iff_resolves (x y : K3) :
    K3.InfoLe x y ↔ ∀ b : Bool, y.resolves b = true → x.resolves b = true := by
  cases x <;> cases y <;> decide

/-- Reflexivity of `K3.InfoLe`. -/
@[simp] theorem K3.infoLe_refl (x : K3) : K3.InfoLe x x :=
  Or.inr rfl

/-- Transitivity of `K3.InfoLe`. -/
theorem K3.infoLe_trans {x y z : K3} (hxy : K3.InfoLe x y) (hyz : K3.InfoLe y z) :
    K3.InfoLe x z := by
  rcases hxy with rfl | rfl
  · exact Or.inl rfl
  · exact hyz

/-- Antisymmetry of `K3.InfoLe`. -/
theorem K3.infoLe_antisymm {x y : K3} (hxy : K3.InfoLe x y) (hyx : K3.InfoLe y x) : x = y := by
  cases x <;> cases y <;> simp_all [K3.InfoLe]

/-- `K3.not` preserves `K3.InfoLe`. -/
theorem K3.not_infoMono {x y : K3} (h : K3.InfoLe x y) : K3.InfoLe x.not y.not := by
  cases x <;> cases y <;> simp_all [K3.InfoLe, K3.not]

/-- `K3.and` preserves `K3.InfoLe`. -/
theorem K3.and_infoMono {x₁ x₂ y₁ y₂ : K3} (hx : K3.InfoLe x₁ x₂) (hy : K3.InfoLe y₁ y₂) :
    K3.InfoLe (K3.and x₁ y₁) (K3.and x₂ y₂) := by
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> simp_all [K3.InfoLe, K3.and]

/-- `K3.or` preserves `K3.InfoLe`. -/
theorem K3.or_infoMono {x₁ x₂ y₁ y₂ : K3} (hx : K3.InfoLe x₁ x₂) (hy : K3.InfoLe y₁ y₂) :
    K3.InfoLe (K3.or x₁ y₁) (K3.or x₂ y₂) := by
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> simp_all [K3.InfoLe, K3.or]

/-- `k3Mux1` satisfies exact ternary multiplexer semantics: selects `d₀` on `0`, `d₁` on `1`,
and `k3Consensus d₀ d₁` on `unk`. -/
theorem k3Mux1_eq_ite (s d₀ d₁ : K3) :
    k3Mux1 s d₀ d₁ = match s with
      | .zero => d₀
      | .one => d₁
      | .unk => k3Consensus d₀ d₁ := by
  cases s <;> cases d₀ <;> cases d₁ <;> rfl

/-- `k3Maj3 a b c` recovers Boolean `v` whenever at least two of `a, b, c` equal `K3.ofBool v`. -/
theorem k3Maj3_of_two_eq (v : Bool) {a b c : K3}
    (h : (a = .ofBool v ∧ b = .ofBool v) ∨ (b = .ofBool v ∧ c = .ofBool v) ∨
         (a = .ofBool v ∧ c = .ofBool v)) :
    k3Maj3 a b c = .ofBool v := by
  cases v <;> cases a <;> cases b <;> cases c <;> simp_all [k3Maj3, K3.ofBool, K3.and, K3.or]

/-- `k3Mux1 s d₀ d₁` coincides with `k3Maj3 d₀ d₁ ((s ∧ d₁) ∨ (¬s ∧ d₀))`. -/
theorem k3Mux1_eq_k3Maj3 (s d₀ d₁ : K3) :
    k3Mux1 s d₀ d₁ = k3Maj3 d₀ d₁ (K3.or (K3.and s d₁) (K3.and s.not d₀)) := by
  cases s <;> cases d₀ <;> cases d₁ <;> rfl

/-- A ternary vector `x : Fin n → K3` resolves to Boolean assignment `a : Assignment n` iff
every coordinate `i` satisfies `(x i).resolves (a i) = true`. -/
def ResolvesVec {n : Nat} (x : Fin n → K3) (a : Assignment n) : Prop :=
  ∀ i : Fin n, (x i).resolves (a i) = true

/-- Decidable check version of `ResolvesVec`. -/
def resolvesVecBool {n : Nat} (x : Fin n → K3) (a : Assignment n) : Bool :=
  (List.finRange n).all fun i => (x i).resolves (a i)

/-- Equivalence of `resolvesVecBool` and `ResolvesVec`. -/
theorem resolvesVecBool_eq_true_iff {n : Nat} (x : Fin n → K3) (a : Assignment n) :
    resolvesVecBool x a = true ↔ ResolvesVec x a := by
  simp [resolvesVecBool, ResolvesVec, List.all_eq_true, List.mem_finRange]

/-- Pointwise information ordering on ternary vectors `Fin n → K3`. -/
def InfoLeVec {n : Nat} (x y : Fin n → K3) : Prop :=
  ∀ i : Fin n, K3.InfoLe (x i) (y i)

/-- A Boolean assignment `a` lifted via `K3.ofBool` resolves only to `a`. -/
theorem resolvesVec_ofBool_iff {n : Nat} (a b : Assignment n) :
    ResolvesVec (fun i => K3.ofBool (a i)) b ↔ a = b := by
  constructor
  · intro h
    funext i
    have hi := h i
    rw [K3.resolves_ofBool, decide_eq_true_eq] at hi
    exact hi
  · rintro rfl i
    simp

/-- Any Boolean resolution of `y` is a Boolean resolution of `x` whenever `InfoLeVec x y`. -/
theorem resolvesVec_of_infoLeVec {n : Nat} {x y : Fin n → K3} (hxy : InfoLeVec x y)
    {a : Assignment n} (ha : ResolvesVec y a) : ResolvesVec x a := by
  intro i
  exact (K3.infoLe_iff_resolves (x i) (y i)).mp (hxy i) (a i) (ha i)

/-- Constructively enumerate all Boolean resolutions `a : Assignment n` of `x : Fin n → K3`
without `Classical.choice`. -/
def enumResolutions : {n : Nat} → (Fin n → K3) → List (Assignment n)
  | 0, _ => [fun i => Fin.elim0 i]
  | _ + 1, x =>
      let tail : Fin _ → K3 := fun j => x j.succ
      let prev := enumResolutions tail
      match x 0 with
      | .zero => prev.map (fun f => Fin.cases false f)
      | .one => prev.map (fun f => Fin.cases true f)
      | .unk => prev.map (fun f => Fin.cases false f) ++ prev.map (fun f => Fin.cases true f)

/-- `enumResolutions x` is always nonempty (`x` has at least one Boolean resolution). -/
theorem enumResolutions_nonempty : ∀ {n : Nat} (x : Fin n → K3), enumResolutions x ≠ []
  | 0, _ => by simp [enumResolutions]
  | n + 1, x => by
      have ih := enumResolutions_nonempty (fun j : Fin n => x j.succ)
      dsimp only [enumResolutions]
      cases x 0 <;> simp [ih]

/-- Exact completeness and soundness of `enumResolutions x`: `a ∈ enumResolutions x ↔ ResolvesVec x a`. -/
theorem mem_enumResolutions_iff :
    ∀ {n : Nat} (x : Fin n → K3) (a : Assignment n),
      a ∈ enumResolutions x ↔ ResolvesVec x a
  | 0, x, a => by
      simp only [enumResolutions, List.mem_singleton, ResolvesVec]
      constructor
      · rintro rfl i; exact Fin.elim0 i
      · intro _; funext i; exact Fin.elim0 i
  | n + 1, x, a => by
      let tail : Fin n → K3 := fun j => x j.succ; let aTail : Assignment n := fun j => a j.succ
      have ih := @mem_enumResolutions_iff n tail
      have hre : a = Fin.cases (a 0) aTail := funext fun i => Fin.cases rfl (fun _ => rfl) i
      dsimp only [enumResolutions]
      have hsub : ∀ (b0 : Bool) (hx : (x 0).resolves b0 = true) f,
          f ∈ enumResolutions tail → ResolvesVec x (Fin.cases b0 f) := fun b0 hx f hf =>
        Fin.cases (by simpa [K3.resolves] using hx) (fun j => by simp only [Fin.cases_succ]; exact (ih f).mp hf j)
      have hback : ResolvesVec x a → aTail ∈ enumResolutions tail := fun ha => (ih aTail).mpr (fun j => ha j.succ)
      cases hx0 : x 0 with
      | zero =>
          simp only [List.mem_map]; refine ⟨fun ⟨f, hf, hfeq⟩ => hfeq ▸ hsub false (by simp [hx0, K3.resolves]) f hf,
            fun ha => ⟨aTail, hback ha, ?_⟩⟩
          have ha0 : a 0 = false := by have h0 := ha 0; rw [hx0] at h0; simpa [K3.resolves] using h0
          exact (ha0 ▸ hre).symm
      | one =>
          simp only [List.mem_map]; refine ⟨fun ⟨f, hf, hfeq⟩ => hfeq ▸ hsub true (by simp [hx0, K3.resolves]) f hf,
            fun ha => ⟨aTail, hback ha, ?_⟩⟩
          have ha0 : a 0 = true := by have h0 := ha 0; rw [hx0] at h0; simpa [K3.resolves] using h0
          exact (ha0 ▸ hre).symm
      | unk =>
          simp only [List.mem_append, List.mem_map]; constructor
          · rintro (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
            · exact hsub false (by simp [hx0, K3.resolves]) f hf
            · exact hsub true (by simp [hx0, K3.resolves]) f hf
          · intro ha; cases ha0 : a 0
            · exact Or.inl ⟨aTail, hback ha, (ha0 ▸ hre).symm⟩
            · exact Or.inr ⟨aTail, hback ha, (ha0 ▸ hre).symm⟩

/-- Canonical hazard-free ternary extension `f^u : (Fin n → K3) → K3` of Boolean function `f`:
returns `.one` if `f` is `true` on every resolution of `x`, `.zero` if `false` on every
resolution, and `.unk` if `f` is non-constant on `Res(x)`. -/
def hazardExt {n : Nat} (f : Assignment n → Bool) (x : Fin n → K3) : K3 :=
  let res := enumResolutions x
  if res.all f then .one
  else if res.all (fun a => !f a) then .zero
  else .unk

/-- `hazardExt f x = .one` iff `f` evaluates to `true` on every resolution of `x`. -/
theorem hazardExt_eq_one_iff {n : Nat} (f : Assignment n → Bool) (x : Fin n → K3) :
    hazardExt f x = .one ↔ ∀ a : Assignment n, ResolvesVec x a → f a = true := by
  unfold hazardExt; dsimp only; split_ifs with h1 h2
  · exact iff_of_true rfl (fun a ha => List.all_eq_true.mp h1 a ((mem_enumResolutions_iff x a).mpr ha))
  · exact iff_of_false (by decide) fun hall =>
      h1 (List.all_eq_true.mpr fun a ha => hall a ((mem_enumResolutions_iff x a).mp ha))
  · exact iff_of_false (by decide) fun hall =>
      h1 (List.all_eq_true.mpr fun a ha => hall a ((mem_enumResolutions_iff x a).mp ha))

/-- `hazardExt f x = .zero` iff `f` evaluates to `false` on every resolution of `x`. -/
theorem hazardExt_eq_zero_iff {n : Nat} (f : Assignment n → Bool) (x : Fin n → K3) :
    hazardExt f x = .zero ↔ ∀ a : Assignment n, ResolvesVec x a → f a = false := by
  unfold hazardExt; dsimp only; have hne := enumResolutions_nonempty x; split_ifs with h1 h2
  · refine iff_of_false (by decide) fun hall => ?_
    cases hres : enumResolutions x with
    | nil => exact hne hres
    | cons a _ =>
        have ha1 := List.all_eq_true.mp h1 a (hres ▸ List.mem_cons_self)
        have ha0 := hall a ((mem_enumResolutions_iff x a).mp (hres ▸ List.mem_cons_self))
        rw [ha1] at ha0; cases ha0
  · exact iff_of_true rfl fun a ha => by
      simpa using List.all_eq_true.mp h2 a ((mem_enumResolutions_iff x a).mpr ha)
  · exact iff_of_false (by decide) fun hall =>
      h2 (List.all_eq_true.mpr fun a ha => by simp [hall a ((mem_enumResolutions_iff x a).mp ha)])

/-- `hazardExt f x = .unk` iff `x` admits resolutions on which `f` takes both `true` and `false`. -/
theorem hazardExt_eq_unk_iff {n : Nat} (f : Assignment n → Bool) (x : Fin n → K3) :
    hazardExt f x = .unk ↔
      (∃ a : Assignment n, ResolvesVec x a ∧ f a = true) ∧
      (∃ b : Assignment n, ResolvesVec x b ∧ f b = false) := by
  constructor
  · intro h
    have hn1 : ¬ (∀ a, ResolvesVec x a → f a = true) :=
      fun h1 => by rw [(hazardExt_eq_one_iff f x).mpr h1] at h; cases h
    have hn0 : ¬ (∀ b, ResolvesVec x b → f b = false) :=
      fun h0 => by rw [(hazardExt_eq_zero_iff f x).mpr h0] at h; cases h
    constructor <;> [by_contra hno; by_contra hno]
    · apply hn0; intro b hb; cases hfb : f b <;> [rfl; exact absurd ⟨b, hb, hfb⟩ hno]
    · apply hn1; intro a ha; cases hfa : f a <;> [exact absurd ⟨a, ha, hfa⟩ hno; rfl]
  · rintro ⟨⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩; cases h : hazardExt f x
    · have := (hazardExt_eq_zero_iff f x).mp h a ha; rw [this] at hfa; cases hfa
    · rfl
    · have := (hazardExt_eq_one_iff f x).mp h b hb; rw [this] at hfb; cases hfb

/-- `hazardExt f` agrees with `K3.ofBool ∘ f` on all purely Boolean inputs. -/
theorem hazardExt_ofBool {n : Nat} (f : Assignment n → Bool) (a : Assignment n) :
    hazardExt f (fun i => K3.ofBool (a i)) = K3.ofBool (f a) := by
  cases hfa : f a
  · exact (hazardExt_eq_zero_iff f _).mpr fun b hb => (resolvesVec_ofBool_iff a b).mp hb ▸ hfa
  · exact (hazardExt_eq_one_iff f _).mpr fun b hb => (resolvesVec_ofBool_iff a b).mp hb ▸ hfa

/-- `hazardExt f` is monotone in the Kleene information ordering `InfoLeVec`. -/
theorem hazardExt_infoMono {n : Nat} (f : Assignment n → Bool) {x y : Fin n → K3}
    (hxy : InfoLeVec x y) : K3.InfoLe (hazardExt f x) (hazardExt f y) := by
  cases hx : hazardExt f x with
  | unk => exact Or.inl rfl
  | one => exact Or.inr ((hazardExt_eq_one_iff f y).mpr fun a ha =>
      (hazardExt_eq_one_iff f x).mp hx a (resolvesVec_of_infoLeVec hxy ha)).symm
  | zero => exact Or.inr ((hazardExt_eq_zero_iff f y).mpr fun a ha =>
      (hazardExt_eq_zero_iff f x).mp hx a (resolvesVec_of_infoLeVec hxy ha)).symm

/-- `hazardExt f` is the unique coarsest information-monotone extension of `f` to `Fin n → K3`:
every `g` extending `f` on Boolean inputs and monotone under `InfoLeVec` satisfies
`K3.InfoLe (g x) (hazardExt f x)`. -/
theorem hazardExt_coarsest_sound {n : Nat} (f : Assignment n → Bool)
    (g : (Fin n → K3) → K3)
    (hbool : ∀ a : Assignment n, g (fun i => K3.ofBool (a i)) = K3.ofBool (f a))
    (hmono : ∀ x y : Fin n → K3, InfoLeVec x y → K3.InfoLe (g x) (g y))
    (x : Fin n → K3) : K3.InfoLe (g x) (hazardExt f x) := by
  have hres : ∀ a : Assignment n, ResolvesVec x a → K3.InfoLe (g x) (K3.ofBool (f a)) := fun a ha => by
    have hle : InfoLeVec x (fun i => K3.ofBool (a i)) := fun i => (K3.infoLe_iff_resolves _ _).mpr fun b hb => by
      rw [K3.resolves_ofBool, decide_eq_true_eq] at hb; subst hb; exact ha i
    simpa [hbool a] using hmono x _ hle
  cases hgx : g x with
  | unk => exact Or.inl rfl
  | one =>
      refine Or.inr ((hazardExt_eq_one_iff f x).mpr fun a ha => ?_).symm
      have h1 := hres a ha; rw [hgx] at h1
      rcases h1 with h | h <;> [cases h; (cases hfa : f a <;> [rw [hfa] at h; rfl]; cases h)]
  | zero =>
      refine Or.inr ((hazardExt_eq_zero_iff f x).mpr fun a ha => ?_).symm
      have h0 := hres a ha; rw [hgx] at h0
      rcases h0 with h | h <;> [cases h; (cases hfa : f a <;> [rfl; rw [hfa] at h]; cases h)]

/-- `hazardExt` commutes with Boolean negation (`!f`). -/
theorem hazardExt_not {n : Nat} (f : Assignment n → Bool) (x : Fin n → K3) :
    hazardExt (fun a => !f a) x = (hazardExt f x).not := by
  cases hx : hazardExt f x with
  | one =>
      have h1 := (hazardExt_eq_one_iff f x).mp hx
      exact (hazardExt_eq_zero_iff (fun a => !f a) x).mpr fun a ha => by simp [h1 a ha]
  | zero =>
      have h0 := (hazardExt_eq_zero_iff f x).mp hx
      exact (hazardExt_eq_one_iff (fun a => !f a) x).mpr fun a ha => by simp [h0 a ha]
  | unk =>
      obtain ⟨⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩ := (hazardExt_eq_unk_iff f x).mp hx
      exact (hazardExt_eq_unk_iff (fun a => !f a) x).mpr
        ⟨⟨b, hb, by simp [hfb]⟩, ⟨a, ha, by simp [hfa]⟩⟩

/-! ## Section 2: De Morgan & General Boolean DAG Circuits in `K3` -/

/-- Wire reference in a De Morgan Boolean DAG circuit (constants, signed input literals, or
earlier gate indices). -/
inductive DeMorganWire (n : Nat) where
  | const (b : Bool)
  | lit (v : Fin n) (sign : Bool)
  | gate (idx : Nat)
  deriving DecidableEq, Repr

/-- Binary De Morgan gate (`and`, `or`) over `DeMorganWire n`. -/
inductive DeMorganGate (n : Nat) where
  | and (l r : DeMorganWire n)
  | or (l r : DeMorganWire n)
  deriving DecidableEq, Repr

/-- De Morgan Boolean DAG circuit over `n` inputs (`AND`/`OR` gates over literals `x_i, ¬x_i`). -/
structure DeMorganCircuit (n : Nat) where
  -- Gate list in topological order.
  gates : List (DeMorganGate n)
  -- Output wire reference.
  output : DeMorganWire n
  deriving DecidableEq, Repr

/-- Gate count (`C.gates.length`) of a `DeMorganCircuit`. -/
def DeMorganCircuit.size {n : Nat} (C : DeMorganCircuit n) : Nat :=
  C.gates.length

/-- Boolean evaluation of a `DeMorganWire`. -/
def DeMorganWire.eval {n : Nat} (z : Assignment n) (vals : List Bool) : DeMorganWire n → Bool
  | .const b => b
  | .lit v sign => z v == sign
  | .gate idx => vals.getD idx false

/-- Boolean evaluation of a `DeMorganGate`. -/
def DeMorganGate.eval {n : Nat} (z : Assignment n) (vals : List Bool) : DeMorganGate n → Bool
  | .and l r => l.eval z vals && r.eval z vals
  | .or l r => l.eval z vals || r.eval z vals

/-- Sequential Boolean evaluation of a `DeMorganGate` list. -/
def evalDeMorganGates {n : Nat} (z : Assignment n) (gs : List (DeMorganGate n))
    (acc : List Bool) : List Bool :=
  gs.foldl (fun vals g => vals ++ [g.eval z vals]) acc

/-- Boolean evaluation of a `DeMorganCircuit`. -/
def DeMorganCircuit.eval {n : Nat} (C : DeMorganCircuit n) (z : Assignment n) : Bool :=
  C.output.eval z (evalDeMorganGates z C.gates [])

/-- Check that a `DeMorganWire` references only gate indices `< bound`. -/
def DeMorganWire.valid {n : Nat} (bound : Nat) : DeMorganWire n → Bool
  | .const _ => true
  | .lit _ _ => true
  | .gate idx => decide (idx < bound)

/-- Check that both inputs of a `DeMorganGate` reference only gate indices `< bound`. -/
def DeMorganGate.valid {n : Nat} (bound : Nat) : DeMorganGate n → Bool
  | .and l r => l.valid bound && r.valid bound
  | .or l r => l.valid bound && r.valid bound

/-- Acyclicity well-formedness for `DeMorganCircuit`. -/
def DeMorganCircuit.WellFormed {n : Nat} (C : DeMorganCircuit n) : Prop :=
  C.output.valid C.gates.length = true ∧
  ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i].valid i = true

/-- Monotonicity of `DeMorganWire.valid` in the gate-index bound. -/
theorem DeMorganWire.valid_mono {n : Nat} {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    ∀ {w : DeMorganWire n}, w.valid b₁ = true → w.valid b₂ = true
  | .const _, h => h
  | .lit _ _, h => h
  | .gate _, h => decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) hle)

/-- `evalDeMorganGates` distributes over list append. -/
theorem evalDeMorganGates_append {n : Nat} (z : Assignment n) (gs₁ gs₂ : List (DeMorganGate n))
    (acc : List Bool) :
    evalDeMorganGates z (gs₁ ++ gs₂) acc = evalDeMorganGates z gs₂ (evalDeMorganGates z gs₁ acc) :=
  List.foldl_append

private theorem foldl_snoc_length {α β : Type} (step : List β → α → β) :
    ∀ (gs : List α) (acc : List β), (gs.foldl (fun vals g => vals ++ [step vals g]) acc).length =
      acc.length + gs.length
  | [], acc => (Nat.add_zero _).symm
  | g :: gs, acc => by
      simp only [List.foldl_cons]
      rw [foldl_snoc_length step gs _, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem foldl_snoc_getElem?_prefix {α β : Type} (step : List β → α → β) :
    ∀ (gs : List α) (acc : List β) (i : Nat), i < acc.length →
      let res := gs.foldl (fun vals g => vals ++ [step vals g]) acc
      res[i]? = acc[i]?
  | [], _, _, _ => rfl
  | g :: gs, acc, i, hi => by
      have hi' : i < (acc ++ [step acc g]).length := by rw [List.length_append, List.length_singleton]; omega
      simp only [List.foldl_cons]
      rw [foldl_snoc_getElem?_prefix step gs _ i hi', List.getElem?_append_left hi]

/-- Length of `evalDeMorganGates z gs acc` equals `acc.length + gs.length`. -/
theorem evalDeMorganGates_length {n : Nat} (z : Assignment n) (gs : List (DeMorganGate n))
    (acc : List Bool) :
    (evalDeMorganGates z gs acc).length = acc.length + gs.length := by
  unfold evalDeMorganGates; exact foldl_snoc_length (fun vals g => g.eval z vals) gs acc

/-- Prefix stability of `evalDeMorganGates`. -/
theorem evalDeMorganGates_getElem?_prefix {n : Nat} (z : Assignment n)
    (gs : List (DeMorganGate n)) (acc : List Bool) (i : Nat) (hi : i < acc.length) :
    let res := evalDeMorganGates z gs acc
    res[i]? = acc[i]? := by
  unfold evalDeMorganGates; exact foldl_snoc_getElem?_prefix (fun vals g => g.eval z vals) gs acc i hi

/-- Any valid `DeMorganWire` evaluates identically after appending gates. -/
theorem DeMorganWire.eval_append {n : Nat} (z : Assignment n)
    (gs₁ gs₂ : List (DeMorganGate n)) {w : DeMorganWire n} (hw : w.valid gs₁.length = true) :
    w.eval z (evalDeMorganGates z (gs₁ ++ gs₂) []) = w.eval z (evalDeMorganGates z gs₁ []) := by
  rw [evalDeMorganGates_append]
  rcases w with _ | ⟨_, _⟩ | idx
  · rfl
  · rfl
  · have hidx : idx < (evalDeMorganGates z gs₁ []).length := by
      rw [evalDeMorganGates_length, List.length_nil, Nat.zero_add]
      exact of_decide_eq_true hw
    simp only [DeMorganWire.eval, List.getD_eq_getElem?_getD]
    rw [evalDeMorganGates_getElem?_prefix z gs₂ _ idx hidx]

/-- Three-valued Kleene evaluation of a `DeMorganWire`. -/
def DeMorganWire.evalK3 {n : Nat} (x : Fin n → K3) (vals : List K3) : DeMorganWire n → K3
  | .const b => K3.ofBool b
  | .lit v sign => if sign then x v else (x v).not
  | .gate idx => vals.getD idx .zero

/-- Three-valued Kleene evaluation of a `DeMorganGate`. -/
def DeMorganGate.evalK3 {n : Nat} (x : Fin n → K3) (vals : List K3) : DeMorganGate n → K3
  | .and l r => K3.and (l.evalK3 x vals) (r.evalK3 x vals)
  | .or l r => K3.or (l.evalK3 x vals) (r.evalK3 x vals)

/-- Sequential three-valued evaluation of a `DeMorganGate` list. -/
def evalDeMorganGatesK3 {n : Nat} (x : Fin n → K3) (gs : List (DeMorganGate n))
    (acc : List K3) : List K3 :=
  gs.foldl (fun vals g => vals ++ [g.evalK3 x vals]) acc

/-- Three-valued Kleene evaluation of a `DeMorganCircuit`. -/
def DeMorganCircuit.evalK3 {n : Nat} (C : DeMorganCircuit n) (x : Fin n → K3) : K3 :=
  C.output.evalK3 x (evalDeMorganGatesK3 x C.gates [])

/-- `evalDeMorganGatesK3` distributes over list append. -/
theorem evalDeMorganGatesK3_append {n : Nat} (x : Fin n → K3)
    (gs₁ gs₂ : List (DeMorganGate n)) (acc : List K3) :
    evalDeMorganGatesK3 x (gs₁ ++ gs₂) acc =
      evalDeMorganGatesK3 x gs₂ (evalDeMorganGatesK3 x gs₁ acc) :=
  List.foldl_append

/-- Length of `evalDeMorganGatesK3 x gs acc` equals `acc.length + gs.length`. -/
theorem evalDeMorganGatesK3_length {n : Nat} (x : Fin n → K3)
    (gs : List (DeMorganGate n)) (acc : List K3) :
    (evalDeMorganGatesK3 x gs acc).length = acc.length + gs.length := by
  unfold evalDeMorganGatesK3; exact foldl_snoc_length (fun vals g => g.evalK3 x vals) gs acc

/-- Prefix stability of `evalDeMorganGatesK3`. -/
theorem evalDeMorganGatesK3_getElem?_prefix {n : Nat} (x : Fin n → K3)
    (gs : List (DeMorganGate n)) (acc : List K3) (i : Nat) (hi : i < acc.length) :
    let res := evalDeMorganGatesK3 x gs acc
    res[i]? = acc[i]? := by
  unfold evalDeMorganGatesK3; exact foldl_snoc_getElem?_prefix (fun vals g => g.evalK3 x vals) gs acc i hi

/-- Prefix stability for `DeMorganWire.evalK3`. -/
theorem DeMorganWire.evalK3_append {n : Nat} (x : Fin n → K3)
    (gs₁ gs₂ : List (DeMorganGate n)) {w : DeMorganWire n} (hw : w.valid gs₁.length = true) :
    w.evalK3 x (evalDeMorganGatesK3 x (gs₁ ++ gs₂) []) =
      w.evalK3 x (evalDeMorganGatesK3 x gs₁ []) := by
  rw [evalDeMorganGatesK3_append]
  rcases w with _ | ⟨_, _⟩ | idx
  · rfl
  · rfl
  · have hidx : idx < (evalDeMorganGatesK3 x gs₁ []).length := by
      rw [evalDeMorganGatesK3_length, List.length_nil, Nat.zero_add]
      exact of_decide_eq_true hw
    simp only [DeMorganWire.evalK3, List.getD_eq_getElem?_getD]
    rw [evalDeMorganGatesK3_getElem?_prefix x gs₂ _ idx hidx]

/-- Reading index `gs.length` after evaluating `gs ++ [g]` in `K3` yields `g.evalK3`. -/
theorem evalDeMorganGatesK3_snoc_getD {n : Nat} (x : Fin n → K3)
    (gs : List (DeMorganGate n)) (g : DeMorganGate n) :
    (evalDeMorganGatesK3 x (gs ++ [g]) []).getD gs.length .zero =
      g.evalK3 x (evalDeMorganGatesK3 x gs []) := by
  rw [evalDeMorganGatesK3_append]
  change (evalDeMorganGatesK3 x gs [] ++ [g.evalK3 x (evalDeMorganGatesK3 x gs [])]).getD
    gs.length .zero = _
  have hlen : (evalDeMorganGatesK3 x gs []).length = gs.length := by
    rw [evalDeMorganGatesK3_length, List.length_nil, Nat.zero_add]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hlen),
    hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Embed a `DeMorganWire` into `InterpWire`. -/
def DeMorganWire.toInterp {n : Nat} : DeMorganWire n → InterpWire n
  | .const b => .const b
  | .lit v sign => .lit v sign
  | .gate idx => .gate idx

/-- Embed a `DeMorganGate` into `InterpGate`. -/
def DeMorganGate.toInterp {n : Nat} : DeMorganGate n → InterpGate n
  | .and l r => .and l.toInterp r.toInterp
  | .or l r => .or l.toInterp r.toInterp

/-- Embed a `DeMorganCircuit` into a general `InterpCircuit` preserving size and semantics. -/
def DeMorganCircuit.toInterpCircuit {n : Nat} (C : DeMorganCircuit n) : InterpCircuit n where
  gates := C.gates.map DeMorganGate.toInterp
  output := C.output.toInterp

/-- Three-valued Kleene evaluation of an `InterpWire`. -/
def interpWireEvalK3 {n : Nat} (x : Fin n → K3) (vals : List K3) : InterpWire n → K3
  | .const b => K3.ofBool b
  | .lit v sign => if sign then x v else (x v).not
  | .gate idx => vals.getD idx .zero

/-- Three-valued Kleene evaluation of an `InterpGate`. -/
def interpGateEvalK3 {n : Nat} (x : Fin n → K3) (vals : List K3) : InterpGate n → K3
  | .not w => (interpWireEvalK3 x vals w).not
  | .and l r => K3.and (interpWireEvalK3 x vals l) (interpWireEvalK3 x vals r)
  | .or l r => K3.or (interpWireEvalK3 x vals l) (interpWireEvalK3 x vals r)

/-- Sequential three-valued Kleene evaluation of an `InterpGate` list. -/
def evalInterpGatesK3 {n : Nat} (x : Fin n → K3) (gs : List (InterpGate n))
    (acc : List K3) : List K3 :=
  gs.foldl (fun vals g => vals ++ [interpGateEvalK3 x vals g]) acc

/-- Three-valued Kleene evaluation of a general `InterpCircuit`. -/
def interpCircuitEvalK3 {n : Nat} (C : InterpCircuit n) (x : Fin n → K3) : K3 :=
  interpWireEvalK3 x (evalInterpGatesK3 x C.gates []) C.output

/-- `evalInterpGatesK3` distributes over list append. -/
theorem evalInterpGatesK3_append {n : Nat} (x : Fin n → K3) (gs₁ gs₂ : List (InterpGate n))
    (acc : List K3) :
    evalInterpGatesK3 x (gs₁ ++ gs₂) acc = evalInterpGatesK3 x gs₂ (evalInterpGatesK3 x gs₁ acc) :=
  List.foldl_append

/-- Length of `evalInterpGatesK3 x gs acc` equals `acc.length + gs.length`. -/
theorem evalInterpGatesK3_length {n : Nat} (x : Fin n → K3) (gs : List (InterpGate n))
    (acc : List K3) :
    (evalInterpGatesK3 x gs acc).length = acc.length + gs.length :=
  foldl_snoc_length (fun vals g => interpGateEvalK3 x vals g) gs acc

/-- Prefix stability of `evalInterpGatesK3`. -/
theorem evalInterpGatesK3_getElem?_prefix {n : Nat} (x : Fin n → K3)
    (gs : List (InterpGate n)) (acc : List K3) (i : Nat) (hi : i < acc.length) :
    let res := evalInterpGatesK3 x gs acc
    res[i]? = acc[i]? :=
  foldl_snoc_getElem?_prefix (fun vals g => interpGateEvalK3 x vals g) gs acc i hi

/-- Prefix stability of `interpWireEvalK3`. -/
theorem interpWireEvalK3_append {n : Nat} (x : Fin n → K3)
    (gs₁ gs₂ : List (InterpGate n)) {w : InterpWire n} (hw : w.valid gs₁.length = true) :
    interpWireEvalK3 x (evalInterpGatesK3 x (gs₁ ++ gs₂) []) w =
      interpWireEvalK3 x (evalInterpGatesK3 x gs₁ []) w := by
  rw [evalInterpGatesK3_append]
  rcases w with _ | ⟨_, _⟩ | idx
  · rfl
  · rfl
  · have hidx : idx < (evalInterpGatesK3 x gs₁ []).length := by
      rw [evalInterpGatesK3_length, List.length_nil, Nat.zero_add]
      exact of_decide_eq_true hw
    simp only [interpWireEvalK3, List.getD_eq_getElem?_getD]
    rw [evalInterpGatesK3_getElem?_prefix x gs₂ _ idx hidx]

/-- Reading index `gs.length` after evaluating `gs ++ [g]` in `K3` yields `interpGateEvalK3`. -/
theorem evalInterpGatesK3_snoc_getD {n : Nat} (x : Fin n → K3)
    (gs : List (InterpGate n)) (g : InterpGate n) :
    (evalInterpGatesK3 x (gs ++ [g]) []).getD gs.length .zero =
      interpGateEvalK3 x (evalInterpGatesK3 x gs []) g := by
  rw [evalInterpGatesK3_append]
  change (evalInterpGatesK3 x gs [] ++ [interpGateEvalK3 x (evalInterpGatesK3 x gs []) g]).getD
    gs.length .zero = _
  have hlen : (evalInterpGatesK3 x gs []).length = gs.length := by
    rw [evalInterpGatesK3_length, List.length_nil, Nat.zero_add]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hlen),
    hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem deMorganWire_toInterp_valid {n b : Nat} {w : DeMorganWire n} :
    w.valid b = w.toInterp.valid b := by
  cases w <;> rfl

private theorem deMorganGate_toInterp_valid {n b : Nat} {g : DeMorganGate n} :
    g.valid b = g.toInterp.valid b := by
  cases g <;> simp [DeMorganGate.valid, DeMorganGate.toInterp, InterpGate.valid,
    deMorganWire_toInterp_valid]

private theorem deMorganWire_toInterp_eval {n : Nat} (z : Assignment n) (vals : List Bool)
    (w : DeMorganWire n) : w.toInterp.eval z vals = w.eval z vals := by
  cases w <;> rfl

private theorem deMorganWire_toInterp_evalK3 {n : Nat} (x : Fin n → K3) (vals : List K3)
    (w : DeMorganWire n) : interpWireEvalK3 x vals w.toInterp = w.evalK3 x vals := by
  cases w <;> rfl

/-- Exact specification of `DeMorganCircuit.toInterpCircuit`: preserves well-formedness, size,
Boolean evaluation, and three-valued Kleene evaluation. -/
theorem deMorganCircuit_toInterpCircuit_spec {n : Nat} (C : DeMorganCircuit n) :
    (C.WellFormed ↔ C.toInterpCircuit.WellFormed) ∧
    C.toInterpCircuit.size = C.size ∧
    (∀ z : Assignment n, C.toInterpCircuit.eval z = C.eval z) ∧
    (∀ x : Fin n → K3, interpCircuitEvalK3 C.toInterpCircuit x = C.evalK3 x) := by
  have hevB : ∀ (gs : List (DeMorganGate n)) (z : Assignment n) (acc : List Bool),
      evalInterpGates z (gs.map DeMorganGate.toInterp) acc = evalDeMorganGates z gs acc := by
    intro gs z
    induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
        intro acc
        simp only [List.map_cons, evalInterpGates, evalDeMorganGates, List.foldl_cons]
        have hg : g.toInterp.eval z acc = g.eval z acc := by
          cases g <;> simp [DeMorganGate.toInterp, InterpGate.eval, DeMorganGate.eval,
            deMorganWire_toInterp_eval]
        rw [hg]; exact ih _
  have hevK : ∀ (gs : List (DeMorganGate n)) (x : Fin n → K3) (acc : List K3),
      evalInterpGatesK3 x (gs.map DeMorganGate.toInterp) acc = evalDeMorganGatesK3 x gs acc := by
    intro gs x
    induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
        intro acc
        simp only [List.map_cons, evalInterpGatesK3, evalDeMorganGatesK3, List.foldl_cons]
        have hg : interpGateEvalK3 x acc g.toInterp = g.evalK3 x acc := by
          cases g <;> simp [DeMorganGate.toInterp, interpGateEvalK3, DeMorganGate.evalK3,
            deMorganWire_toInterp_evalK3]
        rw [hg]; exact ih _
  refine ⟨?_, by simp [DeMorganCircuit.toInterpCircuit, InterpCircuit.size, DeMorganCircuit.size],
    fun z => ?_, fun x => ?_⟩
  · simp only [DeMorganCircuit.WellFormed, InterpCircuit.WellFormed, DeMorganCircuit.toInterpCircuit,
      List.length_map, List.getElem_map, ← deMorganWire_toInterp_valid,
      ← deMorganGate_toInterp_valid]
  · simp only [InterpCircuit.eval, DeMorganCircuit.eval, DeMorganCircuit.toInterpCircuit,
      hevB, deMorganWire_toInterp_eval]
  · simp only [interpCircuitEvalK3, DeMorganCircuit.evalK3, DeMorganCircuit.toInterpCircuit,
      hevK, deMorganWire_toInterp_evalK3]

/-- On Boolean lifts `K3.ofBool ∘ a`, `interpCircuitEvalK3` agrees with `K3.ofBool ∘ eval`. -/
theorem interpCircuitEvalK3_ofBool {n : Nat} (C : InterpCircuit n) (a : Assignment n) :
    interpCircuitEvalK3 C (fun i => K3.ofBool (a i)) = K3.ofBool (C.eval a) := by
  have hwire : ∀ (w : InterpWire n) (vB : List Bool) (vK : List K3), vK = vB.map K3.ofBool →
      interpWireEvalK3 (fun i => K3.ofBool (a i)) vK w = K3.ofBool (w.eval a vB) := by
    intro w vB vK hv; subst hv; rcases w with b | ⟨v, s⟩ | idx
    · rfl
    · dsimp only [interpWireEvalK3, InterpWire.eval]; cases s <;> cases a v <;> rfl
    · simp only [interpWireEvalK3, InterpWire.eval, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases vB[idx]? <;> rfl
  have hgates : ∀ (gs : List (InterpGate n)) (acc : List Bool),
      evalInterpGatesK3 (fun i => K3.ofBool (a i)) gs (acc.map K3.ofBool) =
        (evalInterpGates a gs acc).map K3.ofBool := fun gs => by
    induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
        intro acc; simp only [evalInterpGatesK3, evalInterpGates, List.foldl_cons]
        have hg : interpGateEvalK3 (fun i => K3.ofBool (a i)) (acc.map K3.ofBool) g = K3.ofBool (g.eval a acc) := by
          cases g <;> simp [interpGateEvalK3, InterpGate.eval, hwire _ acc _ rfl]
        rw [hg, show acc.map K3.ofBool ++ [K3.ofBool (g.eval a acc)] = (acc ++ [g.eval a acc]).map K3.ofBool by simp]
        exact ih _
  exact hwire C.output _ _ (hgates C.gates [])

/-- `interpCircuitEvalK3` is monotone with respect to Kleene information order `InfoLeVec`. -/
theorem interpCircuitEvalK3_infoMono {n : Nat} (C : InterpCircuit n) {x y : Fin n → K3}
    (hxy : InfoLeVec x y) : K3.InfoLe (interpCircuitEvalK3 C x) (interpCircuitEvalK3 C y) := by
  have hwire : ∀ (w : InterpWire n) (vx vy : List K3), vx.length = vy.length →
      (∀ i, K3.InfoLe (vx.getD i .zero) (vy.getD i .zero)) →
      K3.InfoLe (interpWireEvalK3 x vx w) (interpWireEvalK3 y vy w) := fun w vx vy _ hv => by
    rcases w with _ | ⟨v, s⟩ | idx
    · exact K3.infoLe_refl _
    · cases s <;> [exact K3.not_infoMono (hxy v); exact hxy v]
    · exact hv idx
  have hgates : ∀ (gs : List (InterpGate n)) (ax ay : List K3), ax.length = ay.length →
      (∀ i, K3.InfoLe (ax.getD i .zero) (ay.getD i .zero)) →
      (evalInterpGatesK3 x gs ax).length = (evalInterpGatesK3 y gs ay).length ∧
      ∀ i, K3.InfoLe ((evalInterpGatesK3 x gs ax).getD i .zero)
        ((evalInterpGatesK3 y gs ay).getD i .zero) := fun gs => by
    induction gs with
    | nil => intro ax ay hlen hle; exact ⟨hlen, hle⟩
    | cons g gs ih =>
        intro ax ay hlen hle; simp only [evalInterpGatesK3, List.foldl_cons]
        have hg : K3.InfoLe (interpGateEvalK3 x ax g) (interpGateEvalK3 y ay g) := by
          cases g
          · exact K3.not_infoMono (hwire _ ax ay hlen hle)
          · exact K3.and_infoMono (hwire _ ax ay hlen hle) (hwire _ ax ay hlen hle)
          · exact K3.or_infoMono (hwire _ ax ay hlen hle) (hwire _ ax ay hlen hle)
        refine ih _ _ (by simp [hlen]) fun i => ?_
        simp only [List.getD_eq_getElem?_getD]
        by_cases hi : i < ax.length
        · have hi' : i < ay.length := hlen ▸ hi
          rw [List.getElem?_append_left hi, List.getElem?_append_left hi']
          simpa [List.getD_eq_getElem?_getD] using hle i
        · by_cases heq : i = ax.length
          · subst heq; rw [List.getElem?_append_right (Nat.le_refl _), hlen,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; simpa [hlen] using hg
          · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
            exact K3.infoLe_refl .zero
  have hg := hgates C.gates [] [] rfl fun _ => K3.infoLe_refl .zero
  exact hwire C.output _ _ hg.1 hg.2

/-- Soundness of `interpCircuitEvalK3`: on any circuit `C`, `K3.InfoLe (interpCircuitEvalK3 C x)
(hazardExt C.eval x)`. -/
theorem interpCircuitEvalK3_sound {n : Nat} (C : InterpCircuit n) (x : Fin n → K3) :
    K3.InfoLe (interpCircuitEvalK3 C x) (hazardExt C.eval x) :=
  hazardExt_coarsest_sound C.eval (interpCircuitEvalK3 C) (interpCircuitEvalK3_ofBool C)
    (fun _ _ h => interpCircuitEvalK3_infoMono C h) x

/-- `C : InterpCircuit n` has a hazard on ternary input `x` iff `hazardExt C.eval x ≠ .unk`
yet `interpCircuitEvalK3 C x = .unk`. -/
def HasHazardAt {n : Nat} (C : InterpCircuit n) (x : Fin n → K3) : Prop :=
  hazardExt C.eval x ≠ .unk ∧ interpCircuitEvalK3 C x = .unk

/-- Equivalent characterization of `HasHazardAt`: `interpCircuitEvalK3 C x = .unk` and `C.eval`
is constant on `Res(x)`. -/
theorem hasHazardAt_iff_const {n : Nat} (C : InterpCircuit n) (x : Fin n → K3) :
    HasHazardAt C x ↔ interpCircuitEvalK3 C x = .unk ∧ ∀ a b : Assignment n,
      ResolvesVec x a → ResolvesVec x b → C.eval a = C.eval b := by
  constructor
  · rintro ⟨hne, hk⟩
    refine ⟨hk, fun a b ha hb => ?_⟩
    cases h : hazardExt C.eval x with
    | unk => exact absurd h hne
    | one => rw [(hazardExt_eq_one_iff C.eval x).mp h a ha,
        (hazardExt_eq_one_iff C.eval x).mp h b hb]
    | zero => rw [(hazardExt_eq_zero_iff C.eval x).mp h a ha,
        (hazardExt_eq_zero_iff C.eval x).mp h b hb]
  · rintro ⟨hk, hconst⟩
    refine ⟨fun hunk => ?_, hk⟩
    obtain ⟨⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩ := (hazardExt_eq_unk_iff C.eval x).mp hunk
    have heq := hconst a b ha hb
    rw [hfa, hfb] at heq; cases heq

/-- Predicate asserting that general circuit `C : InterpCircuit n` is well-formed and computes
`f` hazard-freely on all ternary inputs (`interpCircuitEvalK3 C x = hazardExt f x`). -/
def InterpIsHazardFreeFor {n : Nat} (C : InterpCircuit n) (f : Assignment n → Bool) : Prop :=
  C.WellFormed ∧ ∀ x : Fin n → K3, interpCircuitEvalK3 C x = hazardExt f x

/-- Predicate asserting that De Morgan circuit `C : DeMorganCircuit n` is well-formed and
computes `f` hazard-freely on all ternary inputs. -/
def DeMorganCircuit.IsHazardFreeFor {n : Nat} (C : DeMorganCircuit n)
    (f : Assignment n → Bool) : Prop :=
  C.WellFormed ∧ ∀ x : Fin n → K3, C.evalK3 x = hazardExt f x

/-- A well-formed circuit `C` computing `f` on Boolean inputs is hazard-free for `f` iff it has
no hazard on any ternary input `x : Fin n → K3`. -/
theorem isHazardFree_iff_no_hazards {n : Nat} (C : InterpCircuit n) (hWF : C.WellFormed)
    (f : Assignment n → Bool) (hcomp : ∀ a : Assignment n, C.eval a = f a) :
    InterpIsHazardFreeFor C f ↔ ∀ x : Fin n → K3, ¬ HasHazardAt C x := by
  have hext : ∀ x : Fin n → K3, hazardExt C.eval x = hazardExt f x := by
    intro x
    cases h : hazardExt f x with
    | one =>
        exact (hazardExt_eq_one_iff C.eval x).mpr fun a ha =>
          (hcomp a).trans ((hazardExt_eq_one_iff f x).mp h a ha)
    | zero =>
        exact (hazardExt_eq_zero_iff C.eval x).mpr fun a ha =>
          (hcomp a).trans ((hazardExt_eq_zero_iff f x).mp h a ha)
    | unk =>
        obtain ⟨⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩ := (hazardExt_eq_unk_iff f x).mp h
        exact (hazardExt_eq_unk_iff C.eval x).mpr
          ⟨⟨a, ha, (hcomp a).trans hfa⟩, ⟨b, hb, (hcomp b).trans hfb⟩⟩
  constructor
  · intro ⟨_, hhf⟩ x ⟨hne, hk⟩
    have := hhf x
    rw [hk, ← hext x] at this
    exact hne this.symm
  · intro hno
    refine ⟨hWF, fun x => ?_⟩
    rw [← hext x]
    rcases interpCircuitEvalK3_sound C x with hk | heq
    · cases hfx : hazardExt C.eval x with
      | unk => rw [hk]
      | one => exact False.elim (hno x ⟨by simp [hfx], hk⟩)
      | zero => exact False.elim (hno x ⟨by simp [hfx], hk⟩)
    · exact heq

/-- Bounded hazard-free De Morgan circuit complexity predicate `L_u(f) ≤ s`. -/
def HasHazardFreeDeMorganSizeLe {n : Nat} (f : Assignment n → Bool) (s : Nat) : Prop :=
  ∃ C : DeMorganCircuit n, C.IsHazardFreeFor f ∧ C.size ≤ s

/-- Bounded hazard-free general `InterpCircuit` complexity predicate. -/
def HasHazardFreeInterpSizeLe {n : Nat} (f : Assignment n → Bool) (s : Nat) : Prop :=
  ∃ C : InterpCircuit n, InterpIsHazardFreeFor C f ∧ C.size ≤ s

/-- Any De Morgan hazard-free circuit of size `≤ s` yields an `InterpCircuit` hazard-free
circuit of size `≤ s`. -/
theorem hasHazardFreeInterpSizeLe_of_deMorgan {n : Nat} {f : Assignment n → Bool} {s : Nat}
    (h : HasHazardFreeDeMorganSizeLe f s) : HasHazardFreeInterpSizeLe f s := by
  obtain ⟨C, ⟨hWF, hK3⟩, hsz⟩ := h
  have hs := deMorganCircuit_toInterpCircuit_spec C
  exact ⟨C.toInterpCircuit, ⟨hs.1.mp hWF, fun x => (hs.2.2.2 x).trans (hK3 x)⟩,
    hs.2.1 ▸ hsz⟩

/-- Binary De Morgan Boolean formula over `n` inputs (`const`, signed literal, `and`, `or`). -/
inductive DeMorganFormula (n : Nat) where
  | const (b : Bool)
  | literal (v : Fin n) (sign : Bool)
  | and (l r : DeMorganFormula n)
  | or (l r : DeMorganFormula n)
  deriving DecidableEq, Repr

/-- Leaf size `L^F` of a `DeMorganFormula`: counts literal occurrences (`const _ ↦ 0`). -/
def DeMorganFormula.leafCount {n : Nat} : DeMorganFormula n → Nat
  | .const _ => 0
  | .literal _ _ => 1
  | .and l r => l.leafCount + r.leafCount
  | .or l r => l.leafCount + r.leafCount

/-- Binary gate count of a `DeMorganFormula` (`and`/`or` nodes). -/
def DeMorganFormula.gateCount {n : Nat} : DeMorganFormula n → Nat
  | .const _ => 0
  | .literal _ _ => 0
  | .and l r => l.gateCount + r.gateCount + 1
  | .or l r => l.gateCount + r.gateCount + 1

/-- Boolean evaluation of a `DeMorganFormula`. -/
def DeMorganFormula.eval {n : Nat} : DeMorganFormula n → Assignment n → Bool
  | .const b, _ => b
  | .literal v sign, a => a v == sign
  | .and l r, a => l.eval a && r.eval a
  | .or l r, a => l.eval a || r.eval a

/-- Three-valued Kleene evaluation of a `DeMorganFormula`. -/
def DeMorganFormula.evalK3 {n : Nat} : DeMorganFormula n → (Fin n → K3) → K3
  | .const b, _ => K3.ofBool b
  | .literal v sign, x => if sign then x v else (x v).not
  | .and l r, x => K3.and (l.evalK3 x) (r.evalK3 x)
  | .or l r, x => K3.or (l.evalK3 x) (r.evalK3 x)

/-- On Boolean lifts `K3.ofBool ∘ a`, `DeMorganFormula.evalK3` agrees with `K3.ofBool ∘ eval`. -/
theorem DeMorganFormula.evalK3_ofBool {n : Nat} (F : DeMorganFormula n) (a : Assignment n) :
    F.evalK3 (fun i => K3.ofBool (a i)) = K3.ofBool (F.eval a) := by
  induction F with
  | const b => rfl
  | literal v s => simp only [DeMorganFormula.evalK3, DeMorganFormula.eval]; cases s <;> cases a v <;> rfl
  | and _ _ ihl ihr => simp only [DeMorganFormula.evalK3, DeMorganFormula.eval, ihl, ihr, K3.and_ofBool]
  | or _ _ ihl ihr => simp only [DeMorganFormula.evalK3, DeMorganFormula.eval, ihl, ihr, K3.or_ofBool]

/-- `DeMorganFormula.evalK3` is monotone under Kleene information ordering `InfoLeVec`. -/
theorem DeMorganFormula.evalK3_infoMono {n : Nat} (F : DeMorganFormula n) {x y : Fin n → K3}
    (hxy : InfoLeVec x y) : K3.InfoLe (F.evalK3 x) (F.evalK3 y) := by
  induction F with
  | const _ => exact K3.infoLe_refl _
  | literal v s => cases s <;> [exact K3.not_infoMono (hxy v); exact hxy v]
  | and _ _ ihl ihr => exact K3.and_infoMono ihl ihr
  | or _ _ ihl ihr => exact K3.or_infoMono ihl ihr

/-- Soundness of `DeMorganFormula.evalK3`: `K3.InfoLe (F.evalK3 x) (hazardExt F.eval x)`. -/
theorem DeMorganFormula.evalK3_sound {n : Nat} (F : DeMorganFormula n) (x : Fin n → K3) :
    K3.InfoLe (F.evalK3 x) (hazardExt F.eval x) :=
  hazardExt_coarsest_sound F.eval F.evalK3 F.evalK3_ofBool (fun _ _ h => F.evalK3_infoMono h) x

/-- Predicate asserting `F : DeMorganFormula n` computes `f` hazard-freely on all ternary inputs. -/
def DeMorganFormula.IsHazardFreeFor {n : Nat} (F : DeMorganFormula n) (f : Assignment n → Bool) : Prop :=
  ∀ x : Fin n → K3, F.evalK3 x = hazardExt f x

/-- Any hazard-free formula for `f` computes `f` on all Boolean assignments. -/
theorem DeMorganFormula.eval_eq_of_isHazardFreeFor {n : Nat} {F : DeMorganFormula n}
    {f : Assignment n → Bool} (h : F.IsHazardFreeFor f) (a : Assignment n) : F.eval a = f a :=
  K3.ofBool_injective (by rw [← F.evalK3_ofBool a, h _, hazardExt_ofBool])

private def appendFormulaGates {n : Nat} (gs : List (DeMorganGate n)) :
    DeMorganFormula n → List (DeMorganGate n) × DeMorganWire n
  | .const b => (gs, .const b)
  | .literal v s => (gs, .lit v s)
  | .and l r =>
      let r1 := appendFormulaGates gs l
      let r2 := appendFormulaGates r1.1 r
      (r2.1 ++ [.and r1.2 r2.2], .gate r2.1.length)
  | .or l r =>
      let r1 := appendFormulaGates gs l
      let r2 := appendFormulaGates r1.1 r
      (r2.1 ++ [.or r1.2 r2.2], .gate r2.1.length)

/-- Compile a `DeMorganFormula n` into a DAG `DeMorganCircuit n` of size `F.gateCount`. -/
def DeMorganFormula.toDeMorganCircuit {n : Nat} (F : DeMorganFormula n) : DeMorganCircuit n :=
  let res := appendFormulaGates [] F
  { gates := res.1, output := res.2 }

private theorem appendBinGate_spec {n : Nat} (gs : List (DeMorganGate n)) (l r : DeMorganFormula n)
    (mk : DeMorganWire n → DeMorganWire n → DeMorganGate n)
    (opB : Bool → Bool → Bool) (opK : K3 → K3 → K3)
    (hmv : ∀ w₁ w₂ b, (mk w₁ w₂).valid b = (w₁.valid b && w₂.valid b))
    (hmB : ∀ w₁ w₂ z vals, (mk w₁ w₂).eval z vals = opB (w₁.eval z vals) (w₂.eval z vals))
    (hmK : ∀ w₁ w₂ x vals, (mk w₁ w₂).evalK3 x vals = opK (w₁.evalK3 x vals) (w₂.evalK3 x vals))
    (hl1 : (appendFormulaGates gs l).1.length = gs.length + l.gateCount)
    (he1 : ∃ e₁, (appendFormulaGates gs l).1 = gs ++ e₁)
    (hw1 : (appendFormulaGates gs l).2.valid (appendFormulaGates gs l).1.length = true)
    (hB1 : ∀ z, (appendFormulaGates gs l).2.eval z (evalDeMorganGates z (appendFormulaGates gs l).1 []) = l.eval z)
    (hK1 : ∀ x, (appendFormulaGates gs l).2.evalK3 x
      (evalDeMorganGatesK3 x (appendFormulaGates gs l).1 []) = l.evalK3 x)
    (hl2 : (appendFormulaGates (appendFormulaGates gs l).1 r).1.length =
      (appendFormulaGates gs l).1.length + r.gateCount)
    (he2 : ∃ e₂, (appendFormulaGates (appendFormulaGates gs l).1 r).1 =
      (appendFormulaGates gs l).1 ++ e₂)
    (hw2 : (appendFormulaGates (appendFormulaGates gs l).1 r).2.valid
      (appendFormulaGates (appendFormulaGates gs l).1 r).1.length = true)
    (hwf2 : ∀ i (hi : i < (appendFormulaGates (appendFormulaGates gs l).1 r).1.length),
      (appendFormulaGates (appendFormulaGates gs l).1 r).1[i].valid i = true)
    (hB2 : ∀ z, (appendFormulaGates (appendFormulaGates gs l).1 r).2.eval z
      (evalDeMorganGates z (appendFormulaGates (appendFormulaGates gs l).1 r).1 []) = r.eval z)
    (hK2 : ∀ x, (appendFormulaGates (appendFormulaGates gs l).1 r).2.evalK3 x
      (evalDeMorganGatesK3 x (appendFormulaGates (appendFormulaGates gs l).1 r).1 []) = r.evalK3 x) :
    let r1 := appendFormulaGates gs l
    let r2 := appendFormulaGates r1.1 r
    let res := (r2.1 ++ [mk r1.2 r2.2], @DeMorganWire.gate n r2.1.length)
    res.1.length = gs.length + (l.gateCount + r.gateCount + 1) ∧ (∃ ext, res.1 = gs ++ ext) ∧
    res.2.valid res.1.length = true ∧ (∀ i (hi : i < res.1.length), res.1[i].valid i = true) ∧
    (∀ z, res.2.eval z (evalDeMorganGates z res.1 []) = opB (l.eval z) (r.eval z)) ∧
    (∀ x, res.2.evalK3 x (evalDeMorganGatesK3 x res.1 []) = opK (l.evalK3 x) (r.evalK3 x)) := by
  let r1 := appendFormulaGates gs l; let r2 := appendFormulaGates r1.1 r
  let g := mk r1.2 r2.2; let gs3 := r2.1 ++ [g]
  obtain ⟨e1, he1'⟩ := he1; obtain ⟨e2, he2'⟩ := he2
  have hwf3 : ∀ i (hi : i < gs3.length), gs3[i].valid i = true := fun i hi => by
    have hi' : i < r2.1.length + 1 := by simpa [gs3] using hi
    by_cases hlt : i < r2.1.length
    · dsimp only [gs3]; rw [List.getElem_append_left hlt]; exact hwf2 i hlt
    · have heq : i = r2.1.length := by omega
      subst heq; have hget : gs3[r2.1.length] = g := by simp [gs3]
      rw [hget]; dsimp only [g]; rw [hmv, DeMorganWire.valid_mono (by rw [hl2]; omega) hw1, hw2]; rfl
  have hres : gs3 = gs ++ (e1 ++ (e2 ++ [g])) := by
    have h2' : r2.1 = (gs ++ e1) ++ e2 := by
      change (appendFormulaGates (appendFormulaGates gs l).1 r).1 = _
      rw [he2', he1']
    change r2.1 ++ [g] = _; rw [h2', List.append_assoc, List.append_assoc]
  refine ⟨by dsimp only [r1, r2]; rw [List.length_append, List.length_singleton, hl2, hl1]; omega,
    ⟨e1 ++ (e2 ++ [g]), hres⟩,
    by simp [DeMorganWire.valid], hwf3, fun z => ?_, fun x => ?_⟩
  · have hlen : (evalDeMorganGates z r2.1 []).length = r2.1.length := by
      rw [evalDeMorganGates_length, List.length_nil, Nat.zero_add]
    have hs : (evalDeMorganGates z (r2.1 ++ [g]) []).getD r2.1.length false =
        g.eval z (evalDeMorganGates z r2.1 []) := by
      rw [evalDeMorganGates_append]; change (evalDeMorganGates z r2.1 [] ++ [_]).getD r2.1.length false = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen.le, hlen, Nat.sub_self]; rfl
    change (evalDeMorganGates z (r2.1 ++ [g]) []).getD r2.1.length false = _
    rw [hs]; dsimp only [g]; rw [hmB, he2', DeMorganWire.eval_append _ _ _ hw1, ← he2', hB1 z, hB2 z]
  · change (evalDeMorganGatesK3 x (r2.1 ++ [g]) []).getD r2.1.length .zero = _
    rw [evalDeMorganGatesK3_snoc_getD]; dsimp only [g]
    rw [hmK, he2', DeMorganWire.evalK3_append _ _ _ hw1, ← he2', hK1 x, hK2 x]

private theorem appendFormulaGates_spec {n : Nat} (F : DeMorganFormula n)
    (gs : List (DeMorganGate n)) (hgs : ∀ i (hi : i < gs.length), gs[i].valid i = true) :
    let res := appendFormulaGates gs F
    res.1.length = gs.length + F.gateCount ∧ (∃ ext, res.1 = gs ++ ext) ∧
    res.2.valid res.1.length = true ∧ (∀ i (hi : i < res.1.length), res.1[i].valid i = true) ∧
    (∀ z, res.2.eval z (evalDeMorganGates z res.1 []) = F.eval z) ∧
    (∀ x, res.2.evalK3 x (evalDeMorganGatesK3 x res.1 []) = F.evalK3 x) := by
  induction F generalizing gs with
  | const b => exact ⟨rfl, ⟨[], by simp [appendFormulaGates]⟩, rfl, hgs, fun _ => rfl, fun _ => rfl⟩
  | literal v s => exact ⟨rfl, ⟨[], by simp [appendFormulaGates]⟩, rfl, hgs,
      fun z => by cases s <;> cases z v <;> rfl, fun _ => by cases s <;> rfl⟩
  | and l r ihl ihr =>
      obtain ⟨hl1, he1, hw1, hwf1, hB1, hK1⟩ := ihl gs hgs
      obtain ⟨hl2, he2, hw2, hwf2, hB2, hK2⟩ := ihr _ hwf1
      exact appendBinGate_spec gs l r DeMorganGate.and Bool.and K3.and (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ _ _ => rfl) hl1 he1 hw1 hB1 hK1 hl2 he2 hw2 hwf2 hB2 hK2
  | or l r ihl ihr =>
      obtain ⟨hl1, he1, hw1, hwf1, hB1, hK1⟩ := ihl gs hgs
      obtain ⟨hl2, he2, hw2, hwf2, hB2, hK2⟩ := ihr _ hwf1
      exact appendBinGate_spec gs l r DeMorganGate.or Bool.or K3.or (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ _ _ => rfl) hl1 he1 hw1 hB1 hK1 hl2 he2 hw2 hwf2 hB2 hK2

/-- Exact specification of `DeMorganFormula.toDeMorganCircuit`: well-formed, size `F.gateCount`, and
identical Boolean and Kleene semantics. -/
theorem DeMorganFormula.toDeMorganCircuit_spec {n : Nat} (F : DeMorganFormula n) :
    F.toDeMorganCircuit.WellFormed ∧ F.toDeMorganCircuit.size = F.gateCount ∧
    (∀ z, F.toDeMorganCircuit.eval z = F.eval z) ∧
    (∀ x, F.toDeMorganCircuit.evalK3 x = F.evalK3 x) := by
  have h := appendFormulaGates_spec F [] (fun _ hi => by cases hi)
  exact ⟨⟨h.2.2.1, h.2.2.2.1⟩, by simpa [DeMorganFormula.toDeMorganCircuit, DeMorganCircuit.size] using h.1,
    h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Direct specification of compiling `DeMorganFormula` to general `InterpCircuit`. -/
theorem DeMorganFormula.toInterpCircuit_spec {n : Nat} (F : DeMorganFormula n) :
    let C := F.toDeMorganCircuit.toInterpCircuit
    C.WellFormed ∧ C.size = F.gateCount ∧ (∀ z, C.eval z = F.eval z) ∧
    (∀ x, interpCircuitEvalK3 C x = F.evalK3 x) := by
  have h1 := F.toDeMorganCircuit_spec
  have h2 := deMorganCircuit_toInterpCircuit_spec F.toDeMorganCircuit
  exact ⟨h2.1.mp h1.1, h2.2.1.trans h1.2.1, fun z => (h2.2.2.1 z).trans (h1.2.2.1 z),
    fun x => (h2.2.2.2 x).trans (h1.2.2.2 x)⟩

/-- Every hazard-free formula of gate count `g` yields a hazard-free DAG of size `≤ g`. -/
theorem hasHazardFreeDeMorganSizeLe_of_formula {n : Nat} {F : DeMorganFormula n}
    {f : Assignment n → Bool} (hHF : F.IsHazardFreeFor f) :
    HasHazardFreeDeMorganSizeLe f F.gateCount :=
  have hs := F.toDeMorganCircuit_spec
  ⟨F.toDeMorganCircuit, ⟨hs.1, fun x => (hs.2.2.2 x).trans (hHF x)⟩, hs.2.1.le⟩

/-! ## Section 3: Complexity of Hazard Detection (`FixedHazard` & `1-Hazard`) -/

/-- Canonical prefix-free encoding of a `K3` value in `2` bits. -/
def encK3 : K3 → Word
  | .zero => [false, false]
  | .unk => [false, true]
  | .one => [true, false]

/-- Prefix-free decoder for a `K3` value. -/
def decK3 : Word → Option (K3 × Word)
  | false :: false :: r => some (.zero, r)
  | false :: true :: r => some (.unk, r)
  | true :: false :: r => some (.one, r)
  | _ => none

/-- Round-trip identity for `encK3` / `decK3`. -/
theorem decK3_encK3_append (x : K3) (rest : Word) : decK3 (encK3 x ++ rest) = some (x, rest) := by
  cases x <;> rfl

/-- Exact bit length of `encK3 x` (`2` bits). -/
theorem encK3_length (x : K3) : (encK3 x).length = 2 := by
  cases x <;> rfl

/-- Prefix-free encoding of an `InterpWire n`. -/
def encInterpWire {n : Nat} : InterpWire n → Word
  | .const false => [false, false]
  | .const true => [false, true]
  | .lit v sign => true :: false :: sign :: encNat v.val
  | .gate idx => true :: true :: encNat idx

/-- Prefix-free decoder of a raw `InterpWire` bounded by `n` inputs. -/
def decRawInterpWire (n : Nat) : Word → Option (InterpWire n × Word)
  | false :: false :: r => some (.const false, r)
  | false :: true :: r => some (.const true, r)
  | true :: false :: sign :: r =>
      match decNat r with
      | some (v, r') => if hv : v < n then some (.lit ⟨v, hv⟩ sign, r') else none
      | none => none
  | true :: true :: r =>
      match decNat r with
      | some (idx, r') => some (.gate idx, r')
      | none => none
  | _ => none

/-- Round-trip identity for `encInterpWire` / `decRawInterpWire`. -/
theorem decRawInterpWire_enc_append {n : Nat} (w : InterpWire n) (rest : Word) :
    decRawInterpWire n (encInterpWire w ++ rest) = some (w, rest) := by
  cases w
  · rename_i b; cases b <;> rfl
  · rename_i v sign
    simp only [encInterpWire, List.cons_append, decRawInterpWire,
      decNat_encNat_append, v.isLt, ↓reduceDIte]
  · rename_i idx
    simp only [encInterpWire, List.cons_append, decRawInterpWire, decNat_encNat_append]

/-- Prefix-free encoding of an `InterpGate n`. -/
def encInterpGate {n : Nat} : InterpGate n → Word
  | .not w => false :: encInterpWire w
  | .and l r => true :: false :: encInterpWire l ++ encInterpWire r
  | .or l r => true :: true :: encInterpWire l ++ encInterpWire r

/-- Prefix-free decoder of an `InterpGate n`. -/
def decRawInterpGate (n : Nat) : Word → Option (InterpGate n × Word)
  | false :: rest =>
      match decRawInterpWire n rest with
      | some (w, r') => some (.not w, r')
      | none => none
  | true :: false :: rest =>
      match decRawInterpWire n rest with
      | some (l, r₁) =>
          match decRawInterpWire n r₁ with
          | some (r, r₂) => some (.and l r, r₂)
          | none => none
      | none => none
  | true :: true :: rest =>
      match decRawInterpWire n rest with
      | some (l, r₁) =>
          match decRawInterpWire n r₁ with
          | some (r, r₂) => some (.or l r, r₂)
          | none => none
      | none => none
  | _ => none

/-- Round-trip identity for `encInterpGate` / `decRawInterpGate`. -/
theorem decRawInterpGate_enc_append {n : Nat} (g : InterpGate n) (rest : Word) :
    decRawInterpGate n (encInterpGate g ++ rest) = some (g, rest) := by
  cases g
  · rename_i w
    simp only [encInterpGate, List.cons_append, decRawInterpGate, decRawInterpWire_enc_append]
  · rename_i l r
    simp only [encInterpGate, List.cons_append, List.append_assoc, decRawInterpGate,
      decRawInterpWire_enc_append]
  · rename_i l r
    simp only [encInterpGate, List.cons_append, List.append_assoc, decRawInterpGate,
      decRawInterpWire_enc_append]

/-- Prefix-free encoding of an `InterpCircuit n`. -/
def encInterpCircuit {n : Nat} (C : InterpCircuit n) : Word :=
  encNat n ++ encList encInterpGate C.gates ++ encInterpWire C.output

/-- Prefix-free decoder for `(Σ n, InterpCircuit n)` returning trailing bits. -/
def decInterpCircuitWithRest (w : Word) : Option ((Σ n : Nat, InterpCircuit n) × Word) :=
  match decNat w with
  | some (n, r₁) =>
      match decList (decRawInterpGate n) r₁ with
      | some (gs, r₂) =>
          match decRawInterpWire n r₂ with
          | some (out, r₃) => some (⟨n, ⟨gs, out⟩⟩, r₃)
          | none => none
      | none => none
  | none => none

/-- Round-trip identity for `encInterpCircuit` / `decInterpCircuitWithRest`. -/
theorem decInterpCircuitWithRest_enc_append {n : Nat} (C : InterpCircuit n) (rest : Word) :
    decInterpCircuitWithRest (encInterpCircuit C ++ rest) = some (⟨n, C⟩, rest) := by
  unfold decInterpCircuitWithRest encInterpCircuit
  rw [List.append_assoc, List.append_assoc, decNat_encNat_append]
  dsimp only
  rw [decList_encList_append encInterpGate (decRawInterpGate n)
    decRawInterpGate_enc_append]
  dsimp only
  rw [decRawInterpWire_enc_append]

/-- Decoder for `(Σ n, InterpCircuit n)` consuming the full word. -/
def decInterpCircuit (w : Word) : Option (Σ n : Nat, InterpCircuit n) :=
  match decInterpCircuitWithRest w with
  | some (sc, []) => some sc
  | _ => none

/-- Round-trip identity for `encInterpCircuit` / `decInterpCircuit`. -/
theorem decInterpCircuit_enc {n : Nat} (C : InterpCircuit n) :
    decInterpCircuit (encInterpCircuit C) = some ⟨n, C⟩ := by
  unfold decInterpCircuit
  have h := decInterpCircuitWithRest_enc_append C []
  simp only [List.append_nil] at h
  rw [h]

/-- Encoding of a `K3` vector `x : Fin n → K3` as a list of `K3` entries. -/
def encK3Vec {n : Nat} (x : Fin n → K3) : Word :=
  ((List.finRange n).map x).flatMap encK3

/-- Decode `n` `K3` values from a word prefix. -/
def decK3List : Nat → Word → Option (List K3 × Word)
  | 0, r => some ([], r)
  | k + 1, w =>
      match decK3 w with
      | some (v, r₁) =>
          match decK3List k r₁ with
          | some (vs, r₂) => some (v :: vs, r₂)
          | none => none
      | none => none

private theorem decK3List_flatMap_append (xs : List K3) (rest : Word) :
    decK3List xs.length (xs.flatMap encK3 ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decK3List]
      rw [decK3_encK3_append v _]
      dsimp only; rw [ih]

/-- Canonical encoding of a `FixedHazard` / `NoFixedHazard` instance `(C, x)`. -/
def encFixedHazardInst {n : Nat} (C : InterpCircuit n) (x : Fin n → K3) : Word :=
  encInterpCircuit C ++ encK3Vec x

/-- Canonical decoder of a `FixedHazard` instance `(n, C, x)`. -/
def decFixedHazardInst (w : Word) : Option (Σ n : Nat, InterpCircuit n × (Fin n → K3)) :=
  match decInterpCircuitWithRest w with
  | some (⟨n, C⟩, r₁) =>
      match decK3List n r₁ with
      | some (vs, []) =>
          if h : vs.length = n then
            some ⟨n, C, fun i => vs[i.val]'(h ▸ i.isLt)⟩
          else none
      | _ => none
  | none => none

/-- Round-trip identity for `encFixedHazardInst` / `decFixedHazardInst`. -/
theorem decFixedHazardInst_enc {n : Nat} (C : InterpCircuit n) (x : Fin n → K3) :
    decFixedHazardInst (encFixedHazardInst C x) = some ⟨n, C, x⟩ := by
  unfold decFixedHazardInst encFixedHazardInst encK3Vec
  rw [decInterpCircuitWithRest_enc_append]
  dsimp only
  have hlen : ((List.finRange n).map x).length = n := by simp
  have hd := decK3List_flatMap_append ((List.finRange n).map x) []
  rw [hlen, List.append_nil] at hd
  rw [hd]
  dsimp only
  simp only [hlen, ↓reduceDIte]
  let xs : List K3 := (List.finRange n).map x
  have hfun : (fun i : Fin n => xs[i.val]'(by dsimp [xs]; simp)) = x := by
    funext i; dsimp only [xs]; simp only [List.getElem_map, List.getElem_finRange]
    exact congrArg x (Fin.ext rfl)
  exact congrArg (fun f : Fin n → K3 =>
    some (⟨n, (C, f)⟩ : Σ m : Nat, InterpCircuit m × (Fin m → K3))) hfun

private theorem encK3Vec_length {n : Nat} (x : Fin n → K3) : (encK3Vec x).length = 2 * n := by
  have hsum : ∀ xs : List K3, (xs.flatMap encK3).length = 2 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons y ys ih => simp [List.flatMap_cons, encK3_length, ih]; omega
  unfold encK3Vec; rw [hsum, List.length_map, List.length_finRange]

private theorem decNat_len : ∀ (u : Word) (m : Nat) (r : Word),
    decNat u = some (m, r) → m + 1 + r.length = u.length
  | [], _, _, h => by cases h
  | false :: bs, m, r, h => by
      simp only [decNat, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp only [List.length_cons]; omega
  | true :: bs, m, r, h => by
      simp only [decNat] at h
      cases hsub : decNat bs with
      | none => simp [hsub] at h
      | some p =>
          rcases p with ⟨m', r'⟩
          simp only [hsub, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have := decNat_len bs m' r' hsub; simp only [List.length_cons]; omega

private theorem decInterpCircuitWithRest_n_le {w : Word} {n : Nat} {C : InterpCircuit n} {rest : Word}
    (h : decInterpCircuitWithRest w = some (⟨n, C⟩, rest)) : n + 1 ≤ w.length := by
  unfold decInterpCircuitWithRest at h
  cases h1 : decNat w with
  | none => simp [h1] at h
  | some p =>
      rcases p with ⟨n', r₁⟩; simp only [h1] at h
      cases h2 : decList (decRawInterpGate n') r₁ with
      | none => simp [h2] at h
      | some q =>
          rcases q with ⟨gs, r₂⟩; simp only [h2] at h
          cases h3 : decRawInterpWire n' r₂ with
          | none => simp [h3] at h
          | some s =>
              simp only [h3, Option.some.injEq, Prod.mk.injEq, Sigma.mk.inj_iff] at h
              obtain ⟨⟨rfl, _⟩, _⟩ := h; have := decNat_len w n' r₁ h1; omega

/-- Lower length bound on `encFixedHazardInst`: `n + 1 ≤ w.length`. -/
theorem decFixedHazardInst_n_le {w : Word} {n : Nat} {C : InterpCircuit n} {x : Fin n → K3}
    (h : decFixedHazardInst w = some ⟨n, C, x⟩) : n + 1 ≤ w.length := by
  unfold decFixedHazardInst at h
  cases hw : decInterpCircuitWithRest w with
  | none => simp [hw] at h
  | some p =>
      rcases p with ⟨⟨n', C'⟩, r₁⟩; simp only [hw] at h
      cases h4 : decK3List n' r₁ with
      | none => simp [h4] at h
      | some t =>
          rcases t with ⟨vs, _ | _⟩
          · simp only [h4] at h; split_ifs at h
            simp only [Option.some.injEq, Sigma.mk.inj_iff] at h
            obtain ⟨rfl, _⟩ := h; exact decInterpCircuitWithRest_n_le hw
          · simp [h4] at h

/-- Lower length bound on `decInterpCircuit`: `n + 1 ≤ w.length`. -/
theorem decInterpCircuit_n_le {w : Word} {n : Nat} {C : InterpCircuit n}
    (h : decInterpCircuit w = some ⟨n, C⟩) : n + 1 ≤ w.length := by
  unfold decInterpCircuit at h
  cases hw : decInterpCircuitWithRest w with
  | none => simp [hw] at h
  | some p =>
      rcases p with ⟨⟨n', C'⟩, _ | _⟩
      · simp only [hw, Option.some.injEq, Sigma.mk.inj_iff] at h
        obtain ⟨rfl, _⟩ := h; exact decInterpCircuitWithRest_n_le hw
      · simp [hw] at h

/-- Executable `Bool` check for `C.WellFormed`. -/
def isWellFormedBool {n : Nat} (C : InterpCircuit n) : Bool :=
  C.output.valid C.gates.length &&
    (List.finRange C.gates.length).all fun i => C.gates[i.val].valid i.val

/-- Equivalence of `isWellFormedBool` and `InterpCircuit.WellFormed`. -/
theorem isWellFormedBool_eq_true_iff {n : Nat} (C : InterpCircuit n) :
    isWellFormedBool C = true ↔ C.WellFormed := by
  simp only [isWellFormedBool, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, InterpCircuit.WellFormed]
  constructor
  · rintro ⟨ho, hg⟩
    exact ⟨ho, fun i hi => hg ⟨i, hi⟩⟩
  · rintro ⟨ho, hg⟩
    exact ⟨ho, fun i => hg i.val i.isLt⟩

/-- **Fixed-Input Hazard Language (`FixedHazard`):** accepts well-formed `(C, x)` iff `C`
has a hazard at the given ternary input `x` (`coNP`-complete). -/
noncomputable def fixedHazardLang (w : Word) : Bool :=
  match decFixedHazardInst w with
  | some ⟨_, C, x⟩ =>
      if isWellFormedBool C then
        @decide (HasHazardAt C x) (Classical.propDecidable _)
      else false
  | none => false

/-- **Complement of `FixedHazard` on valid instances (`NoFixedHazard`):** accepts well-formed
`(C, x)` iff `C` does NOT have a hazard at `x` (`NP`-complete). -/
noncomputable def noFixedHazardLang (w : Word) : Bool :=
  match decFixedHazardInst w with
  | some ⟨_, C, x⟩ =>
      if isWellFormedBool C then
        @decide (¬ HasHazardAt C x) (Classical.propDecidable _)
      else false
  | none => false

private theorem drop_encodeBoolAssign_append {n : Nat} (a : Assignment n) (rest : Word) :
    (encodeBoolAssign n a ++ rest).drop n = rest := by
  rw [List.drop_append]
  have h1 : (encodeBoolAssign n a).drop n = [] := by
    rw [List.drop_eq_nil_iff, encodeBoolAssign_length]
  have h2 : n - (encodeBoolAssign n a).length = 0 := by
    rw [encodeBoolAssign_length, Nat.sub_self]
  rw [h1, h2, List.drop_zero, List.nil_append]

private theorem decodeBoolAssign_encode_append {n : Nat} (a : Assignment n) (rest : Word) :
    decodeBoolAssign n (encodeBoolAssign n a ++ rest) = a := by
  funext i; dsimp only [decodeBoolAssign]
  have hi : i.val < (encodeBoolAssign n a).length := by
    rw [encodeBoolAssign_length]; exact i.isLt
  rw [List.getElem?_append_left hi]
  simpa [decodeBoolAssign] using decodeBoolAssign_encodeBoolAssign a i

/-- Exact `NPVerifier` witnessing `noFixedHazardLang ∈ NP`: witness consists of two Boolean
resolutions `a, b ∈ Res(x)` on which `C` differs whenever `interpCircuitEvalK3 C x = .unk`. -/
def noFixedHazard_npVerifier : NPVerifier noFixedHazardLang where
  verify w cert :=
    match decFixedHazardInst w with
    | some ⟨n, C, x⟩ =>
        if isWellFormedBool C then
          if interpCircuitEvalK3 C x != .unk then true
          else
            let a := decodeBoolAssign n cert
            let b := decodeBoolAssign n (cert.drop n)
            resolvesVecBool x a && resolvesVecBool x b && (C.eval a != C.eval b)
        else false
    | none => false
  certLen := ⟨2, 1⟩
  timeBound := ⟨16, 3⟩
  correct w := by
    cases hw : decFixedHazardInst w with
    | none => simp [noFixedHazardLang, hw]
    | some p =>
        rcases p with ⟨n, C, x⟩
        have hlen := decFixedHazardInst_n_le hw
        cases hwf : isWellFormedBool C with
        | false => simp [noFixedHazardLang, hw, hwf]
        | true =>
            have hlang : noFixedHazardLang w = true ↔ ¬ HasHazardAt C x := by
              simp only [noFixedHazardLang, hw, hwf, ↓reduceIte]
              exact (@decide_eq_true_eq _ (Classical.propDecidable _)).to_iff
            rw [hlang]; constructor
            · intro hno; cases hk : interpCircuitEvalK3 C x with
              | zero => exact ⟨[], by simp, by dsimp; rw [hwf]; simp [hk]⟩
              | one => exact ⟨[], by simp, by dsimp; rw [hwf]; simp [hk]⟩
              | unk =>
                  have hext : hazardExt C.eval x = .unk := by by_contra h; exact hno ⟨h, hk⟩
                  obtain ⟨⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩ := (hazardExt_eq_unk_iff C.eval x).mp hext
                  refine ⟨encodeBoolAssign n a ++ encodeBoolAssign n b,
                    by simp [PolyBound.eval, encodeBoolAssign_length]; omega, ?_⟩
                  have hb_dec : decodeBoolAssign n ((encodeBoolAssign n a ++
                      encodeBoolAssign n b).drop n) = b := by
                    rw [drop_encodeBoolAssign_append]; funext i; exact decodeBoolAssign_encodeBoolAssign b i
                  dsimp only; rw [hwf, hk]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                  rw [decodeBoolAssign_encode_append, hb_dec, (resolvesVecBool_eq_true_iff x a).mpr ha,
                    (resolvesVecBool_eq_true_iff x b).mpr hb, hfa, hfb]; rfl
            · rintro ⟨cert, _, hc⟩
              cases hk : interpCircuitEvalK3 C x with
              | zero | one => intro ⟨_, heq⟩; rw [hk] at heq; cases heq
              | unk =>
                  dsimp only at hc; rw [hwf, hk] at hc
                  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hc
                  rcases hc with ⟨⟨ha, hb⟩, hdiff⟩
                  have ha' := (resolvesVecBool_eq_true_iff x _).mp ha
                  have hb' := (resolvesVecBool_eq_true_iff x _).mp hb
                  intro ⟨hne, _⟩
                  cases hext : hazardExt C.eval x with
                  | unk => exact hne hext
                  | one => exact hdiff (((hazardExt_eq_one_iff _ _).mp hext _ ha').trans
                      ((hazardExt_eq_one_iff _ _).mp hext _ hb').symm)
                  | zero => exact hdiff (((hazardExt_eq_zero_iff _ _).mp hext _ ha').trans
                      ((hazardExt_eq_zero_iff _ _).mp hext _ hb').symm)

-- General Boolean clause (arbitrary literal list) compiled via `DeMorganFormula` for 3-CNF reductions.
private abbrev GenClause (n : Nat) := List (GJS2Lit n)

private def evalGenClause {n : Nat} (a : Assignment n) (cl : GenClause n) : Bool :=
  cl.any (evalGJS2Lit a)

private def evalGenClauseK3 {n : Nat} (x : Fin n → K3) (cl : GenClause n) : K3 :=
  cl.foldr (fun ℓ acc => K3.or (if ℓ.neg then (x ℓ.var).not else x ℓ.var) acc) .zero

private theorem evalGenClauseK3_ofBool {n : Nat} (a : Assignment n) (cl : GenClause n) :
    evalGenClauseK3 (fun i => K3.ofBool (a i)) cl = K3.ofBool (evalGenClause a cl) := by
  induction cl with
  | nil => rfl
  | cons ℓ ls ih =>
      simp only [evalGenClauseK3, List.foldr_cons]
      change K3.or _ (evalGenClauseK3 (fun i => K3.ofBool (a i)) ls) = _
      rw [ih]; dsimp only [evalGenClause, evalGJS2Lit]; rw [List.any_cons]; dsimp only [evalGJS2Lit]
      cases ℓ.neg <;> cases a ℓ.var <;> cases ls.any (evalGJS2Lit a) <;> rfl

private theorem foldr_evalGenClauseK3_ofBool {n : Nat} (a : Assignment n)
    (ls : List (GenClause n)) :
    ls.foldr (fun cl acc => K3.and (evalGenClauseK3 (fun j => K3.ofBool (a j)) cl) acc) .one =
      K3.ofBool (ls.all (evalGenClause a)) := by
  induction ls with
  | nil => rfl
  | cons cl ls ih =>
      simp only [List.foldr_cons, List.all_cons, ← K3.and_ofBool, ← ih, evalGenClauseK3_ofBool]

private theorem evalGenClauseK3_eq_one_iff {n : Nat} (x : Fin n → K3) (cl : GenClause n) :
    evalGenClauseK3 x cl = .one ↔
      ∃ ℓ ∈ cl, (if ℓ.neg then (x ℓ.var).not else x ℓ.var) = .one := by
  induction cl with
  | nil => simp [evalGenClauseK3]
  | cons ℓ ls ih =>
      simp only [evalGenClauseK3, List.foldr_cons, K3.or_eq_one_iff, List.mem_cons, exists_eq_or_imp]
      change _ = K3.one ∨ evalGenClauseK3 x ls = K3.one ↔ _; rw [ih]

private theorem evalGenClauseK3_eq_zero_iff {n : Nat} (x : Fin n → K3) (cl : GenClause n) :
    evalGenClauseK3 x cl = .zero ↔
      ∀ ℓ ∈ cl, (if ℓ.neg then (x ℓ.var).not else x ℓ.var) = .zero := by
  induction cl with
  | nil => simp [evalGenClauseK3]
  | cons ℓ ls ih =>
      simp only [evalGenClauseK3, List.foldr_cons, K3.or_eq_zero_iff, List.mem_cons, forall_eq_or_imp]
      change _ = K3.zero ∧ evalGenClauseK3 x ls = K3.zero ↔ _; rw [ih]

private def clause3ToGen {n : Nat} (c : GJS3Clause n) : GenClause n :=
  [c.1, c.2.1, c.2.2]

private theorem evalGenClause_clause3ToGen {n : Nat} (a : Assignment n) (c : GJS3Clause n) :
    evalGenClause a (clause3ToGen c) = evalGJS3Clause a c := by
  simp [evalGenClause, clause3ToGen, evalGJS3Clause, Bool.or_assoc]

private def genClauseToFormula {n : Nat} (cl : GenClause n) : DeMorganFormula (n + 1) :=
  cl.foldr (fun ℓ acc => .or (.literal ⟨ℓ.var.val, Nat.lt_succ_of_lt ℓ.var.isLt⟩ (!ℓ.neg)) acc) (.const false)

private def cnfToFormula {n : Nat} (cls : List (GenClause n)) : DeMorganFormula (n + 1) :=
  cls.foldr (fun cl acc => .and (genClauseToFormula cl) acc) (.const true)

private theorem genClauseToFormula_spec {n : Nat} (cl : GenClause n) :
    (genClauseToFormula cl).gateCount = cl.length ∧
    (∀ a, (genClauseToFormula cl).eval a = evalGenClause (fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) cl) ∧
    (∀ x, (genClauseToFormula cl).evalK3 x =
      evalGenClauseK3 (fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) cl) := by
  induction cl with
  | nil => exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  | cons ℓ ls ih =>
      refine ⟨?_, fun a => ?_, fun x => ?_⟩
      · change 0 + (genClauseToFormula ls).gateCount + 1 = ls.length + 1; rw [ih.1]; omega
      · change ((DeMorganFormula.literal ⟨ℓ.var.val, Nat.lt_succ_of_lt ℓ.var.isLt⟩ (!ℓ.neg)).eval a ||
          (genClauseToFormula ls).eval a) = _
        rw [ih.2.1 a]; simp only [evalGenClause, List.any_cons, evalGJS2Lit, DeMorganFormula.eval]
        cases ℓ.neg <;> cases a ⟨ℓ.var.val, Nat.lt_succ_of_lt ℓ.var.isLt⟩ <;> rfl
      · change K3.or _ ((genClauseToFormula ls).evalK3 x) = _
        rw [ih.2.2 x]; simp only [evalGenClauseK3, List.foldr_cons]; cases ℓ.neg <;> rfl

private theorem cnfToFormula_spec {n : Nat} (cls : List (GenClause n)) :
    (cnfToFormula cls).gateCount = (cls.map List.length).sum + cls.length ∧
    (∀ a, (cnfToFormula cls).eval a = cls.all (evalGenClause fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) ∧
    (∀ x, (cnfToFormula cls).evalK3 x = cls.foldr (fun cl acc =>
      K3.and (evalGenClauseK3 (fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) cl) acc) .one) := by
  induction cls with
  | nil => exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  | cons cl cls ih =>
      have hc := genClauseToFormula_spec cl
      refine ⟨?_, fun a => ?_, fun x => ?_⟩
      · change (genClauseToFormula cl).gateCount + (cnfToFormula cls).gateCount + 1 = _
        rw [hc.1, ih.1, List.map_cons, List.sum_cons, List.length_cons]; omega
      · change ((genClauseToFormula cl).eval a && (cnfToFormula cls).eval a) = _
        rw [hc.2.1 a, ih.2.1 a]; rfl
      · change K3.and ((genClauseToFormula cl).evalK3 x) ((cnfToFormula cls).evalK3 x) = _
        rw [hc.2.2 x, ih.2.2 x]; rfl

private def satToFixedHazardFormula {n : Nat} (φ : GJS3SAT n) : DeMorganFormula (n + 1) :=
  let wn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  .or (.and (cnfToFormula (φ.map clause3ToGen)) (.literal wn true)) (.and (.literal wn true) (.literal wn false))

-- Combine a `3-CNF` `φ` with selector `w = x_n` as `(φ(y) ∧ w) ∨ (w ∧ ¬w)` in `InterpCircuit (n+1)`.
private def satToFixedHazardCircuit {n : Nat} (φ : GJS3SAT n) : InterpCircuit (n + 1) :=
  (satToFixedHazardFormula φ).toDeMorganCircuit.toInterpCircuit

private theorem satToFixedHazardCircuit_spec {n : Nat} (φ : GJS3SAT n) :
    let C := satToFixedHazardCircuit φ
    C.WellFormed ∧
    C.size = 4 * φ.length + 3 ∧
    interpCircuitEvalK3 C (fun _ => .unk) = .unk ∧
    ∀ a : Assignment (n + 1),
      C.eval a = (φ.all (evalGJS3Clause fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) &&
        a ⟨n, Nat.lt_succ_self n⟩) := by
  have hmap_len : ∀ ψ : GJS3SAT n, ((ψ.map clause3ToGen).map List.length).sum = 3 * ψ.length := fun ψ => by
    induction ψ with
    | nil => rfl
    | cons c ψ ih => rw [List.map_cons, List.map_cons, List.sum_cons, ih]; simp [clause3ToGen]; omega
  have hall_eq : ∀ ψ : GJS3SAT n, ∀ a : Assignment (n + 1),
      (ψ.map clause3ToGen).all (evalGenClause fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
        ψ.all (evalGJS3Clause fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := fun ψ a => by
    induction ψ with
    | nil => rfl
    | cons c ψ ih => simp only [List.map_cons, List.all_cons, evalGenClause_clause3ToGen, ih]
  obtain ⟨hwf, hsz, hev, hk3⟩ := (satToFixedHazardFormula φ).toInterpCircuit_spec
  have hcnf := cnfToFormula_spec (φ.map clause3ToGen)
  refine ⟨hwf, ?_, ?_, fun a => ?_⟩
  · dsimp only [satToFixedHazardCircuit]
    rw [hsz]; dsimp only [satToFixedHazardFormula, DeMorganFormula.gateCount]
    rw [hcnf.1, hmap_len φ, List.length_map]; omega
  · dsimp only [satToFixedHazardCircuit]
    rw [hk3]; dsimp only [satToFixedHazardFormula, DeMorganFormula.evalK3]
    cases (cnfToFormula (φ.map clause3ToGen)).evalK3 (fun _ => .unk) <;> rfl
  · dsimp only [satToFixedHazardCircuit]
    rw [hev]; dsimp only [satToFixedHazardFormula, DeMorganFormula.eval]
    rw [hcnf.2.1 a, hall_eq φ a]; cases a ⟨n, Nat.lt_succ_self n⟩ <;> simp

private theorem encList_length_le {α : Type} (enc : α → Word) (xs : List α) (B : Nat)
    (hB : ∀ x ∈ xs, (enc x).length ≤ B) :
    (encList enc xs).length ≤ (xs.length + 1) + xs.length * B := by
  unfold encList
  rw [List.length_append, encNat_length]
  suffices hsum : (xs.flatMap enc).length ≤ xs.length * B by omega
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hx := hB x List.mem_cons_self
      have hxs := ih fun y hy => hB y (List.mem_cons_of_mem _ hy)
      omega

private theorem encInterpCircuit_len_le {n : Nat} (C : InterpCircuit n) (hWF : C.WellFormed)
    {B : Nat} (hn : n ≤ B) (hs : C.size ≤ B) :
    (encInterpCircuit C).length ≤ (B + 1) + (B + 1) + B * (2 * B + 10) + (B + 4) := by
  dsimp only [InterpCircuit.size] at hs
  have hwireB : ∀ w : InterpWire n, w.valid C.gates.length = true → (encInterpWire w).length ≤ B + 4 := fun w hw => by
    rcases w with b | ⟨v, _⟩ | idx
    · cases b <;> (simp [encInterpWire]; try omega)
    · simp only [encInterpWire, List.length_cons, encNat_length]; have := v.isLt; omega
    · simp only [encInterpWire, List.length_cons, encNat_length]
      have : idx < C.gates.length := of_decide_eq_true (by simpa [InterpWire.valid] using hw); omega
  have hgateB : ∀ i (hi : i < C.gates.length), (encInterpGate C.gates[i]).length ≤ 2 * B + 10 := fun i hi => by
    have hgi := hWF.2 i hi
    have hgi_len : C.gates[i].valid C.gates.length = true := by
      cases hg : C.gates[i] with
      | not w => rw [hg] at hgi; exact InterpWire.valid_mono (Nat.le_of_lt hi) hgi
      | and l r | or l r =>
          rw [hg] at hgi; obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hgi
          simp [InterpGate.valid, InterpWire.valid_mono (Nat.le_of_lt hi) hl,
            InterpWire.valid_mono (Nat.le_of_lt hi) hr]
    cases hg : C.gates[i] with
    | not w => rw [hg] at hgi_len; have := hwireB w hgi_len; simp [encInterpGate]; omega
    | and l r | or l r =>
        rw [hg] at hgi_len; obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hgi_len
        have := hwireB l hl; have := hwireB r hr; simp [encInterpGate]; omega
  have hlistB : (encList encInterpGate C.gates).length ≤ (B + 1) + B * (2 * B + 10) := by
    have hle := encList_length_le encInterpGate C.gates (2 * B + 10) fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg; exact hgateB i hi
    have h2 : C.gates.length * (2 * B + 10) ≤ B * (2 * B + 10) := Nat.mul_le_mul_right _ hs; omega
  have houtB := hwireB C.output hWF.1
  unfold encInterpCircuit; rw [List.length_append, List.length_append, encNat_length]; omega

private theorem encFixedHazard_sat_len {n : Nat} (φ : GJS3SAT n) {L : Nat}
    (hn : n + 1 ≤ L) (hm : φ.length + 1 ≤ L) :
    (encFixedHazardInst (satToFixedHazardCircuit φ) (fun _ => .unk)).length ≤
      80 * (L + 1) ^ 2 := by
  have hspec := satToFixedHazardCircuit_spec φ
  have hc := encInterpCircuit_len_le (satToFixedHazardCircuit φ) hspec.1
    (by omega : n + 1 ≤ 4 * L) (by rw [hspec.2.1]; omega : (satToFixedHazardCircuit φ).size ≤ 4 * L)
  have hvecB := encK3Vec_length (fun _ : Fin (n + 1) => K3.unk)
  unfold encFixedHazardInst; rw [List.length_append, hvecB]; nlinarith

private theorem dec3SAT_length_bounds {x : Word} {n : Nat} {φ : GJS3SAT n}
    (hx : dec3SAT x = some ⟨n, φ⟩) : n + 1 ≤ x.length ∧ φ.length + 1 ≤ x.length := by
  have hdecLit : ∀ u l r, PNP.GJS76PlanarAndDegreeGraphCore.decRawLit u = some (l, r) → r.length + 1 ≤ u.length := by
    rintro (_ | ⟨b, bs⟩) l r hl
    · cases hl
    · simp only [PNP.GJS76PlanarAndDegreeGraphCore.decRawLit] at hl
      cases hd : decNat bs with
      | none => simp [hd] at hl
      | some p => simp only [hd, Option.some.injEq, Prod.mk.injEq] at hl
                  have := decNat_len bs p.1 p.2 hd; cases hl.2; simp only [List.length_cons]; omega
  have hdec3C : ∀ u c r, PNP.GJS76PlanarAndDegreeGraphCore.decRaw3Clause u = some (c, r) →
      r.length + 1 ≤ u.length := fun u c r hc => by
    unfold PNP.GJS76PlanarAndDegreeGraphCore.decRaw3Clause at hc
    cases h1 : PNP.GJS76PlanarAndDegreeGraphCore.decRawLit u with
    | none => simp [h1] at hc
    | some p1 =>
      cases h2 : PNP.GJS76PlanarAndDegreeGraphCore.decRawLit p1.2 with
      | none => simp [h1, h2] at hc
      | some p2 =>
        cases h3 : PNP.GJS76PlanarAndDegreeGraphCore.decRawLit p2.2 with
        | none => simp [h1, h2, h3] at hc
        | some p3 => simp only [h1, h2, h3, Option.some.injEq, Prod.mk.injEq] at hc
                     have := hdecLit _ _ _ h1; have := hdecLit _ _ _ h2; have := hdecLit _ _ _ h3
                     cases hc.2; omega
  have hdecListLen : ∀ (k : Nat) u xs r,
      PNP.Fortune79.decListN PNP.GJS76PlanarAndDegreeGraphCore.decRaw3Clause k u = some (xs, r) →
        xs.length = k := by
    intro k; induction k with
    | zero => intro u xs r hk; simp only [PNP.Fortune79.decListN, Option.some.injEq, Prod.mk.injEq] at hk
              rw [← hk.1]; rfl
    | succ k ih =>
      intro u xs r hk; simp only [PNP.Fortune79.decListN] at hk
      cases h1 : PNP.GJS76PlanarAndDegreeGraphCore.decRaw3Clause u with
      | none => simp [h1] at hk
      | some p1 =>
        cases h2 : PNP.Fortune79.decListN PNP.GJS76PlanarAndDegreeGraphCore.decRaw3Clause k p1.2 with
        | none => simp [h1, h2] at hk
        | some p2 => simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at hk; rw [← hk.1]; simp [ih _ _ _ h2]
  unfold dec3SAT at hx
  cases h1 : decNat x with
  | none => simp [h1] at hx
  | some p =>
    rcases p with ⟨n', r₁⟩; simp only [h1] at hx
    cases h2 : decList PNP.GJS76PlanarAndDegreeGraphCore.decRaw3Clause r₁ with
    | none => simp [h2] at hx
    | some q =>
      rcases q with ⟨cs, _ | _⟩
      · simp only [h2] at hx; split_ifs at hx
        simp only [Option.some.injEq, Sigma.mk.inj_iff] at hx; obtain ⟨rfl, hφ⟩ := hx
        have hlenφ : cs.length = φ.length := by simpa using congrArg List.length (eq_of_heq hφ)
        unfold decList at h2
        cases hlen_r1 : decNat r₁ with
        | none => simp [hlen_r1] at h2
        | some p_len => simp only [hlen_r1] at h2; have hcs_k := hdecListLen p_len.1 p_len.2 cs [] h2
                        have := decNat_len x n' r₁ h1; have := decNat_len r₁ p_len.1 p_len.2 hlen_r1; omega
      · simp [h2] at hx

private def snocAssign {n : Nat} (a : Assignment n) (b : Bool) : Assignment (n + 1) :=
  fun i => if h : i.val < n then a ⟨i.val, h⟩ else b

/-- **NP-Completeness of `NoFixedHazard` (`threeSAT_to_noFixedHazard_red`):**
Polynomial-time many-one reduction `3-SAT ≤_m^p NoFixedHazard` (hence `FixedHazard` is
`coNP`-complete on valid instances, Komarath–Saurabh, *Inf. Process. Lett.* 2020,
`doi:10.1016/j.ipl.2020.105980`). -/
noncomputable def threeSAT_to_noFixedHazard_red :
    PolyManyOneRed threeSATLang noFixedHazardLang where
  map w := match dec3SAT w with
    | some ⟨_, φ⟩ => encFixedHazardInst (satToFixedHazardCircuit φ) (fun _ => .unk)
    | none => []
  lenBound := ⟨80, 2⟩
  timeBound := ⟨160, 2⟩
  map_len_le x := by
    cases hx : dec3SAT x with
    | none => simp [PolyBound.eval]
    | some s =>
        have h := dec3SAT_length_bounds hx
        exact (encFixedHazard_sat_len s.2 h.1 h.2).trans (by simp [PolyBound.eval])
  correct x := by
    cases hx : dec3SAT x with
    | none => simp [threeSATLang, noFixedHazardLang, hx, decFixedHazardInst, decInterpCircuitWithRest, decNat]
    | some s =>
        rcases s with ⟨n, φ⟩; have hspec := satToFixedHazardCircuit_spec φ
        have hwfB : isWellFormedBool (satToFixedHazardCircuit φ) = true := (isWellFormedBool_eq_true_iff _).mpr hspec.1
        rw [show threeSATLang x = @decide (IsSat3SAT φ) (Classical.propDecidable _) by simp [threeSATLang, hx],
          show noFixedHazardLang (encFixedHazardInst (satToFixedHazardCircuit φ) (fun _ => .unk)) =
            @decide (¬ HasHazardAt (satToFixedHazardCircuit φ) (fun _ => .unk)) (Classical.propDecidable _) by
            simp [noFixedHazardLang, decFixedHazardInst_enc, hwfB]]
        apply Bool.eq_iff_iff.mpr
        rw [@decide_eq_true_eq _ (Classical.propDecidable _), @decide_eq_true_eq _ (Classical.propDecidable _)]
        constructor
        · rintro ⟨a, ha⟩ ⟨_, hbad⟩
          have hT : (satToFixedHazardCircuit φ).eval (snocAssign a true) = true := by
            rw [hspec.2.2.2, show (fun i : Fin n => snocAssign a true ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = a from
              funext fun i => by simp [snocAssign, i.isLt]]
            simp only [snocAssign, lt_self_iff_false, ↓reduceDIte, Bool.and_true, List.all_eq_true]; exact ha
          have hF : (satToFixedHazardCircuit φ).eval (snocAssign a false) = false := by
            rw [hspec.2.2.2]; simp [snocAssign]
          have heq := (hasHazardAt_iff_const (satToFixedHazardCircuit φ) (fun _ => .unk)).mp ⟨‹_›, hbad⟩
          have hsame := heq.2 (snocAssign a true) (snocAssign a false) (fun _ => rfl) (fun _ => rfl)
          rw [hT, hF] at hsame; cases hsame
        · intro hno; by_contra hunsat; apply hno; refine ⟨fun hunk => ?_, hspec.2.2.1⟩
          obtain ⟨⟨a, _, hfa⟩, _⟩ := (hazardExt_eq_unk_iff _ _).mp hunk
          rw [hspec.2.2.2, Bool.and_eq_true, List.all_eq_true] at hfa; exact hunsat ⟨_, hfa.1⟩

private def fixedHazardYesCircuit : InterpCircuit 1 :=
  { gates := [.and (.lit 0 true) (.lit 0 false)], output := .gate 0 }

private theorem fixedHazardYesCircuit_spec :
    isWellFormedBool fixedHazardYesCircuit = true ∧ HasHazardAt fixedHazardYesCircuit (fun _ => .unk) := by
  refine ⟨rfl, fun hunk => ?_, rfl⟩
  obtain ⟨⟨a, _, ha⟩, _⟩ := (hazardExt_eq_unk_iff _ _).mp hunk
  cases hai : a 0 <;> (have hfn : a = fun _ => _ := funext fun i => Fin.eq_zero i ▸ hai; rw [hfn] at ha; cases ha)

/-- **coNP-Hardness of `FixedHazard` (`threeUNSAT_to_fixedHazard_red`):**
Polynomial-time many-one reduction `(3-SAT)ᶜ ≤_m^p FixedHazard`. -/
noncomputable def threeUNSAT_to_fixedHazard_red :
    PolyManyOneRed (langCompl threeSATLang) fixedHazardLang where
  map w := match dec3SAT w with
    | some ⟨_, φ⟩ => encFixedHazardInst (satToFixedHazardCircuit φ) (fun _ => .unk)
    | none => encFixedHazardInst fixedHazardYesCircuit (fun _ => .unk)
  lenBound := ⟨80 + (encFixedHazardInst fixedHazardYesCircuit (fun _ => .unk)).length, 2⟩
  timeBound := ⟨200, 2⟩
  map_len_le x := by
    cases hx : dec3SAT x with
    | none =>
        simp only [PolyBound.eval]
        exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
          (Nat.mul_le_mul_right _ (Nat.le_add_left _ 80))
    | some s =>
        have hlen := dec3SAT_length_bounds hx; simp only [PolyBound.eval]
        exact (encFixedHazard_sat_len s.2 hlen.1 hlen.2).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  correct x := by
    dsimp only [langCompl]; cases hx : dec3SAT x with
    | none =>
        obtain ⟨hwf, hhaz⟩ := fixedHazardYesCircuit_spec
        rw [show threeSATLang x = false by simp [threeSATLang, hx], show fixedHazardLang _ = true by
          simp only [fixedHazardLang, decFixedHazardInst_enc, hwf, ↓reduceIte]
          exact (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr hhaz]; rfl
    | some s =>
        have h := threeSAT_to_noFixedHazard_red.correct x
        have hwfB : isWellFormedBool (satToFixedHazardCircuit s.2) = true :=
          (isWellFormedBool_eq_true_iff _).mpr (satToFixedHazardCircuit_spec s.2).1
        have hno : noFixedHazardLang (threeSAT_to_noFixedHazard_red.map x) =
            !(fixedHazardLang (threeSAT_to_noFixedHazard_red.map x)) := by
          dsimp only [threeSAT_to_noFixedHazard_red]; rw [hx]
          simp only [noFixedHazardLang, fixedHazardLang, decFixedHazardInst_enc, hwfB, ↓reduceIte]
          by_cases hhaz : HasHazardAt (satToFixedHazardCircuit s.2) (fun _ => .unk) <;> simp [hhaz]
        dsimp only [threeSAT_to_noFixedHazard_red] at h hno; rw [hx] at h hno; rw [h, hno, Bool.not_not]

/-- Count of `.unk` entries in a ternary vector `x : Fin n → K3`. -/
def unkCount {n : Nat} (x : Fin n → K3) : Nat :=
  ((List.finRange n).filter fun i => decide (x i = .unk)).length

/-- Ternary input obtained by flipping coordinate `i` of Boolean assignment `a` to `.unk`. -/
def singleUnkVec {n : Nat} (a : Assignment n) (i : Fin n) : Fin n → K3 :=
  fun j => if j = i then .unk else K3.ofBool (a j)

/-- A `1`-bit hazard witness exists for `C` iff `C` has a hazard on some `singleUnkVec a i`. -/
def HasOneBitHazard {n : Nat} (C : InterpCircuit n) : Prop :=
  ∃ (a : Assignment n) (i : Fin n), HasHazardAt C (singleUnkVec a i)

/-- **1-Bit Hazard Language (`oneBitHazardLang`):** accepts well-formed `C : InterpCircuit n`
iff `C` has a single-variable transition hazard (`NP`-complete). -/
noncomputable def oneBitHazardLang (w : Word) : Bool :=
  match decInterpCircuit w with
  | some ⟨_, C⟩ =>
      if isWellFormedBool C then
        @decide (HasOneBitHazard C) (Classical.propDecidable _)
      else false
  | none => false

/-- **Bounded `k`-Bit Hazard Language (`kBitHazardLang k`):** accepts well-formed `C` iff `C`
has a hazard at some ternary input with at most `k` `.unk` entries (`∈ NP` for every fixed `k`). -/
noncomputable def kBitHazardLang (k : Nat) (w : Word) : Bool :=
  match decInterpCircuit w with
  | some ⟨_, C⟩ =>
      if isWellFormedBool C then
        @decide (∃ x : Fin _ → K3, unkCount x ≤ k ∧ HasHazardAt C x)
          (Classical.propDecidable _)
      else false
  | none => false

/-- Exact `NPVerifier` for `oneBitHazardLang` (`1-Hazard ∈ NP`): witness `(a, i)` verifies in
polynomial time by comparing `C.eval a` with `C.eval (Function.update a i (!a i))`. -/
def oneBitHazard_npVerifier : NPVerifier oneBitHazardLang where
  verify w cert :=
    match decInterpCircuit w with
    | some ⟨n, C⟩ =>
        if isWellFormedBool C then
          let a := decodeBoolAssign n cert
          match decNat (cert.drop n) with
          | some (iv, []) =>
              if hiv : iv < n then
                let i : Fin n := ⟨iv, hiv⟩
                let x := singleUnkVec a i
                (interpCircuitEvalK3 C x == .unk) &&
                  (C.eval a == C.eval (Function.update a i (!a i)))
              else false
          | _ => false
        else false
    | none => false
  certLen := ⟨2, 1⟩
  timeBound := ⟨16, 3⟩
  correct w := by
    cases hw : decInterpCircuit w with
    | none => simp [oneBitHazardLang, hw]
    | some p =>
        rcases p with ⟨n, C⟩
        have hn := decInterpCircuit_n_le hw
        cases hwf : isWellFormedBool C with
        | false => simp [oneBitHazardLang, hw, hwf]
        | true =>
            have hlang : oneBitHazardLang w = true ↔ HasOneBitHazard C := by
              simp only [oneBitHazardLang, hw, hwf, ↓reduceIte]
              exact (@decide_eq_true_eq _ (Classical.propDecidable _)).to_iff
            rw [hlang]
            have hres_iff : ∀ (a : Assignment n) (i : Fin n) (b : Assignment n),
                ResolvesVec (singleUnkVec a i) b ↔ b = a ∨ b = Function.update a i (!a i) := fun a i b => by
              constructor
              · intro hb
                have hne : ∀ j, j ≠ i → b j = a j := fun j hj => by
                  symm; simpa [singleUnkVec, hj, K3.resolves_ofBool] using hb j
                by_cases hbi : b i = a i
                · left; funext j; by_cases hji : j = i <;> [exact hji ▸ hbi; exact hne j hji]
                · right; funext j; by_cases hji : j = i
                  · subst hji; simp only [Function.update, ↓reduceDIte]
                    cases ha : a j <;> cases hbj : b j <;> simp_all
                  · simp only [Function.update, hji, ↓reduceDIte]; exact hne j hji
              · rintro (rfl | rfl) j <;> by_cases hji : j = i
                · simp [singleUnkVec, hji, K3.resolves]
                · simp only [singleUnkVec, hji, ↓reduceIte, K3.resolves]; cases b j <;> rfl
                · simp [singleUnkVec, hji, K3.resolves]
                · simp only [singleUnkVec, hji, ↓reduceIte, Function.update, ↓reduceDIte, K3.resolves]
                  cases a j <;> rfl
            constructor
            · rintro ⟨a, i, hhaz⟩; obtain ⟨hk, hconst⟩ := (hasHazardAt_iff_const C _).mp hhaz
              refine ⟨encodeBoolAssign n a ++ encNat i.val, ?_, ?_⟩
              · simp only [List.length_append, encodeBoolAssign_length, encNat_length, PolyBound.eval, Nat.pow_one]
                have := i.isLt; omega
              · have hd := drop_encodeBoolAssign_append a (encNat i.val)
                have hdn : decNat (encNat i.val) = some (i.val, []) := by simpa using decNat_encNat_append i.val []
                dsimp only; rw [hwf]; simp only [↓reduceIte, hd, hdn, i.isLt, ↓reduceDIte,
                  decodeBoolAssign_encode_append, hk, beq_self_eq_true, Bool.true_and, beq_iff_eq]
                exact hconst a _ ((hres_iff a i a).mpr (Or.inl rfl)) ((hres_iff a i _).mpr (Or.inr rfl))
            · rintro ⟨cert, _, hcer⟩; dsimp only at hcer; rw [hwf] at hcer; simp only [↓reduceIte] at hcer
              cases hd : decNat (cert.drop n) with
              | none => simp [hd] at hcer
              | some q =>
                  rcases q with ⟨iv, _ | _⟩
                  · simp only [hd] at hcer; split_ifs at hcer with hiv
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcer
                    refine ⟨decodeBoolAssign n cert, ⟨iv, hiv⟩,
                      (hasHazardAt_iff_const C _).mpr ⟨hcer.1, fun b₁ b₂ h1 h2 => ?_⟩⟩
                    rcases (hres_iff _ ⟨iv, hiv⟩ b₁).mp h1 with rfl | rfl <;>
                      rcases (hres_iff _ ⟨iv, hiv⟩ b₂).mp h2 with rfl | rfl <;>
                      first | rfl | exact hcer.2 | exact hcer.2.symm
                  · simp [hd] at hcer

private def hasCompLits {n : Nat} (cl : GenClause n) : Bool :=
  cl.any fun ℓ => cl.any fun ℓ' => decide (ℓ.var = ℓ'.var ∧ ℓ.neg = !ℓ'.neg)

private theorem evalGenClause_of_hasCompLits {n : Nat} {cl : GenClause n}
    (hc : hasCompLits cl = true) (a : Assignment n) : evalGenClause a cl = true := by
  simp only [hasCompLits, List.any_eq_true, decide_eq_true_eq] at hc
  obtain ⟨ℓ, hℓ, ℓ', hℓ', hv, hn⟩ := hc
  simp only [evalGenClause, List.any_eq_true]
  by_cases ha : evalGJS2Lit a ℓ = true
  · exact ⟨ℓ, hℓ, ha⟩
  · refine ⟨ℓ', hℓ', ?_⟩
    simp only [evalGJS2Lit, ← hv, hn] at ha ⊢
    cases hneg : ℓ'.neg <;> cases a ℓ'.var <;> simp_all

private def resolventsOnVar {n : Nat} (c₁ c₂ : GenClause n) (v : Fin n) : List (GenClause n) :=
  if c₁.any (fun ℓ => decide (ℓ.var = v ∧ ℓ.neg = false)) &&
     c₂.any (fun ℓ => decide (ℓ.var = v ∧ ℓ.neg = true)) then
    let r := c₁.filter (fun ℓ => decide (ℓ.var ≠ v)) ++ c₂.filter (fun ℓ => decide (ℓ.var ≠ v))
    if hasCompLits r then [] else [r]
  else []

private def oneBitClean3SAT {n : Nat} (φ : GJS3SAT n) : List (GenClause n) :=
  let base := (φ.map clause3ToGen).filter (fun cl => !hasCompLits cl)
  let res := base.flatMap fun c₁ =>
    (c₁.filter fun ℓ => !ℓ.neg).flatMap fun ℓ =>
      base.flatMap fun c₂ => resolventsOnVar c₁ c₂ ℓ.var
  base ++ res

private theorem oneBitClean3SAT_eval {n : Nat} (φ : GJS3SAT n) (a : Assignment n) :
    (oneBitClean3SAT φ).all (evalGenClause a) = φ.all (evalGJS3Clause a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro hall c hc
    have hc' : clause3ToGen c ∈ (φ.map clause3ToGen) := List.mem_map.mpr ⟨c, hc, rfl⟩
    by_cases hcomp : hasCompLits (clause3ToGen c) = true
    · rw [← evalGenClause_clause3ToGen]; exact evalGenClause_of_hasCompLits hcomp a
    · have hmem : clause3ToGen c ∈ oneBitClean3SAT φ :=
        List.mem_append_left _ (List.mem_filter.mpr ⟨hc', by simp [hcomp]⟩)
      rw [← evalGenClause_clause3ToGen]; exact hall _ hmem
  · intro hall cl hcl
    dsimp only [oneBitClean3SAT] at hcl
    rcases List.mem_append.mp hcl with hbase | hres
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hbase).1
      rw [evalGenClause_clause3ToGen]; exact hall c hc
    · simp only [List.mem_flatMap] at hres
      obtain ⟨c₁, hc₁, ℓ₀, _, c₂, hc₂, hrv⟩ := hres
      set v := ℓ₀.var
      dsimp only [resolventsOnVar] at hrv
      split_ifs at hrv with hcond hcomp
      · cases hrv
      · simp only [List.mem_singleton] at hrv
        subst hrv
        obtain ⟨c₁', hc₁', rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc₁).1
        obtain ⟨c₂', hc₂', rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc₂).1
        have he1 := (evalGenClause_clause3ToGen a c₁').trans (hall c₁' hc₁')
        have he2 := (evalGenClause_clause3ToGen a c₂').trans (hall c₂' hc₂')
        cases hav : a v
        · simp only [evalGenClause, List.any_eq_true, List.mem_append, List.mem_filter,
            decide_eq_true_eq] at he1 ⊢
          obtain ⟨ℓ, hℓ, heℓ⟩ := he1
          have hne : ℓ.var ≠ v := by
            intro heqv
            rw [evalGJS2Lit, heqv, hav] at heℓ
            cases hneg : ℓ.neg
            · simp [hneg] at heℓ
            · simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hcond
              obtain ⟨ℓ₁, hℓ₁, hv₁, hn₁⟩ := hcond.1
              have hcomp1 : hasCompLits (clause3ToGen c₁') = true := by
                simp only [hasCompLits, List.any_eq_true, decide_eq_true_eq]
                exact ⟨ℓ₁, hℓ₁, ℓ, hℓ, hv₁.trans heqv.symm, by simp [hn₁, hneg]⟩
              have hc1_not := (List.mem_filter.mp hc₁).2
              simp [hcomp1] at hc1_not
          exact ⟨ℓ, Or.inl ⟨hℓ, hne⟩, heℓ⟩
        · simp only [evalGenClause, List.any_eq_true, List.mem_append, List.mem_filter,
            decide_eq_true_eq] at he2 ⊢
          obtain ⟨ℓ, hℓ, heℓ⟩ := he2
          have hne : ℓ.var ≠ v := by
            intro heqv
            rw [evalGJS2Lit, heqv, hav] at heℓ
            cases hneg : ℓ.neg
            · simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hcond
              obtain ⟨ℓ₂, hℓ₂, hv₂, hn₂⟩ := hcond.2
              have hcomp2 : hasCompLits (clause3ToGen c₂') = true := by
                simp only [hasCompLits, List.any_eq_true, decide_eq_true_eq]
                exact ⟨ℓ₂, hℓ₂, ℓ, hℓ, hv₂.trans heqv.symm, by simp [hn₂, hneg]⟩
              have hc2_not := (List.mem_filter.mp hc₂).2
              simp [hcomp2] at hc2_not
            · simp [hneg] at heℓ
          exact ⟨ℓ, Or.inr ⟨hℓ, hne⟩, heℓ⟩
      · cases hrv

private theorem oneBitClean3SAT_no_comp {n : Nat} (φ : GJS3SAT n) :
    ∀ cl ∈ oneBitClean3SAT φ, hasCompLits cl = false := by
  intro cl hcl
  dsimp only [oneBitClean3SAT] at hcl
  rcases List.mem_append.mp hcl with hbase | hres
  · simpa using (List.mem_filter.mp hbase).2
  · simp only [List.mem_flatMap] at hres
    obtain ⟨c₁, _, ℓ₀, _, c₂, _, hrv⟩ := hres
    dsimp only [resolventsOnVar] at hrv
    split_ifs at hrv with _ hcomp
    · cases hrv
    · simp only [List.mem_singleton] at hrv
      subst hrv; exact Bool.eq_false_iff.mpr hcomp
    · cases hrv

private theorem oneBitClean3SAT_k3_singleUnk {n : Nat} (φ : GJS3SAT n)
    (a : Assignment n) (v : Fin n) :
    let x := singleUnkVec a v
    let cnf := oneBitClean3SAT φ
    let k3val := cnf.foldr (fun cl acc => K3.and (evalGenClauseK3 x cl) acc) .one
    let b0 := φ.all (evalGJS3Clause (Function.update a v false))
    let b1 := φ.all (evalGJS3Clause (Function.update a v true))
    k3val = k3Consensus (K3.ofBool b0) (K3.ofBool b1) := by
  intro x cnf k3val b0 b1
  have hb0 : b0 = cnf.all (evalGenClause (Function.update a v false)) :=
    (oneBitClean3SAT_eval φ _).symm
  have hb1 : b1 = cnf.all (evalGenClause (Function.update a v true)) :=
    (oneBitClean3SAT_eval φ _).symm
  have hfold_one : ∀ ls : List (GenClause n),
      ls.foldr (fun cl acc => K3.and (evalGenClauseK3 x cl) acc) .one = .one ↔
        ∀ cl ∈ ls, evalGenClauseK3 x cl = .one := fun ls => by
    induction ls <;> simp_all [K3.and_eq_one_iff]
  have hfold_zero : ∀ ls : List (GenClause n),
      ls.foldr (fun cl acc => K3.and (evalGenClauseK3 x cl) acc) .one = .zero ↔
        ∃ cl ∈ ls, evalGenClauseK3 x cl = .zero := fun ls => by
    induction ls <;> simp_all [K3.and_eq_zero_iff]
  have hlit_eval : ∀ (ℓ : GJS2Lit n) (b : Bool), ℓ.var ≠ v →
      ((if ℓ.neg then (x ℓ.var).not else x ℓ.var) = K3.ofBool (evalGJS2Lit (Function.update a v b) ℓ)) :=
    fun ℓ b hne => by
      dsimp only [x, singleUnkVec, evalGJS2Lit, Function.update]; simp only [hne, ↓reduceIte, ↓reduceDIte]
      cases ℓ.neg <;> cases a ℓ.var <;> rfl
  have hk_sound : ∀ b : Bool,
      K3.InfoLe k3val (K3.ofBool (cnf.all (evalGenClause (Function.update a v b)))) := fun b => by
    have hx_le : InfoLeVec x (fun i => K3.ofBool (Function.update a v b i)) := fun i => by
      by_cases hi : i = v
      · subst hi; simp [x, singleUnkVec, K3.InfoLe]
      · simp [x, singleUnkVec, K3.InfoLe, hi, Function.update]
    have hmono_cl : ∀ cl : GenClause n,
        K3.InfoLe (evalGenClauseK3 x cl) (K3.ofBool (evalGenClause (Function.update a v b) cl)) := fun cl => by
      rw [← evalGenClauseK3_ofBool]; induction cl with
      | nil => exact K3.infoLe_refl .zero
      | cons ℓ ls ih =>
          apply K3.or_infoMono _ ih
          by_cases hneg : ℓ.neg <;> [simp only [hneg, ↓reduceIte]; simp only [hneg, Bool.false_eq_true, ↓reduceIte]]
          · exact K3.not_infoMono (hx_le ℓ.var)
          · exact hx_le ℓ.var
    have hfold_le : ∀ ls : List (GenClause n),
        K3.InfoLe (ls.foldr (fun cl acc => K3.and (evalGenClauseK3 x cl) acc) .one)
          (K3.ofBool (ls.all (evalGenClause (Function.update a v b)))) := fun ls => by
      induction ls with
      | nil => exact K3.infoLe_refl .one
      | cons cl ls ih => simp_all [List.foldr_cons, List.all_cons, ← K3.and_ofBool, K3.and_infoMono]
    exact hfold_le cnf
  cases h0 : b0 <;> cases h1 : b1
  · have hc_false : ∀ b : Bool, φ.all (evalGJS3Clause (Function.update a v b)) = false →
        ∃ c ∈ (φ.map clause3ToGen).filter (fun cl => !hasCompLits cl),
          evalGenClause (Function.update a v b) c = false := fun b hfb => by
      obtain ⟨c, hc, hce⟩ := List.all_eq_false.mp hfb
      have hce' : evalGJS3Clause (Function.update a v b) c = false := Bool.eq_false_iff.mpr hce
      have hnc : hasCompLits (clause3ToGen c) = false := by
        cases hcomp : hasCompLits (clause3ToGen c) with
        | false => rfl
        | true => have ht := evalGenClause_of_hasCompLits hcomp (Function.update a v b)
                  rw [evalGenClause_clause3ToGen, hce'] at ht; cases ht
      exact ⟨clause3ToGen c, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨c, hc, rfl⟩, by simp [hnc]⟩,
        by rw [evalGenClause_clause3ToGen]; exact hce'⟩
    obtain ⟨c₀, hc₀_mem, hc₀_ev⟩ := hc_false false h0; obtain ⟨c₁, hc₁_mem, hc₁_ev⟩ := hc_false true h1
    simp only [evalGenClause, List.any_eq_false, Bool.not_eq_true] at hc₀_ev hc₁_ev
    suffices hex : ∃ cl ∈ cnf, evalGenClauseK3 x cl = .zero from (hfold_zero cnf).mpr hex
    by_cases hv0 : c₀.any (fun ℓ => decide (ℓ.var = v ∧ ℓ.neg = false)) = false
    · refine ⟨c₀, List.mem_append_left _ hc₀_mem, (evalGenClauseK3_eq_zero_iff x c₀).mpr fun ℓ hℓ => ?_⟩
      have hne : ℓ.var ≠ v := fun heq => by
        have hfl := hc₀_ev ℓ hℓ; simp only [evalGJS2Lit, heq, Function.update, ↓reduceDIte] at hfl
        cases hneg : ℓ.neg <;> [exact (List.any_eq_false.mp hv0 ℓ hℓ) (decide_eq_true ⟨heq, hneg⟩); simp [hneg] at hfl]
      rw [hlit_eval ℓ false hne, hc₀_ev ℓ hℓ]; rfl
    · by_cases hv1 : c₁.any (fun ℓ => decide (ℓ.var = v ∧ ℓ.neg = true)) = false
      · refine ⟨c₁, List.mem_append_left _ hc₁_mem, (evalGenClauseK3_eq_zero_iff x c₁).mpr fun ℓ hℓ => ?_⟩
        have hne : ℓ.var ≠ v := fun heq => by
          have hfl := hc₁_ev ℓ hℓ; simp only [evalGJS2Lit, heq, Function.update, ↓reduceDIte] at hfl
          cases hneg : ℓ.neg <;>
            [simp [hneg] at hfl; exact (List.any_eq_false.mp hv1 ℓ hℓ) (decide_eq_true ⟨heq, hneg⟩)]
        rw [hlit_eval ℓ true hne, hc₁_ev ℓ hℓ]; rfl
      · have hv0T : c₀.any (fun ℓ => decide (ℓ.var = v ∧ ℓ.neg = false)) = true := Bool.eq_true_of_not_eq_false hv0
        have hv1T : c₁.any (fun ℓ => decide (ℓ.var = v ∧ ℓ.neg = true)) = true := Bool.eq_true_of_not_eq_false hv1
        let r := c₀.filter (fun ℓ => decide (ℓ.var ≠ v)) ++ c₁.filter (fun ℓ => decide (ℓ.var ≠ v))
        have hr_ev : ∀ ℓ ∈ r, evalGJS2Lit a ℓ = false := fun ℓ hℓ => by
          rcases List.mem_append.mp hℓ with h1' | h2'
          · obtain ⟨hm1, hn1⟩ := List.mem_filter.mp h1'
            simpa [evalGJS2Lit, Function.update, of_decide_eq_true hn1] using hc₀_ev ℓ hm1
          · obtain ⟨hm2, hn2⟩ := List.mem_filter.mp h2'
            simpa [evalGJS2Lit, Function.update, of_decide_eq_true hn2] using hc₁_ev ℓ hm2
        have hr_nc : hasCompLits r = false := by
          cases hcomp : hasCompLits r with
          | false => rfl
          | true => obtain ⟨ℓ, hℓ, htrue⟩ := List.any_eq_true.mp (evalGenClause_of_hasCompLits hcomp a)
                    rw [hr_ev ℓ hℓ] at htrue; cases htrue
        have hr_mem : r ∈ cnf := by
          obtain ⟨ℓ₀, hℓ₀m, hℓ₀d⟩ := List.any_eq_true.mp hv0T; obtain ⟨hℓ₀v, hℓ₀n⟩ := of_decide_eq_true hℓ₀d
          apply List.mem_append_right; rw [List.mem_flatMap]
          refine ⟨c₀, hc₀_mem, List.mem_flatMap.mpr ⟨ℓ₀, List.mem_filter.mpr ⟨hℓ₀m, by simp [hℓ₀n]⟩,
            List.mem_flatMap.mpr ⟨c₁, hc₁_mem, ?_⟩⟩⟩
          dsimp only [resolventsOnVar]; rw [hℓ₀v, hv0T, hv1T]; simp only [Bool.and_self, ↓reduceIte]
          rw [show (c₀.filter (fun ℓ => decide (ℓ.var ≠ v)) ++ c₁.filter (fun ℓ => decide (ℓ.var ≠ v))) = r from rfl,
            hr_nc]; simp [r]
        refine ⟨r, hr_mem, (evalGenClauseK3_eq_zero_iff x r).mpr fun ℓ hℓ => ?_⟩
        have hne : ℓ.var ≠ v := (List.mem_append.mp hℓ).elim
          (fun h => of_decide_eq_true (List.mem_filter.mp h).2)
          (fun h => of_decide_eq_true (List.mem_filter.mp h).2)
        rw [hlit_eval ℓ false hne]
        rcases List.mem_append.mp hℓ with h1' | h2'
        · rw [hc₀_ev ℓ (List.mem_filter.mp h1').1]; rfl
        · have heq : evalGJS2Lit (Function.update a v false) ℓ =
              evalGJS2Lit (Function.update a v true) ℓ := by simp [evalGJS2Lit, Function.update, hne]
          rw [heq, hc₁_ev ℓ (List.mem_filter.mp h2').1]; rfl
  · rcases hk_sound false with hk | hk <;> rcases hk_sound true with hk' | hk' <;>
      first | exact hk | exact hk' | (rw [← hb0, h0] at hk; rw [← hb1, h1] at hk'; rw [hk] at hk'; cases hk')
  · rcases hk_sound false with hk | hk <;> rcases hk_sound true with hk' | hk' <;>
      first | exact hk | exact hk' | (rw [← hb0, h0] at hk; rw [← hb1, h1] at hk'; rw [hk] at hk'; cases hk')
  · refine (hfold_one cnf).mpr fun cl hcl => ?_
    have hnc := oneBitClean3SAT_no_comp φ cl hcl
    have hs0 := List.all_eq_true.mp (hb0.symm ▸ h0) cl hcl
    have hs1 := List.all_eq_true.mp (hb1.symm ▸ h1) cl hcl
    rw [evalGenClauseK3_eq_one_iff]; by_contra hnone
    have hall_nz : ∀ ℓ ∈ cl, (if ℓ.neg then (x ℓ.var).not else x ℓ.var) ≠ .one :=
      fun ℓ hℓ heq => hnone ⟨ℓ, hℓ, heq⟩
    have hat : ∀ b, ∃ ℓ ∈ cl, ℓ.var = v ∧ evalGJS2Lit (Function.update a v b) ℓ = true := fun b => by
      have hsb : evalGenClause (Function.update a v b) cl = true := by cases b <;> [exact hs0; exact hs1]
      obtain ⟨ℓ, hℓ, hev⟩ := List.any_eq_true.mp hsb; refine ⟨ℓ, hℓ, ?_, hev⟩
      by_contra hne; have heq := hlit_eval ℓ b hne; rw [hev] at heq; exact hall_nz ℓ hℓ heq
    obtain ⟨ℓ₀, hℓ₀, hv₀, hev₀⟩ := hat false; obtain ⟨ℓ₁, hℓ₁, hv₁, hev₁⟩ := hat true
    have hn0 : ℓ₀.neg = true := by
      simp only [evalGJS2Lit, hv₀, Function.update, ↓reduceDIte] at hev₀; cases hneg : ℓ₀.neg <;> simp_all
    have hn1 : ℓ₁.neg = false := by
      simp only [evalGJS2Lit, hv₁, Function.update, ↓reduceDIte] at hev₁; cases hneg : ℓ₁.neg <;> simp_all
    have hcomp : hasCompLits cl = true := List.any_eq_true.mpr
      ⟨ℓ₀, hℓ₀, List.any_eq_true.mpr ⟨ℓ₁, hℓ₁, decide_eq_true ⟨hv₀.trans hv₁.symm, by simp [hn0, hn1]⟩⟩⟩
    rw [hcomp] at hnc; cases hnc

private def satToOneBitHazardFormula {n : Nat} (φ : GJS3SAT n) : DeMorganFormula (n + 1) :=
  let wn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  .and (cnfToFormula (oneBitClean3SAT φ)) (.or (.literal wn true) (.literal wn false))

-- Compile `oneBitClean3SAT φ` ∧ `(w ∨ ¬w)` into `InterpCircuit (n + 1)`.
private def satToOneBitHazardCircuit {n : Nat} (φ : GJS3SAT n) : InterpCircuit (n + 1) :=
  (satToOneBitHazardFormula φ).toDeMorganCircuit.toInterpCircuit

private theorem sum_flatMap_le {α β : Type} (xs : List α) (f : α → List β) (g : β → Nat)
    (B : Nat) (hB : ∀ x ∈ xs, ((f x).map g).sum ≤ B) :
    ((xs.flatMap f).map g).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons, Nat.succ_mul]
      have hx := hB x List.mem_cons_self; have hxs := ih fun y hy => hB y (List.mem_cons_of_mem _ hy)
      omega

private theorem satToOneBitHazardCircuit_spec {n : Nat} (φ : GJS3SAT n) :
    let C := satToOneBitHazardCircuit φ
    C.WellFormed ∧
    C.size ≤ 21 * (φ.length + φ.length ^ 2) + 2 ∧
    (∀ a : Assignment (n + 1),
      C.eval a = φ.all (evalGJS3Clause fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) ∧
    (HasOneBitHazard C ↔ IsSat3SAT φ) := by
  let cnf := oneBitClean3SAT φ
  let wn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  obtain ⟨hwfC, hszF, hevF, hk3F⟩ := (satToOneBitHazardFormula φ).toInterpCircuit_spec
  have hcnf := cnfToFormula_spec cnf
  have hsum_le : (cnf.map List.length).sum + cnf.length ≤ 21 * (φ.length + φ.length ^ 2) := by
    have hsum_eq : ∀ ls : List (GenClause n),
        (ls.map List.length).sum + ls.length = (ls.map fun r => r.length + 1).sum := fun ls => by
      induction ls with
      | nil => rfl
      | cons _ _ ih => simp [List.map_cons, List.sum_cons] at ih ⊢; omega
    rw [hsum_eq]; dsimp only [cnf, oneBitClean3SAT]; rw [List.map_append, List.sum_append]
    let base := (φ.map clause3ToGen).filter (fun cl => !hasCompLits cl)
    have hbase_len : base.length ≤ φ.length := (List.length_filter_le _ _).trans (by simp)
    have hbase_mem : ∀ cl ∈ base, cl.length = 3 := fun cl hcl => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hcl).1; rfl
    have hsum_base : (base.map fun r => r.length + 1).sum ≤ 4 * φ.length := by
      have hm_gen : ∀ ls : List (GenClause n), (∀ cl ∈ ls, cl.length = 3) →
          (ls.map List.length).sum = 3 * ls.length := fun ls hls => by
        induction ls with
        | nil => simp
        | cons l ls ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons,
              hls l List.mem_cons_self, ih fun c hc => hls c (List.mem_cons_of_mem _ hc)]; omega
      rw [← hsum_eq, hm_gen base hbase_mem]; omega
    have hsum_res : ((base.flatMap fun c₁ => (c₁.filter fun ℓ => !ℓ.neg).flatMap fun ℓ =>
        base.flatMap fun c₂ => resolventsOnVar c₁ c₂ ℓ.var).map fun r => r.length + 1).sum ≤
        21 * φ.length ^ 2 := by
      refine (sum_flatMap_le base _ _ (21 * φ.length) fun c₁ hc₁ => ?_).trans ?_
      · refine (sum_flatMap_le (c₁.filter fun ℓ => !ℓ.neg) _ _ (7 * φ.length) fun ℓ _ => ?_).trans ?_
        · refine (sum_flatMap_le base _ _ 7 fun c₂ hc₂ => ?_).trans ?_
          · dsimp only [resolventsOnVar]; split_ifs with hcond hcomp
            · simp
            · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
              have hl1 : (c₁.filter (fun ℓ' => decide (ℓ'.var ≠ ℓ.var))).length ≤ 3 :=
                (List.length_filter_le _ _).trans (Nat.le_of_eq (hbase_mem c₁ hc₁))
              have hl2 : (c₂.filter (fun ℓ' => decide (ℓ'.var ≠ ℓ.var))).length ≤ 3 :=
                (List.length_filter_le _ _).trans (Nat.le_of_eq (hbase_mem c₂ hc₂))
              rw [List.length_append]; omega
            · simp
          · exact Nat.mul_le_mul_right 7 hbase_len |>.trans (by rw [Nat.mul_comm])
        · have hfilt : (c₁.filter fun ℓ => !ℓ.neg).length ≤ 3 :=
            (List.length_filter_le _ _).trans (Nat.le_of_eq (hbase_mem c₁ hc₁))
          rw [show 21 * φ.length = 3 * (7 * φ.length) from by omega]
          exact Nat.mul_le_mul_right _ hfilt
      · exact (Nat.mul_le_mul_right _ hbase_len).trans (by rw [Nat.pow_two, Nat.mul_left_comm])
    exact (Nat.add_le_add hsum_base hsum_res).trans (by omega)
  have hszC : (satToOneBitHazardCircuit φ).size ≤ 21 * (φ.length + φ.length ^ 2) + 2 := by
    dsimp only [satToOneBitHazardCircuit]; rw [hszF]
    dsimp only [satToOneBitHazardFormula, DeMorganFormula.gateCount]; rw [hcnf.1]; omega
  have hevalC : ∀ a : Assignment (n + 1),
      (satToOneBitHazardCircuit φ).eval a =
        φ.all (evalGJS3Clause fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := fun a => by
    dsimp only [satToOneBitHazardCircuit]; rw [hevF]; dsimp only [satToOneBitHazardFormula, DeMorganFormula.eval]
    rw [hcnf.2.1 a, oneBitClean3SAT_eval]; cases a wn <;> simp
  have hevalK3 : ∀ x : Fin (n + 1) → K3,
      interpCircuitEvalK3 (satToOneBitHazardCircuit φ) x =
        K3.and (cnf.foldr (fun cl acc => K3.and (evalGenClauseK3
          (fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) cl) acc) .one)
          (K3.or (x wn) (x wn).not) := fun x => by
    dsimp only [satToOneBitHazardCircuit]; rw [hk3F]
    dsimp only [satToOneBitHazardFormula, DeMorganFormula.evalK3]; rw [hcnf.2.2 x]; rfl
  refine ⟨hwfC, hszC, hevalC, ?_⟩
  constructor
  · rintro ⟨a, i, hhaz⟩
    obtain ⟨hk, hconst⟩ := (hasHazardAt_iff_const _ _).mp hhaz
    rw [hevalK3] at hk
    by_cases hiw : i = wn
    · subst hiw
      let a₀ : Assignment n := fun j => a ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      have hx_sub : (fun j : Fin n => (singleUnkVec a wn) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
          fun j => K3.ofBool (a₀ j) := funext fun j => by
        have hne : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) ≠ wn := fun heq =>
          Nat.ne_of_lt j.isLt (by simpa [wn] using congrArg Fin.val heq)
        simp [singleUnkVec, hne, a₀]
      have hfold_bool : cnf.foldr (fun cl acc => K3.and (evalGenClauseK3
          (fun j => (singleUnkVec a wn) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) cl) acc) .one =
          K3.ofBool (φ.all (evalGJS3Clause a₀)) := by
        rw [hx_sub, foldr_evalGenClauseK3_ofBool a₀ cnf, oneBitClean3SAT_eval φ a₀]
      rw [hfold_bool] at hk
      cases hsat : φ.all (evalGJS3Clause a₀)
      · rw [hsat] at hk; simp [K3.ofBool, K3.and] at hk
      · exact ⟨a₀, List.all_eq_true.mp hsat⟩
    · have hiv : i.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) fun h => hiw (Fin.ext h)
      let i₀ : Fin n := ⟨i.val, hiv⟩; let a₀ : Assignment n := fun j => a ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      have hx_sub : (fun j : Fin n => (singleUnkVec a i) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
          singleUnkVec a₀ i₀ := funext fun j => by
        by_cases h2 : j = i₀
        · subst h2; have h1 : (⟨i₀.val, Nat.lt_succ_of_lt i₀.isLt⟩ : Fin (n + 1)) = i := Fin.ext rfl
          simp only [singleUnkVec, h1, ↓reduceIte]
        · have h1 : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) ≠ i := fun h =>
            h2 (Fin.ext (congrArg (Fin.val : Fin (n + 1) → Nat) h))
          simp only [singleUnkVec, a₀, h1, h2, ↓reduceIte]
      have hx_wn : K3.or (singleUnkVec a i wn) (singleUnkVec a i wn).not = .one := by
        have hne : wn ≠ i := Ne.symm hiw
        simp only [singleUnkVec, hne, ↓reduceIte]; cases a wn <;> rfl
      rw [hx_sub, hx_wn] at hk
      have hcon := oneBitClean3SAT_k3_singleUnk φ a₀ i₀
      change cnf.foldr (fun cl acc => K3.and (evalGenClauseK3
        (fun j => singleUnkVec a₀ i₀ j) cl) acc) .one =
        k3Consensus (K3.ofBool (φ.all (evalGJS3Clause (Function.update a₀ i₀ false))))
          (K3.ofBool (φ.all (evalGJS3Clause (Function.update a₀ i₀ true)))) at hcon
      rw [hcon] at hk
      cases hfa : φ.all (evalGJS3Clause (Function.update a₀ i₀ false))
      · cases hfb : φ.all (evalGJS3Clause (Function.update a₀ i₀ true))
        · rw [hfa, hfb] at hk; simp [k3Consensus, K3.ofBool, K3.and] at hk
        · exact ⟨Function.update a₀ i₀ true, List.all_eq_true.mp hfb⟩
      · exact ⟨Function.update a₀ i₀ false, List.all_eq_true.mp hfa⟩
  · rintro ⟨a₀, ha₀⟩
    let a : Assignment (n + 1) := snocAssign a₀ false
    refine ⟨a, wn, (hasHazardAt_iff_const _ _).mpr ⟨?_, ?_⟩⟩
    · rw [hevalK3]
      have hx_sub : (fun j : Fin n => (singleUnkVec a wn) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
          fun j => K3.ofBool (a₀ j) := funext fun j => by
        have hne : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) ≠ wn := fun heq =>
          Nat.ne_of_lt j.isLt (by simpa [wn] using congrArg Fin.val heq)
        simp [singleUnkVec, hne, a, snocAssign, j.isLt]
      have hfold_one : cnf.foldr (fun cl acc => K3.and (evalGenClauseK3
          (fun j => (singleUnkVec a wn) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) cl) acc) .one = .one := by
        rw [hx_sub, foldr_evalGenClauseK3_ofBool a₀ cnf, show cnf = oneBitClean3SAT φ from rfl,
          oneBitClean3SAT_eval, List.all_eq_true.mpr ha₀]; rfl
      rw [hfold_one]; simp [singleUnkVec, K3.not, K3.or, K3.and]
    · intro b₁ b₂ hb₁ hb₂
      have hb_eq : ∀ b : Assignment (n + 1), ResolvesVec (singleUnkVec a wn) b →
          (fun j : Fin n => b ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = a₀ := by
        intro b hb
        funext j
        have hne : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) ≠ wn := by
          intro heq; have hv := congrArg Fin.val heq; simp [wn] at hv; exact Nat.ne_of_lt j.isLt hv
        have hj := hb ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        simp only [singleUnkVec, hne, ↓reduceIte, K3.resolves_ofBool, decide_eq_true_eq,
          a, snocAssign, j.isLt, ↓reduceDIte] at hj
        exact hj.symm
      rw [hevalC, hevalC, hb_eq b₁ hb₁, hb_eq b₂ hb₂]

private theorem encOneBitHazard_sat_len {n : Nat} (φ : GJS3SAT n) {L : Nat}
    (hn : n + 1 ≤ L) (hm : φ.length + 1 ≤ L) :
    (encInterpCircuit (satToOneBitHazardCircuit φ)).length ≤ 10000 * (L + 1) ^ 4 := by
  have hspec := satToOneBitHazardCircuit_spec φ
  have hlenC : (satToOneBitHazardCircuit φ).size ≤ 44 * L ^ 2 := by
    have := hspec.2.1; nlinarith
  have h1 : n + 1 ≤ 44 * L ^ 2 := by nlinarith
  exact (encInterpCircuit_len_le (satToOneBitHazardCircuit φ) hspec.1 h1 hlenC).trans (by nlinarith)

/-- **NP-Completeness of `1-Bit Hazard` (`threeSAT_to_oneBitHazard_red`):**
Polynomial-time many-one reduction `3-SAT ≤_m^p oneBitHazardLang` (Komarath–Saurabh,
*Inf. Process. Lett.* 2020, `doi:10.1016/j.ipl.2020.105980`). -/
noncomputable def threeSAT_to_oneBitHazard_red :
    PolyManyOneRed threeSATLang oneBitHazardLang where
  map w := match dec3SAT w with
    | some ⟨_, φ⟩ => encInterpCircuit (satToOneBitHazardCircuit φ)
    | none => []
  lenBound := ⟨10000, 4⟩
  timeBound := ⟨20000, 4⟩
  map_len_le x := by
    cases hx : dec3SAT x with
    | none => simp [PolyBound.eval]
    | some s =>
        rcases s with ⟨n, φ⟩
        have hlen := dec3SAT_length_bounds hx
        exact (encOneBitHazard_sat_len φ hlen.1 hlen.2).trans (by simp [PolyBound.eval])
  correct x := by
    cases hx : dec3SAT x with
    | none =>
        simp [threeSATLang, oneBitHazardLang, hx, decInterpCircuit,
          decInterpCircuitWithRest, decNat]
    | some s =>
        rcases s with ⟨n, φ⟩
        have hspec := satToOneBitHazardCircuit_spec φ
        have hwfB : isWellFormedBool (satToOneBitHazardCircuit φ) = true :=
          (isWellFormedBool_eq_true_iff _).mpr hspec.1
        have hlhs : threeSATLang x = @decide (IsSat3SAT φ) (Classical.propDecidable _) := by
          simp [threeSATLang, hx]
        have hrhs : oneBitHazardLang (encInterpCircuit (satToOneBitHazardCircuit φ)) =
            @decide (HasOneBitHazard (satToOneBitHazardCircuit φ)) (Classical.propDecidable _) := by
          simp [oneBitHazardLang, decInterpCircuit_enc, hwfB]
        rw [hlhs, hrhs]
        apply Bool.eq_iff_iff.mpr
        rw [@decide_eq_true_eq _ (Classical.propDecidable _),
          @decide_eq_true_eq _ (Classical.propDecidable _)]
        exact hspec.2.2.2.symm

/-- Canonical total decoder of `n` `K3` entries from `2 * n` bits (`false,false ↦ zero`,
`false,true ↦ unk`, `true,_ ↦ one`). -/
def decodeK3Assign (n : Nat) (w : Word) : Fin n → K3 := fun i =>
  match w.getD (2 * i.val) false, w.getD (2 * i.val + 1) false with
  | true, _ => .one
  | false, true => .unk
  | false, false => .zero

private theorem encK3Vec_getD (b : Bool) : ∀ (xs : List K3) (rest : Word) (k : Nat) (hk : k < xs.length),
    (xs.flatMap encK3 ++ rest).getD (2 * k + if b then 1 else 0) false =
      match xs[k]'hk with
      | .zero => false
      | .unk => b
      | .one => !b
  | [], _, _, hk => by cases hk
  | y :: ys, rest, 0, _ => by cases b <;> cases y <;> rfl
  | y :: ys, rest, k + 1, hk => by
      have hk' : k < ys.length := by simp at hk; exact hk
      have heq : 2 * (k + 1) + (if b then 1 else 0) = (2 * k + if b then 1 else 0) + 2 := by omega
      cases y <;> simpa [encK3, heq, List.flatMap_cons, List.append_assoc] using encK3Vec_getD b ys rest k hk'

/-- Exact round-trip decoding of `encK3Vec x ++ rest` via `decodeK3Assign`. -/
theorem decodeK3Assign_encK3Vec_append {n : Nat} (x : Fin n → K3) (rest : Word) :
    decodeK3Assign n (encK3Vec x ++ rest) = x := by
  funext i; let xs := (List.finRange n).map x
  have hi : i.val < xs.length := by simp [xs]
  have hxi : xs[i.val]'hi = x i := by simp [xs]
  have heven := encK3Vec_getD false xs rest i.val hi
  have hodd := encK3Vec_getD true xs rest i.val hi
  rw [hxi] at heven hodd
  simp only [Nat.add_zero, Bool.false_eq_true, ↓reduceIte] at heven; simp only [↓reduceIte] at hodd
  dsimp only [decodeK3Assign, encK3Vec]; rw [heven, hodd]; cases x i <;> rfl

/-- Exact `NPVerifier` witnessing `kBitHazardLang k ∈ NP` for every fixed `k`: certificate
encodes a ternary vector `x` with `unkCount x ≤ k`, and the verifier checks `interpCircuitEvalK3 C x = .unk`
together with constancy on the `≤ 2^k` resolutions enumerated by `hazardExt C.eval x`. -/
def kBitHazard_npVerifier (k : Nat) : NPVerifier (kBitHazardLang k) where
  verify w cert :=
    match decInterpCircuit w with
    | some ⟨n, C⟩ =>
        if isWellFormedBool C then
          let x := decodeK3Assign n cert
          (unkCount x <= k) && (interpCircuitEvalK3 C x == .unk) && (hazardExt C.eval x != .unk)
        else false
    | none => false
  certLen := ⟨2, 1⟩
  timeBound := ⟨32 * 2 ^ k + 32, 3⟩
  correct w := by
    cases hw : decInterpCircuit w with
    | none => simp [kBitHazardLang, hw]
    | some p =>
        rcases p with ⟨n, C⟩; have hn := decInterpCircuit_n_le hw
        cases hwf : isWellFormedBool C with
        | false => simp [kBitHazardLang, hw, hwf]
        | true =>
            have hlang : kBitHazardLang k w = true ↔ ∃ x : Fin n → K3, unkCount x ≤ k ∧ HasHazardAt C x := by
              simp only [kBitHazardLang, hw, hwf, ↓reduceIte]
              exact (@decide_eq_true_eq _ (Classical.propDecidable _)).to_iff
            rw [hlang]; constructor
            · rintro ⟨x, hcnt, hne, hk3⟩
              refine ⟨encK3Vec x, by simp only [encK3Vec_length, PolyBound.eval, Nat.pow_one]; omega, ?_⟩
              have hx_dec : decodeK3Assign n (encK3Vec x) = x := by simpa using decodeK3Assign_encK3Vec_append x []
              dsimp only; rw [hwf]
              simp only [↓reduceIte, hx_dec, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
              exact ⟨⟨hcnt, hk3⟩, hne⟩
            · rintro ⟨cert, _, hcer⟩; dsimp only at hcer; rw [hwf] at hcer
              simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hcer
              exact ⟨decodeK3Assign n cert, hcer.1.1, hcer.2, hcer.1.2⟩

/-- Number of Boolean resolutions of `x` equals `2 ^ unkCount x` (hence bounded by `2 ^ k`
whenever `unkCount x ≤ k`). -/
theorem enumResolutions_length_eq_two_pow :
    ∀ {n : Nat} (x : Fin n → K3), (enumResolutions x).length = 2 ^ unkCount x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
      intro x
      have iht : (enumResolutions (fun j : Fin n => x j.succ)).length =
          2 ^ unkCount (fun j : Fin n => x j.succ) := ih _
      have hcnt : unkCount x =
          (if x 0 = .unk then 1 else 0) + unkCount (fun j : Fin n => x j.succ) := by
        unfold unkCount
        have hfr : List.finRange (n + 1) = 0 :: (List.finRange n).map Fin.succ := by
          apply List.ext_getElem (by simp)
          intro i hi _
          cases i <;> simp
        rw [hfr, List.filter_cons]
        have hflt : (List.map Fin.succ (List.finRange n)).filter (fun i => decide (x i = .unk)) =
            ((List.finRange n).filter
              (fun j : Fin n => decide (x j.succ = .unk))).map Fin.succ := by
          rw [List.filter_map]; rfl
        cases hx0 : x 0 with
        | zero | one => simp [hflt]
        | unk => simp [hflt]; omega
      cases hx0 : x 0
      · dsimp only [enumResolutions]; rw [hx0]; dsimp only
        rw [List.length_map, iht, hcnt, hx0]; simp
      · dsimp only [enumResolutions]; rw [hx0]; dsimp only
        rw [List.length_append, List.length_map, List.length_map, iht, hcnt, hx0]
        simp only [↓reduceIte, Nat.add_comm 1, Nat.pow_succ, Nat.mul_two]
      · dsimp only [enumResolutions]; rw [hx0]; dsimp only
        rw [List.length_map, iht, hcnt, hx0]; simp

/-! ## Section 4: Extended Eichelberger, Positive Formulas (`F_+`), & `O(2^n / n)` DAG Upper Bound -/

/-- Returns `true` iff literal list `xs` contains complementary pairs `(v, true)` and `(v, false)`. -/
def hasCompLitPairs {n : Nat} (xs : List (Fin n × Bool)) : Bool :=
  xs.any fun p => xs.any fun q => decide (q.1 = p.1 ∧ q.2 = !p.2)

/-- Boolean conjunction evaluation of a literal list (empty term `↦ true`). -/
def termEval {n : Nat} (t : List (Fin n × Bool)) (a : Assignment n) : Bool :=
  t.all fun p => a p.1 == p.2

/-- Three-valued Kleene conjunction evaluation of a literal list. -/
def termEvalK3 {n : Nat} (t : List (Fin n × Bool)) (x : Fin n → K3) : K3 :=
  t.foldr (fun p acc => K3.and (if p.2 then x p.1 else (x p.1).not) acc) .one

/-- Boolean disjunction evaluation of a clause literal list (empty clause `↦ false`). -/
def clauseEval {n : Nat} (c : List (Fin n × Bool)) (a : Assignment n) : Bool :=
  c.any fun p => a p.1 == p.2

/-- Three-valued Kleene disjunction evaluation of a clause literal list. -/
def clauseEvalK3 {n : Nat} (c : List (Fin n × Bool)) (x : Fin n → K3) : K3 :=
  c.foldr (fun p acc => K3.or (if p.2 then x p.1 else (x p.1).not) acc) .zero

private theorem termEvalK3_ofBool {n : Nat} (t : List (Fin n × Bool)) (a : Assignment n) :
    termEvalK3 t (fun i => K3.ofBool (a i)) = K3.ofBool (termEval t a) := by
  induction t with
  | nil => rfl
  | cons p ps ih =>
      dsimp only [termEvalK3, termEval] at ih ⊢; rw [List.foldr_cons, List.all_cons, ih, ← K3.and_ofBool]
      congr 1; cases p.2 <;> cases a p.1 <;> rfl

private theorem termEvalK3_eq_one_iff {n : Nat} (t : List (Fin n × Bool)) (x : Fin n → K3) :
    termEvalK3 t x = .one ↔ ∀ p ∈ t, (if p.2 then x p.1 else (x p.1).not) = .one := by
  induction t <;> simp_all [termEvalK3, List.foldr_cons]

private theorem termEvalK3_eq_zero_iff {n : Nat} (t : List (Fin n × Bool)) (x : Fin n → K3) :
    termEvalK3 t x = .zero ↔ ∃ p ∈ t, (if p.2 then x p.1 else (x p.1).not) = .zero := by
  induction t <;> simp_all [termEvalK3, List.foldr_cons]

private theorem clauseEvalK3_eq_zero_iff {n : Nat} (c : List (Fin n × Bool)) (x : Fin n → K3) :
    clauseEvalK3 c x = .zero ↔ ∀ p ∈ c, (if p.2 then x p.1 else (x p.1).not) = .zero := by
  induction c <;> simp_all [clauseEvalK3, List.foldr_cons]

/-- Canonical list of consistent formal terms (DNF expansion) of `DeMorganFormula n`. -/
def DeMorganFormula.terms {n : Nat} : DeMorganFormula n → List (List (Fin n × Bool))
  | .const true => [[]]
  | .const false => []
  | .literal v s => [[(v, s)]]
  | .or l r => l.terms ++ r.terms
  | .and l r => (l.terms.flatMap fun t₁ => r.terms.map fun t₂ => t₁ ++ t₂).filter
      fun t => !hasCompLitPairs t

/-- Canonical list of consistent formal clauses (CNF expansion) of `DeMorganFormula n`. -/
def DeMorganFormula.clauses {n : Nat} : DeMorganFormula n → List (List (Fin n × Bool))
  | .const false => [[]]
  | .const true => []
  | .literal v s => [[(v, s)]]
  | .and l r => l.clauses ++ r.clauses
  | .or l r => (l.clauses.flatMap fun c₁ => r.clauses.map fun c₂ => c₁ ++ c₂).filter
      fun c => !hasCompLitPairs c

private theorem hasCompLitPairs_false_of_constVal {n : Nat} (ts : List (Fin n × Bool))
    (x : Fin n → K3) (target : K3) (htarg : target = .one ∨ target = .zero)
    (h : ∀ p ∈ ts, (if p.2 then x p.1 else (x p.1).not) = target) :
    hasCompLitPairs ts = false := by
  cases hc : hasCompLitPairs ts with
  | false => rfl
  | true =>
      obtain ⟨⟨v, sp⟩, hp, r⟩ := List.any_eq_true.mp hc
      obtain ⟨⟨w, sq⟩, hq, hd⟩ := List.any_eq_true.mp r
      obtain ⟨hv, hn⟩ := of_decide_eq_true hd
      dsimp only at hv hn
      have hpv := h (v, sp) hp; have hqv := h (w, sq) hq
      rw [hv, hn] at hqv
      rcases htarg with rfl | rfl <;> cases sp <;> cases hx : x v <;> simp_all [K3.not]

/-- `F.evalK3 x = .one` iff some consistent formal term in `F.terms` evaluates to `.one`. -/
theorem evalK3_eq_one_iff_terms {n : Nat} (F : DeMorganFormula n) (x : Fin n → K3) :
    F.evalK3 x = .one ↔ ∃ t ∈ F.terms, termEvalK3 t x = .one := by
  induction F with
  | const b => cases b <;> simp [DeMorganFormula.evalK3, K3.ofBool, DeMorganFormula.terms, termEvalK3]
  | literal v s =>
      simp only [DeMorganFormula.evalK3, DeMorganFormula.terms, List.mem_singleton, exists_eq_left,
        termEvalK3, List.foldr_cons, List.foldr_nil]
      cases (if s then x v else (x v).not) <;> simp [K3.and]
  | or l r ihl ihr =>
      simp only [DeMorganFormula.evalK3, K3.or_eq_one_iff, DeMorganFormula.terms, List.mem_append, ihl, ihr]
      exact ⟨fun h => h.elim (fun ⟨t, ht, hv⟩ => ⟨t, Or.inl ht, hv⟩) (fun ⟨t, ht, hv⟩ => ⟨t, Or.inr ht, hv⟩),
        fun ⟨t, ht, hv⟩ => ht.elim (fun h => Or.inl ⟨t, h, hv⟩) (fun h => Or.inr ⟨t, h, hv⟩)⟩
  | and l r ihl ihr =>
      simp only [DeMorganFormula.evalK3, K3.and_eq_one_iff, ihl, ihr, DeMorganFormula.terms, List.mem_filter,
        List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨⟨t₁, ht₁, hv₁⟩, ⟨t₂, ht₂, hv₂⟩⟩
        have h12 : ∀ p ∈ t₁ ++ t₂, (if p.2 then x p.1 else (x p.1).not) = .one := fun p hp =>
          (List.mem_append.mp hp).elim ((termEvalK3_eq_one_iff t₁ x).mp hv₁ p)
            ((termEvalK3_eq_one_iff t₂ x).mp hv₂ p)
        exact ⟨t₁ ++ t₂, ⟨⟨t₁, ht₁, t₂, ht₂, rfl⟩,
          by simp [hasCompLitPairs_false_of_constVal (t₁ ++ t₂) x .one (Or.inl rfl) h12]⟩,
          (termEvalK3_eq_one_iff _ x).mpr h12⟩
      · rintro ⟨t, ⟨⟨t₁, ht₁, t₂, ht₂, rfl⟩, _⟩, ht12⟩
        have h12 := (termEvalK3_eq_one_iff (t₁ ++ t₂) x).mp ht12
        exact ⟨⟨t₁, ht₁, (termEvalK3_eq_one_iff _ x).mpr fun p hp => h12 p (List.mem_append_left _ hp)⟩,
          ⟨t₂, ht₂, (termEvalK3_eq_one_iff _ x).mpr fun p hp => h12 p (List.mem_append_right _ hp)⟩⟩

/-- Dual of `evalK3_eq_one_iff_terms`: `F.evalK3 x = .zero` iff some clause in `F.clauses` is `.zero`. -/
theorem evalK3_eq_zero_iff_clauses {n : Nat} (F : DeMorganFormula n) (x : Fin n → K3) :
    F.evalK3 x = .zero ↔ ∃ c ∈ F.clauses, clauseEvalK3 c x = .zero := by
  induction F with
  | const b => cases b <;> simp [DeMorganFormula.evalK3, K3.ofBool, DeMorganFormula.clauses, clauseEvalK3]
  | literal v s =>
      simp only [DeMorganFormula.evalK3, DeMorganFormula.clauses, List.mem_singleton, exists_eq_left,
        clauseEvalK3, List.foldr_cons, List.foldr_nil]
      cases (if s then x v else (x v).not) <;> simp [K3.or]
  | and l r ihl ihr =>
      simp only [DeMorganFormula.evalK3, K3.and_eq_zero_iff, DeMorganFormula.clauses, List.mem_append, ihl, ihr]
      exact ⟨fun h => h.elim (fun ⟨c, hc, hv⟩ => ⟨c, Or.inl hc, hv⟩) (fun ⟨c, hc, hv⟩ => ⟨c, Or.inr hc, hv⟩),
        fun ⟨c, hc, hv⟩ => hc.elim (fun h => Or.inl ⟨c, h, hv⟩) (fun h => Or.inr ⟨c, h, hv⟩)⟩
  | or l r ihl ihr =>
      simp only [DeMorganFormula.evalK3, K3.or_eq_zero_iff, ihl, ihr, DeMorganFormula.clauses, List.mem_filter,
        List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨⟨c₁, hc₁, hv₁⟩, ⟨c₂, hc₂, hv₂⟩⟩
        have h12 : ∀ p ∈ c₁ ++ c₂, (if p.2 then x p.1 else (x p.1).not) = .zero := fun p hp =>
          (List.mem_append.mp hp).elim ((clauseEvalK3_eq_zero_iff c₁ x).mp hv₁ p)
            ((clauseEvalK3_eq_zero_iff c₂ x).mp hv₂ p)
        exact ⟨c₁ ++ c₂, ⟨⟨c₁, hc₁, c₂, hc₂, rfl⟩,
          by simp [hasCompLitPairs_false_of_constVal (c₁ ++ c₂) x .zero (Or.inr rfl) h12]⟩,
          (clauseEvalK3_eq_zero_iff _ x).mpr h12⟩
      · rintro ⟨c, ⟨⟨c₁, hc₁, c₂, hc₂, rfl⟩, _⟩, hc12⟩
        have h12 := (clauseEvalK3_eq_zero_iff (c₁ ++ c₂) x).mp hc12
        exact ⟨⟨c₁, hc₁, (clauseEvalK3_eq_zero_iff _ x).mpr fun p hp => h12 p (List.mem_append_left _ hp)⟩,
          ⟨c₂, hc₂, (clauseEvalK3_eq_zero_iff _ x).mpr fun p hp => h12 p (List.mem_append_right _ hp)⟩⟩

/-- Predicate asserting consistent literal list `t` is an implicant of `f`. -/
def IsImplicant {n : Nat} (f : Assignment n → Bool) (t : List (Fin n × Bool)) : Prop :=
  hasCompLitPairs t = false ∧ ∀ a : Assignment n, termEval t a = true → f a = true

/-- Predicate asserting `t` is a prime implicant of `f` (subset-minimal implicant). -/
def IsPrimeImplicant {n : Nat} (f : Assignment n → Bool) (t : List (Fin n × Bool)) : Prop :=
  IsImplicant f t ∧ ∀ t' : List (Fin n × Bool), (∀ p ∈ t', p ∈ t) → IsImplicant f t' → ∀ p ∈ t, p ∈ t'

/-- Predicate asserting consistent literal list `c` is an implicate of `f`. -/
def IsImplicate {n : Nat} (f : Assignment n → Bool) (c : List (Fin n × Bool)) : Prop :=
  hasCompLitPairs c = false ∧ ∀ a : Assignment n, f a = true → clauseEval c a = true

/-- Predicate asserting `c` is a prime implicate of `f` (subset-minimal implicate). -/
def IsPrimeImplicate {n : Nat} (f : Assignment n → Bool) (c : List (Fin n × Bool)) : Prop :=
  IsImplicate f c ∧ ∀ c' : List (Fin n × Bool), (∀ p ∈ c', p ∈ c) → IsImplicate f c' → ∀ p ∈ c, p ∈ c'

private theorem countP_le_of_imp {α : Type} (xs : List α) (f g : α → Bool)
    (hle : ∀ a ∈ xs, f a = true → g a = true) : xs.countP f ≤ xs.countP g := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
      simp only [List.countP_cons]
      have hy := hle y List.mem_cons_self
      have hys := ih fun a ha => hle a (List.mem_cons_of_mem _ ha)
      cases hfy : f y <;> cases hgy : g y <;> simp_all; omega

private theorem countP_lt_of_imp {α : Type} (xs : List α) (f g : α → Bool)
    (hle : ∀ a ∈ xs, f a = true → g a = true) {x₀ : α} (hx : x₀ ∈ xs)
    (hf : f x₀ = false) (hg : g x₀ = true) : xs.countP f < xs.countP g := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.countP_cons]
      have hsub : ∀ a ∈ ys, f a = true → g a = true := fun a ha => hle a (List.mem_cons_of_mem _ ha)
      rcases List.mem_cons.mp hx with rfl | hy
      · simp only [hf, hg, Bool.false_eq_true, ↓reduceIte]; have := countP_le_of_imp ys f g hsub; omega
      · have hlt := ih hsub hy; have hy' := hle y List.mem_cons_self
        cases hfy : f y <;> cases hgy : g y <;> simp_all; omega

private theorem exists_subset_minimal_finLit {n : Nat} (P : List (Fin n × Bool) → Prop) :
    let U : List (Fin n × Bool) := (List.finRange n).flatMap fun v => [(v, true), (v, false)]
    ∀ (k : Nat) (t : List (Fin n × Bool)), (U.countP fun p => decide (p ∈ t)) ≤ k → P t →
      ∃ m, (∀ p ∈ m, p ∈ t) ∧ P m ∧ ∀ t', (∀ p ∈ t', p ∈ m) → P t' → ∀ p ∈ m, p ∈ t' := by
  intro U k; induction k with
  | zero =>
      intro t hk hP; refine ⟨t, fun _ h => h, hP, fun t' hsub _ p hp => ?_⟩
      by_contra hnt
      have hpU : p ∈ U := List.mem_flatMap.mpr ⟨p.1, List.mem_finRange _, by rcases p with ⟨v, _ | _⟩ <;> simp⟩
      have hlt := countP_lt_of_imp U (fun q => decide (q ∈ t')) (fun q => decide (q ∈ t))
        (fun q _ hq => decide_eq_true (hsub q (of_decide_eq_true hq))) hpU (decide_eq_false hnt) (decide_eq_true hp)
      omega
  | succ k ih =>
      intro t hk hP
      by_cases hmin : ∀ t', (∀ p ∈ t', p ∈ t) → P t' → ∀ p ∈ t, p ∈ t'
      · exact ⟨t, fun _ h => h, hP, hmin⟩
      · have hex : ∃ t', (∀ p ∈ t', p ∈ t) ∧ P t' ∧ ∃ p ∈ t, p ∉ t' := by
          by_contra hnone; apply hmin; intro t' hsub hPt' p hp
          by_contra hnt; exact hnone ⟨t', hsub, hPt', p, hp, hnt⟩
        obtain ⟨t', hsub, hPt', p₀, hp₀t, hp₀nt⟩ := hex
        have hpU : p₀ ∈ U := List.mem_flatMap.mpr ⟨p₀.1, List.mem_finRange _, by rcases p₀ with ⟨v, _ | _⟩ <;> simp⟩
        have hlt := countP_lt_of_imp U (fun q => decide (q ∈ t')) (fun q => decide (q ∈ t))
          (fun q _ hq => decide_eq_true (hsub q (of_decide_eq_true hq))) hpU
          (decide_eq_false hp₀nt) (decide_eq_true hp₀t)
        obtain ⟨m, hm1, hm2, hm3⟩ := ih t' (by omega) hPt'
        exact ⟨m, fun p hp => hsub p (hm1 p hp), hm2, hm3⟩

private def vecOfTerm {n : Nat} (t : List (Fin n × Bool)) : Fin n → K3 := fun v =>
  if t.any (fun p => decide (p = (v, true))) then .one
  else if t.any (fun p => decide (p = (v, false))) then .zero
  else .unk

private def termOfVec {n : Nat} (x : Fin n → K3) : List (Fin n × Bool) :=
  (List.finRange n).flatMap fun v => match x v with | .one => [(v, true)] | .zero => [(v, false)] | .unk => []

private theorem mem_termOfVec_iff {n : Nat} (x : Fin n → K3) (p : Fin n × Bool) :
    p ∈ termOfVec x ↔ x p.1 = K3.ofBool p.2 := by
  simp only [termOfVec, List.mem_flatMap, List.mem_finRange, true_and]
  rcases p with ⟨v, _ | _⟩ <;> constructor <;>
    [rintro ⟨w, hw⟩; intro h; rintro ⟨w, hw⟩; intro h]
  · cases hx : x w <;> simp [hx] at hw; subst hw; exact hx
  · exact ⟨v, by simp [K3.ofBool] at h; simp [h]⟩
  · cases hx : x w <;> simp [hx] at hw; subst hw; exact hx
  · exact ⟨v, by simp [K3.ofBool] at h; simp [h]⟩

private theorem termOfVec_consistent {n : Nat} (x : Fin n → K3) : hasCompLitPairs (termOfVec x) = false := by
  cases hc : hasCompLitPairs (termOfVec x) with
  | false => rfl
  | true =>
      obtain ⟨⟨v, _ | _⟩, hp, r⟩ := List.any_eq_true.mp hc <;> obtain ⟨⟨w, s⟩, hq, hd⟩ := List.any_eq_true.mp r <;>
        obtain ⟨hv, hn⟩ := of_decide_eq_true hd
      · have h1 := (mem_termOfVec_iff x (v, false)).mp hp; have h2 := (mem_termOfVec_iff x (w, s)).mp hq
        rw [hv, hn] at h2; rw [h1] at h2; cases h2
      · have h1 := (mem_termOfVec_iff x (v, true)).mp hp; have h2 := (mem_termOfVec_iff x (w, s)).mp hq
        rw [hv, hn] at h2; rw [h1] at h2; cases h2

private theorem vecOfTerm_resolves {n : Nat} {t : List (Fin n × Bool)} (ht : hasCompLitPairs t = false)
    {a : Assignment n} (ha : ResolvesVec (vecOfTerm t) a) : termEval t a = true := by
  rw [termEval, List.all_eq_true]; rintro ⟨v, _ | _⟩ hp
  · have ha_v := ha v; dsimp only [vecOfTerm] at ha_v
    have hyes : t.any (fun q => decide (q = (v, false))) = true := List.any_eq_true.mpr ⟨_, hp, by simp⟩
    have hno : t.any (fun q => decide (q = (v, true))) = false := by
      cases h : t.any (fun q => decide (q = (v, true))) with
      | false => rfl
      | true =>
          obtain ⟨q, hq, hd⟩ := List.any_eq_true.mp h; have hqe : q = (v, true) := of_decide_eq_true hd; subst hqe
          have h1 : hasCompLitPairs t = true :=
            List.any_eq_true.mpr ⟨(v, false), hp, List.any_eq_true.mpr ⟨_, hq, by simp⟩⟩
          rw [h1] at ht; cases ht
    simp only [hno, hyes, Bool.false_eq_true, ↓reduceIte, K3.resolves, Bool.not_eq_true'] at ha_v; simp [ha_v]
  · have ha_v := ha v; dsimp only [vecOfTerm] at ha_v
    have hyes : t.any (fun q => decide (q = (v, true))) = true := List.any_eq_true.mpr ⟨_, hp, by simp⟩
    simp only [hyes, ↓reduceIte, K3.resolves] at ha_v; simp [ha_v]

private theorem termEvalK3_of_sub_termOfVec {n : Nat} {t : List (Fin n × Bool)} {x : Fin n → K3}
    (hsub : ∀ p ∈ t, p ∈ termOfVec x) : termEvalK3 t x = .one :=
  (termEvalK3_eq_one_iff t x).mpr fun ⟨v, s⟩ hp => by
    have hx := (mem_termOfVec_iff x (v, s)).mp (hsub _ hp); cases s <;> simp [K3.ofBool] at hx <;> simp [hx, K3.not]

private theorem sub_of_termEvalK3_vecOfTerm {n : Nat} {t₀ t : List (Fin n × Bool)}
    (heq : termEvalK3 t₀ (vecOfTerm t) = .one) : ∀ p ∈ t₀, p ∈ t := by
  rintro ⟨v, _ | _⟩ hp
  · have h1 := (termEvalK3_eq_one_iff t₀ (vecOfTerm t)).mp heq _ hp
    dsimp only [vecOfTerm, Bool.false_eq_true, ↓reduceIte] at h1
    by_cases hT : t.any (fun p => decide (p = (v, true))) = true
    · simp [hT, K3.not] at h1
    · by_cases hF : t.any (fun p => decide (p = (v, false))) = true
      · obtain ⟨q, hqt, hqp⟩ := List.any_eq_true.mp hF; exact (of_decide_eq_true hqp) ▸ hqt
      · simp [hT, hF, K3.not] at h1
  · have h1 := (termEvalK3_eq_one_iff t₀ (vecOfTerm t)).mp heq _ hp
    dsimp only [vecOfTerm, ↓reduceIte] at h1
    by_cases hT : t.any (fun p => decide (p = (v, true))) = true
    · obtain ⟨q, hqt, hqp⟩ := List.any_eq_true.mp hT; exact (of_decide_eq_true hqp) ▸ hqt
    · simp [hT] at h1; split_ifs at h1

private theorem resolvesVec_of_termEval_termOfVec {n : Nat} {x : Fin n → K3} {a : Assignment n}
    (ha : termEval (termOfVec x) a = true) : ResolvesVec x a := fun i => by
  cases hxi : x i <;> simp only [K3.resolves]
  · have h := List.all_eq_true.mp ha (i, false) ((mem_termOfVec_iff x (i, false)).mpr hxi); simpa using h
  · have h := List.all_eq_true.mp ha (i, true) ((mem_termOfVec_iff x (i, true)).mpr hxi); simpa using h

private theorem termCover_one_iff {n : Nat} (f : Assignment n → Bool) (evalK : (Fin n → K3) → K3)
    (ts : List (List (Fin n × Bool))) (h1 : ∀ x, evalK x = .one ↔ ∃ t₀ ∈ ts, termEvalK3 t₀ x = .one) :
    (∀ x, hazardExt f x = .one → evalK x = .one) ↔
      ∀ t, IsPrimeImplicant f t → ∃ t₀ ∈ ts, ∀ p ∈ t₀, p ∈ t := by
  constructor
  · intro hHF t ⟨⟨htc, htimp⟩, _⟩
    obtain ⟨t₀, ht0, ht0_1⟩ := (h1 _).mp (hHF (vecOfTerm t)
      ((hazardExt_eq_one_iff _ _).mpr fun a ha => htimp a (vecOfTerm_resolves htc ha)))
    exact ⟨t₀, ht0, sub_of_termEvalK3_vecOfTerm ht0_1⟩
  · intro hall x hx
    have himp : IsImplicant f (termOfVec x) :=
      ⟨termOfVec_consistent x, fun a ha => (hazardExt_eq_one_iff f x).mp hx a (resolvesVec_of_termEval_termOfVec ha)⟩
    obtain ⟨m, hm_sub, hm_imp, hm_min⟩ := exists_subset_minimal_finLit (IsImplicant f) _ _ (Nat.le_refl _) himp
    obtain ⟨t₀, ht0, ht0_sub⟩ := hall m ⟨hm_imp, hm_min⟩
    exact (h1 x).mpr ⟨t₀, ht0, termEvalK3_of_sub_termOfVec fun p hp => hm_sub p (ht0_sub p hp)⟩

private theorem evalK3_eq_hazardExt_of_sound {n : Nat} {F : DeMorganFormula n}
    (h1 : ∀ x, hazardExt F.eval x = .one → F.evalK3 x = .one)
    (h0 : ∀ x, hazardExt F.eval x = .zero → F.evalK3 x = .zero) : F.IsHazardFreeFor F.eval := fun x => by
  cases hx : hazardExt F.eval x with
  | one => exact h1 x hx
  | zero => exact h0 x hx
  | unk => rcases F.evalK3_sound x with h | h <;> [exact h; exact h.trans hx]

/-- Boolean DNF evaluation of a list of formal terms. -/
def dnfEval {n : Nat} (ts : List (List (Fin n × Bool))) (a : Assignment n) : Bool :=
  ts.any fun t => termEval t a

/-- Compile a DNF (list of formal terms) into a `DeMorganFormula n`. -/
def dnfToFormula {n : Nat} (ts : List (List (Fin n × Bool))) : DeMorganFormula n :=
  ts.foldr (fun t acc => .or (t.foldr (fun p r => .and (.literal p.1 p.2) r) (.const true)) acc) (.const false)

/-- **Classical Eichelberger Theorem (`dnf_hazardFree_iff_all_primeImplicants`):**
A consistent DNF `ts` is hazard-free iff every prime implicant of `dnfEval ts` is covered in `ts`. -/
theorem dnf_hazardFree_iff_all_primeImplicants {n : Nat} (ts : List (List (Fin n × Bool)))
    (hts : ∀ t₀ ∈ ts, hasCompLitPairs t₀ = false) :
    (dnfToFormula ts).IsHazardFreeFor (dnfEval ts) ↔
      ∀ t : List (Fin n × Bool), IsPrimeImplicant (dnfEval ts) t → ∃ t₀ ∈ ts, ∀ p ∈ t₀, p ∈ t := by
  have ht_k3 : ∀ (t₀ : List (Fin n × Bool)) (x : Fin n → K3),
      (t₀.foldr (fun p r => DeMorganFormula.and (.literal p.1 p.2) r) (.const true)).evalK3 x = termEvalK3 t₀ x := by
    intro t₀ x; induction t₀ with | nil => rfl | cons p ps ihp =>
      dsimp only [List.foldr_cons, DeMorganFormula.evalK3, termEvalK3] at ihp ⊢; rw [ihp]
  have h1 : ∀ (ls : List (List (Fin n × Bool))) x,
      (dnfToFormula ls).evalK3 x = .one ↔ ∃ t₀ ∈ ls, termEvalK3 t₀ x = .one := fun ls x => by
    induction ls with | nil => simp [dnfToFormula, DeMorganFormula.evalK3, K3.ofBool] | cons t₀ ls ih =>
      simp only [dnfToFormula, List.foldr_cons, DeMorganFormula.evalK3, K3.or_eq_one_iff,
        List.mem_cons, exists_eq_or_imp]
      change _ = (.one : K3) ∨ (dnfToFormula ls).evalK3 x = (.one : K3) ↔ _; rw [ht_k3, ih]
  have h0 : ∀ (ls : List (List (Fin n × Bool))) x,
      (dnfToFormula ls).evalK3 x = .zero ↔ ∀ t₀ ∈ ls, termEvalK3 t₀ x = .zero := fun ls x => by
    induction ls with | nil => simp [dnfToFormula, DeMorganFormula.evalK3, K3.ofBool] | cons t₀ ls ih =>
      simp only [dnfToFormula, List.foldr_cons, DeMorganFormula.evalK3, K3.or_eq_zero_iff,
        List.mem_cons, forall_eq_or_imp]
      change _ = (.zero : K3) ∧ (dnfToFormula ls).evalK3 x = (.zero : K3) ↔ _; rw [ht_k3, ih]
  have hev : ∀ a, (dnfToFormula ts).eval a = dnfEval ts a := fun a => K3.ofBool_injective (by
    rw [← (dnfToFormula ts).evalK3_ofBool a]
    cases h : dnfEval ts a
    · show (dnfToFormula ts).evalK3 (fun i => K3.ofBool (a i)) = .zero
      apply (h0 ts _).mpr; intro t₀ ht0; rw [termEvalK3_ofBool]
      simp only [dnfEval, List.any_eq_false] at h; rw [Bool.eq_false_iff.mpr (h t₀ ht0)]; rfl
    · obtain ⟨t₀, ht0, htrue⟩ := List.any_eq_true.mp h
      show (dnfToFormula ts).evalK3 (fun i => K3.ofBool (a i)) = .one
      apply (h1 ts _).mpr; exact ⟨t₀, ht0, by rw [termEvalK3_ofBool, htrue]; rfl⟩)
  have hcov := termCover_one_iff (dnfEval ts) (dnfToFormula ts).evalK3 ts (h1 ts)
  constructor
  · intro hHF; exact hcov.mp fun x hx => (hHF x).trans hx
  · intro hall x
    have hx_eq : hazardExt (dnfToFormula ts).eval x = hazardExt (dnfEval ts) x := by congr 1; funext a; exact hev a
    have hx_eq' : ∀ y, hazardExt (dnfToFormula ts).eval y = hazardExt (dnfEval ts) y :=
      fun y => by congr 1; funext a; exact hev a
    rw [← hx_eq]
    refine evalK3_eq_hazardExt_of_sound (fun y hy => hcov.mpr hall y (hx_eq' y ▸ hy)) (fun y hy => ?_) x
    rw [hx_eq' y] at hy; have hx0 := (hazardExt_eq_zero_iff (dnfEval ts) y).mp hy
    apply (h0 ts y).mpr; intro t₀ ht0; by_contra hnz
    have hall_nz : ∀ p ∈ t₀, (if p.2 then y p.1 else (y p.1).not) ≠ .zero := fun p hp h =>
      hnz ((termEvalK3_eq_zero_iff t₀ y).mpr ⟨p, hp, h⟩)
    let a : Assignment n := fun v =>
      if t₀.any (fun p => decide (p = (v, true))) then true
      else if t₀.any (fun p => decide (p = (v, false))) then false
      else match y v with | .one => true | _ => false
    have ha_res : ResolvesVec y a := fun v => by
      dsimp only [a]; split_ifs with hT hF
      · obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp hT
        have hnz' := hall_nz p hp; have hpe' := of_decide_eq_true hpe; subst hpe'
        cases hy' : y v <;> simp_all [K3.resolves]
      · obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp hF
        have hnz' := hall_nz p hp; have hpe' := of_decide_eq_true hpe; subst hpe'
        cases hy' : y v <;> simp_all [K3.resolves, K3.not]
      · cases y v <;> rfl
    have hta : termEval t₀ a = true := List.all_eq_true.mpr fun ⟨v, s⟩ hp => by
      dsimp only [a]; cases s
      · have hnt : t₀.any (fun q => decide (q = (v, true))) = false := by
          cases ht : t₀.any (fun q => decide (q = (v, true))) with
          | false => rfl
          | true =>
              obtain ⟨q, hq, hqe⟩ := List.any_eq_true.mp ht; have hqe' : q = (v, true) := of_decide_eq_true hqe
              subst hqe'; have hc : hasCompLitPairs t₀ = true := List.any_eq_true.mpr
                ⟨(v, false), hp, List.any_eq_true.mpr ⟨_, hq, by simp⟩⟩
              rw [hts t₀ ht0] at hc; cases hc
        have hF : t₀.any (fun q => decide (q = (v, false))) = true := List.any_eq_true.mpr ⟨_, hp, by simp⟩
        simp [hnt, hF]
      · have hT : t₀.any (fun q => decide (q = (v, true))) = true := List.any_eq_true.mpr ⟨_, hp, by simp⟩
        simp [hT]
    have hf1 : dnfEval ts a = true := List.any_eq_true.mpr ⟨t₀, ht0, hta⟩
    rw [hx0 a ha_res] at hf1; cases hf1

/-- **Extended Eichelberger Theorem (`formula_hazardFree_iff_prime_implicants_and_implicates`):**
`F : DeMorganFormula n` is hazard-free iff every prime implicant of `F.eval` is subsumed by
`F.terms` AND every prime implicate of `F.eval` is subsumed by `F.clauses`
(Jukna, *SIAM J. Discrete Math.* 2021, `doi:10.1137/20M1355240`). -/
theorem formula_hazardFree_iff_prime_implicants_and_implicates {n : Nat} (F : DeMorganFormula n) :
    F.IsHazardFreeFor F.eval ↔
      (∀ t, IsPrimeImplicant F.eval t → ∃ t₀ ∈ F.terms, ∀ p ∈ t₀, p ∈ t) ∧
      (∀ c, IsPrimeImplicate F.eval c → ∃ c₀ ∈ F.clauses, ∀ p ∈ c₀, p ∈ c) := by
  let flipPairs (xs : List (Fin n × Bool)) := xs.map fun p => (p.1, !p.2)
  have hcomp_flip : ∀ xs, hasCompLitPairs (flipPairs xs) = hasCompLitPairs xs := fun xs => by
    apply Bool.eq_iff_iff.mpr; simp only [hasCompLitPairs, flipPairs, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨v, b⟩, hp, ⟨w, c⟩, hq, hv, hn⟩
      obtain ⟨⟨v', b'⟩, hp', hpe⟩ := List.mem_map.mp hp; obtain ⟨⟨w', c'⟩, hq', hqe⟩ := List.mem_map.mp hq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpe; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
      have hn' : (!c') = !(!b') := hn
      refine ⟨(v', b'), hp', (w', c'), hq', hv, by dsimp only; revert hn'; cases b' <;> cases c' <;> decide⟩
    · rintro ⟨⟨v, b⟩, hp, ⟨w, c⟩, hq, hv, hn⟩
      exact ⟨(v, !b), List.mem_map.mpr ⟨_, hp, rfl⟩, (w, !c), List.mem_map.mpr ⟨_, hq, rfl⟩,
        hv, by dsimp only at hn ⊢; rw [hn]⟩
  have hcl_eval : ∀ c a, clauseEval c a = !termEval (flipPairs c) a := fun c a => by
    induction c with | nil => rfl | cons p ps ih =>
      dsimp only [clauseEval, termEval, flipPairs] at ih ⊢; simp only [List.any_cons, List.map_cons, List.all_cons]
      rw [ih]; rcases p with ⟨v, s⟩; cases s <;> cases a v <;> simp
  have hcl_k3 : ∀ c x, clauseEvalK3 c x = .zero ↔ termEvalK3 (flipPairs c) x = .one := fun c x => by
    rw [clauseEvalK3_eq_zero_iff, termEvalK3_eq_one_iff]
    simp only [flipPairs, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor <;> intro h p hp <;> have hp' := h p hp <;> rcases p with ⟨v, _ | _⟩ <;> revert hp' <;>
      cases x v <;> simp [K3.not]
  have hcov := termCover_one_iff F.eval F.evalK3 F.terms (evalK3_eq_one_iff_terms F)
  constructor
  · intro hHF; refine ⟨hcov.mp fun x hx => (hHF x).trans hx, fun c ⟨⟨hcc, hcimp⟩, _⟩ => ?_⟩
    let x := vecOfTerm (flipPairs c)
    have hx0 : hazardExt F.eval x = .zero := (hazardExt_eq_zero_iff _ _).mpr fun a ha => by
      have htf := vecOfTerm_resolves (by rw [hcomp_flip]; exact hcc) ha
      cases hf : F.eval a with | false => rfl | true => have hca := hcimp a hf; rw [hcl_eval, htf] at hca; cases hca
    obtain ⟨c₀, hc0, hc0_0⟩ := (evalK3_eq_zero_iff_clauses F x).mp ((hHF x).trans hx0)
    have hsub := sub_of_termEvalK3_vecOfTerm ((hcl_k3 c₀ x).mp hc0_0)
    exact ⟨c₀, hc0, fun ⟨p₁, p₂⟩ hp => by
      obtain ⟨⟨q₁, q₂⟩, hqc, hqp⟩ := List.mem_map.mp (hsub _ (List.mem_map.mpr ⟨(p₁, p₂), hp, rfl⟩))
      obtain ⟨h1, h2⟩ := Prod.mk.inj hqp; subst h1
      cases p₂ <;> cases q₂ <;> first | exact hqc | cases h2⟩
  · rintro ⟨hpi, hpc⟩
    refine evalK3_eq_hazardExt_of_sound (hcov.mpr hpi) (fun x hx0 => ?_)
    have hx0' := (hazardExt_eq_zero_iff F.eval x).mp hx0
    have himp : IsImplicate F.eval (flipPairs (termOfVec x)) :=
      ⟨by rw [hcomp_flip]; exact termOfVec_consistent x, fun a hfa => by
        by_contra hcf; have hcf' := Bool.eq_false_iff.mpr hcf; rw [hcl_eval] at hcf'
        have htr : termEval (termOfVec x) a = true := by simpa [flipPairs, termEval] using hcf'
        rw [hx0' a (resolvesVec_of_termEval_termOfVec htr)] at hfa; cases hfa⟩
    obtain ⟨m, hm_sub, hm_imp, hm_min⟩ := exists_subset_minimal_finLit (IsImplicate F.eval) _ _ (Nat.le_refl _) himp
    obtain ⟨c₀, hc0, hc0_sub⟩ := hpc m ⟨hm_imp, hm_min⟩
    apply (evalK3_eq_zero_iff_clauses F x).mpr; refine ⟨c₀, hc0, (hcl_k3 c₀ x).mpr ?_⟩
    apply termEvalK3_of_sub_termOfVec; intro p hp
    obtain ⟨⟨q₁, q₂⟩, hqc, rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨r₁, r₂⟩, hr, hrq⟩ := List.mem_map.mp (hm_sub (q₁, q₂) (hc0_sub (q₁, q₂) hqc))
    obtain ⟨h1, h2⟩ := Prod.mk.inj hrq; rw [← h1]
    cases q₂ <;> cases r₂ <;> first | exact hr | cases h2

/-- Predicate asserting Boolean function `f` is monotone (`a ≤ b ⇒ f a ≤ f b`). -/
def IsMonotoneBool {n : Nat} (f : Assignment n → Bool) : Prop :=
  ∀ a b : Assignment n, (∀ i : Fin n, a i ≤ b i) → f a ≤ f b

/-- Predicate asserting a `DeMorganFormula n` contains no negated input literals (`sign = false`). -/
def DeMorganFormula.HasNoNegLit {n : Nat} : DeMorganFormula n → Prop
  | .const _ => True
  | .literal _ sign => sign = true
  | .and l r => l.HasNoNegLit ∧ r.HasNoNegLit
  | .or l r => l.HasNoNegLit ∧ r.HasNoNegLit

/-- Jukna positive-formula transformation `F_+`: replaces every negative literal `¬x_v` with `false`. -/
def toPositiveFormula {n : Nat} : DeMorganFormula n → DeMorganFormula n
  | .const b => .const b
  | .literal v true => .literal v true
  | .literal _ false => .const false
  | .and l r => .and (toPositiveFormula l) (toPositiveFormula r)
  | .or l r => .or (toPositiveFormula l) (toPositiveFormula r)

/-- Any negation-free `DeMorganFormula` is unconditionally hazard-free for its Boolean function. -/
theorem posFormula_hazardFree {n : Nat} {G : DeMorganFormula n} (hG : G.HasNoNegLit) :
    G.IsHazardFreeFor G.eval := by
  let xMin (x : Fin n → K3) : Assignment n := fun i => match x i with | .one => true | _ => false
  let xMax (x : Fin n → K3) : Assignment n := fun i => match x i with | .zero => false | _ => true
  have h1 : ∀ (H : DeMorganFormula n), H.HasNoNegLit → ∀ x, H.eval (xMin x) = true → H.evalK3 x = .one := fun H => by
    induction H with
    | const b => intro _ _ hb; simp [DeMorganFormula.eval] at hb; simp [hb, DeMorganFormula.evalK3, K3.ofBool]
    | literal v _ =>
        rintro rfl x hv; cases hx : x v <;> simp [DeMorganFormula.eval, xMin, hx] at hv
        simp [DeMorganFormula.evalK3, hx]
    | and _ _ ihl ihr =>
        rintro ⟨hl, hr⟩ x he; simp [DeMorganFormula.eval] at he
        simp [DeMorganFormula.evalK3, ihl hl x he.1, ihr hr x he.2]
    | or _ _ ihl ihr =>
        rintro ⟨hl, hr⟩ x he; simp only [DeMorganFormula.eval, Bool.or_eq_true] at he
        rcases he with h | h <;> [simp [DeMorganFormula.evalK3, ihl hl x h]; simp [DeMorganFormula.evalK3, ihr hr x h]]
  have h0 : ∀ (H : DeMorganFormula n), H.HasNoNegLit → ∀ x, H.eval (xMax x) = false → H.evalK3 x = .zero := fun H => by
    induction H with
    | const b => intro _ _ hb; simp [DeMorganFormula.eval] at hb; simp [hb, DeMorganFormula.evalK3, K3.ofBool]
    | literal v _ =>
        rintro rfl x hv; cases hx : x v <;> simp [DeMorganFormula.eval, xMax, hx] at hv
        simp [DeMorganFormula.evalK3, hx]
    | and _ _ ihl ihr =>
        rintro ⟨hl, hr⟩ x he; simp only [DeMorganFormula.eval, Bool.and_eq_false_eq_eq_false_or_eq_false] at he
        rcases he with h | h <;> [simp [DeMorganFormula.evalK3, ihl hl x h]; simp [DeMorganFormula.evalK3, ihr hr x h]]
    | or _ _ ihl ihr =>
        rintro ⟨hl, hr⟩ x he; simp [DeMorganFormula.eval] at he
        simp [DeMorganFormula.evalK3, ihl hl x he.1, ihr hr x he.2]
  exact evalK3_eq_hazardExt_of_sound
    (fun x hx => h1 G hG x ((hazardExt_eq_one_iff G.eval x).mp hx (xMin x) (fun i => by
      dsimp [xMin, K3.resolves]; cases x i <;> rfl)))
    (fun x hx => h0 G hG x ((hazardExt_eq_zero_iff G.eval x).mp hx (xMax x) (fun i => by
      dsimp [xMax, K3.resolves]; cases x i <;> rfl)))

/-- **Jukna `F_u(f) = F_+(f)` Theorem (`posFormula_hazardFree_of_hazardFree_monotone`):**
If `f` is monotone and `F` is hazard-free for `f`, `toPositiveFormula F` (`F_+`) has no negative literals,
`leafCount ≤ F.leafCount`, `gateCount ≤ F.gateCount`, and is hazard-free for `f`
(Jukna, *SIAM J. Discrete Math.* 2021, `doi:10.1137/20M1355240`). -/
theorem posFormula_hazardFree_of_hazardFree_monotone {n : Nat} {f : Assignment n → Bool}
    (hf : IsMonotoneBool f) {F : DeMorganFormula n} (hHF : F.IsHazardFreeFor f) :
    (toPositiveFormula F).HasNoNegLit ∧ (toPositiveFormula F).leafCount ≤ F.leafCount ∧
    (toPositiveFormula F).gateCount ≤ F.gateCount ∧ (toPositiveFormula F).IsHazardFreeFor f := by
  have hpos : ∀ G : DeMorganFormula n, (toPositiveFormula G).HasNoNegLit := fun G => by
    induction G with
    | const _ => trivial | literal _ s => cases s <;> trivial | and _ _ ihl ihr | or _ _ ihl ihr => exact ⟨ihl, ihr⟩
  have hsizes : ∀ G : DeMorganFormula n,
      (toPositiveFormula G).leafCount ≤ G.leafCount ∧ (toPositiveFormula G).gateCount ≤ G.gateCount := fun G => by
    induction G with
    | const _ => exact ⟨le_rfl, le_rfl⟩
    | literal _ s => cases s <;> simp [toPositiveFormula, DeMorganFormula.leafCount, DeMorganFormula.gateCount]
    | and _ _ ihl ihr | or _ _ ihl ihr =>
        simp only [toPositiveFormula, DeMorganFormula.leafCount, DeMorganFormula.gateCount]; omega
  have hle : ∀ (G : DeMorganFormula n) a, (toPositiveFormula G).eval a ≤ G.eval a := fun G a => by
    induction G with
    | const _ => exact le_rfl
    | literal _ s => cases s <;> [exact Bool.false_le _; exact le_rfl]
    | and l r ihl ihr =>
        simp only [toPositiveFormula, DeMorganFormula.eval]
        cases hl : (toPositiveFormula l).eval a <;> cases hr : (toPositiveFormula r).eval a <;>
          first | exact Bool.false_le _ | simp [Bool.eq_true_of_true_le (hl ▸ ihl), Bool.eq_true_of_true_le (hr ▸ ihr)]
    | or l r ihl ihr =>
        simp only [toPositiveFormula, DeMorganFormula.eval]
        cases hl : (toPositiveFormula l).eval a <;> cases hr : (toPositiveFormula r).eval a <;>
          first | exact Bool.false_le _ | simp [Bool.eq_true_of_true_le (hl ▸ ihl)] |
            simp [Bool.eq_true_of_true_le (hr ▸ ihr)]
  have hone : ∀ (G : DeMorganFormula n) a,
      G.evalK3 (fun i => if a i then .one else .unk) = .one → (toPositiveFormula G).eval a = true := fun G a hG => by
    induction G with
    | const b => cases b <;> [cases hG; rfl]
    | literal v s =>
        cases s <;> simp only [DeMorganFormula.evalK3] at hG
        · cases ha : a v <;> simp [ha, K3.not] at hG
        · cases ha : a v <;> simp [ha] at hG; simp [toPositiveFormula, DeMorganFormula.eval, ha]
    | and _ _ ihl ihr =>
        simp only [DeMorganFormula.evalK3, K3.and_eq_one_iff] at hG
        simp [toPositiveFormula, DeMorganFormula.eval, ihl hG.1, ihr hG.2]
    | or _ _ ihl ihr =>
        simp only [DeMorganFormula.evalK3, K3.or_eq_one_iff] at hG
        rcases hG with h | h <;> simp [toPositiveFormula, DeMorganFormula.eval] <;>
          [left; right] <;> [exact ihl h; exact ihr h]
  have hev : ∀ a, (toPositiveFormula F).eval a = f a := fun a => Bool.eq_iff_iff.mpr ⟨fun hp => by
    rw [← F.eval_eq_of_isHazardFreeFor hHF a]; have := hle F a; rw [hp] at this; exact Bool.eq_true_of_true_le this,
    fun hfa => hone F a (by rw [hHF]; exact (hazardExt_eq_one_iff f _).mpr fun b hb =>
      Bool.eq_true_of_true_le (hfa ▸ hf a b fun i => by
        have hi := hb i; cases ha : a i <;> simp [ha, K3.resolves] at hi; exact Bool.false_le _; rw [hi]))⟩
  refine ⟨hpos F, (hsizes F).1, (hsizes F).2, fun x => ?_⟩
  rw [(posFormula_hazardFree (hpos F)) x]; congr 1; funext a; exact hev a

/-- Emit one 4-gate hazard-free `MUX_1` block `(d₀ ∧ (¬x_v ∨ d₁)) ∨ (x_v ∧ d₁)`. -/
def DeMorganCircuit.appendMux1 {n : Nat} (gs : List (DeMorganGate n)) (v : Fin n)
    (d₀ d₁ : DeMorganWire n) : List (DeMorganGate n) × DeMorganWire n :=
  let k := gs.length
  (gs ++ [.or (.lit v false) d₁, .and d₀ (.gate k), .and (.lit v true) d₁,
          .or (.gate (k + 1)) (.gate (k + 2))], .gate (k + 3))

private theorem appendMux1_spec {n : Nat} (gs : List (DeMorganGate n)) (v : Fin n)
    (d₀ d₁ : DeMorganWire n) (hd0 : d₀.valid gs.length = true) (hd1 : d₁.valid gs.length = true)
    (hgs : ∀ i (hi : i < gs.length), gs[i].valid i = true) :
    let res := DeMorganCircuit.appendMux1 gs v d₀ d₁
    res.1.length = gs.length + 4 ∧ (∃ ext, res.1 = gs ++ ext) ∧ res.2.valid res.1.length = true ∧
    (∀ i (hi : i < res.1.length), res.1[i].valid i = true) ∧
    ∀ x, res.2.evalK3 x (evalDeMorganGatesK3 x res.1 []) =
      k3Mux1 (x v) (d₀.evalK3 x (evalDeMorganGatesK3 x gs [])) (d₁.evalK3 x (evalDeMorganGatesK3 x gs [])) := by
  dsimp only [DeMorganCircuit.appendMux1]; let k := gs.length
  let g0 : DeMorganGate n := .or (.lit v false) d₁; let g1 : DeMorganGate n := .and d₀ (.gate k)
  let g2 : DeMorganGate n := .and (.lit v true) d₁; let g3 : DeMorganGate n := .or (.gate (k + 1)) (.gate (k + 2))
  let gs4 := gs ++ [g0, g1, g2, g3]
  have hwf : ∀ i (hi : i < gs4.length), gs4[i].valid i = true := by
    intro i hi; have hi' : i < k + 4 := by simpa [gs4] using hi
    by_cases hlt : i < k
    · dsimp only [gs4]; rw [List.getElem_append_left hlt]; exact hgs i hlt
    · have hk_eq : k = gs.length := rfl
      have hi1 : i = k ∨ i = k + 1 ∨ i = k + 2 ∨ i = k + 3 := by omega
      rcases hi1 with rfl | rfl | rfl | rfl
      · simp [gs4, k, DeMorganGate.valid, DeMorganWire.valid]; exact hd1
      · have h0 := DeMorganWire.valid_mono (Nat.le_succ gs.length) hd0
        have hg1 : gs4[gs.length + 1] = g1 := by simp [gs4, k]
        rw [hg1]; dsimp only [g1, DeMorganGate.valid]; rw [h0]; simp [DeMorganWire.valid]
      · have h1 := DeMorganWire.valid_mono (by omega : gs.length ≤ gs.length + 2) hd1
        have hg2 : gs4[gs.length + 2] = g2 := by simp [gs4, k]
        rw [hg2]; dsimp only [g2, DeMorganGate.valid]; rw [h1]; simp [DeMorganWire.valid]
      · simp [gs4, g3, k, DeMorganGate.valid, DeMorganWire.valid]
  refine ⟨by simp, ⟨[g0, g1, g2, g3], rfl⟩, by simp [DeMorganWire.valid], hwf, fun x => ?_⟩
  have hsp : gs ++ [g0, g1, g2, g3] = (((gs ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3] := by simp [List.append_assoc]
  rw [hsp]; change (evalDeMorganGatesK3 x _ []).getD (k + 3) .zero = _
  have hl2 : (((gs ++ [g0]) ++ [g1]) ++ [g2]).length = k + 3 := by simp [k]
  rw [← hl2, evalDeMorganGatesK3_snoc_getD]; dsimp only [g3, DeMorganGate.evalK3]
  have hv2 : (@DeMorganWire.gate n (k + 2)).evalK3 x (evalDeMorganGatesK3 x (((gs ++ [g0]) ++ [g1]) ++ [g2]) []) =
      K3.and (x v) (d₁.evalK3 x (evalDeMorganGatesK3 x gs [])) := by
    change (evalDeMorganGatesK3 x (((gs ++ [g0]) ++ [g1]) ++ [g2]) []).getD (k + 2) .zero = _
    have hl1 : ((gs ++ [g0]) ++ [g1]).length = k + 2 := by simp [k]
    rw [← hl1, evalDeMorganGatesK3_snoc_getD]; dsimp only [g2, DeMorganGate.evalK3]
    rw [show (gs ++ [g0]) ++ [g1] = gs ++ [g0, g1] from by simp, DeMorganWire.evalK3_append _ gs _ hd1]; rfl
  have hv1 : (@DeMorganWire.gate n (k + 1)).evalK3 x (evalDeMorganGatesK3 x (((gs ++ [g0]) ++ [g1]) ++ [g2]) []) =
      K3.and (d₀.evalK3 x (evalDeMorganGatesK3 x gs []))
        (K3.or (x v).not (d₁.evalK3 x (evalDeMorganGatesK3 x gs []))) := by
    have hpre : (@DeMorganWire.gate n (k + 1)).valid ((gs ++ [g0]) ++ [g1]).length = true := by
      simp [DeMorganWire.valid, k]
    rw [DeMorganWire.evalK3_append _ ((gs ++ [g0]) ++ [g1]) [g2] hpre]
    change (evalDeMorganGatesK3 x ((gs ++ [g0]) ++ [g1]) []).getD (k + 1) .zero = _
    have hl0 : (gs ++ [g0]).length = k + 1 := by simp [k]
    rw [← hl0, evalDeMorganGatesK3_snoc_getD]; dsimp only [g1, DeMorganGate.evalK3]
    rw [DeMorganWire.evalK3_append _ gs [g0] hd0]
    have hv0 : (@DeMorganWire.gate n k).evalK3 x (evalDeMorganGatesK3 x (gs ++ [g0]) []) =
        K3.or (x v).not (d₁.evalK3 x (evalDeMorganGatesK3 x gs [])) := by
      change (evalDeMorganGatesK3 x (gs ++ [g0]) []).getD k .zero = _
      rw [show k = gs.length from rfl, evalDeMorganGatesK3_snoc_getD]; rfl
    rw [hv0]
  rw [hv1, hv2]; rfl

private def subMuxSpec : {m : Nat} → (Fin m → K3) → (Assignment m → K3) → K3
  | 0, _, lv => lv (fun i => Fin.elim0 i)
  | _ + 1, y, lv => k3Mux1 (y 0)
      (subMuxSpec (fun j => y j.succ) (fun t => lv (Fin.cases false t)))
      (subMuxSpec (fun j => y j.succ) (fun t => lv (Fin.cases true t)))

private def appendMuxTree {n : Nat} : (m base : Nat) → base + m ≤ n →
    List (DeMorganGate n) → (Assignment m → DeMorganWire n) → List (DeMorganGate n) × DeMorganWire n
  | 0, _, _, gs, leaf => (gs, leaf (fun i => Fin.elim0 i))
  | m + 1, base, hbm, gs, leaf =>
      let r0 := appendMuxTree m (base + 1) (by omega) gs (fun t => leaf (Fin.cases false t))
      let r1 := appendMuxTree m (base + 1) (by omega) r0.1 (fun t => leaf (Fin.cases true t))
      DeMorganCircuit.appendMux1 r1.1 ⟨base, by omega⟩ r0.2 r1.2

private theorem appendMuxTree_spec {n : Nat} : ∀ (m base : Nat) (hbm : base + m ≤ n)
    (gs : List (DeMorganGate n)), (∀ i (hi : i < gs.length), gs[i].valid i = true) →
    ∀ (leaf : Assignment m → DeMorganWire n), (∀ a, (leaf a).valid gs.length = true) →
    let res := appendMuxTree m base hbm gs leaf
    res.1.length = gs.length + 4 * (2 ^ m - 1) ∧ (∃ ext, res.1 = gs ++ ext) ∧
    res.2.valid res.1.length = true ∧ (∀ i (hi : i < res.1.length), res.1[i].valid i = true) ∧
    ∀ x, res.2.evalK3 x (evalDeMorganGatesK3 x res.1 []) =
      subMuxSpec (fun j : Fin m => x ⟨base + j.val, by omega⟩)
        (fun a => (leaf a).evalK3 x (evalDeMorganGatesK3 x gs [])) := by
  intro m; induction m with
  | zero => intro base hbm gs _hgs leaf _hleaf; exact ⟨by simp [appendMuxTree],
      ⟨[], by simp [appendMuxTree]⟩, _hleaf _, _hgs, fun _ => rfl⟩
  | succ m ih =>
      intro base hbm gs hgs leaf hleaf
      obtain ⟨l0, ⟨e0, he0⟩, w0, wf0, k0⟩ := ih (base + 1) (by omega) gs hgs
        (fun t => leaf (Fin.cases false t)) (fun t => hleaf _)
      let r0 := appendMuxTree m (base + 1) (by omega) gs (fun t => leaf (Fin.cases false t))
      obtain ⟨l1, ⟨e1, he1⟩, w1, wf1, k1⟩ := ih (base + 1) (by omega) r0.1 wf0
        (fun t => leaf (Fin.cases true t)) (fun t => DeMorganWire.valid_mono (by rw [l0]; omega) (hleaf _))
      let r1 := appendMuxTree m (base + 1) (by omega) r0.1 (fun t => leaf (Fin.cases true t))
      have w0' : r0.2.valid r1.1.length = true := DeMorganWire.valid_mono (by rw [l1, l0]; omega) w0
      obtain ⟨lm, ⟨em, hem⟩, wm, wfm, km⟩ := appendMux1_spec r1.1 ⟨base, by omega⟩ r0.2 r1.2 w0' w1 wf1
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hmul : 4 * (2 ^ (m + 1) - 1) = 4 * (2 ^ m - 1) + 4 * (2 ^ m - 1) + 4 := by rw [Nat.pow_succ]; omega
      refine ⟨by dsimp only [appendMuxTree]; rw [lm, l1, l0, hmul]; omega,
        ⟨e0 ++ e1 ++ em, by dsimp only [appendMuxTree]; rw [hem, he1, he0]; simp only [List.append_assoc]⟩,
        wm, wfm, fun x => ?_⟩
      dsimp only [appendMuxTree]; rw [km, he1, DeMorganWire.evalK3_append _ _ _ w0, ← he1, k0 x, k1 x]
      have hk1' : (fun a => (leaf (Fin.cases true a)).evalK3 x (evalDeMorganGatesK3 x r0.1 [])) =
          (fun a => (leaf (Fin.cases true a)).evalK3 x (evalDeMorganGatesK3 x gs [])) := funext fun a => by
        rw [he0, DeMorganWire.evalK3_append _ gs e0 (hleaf _)]
      have hxsh : (fun j : Fin m => x ⟨base + 1 + j.val, by omega⟩) =
          (fun j : Fin m => x ⟨base + j.succ.val, by omega⟩) :=
        funext fun j => congrArg x (Fin.ext (by simp [Fin.val_succ]; omega))
      rw [hk1', hxsh]; rfl

private def splitJoin {m r : Nat} (a : Assignment m) (b : Assignment r) : Assignment (m + r) :=
  fun i => if hi : i.val < m then a ⟨i.val, hi⟩ else b ⟨i.val - m, by omega⟩

private def splitJoinK3 {m r : Nat} (x : Fin m → K3) (y : Fin r → K3) : Fin (m + r) → K3 :=
  fun i => if hi : i.val < m then x ⟨i.val, hi⟩ else y ⟨i.val - m, by omega⟩

private def prepJoin {m r : Nat} (b : Bool) (c : Assignment (m + r)) : Assignment ((m + 1) + r) :=
  fun i => if hi : i.val = 0 then b else c ⟨i.val - 1, by omega⟩

private def prepJoinK3 {m r : Nat} (v : K3) (z : Fin (m + r) → K3) : Fin ((m + 1) + r) → K3 :=
  fun i => if hi : i.val = 0 then v else z ⟨i.val - 1, by omega⟩

private theorem k3_eq_of_one_zero_iff {u w : K3} (h1 : u = .one ↔ w = .one)
    (h0 : u = .zero ↔ w = .zero) : u = w := by cases u <;> cases w <;> simp_all

private theorem subMuxSpec_hazardExt_split : ∀ (m r : Nat) (f : Assignment (m + r) → Bool)
    (x : Fin m → K3) (y : Fin r → K3),
    subMuxSpec x (fun top => hazardExt (fun bot => f (splitJoin top bot)) y) =
      hazardExt f (splitJoinK3 x y) := by
  intro m; induction m with
  | zero =>
      intro r f x y; simp only [subMuxSpec]
      have hres_eq : ∀ b : Assignment (0 + r), ResolvesVec (splitJoinK3 x y) b ↔
          ResolvesVec y (fun j : Fin r => b ⟨j.val, by omega⟩) := fun b =>
        ⟨fun hb j => by simpa [splitJoinK3] using hb ⟨j.val, by omega⟩,
         fun hy i => by simpa [splitJoinK3] using hy ⟨i.val, by omega⟩⟩
      have hsub_eq : ∀ b : Assignment (0 + r),
          splitJoin (fun i => Fin.elim0 i) (fun j : Fin r => b ⟨j.val, by omega⟩) = b :=
        fun b => funext fun i => by simp [splitJoin]
      refine k3_eq_of_one_zero_iff ?_ ?_ <;> [rw [hazardExt_eq_one_iff, hazardExt_eq_one_iff];
        rw [hazardExt_eq_zero_iff, hazardExt_eq_zero_iff]] <;>
        exact ⟨fun h b hb => by rw [← hsub_eq b]; exact h _ ((hres_eq b).mp hb),
          fun h bot hbot => h _ ((hres_eq _).mpr (by simpa [splitJoin] using hbot))⟩
  | succ m ih =>
      intro r f x y
      have hprep : ∀ (b : Bool) (t : Assignment m) (bot : Assignment r),
          prepJoin b (splitJoin t bot) = splitJoin (Fin.cases b t) bot := fun b t bot => by
        funext i; rcases i with ⟨_ | k, hk⟩
        · rfl
        · by_cases hkm : k < m
          · have h1 : k + 1 < m + 1 := by omega
            simp [prepJoin, splitJoin, hkm, h1]
          · have h1 : ¬ (k + 1 < m + 1) := by omega
            simp [prepJoin, splitJoin, hkm, h1]
      have hprepK : prepJoinK3 (x 0) (splitJoinK3 (fun j => x j.succ) y) = splitJoinK3 x y := by
        funext i; rcases i with ⟨_ | k, hk⟩
        · rfl
        · by_cases hkm : k < m
          · have h1 : k + 1 < m + 1 := by omega
            simp [prepJoinK3, splitJoinK3, hkm, h1]
          · have h1 : ¬ (k + 1 < m + 1) := by omega
            simp [prepJoinK3, splitJoinK3, hkm, h1]
      have hsplit (b : Bool) : subMuxSpec (fun j => x j.succ)
          (fun t => hazardExt (fun bot => f (splitJoin (Fin.cases b t) bot)) y) =
          hazardExt (fun c => f (prepJoin b c)) (splitJoinK3 (fun j => x j.succ) y) := by
        rw [← ih r (fun c => f (prepJoin b c)) (fun j => x j.succ) y]
        congr 1; funext t; congr 1; funext bot; rw [hprep b t bot]
      simp only [subMuxSpec, hsplit false, hsplit true, ← hprepK]
      set z := splitJoinK3 (fun j => x j.succ) y
      have hres_prep : ∀ (b : Bool) (c : Assignment (m + r)), ResolvesVec z c → (x 0).resolves b = true →
          ResolvesVec (prepJoinK3 (x 0) z) (prepJoin b c) := fun b c hzc hv ⟨k, hk⟩ => by
        cases k with | zero => simpa [prepJoinK3, prepJoin] using hv | succ k => exact hzc ⟨k, by omega⟩
      have hres_tail : ∀ (a : Assignment ((m + 1) + r)), ResolvesVec (prepJoinK3 (x 0) z) a →
          (x 0).resolves (a 0) = true ∧ ResolvesVec z (fun k => a ⟨k.val + 1, by omega⟩) ∧
          a = prepJoin (a 0) (fun k => a ⟨k.val + 1, by omega⟩) := fun a ha =>
        ⟨by simpa [prepJoinK3] using ha 0, fun k => ha ⟨k.val + 1, by omega⟩,
          funext fun i => by rcases i with ⟨_ | _, _⟩ <;> rfl⟩
      have hm1 : ∀ (v d0 d1 : K3), k3Mux1 v d0 d1 = .one ↔
          (v.resolves false = true → d0 = .one) ∧ (v.resolves true = true → d1 = .one) :=
        fun v d0 d1 => by cases v <;> cases d0 <;> cases d1 <;> decide
      have hm0 : ∀ (v d0 d1 : K3), k3Mux1 v d0 d1 = .zero ↔
          (v.resolves false = true → d0 = .zero) ∧ (v.resolves true = true → d1 = .zero) :=
        fun v d0 d1 => by cases v <;> cases d0 <;> cases d1 <;> decide
      refine k3_eq_of_one_zero_iff ?_ ?_
      · rw [hm1, hazardExt_eq_one_iff, hazardExt_eq_one_iff, hazardExt_eq_one_iff]
        refine ⟨fun ⟨hF, hT⟩ a ha => ?_, fun hall => ⟨fun hv c hc => hall _ (hres_prep false c hc hv),
          fun hv c hc => hall _ (hres_prep true c hc hv)⟩⟩
        obtain ⟨ha0, ht, he⟩ := hres_tail a ha; rw [he]
        cases hb : a 0 <;> [exact hF (hb ▸ ha0) _ ht; exact hT (hb ▸ ha0) _ ht]
      · rw [hm0, hazardExt_eq_zero_iff, hazardExt_eq_zero_iff, hazardExt_eq_zero_iff]
        refine ⟨fun ⟨hF, hT⟩ a ha => ?_, fun hall => ⟨fun hv c hc => hall _ (hres_prep false c hc hv),
          fun hv c hc => hall _ (hres_prep true c hc hv)⟩⟩
        obtain ⟨ha0, ht, he⟩ := hres_tail a ha; rw [he]
        cases hb : a 0 <;> [exact hF (hb ▸ ha0) _ ht; exact hT (hb ▸ ha0) _ ht]

private theorem subMuxSpec_eq_hazardExt {m : Nat} (g : Assignment m → Bool) (x : Fin m → K3) :
    subMuxSpec x (fun a => K3.ofBool (g a)) = hazardExt g x := by
  have h1 : (fun a : Assignment m => hazardExt (fun bot : Assignment 0 => g (splitJoin a bot))
      (fun i => Fin.elim0 i)) = fun a => K3.ofBool (g a) := funext fun a => by
    have heq : ∀ bot : Assignment 0, splitJoin a bot = a := fun _ => funext fun i => by dsimp [splitJoin]; simp
    cases hga : g a
    · exact (hazardExt_eq_zero_iff _ _).mpr fun bot _ => by rw [heq bot]; exact hga
    · exact (hazardExt_eq_one_iff _ _).mpr fun bot _ => by rw [heq bot]; exact hga
  have hx : splitJoinK3 x (fun i : Fin 0 => Fin.elim0 i) = x := funext fun i => by dsimp [splitJoinK3]; simp
  have hs := subMuxSpec_hazardExt_split m 0 g x (fun i => Fin.elim0 i)
  rw [h1, hx] at hs; exact hs

private def fnToCode : {k : Nat} → (Assignment k → Bool) → Nat
  | 0, g => if g (fun i => Fin.elim0 i) then 1 else 0
  | k + 1, g => fnToCode (fun t => g (Fin.cases false t)) +
      2 ^ (2 ^ k) * fnToCode (fun t => g (Fin.cases true t))

private def codeEval : (k : Nat) → Nat → Assignment k → Bool
  | 0, c, _ => decide (c % 2 = 1)
  | k + 1, c, a => if a 0 then codeEval k (c / 2 ^ (2 ^ k)) (fun j => a j.succ)
      else codeEval k (c % 2 ^ (2 ^ k)) (fun j => a j.succ)

private theorem fnToCode_lt : ∀ {k : Nat} (g : Assignment k → Bool), fnToCode g < 2 ^ (2 ^ k)
  | 0, g => by dsimp [fnToCode]; split_ifs <;> decide
  | k + 1, g => by
      have h0 := fnToCode_lt (fun t => g (Fin.cases false t)); have h1 := fnToCode_lt (fun t => g (Fin.cases true t))
      have hpow : 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
      dsimp only [fnToCode]; rw [hpow]; nlinarith

private theorem codeEval_fnToCode : ∀ {k : Nat} (g : Assignment k → Bool) (a : Assignment k),
    codeEval k (fnToCode g) a = g a
  | 0, g, a => by
      have ha : a = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      rw [ha]; dsimp only [fnToCode, codeEval]; cases g (fun i => Fin.elim0 i) <;> rfl
  | k + 1, g, a => by
      let B := 2 ^ (2 ^ k); have hB : 0 < B := Nat.one_le_pow _ _ (by decide)
      have h0 := fnToCode_lt (fun t => g (Fin.cases false t))
      have hre : Fin.cases (a 0) (fun j => a j.succ) = a := funext fun i => Fin.cases rfl (fun _ => rfl) i
      dsimp only [fnToCode, codeEval]; cases ha0 : a 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0, codeEval_fnToCode]; congr 1; exact ha0 ▸ hre
      · simp only [↓reduceIte]
        rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h0, Nat.zero_add, codeEval_fnToCode]
        congr 1; exact ha0 ▸ hre

private def buildTablesAux {n : Nat} (k base : Nat) (hkb : base + k ≤ n) :
    Nat → Nat → List (DeMorganGate n) → List (DeMorganWire n) → List (DeMorganGate n) × List (DeMorganWire n)
  | 0, _, gs, ws => (gs, ws)
  | rem + 1, cur, gs, ws =>
      let r := appendMuxTree k base hkb gs (fun a => .const (codeEval k cur a))
      buildTablesAux k base hkb rem (cur + 1) r.1 (ws ++ [r.2])

private theorem buildTablesAux_spec {n : Nat} (k base : Nat) (hkb : base + k ≤ n) :
    ∀ (rem cur : Nat) (gs : List (DeMorganGate n)) (ws : List (DeMorganWire n)),
      (∀ i (hi : i < gs.length), gs[i].valid i = true) → (∀ w ∈ ws, w.valid gs.length = true) →
      let res := buildTablesAux k base hkb rem cur gs ws
      res.1.length = gs.length + rem * (4 * (2 ^ k - 1)) ∧ (∃ ext, res.1 = gs ++ ext) ∧
      (∀ i (hi : i < res.1.length), res.1[i].valid i = true) ∧ (∀ w ∈ res.2, w.valid res.1.length = true) ∧
      res.2.length = ws.length + rem ∧ (∀ i < ws.length, res.2[i]? = ws[i]?) ∧
      ∀ j, j < rem → ∀ x, (res.2.getD (ws.length + j) (.const false)).evalK3 x
          (evalDeMorganGatesK3 x res.1 []) =
        hazardExt (codeEval k (cur + j)) (fun d : Fin k => x ⟨base + d.val, by omega⟩) := by
  intro rem; induction rem with
  | zero => intro cur gs ws hgs hws; exact ⟨by simp [buildTablesAux], ⟨[], by simp [buildTablesAux]⟩,
      hgs, hws, by simp [buildTablesAux], fun _ _ => rfl, fun _ hj => by cases hj⟩
  | succ rem ih =>
      intro cur gs ws hgs hws
      obtain ⟨hl, ⟨e1, he1⟩, hw1, hwf1, hk1⟩ := appendMuxTree_spec k base hkb gs hgs
        (fun a => .const (codeEval k cur a)) (fun _ => rfl)
      have hws' : ∀ w ∈ ws ++ [(appendMuxTree k base hkb gs fun a => .const (codeEval k cur a)).2],
          w.valid (appendMuxTree k base hkb gs fun a => .const (codeEval k cur a)).1.length = true := fun w hw =>
        (List.mem_append.mp hw).elim (fun h => DeMorganWire.valid_mono (by rw [hl]; omega) (hws w h))
          fun h => (List.mem_singleton.mp h) ▸ hw1
      obtain ⟨hl2, ⟨e2, he2⟩, hwf2, hws2, hlen2, hpre2, hk2⟩ := ih (cur + 1) _ _ hwf1 hws'
      refine ⟨by dsimp [buildTablesAux]; rw [hl2, hl]; ring,
        ⟨e1 ++ e2, by dsimp [buildTablesAux]; rw [he2, he1, List.append_assoc]⟩,
        hwf2, hws2, by dsimp [buildTablesAux]; rw [hlen2, List.length_append, List.length_singleton]; omega,
        fun i hi => by
          dsimp only [buildTablesAux]; rw [hpre2 i (by rw [List.length_append]; omega), List.getElem?_append_left hi],
        fun j hj x => ?_⟩
      cases j with
      | zero =>
          have hlt : ws.length < (ws ++ [(appendMuxTree k base hkb gs fun a => .const (codeEval k cur a)).2]).length :=
            by simp
          have hget : (buildTablesAux k base hkb (rem + 1) cur gs ws).2.getD (ws.length + 0) (.const false) =
              (appendMuxTree k base hkb gs fun a => .const (codeEval k cur a)).2 := by
            dsimp only [buildTablesAux]; simp only [Nat.add_zero, List.getD_eq_getElem?_getD]
            rw [hpre2 ws.length hlt, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          dsimp only [buildTablesAux] at hget ⊢
          rw [hget, he2, DeMorganWire.evalK3_append _ _ e2 hw1, hk1 x]
          have hconst : (fun a => (DeMorganWire.const (codeEval k cur a) : DeMorganWire n).evalK3 x
              (evalDeMorganGatesK3 x gs [])) = fun a => K3.ofBool (codeEval k (cur + 0) a) := funext fun _ => rfl
          rw [hconst, subMuxSpec_eq_hazardExt]
      | succ j' =>
          have h := hk2 j' (by omega) x
          rw [show ws.length + (j' + 1) =
            (ws ++ [(appendMuxTree k base hkb gs fun a => .const (codeEval k cur a)).2]).length + j' by simp; omega]
          rw [show cur + (j' + 1) = (cur + 1) + j' by omega]; exact h

/-- Constructive Lupanov–`MUX` hazard-free De Morgan DAG circuit for arbitrary `f : Assignment n → Bool`
(achieving size `≤ 64 * (2 ^ n / n)` for `n ≥ 4` and `≤ 4 * 2 ^ n` for all `n`). -/
def lupanovMuxCircuit {n : Nat} (f : Assignment n → Bool) : DeMorganCircuit n :=
  if hn : n < 17 then
    let r := appendMuxTree n 0 (by omega) [] (fun a => .const (f a)); { gates := r.1, output := r.2 }
  else
    let k := Nat.log 2 (n / 2); let m := n - k
    have hmn : m + k = n := by
      have hkn : k ≤ n := (Nat.lt_two_pow_self.le).trans
        ((Nat.pow_log_le_self 2 (by omega)).trans (Nat.div_le_self n 2))
      omega
    let res1 := buildTablesAux k m (by omega) (2 ^ (2 ^ k)) 0 [] []
    let fCast : Assignment (m + k) → Bool := fun v => f (fun i => v (Fin.cast hmn.symm i))
    let res2 := appendMuxTree m 0 (by omega) res1.1 (fun top =>
      res1.2.getD (fnToCode (fun bot => fCast (splitJoin top bot))) (.const false))
    { gates := res2.1, output := res2.2 }

private theorem two_mul_le_two_pow : ∀ u : Nat, 4 ≤ u → 2 * u ≤ 2 ^ u
  | 0, h | 1, h | 2, h | 3, h => by omega
  | 4, _ => by decide
  | u + 5, _ => by have ih := two_mul_le_two_pow (u + 4) (by omega); rw [Nat.pow_succ]; omega

private theorem sq_le_eight_two_pow_half : ∀ u : Nat, 4 ≤ u → u ^ 2 ≤ 8 * 2 ^ (u - u / 2) := by
  intro u hu; induction u using Nat.strong_induction_on with
  | h u ih =>
      by_cases h7 : u < 7
      · have hchk : (List.range 7).all (fun m => decide (!(4 ≤ m) || m ^ 2 ≤ 8 * 2 ^ (m - m / 2))) = true := by decide
        have := List.all_eq_true.mp hchk u (List.mem_range.mpr h7); simp_all
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ u by omega)
        have ih' := ih (d + 5) (by omega) (by omega)
        have hstep : (7 + d) - (7 + d) / 2 = ((d + 5) - (d + 5) / 2) + 1 := by omega
        calc (7 + d) ^ 2 ≤ 2 * (d + 5) ^ 2 := by nlinarith
          _ ≤ 2 * (8 * 2 ^ (d + 5 - (d + 5) / 2)) := Nat.mul_le_mul_left 2 ih'
          _ = 8 * 2 ^ (7 + d - (7 + d) / 2) := by rw [hstep, Nat.pow_succ]; ring

/-- **Jukna `O(2^n / n)` Hazard-Free DAG Upper Bound (`jukna_hazardFree_circuit_two_pow_div_n`):**
Every Boolean function `f : Assignment n → Bool` has a well-formed hazard-free De Morgan circuit
`lupanovMuxCircuit f` of size `≤ 4 * 2 ^ n` for all `n` and `≤ 64 * (2 ^ n / n)` for all `n ≥ 4`
(Jukna, *SIAM J. Discrete Math.* 2021, `doi:10.1137/20M1355240`). -/
theorem jukna_hazardFree_circuit_two_pow_div_n {n : Nat} (f : Assignment n → Bool) :
    (lupanovMuxCircuit f).IsHazardFreeFor f ∧
    (lupanovMuxCircuit f).size ≤ 4 * 2 ^ n ∧
    (4 ≤ n → (lupanovMuxCircuit f).size ≤ 64 * (2 ^ n / n)) := by
  by_cases hn : n < 17
  · obtain ⟨hl, _, hw, hwf, hk⟩ := @appendMuxTree_spec n n 0 (by omega) [] (fun _ h => by cases h)
      (fun a => .const (f a)) (fun _ => rfl)
    dsimp only [lupanovMuxCircuit]; simp only [hn, ↓reduceDIte]
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    refine ⟨⟨⟨hw, hwf⟩, fun x => ?_⟩,
      by dsimp [DeMorganCircuit.size]; rw [hl, List.length_nil, Nat.zero_add]; omega, fun hn4 => ?_⟩
    · rw [DeMorganCircuit.evalK3, hk x]
      have hx : (fun j : Fin n => x ⟨0 + j.val, by omega⟩) = x := funext fun j => congrArg x (Fin.ext (Nat.zero_add _))
      have hvc : (fun a => (DeMorganWire.const (f a) : DeMorganWire n).evalK3 x (evalDeMorganGatesK3 x [] [])) =
          fun a => K3.ofBool (f a) := funext fun _ => rfl
      rw [hx, hvc, subMuxSpec_eq_hazardExt]
    · have hsmall : (List.range 17).all (fun m => decide (!(4 ≤ m) || 4 * (2 ^ m - 1) ≤ 64 * (2 ^ m / m))) = true := by
        decide
      have hok := List.all_eq_true.mp hsmall n (List.mem_range.mpr hn)
      simp only [hn4, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hok
      dsimp [DeMorganCircuit.size]; rw [hl, List.length_nil, Nat.zero_add]; exact hok
  · have hn17 : 17 ≤ n := Nat.le_of_not_lt hn; let k := Nat.log 2 (n / 2); let m := n - k
    have hk_le : 2 ^ k ≤ n / 2 := Nat.pow_log_le_self 2 (by omega)
    have hkn : k ≤ n := (Nat.lt_two_pow_self.le).trans (hk_le.trans (Nat.div_le_self n 2))
    have hmn : m + k = n := by omega
    obtain ⟨hl1, _, hwf1, hws1, hlen1, _, hk1⟩ := @buildTablesAux_spec n k m (by omega) (2 ^ (2 ^ k)) 0 [] []
      (fun _ h => by cases h) (fun _ h => by cases h)
    let res1 := @buildTablesAux n k m (by omega) (2 ^ (2 ^ k)) 0 [] []
    let fCast : Assignment (m + k) → Bool := fun v => f (fun i => v (Fin.cast hmn.symm i))
    have hleaf_v : ∀ top : Assignment m,
        (res1.2.getD (fnToCode (fun bot => fCast (splitJoin top bot))) (.const false)).valid res1.1.length = true := by
      intro top; have hidx : fnToCode (fun bot => fCast (splitJoin top bot)) < res1.2.length := by
        rw [hlen1, List.length_nil, Nat.zero_add]; exact fnToCode_lt _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      exact hws1 _ (List.getElem_mem hidx)
    obtain ⟨hl2, _, hw2, hwf2, hk2⟩ := @appendMuxTree_spec n m 0 (by omega) res1.1 hwf1
      (fun top => res1.2.getD (fnToCode (fun bot => fCast (splitJoin top bot))) (.const false)) hleaf_v
    have hHF : (lupanovMuxCircuit f).IsHazardFreeFor f := by
      dsimp only [lupanovMuxCircuit]; simp only [hn, ↓reduceDIte]; refine ⟨⟨hw2, hwf2⟩, fun x => ?_⟩
      dsimp only [DeMorganCircuit.evalK3]; rw [hk2 x]
      have hlval : (fun top : Assignment m =>
          (res1.2.getD (fnToCode (fun bot => fCast (splitJoin top bot))) (.const false)).evalK3 x
            (evalDeMorganGatesK3 x res1.1 [])) = fun top => hazardExt (fun bot => fCast (splitJoin top bot))
            (fun d : Fin k => x ⟨m + d.val, by omega⟩) := funext fun top => by
        have hlt := fnToCode_lt (fun bot => fCast (splitJoin top bot))
        have hw' := hk1 (fnToCode (fun bot => fCast (splitJoin top bot))) hlt x
        simp only [List.length_nil, Nat.zero_add] at hw'; rw [hw']
        congr 1; funext bot; exact codeEval_fnToCode (fun bot => fCast (splitJoin top bot)) bot
      rw [hlval, subMuxSpec_hazardExt_split m k fCast _ _]
      have hx_cast : splitJoinK3 (fun j : Fin m => x ⟨0 + j.val, by omega⟩)
          (fun d : Fin k => x ⟨m + d.val, by omega⟩) = fun v : Fin (m + k) => x (Fin.cast hmn v) := by
        funext v; dsimp [splitJoinK3]; split_ifs with hlt
        · exact congrArg x (Fin.ext (Nat.zero_add _))
        · exact congrArg x (Fin.ext (by simp; omega))
      rw [hx_cast]
      have hres_cast : ∀ (b : Assignment n), ResolvesVec x b ↔ ResolvesVec
          (fun v : Fin (m + k) => x (Fin.cast hmn v)) (fun v : Fin (m + k) => b (Fin.cast hmn v)) := fun b =>
        ⟨fun hb v => hb (Fin.cast hmn v), fun hb i => by simpa using hb (Fin.cast hmn.symm i)⟩
      refine k3_eq_of_one_zero_iff ?_ ?_ <;> [rw [hazardExt_eq_one_iff, hazardExt_eq_one_iff];
        rw [hazardExt_eq_zero_iff, hazardExt_eq_zero_iff]] <;> exact ⟨fun h b hb => by
          simpa [fCast] using h (fun v => b (Fin.cast hmn v)) ((hres_cast b).mp hb), fun h b hb => by
          simpa [fCast] using h (fun i => b (Fin.cast hmn.symm i)) ((hres_cast _).mpr (by simpa using hb))⟩
    have hsz64 : (lupanovMuxCircuit f).size ≤ 64 * (2 ^ n / n) := by
      dsimp only [lupanovMuxCircuit]; simp only [hn, ↓reduceDIte]; dsimp [DeMorganCircuit.size]
      rw [hl2, hl1, List.length_nil, Nat.zero_add]
      have hdiv_ge : 16 * 2 ^ n ≤ 32 * (n * (2 ^ n / n)) := by
        have := Nat.div_add_mod (2 ^ n) n; have := Nat.mod_lt (2 ^ n) (by omega : 0 < n)
        have := two_mul_le_two_pow n (by omega); omega
      have hph1_mul : n * (2 ^ (2 ^ k) * (4 * (2 ^ k - 1))) ≤ 16 * 2 ^ n := by
        have hpow_half := sq_le_eight_two_pow_half n (by omega)
        have h1 : 2 ^ (2 ^ k) ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by decide) hk_le
        have h3 : n * (2 ^ (2 ^ k) * (4 * (2 ^ k - 1))) ≤ 2 * (n ^ 2 * 2 ^ (n / 2)) := by
          have := Nat.mul_le_mul h1 (show 4 * (2 ^ k - 1) ≤ 2 * n by omega); nlinarith
        have h4 : n ^ 2 * 2 ^ (n / 2) ≤ 8 * 2 ^ n := calc n ^ 2 * 2 ^ (n / 2)
            _ ≤ 8 * 2 ^ (n - n / 2) * 2 ^ (n / 2) := Nat.mul_le_mul_right _ hpow_half
            _ = 8 * (2 ^ (n - n / 2) * 2 ^ (n / 2)) := Nat.mul_assoc _ _ _
            _ = 8 * 2 ^ n := by rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.div_le_self n 2)]
        omega
      have hph2_mul : n * (4 * (2 ^ m - 1)) ≤ 16 * 2 ^ n := by
        have hlt_pow : n / 2 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (n / 2)
        have hn_le : n ≤ 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two] at hlt_pow; omega
        calc n * (4 * (2 ^ m - 1)) ≤ (4 * 2 ^ k) * (4 * 2 ^ m) := Nat.mul_le_mul hn_le (by omega)
          _ = 16 * (2 ^ m * 2 ^ k) := by ring
          _ = 16 * 2 ^ n := by rw [← Nat.pow_add, hmn]
      have hph1 := Nat.le_of_mul_le_mul_left (hph1_mul.trans (by rw [← Nat.mul_left_comm]; exact hdiv_ge)) (by omega)
      have hph2 := Nat.le_of_mul_le_mul_left (hph2_mul.trans (by rw [← Nat.mul_left_comm]; exact hdiv_ge)) (by omega)
      change 2 ^ (2 ^ k) * (4 * (2 ^ k - 1)) + 4 * (2 ^ m - 1) ≤ _; omega
    have h4pow : (lupanovMuxCircuit f).size ≤ 4 * 2 ^ n := by
      have := Nat.mul_le_mul_right (2 ^ n / n) (by omega : 16 ≤ n); have := Nat.mul_div_le (2 ^ n) n; omega
    exact ⟨hHF, h4pow, fun _ => hsz64⟩

/-- Every Boolean function `f : Assignment n → Bool` admits a hazard-free De Morgan circuit. -/
theorem hasHazardFreeDeMorganSizeLe_exists {n : Nat} (f : Assignment n → Bool) :
    ∃ s : Nat, HasHazardFreeDeMorganSizeLe f s :=
  ⟨(lupanovMuxCircuit f).size, lupanovMuxCircuit f, (jukna_hazardFree_circuit_two_pow_div_n f).1, le_rfl⟩

/-- Exact hazard-free De Morgan circuit complexity `L_u(f)` of `f : Assignment n → Bool`: minimum
size `s` over all well-formed De Morgan circuits computing `f` hazard-freely. -/
noncomputable def hazardFreeComplexity {n : Nat} (f : Assignment n → Bool) : Nat :=
  @Nat.find (HasHazardFreeDeMorganSizeLe f) (Classical.decPred _) (hasHazardFreeDeMorganSizeLe_exists f)

/-- Universality and minimality specification of `hazardFreeComplexity` (`L_u(f)`). -/
theorem hazardFreeComplexity_spec {n : Nat} (f : Assignment n → Bool) :
    HasHazardFreeDeMorganSizeLe f (hazardFreeComplexity f) ∧
    ∀ s, HasHazardFreeDeMorganSizeLe f s → hazardFreeComplexity f ≤ s :=
  ⟨@Nat.find_spec (HasHazardFreeDeMorganSizeLe f) (Classical.decPred _) (hasHazardFreeDeMorganSizeLe_exists f),
    fun _ hs => @Nat.find_min' (HasHazardFreeDeMorganSizeLe f) (Classical.decPred _)
      (hasHazardFreeDeMorganSizeLe_exists f) _ hs⟩

end PNP.HazardFreeCircuitCore
