import PNP.EFReflectionPrincipleCore
import PNP.ExtendedFregeTFNPWitnessing
import PNP.EFTFNPCanonicalPair
import PNP.OptimalProofSystems
import PNP.PV1BoundedArithmetic
import PNP.BussS12Witnessing

/-!
# Propositional Reflection Principles, Simulation, and Optimality for Extended Frege

This module builds on `PNP.EFReflectionPrincipleCore` to formalize the Krajíček–Pudlák (1989)
reflection-principle characterization of Extended Frege (`EF`) `p`-simulation and `p`-optimality,
together with its connections to bounded arithmetic (`PV₁` and Buss's `S¹₂`), canonical disjoint
`NP`-pairs (`PNP.EFTFNPCanonicalPair`), and Cook–Reckhow optimal proof systems
(`PNP.OptimalProofSystems`).

## Main Results

1. **Reflection Implies `p`-Simulation (`ef_proves_rfn_implies_ef_p_simulates`):** If `P` is a
   polynomial-size circuit proof system and `EF` has polynomial-size proofs of `rfnFormula P n m`,
   then `EF` polynomially simulates `P` on every formula `φ₀` (`fsize φ₀ ≤ n + 1`) by constant
   instantiation, closed verifier evaluation, and structural decoding of `encodeFormula φ₀`.
2. **`EF`-Verifiable `p`-Simulation Implies Reflection (`ef_p_simulates_implies_ef_proves_rfn`):**
   Conversely, any `EF`-verifiable polynomial-size circuit translator `T : EFVerifiableTrans P`
   into `efCodeSystem` composes with `EF`'s own polynomial-size self-reflection
   (`ef_proves_own_reflection_cubic`) to yield polynomial-size `EF` proofs of `rfnFormula P n m`.
3. **Unconditional Optimality Equivalence (`ef_p_optimal_iff_ef_proves_all_sound_rfn`):**
   `EF` is `p`-optimal among all sound polynomial-size circuit proof systems (`EFIsPOptimal`) if
   and only if `EF` has polynomial-size proofs of `rfnFormula P` for every sound polynomial-size
   circuit proof system `P` (`EFProvesAllSoundRfn`), proved unconditionally via the reflection-axiom
   proof system `rfnAxiomSystem P`, together with the separation template
   `rfn_separation_implies_no_p_simulation` and circuit-system `CoNP_Q4` implication
   `ef_proves_all_rfn_implies_poly_bounded_if_any`.
4. **Bounded-Arithmetic (`PV₁` / `S¹₂`), Canonical-Pair, and Optimal-Proof-System Synthesis
   (`s12_pv1_rfn_to_ef_simulation_bridge`, `ef_rfn_disjoint_pair_reduces_to_ef_canon_pair`,
   `ef_reflection_grand_synthesis`):** Connects `PV₁` and `S¹₂` reflection sentences and Buss's
   `Σ₁ᵇ` witnessing theorem for simulations to `CircuitProofSystem` soundness and reflection,
   bridges reflection disjoint `NP`-pairs to `concreteEFTFNPCanonPair botCircuitTFNP`, and connects
   `EF` optimality to `PNP.OptimalProofSystems.CoNP_Q4_Model`.

## Scope

Sections 1–4 (all propositional reflection, simulation, separation, and optimality equivalence
theorems) are proved constructively using only `[propext, Quot.sound]` with zero `Classical.choice`.
The `S¹₂` witnessing theorems in Section 5–6 inherit `Classical.choice` from
`PNP.BussS12Witnessing`, while the `PV₁` soundness theorems remain choice-free. Open conjectures
such as the existence of an optimal proof system, `NP = coNP`, or superpolynomial `EF` lower bounds
are neither assumed nor claimed.
-/

namespace PNP.EFReflectionPrinciple

open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing

/-! ## Section 1: Substitution Toolkit and Generic Evaluator Atoms -/

/-- Substitution of variable index `j` by the formula `σ j`. -/
def substN {a b : Nat} (σ : Nat → FregeFormula b) (φ : FregeFormula a) : FregeFormula b :=
  substFormula (fun v => σ v.val) φ

/-- `substN` is a formula homomorphism. -/
theorem isHom_substN {a b : Nat} (σ : Nat → FregeFormula b) : IsHom (substN (a := a) σ) :=
  ⟨rfl, fun _ _ => rfl⟩

/-- `substN` ignores variable lifting, which keeps variable indices. -/
theorem substN_lift {a b : Nat} (σ : Nat → FregeFormula b) (K : Nat) (φ : FregeFormula a) :
    substN σ (liftFormula K φ) = substN σ φ := by
  induction φ with
  | var v => rfl
  | falsum => rfl
  | imp x y ih₁ ih₂ =>
      show FregeFormula.imp (substN σ (liftFormula K x)) (substN σ (liftFormula K y)) = _
      rw [ih₁, ih₂]
      rfl

/-- `substN` of an in-range variable. -/
theorem substN_mkVar {a b : Nat} (σ : Nat → FregeFormula b) {i : Nat} (h : i < a) :
    substN σ (mkVar a i) = σ i := by
  rw [mkVar_of_lt h]
  rfl

/-- Composition of substitutions. -/
theorem substN_comp {a b c : Nat} (σ : Nat → FregeFormula c) (ρ : Nat → FregeFormula b)
    (φ : FregeFormula a) : substN σ (substN ρ φ) = substN (fun j => substN σ (ρ j)) φ := by
  induction φ with
  | var v => rfl
  | falsum => rfl
  | imp x y ih₁ ih₂ =>
      show FregeFormula.imp (substN σ (substN ρ x)) (substN σ (substN ρ y)) = _
      rw [ih₁, ih₂]
      rfl

/-- `substN` depends only on the substitution below the variable range of the formula. -/
theorem substN_congr {a b : Nat} {σ σ' : Nat → FregeFormula b} (φ : FregeFormula a)
    (h : ∀ j, j < a → σ j = σ' j) : substN σ φ = substN σ' φ := by
  induction φ with
  | var v => exact h v.val v.isLt
  | falsum => rfl
  | imp x y ih₁ ih₂ =>
      show FregeFormula.imp (substN σ x) (substN σ y) = FregeFormula.imp (substN σ' x) (substN σ' y)
      rw [ih₁, ih₂]

/-- Lifting is substitution of every variable by the variable with the same index. -/
theorem lift_eq_substN {a : Nat} (K : Nat) (φ : FregeFormula a) :
    liftFormula K φ = substN (fun j => mkVar (a + K) j) φ := by
  induction φ with
  | var v =>
      show FregeFormula.var (Fin.castAdd K v) = mkVar (a + K) v.val
      rw [mkVar_of_lt (Nat.lt_add_right K v.isLt)]
      rfl
  | falsum => rfl
  | imp x y ih₁ ih₂ =>
      show FregeFormula.imp (liftFormula K x) (liftFormula K y) = _
      rw [ih₁, ih₂]
      rfl

/-- Variable-range bound for a substituted formula. -/
theorem usesLt_substN {a b k k' : Nat} {σ : Nat → FregeFormula b} {φ : FregeFormula a}
    (hσ : ∀ j, j < k → j < a → formulaUsesVarsLt k' (σ j) = true)
    (hφ : formulaUsesVarsLt k φ = true) : formulaUsesVarsLt k' (substN σ φ) = true := by
  induction φ with
  | var v => exact hσ v.val (of_decide_eq_true hφ) v.isLt
  | falsum => rfl
  | imp x y ih₁ ih₂ =>
      have hφ' : (formulaUsesVarsLt k x && formulaUsesVarsLt k y) = true := hφ
      rw [Bool.and_eq_true] at hφ'
      exact usesLt_imp (ih₁ hφ'.1) (ih₂ hφ'.2)

/-- Homomorphisms commute with finite conjunctions of lists. -/
theorem IsHom.map_conj {a b : Nat} {h : FregeFormula a → FregeFormula b} (hh : IsHom h)
    (hs : List (FregeFormula a)) : h (fregeConj hs) = fregeConj (hs.map h) := by
  induction hs with
  | nil => exact hh.map_top
  | cons x rest ih =>
      show h (fregeAnd x (fregeConj rest)) = fregeAnd (h x) (fregeConj (rest.map h))
      rw [hh.map_and, ih]

/-- Guarded formula: `f i` inside the block of length `lim`, falsum outside. -/
def gbit {W : Nat} (lim : Nat) (f : Nat → FregeFormula W) (i : Nat) : FregeFormula W :=
  if i < lim then f i else .falsum

/-- Evaluator atoms over arbitrary formulas: `c idx` stands for bit `idx` of the formula code,
`a i` for assignment bit `i`, and `w u` for the value of node `u`. -/
def gAtoms {W : Nat} (n : Nat) (c a w : Nat → FregeFormula W) : NodeAtoms W where
  tV := fun u => gbit (codeLen n) c (u * rowWidth n)
  tI := fun u => gbit (codeLen n) c (u * rowWidth n + 1)
  tE := fun u => gbit (codeLen n) c (u * rowWidth n + 2)
  pl := fun u j => gbit (codeLen n) c (u * rowWidth n + 3 + n + j)
  pr := fun u j => gbit (codeLen n) c (u * rowWidth n + 3 + n + (n + 1) + j)
  rv := fun u => bigOr n (fun i => fregeAnd (gbit (codeLen n) c (u * rowWidth n + 3 + i))
    (gbit n a i))
  v := fun u => gbit (n + 1) w u

/-- A guarded formula depends only on the family inside the block. -/
theorem gbit_congr {W lim : Nat} {f g : Nat → FregeFormula W} (h : ∀ i, i < lim → f i = g i)
    (i : Nat) : gbit lim f i = gbit lim g i := by
  by_cases hi : i < lim
  · show (if i < lim then _ else _) = (if i < lim then _ else _)
    rw [ifPos hi, ifPos hi, h i hi]
  · show (if i < lim then _ else _) = (if i < lim then _ else _)
    rw [ifNeg hi, ifNeg hi]

/-- Homomorphisms commute with guarded formulas. -/
theorem IsHom.map_gbit {a b : Nat} {h : FregeFormula a → FregeFormula b} (hh : IsHom h)
    (lim : Nat) (f : Nat → FregeFormula a) (i : Nat) :
    h (gbit lim f i) = gbit lim (fun j => h (f j)) i := by
  by_cases hi : i < lim
  · show h (if i < lim then _ else _) = (if i < lim then _ else _)
    rw [ifPos hi, ifPos hi]
  · show h (if i < lim then _ else _) = (if i < lim then _ else _)
    rw [ifNeg hi, ifNeg hi]
    exact hh.bot

/-- The evaluator atoms `evalAtoms` are the generic atoms over the layout's variables. -/
theorem evalAtoms_eq_gAtoms (W n offA : Nat) :
    evalAtoms W n offA = gAtoms n (fun idx => mkVar W (0 + idx)) (fun i => mkVar W (offA + i))
      (fun u => mkVar W (offA + n + u)) := rfl

/-- Homomorphisms map generic evaluator gates to generic evaluator gates. -/
theorem IsHom.map_gGate {a b : Nat} {h : FregeFormula a → FregeFormula b} (hh : IsHom h)
    (n : Nat) (c a' w : Nat → FregeFormula a) (u : Nat) :
    h ((gAtoms n c a' w).gate u) =
      (gAtoms n (fun j => h (c j)) (fun j => h (a' j)) (fun j => h (w j))).gate u := by
  show h (gateF _ _ _ _ _ _) = gateF _ _ _ _ _ _
  simp only [gAtoms, hh.map_gateF, hh.map_bigOr, hh.map_and, hh.map_gbit]

/-- Homomorphisms map generic node values to generic node values. -/
theorem IsHom.map_gVal {a b : Nat} {h : FregeFormula a → FregeFormula b} (hh : IsHom h)
    (n : Nat) (c a' w : Nat → FregeFormula a) (u : Nat) :
    h ((gAtoms n c a' w).v u) =
      (gAtoms n (fun j => h (c j)) (fun j => h (a' j)) (fun j => h (w j))).v u :=
  hh.map_gbit _ _ _

/-- Generic evaluator atoms depend only on the three families inside their blocks. -/
theorem gAtoms_congr {W n : Nat} {c c' a a' w w' : Nat → FregeFormula W}
    (hc : ∀ i, i < codeLen n → c i = c' i) (ha : ∀ i, i < n → a i = a' i)
    (hw : ∀ i, i < n + 1 → w i = w' i) : gAtoms n c a w = gAtoms n c' a' w' := by
  have e1 : gbit (codeLen n) c = gbit (codeLen n) c' := funext (gbit_congr hc)
  have e2 : gbit n a = gbit n a' := funext (gbit_congr ha)
  have e3 : gbit (n + 1) w = gbit (n + 1) w' := funext (gbit_congr hw)
  unfold gAtoms
  rw [e1, e2, e3]

/-- Substituting the variables of the evaluator layout turns its gates into generic gates over
the substituted formulas. -/
theorem substN_evalGate {W W' n offA : Nat} (σ : Nat → FregeFormula W')
    (hW : offA + (n + (n + 1)) ≤ W) (hcl : codeLen n ≤ W) (u : Nat) :
    substN σ ((evalAtoms W n offA).gate u) =
      (gAtoms n (fun idx => σ idx) (fun i => σ (offA + i)) (fun j => σ (offA + n + j))).gate u := by
  rw [evalAtoms_eq_gAtoms, (isHom_substN σ).map_gGate]
  refine congrArg (fun A : NodeAtoms W' => A.gate u) (gAtoms_congr (fun i hi => ?_)
    (fun i hi => ?_) (fun i hi => ?_))
  · rw [substN_mkVar σ (by omega), Nat.zero_add]
  · exact substN_mkVar σ (by omega)
  · exact substN_mkVar σ (by omega)

/-- Substituting the variables of the evaluator layout in a node-value variable. -/
theorem substN_evalVal {W W' n offA : Nat} (σ : Nat → FregeFormula W')
    (hW : offA + (n + (n + 1)) ≤ W) {u : Nat} (hu : u ≤ n) :
    substN σ ((evalAtoms W n offA).v u) = σ (offA + n + u) := by
  show substN σ (bit W (offA + n) (n + 1) u) = _
  rw [bit_of_lt (Nat.lt_succ_of_le hu)]
  exact substN_mkVar σ (by omega)

/-- Number of nodes of a formula. -/
def fsize {N : Nat} : FregeFormula N → Nat
  | .var _ => 1
  | .falsum => 1
  | .imp x y => fsize x + fsize y + 1

/-- Every formula has at least one node. -/
theorem fsize_pos {N : Nat} (φ : FregeFormula N) : 1 ≤ fsize φ := by
  cases φ with
  | var v => exact Nat.le_refl 1
  | falsum => exact Nat.le_refl 1
  | imp x y => exact Nat.le_add_left 1 _

/-- The constant formula for a truth value: `⊤` for `true` and `⊥` for `false`. -/
def constF {W : Nat} : Bool → FregeFormula W
  | true => fregeTop
  | false => .falsum

namespace Der

variable {W : Nat} {T Γ : FregeFormula W → Prop}

/-- Evaluation of closed instances: if a substitution replaces every variable of `φ` by the
constant for its value under `t`, then the instance of `φ` is derivable when `φ` is true under
`t` and refutable when it is false, in a number of lines linear in the size of `φ`. -/
theorem closedEval {N : Nat} (t : Nat → Bool) (σ : Nat → FregeFormula W)
    (hσ : ∀ j, j < N → σ j = constF (t j)) (φ : FregeFormula N) :
    (evalN t φ = true → Der T Γ (substN σ φ) (50 * fsize φ)) ∧
      (evalN t φ = false → Der T Γ (substN σ φ).neg (50 * fsize φ)) := by
  induction φ with
  | var v =>
      have hv : substN σ (.var v) = constF (t v.val) := hσ v.val v.isLt
      constructor
      · intro h
        have h' : t v.val = true := h
        rw [hv, h']
        exact Der.le (Der.idI .falsum) (by show 5 ≤ 50 * 1; omega)
      · intro h
        have h' : t v.val = false := h
        rw [hv, h']
        exact Der.le (Der.idI .falsum) (by show 5 ≤ 50 * 1; omega)
  | falsum =>
      constructor
      · intro h
        cases h
      · intro _
        exact Der.le (Der.idI .falsum) (by show 5 ≤ 50 * 1; omega)
  | imp x y ih₁ ih₂ =>
      have hsz : fsize (.imp x y) = fsize x + fsize y + 1 := rfl
      constructor
      · intro h
        have h' : (!evalN t x || evalN t y) = true := h
        cases hy : evalN t y with
        | true => exact Der.le (Der.weak (ih₂.1 hy) (substN σ x)) (by rw [hsz]; omega)
        | false =>
            have hx : evalN t x = false := by
              rw [hy] at h'
              cases hxx : evalN t x with
              | false => rfl
              | true => rw [hxx] at h'; cases h'
            exact Der.le (Der.syll (ih₁.2 hx) (Der.exFalsoI (substN σ y))) (by rw [hsz]; omega)
      · intro h
        have h' : (!evalN t x || evalN t y) = false := h
        have hx : evalN t x = true := by
          cases hxx : evalN t x with
          | true => rfl
          | false => rw [hxx] at h'; cases h'
        have hy : evalN t y = false := by
          rw [hx] at h'
          exact h'
        exact Der.le (Der.app2 (fun _ g₁ g₂ =>
          Der.ded (H := (substN σ x).imp (substN σ y)) (X := .falsum)
            (Der.mp (Der.mp (Der.asm (Or.inr g₁)) Der.a0) (Der.asm (Or.inr g₂))))
          (ih₁.1 hx) (ih₂.2 hy)) (by rw [hsz]; omega)

/-- Conjunction introduction for a list of derivable formulas. -/
theorem conjI {c : Nat} : ∀ (hs : List (FregeFormula W)), (∀ φ, φ ∈ hs → Der T Γ φ c) →
    Der T Γ (fregeConj hs) (hs.length * (c + 25) + 5)
  | [], _ => Der.le (Der.idI .falsum) (Nat.le_add_left _ _)
  | x :: rest, h => by
      have h1 := conjI rest (fun φ hφ => h φ (List.mem_cons_of_mem _ hφ))
      have hE := Nat.add_mul rest.length 1 (c + 25)
      exact Der.le (Der.andI (h x List.mem_cons_self) h1) (by simp only [List.length_cons]; omega)

/-- Projection of a member out of a conjunction of a list. -/
theorem conjE : ∀ (hs : List (FregeFormula W)) {φ : FregeFormula W}, φ ∈ hs →
    Der T Γ ((fregeConj hs).imp φ) (165 * hs.length + 940)
  | [], _, hm => absurd hm List.not_mem_nil
  | x :: rest, φ, hm => by
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact Der.le (Der.ded (H := fregeAnd φ (fregeConj rest)) (Der.andEL Der.a0))
          (by simp only [List.length_cons]; omega)
      · exact Der.le (Der.syll (Der.ded (H := fregeAnd x (fregeConj rest)) (Der.andER Der.a0))
          (conjE rest hm')) (by simp only [List.length_cons]; omega)

/-- Cutting in a whole indexed family of lemmas. -/
theorem cutFamily {X : FregeFormula W} {c c' : Nat} (F : Nat → FregeFormula W) :
    ∀ (b : Nat), (∀ u, u < b → Der T Γ (F u) c) →
      Der T (fun x => (∃ u, u < b ∧ x = F u) ∨ Γ x) X c' → Der T Γ X (c' + b * c)
  | 0, _, h => Der.le (h.wk (fun γ g => g.elim
      (fun ⟨_, hu, _⟩ => absurd hu (Nat.not_lt_zero _)) id)) (Nat.le_add_right _ _)
  | b + 1, hF, h => by
      have hstep : Der T (fun x => (∃ u, u < b ∧ x = F u) ∨ Γ x) (F b) c :=
        (hF b (Nat.lt_succ_self b)).wk (fun _ g => Or.inr g)
      have hcut := Der.cut hstep (h.wk (fun γ g => by
        rcases g with ⟨u, hu, rfl⟩ | g
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with hlt | rfl
          · exact Or.inr (Or.inl ⟨u, hlt, rfl⟩)
          · exact Or.inl rfl
        · exact Or.inr (Or.inr g)))
      have hE := Nat.add_mul b 1 c
      exact Der.le (cutFamily F b (fun u hu => hF u (Nat.lt_succ_of_lt hu)) hcut) (by omega)

/-- A selection with all selector formulas equal to falsum is refuted. -/
theorem selNone (p X : Nat → FregeFormula W) : ∀ (b : Nat), (∀ j, j < b → p j = .falsum) →
    Der T Γ (bigOr b (fun j => fregeAnd (p j) (X j))).neg (85 * b + 5)
  | 0, _ => Der.le (Der.idI .falsum) (by omega)
  | b + 1, hp => by
      have h0 : Der T Γ (p b).neg 5 := by
        rw [hp b (Nat.lt_succ_self b)]
        exact Der.idI .falsum
      exact Der.le (Der.notOr (Der.andFalseL h0 (X b))
        (selNone p X b (fun j hj => hp j (Nat.lt_succ_of_lt hj)))) (by omega)

/-- A selection whose selector formulas are the constants of a one-hot vector at position `a`
is equivalent to the selected formula `X a`. -/
theorem selOneHot (p X : Nat → FregeFormula W) (a : Nat) : ∀ (b : Nat), a < b →
    (∀ j, j < b → p j = constF (decide (j = a))) →
    Der T Γ (fregeIff (bigOr b (fun j => fregeAnd (p j) (X j))) (X a)) (700 * b + 1200)
  | 0, ha, _ => absurd ha (Nat.not_lt_zero a)
  | b + 1, ha, hp => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hlt | rfl
      · have hpb : p b = .falsum := by
          rw [hp b (Nat.lt_succ_self b), decide_eq_false (by omega)]
          rfl
        have h0 : Der T Γ (p b).neg 5 := by
          rw [hpb]
          exact Der.idI .falsum
        have ih := selOneHot p X a b hlt (fun j hj => hp j (Nat.lt_succ_of_lt hj))
        exact Der.le (Der.iffTrans (Der.orFalseL (Der.andFalseL h0 (X b)) _) ih) (by omega)
      · have hpa : p a = fregeTop := by
          rw [hp a (Nat.lt_succ_self a), decide_eq_true rfl]
          rfl
        have h1 : Der T Γ (p a) 5 := by
          rw [hpa]
          exact Der.idI .falsum
        have hnone := Der.selNone (T := T) (Γ := Γ) p X a (fun j hj => by
          rw [hp j (Nat.lt_succ_of_lt hj), decide_eq_false (by omega)]
          rfl)
        exact Der.le (Der.iffTrans (Der.orFalseR (fregeAnd (p a) (X a)) hnone)
          (Der.andTrueL h1 (X a))) (by omega)

end Der

/-- A two-parameter size function is polynomially bounded in `n + m + 2`. -/
def PolyB (f : Nat → Nat → Nat) : Prop :=
  ∃ c k : Nat, ∀ n m : Nat, f n m ≤ c * (n + m + 2) ^ k

namespace PolyB

/-- Powers of a positive base are monotone in the exponent. -/
theorem pow_mono {N k k' : Nat} (hN : 1 ≤ N) (h : k ≤ k') : N ^ k ≤ N ^ k' :=
  Nat.pow_le_pow_right hN h

/-- Pointwise smaller functions inherit polynomial bounds. -/
theorem mono {f g : Nat → Nat → Nat} (h : ∀ n m, f n m ≤ g n m) (hg : PolyB g) : PolyB f := by
  obtain ⟨c, k, hc⟩ := hg
  exact ⟨c, k, fun n m => Nat.le_trans (h n m) (hc n m)⟩

/-- Constants are polynomially bounded. -/
theorem const (c : Nat) : PolyB (fun _ _ => c) :=
  ⟨c, 0, fun _ _ => Nat.le_of_eq (by rw [Nat.pow_zero, Nat.mul_one])⟩

/-- The first size parameter is polynomially bounded. -/
theorem fst : PolyB (fun n _ => n) :=
  ⟨1, 1, fun n m => by
    show n ≤ 1 * (n + m + 2) ^ 1
    rw [Nat.pow_one, Nat.one_mul]
    omega⟩

/-- The second size parameter is polynomially bounded. -/
theorem snd : PolyB (fun _ m => m) :=
  ⟨1, 1, fun n m => by
    show m ≤ 1 * (n + m + 2) ^ 1
    rw [Nat.pow_one, Nat.one_mul]
    omega⟩

/-- Sums of polynomially bounded functions are polynomially bounded. -/
theorem add {f g : Nat → Nat → Nat} (hf : PolyB f) (hg : PolyB g) :
    PolyB (fun n m => f n m + g n m) := by
  obtain ⟨c₁, k₁, h₁⟩ := hf
  obtain ⟨c₂, k₂, h₂⟩ := hg
  refine ⟨c₁ + c₂, k₁ + k₂, fun n m => ?_⟩
  have hN : 1 ≤ n + m + 2 := by omega
  have e1 := Nat.mul_le_mul_left c₁ (pow_mono hN (Nat.le_add_right k₁ k₂))
  have e2 := Nat.mul_le_mul_left c₂ (pow_mono hN (Nat.le_add_left k₂ k₁))
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_trans (h₁ n m) e1) (Nat.le_trans (h₂ n m) e2)

/-- Products of polynomially bounded functions are polynomially bounded. -/
theorem mul {f g : Nat → Nat → Nat} (hf : PolyB f) (hg : PolyB g) :
    PolyB (fun n m => f n m * g n m) := by
  obtain ⟨c₁, k₁, h₁⟩ := hf
  obtain ⟨c₂, k₂, h₂⟩ := hg
  refine ⟨c₁ * c₂, k₁ + k₂, fun n m => ?_⟩
  have e := Nat.mul_le_mul (h₁ n m) (h₂ n m)
  have e2 : c₁ * (n + m + 2) ^ k₁ * (c₂ * (n + m + 2) ^ k₂) =
      c₁ * c₂ * (n + m + 2) ^ (k₁ + k₂) := by
    rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm ((n + m + 2) ^ k₁)]
  exact Nat.le_trans e (Nat.le_of_eq e2)

/-- Re-parametrizing the second size parameter by a polynomially bounded function preserves
polynomial bounds. -/
theorem comp {f g : Nat → Nat → Nat} (hf : PolyB f) (hg : PolyB g) :
    PolyB (fun n m => f n (g n m)) := by
  obtain ⟨c₁, k₁, h₁⟩ := hf
  obtain ⟨c₂, k₂, h₂⟩ := hg
  refine ⟨c₁ * (c₂ + 1) ^ k₁, (k₂ + 1) * k₁, fun n m => ?_⟩
  have hN : 1 ≤ n + m + 2 := by omega
  have e1 : (n + m + 2) ^ k₂ ≤ (n + m + 2) ^ (k₂ + 1) := pow_mono hN (Nat.le_succ k₂)
  have e2 : n + m + 2 ≤ (n + m + 2) ^ (k₂ + 1) := by
    have h := pow_mono hN (Nat.succ_le_succ (Nat.zero_le k₂))
    rw [Nat.pow_one] at h
    exact h
  have e3 : n + g n m + 2 ≤ (c₂ + 1) * (n + m + 2) ^ (k₂ + 1) := by
    have h := Nat.le_trans (h₂ n m) (Nat.mul_le_mul_left c₂ e1)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have e4 := Nat.pow_le_pow_left e3 k₁
  rw [Nat.mul_pow, ← Nat.pow_mul] at e4
  have e5 := Nat.mul_le_mul_left c₁ e4
  rw [← Nat.mul_assoc] at e5
  exact Nat.le_trans (h₁ n (g n m)) e5

end PolyB

/-! ## Section 2: Reflection Implies Simulation (Krajíček–Pudlák, Direction 1) -/

/-- Lifting a constant formula. -/
theorem lift_constF {W : Nat} (K : Nat) (b : Bool) :
    liftFormula K (constF (W := W) b) = constF b := by
  cases b <;> rfl

/-- Constant formulas use no variables. -/
theorem usesLt_constF {W : Nat} (k : Nat) (b : Bool) :
    formulaUsesVarsLt k (constF (W := W) b) = true := by
  cases b <;> rfl

/-- Size of a biconditional. -/
theorem fsize_iff {W : Nat} (x y : FregeFormula W) :
    fsize (fregeIff x y) = 2 * fsize x + 2 * fsize y + 7 := by
  show fsize x + fsize y + 1 + (fsize y + fsize x + 1 + 1 + 1) + 1 + 1 + 1 = _
  omega

/-- Size of a variable-or-falsum atom. -/
theorem fsize_mkVar (W i : Nat) : fsize (mkVar W i) = 1 := by
  by_cases h : i < W
  · rw [mkVar_of_lt h]
    rfl
  · simp only [mkVar, h, ↓reduceDIte]
    rfl

/-- Bounded sum of a family of natural numbers. -/
def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | b + 1, f => f b + sumN b f

/-- Every summand is bounded by the bounded sum. -/
theorem le_sumN {b i : Nat} (hi : i < b) (f : Nat → Nat) : f i ≤ sumN b f := by
  induction b with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ b ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact Nat.le_trans (ih hlt) (Nat.le_add_left _ _)
      · exact Nat.le_add_right _ _

/-- Symbol size of a formula-gate circuit: number of gates plus the sizes of all gate formulas
and of the output formula. -/
def GateCircuit.symSize {N : Nat} (C : GateCircuit N) : Nat :=
  C.gateCount + fsize C.out + sumN C.gateCount (fun i => fsize (C.gates i))

/-- Each gate formula is no larger than the circuit's symbol size. -/
theorem GateCircuit.fsize_gate_le {N : Nat} (C : GateCircuit N) {i : Nat} (hi : i < C.gateCount) :
    fsize (C.gates i) ≤ C.symSize :=
  Nat.le_trans (le_sumN hi (fun i => fsize (C.gates i))) (Nat.le_add_left _ _)

/-- The output formula is no larger than the circuit's symbol size. -/
theorem GateCircuit.fsize_out_le {N : Nat} (C : GateCircuit N) : fsize C.out ≤ C.symSize :=
  Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

/-- The gate count is no larger than the circuit's symbol size. -/
theorem GateCircuit.gateCount_le {N : Nat} (C : GateCircuit N) : C.gateCount ≤ C.symSize :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- Constant formulas for the bits of a formula code. -/
def codeConst {W : Nat} (c : List Bool) : Nat → FregeFormula W :=
  fun idx => constF (bitsVal c idx)

/-- Evaluator atoms of the circuit coded by the bit string `c`: the code bits are constants, the
assignment occupies variables `0, ..., n - 1` and the node values variables `n, ..., 2n`. -/
def codeAtoms (n : Nat) (c : List Bool) : NodeAtoms (n + (n + 1)) :=
  gAtoms n (codeConst c) (fun i => mkVar _ i) (fun u => mkVar _ (n + u))

/-- Gate definitions of the circuit coded by `c`: the value variable of every node is equivalent
to its evaluator gate. -/
def codeHyps (n : Nat) (c : List Bool) : List (FregeFormula (n + (n + 1))) :=
  (List.range (n + 1)).map (fun u => fregeIff ((codeAtoms n c).v u) ((codeAtoms n c).gate u))

/-- The value variable of the root node of a coded circuit. -/
def codeGoal (n : Nat) : FregeFormula (n + (n + 1)) := mkVar _ (n + n)

/-- Line bound for instantiating a reflection proof at a concrete code and proof, in terms of
the verifier's symbol size `V` and the size parameter `n`. -/
def instCost (V n : Nat) : Nat := (V + n + 2) * (100 * V + 525) + 20

/-- Linear-arithmetic core of the size bound in `rfn_instantiate`. -/
theorem arith_inst {K L s X Y : Nat} (hsize : K + L ≤ s) (hmul : X ≤ Y) :
    K + (X + 5 + (3 * L + 1) + 1 + 6) ≤ 3 * s + (Y + 20) := by
  omega

/-- **Instantiating reflection (circuit form).** From an `EF`-proof of `rfnFormula P n m` and
an accepted `P`-proof `π₀` of the formula code `c`, substituting the constant bits of `c` and
`π₀` and the values of the verifier's gates yields an `EF`-derivation of the root value of the
circuit coded by `c` from that circuit's gate definitions, with only a linear overhead in the
reflection proof plus the cost of evaluating the closed verifier circuit. -/
theorem rfn_instantiate {P : CircuitProofSystem} {n m s : Nat} (h : EFProvesRfn P n m s)
    (c π₀ : List Bool) (hacc : P.accepts n m c π₀ = true) :
    ∃ δ : EFDeriv (codeHyps n c) (codeGoal n),
      δ.size ≤ 3 * s + instCost (P.verifier n m).symSize n := by
  obtain ⟨π, hπ⟩ := h
  have hBs : rfnBase P n m + (n + (n + 1)) = rfnW P n m := rfl
  have hcl : codeLen n ≤ rfnBase P n m := by
    show codeLen n ≤ codeLen n + P.proofLen n m + (P.verifier n m).gateCount
    omega
  -- Valuation of the verifier part and the substitution.
  let r1 : Nat → Bool := (P.verifier n m).run (P.verifier n m).gateCount
    (joinVal (codeLen n) (bitsVal c) (bitsVal π₀))
  let σN : Nat → FregeFormula (n + (n + 1) + π.extCount) := fun j =>
    if j < rfnBase P n m then constF (r1 j)
    else if j < rfnW P n m then mkVar _ (j - rfnBase P n m)
    else mkVar _ (n + (n + 1) + (j - rfnW P n m))
  have hσ1 : ∀ j, j < rfnBase P n m → σN j = constF (r1 j) := fun j hj => ifPos hj
  have hσ2 : ∀ i, i < n + (n + 1) → σN (rfnBase P n m + i) = mkVar _ i := by
    intro i hi
    show (if rfnBase P n m + i < rfnBase P n m then _ else
      if rfnBase P n m + i < rfnW P n m then _ else _) = _
    rw [ifNeg (by omega), ifPos (by omega), Nat.add_sub_cancel_left]
  have hσ3 : ∀ i (hi : i < π.extCount), σN (rfnW P n m + i) =
      .var ⟨n + (n + 1) + i, Nat.add_lt_add_left hi _⟩ := by
    intro i hi
    show (if rfnW P n m + i < rfnBase P n m then _ else
      if rfnW P n m + i < rfnW P n m then _ else _) = _
    rw [ifNeg (by omega), ifNeg (by omega), Nat.add_sub_cancel_left]
    exact mkVar_of_lt _
  have hr1 : ∀ j, j < codeLen n → r1 j = bitsVal c j := by
    intro j hj
    have h := (P.verifier n m).run_stable (Nat.zero_le (P.verifier n m).gateCount)
      (joinVal (codeLen n) (bitsVal c) (bitsVal π₀)) (j := j) (by omega)
    exact h.trans (ifPos hj)
  -- Extension definitions of the target derivation.
  let D : List (FregeFormula (n + (n + 1) + π.extCount)) :=
    (List.range π.extCount).map (fun k => substN σN (π.extDefs.getD k .falsum))
  have hDlen : D.length = π.extCount := by
    simp only [D, List.length_map, List.length_range]
  have hDget : ∀ k, k < π.extCount → D.getD k .falsum = substN σN (π.extDefs.getD k .falsum) := by
    intro k hk
    simp only [D, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some]
  have hDval : extDefsValid (n + (n + 1)) π.extCount 0 D = true := by
    show extDefsValid _ _ 0 ((List.range π.extCount).map _) = true
    rw [List.range_eq_range']
    refine extDefsValid_range _ π.extCount 0 (fun k hk => ?_)
    rw [Nat.zero_add]
    have hsrc := extDefsValid_getD π.extDefs 0 k π.extValid (by rw [π.extLen]; exact hk)
    rw [Nat.zero_add] at hsrc
    refine usesLt_substN (fun j hj _ => ?_) hsrc
    by_cases hj1 : j < rfnBase P n m
    · rw [hσ1 j hj1]
      exact usesLt_constF _ _
    · by_cases hj2 : j < rfnW P n m
      · show formulaUsesVarsLt _ (if j < rfnBase P n m then _ else
          if j < rfnW P n m then _ else _) = true
        rw [ifNeg hj1, ifPos hj2]
        exact usesLt_mkVar (by omega)
      · show formulaUsesVarsLt _ (if j < rfnBase P n m then _ else
          if j < rfnW P n m then _ else _) = true
        rw [ifNeg hj1, ifNeg hj2]
        exact usesLt_mkVar (by omega)
  -- Replay of the reflection proof under the substitution.
  have hrep := replay (T := Prim (codeHyps n c) D) (Γ := Prim (codeHyps n c) D) π
    (fun v => σN v.val) (fun _ hm => absurd hm List.not_mem_nil)
    (fun i hi hl => by
      rw [hσ3 i hi]
      have hp := Prim.extFwd (hyps := codeHyps n c) (D := D) i hi (by rw [hDlen]; exact hi)
      rw [hDget i hi] at hp
      exact hp)
    (fun i hi hl => by
      rw [hσ3 i hi]
      have hp := Prim.extBwd (hyps := codeHyps n c) (D := D) i hi (by rw [hDlen]; exact hi)
      rw [hDget i hi] at hp
      exact hp)
  have hrep' : Der (Prim (codeHyps n c) D) (fun _ => False)
      (substN σN (liftFormula π.extCount (rfnFormula P n m))) (3 * π.steps.length + 1) :=
    hrep.mono (fun _ t => Or.inl t) (fun _ g => Or.inl g)
  rw [substN_lift] at hrep'
  have hform : substN σN (rfnFormula P n m) =
      (fregeConj ((rfnHyps P n m).map (substN σN))).imp (substN σN (rfnGoal P n m)) := by
    show FregeFormula.imp (substN σN (fregeConj (rfnHyps P n m))) _ = _
    rw [(isHom_substN σN).map_conj]
    rfl
  have hgoal : substN σN (rfnGoal P n m) = liftFormula π.extCount (codeGoal n) := by
    show substN σN ((evalAtoms (rfnW P n m) n (rfnBase P n m)).v n) = _
    have e : rfnBase P n m + n + n = rfnBase P n m + (n + n) := Nat.add_assoc _ _ _
    rw [substN_evalVal σN (Nat.le_of_eq hBs) (Nat.le_refl n), e, hσ2 _ (by omega)]
    exact (lift_mkVar _ (by omega)).symm
  rw [hform, hgoal] at hrep'
  -- Every substituted reflection hypothesis is derivable.
  have hhyp : ∀ φ, φ ∈ (rfnHyps P n m).map (substN σN) →
      Der (Prim (codeHyps n c) D) (fun _ => False) φ (100 * (P.verifier n m).symSize + 500) := by
    intro φ hφ
    obtain ⟨h0, hm, rfl⟩ := List.mem_map.mp hφ
    rcases rfnHyps_cases P n m hm with ⟨i, hi, rfl⟩ | rfl | ⟨u, hu, rfl⟩
    · rw [substN_lift]
      have hev : evalN r1 (fregeIff (mkVar _ (codeLen n + P.proofLen n m + i))
          ((P.verifier n m).gates i)) = true := by
        rw [evalN_iff, evalN_mkVar r1 (by omega)]
        exact beq_iff_eq.mpr ((P.verifier n m).run_gate hi (Nat.le_refl _) _)
      have hsz := (P.verifier n m).fsize_gate_le hi
      exact Der.le ((Der.closedEval r1 σN hσ1 _).1 hev)
        (by rw [fsize_iff, fsize_mkVar]; omega)
    · rw [substN_lift]
      have hsz := (P.verifier n m).fsize_out_le
      exact Der.le ((Der.closedEval r1 σN hσ1 _).1 hacc) (by omega)
    · have hmem : fregeIff ((codeAtoms n c).v u) ((codeAtoms n c).gate u) ∈ codeHyps n c :=
        List.mem_map.mpr ⟨u, List.mem_range.mpr (Nat.lt_succ_of_le hu), rfl⟩
      have heq : substN σN (fregeIff ((rfnAtoms P n m).v u) ((rfnAtoms P n m).gate u)) =
          liftFormula π.extCount (fregeIff ((codeAtoms n c).v u) ((codeAtoms n c).gate u)) := by
        have hA : gAtoms n (fun idx => σN idx) (fun i => σN (rfnBase P n m + i))
            (fun j => σN (rfnBase P n m + n + j)) =
            gAtoms n (fun j => liftFormula π.extCount (codeConst c j))
              (fun j => liftFormula π.extCount (mkVar (n + (n + 1)) j))
              (fun j => liftFormula π.extCount (mkVar (n + (n + 1)) (n + j))) := by
          refine gAtoms_congr (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
          · rw [hσ1 i (by omega), hr1 i hi]
            exact (lift_constF _ _).symm
          · rw [hσ2 i (by omega)]
            exact (lift_mkVar _ (by omega)).symm
          · have e : rfnBase P n m + n + i = rfnBase P n m + (n + i) := Nat.add_assoc _ _ _
            rw [e, hσ2 _ (by omega)]
            exact (lift_mkVar _ (by omega)).symm
        have hv1 : substN σN ((rfnAtoms P n m).v u) =
            liftFormula π.extCount (mkVar (n + (n + 1)) (n + u)) := by
          have e : rfnBase P n m + n + u = rfnBase P n m + (n + u) := Nat.add_assoc _ _ _
          show substN σN ((evalAtoms (rfnW P n m) n (rfnBase P n m)).v u) = _
          rw [substN_evalVal σN (Nat.le_of_eq hBs) hu, e, hσ2 _ (by omega)]
          exact (lift_mkVar _ (by omega)).symm
        have hv2 : liftFormula π.extCount ((codeAtoms n c).v u) =
            liftFormula π.extCount (mkVar (n + (n + 1)) (n + u)) :=
          congrArg (liftFormula π.extCount) (ifPos (Nat.lt_succ_of_le hu))
        have hg1 : substN σN ((rfnAtoms P n m).gate u) =
            (gAtoms n (fun j => liftFormula π.extCount (codeConst c j))
              (fun j => liftFormula π.extCount (mkVar (n + (n + 1)) j))
              (fun j => liftFormula π.extCount (mkVar (n + (n + 1)) (n + j)))).gate u := by
          show substN σN ((evalAtoms (rfnW P n m) n (rfnBase P n m)).gate u) = _
          rw [substN_evalGate σN (Nat.le_of_eq hBs) (by omega) u, hA]
        have hg2 : liftFormula π.extCount ((codeAtoms n c).gate u) =
            (gAtoms n (fun j => liftFormula π.extCount (codeConst c j))
              (fun j => liftFormula π.extCount (mkVar (n + (n + 1)) j))
              (fun j => liftFormula π.extCount (mkVar (n + (n + 1)) (n + j)))).gate u :=
          (isHom_lift _ _).map_gGate n _ _ _ u
        rw [(isHom_substN σN).map_iff, (isHom_lift _ _).map_iff, hv1, hv2, hg1, hg2]
      rw [heq]
      exact Der.le (Der.thy (Prim.hyp hmem)) (by omega)
  have hconj := Der.conjI _ hhyp
  have hfin := Der.mp hconj hrep'
  obtain ⟨δ, hδ⟩ := Der.toEFDeriv hDlen hDval hfin
  refine ⟨δ, Nat.le_trans hδ ?_⟩
  have hlen : ((rfnHyps P n m).map (substN σN)).length = (P.verifier n m).gateCount + (n + 2) := by
    rw [List.length_map, rfnHyps_length]
  have hG := (P.verifier n m).gateCount_le
  have hsize : π.extCount + π.steps.length ≤ s := hπ
  have hmul : ((P.verifier n m).gateCount + (n + 2)) * (100 * (P.verifier n m).symSize + 500 + 25) ≤
      ((P.verifier n m).symSize + n + 2) * (100 * (P.verifier n m).symSize + 525) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [hlen]
  exact arith_inst hsize hmul

/-- Description of one node of a formula table: falsum, the variable `x_i`, or the implication
between the earlier nodes `a` and `b`. -/
inductive Node where
  | bot
  | var (i : Nat)
  | imp (a b : Nat)

/-- Bit `r` of the row encoding a node: a variable node sets flag `0` and variable selector `i`;
an implication node sets flag `1`, left selector `a` and right selector `b`. -/
def nodeBit (n : Nat) : Node → Nat → Bool
  | .bot, _ => false
  | .var i, r => decide (r = 0 ∨ r = 3 + i)
  | .imp a b, r => decide (r = 1 ∨ r = 3 + n + a ∨ r = 3 + n + (n + 1) + b)

/-- Node at relative position `p` of the post-order layout of `φ` starting at table index
`off` (the root of `φ` is laid out last). -/
def nodeAt {n : Nat} : FregeFormula n → Nat → Nat → Node
  | .var v, _, _ => .var v.val
  | .falsum, _, _ => .bot
  | .imp x y, off, p =>
      if p < fsize x then nodeAt x off p
      else if p < fsize x + fsize y then nodeAt y (off + fsize x) (p - fsize x)
      else .imp (off + fsize x - 1) (off + fsize x + fsize y - 1)

/-- Subformula of `φ` at relative position `p` of its post-order layout. -/
def subAt {n : Nat} : FregeFormula n → Nat → FregeFormula n
  | .var v, _ => .var v
  | .falsum, _ => .falsum
  | .imp x y, p =>
      if p < fsize x then subAt x p
      else if p < fsize x + fsize y then subAt y (p - fsize x)
      else .imp x y

/-- The last position of the post-order layout holds the formula itself. -/
theorem subAt_root {n : Nat} (φ : FregeFormula n) : subAt φ (fsize φ - 1) = φ := by
  cases φ with
  | var v => rfl
  | falsum => rfl
  | imp x y =>
      show (if fsize x + fsize y + 1 - 1 < fsize x then _
        else if fsize x + fsize y + 1 - 1 < fsize x + fsize y then _ else _) = _
      rw [ifNeg (by omega), ifNeg (by omega)]

/-- Consistency of a node description at relative position `p` with the subformula there. -/
def NodeOK {n : Nat} (φ : FregeFormula n) (off p : Nat) : Node → Prop
  | .bot => subAt φ p = .falsum
  | .var i => ∃ h : i < n, subAt φ p = .var ⟨i, h⟩
  | .imp a b => off ≤ a ∧ a < off + p ∧ off ≤ b ∧ b < off + p ∧
      subAt φ p = .imp (subAt φ (a - off)) (subAt φ (b - off))

/-- The post-order layout is consistent: every node describes the subformula at its position in
terms of the subformulas at its (earlier) child positions. -/
theorem nodeAt_spec {n : Nat} (φ : FregeFormula n) :
    ∀ (off p : Nat), p < fsize φ → NodeOK φ off p (nodeAt φ off p) := by
  induction φ with
  | var v => intro off p _; exact ⟨v.isLt, rfl⟩
  | falsum => intro off p _; rfl
  | imp x y ih₁ ih₂ =>
      intro off p hp
      have hp' : p < fsize x + fsize y + 1 := hp
      have hx := fsize_pos x
      have hy := fsize_pos y
      by_cases h1 : p < fsize x
      · have hn : nodeAt (.imp x y) off p = nodeAt x off p := ifPos h1
        have hs : ∀ q, q < fsize x → subAt (.imp x y) q = subAt x q := fun q hq => ifPos hq
        rw [hn]
        have ih := ih₁ off p h1
        generalize nodeAt x off p = nd at ih
        cases nd with
        | bot => exact (hs p h1).trans ih
        | var i =>
            obtain ⟨hi, he⟩ := ih
            exact ⟨hi, (hs p h1).trans he⟩
        | imp a b =>
            obtain ⟨ha1, ha2, hb1, hb2, he⟩ := ih
            refine ⟨ha1, ha2, hb1, hb2, ?_⟩
            rw [hs p h1, hs (a - off) (by omega), hs (b - off) (by omega)]
            exact he
      · by_cases h2 : p < fsize x + fsize y
        · have hn : nodeAt (.imp x y) off p = nodeAt y (off + fsize x) (p - fsize x) := by
            show (if p < fsize x then _ else if p < fsize x + fsize y then _ else _) = _
            rw [ifNeg h1, ifPos h2]
          have hs : ∀ q, fsize x ≤ q → q < fsize x + fsize y →
              subAt (.imp x y) q = subAt y (q - fsize x) := by
            intro q hq1 hq2
            show (if q < fsize x then _ else if q < fsize x + fsize y then _ else _) = _
            rw [ifNeg (by omega), ifPos hq2]
          rw [hn]
          have ih := ih₂ (off + fsize x) (p - fsize x) (by omega)
          generalize nodeAt y (off + fsize x) (p - fsize x) = nd at ih
          cases nd with
          | bot => exact (hs p (by omega) h2).trans ih
          | var i =>
              obtain ⟨hi, he⟩ := ih
              exact ⟨hi, (hs p (by omega) h2).trans he⟩
          | imp a b =>
              obtain ⟨ha1, ha2, hb1, hb2, he⟩ := ih
              refine ⟨by omega, by omega, by omega, by omega, ?_⟩
              rw [hs p (by omega) h2, hs (a - off) (by omega) (by omega),
                hs (b - off) (by omega) (by omega), he]
              have ea : a - (off + fsize x) = a - off - fsize x := by omega
              have eb : b - (off + fsize x) = b - off - fsize x := by omega
              rw [ea, eb]
        · have hn : nodeAt (.imp x y) off p =
              .imp (off + fsize x - 1) (off + fsize x + fsize y - 1) := by
            show (if p < fsize x then _ else if p < fsize x + fsize y then _ else _) = _
            rw [ifNeg h1, ifNeg h2]
          have hs0 : subAt (.imp x y) p = .imp x y := by
            show (if p < fsize x then _ else if p < fsize x + fsize y then _ else _) = _
            rw [ifNeg h1, ifNeg h2]
          have hsa : subAt (.imp x y) (off + fsize x - 1 - off) = x := by
            have e : off + fsize x - 1 - off = fsize x - 1 := by omega
            rw [e]
            show (if fsize x - 1 < fsize x then _ else _) = _
            rw [ifPos (by omega)]
            exact subAt_root x
          have hsb : subAt (.imp x y) (off + fsize x + fsize y - 1 - off) = y := by
            have e : off + fsize x + fsize y - 1 - off = fsize x + fsize y - 1 := by omega
            rw [e]
            show (if fsize x + fsize y - 1 < fsize x then _
              else if fsize x + fsize y - 1 < fsize x + fsize y then _ else _) = _
            rw [ifNeg (by omega), ifPos (by omega)]
            have e2 : fsize x + fsize y - 1 - fsize x = fsize y - 1 := by omega
            rw [e2]
            exact subAt_root y
          rw [hn]
          refine ⟨by omega, by omega, by omega, by omega, ?_⟩
          rw [hs0, hsa, hsb]

/-- Node at table index `u` of the code of `φ`: the table has `n + 1` nodes, the post-order
layout of `φ` occupies the last `fsize φ` of them, and the unused front nodes denote falsum. -/
def nodeOf {n : Nat} (φ : FregeFormula n) (u : Nat) : Node :=
  if u < n + 1 - fsize φ then .bot else nodeAt φ (n + 1 - fsize φ) (u - (n + 1 - fsize φ))

/-- Formula denoted by table node `u` of the code of `φ`. -/
def nodeForm {n : Nat} (φ : FregeFormula n) (u : Nat) : FregeFormula n :=
  if u < n + 1 - fsize φ then .falsum else subAt φ (u - (n + 1 - fsize φ))

/-- The canonical code `encodeFormula φ` of a formula of at most `n + 1` nodes over `n`
variables: the bit string of its post-order node table. -/
def encodeFormula {n : Nat} (φ : FregeFormula n) : List Bool :=
  (List.range (codeLen n)).map
    (fun idx => nodeBit n (nodeOf φ (idx / rowWidth n)) (idx % rowWidth n))

/-- The root node of the code of `φ` denotes `φ`. -/
theorem nodeForm_root {n : Nat} (φ : FregeFormula n) (hsz : fsize φ ≤ n + 1) :
    nodeForm φ n = φ := by
  have hp := fsize_pos φ
  show (if n < n + 1 - fsize φ then _ else _) = _
  rw [ifNeg (by omega)]
  have e : n - (n + 1 - fsize φ) = fsize φ - 1 := by omega
  rw [e]
  exact subAt_root φ

/-- Consistency of a node description at table index `u` with formulas `F` for the nodes and
`X` for the variables. -/
def DecodeOK {M : Nat} (n : Nat) (X F : Nat → FregeFormula M) (u : Nat) : Node → Prop
  | .bot => F u = .falsum
  | .var i => i < n ∧ F u = X i
  | .imp a b => a < u ∧ b < u ∧ F u = (F a).imp (F b)

/-- The node table of the code of `φ` is consistent with the formulas `nodeForm φ u`. -/
theorem nodeOf_spec {n : Nat} (φ : FregeFormula n) (hsz : fsize φ ≤ n + 1) {u : Nat}
    (hu : u ≤ n) :
    DecodeOK n (fun i => mkVar n i) (nodeForm φ) u (nodeOf φ u) := by
  by_cases h : u < n + 1 - fsize φ
  · have hn : nodeOf φ u = .bot := ifPos h
    rw [hn]
    exact ifPos h
  · have hn : nodeOf φ u = nodeAt φ (n + 1 - fsize φ) (u - (n + 1 - fsize φ)) := ifNeg h
    have hf : ∀ q, ¬ q < n + 1 - fsize φ → nodeForm φ q = subAt φ (q - (n + 1 - fsize φ)) :=
      fun q hq => ifNeg hq
    have hspec := nodeAt_spec φ (n + 1 - fsize φ) (u - (n + 1 - fsize φ)) (by omega)
    rw [hn]
    generalize nodeAt φ (n + 1 - fsize φ) (u - (n + 1 - fsize φ)) = nd at hspec
    cases nd with
    | bot => exact (hf u h).trans hspec
    | var i =>
        obtain ⟨hi, he⟩ := hspec
        refine ⟨hi, ?_⟩
        show nodeForm φ u = mkVar n i
        rw [hf u h, he, mkVar_of_lt hi]
    | imp a b =>
        obtain ⟨ha1, ha2, hb1, hb2, he⟩ := hspec
        refine ⟨by omega, by omega, ?_⟩
        rw [hf u h, hf a (by omega), hf b (by omega)]
        exact he

/-- Positions inside a row of a formula code lie inside the code. -/
theorem rowIdx_lt {n u f : Nat} (hu : u ≤ n) (hf : f < rowWidth n) :
    u * rowWidth n + f < codeLen n := by
  have h1 : (u + 1) * rowWidth n ≤ (n + 1) * rowWidth n :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ hu)
  have h2 : (u + 1) * rowWidth n = u * rowWidth n + rowWidth n := Nat.succ_mul u _
  show u * rowWidth n + f < (n + 1) * rowWidth n
  omega

/-- Bit `f` of row `u` of the code of `φ` is the corresponding bit of its node description. -/
theorem encodeFormula_bit {n : Nat} (φ : FregeFormula n) {u f : Nat} (hu : u ≤ n)
    (hf : f < rowWidth n) :
    bitsVal (encodeFormula φ) (u * rowWidth n + f) = nodeBit n (nodeOf φ u) f := by
  have hpos : 0 < rowWidth n := Nat.lt_of_le_of_lt (Nat.zero_le f) hf
  have hdiv : (u * rowWidth n + f) / rowWidth n = u := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hf, Nat.add_zero]
  have hmod : (u * rowWidth n + f) % rowWidth n = f := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hf]
  unfold encodeFormula
  rw [bitsVal_map_range _ (rowIdx_lt hu hf), hdiv, hmod]

/-- Row atoms of the generic evaluator over the constant bits of the code of `φ`. -/
theorem codeConst_row {M n : Nat} (φ : FregeFormula n) {u f : Nat} (hu : u ≤ n)
    (hf : f < rowWidth n) :
    gbit (W := M) (codeLen n) (codeConst (encodeFormula φ)) (u * rowWidth n + f) =
      constF (nodeBit n (nodeOf φ u) f) := by
  show (if u * rowWidth n + f < codeLen n then _ else _) = _
  rw [ifPos (rowIdx_lt hu hf)]
  show constF (bitsVal (encodeFormula φ) (u * rowWidth n + f)) = _
  rw [encodeFormula_bit φ hu hf]

/-- **Decoding one node inside `EF`.** For the code of `φ`, the formula denoted by table node
`u` is provably equivalent to that node's evaluator gate over the constant code bits, the
variable formulas `X`, and the node formulas `F` of the earlier nodes. -/
theorem Der.nodeDecode {M n : Nat} {T Γ : FregeFormula M → Prop} (φ : FregeFormula n)
    (X F : Nat → FregeFormula M) {u : Nat} (hu : u ≤ n)
    (hOK : DecodeOK n X F u (nodeOf φ u)) :
    Der T Γ (fregeIff (F u) ((gAtoms n (codeConst (encodeFormula φ)) X F).gate u))
      (1400 * n + 6000) := by
  have hrw : rowWidth n = 3 + n + 2 * (n + 1) := rfl
  have c0 : gbit (W := M) (codeLen n) (codeConst (encodeFormula φ)) (u * rowWidth n) =
      constF (nodeBit n (nodeOf φ u) 0) := codeConst_row φ hu (f := 0) (by omega)
  have c1 : gbit (W := M) (codeLen n) (codeConst (encodeFormula φ)) (u * rowWidth n + 1) =
      constF (nodeBit n (nodeOf φ u) 1) := codeConst_row φ hu (by omega)
  have c2 : gbit (W := M) (codeLen n) (codeConst (encodeFormula φ)) (u * rowWidth n + 2) =
      constF (nodeBit n (nodeOf φ u) 2) := codeConst_row φ hu (by omega)
  have cV : bigOr n (fun i => fregeAnd (gbit (W := M) (codeLen n) (codeConst (encodeFormula φ))
      (u * rowWidth n + 3 + i)) (gbit n X i)) =
      bigOr n (fun i => fregeAnd (constF (nodeBit n (nodeOf φ u) (3 + i))) (gbit n X i)) :=
    bigOr_congr (fun i hi => by
      have e : u * rowWidth n + 3 + i = u * rowWidth n + (3 + i) := by omega
      rw [e, codeConst_row φ hu (by omega)])
  have cL : bigOr u (fun j => fregeAnd (gbit (W := M) (codeLen n) (codeConst (encodeFormula φ))
      (u * rowWidth n + 3 + n + j)) (gbit (n + 1) F j)) =
      bigOr u (fun j => fregeAnd (constF (nodeBit n (nodeOf φ u) (3 + n + j)))
        (gbit (n + 1) F j)) :=
    bigOr_congr (fun j hj => by
      have e : u * rowWidth n + 3 + n + j = u * rowWidth n + (3 + n + j) := by omega
      rw [e, codeConst_row φ hu (by omega)])
  have cR : bigOr u (fun j => fregeAnd (gbit (W := M) (codeLen n) (codeConst (encodeFormula φ))
      (u * rowWidth n + 3 + n + (n + 1) + j)) (gbit (n + 1) F j)) =
      bigOr u (fun j => fregeAnd (constF (nodeBit n (nodeOf φ u) (3 + n + (n + 1) + j)))
        (gbit (n + 1) F j)) :=
    bigOr_congr (fun j hj => by
      have e : u * rowWidth n + 3 + n + (n + 1) + j = u * rowWidth n + (3 + n + (n + 1) + j) := by
        omega
      rw [e, codeConst_row φ hu (by omega)])
  have hgate : (gAtoms n (codeConst (encodeFormula φ)) X F).gate u =
      gateF (constF (nodeBit n (nodeOf φ u) 0)) (constF (nodeBit n (nodeOf φ u) 1))
        (constF (nodeBit n (nodeOf φ u) 2))
        (bigOr n (fun i => fregeAnd (constF (nodeBit n (nodeOf φ u) (3 + i))) (gbit n X i)))
        (bigOr u (fun j => fregeAnd (constF (nodeBit n (nodeOf φ u) (3 + n + j)))
          (gbit (n + 1) F j)))
        (bigOr u (fun j => fregeAnd (constF (nodeBit n (nodeOf φ u) (3 + n + (n + 1) + j)))
          (gbit (n + 1) F j))) := by
    show gateF (gbit (codeLen n) (codeConst (encodeFormula φ)) (u * rowWidth n))
      (gbit (codeLen n) (codeConst (encodeFormula φ)) (u * rowWidth n + 1))
      (gbit (codeLen n) (codeConst (encodeFormula φ)) (u * rowWidth n + 2))
      (bigOr n (fun i => fregeAnd (gbit (codeLen n) (codeConst (encodeFormula φ))
        (u * rowWidth n + 3 + i)) (gbit n X i)))
      (bigOr u (fun j => fregeAnd (gbit (codeLen n) (codeConst (encodeFormula φ))
        (u * rowWidth n + 3 + n + j)) (gbit (n + 1) F j)))
      (bigOr u (fun j => fregeAnd (gbit (codeLen n) (codeConst (encodeFormula φ))
        (u * rowWidth n + 3 + n + (n + 1) + j)) (gbit (n + 1) F j))) = _
    rw [c0, c1, c2, cV, cL, cR]
  rw [hgate]
  generalize nodeOf φ u = nd at hOK
  cases nd with
  | bot =>
      have hF : F u = .falsum := hOK
      rw [hF]
      exact Der.le (Der.iffSymm (Der.iffFalse (Der.gateBot (Der.idI .falsum) (Der.idI .falsum)
        (Der.idI .falsum)))) (by omega)
  | var i =>
      obtain ⟨hi, hF⟩ := hOK
      have hb0 : nodeBit n (.var i) 0 = true := by
        show decide (0 = 0 ∨ 0 = 3 + i) = true
        exact decide_eq_true (Or.inl rfl)
      have hb1 : nodeBit n (.var i) 1 = false := by
        show decide (1 = 0 ∨ 1 = 3 + i) = false
        exact decide_eq_false (by omega)
      have hb2 : nodeBit n (.var i) 2 = false := by
        show decide (2 = 0 ∨ 2 = 3 + i) = false
        exact decide_eq_false (by omega)
      have hX : gbit n X i = X i := ifPos hi
      have hsel := Der.selOneHot (T := T) (Γ := Γ)
        (fun i' => constF (nodeBit n (.var i) (3 + i'))) (gbit n X) i n hi
        (fun j _ => congrArg constF
          (decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩))
      rw [hF, ← hX, hb0, hb1, hb2]
      exact Der.le (Der.iffSymm (Der.iffTrans (Der.gateVar (Der.idI .falsum) (Der.idI .falsum)
        (Der.idI .falsum)) hsel)) (by omega)
  | imp a b =>
      obtain ⟨ha, hb, hF⟩ := hOK
      have hb0 : nodeBit n (.imp a b) 0 = false := by
        show decide (0 = 1 ∨ 0 = 3 + n + a ∨ 0 = 3 + n + (n + 1) + b) = false
        exact decide_eq_false (by omega)
      have hb1 : nodeBit n (.imp a b) 1 = true := by
        show decide (1 = 1 ∨ 1 = 3 + n + a ∨ 1 = 3 + n + (n + 1) + b) = true
        exact decide_eq_true (Or.inl rfl)
      have hb2 : nodeBit n (.imp a b) 2 = false := by
        show decide (2 = 1 ∨ 2 = 3 + n + a ∨ 2 = 3 + n + (n + 1) + b) = false
        exact decide_eq_false (by omega)
      have hFa : gbit (n + 1) F a = F a := ifPos (by omega)
      have hFb : gbit (n + 1) F b = F b := ifPos (by omega)
      have hselL := Der.selOneHot (T := T) (Γ := Γ)
        (fun j => constF (nodeBit n (.imp a b) (3 + n + j))) (gbit (n + 1) F) a u ha
        (fun j hj => congrArg constF
          (decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩))
      have hselR := Der.selOneHot (T := T) (Γ := Γ)
        (fun j => constF (nodeBit n (.imp a b) (3 + n + (n + 1) + j))) (gbit (n + 1) F) b u hb
        (fun j hj => congrArg constF
          (decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩))
      rw [hF, ← hFa, ← hFb, hb0, hb1, hb2]
      have hu' : 700 * u ≤ 700 * n := Nat.mul_le_mul_left 700 hu
      exact Der.le (Der.iffSymm (Der.iffTrans (Der.gateImp (Der.idI .falsum) (Der.idI .falsum)
        (Der.idI .falsum)) (Der.iffCongrImp hselL hselR))) (by omega)

/-- Lifting a formula over `n` variables uses only variables strictly below `n`. -/
theorem usesLt_liftFormula {n K : Nat} : ∀ (φ : FregeFormula n),
    formulaUsesVarsLt n (liftFormula K φ) = true
  | .falsum => rfl
  | .var v => decide_eq_true v.isLt
  | .imp a b => by
      show (formulaUsesVarsLt n (liftFormula K a) && formulaUsesVarsLt n (liftFormula K b)) = true
      rw [usesLt_liftFormula a, usesLt_liftFormula b]
      rfl

/-- `formulaUsesVarsLt` is monotone in the variable bound. -/
theorem usesLt_mono {W a b : Nat} (hab : a ≤ b) : ∀ {φ : FregeFormula W},
    formulaUsesVarsLt a φ = true → formulaUsesVarsLt b φ = true
  | .falsum, _ => rfl
  | .var _, h => decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) hab)
  | .imp x y, h => by
      have hx : formulaUsesVarsLt a x = true ∧ formulaUsesVarsLt a y = true :=
        Bool.and_eq_true_iff.mp h
      show (formulaUsesVarsLt b x && formulaUsesVarsLt b y) = true
      rw [usesLt_mono hab hx.1, usesLt_mono hab hx.2]
      rfl

/-- `DecodeOK` is preserved when lifting node formulas to a wider variable space. -/
theorem decodeOK_lift {n K u : Nat} (φ : FregeFormula n) {nd : Node}
    (h : DecodeOK n (fun i => mkVar n i) (fun j => nodeForm φ j) u nd) :
    DecodeOK n (fun i => mkVar (n + K) i) (fun j => liftFormula K (nodeForm φ j)) u nd := by
  cases nd with
  | bot => exact congrArg (liftFormula K) h
  | var i =>
      refine ⟨h.1, ?_⟩
      show liftFormula K (nodeForm φ u) = mkVar (n + K) i
      have h2 : nodeForm φ u = mkVar n i := h.2
      rw [h2, lift_mkVar K h.1]
  | imp a b =>
      refine ⟨h.1, h.2.1, ?_⟩
      exact congrArg (liftFormula K) h.2.2

/-- Linear-arithmetic core of the size bound in `rfn_to_efDeriv`. -/
theorem arith_decode {K L s C n : Nat} (hδ : K + L ≤ 3 * s + C) :
    K + (3 * L + 1 + (n + 1) * (1400 * n + 6000) + 6) ≤
      9 * s + 3 * C + (n + 1) * (1400 * n + 6000) + 10 := by
  omega

/-- Evaluating a substituted formula under `s` equals evaluating the original formula under
the valuation obtained by evaluating each substituted variable formula. -/
theorem evalN_substN {a b : Nat} (s : Nat → Bool) (σ : Nat → FregeFormula b) :
    ∀ (φ : FregeFormula a), evalN s (substN σ φ) = evalN (fun j => evalN s (σ j)) φ
  | .falsum => rfl
  | .var _ => rfl
  | .imp x y => by
      show (!evalN s (substN σ x) || evalN s (substN σ y)) =
        (!evalN (fun j => evalN s (σ j)) x || evalN (fun j => evalN s (σ j)) y)
      rw [evalN_substN s σ x, evalN_substN s σ y]

/-- Semantic correctness of `encodeFormula`: evaluating the coded circuit of `φ` (when
`fsize φ ≤ n + 1`) on assignment bits `α` agrees with `FregeFormula.eval` on `φ`. -/
theorem codeEval_encodeFormula {n : Nat} (φ : FregeFormula n) (hsz : fsize φ ≤ n + 1)
    (α : List Bool) :
    codeEval n (encodeFormula φ) α = φ.eval (fun v => bitsVal α v.val) := by
  let inp : Nat → Bool := joinVal (codeLen n) (bitsVal (encodeFormula φ)) (bitsVal α)
  let val : Nat → Bool := fun j =>
    if j < codeLen n + n then inp j
    else (nodeForm φ (j - (codeLen n + n))).eval (fun v => bitsVal α v.val)
  have hval_lo : ∀ j, j < codeLen n + n → val j = inp j := fun j hj => ifPos hj
  have hval_hi : ∀ u, u ≤ n →
      val (codeLen n + n + u) = (nodeForm φ u).eval (fun v => bitsVal α v.val) := by
    intro u hu
    show (if codeLen n + n + u < codeLen n + n then _ else _) = _
    rw [ifNeg (by omega), Nat.add_sub_cancel_left]
  have hgate : ∀ u (hu : u < n + 1),
      val (codeLen n + n + u) = evalN val ((evalFormCirc n).gates u) := by
    intro u hu
    have hu' : u ≤ n := Nat.le_of_lt_succ hu
    have hdec := Der.nodeDecode (T := fun _ => False) (Γ := fun _ => False) φ
      (fun i => mkVar n i) (fun j => nodeForm φ j) hu' (nodeOf_spec φ hsz hu')
    have hsnd := Der.sound hdec (bitsVal α) (fun _ h => False.elim h) (fun _ h => False.elim h)
    rw [evalN_iff] at hsnd
    have heq := beq_iff_eq.mp hsnd
    rw [hval_hi u hu']
    change evalN (bitsVal α) (nodeForm φ u) = _
    rw [heq]
    have hsub : substN (fun j =>
        if j < codeLen n then codeConst (encodeFormula φ) j
        else if j < codeLen n + n then mkVar n (j - codeLen n)
        else nodeForm φ (j - (codeLen n + n))) ((evalFormCirc n).gates u) =
        (gAtoms n (codeConst (encodeFormula φ)) (fun i => mkVar n i) (fun j => nodeForm φ j)).gate u := by
      show substN _ ((evalAtoms (codeLen n + n + (n + 1)) n (codeLen n)).gate u) = _
      rw [substN_evalGate (W := codeLen n + n + (n + 1)) (n := n) (offA := codeLen n) _
        (by omega) (by omega) u]
      refine congrFun (congrArg NodeAtoms.gate (gAtoms_congr ?_ ?_ ?_)) u
      · intro i hi; exact ifPos hi
      · intro i hi
        show (if codeLen n + i < codeLen n then _ else
          if codeLen n + i < codeLen n + n then _ else _) = _
        rw [ifNeg (by omega), ifPos (by omega), Nat.add_sub_cancel_left]
      · intro j hj
        show (if codeLen n + n + j < codeLen n then _ else
          if codeLen n + n + j < codeLen n + n then _ else _) = _
        rw [ifNeg (by omega), ifNeg (by omega), Nat.add_sub_cancel_left]
    rw [← hsub, evalN_substN]
    refine evalN_congr _ _ (fun j hj => ?_)
    change j < codeLen n + n + (n + 1) at hj
    by_cases h1 : j < codeLen n
    · rw [ifPos h1, hval_lo j (by omega)]
      show evalN (bitsVal α) (constF (bitsVal (encodeFormula φ) j)) =
        (if j < codeLen n then bitsVal (encodeFormula φ) j else bitsVal α (j - codeLen n))
      rw [ifPos h1]
      cases bitsVal (encodeFormula φ) j <;> rfl
    · by_cases h2 : j < codeLen n + n
      · rw [ifNeg h1, ifPos h2, hval_lo j h2, evalN_mkVar (bitsVal α) (by omega)]
        show bitsVal α (j - codeLen n) =
          (if j < codeLen n then _ else bitsVal α (j - codeLen n))
        rw [ifNeg h1]
      · rw [ifNeg h1, ifNeg h2]
        have hu'' : j - (codeLen n + n) ≤ n := by omega
        have he : codeLen n + n + (j - (codeLen n + n)) = j := by omega
        have hv : val j = (nodeForm φ (j - (codeLen n + n))).eval (fun v => bitsVal α v.val) := by
          rw [← he, hval_hi _ hu'', Nat.add_sub_cancel_left]
        rw [hv]
        rfl
  have hrun := (evalFormCirc n).run_unique (i := n + 1) (Nat.le_refl _) inp val hval_lo
    (fun i hi => hgate i hi)
  show evalN ((evalFormCirc n).run (n + 1) inp)
    (bit (codeLen n + n + (n + 1)) (codeLen n + n) (n + 1) n) = _
  rw [evalN_bit _ n (Nat.le_refl _), decide_eq_true (Nat.lt_succ_self n), Bool.true_and,
    ← hrun (codeLen n + n + n) (by omega), hval_hi n (Nat.le_refl n), nodeForm_root φ hsz]

/-- **Constructive reflection instantiation into an `EF`-proof.** Given an `EF`-proof of size `s`
of `rfnFormula P n m`, any formula `φ₀` of size `≤ n + 1`, and any accepted `P`-proof `π₀` of
`encodeFormula φ₀`, we construct a closed `EFDeriv [] φ₀` of size
`≤ 9 * s + 3 * instCost (P.verifier n m).symSize n + (n + 1) * (1400 * n + 6000) + 10`. -/
theorem rfn_to_efDeriv {P : CircuitProofSystem} {n m s : Nat} (h : EFProvesRfn P n m s)
    (φ₀ : FregeFormula n) (hsz : fsize φ₀ ≤ n + 1) (π₀ : List Bool)
    (hacc : P.accepts n m (encodeFormula φ₀) π₀ = true) :
    ∃ π : EFDeriv [] φ₀,
      π.size ≤ 9 * s + 3 * instCost (P.verifier n m).symSize n +
        (n + 1) * (1400 * n + 6000) + 10 := by
  obtain ⟨δ, hδ⟩ := rfn_instantiate h (encodeFormula φ₀) π₀ hacc
  let σN : Nat → FregeFormula (n + δ.extCount) := fun j =>
    if j < n then mkVar _ j
    else if j < n + (n + 1) then liftFormula δ.extCount (nodeForm φ₀ (j - n))
    else mkVar _ (n + (j - (n + (n + 1))))
  have hσ1 : ∀ i, i < n → σN i = mkVar _ i := fun i hi => ifPos hi
  have hσ2 : ∀ u, u ≤ n → σN (n + u) = liftFormula δ.extCount (nodeForm φ₀ u) := by
    intro u hu
    show (if n + u < n then _ else if n + u < n + (n + 1) then _ else _) = _
    rw [ifNeg (by omega), ifPos (by omega), Nat.add_sub_cancel_left]
  have hσ3 : ∀ i (hi : i < δ.extCount),
      σN (n + (n + 1) + i) = .var ⟨n + i, Nat.add_lt_add_left hi n⟩ := by
    intro i hi
    show (if n + (n + 1) + i < n then _ else
      if n + (n + 1) + i < n + (n + 1) then _ else _) = _
    rw [ifNeg (by omega), ifNeg (by omega), Nat.add_sub_cancel_left]
    exact mkVar_of_lt _
  let D : List (FregeFormula (n + δ.extCount)) :=
    (List.range δ.extCount).map (fun k => substN σN (δ.extDefs.getD k .falsum))
  have hDlen : D.length = δ.extCount := by
    simp only [D, List.length_map, List.length_range]
  have hDget : ∀ k, k < δ.extCount → D.getD k .falsum = substN σN (δ.extDefs.getD k .falsum) := by
    intro k hk
    simp only [D, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some]
  have hDval : extDefsValid n δ.extCount 0 D = true := by
    show extDefsValid _ _ 0 ((List.range δ.extCount).map _) = true
    rw [List.range_eq_range']
    refine extDefsValid_range _ δ.extCount 0 (fun k hk => ?_)
    rw [Nat.zero_add]
    have hsrc := extDefsValid_getD δ.extDefs 0 k δ.extValid (by rw [δ.extLen]; exact hk)
    rw [Nat.zero_add] at hsrc
    refine usesLt_substN (fun j hj _ => ?_) hsrc
    by_cases hj1 : j < n
    · rw [hσ1 j hj1]
      exact usesLt_mkVar (by omega)
    · by_cases hj2 : j < n + (n + 1)
      · have hle : j - n ≤ n := by omega
        have he : n + (j - n) = j := by omega
        rw [← he, hσ2 _ hle]
        exact usesLt_mono (Nat.le_add_right n k) (usesLt_liftFormula _)
      · show formulaUsesVarsLt _ (if j < n then _ else if j < n + (n + 1) then _ else _) = true
        rw [ifNeg hj1, ifNeg hj2]
        exact usesLt_mkVar (by omega)
  let Fdec : Nat → FregeFormula (n + δ.extCount) := fun u =>
    fregeIff (liftFormula δ.extCount (nodeForm φ₀ u))
      ((gAtoms n (codeConst (encodeFormula φ₀)) (fun i => mkVar _ i)
        (fun j => liftFormula δ.extCount (nodeForm φ₀ j))).gate u)
  have hHypEq : ∀ u (hu : u ≤ n),
      substN σN (liftFormula δ.extCount
        (fregeIff ((codeAtoms n (encodeFormula φ₀)).v u)
          ((codeAtoms n (encodeFormula φ₀)).gate u))) = Fdec u := by
    intro u hu
    rw [substN_lift, (isHom_substN σN).map_iff]
    have hv : substN σN ((codeAtoms n (encodeFormula φ₀)).v u) =
        liftFormula δ.extCount (nodeForm φ₀ u) := by
      show substN σN (if u < n + 1 then mkVar (n + (n + 1)) (n + u) else .falsum) = _
      rw [ifPos (Nat.lt_succ_of_le hu)]
      have hsub := substN_mkVar σN (a := n + (n + 1)) (i := n + u) (by omega)
      rw [hsub, hσ2 u hu]
    have hA : gAtoms n (fun idx => substN σN (codeConst (W := n + (n + 1)) (encodeFormula φ₀) idx))
        (fun i => substN σN (mkVar (n + (n + 1)) i))
        (fun j => substN σN (mkVar (n + (n + 1)) (n + j))) =
        gAtoms n (codeConst (encodeFormula φ₀)) (fun i => mkVar _ i)
          (fun j => liftFormula δ.extCount (nodeForm φ₀ j)) := by
      refine gAtoms_congr (fun idx _ => ?_) (fun i hi => ?_) (fun j hj => ?_)
      · show substN σN (constF (bitsVal (encodeFormula φ₀) idx)) =
          constF (bitsVal (encodeFormula φ₀) idx)
        cases bitsVal (encodeFormula φ₀) idx <;> rfl
      · rw [substN_mkVar σN (by omega), hσ1 i hi]
      · rw [substN_mkVar σN (by omega), hσ2 j (Nat.le_of_lt_succ hj)]
    have hg : substN σN ((codeAtoms n (encodeFormula φ₀)).gate u) =
        (gAtoms n (codeConst (encodeFormula φ₀)) (fun i => mkVar _ i)
          (fun j => liftFormula δ.extCount (nodeForm φ₀ j))).gate u := by
      show substN σN ((gAtoms n (codeConst (encodeFormula φ₀)) (fun i => mkVar _ i)
        (fun j => mkVar _ (n + j))).gate u) = _
      rw [(isHom_substN σN).map_gGate n _ _ _ u, hA]
    rw [hv, hg]
  have hrep := replay (T := Prim [] D)
    (Γ := fun x => (∃ u, u < n + 1 ∧ x = Fdec u) ∨ Prim [] D x) δ
    (fun v => σN v.val)
    (fun γ hm => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      have hu' : u < n + 1 := List.mem_range.mp hu
      exact Or.inl ⟨u, hu', hHypEq u (Nat.le_of_lt_succ hu')⟩)
    (fun i hi _ => by
      rw [hσ3 i hi]
      have hp := Prim.extFwd (hyps := []) (D := D) i hi (by rw [hDlen]; exact hi)
      rw [hDget i hi] at hp
      exact Or.inr hp)
    (fun i hi _ => by
      rw [hσ3 i hi]
      have hp := Prim.extBwd (hyps := []) (D := D) i hi (by rw [hDlen]; exact hi)
      rw [hDget i hi] at hp
      exact Or.inr hp)
  have hcut := Der.cutFamily Fdec (n + 1)
    (fun u hu => Der.nodeDecode φ₀ (fun i => mkVar _ i)
      (fun j => liftFormula δ.extCount (nodeForm φ₀ j)) (Nat.le_of_lt_succ hu)
      (decodeOK_lift φ₀ (nodeOf_spec φ₀ hsz (Nat.le_of_lt_succ hu))))
    hrep
  have hgoal : substN σN (liftFormula δ.extCount (codeGoal n)) = liftFormula δ.extCount φ₀ := by
    rw [substN_lift]
    show substN σN (mkVar (n + (n + 1)) (n + n)) = _
    rw [substN_mkVar σN (by omega), hσ2 n (Nat.le_refl n), nodeForm_root φ₀ hsz]
  change Der (Prim [] D) (Prim [] D) (substN σN (liftFormula δ.extCount (codeGoal n))) _ at hcut
  rw [hgoal] at hcut
  have hfinal : Der (Prim [] D) (fun _ => False) (liftFormula δ.extCount φ₀)
      (3 * δ.steps.length + 1 + (n + 1) * (1400 * n + 6000)) :=
    hcut.mono (fun _ t => Or.inl t) (fun _ g => Or.inl g)
  obtain ⟨π, hπ⟩ := hfinal.toEFDeriv (hyps := []) (D := D) (goal := φ₀) hDlen hDval
  refine ⟨π, Nat.le_trans hπ ?_⟩
  exact arith_decode hδ

/-- A circuit-presented proof system has polynomially bounded proof lengths and verifier
circuit sizes. -/
def PolyCircuitSystem (P : CircuitProofSystem) : Prop :=
  PolyB P.proofLen ∧ PolyB (fun n m => (P.verifier n m).symSize)

/-- `EF` has polynomial-size proofs of the propositional reflection principle `rfnFormula P n m`
for all size parameters `n, m`. -/
def HasPolyRfn (P : CircuitProofSystem) : Prop :=
  ∃ f : Nat → Nat → Nat, PolyB f ∧ ∀ n m : Nat, EFProvesRfn P n m (f n m)

/-- `EF` polynomially simulates `P` on all concrete formulas: every accepted `P`-proof `π₀` of
the post-order code of a formula `φ₀` (`fsize φ₀ ≤ n + 1`) yields a closed `EFDeriv [] φ₀`
whose size is bounded by a fixed polynomial in `n, m`. -/
def EFPSimulates (P : CircuitProofSystem) : Prop :=
  ∃ f : Nat → Nat → Nat, PolyB f ∧ ∀ (n m : Nat) (φ₀ : FregeFormula n),
    fsize φ₀ ≤ n + 1 → ∀ π₀ : List Bool, P.accepts n m (encodeFormula φ₀) π₀ = true →
      ∃ π : EFDeriv [] φ₀, π.size ≤ f n m

/-- **Theorem 2 (Krajíček–Pudlák 1989, Direction 1): `EF ⊢_poly RFN(P) ⇒ EF ≥_p P`.**
If `P` is a polynomial-size circuit proof system and `EF` proves `rfnFormula P n m` in
polynomial size, then `EF` polynomially simulates `P` on all formulas. -/
theorem ef_proves_rfn_implies_ef_p_simulates {P : CircuitProofSystem}
    (hP : PolyCircuitSystem P) (hRfn : HasPolyRfn P) : EFPSimulates P := by
  obtain ⟨f, hf, hPrf⟩ := hRfn
  let g : Nat → Nat → Nat := fun n m =>
    9 * f n m + 3 * instCost (P.verifier n m).symSize n + (n + 1) * (1400 * n + 6000) + 10
  have hV : PolyB (fun n m => (P.verifier n m).symSize) := hP.2
  have hInst : PolyB (fun n m => instCost (P.verifier n m).symSize n) := by
    unfold instCost
    exact PolyB.add
      (PolyB.mul (PolyB.add (PolyB.add hV PolyB.fst) (PolyB.const 2))
        (PolyB.add (PolyB.mul (PolyB.const 100) hV) (PolyB.const 525)))
      (PolyB.const 20)
  have hDec : PolyB (fun n _ => (n + 1) * (1400 * n + 6000)) :=
    PolyB.mul (PolyB.add PolyB.fst (PolyB.const 1))
      (PolyB.add (PolyB.mul (PolyB.const 1400) PolyB.fst) (PolyB.const 6000))
  have hg : PolyB g :=
    PolyB.add
      (PolyB.add (PolyB.add (PolyB.mul (PolyB.const 9) hf) (PolyB.mul (PolyB.const 3) hInst)) hDec)
      (PolyB.const 10)
  exact ⟨g, hg, fun n m φ₀ hsz π₀ hacc => rfn_to_efDeriv (hPrf n m) φ₀ hsz π₀ hacc⟩

/-! ## Section 3: EF-Verifiable Simulation Implies Reflection (Krajíček–Pudlák, Direction 2) -/

/-- Verifier-only hypotheses of `P` at size `(n, m)` over the verifier variable space
`rfnBase P n m`: every verifier gate definition followed by the verifier's output formula. -/
def verHyps (P : CircuitProofSystem) (n m : Nat) : List (FregeFormula (rfnBase P n m)) :=
  (List.range (P.verifier n m).gateCount).map (fun i =>
      fregeIff (mkVar _ (codeLen n + P.proofLen n m + i)) ((P.verifier n m).gates i))
    ++ [(P.verifier n m).out]

/-- Every verifier-only hypothesis lifted by `n + (n + 1)` belongs to `rfnHyps P n m`. -/
theorem verHyps_mem_rfnHyps (P : CircuitProofSystem) (n m : Nat) {φ : FregeFormula (rfnBase P n m)}
    (h : φ ∈ verHyps P n m) : liftFormula (n + (n + 1)) φ ∈ rfnHyps P n m := by
  unfold verHyps at h
  unfold rfnHyps
  rcases List.mem_append.mp h with h1 | h2
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
  · obtain rfl := List.mem_singleton.mp h2
    exact List.mem_append_right _ List.mem_cons_self

/-- A polynomial-size Boolean circuit translator from a circuit proof system `P` to the coded
Extended Frege proof system `efCodeSystem`, together with polynomial-size `EF` proofs verifying
that every accepted `P`-proof translates into an accepted `efCodeSystem`-proof of the same
formula code. -/
structure EFVerifiableTrans (P : CircuitProofSystem) where
  -- Proof-length parameter of the translated `efCodeSystem` proof.
  m' : Nat → Nat → Nat
  -- Polynomial bound on the translated proof-length parameter.
  m'_poly : PolyB m'
  -- Number of internal gates of the translator circuit at size `(n, m)`.
  gateCount : Nat → Nat → Nat
  -- Polynomial bound on the number of translator gates.
  gateCount_poly : PolyB gateCount
  -- Internal gate formulas of the translator circuit, over `(φ_bits, π_bits, gates)`.
  gates : (n m : Nat) → Nat → FregeFormula (codeLen n + P.proofLen n m + gateCount n m)
  -- Acyclicity: gate `j` only depends on the inputs and earlier gates `< j`.
  gates_valid : ∀ n m j, j < gateCount n m →
    formulaUsesVarsLt (codeLen n + P.proofLen n m + j) (gates n m j) = true
  -- Output bit formulas of the translator circuit, one per bit of the translated `EF` proof.
  outBit : (n m : Nat) → Nat → FregeFormula (codeLen n + P.proofLen n m + gateCount n m)
  -- Polynomial size bound on the `EF` verification derivations of translator correctness.
  verifSize : Nat → Nat → Nat
  -- Polynomiality of the verification derivation size bound.
  verifSize_poly : PolyB verifSize
  -- For each `(n, m)`, `EF` proves in size `≤ verifSize n m` that `V_P(φ, π)` together with
  -- the translator's gate and output definitions implies `V_EF(φ, T(φ, π))`.
  verif : ∀ n m : Nat,
    let G := gateCount n m
    let L := efProofLen n (m' n m)
    let B := rfnBase P n m
    let σT : Nat → FregeFormula (B + (G + L)) := fun j =>
      if j < codeLen n + P.proofLen n m then mkVar _ j
      else mkVar _ (B + (j - (codeLen n + P.proofLen n m)))
    let σE : Nat → FregeFormula (B + (G + L)) := fun j =>
      if j < codeLen n then mkVar _ j
      else mkVar _ (B + G + (j - codeLen n))
    let gateHyps := (List.range G).map (fun j =>
      fregeIff (mkVar (B + (G + L)) (B + j)) (substN σT (gates n m j)))
    let outHyps := (List.range L).map (fun r =>
      fregeIff (mkVar (B + (G + L)) (B + G + r)) (substN σT (outBit n m r)))
    ∃ δ : EFDeriv ((verHyps P n m).map (liftFormula (G + L)) ++ (gateHyps ++ outHyps))
      (substN σE (efVerifierFormula n (m' n m))), δ.size ≤ verifSize n m

/-- Gate evaluation trace of an `EFVerifiableTrans` on input bits `s`. -/
def EFVerifiableTrans.run {P : CircuitProofSystem} (T : EFVerifiableTrans P) (n m : Nat) :
    Nat → (Nat → Bool) → (Nat → Bool)
  | 0, s => s
  | i + 1, s =>
      let prev := T.run n m i s
      fun j => if j = codeLen n + P.proofLen n m + i then evalN prev (T.gates n m i) else prev j

/-- Stability of translator gate evaluation below the current gate index. -/
theorem EFVerifiableTrans.run_stable {P : CircuitProofSystem} (T : EFVerifiableTrans P)
    (n m : Nat) {i k : Nat} (hik : i ≤ k) (s : Nat → Bool) {j : Nat}
    (hj : j < codeLen n + P.proofLen n m + i) :
    T.run n m k s j = T.run n m i s j := by
  induction k with
  | zero =>
      have hi : i = 0 := Nat.eq_zero_of_le_zero hik
      subst hi
      rfl
  | succ k ih =>
      rcases Nat.lt_or_eq_of_le hik with hlt | rfl
      · show (if j = codeLen n + P.proofLen n m + k then _ else T.run n m k s j) = _
        rw [ifNeg (by omega)]
        exact ih (Nat.le_of_lt_succ hlt)
      · rfl

/-- Each translator gate variable equals the evaluation of its gate formula. -/
theorem EFVerifiableTrans.run_gate {P : CircuitProofSystem} (T : EFVerifiableTrans P)
    (n m : Nat) {i k : Nat} (hi : i < T.gateCount n m) (hik : i < k) (s : Nat → Bool) :
    T.run n m k s (codeLen n + P.proofLen n m + i) = evalN (T.run n m k s) (T.gates n m i) := by
  rw [T.run_stable n m (Nat.succ_le_of_lt hik) s (by omega)]
  show (if codeLen n + P.proofLen n m + i = codeLen n + P.proofLen n m + i then _ else _) = _
  rw [ifPos rfl]
  exact evalN_congr_lt _ (T.gates_valid n m i hi)
    (fun j hj => (T.run_stable n m (Nat.le_of_lt hik) s hj).symm)

/-- Output bit-string computed by the translator circuit `T` on formula code `c` and `P`-proof
`π₀`. -/
def EFVerifiableTrans.eval {P : CircuitProofSystem} (T : EFVerifiableTrans P) (n m : Nat)
    (c π₀ : List Bool) : List Bool :=
  let r := T.run n m (T.gateCount n m) (joinVal (codeLen n) (bitsVal c) (bitsVal π₀))
  (List.range (efProofLen n (T.m' n m))).map (fun idx => evalN r (T.outBit n m idx))

/-- **Semantic soundness of every `EF`-verifiable translator.** Because `EF` is sound, any
`EFVerifiableTrans P` maps every accepted `P`-proof `π₀` of `c` to an accepted `efCodeSystem`
proof `T.eval n m c π₀` of the same code `c`. -/
theorem EFVerifiableTrans.sound_trans {P : CircuitProofSystem} (T : EFVerifiableTrans P)
    (n m : Nat) (c π₀ : List Bool) (hacc : P.accepts n m c π₀ = true) :
    efCodeSystem.accepts n (T.m' n m) c (T.eval n m c π₀) = true := by
  let G := T.gateCount n m
  let L := efProofLen n (T.m' n m)
  let B := rfnBase P n m
  have hB : B = codeLen n + P.proofLen n m + (P.verifier n m).gateCount := rfl
  let inp := joinVal (codeLen n) (bitsVal c) (bitsVal π₀)
  let rV := (P.verifier n m).run (P.verifier n m).gateCount inp
  let rT := T.run n m G inp
  let outBits := T.eval n m c π₀
  let s : Nat → Bool := fun j =>
    if j < B then rV j
    else if j < B + G then rT (codeLen n + P.proofLen n m + (j - B))
    else bitsVal outBits (j - (B + G))
  have hsV : ∀ j, j < B → s j = rV j := fun j hj => ifPos hj
  have hsInp : ∀ j, j < codeLen n + P.proofLen n m → s j = rT j := by
    intro j hj
    rw [hsV j (by omega)]
    show (P.verifier n m).run (P.verifier n m).gateCount inp j = T.run n m G inp j
    rw [(P.verifier n m).run_stable (Nat.zero_le _) inp hj,
      T.run_stable n m (Nat.zero_le _) inp hj]
    rfl
  have hsG : ∀ j, j < G → s (B + j) = rT (codeLen n + P.proofLen n m + j) := by
    intro j hj
    show (if B + j < B then _ else if B + j < B + G then _ else _) = _
    rw [ifNeg (by omega), ifPos (by omega), Nat.add_sub_cancel_left]
  have hsO : ∀ r, r < L → s (B + G + r) = bitsVal outBits r := by
    intro r hr
    show (if B + G + r < B then _ else if B + G + r < B + G then _ else _) = _
    rw [ifNeg (by omega), ifNeg (by omega), Nat.add_sub_cancel_left]
  obtain ⟨δ, _⟩ := T.verif n m
  have hσT : ∀ φ : FregeFormula (codeLen n + P.proofLen n m + G),
      evalN s (substN (fun j =>
        if j < codeLen n + P.proofLen n m then mkVar (B + (G + L)) j
        else mkVar (B + (G + L)) (B + (j - (codeLen n + P.proofLen n m)))) φ) = evalN rT φ := by
    intro φ
    rw [evalN_substN]
    refine evalN_congr _ _ (fun j hj => ?_)
    by_cases h1 : j < codeLen n + P.proofLen n m
    · rw [ifPos h1, evalN_mkVar s (by omega), hsInp j h1]
    · rw [ifNeg h1, evalN_mkVar s (by omega)]
      have hlt : j - (codeLen n + P.proofLen n m) < G := by omega
      rw [hsG _ hlt]
      have he : codeLen n + P.proofLen n m + (j - (codeLen n + P.proofLen n m)) = j := by omega
      rw [he]
  have hHyps : ∀ φ, φ ∈ (verHyps P n m).map (liftFormula (G + L)) ++
      ((List.range G).map (fun j => fregeIff (mkVar (B + (G + L)) (B + j))
          (substN (fun j => if j < codeLen n + P.proofLen n m then mkVar (B + (G + L)) j
            else mkVar (B + (G + L)) (B + (j - (codeLen n + P.proofLen n m)))) (T.gates n m j)))
        ++ (List.range L).map (fun r => fregeIff (mkVar (B + (G + L)) (B + G + r))
          (substN (fun j => if j < codeLen n + P.proofLen n m then mkVar (B + (G + L)) j
            else mkVar (B + (G + L)) (B + (j - (codeLen n + P.proofLen n m)))) (T.outBit n m r)))) →
      evalN s φ = true := by
    intro φ hφ
    rcases List.mem_append.mp hφ with hV | hGO
    · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hV
      rw [evalN_lift, evalN_congr _ _ hsV]
      unfold verHyps at hψ
      rcases List.mem_append.mp hψ with h1 | h2
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
        have hi' : i < (P.verifier n m).gateCount := List.mem_range.mp hi
        rw [evalN_iff, evalN_mkVar rV (by omega)]
        exact beq_iff_eq.mpr ((P.verifier n m).run_gate hi' (Nat.le_refl _) inp)
      · obtain rfl := List.mem_singleton.mp h2
        exact hacc
    · rcases List.mem_append.mp hGO with h1 | h2
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h1
        have hj' : j < G := List.mem_range.mp hj
        rw [evalN_iff, evalN_mkVar s (by omega), hsG j hj', hσT]
        exact beq_iff_eq.mpr (T.run_gate n m hj' hj' inp)
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h2
        have hr' : r < L := List.mem_range.mp hr
        rw [evalN_iff, evalN_mkVar s (by omega), hsO r hr', hσT]
        exact beq_iff_eq.mpr (bitsVal_map_range _ hr')
  have hsnd := efDeriv_sound_evalN δ s hHyps
  rw [evalN_substN] at hsnd
  show evalN (joinVal (codeLen n) (bitsVal c) (bitsVal outBits)) (efVerifierFormula n (T.m' n m)) =
    true
  rw [← hsnd]
  refine evalN_congr _ _ (fun j hj => ?_)
  change j < codeLen n + L at hj
  by_cases h1 : j < codeLen n
  · rw [ifPos h1, evalN_mkVar s (by omega), hsInp j (by omega)]
    show (if j < codeLen n then bitsVal c j else bitsVal outBits (j - codeLen n)) = T.run n m G inp j
    rw [ifPos h1, T.run_stable n m (Nat.zero_le _) inp (by omega)]
    exact (ifPos h1).symm
  · rw [ifNeg h1, evalN_mkVar s (by omega), hsO (j - codeLen n) (by omega)]
    show (if j < codeLen n then bitsVal c j else bitsVal outBits (j - codeLen n)) = _
    rw [ifNeg h1]

/-- Polynomial bound on the proof bit-length `efProofLen n m` of `efCodeSystem`. -/
theorem polyB_efProofLen : PolyB efProofLen := by
  unfold efProofLen rowWidthP stepWidth
  have h1 : PolyB (fun n m => 3 + n + 2 * (n + 1 + m)) :=
    PolyB.add (PolyB.add (PolyB.const 3) PolyB.fst)
      (PolyB.mul (PolyB.const 2) (PolyB.add (PolyB.add PolyB.fst (PolyB.const 1)) PolyB.snd))
  have h2 : PolyB (fun n m => 6 + 9 * (n + 1 + m)) :=
    PolyB.add (PolyB.const 6)
      (PolyB.mul (PolyB.const 9) (PolyB.add (PolyB.add PolyB.fst (PolyB.const 1)) PolyB.snd))
  exact PolyB.add (PolyB.mul PolyB.snd h1) (PolyB.mul PolyB.snd h2)

/-- Every formula over `W` variables uses only variables strictly below `W`. -/
theorem usesLt_self {W : Nat} : ∀ (φ : FregeFormula W), formulaUsesVarsLt W φ = true
  | .falsum => rfl
  | .var v => decide_eq_true v.isLt
  | .imp a b => by
      show (formulaUsesVarsLt W a && formulaUsesVarsLt W b) = true
      rw [usesLt_self a, usesLt_self b]
      rfl

/-- Linear-arithmetic core of the size bound in `ef_p_simulates_implies_ef_proves_rfn`. -/
theorem arith_trans_rfn {K1 K2 K3 L1 L2 S1 S2 GL H n : Nat}
    (hδ : K2 + L1 ≤ S1) (hπ : K3 + L2 ≤ S2) :
    K1 + K2 + K3 + (5 * (((n + 2) * (3 * L1 + 1 + GL * 27 + 25) + 5) +
      (3 * L2 + 1) + 1 + 220 * H) + 6) ≤
      K1 + 16 * S2 + 16 * (n + 2) * S1 + 135 * (n + 2) * GL + 130 * (n + 2) + 1100 * H + 100 := by
  have h1 : 3 * L1 ≤ 3 * S1 := by omega
  have h2 : 3 * L2 ≤ 3 * S2 := by omega
  have h3 : (n + 2) * (3 * L1 + 1 + GL * 27 + 25) ≤ (n + 2) * (3 * S1 + 26 + GL * 27) :=
    Nat.mul_le_mul_left (n + 2) (by omega)
  have h4 : (n + 2) * (3 * S1 + 26 + GL * 27) =
      3 * (n + 2) * S1 + 26 * (n + 2) + 27 * (n + 2) * GL := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (n + 2) 26, ← Nat.mul_assoc,
      Nat.mul_comm (n + 2) 3, Nat.mul_comm GL 27, ← Nat.mul_assoc, Nat.mul_comm (n + 2) 27]
  have h5 : 16 * (n + 2) * S1 = 5 * (3 * (n + 2) * S1) + (n + 2) * S1 := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, show 16 * (n + 2) = 15 * (n + 2) + (n + 2) by omega,
      Nat.add_mul]
  have h6 : 135 * (n + 2) * GL = 5 * (27 * (n + 2) * GL) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have h7 : S1 ≤ (n + 2) * S1 := Nat.le_mul_of_pos_left S1 (by omega)
  rw [h5, h6]
  omega

/-- **Theorem 3 (Krajíček–Pudlák 1989, Direction 2): `EF`-verifiable `p`-simulation implies
`EF ⊢_poly RFN(P)`.** If `P` is a polynomial-size circuit proof system with an `EF`-verifiable
polynomial-size circuit translator `T` into `efCodeSystem`, then composing `T`'s verification
derivation with `EF`'s own polynomial-size self-reflection (`ef_proves_own_reflection_cubic`)
produces polynomial-size `EF` proofs of `rfnFormula P n m`. -/
theorem ef_p_simulates_implies_ef_proves_rfn {P : CircuitProofSystem}
    (hP : PolyCircuitSystem P) (T : EFVerifiableTrans P) : HasPolyRfn P := by
  -- Construct the explicit polynomial size bound first.
  let cRfn : Nat → Nat → Nat := fun n m => 15000000 * (n + T.m' n m + 2) ^ 3
  let GLf : Nat → Nat → Nat := fun n m => T.gateCount n m + efProofLen n (T.m' n m)
  let Hf : Nat → Nat → Nat := fun n m => (P.verifier n m).gateCount + (n + 2)
  let f : Nat → Nat → Nat := fun n m =>
    GLf n m + 16 * cRfn n m + 16 * (n + 2) * T.verifSize n m +
      135 * (n + 2) * GLf n m + 130 * (n + 2) + 1100 * Hf n m + 100
  have hGL : PolyB GLf :=
    PolyB.add T.gateCount_poly (PolyB.comp polyB_efProofLen T.m'_poly)
  have hS2 : PolyB cRfn := by
    have hBase : PolyB (fun n m => n + T.m' n m + 2) :=
      PolyB.add (PolyB.add PolyB.fst T.m'_poly) (PolyB.const 2)
    have hSq : PolyB (fun n m => (n + T.m' n m + 2) * (n + T.m' n m + 2)) :=
      PolyB.mul hBase hBase
    have hCu : PolyB (fun n m => (n + T.m' n m + 2) * (n + T.m' n m + 2) * (n + T.m' n m + 2)) :=
      PolyB.mul hSq hBase
    have hEq : cRfn = fun n m =>
        15000000 * ((n + T.m' n m + 2) * (n + T.m' n m + 2) * (n + T.m' n m + 2)) := by
      funext n m
      simp only [cRfn, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hEq]
    exact PolyB.mul (PolyB.const 15000000) hCu
  have hH : PolyB Hf := by
    have hgc : PolyB (fun n m => (P.verifier n m).gateCount) :=
      PolyB.mono (fun n m => (P.verifier n m).gateCount_le) hP.2
    exact PolyB.add hgc (PolyB.add PolyB.fst (PolyB.const 2))
  have hN2 : PolyB (fun n _ => n + 2) := PolyB.add PolyB.fst (PolyB.const 2)
  have hf : PolyB f :=
    PolyB.add
      (PolyB.add
        (PolyB.add
          (PolyB.add
            (PolyB.add
              (PolyB.add hGL (PolyB.mul (PolyB.const 16) hS2))
              (PolyB.mul (PolyB.mul (PolyB.const 16) hN2) T.verifSize_poly))
            (PolyB.mul (PolyB.mul (PolyB.const 135) hN2) hGL))
          (PolyB.mul (PolyB.const 130) hN2))
        (PolyB.mul (PolyB.const 1100) hH))
      (PolyB.const 100)
  refine ⟨f, hf, fun n m => ?_⟩
  let m' := T.m' n m
  let G := T.gateCount n m
  let L := efProofLen n m'
  let B := rfnBase P n m
  let W := rfnW P n m
  have hB : B = codeLen n + P.proofLen n m + (P.verifier n m).gateCount := rfl
  have hW : W = B + (n + (n + 1)) := rfl
  have hLm' : efProofLen n (T.m' n m) = L := rfl
  obtain ⟨δ, hδ⟩ := T.verif n m
  obtain ⟨πEF, hπEF⟩ := ef_proves_own_reflection_cubic n m'
  let K := (G + L) + δ.extCount + πEF.extCount
  -- Substitutions placing `T`, `δ`, and `πEF` inside the single variable space `W + K`.
  let σTW : Nat → FregeFormula (W + K) := fun j =>
    if j < codeLen n + P.proofLen n m then mkVar _ j
    else mkVar _ (W + (j - (codeLen n + P.proofLen n m)))
  let σδ : Nat → FregeFormula (W + K) := fun j =>
    if j < B then mkVar _ j
    else mkVar _ (W + (j - B))
  let σEF : Nat → FregeFormula (W + K) := fun j =>
    if j < codeLen n then mkVar _ j
    else if j < codeLen n + L then mkVar _ (W + G + (j - codeLen n))
    else if j < rfnW efCodeSystem n m' then mkVar _ (B + (j - (codeLen n + L)))
    else mkVar _ (W + (G + L) + δ.extCount + (j - rfnW efCodeSystem n m'))
  have hσTW1 : ∀ j, j < codeLen n + P.proofLen n m → σTW j = mkVar _ j := fun j hj => ifPos hj
  have hσTW2 : ∀ k, σTW (codeLen n + P.proofLen n m + k) = mkVar _ (W + k) := by
    intro k
    show (if codeLen n + P.proofLen n m + k < codeLen n + P.proofLen n m then _ else _) = _
    rw [ifNeg (by omega), Nat.add_sub_cancel_left]
  have hσδ1 : ∀ j, j < B → σδ j = mkVar _ j := fun j hj => ifPos hj
  have hσδ2 : ∀ k, σδ (B + k) = mkVar _ (W + k) := by
    intro k
    show (if B + k < B then _ else _) = _
    rw [ifNeg (by omega), Nat.add_sub_cancel_left]
  have hσEF1 : ∀ j, j < codeLen n → σEF j = mkVar _ j := fun j hj => ifPos hj
  have hσEF2 : ∀ r, r < L → σEF (codeLen n + r) = mkVar _ (W + G + r) := by
    intro r hr
    show (if codeLen n + r < codeLen n then _ else
      if codeLen n + r < codeLen n + L then _ else _) = _
    rw [ifNeg (by omega), ifPos (by omega), Nat.add_sub_cancel_left]
  have hσEF3 : ∀ i, i < n + (n + 1) → σEF (codeLen n + L + i) = mkVar _ (B + i) := by
    intro i hi
    have hBaseEF : rfnBase efCodeSystem n m' = codeLen n + L := by
      show codeLen n + L + 0 = codeLen n + L; omega
    have hWEF : rfnW efCodeSystem n m' = codeLen n + L + (n + (n + 1)) := by
      show rfnBase efCodeSystem n m' + (n + (n + 1)) = _; rw [hBaseEF]
    show (if codeLen n + L + i < codeLen n then _ else
      if codeLen n + L + i < codeLen n + L then _ else
      if codeLen n + L + i < rfnW efCodeSystem n m' then _ else _) = _
    rw [ifNeg (by omega), ifNeg (by omega), ifPos (by omega), Nat.add_sub_cancel_left]
  have hσEF4 : ∀ i (hi : i < πEF.extCount),
      σEF (rfnW efCodeSystem n m' + i) =
        .var ⟨W + ((G + L) + δ.extCount + i), by omega⟩ := by
    intro i hi
    have hBaseEF : rfnBase efCodeSystem n m' = codeLen n + L := by
      show codeLen n + L + 0 = codeLen n + L; omega
    have hWEF : rfnW efCodeSystem n m' = codeLen n + L + (n + (n + 1)) := by
      show rfnBase efCodeSystem n m' + (n + (n + 1)) = _; rw [hBaseEF]
    show (if rfnW efCodeSystem n m' + i < codeLen n then _ else
      if rfnW efCodeSystem n m' + i < codeLen n + L then _ else
      if rfnW efCodeSystem n m' + i < rfnW efCodeSystem n m' then _ else _) = _
    rw [ifNeg (by omega), ifNeg (by omega), ifNeg (by omega), Nat.add_sub_cancel_left]
    rw [mkVar_of_lt (by omega)]
    exact congrArg FregeFormula.var (Fin.ext (by dsimp; omega))
  -- Build the unified extension definition list `D` of length `K`.
  let dFun : Nat → FregeFormula (W + K) := fun k =>
    if k < G then substN σTW (T.gates n m k)
    else if k < G + L then substN σTW (T.outBit n m (k - G))
    else if k < (G + L) + δ.extCount then substN σδ (δ.extDefs.getD (k - (G + L)) .falsum)
    else substN σEF (πEF.extDefs.getD (k - ((G + L) + δ.extCount)) .falsum)
  let D : List (FregeFormula (W + K)) := (List.range K).map dFun
  have hDlen : D.length = K := by simp only [D, List.length_map, List.length_range]
  have hDget : ∀ k, k < K → D.getD k .falsum = dFun k := by
    intro k hk
    simp only [D, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some]
  have hDval : extDefsValid W K 0 D = true := by
    show extDefsValid W K 0 ((List.range K).map dFun) = true
    rw [List.range_eq_range']
    refine extDefsValid_range dFun K 0 (fun k hk => ?_)
    rw [Nat.zero_add]
    by_cases h1 : k < G
    · show formulaUsesVarsLt (W + k) (if k < G then _ else _) = true
      rw [ifPos h1]
      refine usesLt_substN (fun j hj _ => ?_) (T.gates_valid n m k h1)
      by_cases hj1 : j < codeLen n + P.proofLen n m
      · rw [hσTW1 j hj1]; exact usesLt_mkVar (by omega)
      · show formulaUsesVarsLt _ (if j < codeLen n + P.proofLen n m then _ else _) = true
        rw [ifNeg hj1]; exact usesLt_mkVar (by omega)
    · by_cases h2 : k < G + L
      · show formulaUsesVarsLt (W + k) (if k < G then _ else if k < G + L then _ else _) = true
        rw [ifNeg h1, ifPos h2]
        refine usesLt_substN (fun j hj _ => ?_) (usesLt_self (T.outBit n m (k - G)))
        by_cases hj1 : j < codeLen n + P.proofLen n m
        · rw [hσTW1 j hj1]; exact usesLt_mkVar (by omega)
        · show formulaUsesVarsLt _ (if j < codeLen n + P.proofLen n m then _ else _) = true
          rw [ifNeg hj1]; exact usesLt_mkVar (by omega)
      · by_cases h3 : k < (G + L) + δ.extCount
        · show formulaUsesVarsLt (W + k) (if k < G then _ else if k < G + L then _ else
            if k < (G + L) + δ.extCount then _ else _) = true
          rw [ifNeg h1, ifNeg h2, ifPos h3]
          have hsrc := extDefsValid_getD δ.extDefs 0 (k - (G + L)) δ.extValid
            (by rw [δ.extLen]; omega)
          rw [Nat.zero_add] at hsrc
          refine usesLt_substN (fun j hj _ => ?_) hsrc
          by_cases hj1 : j < B
          · rw [hσδ1 j hj1]; exact usesLt_mkVar (by omega)
          · show formulaUsesVarsLt _ (if j < B then _ else _) = true
            rw [ifNeg hj1]; exact usesLt_mkVar (by omega)
        · show formulaUsesVarsLt (W + k) (if k < G then _ else if k < G + L then _ else
            if k < (G + L) + δ.extCount then _ else _) = true
          rw [ifNeg h1, ifNeg h2, ifNeg h3]
          have hsrc := extDefsValid_getD πEF.extDefs 0 (k - ((G + L) + δ.extCount)) πEF.extValid
            (by rw [πEF.extLen]; omega)
          rw [Nat.zero_add] at hsrc
          have hBaseEF : rfnBase efCodeSystem n m' = codeLen n + L := by
            show codeLen n + L + 0 = codeLen n + L; omega
          have hWEF : rfnW efCodeSystem n m' = codeLen n + L + (n + (n + 1)) := by
            show rfnBase efCodeSystem n m' + (n + (n + 1)) = _; rw [hBaseEF]
          refine usesLt_substN (fun j hj _ => ?_) hsrc
          by_cases hj1 : j < codeLen n
          · rw [hσEF1 j hj1]; exact usesLt_mkVar (by omega)
          · by_cases hj2 : j < codeLen n + L
            · show formulaUsesVarsLt _ (if j < codeLen n then _ else
                if j < codeLen n + L then _ else _) = true
              rw [ifNeg hj1, ifPos hj2]; exact usesLt_mkVar (by omega)
            · by_cases hj3 : j < rfnW efCodeSystem n m'
              · show formulaUsesVarsLt _ (if j < codeLen n then _ else
                  if j < codeLen n + L then _ else if j < rfnW efCodeSystem n m' then _ else _) = true
                rw [ifNeg hj1, ifNeg hj2, ifPos hj3]; exact usesLt_mkVar (by omega)
              · show formulaUsesVarsLt _ (if j < codeLen n then _ else
                  if j < codeLen n + L then _ else if j < rfnW efCodeSystem n m' then _ else _) = true
                rw [ifNeg hj1, ifNeg hj2, ifNeg hj3]; exact usesLt_mkVar (by omega)
  -- Helper: composing `σδ` with the translator's internal shift `σT` yields `σTW`.
  have hCompT : ∀ (φ : FregeFormula (codeLen n + P.proofLen n m + G)),
      substN σδ (substN (fun j =>
        if j < codeLen n + P.proofLen n m then mkVar (B + (G + L)) j
        else mkVar (B + (G + L)) (B + (j - (codeLen n + P.proofLen n m)))) φ) =
        substN σTW φ := by
    intro φ
    induction φ with
    | falsum => rfl
    | var v =>
        show substN σδ (if v.val < codeLen n + P.proofLen n m then mkVar (B + (G + L)) v.val
          else mkVar (B + (G + L)) (B + (v.val - (codeLen n + P.proofLen n m)))) = σTW v.val
        by_cases h1 : v.val < codeLen n + P.proofLen n m
        · rw [ifPos h1, substN_mkVar σδ (by omega), hσδ1 v.val (by omega), hσTW1 v.val h1]
        · rw [ifNeg h1, substN_mkVar σδ (by omega), hσδ2 _]
          show mkVar (W + K) (W + (v.val - (codeLen n + P.proofLen n m))) =
            if v.val < codeLen n + P.proofLen n m then _ else _
          rw [ifNeg h1]
    | imp a b iha ihb =>
        show (substN σδ (substN (fun j =>
          if j < codeLen n + P.proofLen n m then mkVar (B + (G + L)) j
          else mkVar (B + (G + L)) (B + (j - (codeLen n + P.proofLen n m)))) a)).imp
          (substN σδ (substN (fun j =>
          if j < codeLen n + P.proofLen n m then mkVar (B + (G + L)) j
          else mkVar (B + (G + L)) (B + (j - (codeLen n + P.proofLen n m)))) b)) =
          (substN σTW a).imp (substN σTW b)
        rw [iha, ihb]
  -- Helper: composing `σδ` with `σE` yields `σEF` on `efVerifierFormula n m'`.
  have hCompE : ∀ (φ : FregeFormula (codeLen n + L)),
      substN σδ (substN (fun j =>
        if j < codeLen n then mkVar (B + (G + L)) j
        else mkVar (B + (G + L)) (B + G + (j - codeLen n))) φ) = substN σEF φ := by
    intro φ
    induction φ with
    | falsum => rfl
    | var v =>
        show substN σδ (if v.val < codeLen n then mkVar (B + (G + L)) v.val
          else mkVar (B + (G + L)) (B + G + (v.val - codeLen n))) = σEF v.val
        by_cases h1 : v.val < codeLen n
        · rw [ifPos h1, substN_mkVar σδ (by omega), hσδ1 v.val (by omega), hσEF1 v.val h1]
        · rw [ifNeg h1, substN_mkVar σδ (by omega)]
          have e : B + G + (v.val - codeLen n) = B + (G + (v.val - codeLen n)) := Nat.add_assoc _ _ _
          rw [e, hσδ2 _]
          have h2 : v.val < codeLen n + L := v.isLt
          have e2 : codeLen n + (v.val - codeLen n) = v.val := by omega
          rw [← e2, hσEF2 (v.val - codeLen n) (by omega), Nat.add_sub_cancel_left]
          exact congrArg (mkVar _) (Nat.add_assoc W G _).symm
    | imp a b iha ihb =>
        show (substN σδ (substN (fun j =>
          if j < codeLen n then mkVar (B + (G + L)) j
          else mkVar (B + (G + L)) (B + G + (j - codeLen n))) a)).imp
          (substN σδ (substN (fun j =>
          if j < codeLen n then mkVar (B + (G + L)) j
          else mkVar (B + (G + L)) (B + G + (j - codeLen n))) b)) =
          (substN σEF a).imp (substN σEF b)
        rw [iha, ihb]
  -- Extension biconditionals for the `G + L` translator variables.
  let Fext : Nat → FregeFormula (W + K) := fun k =>
    fregeIff (mkVar (W + K) (W + k)) (D.getD k .falsum)
  have hFext : ∀ k, k < G + L → Der (Prim (rfnHyps P n m) D) (Prim (rfnHyps P n m) D) (Fext k) 27 := by
    intro k hk
    have hkK : k < K := by omega
    have hfw := Prim.extFwd (hyps := rfnHyps P n m) (D := D) k hkK (by rw [hDlen]; exact hkK)
    have hbw := Prim.extBwd (hyps := rfnHyps P n m) (D := D) k hkK (by rw [hDlen]; exact hkK)
    have hmv : mkVar (W + K) (W + k) = .var ⟨W + k, Nat.add_lt_add_left hkK W⟩ :=
      mkVar_of_lt (Nat.add_lt_add_left hkK W)
    show Der _ _ (fregeIff (mkVar (W + K) (W + k)) (D.getD k .falsum)) 27
    rw [hmv]
    exact Der.le (Der.andI (Der.thy hfw) (Der.thy hbw)) (by omega)
  -- Step 1: replay `δ` to derive `substN σEF (efVerifierFormula n m')`.
  have hrepδ := replay (T := Prim (rfnHyps P n m) D)
    (Γ := fun x => (∃ k, k < G + L ∧ x = Fext k) ∨ Prim (rfnHyps P n m) D x) δ
    (fun v => σδ v.val)
    (fun γ hγ => by
      rcases List.mem_append.mp hγ with hV | hGO
      · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hV
        have hlift : substN σδ (liftFormula δ.extCount (liftFormula (G + L) ψ)) =
            liftFormula K (liftFormula (n + (n + 1)) ψ) := by
          rw [substN_lift, substN_lift]
          have hsub : ∀ χ : FregeFormula B,
              substN σδ χ = liftFormula K (liftFormula (n + (n + 1)) χ) := by
            intro χ
            induction χ with
            | falsum => rfl
            | var v =>
                show σδ v.val = .var ⟨v.val, _⟩
                rw [hσδ1 v.val v.isLt, mkVar_of_lt (by omega)]
            | imp a b iha ihb =>
                show (substN σδ a).imp (substN σδ b) =
                  (liftFormula K (liftFormula (n + (n + 1)) a)).imp
                    (liftFormula K (liftFormula (n + (n + 1)) b))
                rw [iha, ihb]
          exact hsub ψ
        show (∃ k, k < G + L ∧ _) ∨ Prim (rfnHyps P n m) D (substN σδ _)
        rw [hlift]
        exact Or.inr (Prim.hyp (verHyps_mem_rfnHyps P n m hψ))
      · rcases List.mem_append.mp hGO with h1 | h2
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h1
          have hj' : j < G := List.mem_range.mp hj
          refine Or.inl ⟨j, by omega, ?_⟩
          show substN σδ (liftFormula δ.extCount (fregeIff _ _)) = Fext j
          rw [substN_lift, (isHom_substN σδ).map_iff, substN_mkVar σδ (by omega), hσδ2 j, hCompT]
          show fregeIff _ _ = fregeIff _ (D.getD j .falsum)
          rw [hDget j (by omega)]
          show fregeIff _ _ = fregeIff _ (if j < G then _ else _)
          rw [ifPos hj']
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h2
          have hr' : r < L := List.mem_range.mp hr
          refine Or.inl ⟨G + r, by omega, ?_⟩
          show substN σδ (liftFormula δ.extCount (fregeIff _ _)) = Fext (G + r)
          rw [substN_lift, (isHom_substN σδ).map_iff, substN_mkVar σδ (by omega)]
          have e : B + G + r = B + (G + r) := Nat.add_assoc _ _ _
          rw [e, hσδ2 (G + r), hCompT]
          show fregeIff _ _ = fregeIff _ (D.getD (G + r) .falsum)
          rw [hDget (G + r) (by omega)]
          show fregeIff _ _ = fregeIff _ (if G + r < G then _ else if G + r < G + L then _ else _)
          rw [ifNeg (by omega), ifPos (by omega), Nat.add_sub_cancel_left])
    (fun i hi _ => by
      refine Or.inr ?_
      have he : B + (G + L) + i = B + ((G + L) + i) := Nat.add_assoc _ _ _
      show Prim (rfnHyps P n m) D ((σδ (B + (G + L) + i)).imp (substN σδ (δ.extDefs.getD i .falsum)))
      rw [he, hσδ2 ((G + L) + i), mkVar_of_lt (by omega)]
      have hp := Prim.extFwd (hyps := rfnHyps P n m) (D := D) ((G + L) + i) (by omega)
        (by rw [hDlen]; omega)
      rw [hDget ((G + L) + i) (by omega)] at hp
      have hd : dFun ((G + L) + i) = substN σδ (δ.extDefs.getD i .falsum) := by
        show (if (G + L) + i < G then _ else if (G + L) + i < G + L then _ else
          if (G + L) + i < (G + L) + δ.extCount then _ else _) = _
        rw [ifNeg (by omega), ifNeg (by omega), ifPos (by omega), Nat.add_sub_cancel_left]
      rw [hd] at hp
      exact hp)
    (fun i hi _ => by
      refine Or.inr ?_
      have he : B + (G + L) + i = B + ((G + L) + i) := Nat.add_assoc _ _ _
      show Prim (rfnHyps P n m) D ((substN σδ (δ.extDefs.getD i .falsum)).imp (σδ (B + (G + L) + i)))
      rw [he, hσδ2 ((G + L) + i), mkVar_of_lt (by omega)]
      have hp := Prim.extBwd (hyps := rfnHyps P n m) (D := D) ((G + L) + i) (by omega)
        (by rw [hDlen]; omega)
      rw [hDget ((G + L) + i) (by omega)] at hp
      have hd : dFun ((G + L) + i) = substN σδ (δ.extDefs.getD i .falsum) := by
        show (if (G + L) + i < G then _ else if (G + L) + i < G + L then _ else
          if (G + L) + i < (G + L) + δ.extCount then _ else _) = _
        rw [ifNeg (by omega), ifNeg (by omega), ifPos (by omega), Nat.add_sub_cancel_left]
      rw [hd] at hp
      exact hp)
  have hVerEF : Der (Prim (rfnHyps P n m) D) (fun _ => False)
      (substN σEF (efVerifierFormula n m')) (3 * δ.steps.length + 1 + (G + L) * 27) := by
    have hcut := Der.cutFamily Fext (G + L) hFext hrepδ
    change Der _ _ (substN σδ (liftFormula δ.extCount _)) _ at hcut
    rw [substN_lift, hCompE] at hcut
    exact hcut.mono (fun _ t => Or.inl t) (fun _ g => Or.inl g)
  -- Step 2: replay `πEF` to derive `substN σEF (rfnFormula efCodeSystem n m')`.
  have hrepEF := replay (T := Prim (rfnHyps P n m) D) (Γ := Prim (rfnHyps P n m) D) πEF
    (fun v => σEF v.val) (fun _ hm => absurd hm List.not_mem_nil)
    (fun i hi _ => by
      show Prim (rfnHyps P n m) D ((σEF (rfnW efCodeSystem n m' + i)).imp
        (substN σEF (πEF.extDefs.getD i .falsum)))
      rw [hσEF4 i hi]
      have hp := Prim.extFwd (hyps := rfnHyps P n m) (D := D) ((G + L) + δ.extCount + i)
        (by omega) (by rw [hDlen]; omega)
      rw [hDget ((G + L) + δ.extCount + i) (by omega)] at hp
      have hd : dFun ((G + L) + δ.extCount + i) = substN σEF (πEF.extDefs.getD i .falsum) := by
        show (if (G + L) + δ.extCount + i < G then _ else
          if (G + L) + δ.extCount + i < G + L then _ else
          if (G + L) + δ.extCount + i < (G + L) + δ.extCount then _ else _) = _
        rw [ifNeg (by omega), ifNeg (by omega), ifNeg (by omega), Nat.add_sub_cancel_left]
      rw [hd] at hp
      exact hp)
    (fun i hi _ => by
      show Prim (rfnHyps P n m) D ((substN σEF (πEF.extDefs.getD i .falsum)).imp
        (σEF (rfnW efCodeSystem n m' + i)))
      rw [hσEF4 i hi]
      have hp := Prim.extBwd (hyps := rfnHyps P n m) (D := D) ((G + L) + δ.extCount + i)
        (by omega) (by rw [hDlen]; omega)
      rw [hDget ((G + L) + δ.extCount + i) (by omega)] at hp
      have hd : dFun ((G + L) + δ.extCount + i) = substN σEF (πEF.extDefs.getD i .falsum) := by
        show (if (G + L) + δ.extCount + i < G then _ else
          if (G + L) + δ.extCount + i < G + L then _ else
          if (G + L) + δ.extCount + i < (G + L) + δ.extCount then _ else _) = _
        rw [ifNeg (by omega), ifNeg (by omega), ifNeg (by omega), Nat.add_sub_cancel_left]
      rw [hd] at hp
      exact hp)
  have hrepEF' : Der (Prim (rfnHyps P n m) D) (fun _ => False)
      (substN σEF (rfnFormula efCodeSystem n m')) (3 * πEF.steps.length + 1) := by
    have h1 : Der (Prim (rfnHyps P n m) D) (fun _ => False)
        (substN σEF (liftFormula πEF.extCount (rfnFormula efCodeSystem n m')))
        (3 * πEF.steps.length + 1) :=
      hrepEF.mono (fun _ t => Or.inl t) (fun _ g => Or.inl g)
    rw [substN_lift] at h1
    exact h1
  have hBaseEF : rfnBase efCodeSystem n m' = codeLen n + L := by
    show codeLen n + L + 0 = codeLen n + L; omega
  have hWEF : rfnW efCodeSystem n m' = codeLen n + L + (n + (n + 1)) := by
    show rfnBase efCodeSystem n m' + (n + (n + 1)) = _; rw [hBaseEF]
  have hFormEF : substN σEF (rfnFormula efCodeSystem n m') =
      (fregeConj ((rfnHyps efCodeSystem n m').map (substN σEF))).imp
        (liftFormula K (rfnGoal P n m)) := by
    show FregeFormula.imp (substN σEF (fregeConj (rfnHyps efCodeSystem n m')))
      (substN σEF ((evalAtoms (rfnW efCodeSystem n m') n (rfnBase efCodeSystem n m')).v n)) = _
    rw [(isHom_substN σEF).map_conj, substN_evalVal σEF (Nat.le_of_eq rfl) (Nat.le_refl n)]
    have e1 : rfnBase efCodeSystem n m' + n + n = codeLen n + L + (n + n) := by omega
    rw [e1, hσEF3 (n + n) (by omega)]
    have hgl : liftFormula K (rfnGoal P n m) = mkVar (W + K) (B + (n + n)) := by
      have e2 : B + n + n = B + (n + n) := Nat.add_assoc _ _ _
      show liftFormula K (if n < n + 1 then mkVar W (B + n + n) else .falsum) = _
      rw [ifPos (Nat.lt_succ_self n), e2, lift_mkVar K (by omega)]
    rw [hgl]
  rw [hFormEF] at hrepEF'
  -- Step 3: discharge every substituted hypothesis of `rfnHyps efCodeSystem n m'`.
  have hHypsEF : ∀ φ, φ ∈ (rfnHyps efCodeSystem n m').map (substN σEF) →
      Der (Prim (rfnHyps P n m) D) (fun _ => False) φ (3 * δ.steps.length + 1 + (G + L) * 27) := by
    intro φ hφ
    obtain ⟨h0, hm, rfl⟩ := List.mem_map.mp hφ
    rcases rfnHyps_cases efCodeSystem n m' hm with ⟨i, hi, _⟩ | rfl | ⟨u, hu, rfl⟩
    · exact absurd hi (Nat.not_lt_zero i)
    · rw [substN_lift]
      exact hVerEF
    · have hmem : fregeIff ((rfnAtoms P n m).v u) ((rfnAtoms P n m).gate u) ∈ rfnHyps P n m :=
        List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨u, List.mem_range.mpr (Nat.lt_succ_of_le hu), rfl⟩))
      have heq : substN σEF (fregeIff ((rfnAtoms efCodeSystem n m').v u)
          ((rfnAtoms efCodeSystem n m').gate u)) =
          liftFormula K (fregeIff ((rfnAtoms P n m).v u) ((rfnAtoms P n m).gate u)) := by
        have hA : gAtoms n (fun idx => σEF idx)
            (fun i => σEF (rfnBase efCodeSystem n m' + i))
            (fun j => σEF (rfnBase efCodeSystem n m' + n + j)) =
            gAtoms n (fun idx => liftFormula K (mkVar W idx))
              (fun i => liftFormula K (mkVar W (B + i)))
              (fun j => liftFormula K (mkVar W (B + n + j))) := by
          refine gAtoms_congr (fun idx hidx => ?_) (fun i hi => ?_) (fun j hj => ?_)
          · rw [hσEF1 idx hidx, lift_mkVar K (by omega)]
          · rw [hBaseEF, hσEF3 i (by omega), lift_mkVar K (by omega)]
          · have e1 : rfnBase efCodeSystem n m' + n + j = codeLen n + L + (n + j) := by omega
            have e2 : B + (n + j) = B + n + j := (Nat.add_assoc _ _ _).symm
            rw [e1, hσEF3 (n + j) (by omega), e2, lift_mkVar K (by omega)]
        have hv1 : substN σEF ((rfnAtoms efCodeSystem n m').v u) =
            liftFormula K ((rfnAtoms P n m).v u) := by
          show substN σEF ((evalAtoms (rfnW efCodeSystem n m') n (rfnBase efCodeSystem n m')).v u) = _
          rw [substN_evalVal σEF (Nat.le_of_eq rfl) hu]
          have e1 : rfnBase efCodeSystem n m' + n + u = codeLen n + L + (n + u) := by omega
          rw [e1, hσEF3 (n + u) (by omega)]
          show mkVar (W + K) (B + (n + u)) = liftFormula K (if u < n + 1 then mkVar W (B + n + u) else .falsum)
          rw [ifPos (Nat.lt_succ_of_le hu), lift_mkVar K (by omega)]
          exact congrArg (mkVar _) (Nat.add_assoc B n u).symm
        have hg1 : substN σEF ((rfnAtoms efCodeSystem n m').gate u) =
            liftFormula K ((rfnAtoms P n m).gate u) := by
          show substN σEF ((evalAtoms (rfnW efCodeSystem n m') n (rfnBase efCodeSystem n m')).gate u) = _
          rw [substN_evalGate σEF (Nat.le_of_eq rfl) (by omega) u, hA]
          have hP' : liftFormula K ((rfnAtoms P n m).gate u) =
              (gAtoms n (fun idx => liftFormula K (mkVar W idx))
                (fun i => liftFormula K (mkVar W (B + i)))
                (fun j => liftFormula K (mkVar W (B + n + j)))).gate u := by
            have hE : (rfnAtoms P n m).gate u =
                (gAtoms n (fun idx => mkVar W idx) (fun i => mkVar W (B + i))
                  (fun j => mkVar W (B + n + j))).gate u := by
              show (evalAtoms W n B).gate u = _
              have h1 := substN_evalGate (W := W) (W' := W) (n := n) (offA := B) (fun j => mkVar W j)
                (Nat.le_of_eq rfl) (by omega) u
              have hId : ∀ χ : FregeFormula W, substN (fun j => mkVar W j) χ = χ := by
                intro χ
                induction χ with
                | falsum => rfl
                | var v => exact mkVar_of_lt v.isLt
                | imp a b iha ihb =>
                    show (substN (fun j => mkVar W j) a).imp (substN (fun j => mkVar W j) b) = _
                    rw [iha, ihb]
              rw [hId] at h1
              exact h1
            rw [hE, (isHom_lift W K).map_gGate n _ _ _ u]
          exact hP'.symm
        rw [(isHom_substN σEF).map_iff, (isHom_lift W K).map_iff, hv1, hg1]
      rw [heq]
      exact Der.le (Der.thy (Prim.hyp hmem)) (by omega)
  -- Combine with `Der.conjI`, `Der.mp`, `der_conj_deduction`, and `Der.toEFDeriv`.
  have hConj := Der.conjI ((rfnHyps efCodeSystem n m').map (substN σEF)) hHypsEF
  have hLenEF : ((rfnHyps efCodeSystem n m').map (substN σEF)).length = n + 2 := by
    simp only [List.length_map, rfnHyps, List.length_append, List.length_cons, List.length_range]
    show 0 + (n + 1 + 1) = n + 2
    omega
  rw [hLenEF] at hConj
  have hGoal := Der.mp hConj hrepEF'
  have hDed := der_conj_deduction hGoal
  have hLenP : (rfnHyps P n m).length = Hf n m := by
    simp only [rfnHyps, List.length_append, List.length_map, List.length_cons, List.length_range, Hf]
  rw [hLenP] at hDed
  obtain ⟨π, hπ⟩ := hDed.toEFDeriv (hyps := []) (D := D) (goal := rfnFormula P n m) hDlen hDval
  have hbound := arith_trans_rfn (K1 := G + L) (K2 := δ.extCount) (K3 := πEF.extCount)
    (L1 := δ.steps.length) (L2 := πEF.steps.length)
    (S1 := T.verifSize n m) (S2 := cRfn n m) (GL := G + L) (H := Hf n m) (n := n) hδ hπEF
  exact ⟨π, Nat.le_trans hπ hbound⟩

/-- **Combined per-system Krajíček–Pudlák reflection-to-simulation theorem.** For any
polynomial-size circuit proof system `P`, polynomial-size `EF` proofs of `rfnFormula P`
imply that `EF` polynomially simulates `P`, and conversely any `EF`-verifiable polynomial-size
circuit translator from `P` into `efCodeSystem` yields polynomial-size `EF` proofs of
`rfnFormula P`. -/
theorem ef_p_simulates_iff_ef_proves_rfn {P : CircuitProofSystem} (hP : PolyCircuitSystem P) :
    (HasPolyRfn P → EFPSimulates P) ∧ (Nonempty (EFVerifiableTrans P) → HasPolyRfn P) :=
  ⟨ef_proves_rfn_implies_ef_p_simulates hP,
    fun ⟨T⟩ => ef_p_simulates_implies_ef_proves_rfn hP T⟩

/-! ## Section 4: Krajíček–Pudlák Optimality Criterion & Reflection Separations -/

/-- General two-variable polynomial composition: if `f`, `g`, and `h` are polynomially bounded,
then `(n, m) ↦ f (g n m) (h n m)` is polynomially bounded. -/
theorem PolyB.comp2 {f g h : Nat → Nat → Nat} (hf : PolyB f) (hg : PolyB g) (hh : PolyB h) :
    PolyB (fun n m => f (g n m) (h n m)) := by
  obtain ⟨c₁, k₁, h₁⟩ := hf
  obtain ⟨c₂, k₂, h₂⟩ := hg
  obtain ⟨c₃, k₃, h₃⟩ := hh
  let k := k₂ + k₃ + 1
  refine ⟨c₁ * (c₂ + c₃ + 1) ^ k₁, k * k₁, fun n m => ?_⟩
  have hN : 1 ≤ n + m + 2 := by omega
  have e1 : (n + m + 2) ^ k₂ ≤ (n + m + 2) ^ k := PolyB.pow_mono hN (by omega)
  have e2 : (n + m + 2) ^ k₃ ≤ (n + m + 2) ^ k := PolyB.pow_mono hN (by omega)
  have e3 : n + m + 2 ≤ (n + m + 2) ^ k := by
    have hpow := PolyB.pow_mono hN (show 1 ≤ k by omega)
    rw [Nat.pow_one] at hpow
    exact hpow
  have hsum : g n m + h n m + 2 ≤ (c₂ + c₃ + 1) * (n + m + 2) ^ k := by
    have hg' := Nat.le_trans (h₂ n m) (Nat.mul_le_mul_left c₂ e1)
    have hh' := Nat.le_trans (h₃ n m) (Nat.mul_le_mul_left c₃ e2)
    have h2' : 2 ≤ (n + m + 2) ^ k := Nat.le_trans (by omega) e3
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  have hp := Nat.pow_le_pow_left hsum k₁
  rw [Nat.mul_pow, ← Nat.pow_mul] at hp
  have hm := Nat.mul_le_mul_left c₁ hp
  rw [← Nat.mul_assoc] at hm
  exact Nat.le_trans (h₁ (g n m) (h n m)) hm

/-- Triangular numbers `tri s = 1 + 2 + ... + s`. -/
def tri : Nat → Nat
  | 0 => 0
  | s + 1 => tri s + (s + 1)

/-- Quadratic upper bound on triangular numbers. -/
theorem tri_le (s : Nat) : tri s ≤ s * s + s := by
  induction s with
  | zero => exact Nat.le_refl 0
  | succ s ih =>
      show tri s + (s + 1) ≤ (s + 1) * (s + 1) + (s + 1)
      have hsq : s * s + s ≤ (s + 1) * (s + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      omega

/-- Cantor pairing of two natural numbers. -/
def cantor (n m : Nat) : Nat := tri (n + m) + n

/-- Cantor pairing is quadratically bounded. -/
theorem polyB_cantor : PolyB cantor := by
  refine ⟨2, 2, fun n m => ?_⟩
  have h := tri_le (n + m)
  show tri (n + m) + n ≤ 2 * (n + m + 2) ^ 2
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hsq : (n + m) * (n + m) ≤ (n + m + 2) * (n + m + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hlin : (n + m) + n ≤ (n + m + 2) * (n + m + 2) := by
    have h1 : 2 * (n + m + 2) ≤ (n + m + 2) * (n + m + 2) :=
      Nat.mul_le_mul_right (n + m + 2) (by omega)
    omega
  omega

/-- Recursive inverse of the Cantor pairing. -/
def uncantorAux (rem k : Nat) : Nat × Nat :=
  if h : rem ≤ k then (rem, k - rem) else uncantorAux (rem - (k + 1)) (k + 1)
termination_by rem
decreasing_by omega

/-- Left inverse of `cantor`. -/
def uncantor (z : Nat) : Nat × Nat := uncantorAux z 0

/-- Triangular numbers are monotone under addition. -/
theorem tri_le_add (k d : Nat) : tri k ≤ tri (k + d) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Inductive invariant for `uncantorAux`. -/
theorem uncantorAux_tri (d k r : Nat) (hr : r ≤ k + d) :
    uncantorAux (tri (k + d) - tri k + r) k = (r, k + d - r) := by
  induction d generalizing k with
  | zero =>
      rw [uncantorAux]
      have hz : tri (k + 0) - tri k + r = r := by rw [Nat.add_zero, Nat.sub_self, Nat.zero_add]
      have hle : r ≤ k := by omega
      rw [hz]
      simp only [hle, ↓reduceDIte, Nat.add_zero]
  | succ d ih =>
      have htri : tri k ≤ tri (k + d) := tri_le_add k d
      have hstep : tri (k + (d + 1)) - tri k + r =
          (k + 1) + (tri ((k + 1) + d) - tri (k + 1) + r) := by
        have h1 : tri (k + (d + 1)) = tri ((k + 1) + d) := congrArg tri (by omega)
        have h2 : tri (k + 1) = tri k + (k + 1) := rfl
        have h3 : tri (k + 1) ≤ tri ((k + 1) + d) := tri_le_add (k + 1) d
        omega
      have hgt : ¬ (tri (k + (d + 1)) - tri k + r ≤ k) := by omega
      rw [uncantorAux]
      simp only [hgt, ↓reduceDIte]
      have hsub : tri (k + (d + 1)) - tri k + r - (k + 1) =
          tri ((k + 1) + d) - tri (k + 1) + r := by omega
      rw [hsub, ih (k + 1) (by omega)]
      exact Prod.ext rfl (by omega)

/-- `uncantor` is a left inverse to `cantor`. -/
theorem uncantor_cantor (n m : Nat) : uncantor (cantor n m) = (n, m) := by
  have h := uncantorAux_tri (n + m) 0 n (by omega)
  have hz : tri (0 + (n + m)) - tri 0 + n = cantor n m := by
    simp only [cantor, tri, Nat.zero_add, Nat.sub_zero]
  rw [hz] at h
  show uncantorAux (cantor n m) 0 = (n, m)
  rw [h]
  exact Prod.ext rfl (by omega)

/-- Formula size is preserved by `liftFormula`. -/
theorem fsize_liftFormula {W : Nat} (K : Nat) : ∀ (φ : FregeFormula W),
    fsize (liftFormula K φ) = fsize φ
  | .falsum => rfl
  | .var _ => rfl
  | .imp a b => by
      show fsize (liftFormula K a) + fsize (liftFormula K b) + 1 = fsize a + fsize b + 1
      rw [fsize_liftFormula K a, fsize_liftFormula K b]

/-- Size bound for a constant formula. -/
theorem fsize_constF {W : Nat} (b : Bool) : fsize (constF (W := W) b) ≤ 3 := by
  cases b
  · show 1 ≤ 3; omega
  · show 3 ≤ 3; omega

/-- Size bound for an indexed disjunction. -/
theorem fsize_bigOr {W : Nat} (f : Nat → FregeFormula W) (S : Nat) :
    ∀ b : Nat, (∀ i, i < b → fsize (f i) ≤ S) → fsize (bigOr b f) ≤ b * (S + 3) + 1
  | 0, _ => by show 1 ≤ 0 * (S + 3) + 1; omega
  | b + 1, hf => by
      have ih := fsize_bigOr f S b (fun i hi => hf i (Nat.lt_succ_of_lt hi))
      have hb := hf b (Nat.lt_succ_self b)
      show fsize (f b) + 1 + 1 + fsize (bigOr b f) + 1 ≤ (b + 1) * (S + 3) + 1
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Size bound for an indexed conjunction. -/
theorem fsize_bigAnd {W : Nat} (f : Nat → FregeFormula W) (S : Nat) :
    ∀ b : Nat, (∀ i, i < b → fsize (f i) ≤ S) → fsize (bigAnd b f) ≤ b * (S + 5) + 3
  | 0, _ => by show 3 ≤ 0 * (S + 5) + 3; omega
  | b + 1, hf => by
      have ih := fsize_bigAnd f S b (fun i hi => hf i (Nat.lt_succ_of_lt hi))
      have hb := hf b (Nat.lt_succ_self b)
      show fsize (f b) + (fsize (bigAnd b f) + 1 + 1) + 1 + 1 + 1 ≤ (b + 1) * (S + 5) + 3
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Size bound for `fregeConj`. -/
theorem fsize_fregeConj {W : Nat} (S : Nat) :
    ∀ hs : List (FregeFormula W), (∀ φ, φ ∈ hs → fsize φ ≤ S) →
      fsize (fregeConj hs) ≤ hs.length * (S + 5) + 3
  | [], _ => by show 3 ≤ 0 * (S + 5) + 3; omega
  | h0 :: rest, hs => by
      have ih := fsize_fregeConj S rest (fun φ hm => hs φ (List.mem_cons_of_mem _ hm))
      have h1 := hs h0 List.mem_cons_self
      show fsize h0 + (fsize (fregeConj rest) + 1 + 1) + 1 + 1 + 1 ≤
        (rest.length + 1) * (S + 5) + 3
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Size of a single evaluator gate formula in `rfnAtoms P n m`. -/
theorem fsize_rfnGate (P : CircuitProofSystem) (n m u : Nat) (hu : u ≤ n) :
    fsize ((rfnAtoms P n m).gate u) ≤ 40 * n + 100 := by
  have hbit : ∀ b l i, fsize (bit (rfnW P n m) b l i) = 1 := by
    intro b l i
    by_cases h : i < l
    · show fsize (if i < l then mkVar _ (b + i) else .falsum) = 1
      rw [ifPos h, fsize_mkVar]
    · show fsize (if i < l then mkVar _ (b + i) else .falsum) = 1
      rw [ifNeg h]; rfl
  have h1 := fsize_bigOr (W := rfnW P n m) (fun i =>
      fregeAnd (bit _ 0 (codeLen n) (u * rowWidth n + 3 + i)) (bit _ (rfnBase P n m) n i)) 7 n
    (fun i _ => by show fsize (bit _ _ _ _) + (fsize (bit _ _ _ _) + 1 + 1) + 1 + 1 + 1 ≤ 7
                   rw [hbit, hbit])
  have hrv : fsize ((rfnAtoms P n m).rv u) ≤ n * (7 + 3) + 1 := h1
  have h2 := fsize_bigOr (W := rfnW P n m) (fun j =>
      fregeAnd ((rfnAtoms P n m).pl u j) ((rfnAtoms P n m).v j)) 7 u
    (fun j _ => by show fsize (bit _ _ _ _) + (fsize (bit _ _ _ _) + 1 + 1) + 1 + 1 + 1 ≤ 7
                   rw [hbit, hbit])
  have h3 := fsize_bigOr (W := rfnW P n m) (fun j =>
      fregeAnd ((rfnAtoms P n m).pr u j) ((rfnAtoms P n m).v j)) 7 u
    (fun j _ => by show fsize (bit _ _ _ _) + (fsize (bit _ _ _ _) + 1 + 1) + 1 + 1 + 1 ≤ 7
                   rw [hbit, hbit])
  have h2' : u * (7 + 3) + 1 ≤ n * 10 + 1 := by omega
  have h3' : u * (7 + 3) + 1 ≤ n * 10 + 1 := by omega
  show fsize (gateF ((rfnAtoms P n m).tV u) ((rfnAtoms P n m).tI u) ((rfnAtoms P n m).tE u)
      ((rfnAtoms P n m).rv u)
      (bigOr u (fun j => fregeAnd ((rfnAtoms P n m).pl u j) ((rfnAtoms P n m).v j)))
      (bigOr u (fun j => fregeAnd ((rfnAtoms P n m).pr u j) ((rfnAtoms P n m).v j)))) ≤ _
  have htV : fsize ((rfnAtoms P n m).tV u) = 1 := hbit _ _ _
  have htI : fsize ((rfnAtoms P n m).tI u) = 1 := hbit _ _ _
  have htE : fsize ((rfnAtoms P n m).tE u) = 1 := hbit _ _ _
  generalize (rfnAtoms P n m).rv u = rv at hrv ⊢
  generalize bigOr u (fun j => fregeAnd ((rfnAtoms P n m).pl u j) ((rfnAtoms P n m).v j)) = lv at h2 ⊢
  generalize bigOr u (fun j => fregeAnd ((rfnAtoms P n m).pr u j) ((rfnAtoms P n m).v j)) = rrv at h3 ⊢
  unfold gateF fregeOr fregeAnd FregeFormula.neg
  dsimp only [fsize]
  rw [htV, htI, htE]
  omega

/-- Polynomial upper bound on the variable count plus formula size of `rfnFormula P n m`. -/
def rfnPadLen (P : CircuitProofSystem) (n m : Nat) : Nat :=
  rfnW P n m + fsize (rfnFormula P n m)

/-- `rfnPadLen P` is polynomially bounded whenever `P` is a polynomial-size circuit proof
system. -/
theorem polyB_rfnPadLen {P : CircuitProofSystem} (hP : PolyCircuitSystem P) :
    PolyB (rfnPadLen P) := by
  have hCL : PolyB (fun n _ => codeLen n) := by
    unfold codeLen rowWidth
    exact PolyB.mul (PolyB.add PolyB.fst (PolyB.const 1))
      (PolyB.add (PolyB.add (PolyB.const 3) PolyB.fst)
        (PolyB.mul (PolyB.const 2) (PolyB.add PolyB.fst (PolyB.const 1))))
  have hGC : PolyB (fun n m => (P.verifier n m).gateCount) :=
    PolyB.mono (fun n m => (P.verifier n m).gateCount_le) hP.2
  have hW : PolyB (rfnW P) := by
    unfold rfnW rfnBase
    exact PolyB.add (PolyB.add (PolyB.add hCL hP.1) hGC)
      (PolyB.add PolyB.fst (PolyB.add PolyB.fst (PolyB.const 1)))
  have hF : PolyB (fun n m => fsize (rfnFormula P n m)) := by
    let B : Nat → Nat → Nat := fun n m =>
      ((P.verifier n m).gateCount + n + 2) * (2 * (P.verifier n m).symSize + 80 * n + 220) + 10
    have hB : PolyB B :=
      PolyB.add
        (PolyB.mul (PolyB.add (PolyB.add hGC PolyB.fst) (PolyB.const 2))
          (PolyB.add (PolyB.add (PolyB.mul (PolyB.const 2) hP.2)
            (PolyB.mul (PolyB.const 80) PolyB.fst)) (PolyB.const 220)))
        (PolyB.const 10)
    refine PolyB.mono (fun n m => ?_) hB
    have hMax : ∀ φ, φ ∈ rfnHyps P n m →
        fsize φ ≤ 2 * (P.verifier n m).symSize + 80 * n + 210 := by
      intro φ hφ
      rcases rfnHyps_cases P n m hφ with ⟨i, hi, rfl⟩ | rfl | ⟨u, hu, rfl⟩
      · rw [fsize_liftFormula, fsize_iff, fsize_mkVar]
        have hgi := (P.verifier n m).fsize_gate_le hi
        omega
      · rw [fsize_liftFormula]
        have ho := (P.verifier n m).fsize_out_le
        omega
      · rw [fsize_iff]
        have hv : fsize ((rfnAtoms P n m).v u) = 1 := by
          show fsize (if u < n + 1 then mkVar _ (rfnBase P n m + n + u) else .falsum) = 1
          rw [ifPos (Nat.lt_succ_of_le hu), fsize_mkVar]
        have hg := fsize_rfnGate P n m u hu
        omega
    have hConj := fsize_fregeConj _ (rfnHyps P n m) hMax
    have hLen : (rfnHyps P n m).length = (P.verifier n m).gateCount + n + 2 := by
      simp only [rfnHyps, List.length_append, List.length_map, List.length_cons, List.length_range]
      omega
    rw [hLen] at hConj
    have hGoal : fsize (rfnGoal P n m) = 1 := by
      show fsize (if n < n + 1 then mkVar _ (rfnBase P n m + n + n) else .falsum) = 1
      rw [ifPos (Nat.lt_succ_self n), fsize_mkVar]
    show fsize (fregeConj (rfnHyps P n m)) + fsize (rfnGoal P n m) + 1 ≤ B n m
    have hmul := Nat.mul_le_mul_left ((P.verifier n m).gateCount + n + 2)
      (show 2 * (P.verifier n m).symSize + 80 * n + 210 + 5 ≤
        2 * (P.verifier n m).symSize + 80 * n + 220 by omega)
    dsimp only [B]
    omega
  exact PolyB.add hW hF

/-- Semantic evaluation of `bigAnd`: true iff every conjunct evaluates to `true`. -/
theorem evalN_bigAnd {W : Nat} (s : Nat → Bool) (f : Nat → FregeFormula W) :
    ∀ b : Nat, evalN s (bigAnd b f) = true ↔ ∀ j, j < b → evalN s (f j) = true
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | b + 1 => by
      show evalN s (fregeAnd (f b) (bigAnd b f)) = true ↔ _
      rw [evalN_and, Bool.and_eq_true, evalN_bigAnd s f b]
      constructor
      · rintro ⟨hb, hrest⟩ j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact hrest j hlt
        · exact hb
      · intro h
        exact ⟨h b (Nat.lt_succ_self b), fun j hj => h j (Nat.lt_succ_of_lt hj)⟩

/-- Formula checking bit-for-bit equality of the first `N` variables against `target`. -/
def eqBitsForm (N : Nat) (target : List Bool) : FregeFormula N :=
  bigAnd N (fun j => fregeIff (mkVar N j) (constF (bitsVal target j)))

/-- Semantic characterization of `eqBitsForm`. -/
theorem evalN_eqBitsForm {N : Nat} (s : Nat → Bool) (target : List Bool) :
    evalN s (eqBitsForm N target) = true ↔ ∀ j, j < N → s j = bitsVal target j := by
  rw [eqBitsForm, evalN_bigAnd]
  constructor
  · intro h j hj
    have hj' := h j hj
    rw [evalN_iff, evalN_mkVar s hj] at hj'
    have heq := beq_iff_eq.mp hj'
    rw [heq]
    cases bitsVal target j <;> rfl
  · intro h j hj
    rw [evalN_iff, evalN_mkVar s hj, h j hj]
    cases bitsVal target j <;> rfl

/-- Linear size bound on `eqBitsForm`. -/
theorem fsize_eqBitsForm (N : Nat) (target : List Bool) :
    fsize (eqBitsForm N target) ≤ 21 * N + 3 := by
  have h := fsize_bigAnd (W := N)
    (fun j => fregeIff (mkVar N j) (constF (bitsVal target j))) 16 N (fun j _ => by
      rw [fsize_iff, fsize_mkVar]
      have hc := fsize_constF (W := N) (bitsVal target j)
      omega)
  rw [Nat.mul_comm] at h
  exact h

/-- `codeEval` depends only on the first `codeLen n` bits of the formula code. -/
theorem codeEval_congr {n : Nat} {c₁ c₂ : List Bool}
    (h : ∀ j, j < codeLen n → bitsVal c₁ j = bitsVal c₂ j) (α : List Bool) :
    codeEval n c₁ α = codeEval n c₂ α := by
  have hinp : ∀ j, j < codeLen n + n →
      joinVal (codeLen n) (bitsVal c₁) (bitsVal α) j =
        joinVal (codeLen n) (bitsVal c₂) (bitsVal α) j := by
    intro j hj
    by_cases h1 : j < codeLen n
    · show (if j < codeLen n then bitsVal c₁ j else _) =
        (if j < codeLen n then bitsVal c₂ j else _)
      rw [ifPos h1, ifPos h1, h j h1]
    · show (if j < codeLen n then bitsVal c₁ j else _) =
        (if j < codeLen n then bitsVal c₂ j else _)
      rw [ifNeg h1, ifNeg h1]
  have hrun := (evalFormCirc n).run_unique (i := n + 1) (Nat.le_refl _)
    (joinVal (codeLen n) (bitsVal c₁) (bitsVal α))
    ((evalFormCirc n).run (n + 1) (joinVal (codeLen n) (bitsVal c₂) (bitsVal α)))
    (fun j hj => by
      rw [(evalFormCirc n).run_stable (Nat.zero_le _) _ hj]
      exact (hinp j hj).symm)
    (fun i hi => (evalFormCirc n).run_gate hi (Nat.le_refl _) _)
  show evalN ((evalFormCirc n).run (n + 1) (joinVal (codeLen n) (bitsVal c₁) (bitsVal α)))
      (bit (codeLen n + n + (n + 1)) (codeLen n + n) (n + 1) n) =
    evalN ((evalFormCirc n).run (n + 1) (joinVal (codeLen n) (bitsVal c₂) (bitsVal α)))
      (bit (codeLen n + n + (n + 1)) (codeLen n + n) (n + 1) n)
  rw [evalN_bit _ n (Nat.le_refl _), evalN_bit _ n (Nat.le_refl _),
    hrun (codeLen n + n + n) (by omega)]

/-- Unlifting an `EFDeriv [] (liftFormula K φ)` back to a closed `EFDeriv [] φ` by substituting
`.falsum` for the unused padding variables, with at most a factor-3 size overhead. -/
theorem efDeriv_unlift {W K : Nat} {φ : FregeFormula W} (π : EFDeriv [] (liftFormula K φ)) :
    ∃ π' : EFDeriv [] φ, π'.size ≤ 3 * π.size + 10 := by
  let σN : Nat → FregeFormula (W + π.extCount) := fun j =>
    if j < W then mkVar _ j
    else if j < W + K then .falsum
    else mkVar _ (W + (j - (W + K)))
  have hσ1 : ∀ j, j < W → σN j = mkVar _ j := fun j hj => ifPos hj
  have hσ3 : ∀ i (hi : i < π.extCount),
      σN (W + K + i) = .var ⟨W + i, Nat.add_lt_add_left hi W⟩ := by
    intro i hi
    show (if W + K + i < W then _ else if W + K + i < W + K then _ else _) = _
    rw [ifNeg (by omega), ifNeg (by omega), Nat.add_sub_cancel_left]
    exact mkVar_of_lt _
  let D : List (FregeFormula (W + π.extCount)) :=
    (List.range π.extCount).map (fun k => substN σN (π.extDefs.getD k .falsum))
  have hDlen : D.length = π.extCount := by simp only [D, List.length_map, List.length_range]
  have hDget : ∀ k, k < π.extCount → D.getD k .falsum = substN σN (π.extDefs.getD k .falsum) := by
    intro k hk
    simp only [D, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some]
  have hDval : extDefsValid W π.extCount 0 D = true := by
    show extDefsValid W π.extCount 0 ((List.range π.extCount).map _) = true
    rw [List.range_eq_range']
    refine extDefsValid_range _ π.extCount 0 (fun k hk => ?_)
    rw [Nat.zero_add]
    have hsrc := extDefsValid_getD π.extDefs 0 k π.extValid (by rw [π.extLen]; exact hk)
    rw [Nat.zero_add] at hsrc
    refine usesLt_substN (fun j hj _ => ?_) hsrc
    by_cases h1 : j < W
    · rw [hσ1 j h1]; exact usesLt_mkVar (by omega)
    · by_cases h2 : j < W + K
      · show formulaUsesVarsLt _ (if j < W then _ else if j < W + K then _ else _) = true
        rw [ifNeg h1, ifPos h2]; rfl
      · show formulaUsesVarsLt _ (if j < W then _ else if j < W + K then _ else _) = true
        rw [ifNeg h1, ifNeg h2]; exact usesLt_mkVar (by omega)
  have hrep := replay (T := Prim [] D) (Γ := Prim [] D) π (fun v => σN v.val)
    (fun _ hm => absurd hm List.not_mem_nil)
    (fun i hi _ => by
      rw [hσ3 i hi]
      have hp := Prim.extFwd (hyps := []) (D := D) i hi (by rw [hDlen]; exact hi)
      rw [hDget i hi] at hp
      exact hp)
    (fun i hi _ => by
      rw [hσ3 i hi]
      have hp := Prim.extBwd (hyps := []) (D := D) i hi (by rw [hDlen]; exact hi)
      rw [hDget i hi] at hp
      exact hp)
  have hrep' : Der (Prim [] D) (fun _ => False)
      (substN σN (liftFormula π.extCount (liftFormula K φ))) (3 * π.steps.length + 1) :=
    hrep.mono (fun _ t => Or.inl t) (fun _ g => Or.inl g)
  have hgoal : substN σN (liftFormula π.extCount (liftFormula K φ)) =
      liftFormula π.extCount φ := by
    rw [substN_lift, substN_lift]
    have hsub : ∀ χ : FregeFormula W, substN σN χ = liftFormula π.extCount χ := by
      intro χ
      induction χ with
      | falsum => rfl
      | var v =>
          show σN v.val = .var ⟨v.val, _⟩
          rw [hσ1 v.val v.isLt, mkVar_of_lt (by omega)]
      | imp a b iha ihb =>
          show (substN σN a).imp (substN σN b) =
            (liftFormula π.extCount a).imp (liftFormula π.extCount b)
          rw [iha, ihb]
    exact hsub φ
  rw [hgoal] at hrep'
  obtain ⟨π', hπ'⟩ := hrep'.toEFDeriv (hyps := []) (D := D) (goal := φ) hDlen hDval
  refine ⟨π', Nat.le_trans hπ' ?_⟩
  have hsz : π.size = π.extCount + π.steps.length := rfl
  omega

/-- The padded reflection formula of `P` at `(n, m)` lifted to width `rfnPadLen P n m`, so that
its formula size is at most `rfnPadLen P n m + 1` and `encodeFormula` faithfully encodes it. -/
def rfnPadded (P : CircuitProofSystem) (n m : Nat) : FregeFormula (rfnPadLen P n m) :=
  liftFormula (fsize (rfnFormula P n m)) (rfnFormula P n m)

/-- **The reflection-axiom proof system `rfnAxiomSystem P`.** At size parameters `(N, M)` with
`uncantor M = (n, m)` and `N = rfnPadLen P n m`, it accepts the empty proof precisely on the
bit-code of `rfnPadded P n m` (and accepts nothing otherwise). -/
def rfnAxiomSystem (P : CircuitProofSystem) : CircuitProofSystem where
  proofLen := fun _ _ => 0
  verifier := fun N M =>
    let p := uncantor M
    { gateCount := 0
      gates := fun _ => .falsum
      gates_valid := fun _ h => absurd h (Nat.not_lt_zero _)
      out := if N = rfnPadLen P p.1 p.2 then eqBitsForm (codeLen N + 0)
          (encodeFormula (rfnPadded P p.1 p.2))
        else .falsum }

/-- `rfnAxiomSystem P` is unconditionally a polynomial-size circuit proof system (its verifier
circuits have quadratic size `O(N²)`). -/
theorem rfnAxiomSystem_poly (P : CircuitProofSystem) : PolyCircuitSystem (rfnAxiomSystem P) := by
  refine ⟨PolyB.const 0, ?_⟩
  have hCL : PolyB (fun N _ => codeLen N) := by
    unfold codeLen rowWidth
    exact PolyB.mul (PolyB.add PolyB.fst (PolyB.const 1))
      (PolyB.add (PolyB.add (PolyB.const 3) PolyB.fst)
        (PolyB.mul (PolyB.const 2) (PolyB.add PolyB.fst (PolyB.const 1))))
  refine PolyB.mono (fun N M => ?_) (PolyB.add (PolyB.mul (PolyB.const 21) hCL) (PolyB.const 3))
  show 0 + fsize (if N = rfnPadLen P (uncantor M).1 (uncantor M).2 then
      eqBitsForm (codeLen N + 0) (encodeFormula (rfnPadded P (uncantor M).1 (uncantor M).2))
    else .falsum) + 0 ≤ 21 * codeLen N + 3
  by_cases h : N = rfnPadLen P (uncantor M).1 (uncantor M).2
  · rw [ifPos h]
    have hf := fsize_eqBitsForm (codeLen N + 0) (encodeFormula (rfnPadded P (uncantor M).1 (uncantor M).2))
    omega
  · rw [ifNeg h]
    show 0 + 1 + 0 ≤ 21 * codeLen N + 3
    omega

/-- If `P` is sound, then `rfnAxiomSystem P` is sound (every accepted code is a reflection
tautology of `P`). -/
theorem rfnAxiomSystem_sound {P : CircuitProofSystem} (hS : P.Sound) :
    (rfnAxiomSystem P).Sound := by
  intro N M c π hacc α
  dsimp only [CircuitProofSystem.accepts, GateCircuit.eval, GateCircuit.run, rfnAxiomSystem] at hacc
  by_cases hN : N = rfnPadLen P (uncantor M).1 (uncantor M).2
  · rw [ifPos hN] at hacc
    have hbits := (evalN_eqBitsForm _ _).mp hacc
    have hc : ∀ j, j < codeLen N →
        bitsVal c j = bitsVal (encodeFormula (rfnPadded P (uncantor M).1 (uncantor M).2)) j := by
      intro j hj
      have hj' := hbits j (by omega)
      show bitsVal c j = _
      rw [← hj']
      exact (ifPos hj).symm
    rw [codeEval_congr hc α]
    generalize hnm : uncantor M = p at hN
    cases hN
    have hsz : fsize (rfnPadded P p.1 p.2) ≤ rfnPadLen P p.1 p.2 + 1 := by
      unfold rfnPadded rfnPadLen
      rw [fsize_liftFormula]
      omega
    rw [codeEval_encodeFormula (rfnPadded P p.1 p.2) hsz α]
    have hlift : (rfnPadded P p.1 p.2).eval (fun v => bitsVal α v.val) =
        evalN (bitsVal α) (rfnFormula P p.1 p.2) :=
      evalN_lift (bitsVal α) (fsize (rfnFormula P p.1 p.2)) (rfnFormula P p.1 p.2)
    rw [hlift]
    exact (rfnFormula_tautology_iff_sound P).mpr hS p.1 p.2 (fun v => bitsVal α v.val)
  · rw [ifNeg hN] at hacc
    cases hacc

/-- If `EF` polynomially simulates `rfnAxiomSystem P`, then `EF` proves `rfnFormula P` in
polynomial size. -/
theorem efPSimulates_rfnAxiomSystem_implies_hasPolyRfn {P : CircuitProofSystem}
    (hP : PolyCircuitSystem P) (hSim : EFPSimulates (rfnAxiomSystem P)) : HasPolyRfn P := by
  obtain ⟨g, hg, hEF⟩ := hSim
  let f : Nat → Nat → Nat := fun n m => 3 * g (rfnPadLen P n m) (cantor n m) + 10
  have hf : PolyB f :=
    PolyB.add (PolyB.mul (PolyB.const 3) (PolyB.comp2 hg (polyB_rfnPadLen hP) polyB_cantor))
      (PolyB.const 10)
  refine ⟨f, hf, fun n m => ?_⟩
  have hacc : (rfnAxiomSystem P).accepts (rfnPadLen P n m) (cantor n m)
      (encodeFormula (rfnPadded P n m)) [] = true := by
    dsimp only [CircuitProofSystem.accepts, GateCircuit.eval, GateCircuit.run, rfnAxiomSystem]
    rw [uncantor_cantor, ifPos rfl]
    refine (evalN_eqBitsForm _ _).mpr (fun j hj => ?_)
    exact ifPos (by omega)
  have hsz : fsize (rfnPadded P n m) ≤ rfnPadLen P n m + 1 := by
    unfold rfnPadded rfnPadLen
    rw [fsize_liftFormula]
    omega
  obtain ⟨π, hπ⟩ := hEF (rfnPadLen P n m) (cantor n m) (rfnPadded P n m) hsz [] hacc
  obtain ⟨π', hπ'⟩ := efDeriv_unlift π
  have hπ1 : π.extCount + π.steps.length ≤ g (rfnPadLen P n m) (cantor n m) := hπ
  have hπ2 : π'.size ≤ 3 * (π.extCount + π.steps.length) + 10 := hπ'
  refine ⟨π', ?_⟩
  dsimp only [f]
  omega

/-- Extended Frege is `p`-optimal among all sound polynomial-size circuit proof systems. -/
def EFIsPOptimal : Prop :=
  ∀ P : CircuitProofSystem, PolyCircuitSystem P → P.Sound → EFPSimulates P

/-- Extended Frege has polynomial-size proofs of the propositional reflection principle
`rfnFormula P` for every sound polynomial-size circuit proof system `P`. -/
def EFProvesAllSoundRfn : Prop :=
  ∀ P : CircuitProofSystem, PolyCircuitSystem P → P.Sound → HasPolyRfn P

/-- **Theorem 4 (Krajíček–Pudlák 1989 Optimality Criterion): `EF` is `p`-optimal iff `EF`
proves all sound reflection principles in polynomial size.** This unconditional equivalence
requires no extra verifiability assumption: the forward direction evaluates `EF`'s simulation
on the reflection-axiom system `rfnAxiomSystem P`, and the backward direction applies Theorem 2. -/
theorem ef_p_optimal_iff_ef_proves_all_sound_rfn :
    EFIsPOptimal ↔ EFProvesAllSoundRfn :=
  ⟨fun hOpt P hP hS =>
      efPSimulates_rfnAxiomSystem_implies_hasPolyRfn hP
        (hOpt (rfnAxiomSystem P) (rfnAxiomSystem_poly P) (rfnAxiomSystem_sound hS)),
    fun hRfn P hP hS =>
      ef_proves_rfn_implies_ef_p_simulates hP (hRfn P hP hS)⟩

/-- **Reflection-principle separation template.** If `EF` does not have polynomial-size proofs
of `rfnFormula P` for a polynomial-size circuit proof system `P`, then:
1. `EF` admits no `EF`-verifiable polynomial-size circuit translator from `P`; and
2. if `P` is sound, then `EF` fails to polynomially simulate `rfnAxiomSystem P` and hence `EF`
   is not `p`-optimal. -/
theorem rfn_separation_implies_no_p_simulation {P : CircuitProofSystem} (hP : PolyCircuitSystem P)
    (hNoRfn : ¬ HasPolyRfn P) :
    ¬ Nonempty (EFVerifiableTrans P) ∧ (P.Sound → ¬ EFPSimulates (rfnAxiomSystem P) ∧ ¬ EFIsPOptimal) :=
  ⟨fun ⟨T⟩ => hNoRfn (ef_p_simulates_implies_ef_proves_rfn hP T),
    fun hS =>
      ⟨fun hSim => hNoRfn (efPSimulates_rfnAxiomSystem_implies_hasPolyRfn hP hSim),
       fun hOpt => hNoRfn (ef_p_optimal_iff_ef_proves_all_sound_rfn.mp hOpt P hP hS)⟩⟩

/-- A circuit proof system is polynomially bounded if every propositional tautology of size
`≤ n + 1` has a proof whose proof-size parameter `m` is bounded by a fixed polynomial in `n`. -/
def PolyBoundedCircuitSystem (P : CircuitProofSystem) : Prop :=
  ∃ c k : Nat, ∀ (n : Nat) (φ : FregeFormula n), fsize φ ≤ n + 1 →
    (∀ α : Assignment n, φ.eval α = true) →
    ∃ (m : Nat) (π : List Bool), m ≤ c * (n + 2) ^ k ∧ P.accepts n m (encodeFormula φ) π = true

/-- Extended Frege is polynomially bounded on all propositional tautologies. -/
def EFPolyBounded : Prop :=
  ∃ c k : Nat, ∀ (n : Nat) (φ : FregeFormula n), fsize φ ≤ n + 1 →
    (∀ α : Assignment n, φ.eval α = true) →
    ∃ π : EFDeriv [] φ, π.size ≤ c * (n + 2) ^ k

/-- **Universal reflection implies circuit-system `CoNP_Q4` for `EF`.** If `EF` proves every
sound reflection principle in polynomial size (equivalently, `EF` is `p`-optimal), then `EF`
is polynomially bounded whenever ANY sound polynomial-size circuit proof system is. -/
theorem ef_proves_all_rfn_implies_poly_bounded_if_any (hAll : EFProvesAllSoundRfn) :
    (∃ P : CircuitProofSystem, PolyCircuitSystem P ∧ P.Sound ∧ PolyBoundedCircuitSystem P) →
      EFPolyBounded := by
  rintro ⟨P, hP, hS, cP, kP, hPB⟩
  obtain ⟨f, ⟨cf, kf, hf⟩, hSim⟩ := ef_proves_rfn_implies_ef_p_simulates hP (hAll P hP hS)
  refine ⟨cf * (cP + 1) ^ kf, (kP + 1) * kf, fun n φ hsz hTaut => ?_⟩
  obtain ⟨m, π₀, hm, hacc⟩ := hPB n φ hsz hTaut
  obtain ⟨π, hπ⟩ := hSim n m φ hsz π₀ hacc
  refine ⟨π, Nat.le_trans hπ (Nat.le_trans (hf n m) ?_)⟩
  have hN : 1 ≤ n + 2 := by omega
  have h1 : (n + 2) ^ kP ≤ (n + 2) ^ (kP + 1) := PolyB.pow_mono hN (Nat.le_succ kP)
  have h2 : n + 2 ≤ (n + 2) ^ (kP + 1) := by
    have hp := PolyB.pow_mono hN (Nat.succ_le_succ (Nat.zero_le kP))
    rw [Nat.pow_one] at hp
    exact hp
  have hsum : n + m + 2 ≤ (cP + 1) * (n + 2) ^ (kP + 1) := by
    have hm' := Nat.le_trans hm (Nat.mul_le_mul_left cP h1)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hp := Nat.pow_le_pow_left hsum kf
  rw [Nat.mul_pow, ← Nat.pow_mul] at hp
  have hmul := Nat.mul_le_mul_left cf hp
  rw [← Nat.mul_assoc] at hmul
  exact hmul

/-! ## Section 5: Bounded-Arithmetic (`PV₁` and `S¹₂`) Reflection and Simulation -/

/-- A `PV₁` presentation of a propositional proof system: a polynomial-time proof verifier
`verif(x, y)` (formula code `x`, proof code `y`; the proof is accepted iff the value is `1`) and
a polynomial-time satisfaction relation `sat(x, z)` (formula code `x`, assignment code `z`; the
assignment satisfies the formula iff the value is `1`), both as pure Cobham `PV₁` functions. -/
structure PV1Presentation where
  -- Proof verifier `verif(x, y)`: `1` iff `y` codes an accepted proof of the formula coded by `x`.
  verif : PV1Func false 2
  -- Satisfaction relation `sat(x, z)`: `1` iff assignment `z` satisfies the formula coded by `x`.
  sat : PV1Func false 2

/-- Standard-model reading of the verifier: `y` is an accepted proof of the formula coded by `x`. -/
def PV1Presentation.Accepts (R : PV1Presentation) (x y : Nat) : Prop :=
  evalPV1Pure R.verif (vec2 x y) = 1

/-- Standard-model reading of satisfaction: assignment `z` satisfies the formula coded by `x`. -/
def PV1Presentation.Satisfies (R : PV1Presentation) (x z : Nat) : Prop :=
  evalPV1Pure R.sat (vec2 x z) = 1

/-- Evaluating a binary application term `f(a, b)` evaluates `f` on the values of `a` and `b`. -/
theorem evalTermPure_app_vec2 {ctx : Nat} (ρ : Fin ctx → Nat) (f : PV1Func false 2)
    (a b : PV1Term false ctx) :
    evalTermPure ρ (.app f (vec2 a b)) =
      evalPV1Pure f (vec2 (evalTermPure ρ a) (evalTermPure ρ b)) := by
  have harg : (fun j => evalTerm defaultOracleFamily ρ (vec2 a b j)) =
      vec2 (evalTermPure ρ a) (evalTermPure ρ b) := by
    funext j
    simp only [vec2]
    split <;> rfl
  change evalPV1 defaultOracleFamily f (fun j => evalTerm defaultOracleFamily ρ (vec2 a b j)) = _
  rw [harg]
  rfl

/-- The quantifier-free `PV₁` atom `verif(a, b) = 1` ("`b` is an accepted proof of `a`"). -/
def PV1Presentation.acceptsQF (R : PV1Presentation) {ctx : Nat} (a b : PV1Term false ctx) :
    PV1QFFormula false ctx :=
  .eq (.app R.verif (vec2 a b)) oneTerm

/-- The quantifier-free `PV₁` atom `sat(a, c) = 1` ("assignment `c` satisfies formula `a`"). -/
def PV1Presentation.satisfiesQF (R : PV1Presentation) {ctx : Nat} (a c : PV1Term false ctx) :
    PV1QFFormula false ctx :=
  .eq (.app R.sat (vec2 a c)) oneTerm

/-- The bounded-arithmetic atom `verif(a, b) = 1` as a `BussForm` (the image of `acceptsQF`). -/
def PV1Presentation.acceptsForm (R : PV1Presentation) {ctx : Nat} (a b : PV1Term false ctx) :
    BussForm ctx :=
  .eq (.app R.verif (vec2 a b)) oneTerm

/-- The bounded-arithmetic atom `sat(a, c) = 1` as a `BussForm` (the image of `satisfiesQF`). -/
def PV1Presentation.satisfiesForm (R : PV1Presentation) {ctx : Nat} (a c : PV1Term false ctx) :
    BussForm ctx :=
  .eq (.app R.sat (vec2 a c)) oneTerm

/-- The atom `verif(a, b) = 1` holds in the standard model iff the verifier accepts the values. -/
theorem PV1Presentation.sat_acceptsForm (R : PV1Presentation) {ctx : Nat} (ρ : Fin ctx → Nat)
    (a b : PV1Term false ctx) :
    Sat ρ (R.acceptsForm a b) ↔ R.Accepts (evalTermPure ρ a) (evalTermPure ρ b) := by
  change evalTermPure ρ (.app R.verif (vec2 a b)) = 1 ↔ _
  rw [evalTermPure_app_vec2]
  exact Iff.rfl

/-- The atom `sat(a, c) = 1` holds in the standard model iff the values are in the relation. -/
theorem PV1Presentation.sat_satisfiesForm (R : PV1Presentation) {ctx : Nat} (ρ : Fin ctx → Nat)
    (a c : PV1Term false ctx) :
    Sat ρ (R.satisfiesForm a c) ↔ R.Satisfies (evalTermPure ρ a) (evalTermPure ρ c) := by
  change evalTermPure ρ (.app R.sat (vec2 a c)) = 1 ↔ _
  rw [evalTermPure_app_vec2]
  exact Iff.rfl

/-- If every sharply bounded formula of an antecedent `Γ` holds under `ρ`, then some number is a
Buss witness for the whole antecedent. -/
private theorem exists_witnessAll_of_sat {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ Γ : List (BussForm ctx), (∀ γ ∈ Γ, IsSigma0b γ = true) → (∀ γ ∈ Γ, Sat ρ γ) →
      ∃ w : Nat, witnessAll ρ w Γ = true
  | [], _, _ => ⟨0, rfl⟩
  | γ :: Γ, h0, hsat => by
      obtain ⟨w, hw⟩ := exists_witnessAll_of_sat ρ Γ
        (fun δ hδ => h0 δ (List.mem_cons_of_mem _ hδ))
        (fun δ hδ => hsat δ (List.mem_cons_of_mem _ hδ))
      have hγ0 : IsSigma0b γ = true := h0 γ List.mem_cons_self
      have hγ := witnessBool_sigma0bWitnessFunc γ hγ0 ρ
        ((evalSigma0b_iff_sat ρ hγ0).mpr (hsat γ List.mem_cons_self))
      refine ⟨pairNat (evalPV1Pure (sigma0bWitnessFunc γ) ρ) w, ?_⟩
      simp only [witnessAll, fstNat_pairNat, sndNat_pairNat, hγ, hw, Bool.and_self]

/-- If some number is a Buss witness for a `Σ₁ᵇ` succedent `Δ` under `ρ`, then some formula of
`Δ` holds under `ρ`. -/
private theorem exists_sat_of_witnessAny {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ (Δ : List (BussForm ctx)) (w : Nat), AllSigma1b Δ → witnessAny ρ w Δ = true →
      ∃ δ ∈ Δ, Sat ρ δ
  | [], _, _, h => by cases h
  | δ :: Δ, w, h1, h => by
      simp only [witnessAny, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨δ, List.mem_cons_self, witnessBool_implies_sat ρ _ (h1 δ List.mem_cons_self) h⟩
      · obtain ⟨δ', hδ', hs⟩ := exists_sat_of_witnessAny ρ Δ (sndNat w)
          (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) h
        exact ⟨δ', List.mem_cons_of_mem _ hδ', hs⟩

/-- **Standard-model soundness of `S¹₂` for `Σ₀ᵇ ⊢ Σ₁ᵇ` sequents.** If `S¹₂` proves a sequent
whose antecedent formulas are sharply bounded and whose succedent formulas are `Σ₁ᵇ`, then under
every assignment satisfying the whole antecedent some succedent formula is true. Obtained from
Buss's witnessing theorem: a true sharply bounded antecedent has a witness, and a witnessed
`Σ₁ᵇ` formula is true. -/
theorem s12_sigma0b_sigma1b_sound {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : S12Proof Γ Δ)
    (hΓ : ∀ γ ∈ Γ, IsSigma0b γ = true) (hΔ : AllSigma1b Δ) (ρ : Fin ctx → Nat)
    (hsat : ∀ γ ∈ Γ, Sat ρ γ) : ∃ δ ∈ Δ, Sat ρ δ := by
  obtain ⟨f, hf⟩ := s12_sigma1b_witnessing_pv1 π
  obtain ⟨w, hw⟩ := exists_witnessAll_of_sat ρ Γ hΓ hsat
  exact exists_sat_of_witnessAny ρ Δ _ hΔ (hf ρ w hw)

/-- `S¹₂` proves the reflection principle of the presentation `R`: there is an `S¹₂` derivation of
the open sequent `verif(x, y) = 1 ⊢ sat(x, z) = 1` ("every assignment satisfies every provable
formula"). De Bruijn convention over the 3-variable context: variable `0` is the formula code
`x`, variable `1` is the proof `y`, and variable `2` is the assignment `z`. -/
def S12ProvesRfn (R : PV1Presentation) : Prop :=
  S12Proof (ctx := 3) [R.acceptsForm (.var 0) (.var 1)] [R.satisfiesForm (.var 0) (.var 2)]

/-- **Soundness of `S¹₂`-provable reflection.** If `S¹₂` proves the reflection principle of `R`,
then `R` is sound in the standard model: every formula with an accepted proof is satisfied by
every assignment. -/
theorem s12ProvesRfn_sound {R : PV1Presentation} (h : S12ProvesRfn R) (x y z : Nat)
    (hacc : R.Accepts x y) : R.Satisfies x z := by
  obtain ⟨δ, hδ, hs⟩ := s12_sigma0b_sigma1b_sound h
    (fun γ hγ => by obtain rfl := List.mem_singleton.mp hγ; rfl)
    (fun δ hδ => by obtain rfl := List.mem_singleton.mp hδ; rfl)
    (vec3 x y z)
    (fun γ hγ => by
      obtain rfl := List.mem_singleton.mp hγ
      exact (R.sat_acceptsForm (vec3 x y z) (.var 0) (.var 1)).mpr hacc)
  obtain rfl := List.mem_singleton.mp hδ
  exact (R.sat_satisfiesForm (vec3 x y z) (.var 0) (.var 2)).mp hs

/-- `PV₁` proves the reflection principle of the presentation `R`: there is a quantifier-free
`PV₁` + `PIND` derivation of the open sequent `verif(x, y) = 1 ⊢ sat(x, z) = 1`, with the same
de Bruijn convention as `S12ProvesRfn` (variable `0` is `x`, variable `1` is `y`, variable `2`
is `z`) and the trivial search target `⊥`. -/
def PV1ProvesRfn (R : PV1Presentation) : Prop :=
  PV1SeqProof false (ctx := 3) [R.acceptsQF (.var 0) (.var 1)] [R.satisfiesQF (.var 0) (.var 2)]
    .bot

/-- A `PV₁` proof of the reflection principle is in particular an `S¹₂` proof of it. -/
theorem pv1ProvesRfn_implies_s12ProvesRfn {R : PV1Presentation} (h : PV1ProvesRfn R) :
    S12ProvesRfn R :=
  pv1_qf_embeds_into_s12 h

/-- **Soundness of `PV₁`-provable reflection.** If `PV₁` proves the reflection principle of `R`,
then every formula with an accepted proof is satisfied by every assignment. Proved directly from
standard-model soundness of `PV₁` + `PIND`, without Buss witnessing. -/
theorem pv1ProvesRfn_sound {R : PV1Presentation} (h : PV1ProvesRfn R) (x y z : Nat)
    (hacc : R.Accepts x y) : R.Satisfies x z := by
  have hΓ : ∀ γ ∈ [R.acceptsQF (ctx := 3) (.var 0) (.var 1)],
      evalQF defaultOracleFamily (vec3 x y z) γ = true := by
    intro γ hγ
    obtain rfl := List.mem_singleton.mp hγ
    exact decide_eq_true ((R.sat_acceptsForm (vec3 x y z) (.var 0) (.var 1)).mpr hacc)
  have hres := pv1_qf_pind_sound h defaultOracleFamily (vec3 x y z) hΓ
  have heq : evalTermPure (vec3 x y z) (.app R.sat (vec2 (.var 0) (.var 2))) = 1 :=
    of_decide_eq_true hres
  exact (R.sat_satisfiesForm (vec3 x y z) (.var 0) (.var 2)).mp heq

/-- The matrix of the simulation statement "`P`-proofs translate into `Q`-proofs":
`verif_P(x, y) = 1 → verif_Q(x, w) = 1`. It lives in context `2 + 1`: variable `0` is the bound
witness `w` (the new `Q`-proof), variable `1` is the formula code `x`, and variable `2` is the
given `P`-proof `y`. -/
def simulationForm (P Q : PV1Presentation) : BussForm (2 + 1) :=
  .impl (P.acceptsForm (.var 1) (.var 2)) (Q.acceptsForm (.var 1) (.var 0))

/-- The simulation matrix is a `Σ₁ᵇ` formula (it is even quantifier-free). -/
theorem isSigma1b_simulationForm (P Q : PV1Presentation) :
    IsSigma1b (simulationForm P Q) = true := rfl

/-- Standard-model reading of the simulation matrix: under `w`, `x`, `y` it says that if `y` is
an accepted `P`-proof of `x` then `w` is an accepted `Q`-proof of `x`. -/
theorem sat_simulationForm (P Q : PV1Presentation) (ρ : Fin 2 → Nat) (w : Nat) :
    Sat (consEnv w ρ) (simulationForm P Q) ↔ (P.Accepts (ρ 0) (ρ 1) → Q.Accepts (ρ 0) w) :=
  imp_congr (P.sat_acceptsForm (consEnv w ρ) (.var 1) (.var 2))
    (Q.sat_acceptsForm (consEnv w ρ) (.var 1) (.var 0))

/-- `S¹₂` proves that `Q` simulates `P` with proof-size bound `t`: there is an `S¹₂` derivation
of the bounded existential sentence `∃ w ≤ t(x, y), (verif_P(x, y) = 1 → verif_Q(x, w) = 1)`
over the 2-variable context in which variable `0` is the formula code `x` and variable `1` is
the `P`-proof `y`. -/
def S12ProvesSimulation (P Q : PV1Presentation) (t : PV1Term false 2) : Prop :=
  S12Proof [] [.exB t (simulationForm P Q)]

/-- **`S¹₂`-provable simulation yields a polynomial-time p-simulation.** If `S¹₂` proves that `Q`
simulates `P` with bound `t`, then Buss's witnessing theorem extracts a `PV₁` term `f(x, y)`,
i.e. a polynomial-time translation, bounded by `t`, that maps every accepted `P`-proof `y` of
`x` to an accepted `Q`-proof `f(x, y)` of the same `x`. -/
theorem s12_provable_simulation_extracts_pv1_translator {P Q : PV1Presentation}
    {t : PV1Term false 2} (h : S12ProvesSimulation P Q t) :
    ∃ f : PV1Term false 2, ∀ x y : Nat,
      evalTermPure (vec2 x y) f ≤ evalTermPure (vec2 x y) t ∧
      (P.Accepts x y → Q.Accepts x (evalTermPure (vec2 x y) f)) := by
  obtain ⟨f, hf⟩ := s12_witnessing_extracts_pv1 (isSigma1b_simulationForm P Q) h
  exact ⟨f, fun x y => ⟨(hf (vec2 x y)).1,
    (sat_simulationForm P Q (vec2 x y) _).mp (hf (vec2 x y)).2⟩⟩

/-- **Reflection transfers down an `S¹₂`-provable simulation.** If `S¹₂` proves that `Q`
simulates `P`, the two presentations share the same satisfaction relation, and `Q` is sound
(every `Q`-provable formula is satisfied by every assignment), then `P` is sound as well. -/
theorem s12_simulation_transfers_reflection {P Q : PV1Presentation} {t : PV1Term false 2}
    (h : S12ProvesSimulation P Q t) (hQ : ∀ x y z : Nat, Q.Accepts x y → Q.Satisfies x z)
    (hsat : P.sat = Q.sat) : ∀ x y z : Nat, P.Accepts x y → P.Satisfies x z := by
  obtain ⟨f, hf⟩ := s12_provable_simulation_extracts_pv1_translator h
  intro x y z hacc
  have hQs : Q.Satisfies x z := hQ x _ z ((hf x y).2 hacc)
  unfold PV1Presentation.Satisfies at hQs ⊢
  rw [hsat]
  exact hQs

/-! ## Section 6: Bounded-Arithmetic, Canonical-Pair, and Optimal-Proof-System Synthesis -/

/-- A semantic bridge between a circuit proof system `P` and a `PV₁` presentation `R`: codes of
formulas, proofs, and assignments translate into natural numbers so that circuit acceptance
implies `R.Accepts` and `R.Satisfies` implies `codeEval`. -/
structure CircuitPV1Bridge (P : CircuitProofSystem) (R : PV1Presentation) where
  -- Encoding of a formula bit-code at size parameter `n` as a natural number.
  encCode : Nat → List Bool → Nat
  -- Encoding of a proof bit-string at size `(n, m)` as a natural number.
  encProof : Nat → Nat → List Bool → Nat
  -- Encoding of an assignment bit-string at size `n` as a natural number.
  encAssign : Nat → List Bool → Nat
  -- Every accepted circuit proof is accepted by the `PV₁` verifier.
  accepts_compat : ∀ n m c π,
    P.accepts n m c π = true → R.Accepts (encCode n c) (encProof n m π)
  -- Satisfaction in the `PV₁` presentation implies `codeEval = true`.
  satisfies_compat : ∀ n c α,
    R.Satisfies (encCode n c) (encAssign n α) → codeEval n c α = true

/-- `PV₁`-provable reflection for `R` implies soundness of every bridged circuit proof system `P`
(choice-free, proved directly from `pv1ProvesRfn_sound`). -/
theorem pv1ProvesRfn_implies_circuit_sound {P : CircuitProofSystem} {R : PV1Presentation}
    (B : CircuitPV1Bridge P R) (hRfn : PV1ProvesRfn R) : P.Sound :=
  fun n m c π hacc α =>
    B.satisfies_compat n c α
      (pv1ProvesRfn_sound hRfn (B.encCode n c) (B.encProof n m π) (B.encAssign n α)
        (B.accepts_compat n m c π hacc))

/-- `S¹₂`-provable reflection for `R` implies soundness of every bridged circuit proof system `P`
and tautology status of every reflection formula `rfnFormula P n m`. -/
theorem s12ProvesRfn_implies_circuit_sound {P : CircuitProofSystem} {R : PV1Presentation}
    (B : CircuitPV1Bridge P R) (hRfn : S12ProvesRfn R) :
    P.Sound ∧ ∀ (n m : Nat) (a : Assignment (rfnW P n m)), (rfnFormula P n m).eval a = true := by
  have hS : P.Sound := fun n m c π hacc α =>
    B.satisfies_compat n c α
      (s12ProvesRfn_sound hRfn (B.encCode n c) (B.encProof n m π) (B.encAssign n α)
        (B.accepts_compat n m c π hacc))
  exact ⟨hS, (rfnFormula_tautology_iff_sound P).mpr hS⟩

/-- **Theorem 5a (`s12_pv1_rfn_to_ef_simulation_bridge`):** Unified bounded-arithmetic to
propositional-reflection bridge. For any circuit proof system `P` bridged to a `PV₁`
presentation `R`:
1. `PV₁`-provable reflection implies `S¹₂`-provable reflection and soundness of `P`;
2. `S¹₂`-provable reflection implies soundness of `P` and hence `EF` polynomially simulates `P`
   whenever `EF` proves all sound reflection principles (`EFProvesAllSoundRfn`);
3. any `S¹₂`-provable simulation `S12ProvesSimulation R Q t` into a sound presentation `Q` with
   the same satisfaction relation extracts a polynomial-time `PV₁` proof translator and transfers
   soundness to `P`. -/
theorem s12_pv1_rfn_to_ef_simulation_bridge {P : CircuitProofSystem} {R : PV1Presentation}
    (B : CircuitPV1Bridge P R) :
    (PV1ProvesRfn R → S12ProvesRfn R ∧ P.Sound) ∧
    (S12ProvesRfn R → PolyCircuitSystem P → EFProvesAllSoundRfn → EFPSimulates P) ∧
    (∀ (Q : PV1Presentation) (t : PV1Term false 2),
      S12ProvesSimulation R Q t →
      (∀ x y z : Nat, Q.Accepts x y → Q.Satisfies x z) →
      R.sat = Q.sat →
      P.Sound ∧
      ∃ f : PV1Term false 2, ∀ x y : Nat,
        evalTermPure (vec2 x y) f ≤ evalTermPure (vec2 x y) t ∧
        (R.Accepts x y → Q.Accepts x (evalTermPure (vec2 x y) f))) := by
  refine ⟨fun h => ⟨pv1ProvesRfn_implies_s12ProvesRfn h, pv1ProvesRfn_implies_circuit_sound B h⟩,
    fun hS12 hP hAll =>
      ef_proves_rfn_implies_ef_p_simulates hP
        (hAll P hP (s12ProvesRfn_implies_circuit_sound B hS12).1),
    fun Q t hSim hQ hsat => ?_⟩
  have hRs : ∀ x y z : Nat, R.Accepts x y → R.Satisfies x z :=
    s12_simulation_transfers_reflection hSim hQ hsat
  have hPs : P.Sound := fun n m c π hacc α =>
    B.satisfies_compat n c α
      (hRs (B.encCode n c) (B.encProof n m π) (B.encAssign n α) (B.accepts_compat n m c π hacc))
  exact ⟨hPs, s12_provable_simulation_extracts_pv1_translator hSim⟩

/-- Polynomial-size non-uniform `MultiCircuit` reduction from disjoint `NP`-pair `D₁` to `D₂`. -/
def PolyReducesDisjointPair
    (D₁ D₂ : BoundedDepthFregeAndInterpolation.DisjointNPVerifierPair) : Prop :=
  ∃ c k : Nat, ∀ n : Nat,
    ∃ (m : Nat) (enc : MultiCircuit n m),
      enc.WellFormed ∧
      m ≤ c * (n + 1) ^ k ∧
      enc.size ≤ c * (n + 1) ^ k ∧
      (∀ z : Assignment n,
        (∃ wA : Assignment (D₁.witnessLenA n),
          (D₁.verifierA n).eval (concatAssign wA z) = true) →
        ∃ wA' : Assignment (D₂.witnessLenA m),
          (D₂.verifierA m).eval (concatAssign wA' (enc.evalAssign z)) = true) ∧
      (∀ z : Assignment n,
        (∃ wB : Assignment (D₁.witnessLenB n),
          (D₁.verifierB n).eval (concatAssign wB z) = true) →
        ∃ wB' : Assignment (D₂.witnessLenB m),
          (D₂.verifierB m).eval (concatAssign wB' (enc.evalAssign z)) = true)

/-- Polynomial-bound composition helper for canonical-pair reductions. -/
private theorem poly_bound_comp_one {c k d e n m : Nat} (hm : m ≤ d * (n + 1) ^ e) :
    c * (m + 1) ^ k ≤ (c * (d + 1) ^ k + 1) * (n + 1) ^ (e * k) := by
  have h1 : 1 ≤ (n + 1) ^ e := Nat.one_le_pow e (n + 1) (Nat.succ_pos n)
  have hsum : m + 1 ≤ (d + 1) * (n + 1) ^ e := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hp := Nat.pow_le_pow_left hsum k
  rw [Nat.mul_pow, ← Nat.pow_mul] at hp
  have hmul := Nat.mul_le_mul_left c hp
  rw [← Nat.mul_assoc] at hmul
  exact Nat.le_trans hmul (Nat.mul_le_mul_right _ (Nat.le_succ _))

/-- **Theorem 5b (`ef_rfn_disjoint_pair_reduces_to_ef_canon_pair`):** For any disjoint `NP`-pair
`D` (in particular, the reflection pair of a sound proof system), if Extended Frege refutes the
disjointness tautologies `(D.splitCNF n).toCNF` in polynomial size, then `D` reduces via a
polynomial-size `MultiCircuit` to Extended Frege's concrete canonical disjoint `NP`-pair
`concreteEFTFNPCanonPair botCircuitTFNP`. -/
theorem ef_rfn_disjoint_pair_reduces_to_ef_canon_pair
    (D : BoundedDepthFregeAndInterpolation.DisjointNPVerifierPair)
    (hRef : ∃ c k : Nat, ∀ n : Nat,
      ∃ π : EFTFNPProof botCircuitTFNP (D.splitCNF n).toCNF, π.size ≤ c * (n + 1) ^ k) :
    PolyReducesDisjointPair D (EFTFNPCanonicalPair.concreteEFTFNPCanonPair botCircuitTFNP) := by
  obtain ⟨c, k, hπ⟩ := hRef
  let hCan := EFTFNPCanonicalPair.efConcreteCanonPair_isCanonical
  refine ⟨hCan.cEnc * (c + 1) ^ hCan.kEnc + 1, k * hCan.kEnc, fun n => ?_⟩
  obtain ⟨π, hπSz⟩ := hπ n
  obtain ⟨m, enc, hWF, hm, hEncSz, hA, hB⟩ := hCan.poly_split_reduce (D.splitCNF n) π
  refine ⟨m, enc, hWF, Nat.le_trans hm (poly_bound_comp_one hπSz),
    Nat.le_trans hEncSz (poly_bound_comp_one hπSz), fun z hz => ?_, fun z hz => ?_⟩
  · exact hA z ((BoundedDepthFregeAndInterpolation.circuitPairToSplitCNF_evalA_iff
      (D.verifierA n) (D.verifierB n) (D.wfA n) z).mpr hz)
  · exact hB z ((BoundedDepthFregeAndInterpolation.circuitPairToSplitCNF_evalB_iff
      (D.verifierA n) (D.verifierB n) (D.wfB n) z).mpr hz)

/-- **Theorem 5c (`optimal_proof_systems_rfn_bridge`):** Side-by-side unification of the
propositional reflection optimality criterion with the Cook–Reckhow / Krajíček–Pudlák
optimality framework in `PNP.OptimalProofSystems`:
1. In the circuit proof-system setting, `EFIsPOptimal ↔ EFProvesAllSoundRfn`, and either
   implies `EF` is polynomially bounded whenever any sound polynomial-size system is;
2. In the `BinaryMachine` Cook–Reckhow setting, any `p`-optimal verifier `U` is optimal and
   constructively witnesses `OptimalProofSystems.CoNP_Q4_Model`. -/
theorem optimal_proof_systems_rfn_bridge :
    (EFIsPOptimal ↔ EFProvesAllSoundRfn) ∧
    (EFProvesAllSoundRfn →
      (∃ P : CircuitProofSystem, PolyCircuitSystem P ∧ P.Sound ∧ PolyBoundedCircuitSystem P) →
      EFPolyBounded) ∧
    (∀ U : OptimalProofSystems.CookReckhowVerifier,
      OptimalProofSystems.IsPOptimalProofSystem U →
      OptimalProofSystems.IsOptimalProofSystem U ∧ OptimalProofSystems.CoNP_Q4_Model) :=
  ⟨ef_p_optimal_iff_ef_proves_all_sound_rfn,
    ef_proves_all_rfn_implies_poly_bounded_if_any,
    fun U hU =>
      ⟨OptimalProofSystems.isPOptimal_imp_isOptimal hU,
       OptimalProofSystems.pOptimal_proofSystem_implies_coNP_Q4 U hU⟩⟩

/-- **Grand Synthesis (`ef_reflection_grand_synthesis`):** Packages the complete Cook (1975) /
Krajíček–Pudlák (1989) propositional reflection theorem suite across `EFReflectionPrincipleCore`,
`ExtendedFregeTFNPWitnessing`, `EFTFNPCanonicalPair`, `OptimalProofSystems`,
`PV1BoundedArithmetic`, and `BussS12Witnessing`:
1. Soundness characterization: `rfnFormula P n m` is a tautology for all `n, m` iff `P.Sound`.
2. `EF` self-reflection: `efCodeSystem` is sound and `EF` proves `rfnFormula efCodeSystem n m`
   in explicit cubic size `15000000 * (n + m + 2) ^ 3`.
3. Per-system reflection-simulation duality: `HasPolyRfn P → EFPSimulates P` and
   `Nonempty (EFVerifiableTrans P) → HasPolyRfn P` for every `PolyCircuitSystem P`.
4. Unconditional optimality equivalence: `EFIsPOptimal ↔ EFProvesAllSoundRfn`, with
   circuit-system `CoNP_Q4` and `OptimalProofSystems.CoNP_Q4_Model`.
5. Canonical disjoint `NP`-pair and feasible-interpolation link: any `DisjointNPVerifierPair`
   whose disjointness tautologies have polynomial-size `EF` refutations reduces via a
   polynomial-size `MultiCircuit` to `concreteEFTFNPCanonPair botCircuitTFNP`, and pure `EF`
   admits polynomial feasible interpolation iff `concreteEFTFNPCanonPair botCircuitTFNP` is
   polynomially separable.
6. Bounded-arithmetic (`PV₁` / `S¹₂`) reflection soundness and `S¹₂` simulation extraction via
   Buss's `Σ₁ᵇ` witnessing theorem. -/
theorem ef_reflection_grand_synthesis :
    (∀ P : CircuitProofSystem,
      (∀ (n m : Nat) (a : Assignment (rfnW P n m)), (rfnFormula P n m).eval a = true) ↔
        P.Sound) ∧
    (efCodeSystem.Sound ∧
      ∀ n m : Nat, EFProvesRfn efCodeSystem n m (15000000 * (n + m + 2) ^ 3)) ∧
    (∀ P : CircuitProofSystem, PolyCircuitSystem P →
      (HasPolyRfn P → EFPSimulates P) ∧ (Nonempty (EFVerifiableTrans P) → HasPolyRfn P)) ∧
    (EFIsPOptimal ↔ EFProvesAllSoundRfn) ∧
    (∀ D : BoundedDepthFregeAndInterpolation.DisjointNPVerifierPair,
      (∃ c k : Nat, ∀ n : Nat,
        ∃ π : EFTFNPProof botCircuitTFNP (D.splitCNF n).toCNF, π.size ≤ c * (n + 1) ^ k) →
      PolyReducesDisjointPair D (EFTFNPCanonicalPair.concreteEFTFNPCanonPair botCircuitTFNP)) ∧
    (BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation
        (efTFNPSystem botCircuitTFNP) ↔
      PolySeparableDisjointPair (EFTFNPCanonicalPair.concreteEFTFNPCanonPair botCircuitTFNP)) ∧
    (∀ U : OptimalProofSystems.CookReckhowVerifier,
      OptimalProofSystems.IsPOptimalProofSystem U → OptimalProofSystems.CoNP_Q4_Model) ∧
    (∀ (R : PV1Presentation),
      (PV1ProvesRfn R → S12ProvesRfn R) ∧
      (S12ProvesRfn R → ∀ x y z : Nat, R.Accepts x y → R.Satisfies x z)) :=
  ⟨rfnFormula_tautology_iff_sound,
    ⟨efCodeSystem_sound, ef_proves_own_reflection_cubic⟩,
    fun _ hP => ef_p_simulates_iff_ef_proves_rfn hP,
    ef_p_optimal_iff_ef_proves_all_sound_rfn,
    ef_rfn_disjoint_pair_reduces_to_ef_canon_pair,
    EFTFNPCanonicalPair.ef_tfnp_feasible_interpolation_iff_concrete_canon_pair_separable
      botCircuitTFNP,
    OptimalProofSystems.pOptimal_proofSystem_implies_coNP_Q4,
    fun _ => ⟨pv1ProvesRfn_implies_s12ProvesRfn, s12ProvesRfn_sound⟩⟩

end PNP.EFReflectionPrinciple
