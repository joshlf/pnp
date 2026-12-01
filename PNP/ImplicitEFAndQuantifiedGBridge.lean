/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ImplicitResExponentialSpeedup
import PNP.QuantifiedFregeGCore

/-!
# Implicit Extended Resolution, Exponential Unfolding, the Implicit Tower, and a `Π₁` QBF Bridge

This module continues the formalization of Jan Krajíček, *Implicit proofs*, *The Journal of
Symbolic Logic* 69(2):387–397 (2004), `doi:10.2178/jsl/1082418532`, in the layered model of
`PNP.ImplicitProofSystemsCore` and `PNP.ImplicitResExponentialSpeedup`.

## Main Results

1. **Implicit resolution over an extension header (`iERSystem Q`).** An `[ER, Q]`-proof of `τ` is a
   polynomial-size header circuit `H` over the variables of `τ` together with an implicit
   `[DAGRes, Q]`-proof of `τ` extended by the Tseitin clauses of `H` (`extCNF`). It is sound for
   every sound `Q` (`erImplicit_sound`) and `p`-simulates `[DAGRes, Q]` (`iER_p_simulates_iRes`).
   We use `iEFSystem := iERSystem efSystem` as our stand-in for Krajíček's `iEF = [EF, EF]`; it
   differs from Krajíček's system in that the lines of the generated proof are clauses over the
   original and header variables rather than Frege formulas. We prove `EF ≤_p iEF`
   (`ef_p_simulates_in_iEF`, Extended Frege measured by symbol size),
   `[TreeRes, EF] ≤_p [DAGRes, EF] ≤_p iEF`, and the unconditional separation `DAGRes <_p iEF`.
2. **Exponential unfolding (`implicitProof_unfold`).** Every implicit proof unfolds into a valid
   explicit layered derivation with `(L + 1) * 2 ^ k` lines. For the pigeonhole CNFs, the
   decision-tree implicit proofs have polynomial size but unfold into
   `(N + 1) * 2 ^ N` lines, `N = (n + 1) * n` (`php_implicit_exponential_unfolding`).
3. **Certified generators (`localReflection_implies_implicit_simulation`).** If `Q` certifies the
   local correctness of circuit-presented `P`-derivations with polynomial overhead, then `[P, Q]`
   simulates every such presentation.
4. **The implicit tower (`implicitTower`).** `T₀ = ER` and `T_{j+1} = [DAGRes, T_j]`. Each level
   `p`-simulates the previous one (`implicitTower_step`), every level has polynomial-size
   refutations of `phpCNF n` (`implicitTower_php_poly`), and every level is strictly above DAG
   resolution (`implicitTower_strictly_above_dagRes`). The analogous tower over Extended Frege
   (symbol size) is `implicitTowerEF`.
5. **`Π₁` quantified-propositional bridge (`qbfRefutes`).** For a CNF `τ` over `n` variables, the
   closed quantified Boolean formula `∀x₀ … ∀x_{n-1}. ¬τ` (a `QForm` of
   `PNP.QuantifiedFregeGCore`) is true iff `τ` is unsatisfiable (`qbfRefutes_true_iff`); every
   implicit proof certifies it (`qbf_true_of_implicit`); and the leaf layer of the decision-tree
   implicit proof enumerates exactly the `2 ^ n` branches of its `∀`-expansion (`dt_leaf_line`).

## Scope

Krajíček proves that `iEF` corresponds to the bounded arithmetic theory `V¹₂`, and hence that
`iEF` `p`-simulates the full quantified propositional calculus `G`. That correspondence goes
through bounded arithmetic and is **not** formalized here: the quantified-propositional bridge
above covers only the `Π₁` fragment (universal closures of negated CNFs), and our `iEF` stand-in
is defined through extended resolution.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.ImplicitProofs

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.BussFregePHP
open PNP.ExtendedResAndPR

/-! ## Section 1: Implicit Resolution over an Extension Header (`[ER, Q]`) -/

/-- The CNF `τ` extended by the Tseitin clauses of a header circuit `H` whose inputs are the
`n` variables of `τ`; the header gates become the variables `n, n + 1, …`. -/
def extCNF {n : Nat} (τ : CNF n) (H : List Gate) : CNF (n + H.length) :=
  ExtendedResAndPR.liftCNF H.length τ ++ tseitinCNF (n + H.length) n H

/-- A satisfying assignment of `τ` extends (by evaluating the header) to one of `extCNF τ H`. -/
theorem extCNF_sat {n : Nat} (τ : CNF n) (H : List Gate) (a : Assignment n)
    (ha : τ.eval a = true) :
    (extCNF τ H).eval (toAssign (n + H.length) (evalGates (List.ofFn a) H)) = true := by
  rw [extCNF, cnf_eval_append, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [liftCNF_eval]
    have hfn : (fun v => toAssign (n + H.length) (evalGates (List.ofFn a) H) (Fin.castAdd H.length v))
        = a := by
      funext v
      simp only [toAssign, Fin.val_castAdd]
      rw [evalGates_getD_lt _ _ (by simp), getD_ofFn a v.val v.isLt]
    rw [hfn]; exact ha
  · have := tseitinCNF_eval (N := n + H.length) (List.ofFn a) H
    rw [List.length_ofFn] at this
    exact this

/-- **Implicit `[ER, Q]`-proof:** an extension header and an implicit `[DAGRes, Q]`-proof of the
extended CNF. -/
structure ERImplicitProof (Q : CNFProofSystem) {n : Nat} (τ : CNF n) where
  header : List Gate
  body : ImplicitProof resFormat Q .dag (extCNF τ header)

/-- Size of an `[ER, Q]`-proof: header gates plus the size of the implicit body. -/
def ERImplicitProof.size {Q : CNFProofSystem} {n : Nat} {τ : CNF n} (π : ERImplicitProof Q τ) :
    Nat :=
  π.header.length + π.body.size

/-- **Soundness of `[ER, Q]`** for every sound `Q`. -/
theorem erImplicit_sound {Q : CNFProofSystem} {n : Nat} {τ : CNF n} (π : ERImplicitProof Q τ) :
    τ.Unsatisfiable := by
  intro a
  cases ha : τ.eval a with
  | false => rfl
  | true =>
      exfalso
      have h := implicitProof_sound π.body (toAssign (n + π.header.length)
        (evalGates (List.ofFn a) π.header))
      rw [extCNF_sat τ π.header a ha] at h
      cases h

/-- The implicit extended resolution system `[ER, Q]`. -/
def iERSystem (Q : CNFProofSystem) : CNFProofSystem where
  Proof := ERImplicitProof Q
  size := ERImplicitProof.size
  sound := erImplicit_sound

/-- Our stand-in for Krajíček's implicit Extended Frege: `[ER, EF]`. -/
def iEFSystem : CNFProofSystem := iERSystem efSystem

/-- Lifting by zero extension variables is the identity. -/
theorem liftCNF_zero {n : Nat} (τ : CNF n) : ExtendedResAndPR.liftCNF 0 τ = τ := by
  unfold ExtendedResAndPR.liftCNF ExtendedResAndPR.liftClause
  conv => rhs; rw [← List.map_id τ]
  apply List.map_congr_left
  intro c _
  conv => rhs; rw [← List.map_id c]
  rfl

/-- With the empty header, the extended CNF is `τ` itself. -/
theorem extCNF_nil {n : Nat} (τ : CNF n) : extCNF τ [] = τ := by
  simp only [extCNF, tseitinCNF, List.append_nil]
  exact liftCNF_zero τ

/-- Transporting an implicit proof along an equality of CNFs preserves its size. -/
theorem ImplicitProof.size_cast {P : LocalFormat} {Q : CNFProofSystem} {shape : Shape} {m : Nat}
    {τ τ' : CNF m} (h : τ = τ') (ρ : ImplicitProof P Q shape τ) : (h ▸ ρ).size = ρ.size := by
  subst h; rfl

/-- **`[ER, Q]` `p`-simulates `[DAGRes, Q]`** (empty header). -/
theorem iER_p_simulates_iRes (Q : CNFProofSystem) : PSimulates (iERSystem Q) (iResSystem Q) := by
  refine ⟨1, 1, fun {n τ} ρ => ?_⟩
  change ImplicitProof resFormat Q .dag τ at ρ
  refine ⟨⟨[], (extCNF_nil τ).symm ▸ ρ⟩, ?_⟩
  change 0 + ((extCNF_nil τ).symm ▸ ρ : ImplicitProof resFormat Q .dag (extCNF τ [])).size ≤
    1 * (ImplicitProof.size ρ + cnfSize τ + n + 2) ^ 1
  rw [ImplicitProof.size_cast, Nat.pow_one, Nat.one_mul]
  omega

/-- **`EF ≤_p iEF`** (Extended Frege measured by symbol size). -/
theorem ef_p_simulates_in_iEF : PSimulates iEFSystem efSymbolSystem :=
  pSimulates_trans (iER_p_simulates_iRes efSystem) iRes_ef_p_simulates_ef

/-- **`[TreeRes, EF] ≤_p [DAGRes, EF] ≤_p iEF`.** -/
theorem iTreeRes_le_iRes_le_iEF :
    PSimulates (iResSystem efSystem) (iTreeResSystem efSystem) ∧
      PSimulates iEFSystem (iResSystem efSystem) :=
  ⟨iRes_ef_p_simulates_iTreeRes_ef, iER_p_simulates_iRes efSystem⟩

/-- `iEF` has polynomial-size refutations of the pigeonhole CNFs. -/
theorem iEF_php_poly : ∃ C K : Nat, ∀ n : Nat,
    ∃ π : iEFSystem.Proof (phpCNF n), iEFSystem.size π ≤ C * (n + 2) ^ K :=
  php_poly_transfer iRes_ef_php_poly (iER_p_simulates_iRes efSystem)

/-- **Unconditional separation `DAGRes <_p iEF`.** -/
theorem dagRes_strictly_p_dominated_by_iEF :
    PSimulates iEFSystem dagResSystem ∧ ¬ PSimulates dagResSystem iEFSystem :=
  ⟨pSimulates_trans (iER_p_simulates_iRes efSystem) iRes_ef_p_simulates_dagRes,
    not_dagRes_p_simulates_of_php_poly iEF_php_poly⟩

/-! ## Section 2: Exponential Unfolding -/

/-- **Exponential unfolding (`implicitProof_unfold`):** the generators of every implicit proof
unfold into a valid explicit layered derivation (every line passes its local check), whose lines
are indexed by `Fin (L + 1) × (Fin k → Bool)`, a set of `(L + 1) * 2 ^ k` positions. -/
theorem implicitProof_unfold {P : LocalFormat} {Q : CNFProofSystem} {shape : Shape} {n : Nat}
    {τ : CNF n} (π : ImplicitProof P Q shape τ) :
    (unfoldGens π.gens).Valid P τ ∧
      Fintype.card (Fin (π.L + 1) × (Fin π.k → Bool)) = (π.L + 1) * 2 ^ π.k := by
  refine ⟨π.unfold_valid, ?_⟩
  simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **Polynomial-size implicit proofs of `PHP` with exponentially long unfoldings:** for every
`n`, `phpCNF n` (over `N = (n + 1) * n` variables) has a tree-shaped `[Res, ER]`-refutation with
`k = L = N`, hence unfolding into `(N + 1) * 2 ^ N` locally correct lines, whose size is bounded by
a fixed polynomial in `n`. -/
theorem php_implicit_exponential_unfolding : ∃ C K : Nat, ∀ n : Nat,
    ∃ ρ : ImplicitProof resFormat erSystem .tree (phpCNF n),
      ρ.k = (n + 1) * n ∧ ρ.L = (n + 1) * n ∧
      Fintype.card (Fin (ρ.L + 1) × (Fin ρ.k → Bool)) = ((n + 1) * n + 1) * 2 ^ ((n + 1) * n) ∧
      ρ.size ≤ 2 * ((n + 1) * n) + 1 +
        ((n + 1) * n + 1) * (4 * ((n + 1) * n) + (C * (n + 2) ^ K + 5 * (4 * (n + 2) ^ 3) + 1)) := by
  obtain ⟨C, K, hER⟩ := er_php_poly
  refine ⟨C, K, fun n => ?_⟩
  obtain ⟨π, hπ⟩ := hER n
  obtain ⟨ρ, hk, hL, hsz⟩ := iTreeRes_of_er π
  refine ⟨ρ, hk, hL, ?_, ?_⟩
  · rw [(implicitProof_unfold ρ).2, hk, hL]
  · refine Nat.le_trans hsz ?_
    have hc := cnfSize_phpCNF_le n
    have hπ' : π.size ≤ C * (n + 2) ^ K := hπ
    have : 4 * ((n + 1) * n) + (π.size + 5 * cnfSize (phpCNF n) + 1) ≤
        4 * ((n + 1) * n) + (C * (n + 2) ^ K + 5 * (4 * (n + 2) ^ 3) + 1) := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _

/-! ## Section 3: Certified Generators -/

/-- **Local reflection of `P` in `Q`** (for a proof system `S` whose proofs are presented by
generators): every `S`-refutation of `τ` is presented by generator circuits of polynomial total
size, and `Q` refutes every layer certificate of such a presentation with polynomial overhead. -/
def LocalReflection (P : LocalFormat) (Q : CNFProofSystem) (shape : Shape) (S : CNFProofSystem) :
    Prop :=
  ∃ c d : Nat, ∀ {n : Nat} {τ : CNF n} (π : S.Proof τ),
    ∃ (k L : Nat) (gens : Fin (L + 1) → Gen k (P.width τ)), ShapeOK shape k L gens ∧
      k + L + 1 + ((List.finRange (L + 1)).map fun t => (gens t).size).sum ≤
        c * (S.size π + cnfSize τ + n + 2) ^ d ∧
      ∀ t : Fin (L + 1), ∃ x : Q.Proof (layerCert P τ k L gens t),
        Q.size x ≤ c * (S.size π + cnfSize τ + n + 2) ^ d

/-- **Local reflection implies implicit simulation:** if `Q` certifies the local correctness of
the circuit presentations of `S`-proofs, then `[P, Q]` `p`-simulates `S`. -/
theorem localReflection_implies_implicit_simulation {P : LocalFormat} {Q : CNFProofSystem}
    {shape : Shape} {S : CNFProofSystem} (h : LocalReflection P Q shape S) :
    PSimulates (implicitSystem P Q shape) S := by
  obtain ⟨c, d, h⟩ := h
  refine ⟨c + c * c, 2 * d, fun {n τ} π => ?_⟩
  obtain ⟨k, L, gens, hshape, hgen, hcert⟩ := h π
  obtain ⟨certs, hcerts⟩ := fin_choice hcert
  refine ⟨⟨k, L, gens, hshape, certs⟩, ?_⟩
  change k + L + 1 + ((List.finRange (L + 1)).map fun t => (gens t).size + Q.size (certs t)).sum ≤
    (c + c * c) * (S.size π + cnfSize τ + n + 2) ^ (2 * d)
  set X := S.size π + cnfSize τ + n + 2 with hX
  set B := c * X ^ d with hB
  rw [List.sum_map_add]
  have hs := sum_map_le_length_mul (fun t => Q.size (certs t)) B (List.finRange (L + 1))
    (fun t _ => hcerts t)
  simp only [List.length_finRange] at hs
  have hL : L + 1 ≤ B := by omega
  have hX1 : 1 ≤ X := by omega
  have hBX : (L + 1) * B ≤ B * B := Nat.mul_le_mul_right B hL
  have hd : X ^ d ≤ X ^ (2 * d) := Nat.pow_le_pow_right hX1 (by omega)
  have hBB : B * B = c * c * X ^ (2 * d) := by
    rw [hB, show 2 * d = d + d by omega, Nat.pow_add]; ring
  have hB2 : B ≤ c * X ^ (2 * d) := Nat.mul_le_mul_left c hd
  have hfin : (c + c * c) * X ^ (2 * d) = c * X ^ (2 * d) + c * c * X ^ (2 * d) := by ring
  omega

/-! ## Section 4: The Implicit Tower -/

/-- `p`-simulation is reflexive. -/
theorem pSimulates_refl (S : CNFProofSystem) : PSimulates S S :=
  ⟨1, 1, fun {_ _} π => ⟨π, by rw [Nat.pow_one, Nat.one_mul]; omega⟩⟩

/-- The implicit tower over a base system: `T₀ = Q₀`, `T_{j+1} = [DAGRes, T_j]`. -/
def implicitTower (Q₀ : CNFProofSystem) : Nat → CNFProofSystem
  | 0 => Q₀
  | j + 1 => iResSystem (implicitTower Q₀ j)

/-- Each level of the implicit tower over `ER` `p`-simulates the previous one. -/
theorem implicitTower_step : ∀ j : Nat,
    PSimulates (implicitTower erSystem (j + 1)) (implicitTower erSystem j)
  | 0 => iRes_p_simulates_er
  | j + 1 => implicit_mono_cert resFormat .dag (implicitTower_step j)

/-- The implicit tower over `ER` is monotone. -/
theorem implicitTower_mono {i j : Nat} (hij : i ≤ j) :
    PSimulates (implicitTower erSystem j) (implicitTower erSystem i) := by
  induction j with
  | zero =>
      have : i = 0 := by omega
      subst this; exact pSimulates_refl _
  | succ j ih =>
      by_cases h : i = j + 1
      · subst h; exact pSimulates_refl _
      · exact pSimulates_trans (implicitTower_step j) (ih (by omega))

/-- Every level of the implicit tower over `ER` has polynomial-size refutations of `phpCNF n`. -/
theorem implicitTower_php_poly (j : Nat) : ∃ C K : Nat, ∀ n : Nat,
    ∃ π : (implicitTower erSystem j).Proof (phpCNF n),
      (implicitTower erSystem j).size π ≤ C * (n + 2) ^ K :=
  php_poly_transfer er_php_poly (implicitTower_mono (Nat.zero_le j))

/-- **Every level of the implicit tower is strictly above DAG resolution.** -/
theorem implicitTower_strictly_above_dagRes (j : Nat) :
    PSimulates (implicitTower erSystem j) dagResSystem ∧
      ¬ PSimulates dagResSystem (implicitTower erSystem j) :=
  ⟨pSimulates_trans (implicitTower_mono (Nat.zero_le j)) er_p_simulates_dagRes,
    not_dagRes_p_simulates_of_php_poly (implicitTower_php_poly j)⟩

/-- `[DAGRes, EF]` (symbol size certificates) `p`-simulates Extended Frege (symbol size). -/
theorem iRes_efSym_p_simulates_efSym :
    PSimulates (iResSystem efSymbolSystem) efSymbolSystem :=
  pSimulates_trans (implicit_mono_cert resFormat .dag ef_p_simulates_er)
    (pSimulates_trans iRes_p_simulates_er er_p_simulates_ef)

/-- The implicit tower over Extended Frege (symbol size). -/
def implicitTowerEF : Nat → CNFProofSystem := implicitTower efSymbolSystem

/-- Each level of the implicit tower over Extended Frege `p`-simulates the previous one. -/
theorem implicitTowerEF_step : ∀ j : Nat,
    PSimulates (implicitTowerEF (j + 1)) (implicitTowerEF j)
  | 0 => iRes_efSym_p_simulates_efSym
  | j + 1 => implicit_mono_cert resFormat .dag (implicitTowerEF_step j)

/-! ## Section 5: The `Π₁` Quantified-Propositional Bridge -/

open PNP.QuantifiedFregeG (QForm evalQ qEval qConj qDisj evalQ_qConj evalQ_qDisj)

/-- A literal as a quantified-propositional formula over the bound variable of de Bruijn index
`v` (the variable `x_v`). -/
def litQ {n : Nat} (l : Lit n) : QForm :=
  if l.sign then .bvar l.var.val else .neg (.bvar l.var.val)

/-- A CNF as a quantified-propositional formula over bound variables. -/
def cnfQ {n : Nat} (τ : CNF n) : QForm := qConj (τ.map fun c => qDisj (c.map litQ))

/-- `m` universal quantifiers. -/
def allQ : Nat → QForm → QForm
  | 0, φ => φ
  | m + 1, φ => .all (allQ m φ)

/-- The closed `Π₁` formula `∀x₀ … ∀x_{n-1}. ¬τ` expressing that `τ` is unsatisfiable. -/
def qbfRefutes {n : Nat} (τ : CNF n) : QForm := allQ n (.neg (cnfQ τ))

/-- Semantics of a literal formula. -/
theorem evalQ_litQ {n : Nat} (β : List Bool) (ρ : Nat → Bool) (l : Lit n) :
    evalQ β ρ (litQ l) = l.eval (fun v => β.getD v.val false) := by
  rcases l with ⟨v, s⟩
  cases s
  · simp only [litQ, Bool.false_eq_true, ↓reduceIte, evalQ, Lit.eval]
    cases β.getD v.val false <;> rfl
  · simp only [litQ, ↓reduceIte, evalQ, Lit.eval]
    cases β.getD v.val false <;> rfl

/-- Semantics of a CNF formula under the bound-variable stack `β`. -/
theorem evalQ_cnfQ {n : Nat} (β : List Bool) (ρ : Nat → Bool) (τ : CNF n) :
    evalQ β ρ (cnfQ τ) = τ.eval (fun v => β.getD v.val false) := by
  rw [cnfQ, evalQ_qConj, List.all_map, CNF.eval]
  congr 1
  funext c
  simp only [Function.comp, evalQ_qDisj, List.any_map, Clause.eval]
  congr 1
  funext l
  exact evalQ_litQ β ρ l

/-- Semantics of `m` universal quantifiers. -/
theorem evalQ_allQ (ρ : Nat → Bool) (φ : QForm) :
    ∀ (m : Nat) (β : List Bool), evalQ β ρ (allQ m φ) = true ↔
      ∀ bs : List Bool, bs.length = m → evalQ (bs ++ β) ρ φ = true
  | 0, β => by
      simp only [allQ]
      constructor
      · intro h bs hbs
        rw [List.length_eq_zero_iff.mp hbs, List.nil_append]; exact h
      · intro h; simpa using h [] rfl
  | m + 1, β => by
      simp only [allQ, evalQ, Bool.and_eq_true, evalQ_allQ ρ φ m]
      constructor
      · rintro ⟨h0, h1⟩ bs hbs
        have hne : bs ≠ [] := by rintro rfl; simp at hbs
        rw [← List.dropLast_append_getLast hne]
        have hl : bs.dropLast.length = m := by simp [hbs]
        cases bs.getLast hne
        · simpa using h0 _ hl
        · simpa using h1 _ hl
      · intro h
        exact ⟨fun bs hbs => by simpa using h (bs ++ [false]) (by simp [hbs]),
          fun bs hbs => by simpa using h (bs ++ [true]) (by simp [hbs])⟩

/-- **The `Π₁` formula `∀x̄. ¬τ` is true iff `τ` is unsatisfiable.** -/
theorem qbfRefutes_true_iff {n : Nat} (τ : CNF n) (ρ : Nat → Bool) :
    qEval ρ (qbfRefutes τ) = true ↔ τ.Unsatisfiable := by
  unfold qEval qbfRefutes
  rw [evalQ_allQ]
  constructor
  · intro h a
    have := h (List.ofFn a) (by simp)
    simp only [List.append_nil, evalQ, Bool.not_eq_true'] at this
    rw [evalQ_cnfQ] at this
    have e : (fun v : Fin n => (List.ofFn a).getD v.val false) = a :=
      funext fun v => getD_ofFn a v.val v.isLt
    rw [e] at this
    exact this
  · intro h bs _
    simp only [List.append_nil, evalQ, Bool.not_eq_true']
    rw [evalQ_cnfQ, h]

/-- **Every implicit proof certifies the `Π₁` formula `∀x̄. ¬τ`.** -/
theorem qbf_true_of_implicit {P : LocalFormat} {Q : CNFProofSystem} {shape : Shape} {n : Nat}
    {τ : CNF n} (π : ImplicitProof P Q shape τ) (ρ : Nat → Bool) :
    qEval ρ (qbfRefutes τ) = true :=
  (qbfRefutes_true_iff τ ρ).mpr (implicitProof_sound π)

/-- **The leaf layer of the decision tree is the `∀`-expansion:** the generated leaf line at
position `p` is the clause `¬(x̄ = p)`, which contains `x_v` iff `p v = false` and `¬x_v` iff
`p v = true`. -/
theorem dt_leaf_line (n : Nat) (p : Fin n → Bool) (v : Fin n) :
    (dtGens n ⟨n, Nat.lt_succ_self n⟩).lineVal p (posIdx v) = !p v ∧
      (dtGens n ⟨n, Nat.lt_succ_self n⟩).lineVal p (negIdx v) = p v := by
  have hv : v.val < n := v.isLt
  constructor
  · show (dtLine n n (posIdx v)).eval (evalGates (List.ofFn p) []) = !p v
    rw [dtLine_pos]
    simp only [hv, ↓reduceIte, evalGates, Wire.eval, getD_ofFn p v.val hv]
    cases p v <;> rfl
  · show (dtLine n n (negIdx v)).eval (evalGates (List.ofFn p) []) = p v
    rw [dtLine_neg]
    simp only [hv, ↓reduceIte, evalGates, Wire.eval, getD_ofFn p v.val hv]
    cases p v <;> rfl

/-- The leaf clause at position `p` is falsified by the assignment `p` itself, so the `2 ^ n`
leaves cover every branch of the `∀`-expansion of `∀x̄. ¬τ`. -/
theorem dt_leaf_clause_falsified (n : Nat) (p : Fin n → Bool) :
    clauseHolds p ((dtGens n ⟨n, Nat.lt_succ_self n⟩).lineVal p) = false := by
  cases h : clauseHolds p ((dtGens n ⟨n, Nat.lt_succ_self n⟩).lineVal p) with
  | false => rfl
  | true =>
      obtain ⟨v, hv | hv⟩ := (clauseHolds_iff p _).mp h
      · rw [(dt_leaf_line n p v).1] at hv
        rw [hv.2] at hv; cases hv.1
      · rw [(dt_leaf_line n p v).2] at hv
        rw [hv.2] at hv; cases hv.1

end PNP.ImplicitProofs
