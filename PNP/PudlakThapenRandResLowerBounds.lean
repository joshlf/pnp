/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RandomResolutionCore
import PNP.PudlakThapenRandResUpperBounds
import PNP.BSWWidthSizeAndExpanderRes
import PNP.AlekhnovichRazborovTseitinWidthLB
import PNP.BIKPPWBijectivePHPAC0FregeLB
import PNP.TreeCPCommunicationCore
import PNP.BussFregePHPPolyProof
import PNP.AC02FregeResXorSim

/-!
# Pudlák–Thapen Random Resolution Lower Bounds & Proof-Complexity Separations

This module develops an unconditional lower-bound framework for Pudlák–Thapen Random Resolution
(`RandResProof`) via finite Yao minimax double-counting and instantiates it on expander/grid
Tseitin formulas and the Pigeonhole Principle `phpCNF n`, establishing strict separations
`DAGRes ⊊_p RandRes ⊊_p {Res(⊕), AC⁰[2]-Frege, Frege}`.

## Main Results

1. **Yao's Minimax Principle & Adversary Width–Size Engine (`Section 1`):**
   - `randRes_yao_minimax`: finite double-counting on `Fin π.numOutcomes × μ` extracts a single
     deterministic outcome `ω*` whose `DAGResProof (F ++ π.aux ω*)` preserves size `≤ S` and width
     `≤ w` while `π.aux ω*` falsifies at most `(errNum / errDen) * μ.length` assignments in `μ`.
   - `randRes_adversary_lb` & `randRes_width_size_tradeoff`: lifts any deterministic width lower
     bound against low-error bounded-width auxiliary CNFs `B` to both a `RandRes` width lower
     bound and a Ben-Sasson–Wigderson exponential `RandRes` size lower bound.
2. **Expander & 4D-Grid Tseitin Exponential `RandRes` Lower Bounds (`Section 2`):**
   - Uniform distribution `μ` over single-defect Tseitin affine cosets `tseitinSol G charge v`
     (`v ∈ Fin G.numV`, all of identical cardinality via path-flipping involutions).
   - Affine coset density (`tseitin_clause_falsify_density`): any clause of width `≤ wAux`
     falsified on `tseitinSol G charge v` falsifies at least a `2 ^ (-wAux)` fraction of it.
   - Giant-component dichotomy (`tseitin_narrow_clause_mu_le`): under `3 * errNum * 2 ^ wAux < errDen`
     and `wAux < E_exp`, every auxiliary clause in `π.aux ω*` has Tseitin measure `≤ |V| / 3`,
     forcing every `DAGResProof (tseitinCNF G charge ++ π.aux ω*)` to have width `≥ E_exp`
     (`randRes_tseitin_width_lb`) and size `≥ 2 ^ ((E_exp - max D wAux) ^ 2 / (8 * G.numE))`
     (`randRes_tseitin_exp_lb`).
   - Instantiated unconditionally on `explicitMGTGraph n` (`randRes_explicit_mgt_tseitin_exp_lb`,
     `2 ^ Ω(n)`) and `gridTseitinCNF m hm` (`randRes_grid4_tseitin_exp_lb`, `2 ^ Ω(√N)`).
3. **`PHP_n` Exponential `RandRes` Lower Bounds (`Section 3`):**
   - Uniform distribution over all `(n + 1)!` near-bijections `Equiv.Perm (Fin (n + 1))`,
     permutation coset density (`php_perm_coset_density`), matching restriction via
     `projectDAGResProof`, narrow bijection-valid clause classification
     (`php_narrow_clause_valid_on_bijections_iff`), and tautology elimination
     (`dagRes_elim_tautologies_and_lift`), reducing any `RandResProof (phpCNF n) S w errNum errDen`
     with `AuxWidthLe wAux`, `3 * wAux < 2 * n`, and `3 * errNum * n ^ wAux < errDen` to a
     deterministic `DAGResProof (bijectivePHPCNF n')` (`n' ≥ n - n / 3`) of size `≤ 2 * S`.
   - Deduces unconditional `Ω(n)` pigeon-width (`randRes_php_pigeonWidth_lb`) and exponential
     `2 ^ Ω(n ^ (1 / 125))` / superpolynomial `RandRes` size lower bounds (`randRes_php_exp_lb`).
4. **Strict Proof-Complexity Hierarchy (`Section 4`):**
   - `randRes_strictly_between_dagRes_and_strong_systems`: unites `DAGRes ⊊_p RandRes` on
     `wphpCNF (2 * n) n` with exponential separations of `RandRes` (at every fixed auxiliary width
     `wAux` with `3 * errNum * 2 ^ wAux < errDen` / `3 * errNum * n ^ wAux < errDen`) below
     linear-size `Res(⊕)` (`ParityExtendedResProof`), polynomial-size `AC⁰[2]`-Frege, and
     polynomial-size `Frege` (`buss_frege_php_poly_proof`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PudlakThapenRandResLowerBounds

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BSWWidthSizeAndExpanderRes
open PNP.AlekhnovichRazborovTseitinWidthLB
open PNP.WeakPigeonholeComposition
open PNP.WeakPigeonholeResArbitraryM
open PNP.RazborovPseudoWidthWPHP
open PNP.OntoAndBijectivePHPCore
open PNP.BIKPPWBijectivePHPAC0FregeLB
open PNP.AC0FregeTseitinCore (pigeonFuncClause pigeonFuncCNF)
open PNP.ParisWilkieAC0FregeIndependence (AC0FregeRefutation)
open PNP.TreeCPCommunicationCore (dagRes_to_ac0Frege_depth1)
open PNP.GraphOrderingPrincipleCore (explicitMGTGraph explicitMGTGraph_connected
  explicitMGTGraph_deg_le_22 explicitMGTGraph_vertexExpander extNbrs)
open PNP.BussFregePHP (FregeRefutation buss_frege_php_poly_proof)
open PNP.AC02FregeWRPBarrier (AC02BoundedProof gridTseitin_ac02_poly_refutation)
open PNP.RandomResolutionCore
open PNP.PudlakThapenRandResUpperBounds

/-! ## Section 1: Yao's Minimax Principle & Adversary Width–Size Engine -/

/-- Finite double-counting identity over two lists `xs` and `ys` and a Boolean relation `p`. -/
theorem list_double_count_filter {α β : Type} (xs : List α) (ys : List β) (p : α → β → Bool) :
    (xs.map fun x => (ys.filter fun y => p x y).length).sum =
      (ys.map fun y => (xs.filter fun x => p x y).length).sum := by
  induction xs with
  | nil =>
      simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
      induction ys with
      | nil => rfl
      | cons _ yt ih =>
          change 0 = 0 + (yt.map fun _ => 0).sum
          rw [Nat.zero_add]
          exact ih
  | cons x xt ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hstep : ∀ (zs : List β),
          (zs.filter fun y => p x y).length +
            (zs.map fun y => (xt.filter fun u => p u y).length).sum =
          (zs.map fun y => ((x :: xt).filter fun u => p u y).length).sum := by
        intro zs
        induction zs with
        | nil => rfl
        | cons z zt ihz =>
            rw [List.filter_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
            have hzx : ((x :: xt).filter fun u => p u z).length =
                (if p x z = true then 1 else 0) + (xt.filter fun u => p u z).length := by
              rw [List.filter_cons]
              cases p x z <;> simp [Nat.add_comm]
            rw [hzx]; cases hpxz : p x z <;> simp only [hpxz, Bool.false_eq_true, ↓reduceIte,
              List.length_cons] <;> omega
      exact hstep ys

/-- Averaging (pigeonhole) principle on a nonempty list: if `sum * d ≤ e * len * m`, then some
element satisfies `f x * d ≤ e * m`. -/
theorem exists_mem_le_of_sum_mul_le {α : Type} (xs : List α) (hne : xs ≠ []) (f : α → Nat)
    (d e m : Nat) (hsum : (xs.map f).sum * d ≤ e * xs.length * m) :
    ∃ x ∈ xs, f x * d ≤ e * m := by
  by_contra hno
  have hall : ∀ x ∈ xs, e * m < f x * d := by
    intro x hx
    exact Nat.lt_of_not_ge fun hle => hno ⟨x, hx, hle⟩
  have hlt_sum : ∀ (l : List α), l ≠ [] → (∀ x ∈ l, e * m < f x * d) →
      e * l.length * m < (l.map f).sum * d := by
    intro l
    induction l with
    | nil => intro hne'; exact False.elim (hne' rfl)
    | cons y yt ih =>
        intro _ hgt
        have hy := hgt y List.mem_cons_self
        cases yt with
        | nil =>
            simp only [List.length_singleton, List.map_singleton, List.sum_singleton, Nat.mul_one]
            exact hy
        | cons z zt =>
            have iht := ih (List.cons_ne_nil z zt) fun u hu => hgt u (List.mem_cons_of_mem _ hu)
            simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add,
              Nat.mul_one] at iht ⊢
            omega
  have hlt := hlt_sum xs hne hall
  omega

/-- **Yao's Minimax Principle for Random Resolution (`randRes_yao_minimax`):**
For any `π : RandResProof F S w errNum errDen` and any list of assignments `μ : List (Assignment n)`,
there exists a single fixed outcome `ω* : Fin π.numOutcomes` such that `π.proof ω*` has size `≤ S`
and width `≤ w`, while `π.aux ω*` falsifies at most `(errNum / errDen) * μ.length` entries of `μ`. -/
theorem randRes_yao_minimax {n S w errNum errDen : Nat} {F : CNF n}
    (π : RandResProof F S w errNum errDen) (μ : List (Assignment n)) :
    ∃ ωStar : Fin π.numOutcomes,
      (π.proof ωStar).size ≤ S ∧
      (π.proof ωStar).width ≤ w ∧
      (μ.filter fun a => !CNF.eval (π.aux ωStar) a).length * errDen ≤ errNum * μ.length := by
  let Ω := List.finRange π.numOutcomes
  have hΩ_ne : Ω ≠ [] := by
    intro hnil
    have hlen : Ω.length = π.numOutcomes := List.length_finRange
    rw [hnil, List.length_nil] at hlen
    have hpos := π.numOutcomes_pos
    omega
  have hdc := list_double_count_filter Ω μ (fun ω a => !CNF.eval (π.aux ω) a)
  have hsum_le : (μ.map fun a => (Ω.filter fun ω => !CNF.eval (π.aux ω) a).length).sum * errDen ≤
      errNum * Ω.length * μ.length := by
    have hgen : ∀ (as : List (Assignment n)),
        (as.map fun a => (Ω.filter fun ω => !CNF.eval (π.aux ω) a).length).sum * errDen ≤
          errNum * Ω.length * as.length := by
      intro as
      induction as with
      | nil => simp
      | cons a ast ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.mul_add,
            Nat.mul_one]
          have ha : (Ω.filter fun ω => !CNF.eval (π.aux ω) a).length * errDen ≤ errNum * Ω.length := by
            simpa [Ω] using π.err_bound a
          have h := Nat.add_le_add ha ih
          omega
    exact hgen μ
  rw [← hdc] at hsum_le
  obtain ⟨ωStar, _, hω⟩ :=
    exists_mem_le_of_sum_mul_le Ω hΩ_ne
      (fun ω => (μ.filter fun a => !CNF.eval (π.aux ω) a).length) errDen errNum μ.length hsum_le
  exact ⟨ωStar, π.size_le ωStar, π.width_le ωStar, hω⟩

/-- **Abstract Adversary Width Lower Bound (`randRes_adversary_lb`):**
If every single auxiliary CNF `B` of width `≤ wAux` falsifying at most `(errNum / errDen)` of `μ`
forces every `DAGResProof (F ++ B)` to have width `≥ wLB`, then every `RandResProof` of `F` with
`AuxWidthLe wAux` has width `≥ wLB`. -/
theorem randRes_adversary_lb {n S w wAux wLB errNum errDen : Nat} {F : CNF n}
    (μ : List (Assignment n))
    (hadv : ∀ B : CNF n, cnfWidth B ≤ wAux →
      (μ.filter fun a => !CNF.eval B a).length * errDen ≤ errNum * μ.length →
      ∀ δ : DAGResProof (F ++ B), wLB ≤ δ.width)
    (π : RandResProof F S w errNum errDen) (hwAux : π.AuxWidthLe wAux) :
    wLB ≤ w := by
  obtain ⟨ωStar, _, hwStar, herrStar⟩ := randRes_yao_minimax π μ
  exact Nat.le_trans (hadv (π.aux ωStar) (hwAux ωStar) herrStar (π.proof ωStar)) hwStar

/-- **Random-Resolution Width–Size Tradeoff (`randRes_width_size_tradeoff`):**
Under the same adversary hypothesis as `randRes_adversary_lb`, applying `bsw_dag_width_to_size`
to the fixed Yao outcome `ω*` yields both `wLB ≤ w` and the exponential size bound
`2 ^ ((wLB - max (cnfWidth F) wAux) ^ 2 / (8 * n)) ≤ S`. -/
theorem randRes_width_size_tradeoff {n S w wAux wLB errNum errDen : Nat} {F : CNF n}
    (μ : List (Assignment n))
    (hadv : ∀ B : CNF n, cnfWidth B ≤ wAux →
      (μ.filter fun a => !CNF.eval B a).length * errDen ≤ errNum * μ.length →
      ∀ δ : DAGResProof (F ++ B), wLB ≤ δ.width)
    (π : RandResProof F S w errNum errDen) (hwAux : π.AuxWidthLe wAux) :
    wLB ≤ w ∧ 2 ^ ((wLB - max (cnfWidth F) wAux) ^ 2 / (8 * n)) ≤ S := by
  obtain ⟨ωStar, hszStar, hwStar, herrStar⟩ := randRes_yao_minimax π μ
  have hmin : ∀ δ : DAGResProof (F ++ π.aux ωStar), wLB ≤ δ.width :=
    hadv (π.aux ωStar) (hwAux ωStar) herrStar
  have hbsw := bsw_dag_width_to_size hmin (π.proof ωStar)
  have hcw : cnfWidth (F ++ π.aux ωStar) ≤ max (cnfWidth F) wAux :=
    Nat.le_trans (cnfWidth_append_le F (π.aux ωStar))
      (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (hwAux ωStar) (Nat.le_max_right _ _)⟩)
  have hsub : wLB - max (cnfWidth F) wAux ≤ wLB - cnfWidth (F ++ π.aux ωStar) :=
    Nat.sub_le_sub_left hcw wLB
  have hsq : (wLB - max (cnfWidth F) wAux) ^ 2 ≤ (wLB - cnfWidth (F ++ π.aux ωStar)) ^ 2 :=
    Nat.pow_le_pow_left hsub 2
  have hdiv : (wLB - max (cnfWidth F) wAux) ^ 2 / (8 * n) ≤
      (wLB - cnfWidth (F ++ π.aux ωStar)) ^ 2 / (8 * n) :=
    Nat.div_le_div_right hsq
  have hpow : 2 ^ ((wLB - max (cnfWidth F) wAux) ^ 2 / (8 * n)) ≤
      2 ^ ((wLB - cnfWidth (F ++ π.aux ωStar)) ^ 2 / (8 * n)) :=
    Nat.pow_le_pow_right (by decide) hdiv
  exact ⟨Nat.le_trans (hmin (π.proof ωStar)) hwStar, Nat.le_trans hpow (Nat.le_trans hbsw hszStar)⟩

/-! ## Section 2: Expander & 4D-Grid Tseitin Exponential `RandRes` Lower Bounds -/

/-- Pointwise XOR of two Boolean assignments over `n` variables. -/
def assignXor {n : Nat} (a b : Assignment n) : Assignment n :=
  fun e => xor (a e) (b e)

/-- `xorList` is linear over `assignXor`. -/
private theorem xorList_assignXor {n : Nat} (a b : Assignment n) :
    ∀ (es : List (Fin n)), xorList (assignXor a b) es = xor (xorList a es) (xorList b es)
  | [] => rfl
  | e :: es => by
      dsimp only [xorList, assignXor]
      rw [xorList_assignXor a b es]
      cases a e <;> cases b e <;> cases xorList a es <;> cases xorList b es <;> rfl

/-- `parityAt` is linear over `assignXor`. -/
private theorem parityAt_assignXor (G : TseitinGraph) (v : Fin G.numV)
    (a b : Assignment G.numE) :
    parityAt G v (assignXor a b) = xor (parityAt G v a) (parityAt G v b) :=
  xorList_assignXor a b (incEdges G v)

/-- Single-defect Tseitin affine coset at vertex `v₀`: all assignments satisfying every vertex
parity constraint except possibly `v₀`. -/
noncomputable def tseitinSol (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (v₀ : Fin G.numV) : Finset (Assignment G.numE) := by
  classical
  exact Finset.univ.filter fun a => ∀ u : Fin G.numV, u ≠ v₀ → parityAt G u a = charge u

private theorem mem_tseitinSol_iff (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (v₀ : Fin G.numV) (a : Assignment G.numE) :
    a ∈ tseitinSol G charge v₀ ↔ ∀ u : Fin G.numV, u ≠ v₀ → parityAt G u a = charge u := by
  classical
  simp [tseitinSol]

/-- Walk in `G` avoiding a forbidden edge list `banned`. -/
inductive WalkAvoid (G : TseitinGraph) (banned : List (Fin G.numE)) :
    Fin G.numV → Fin G.numV → Prop
  | nil (u : Fin G.numV) : WalkAvoid G banned u u
  | step {u m v : Fin G.numV} (e : Fin G.numE) :
      e ∉ banned → (G.endpoints e = (u, m) ∨ G.endpoints e = (m, u)) →
      WalkAvoid G banned m v → WalkAvoid G banned u v

private theorem walkAvoid_trans {G : TseitinGraph} {banned : List (Fin G.numE)}
    {u m v : Fin G.numV} (h1 : WalkAvoid G banned u m) (h2 : WalkAvoid G banned m v) :
    WalkAvoid G banned u v := by
  induction h1 with
  | nil _ => exact h2
  | step e hnb he _ ih => exact .step e hnb he (ih h2)

private theorem walkAvoid_symm {G : TseitinGraph} {banned : List (Fin G.numE)}
    {u v : Fin G.numV} (h : WalkAvoid G banned u v) : WalkAvoid G banned v u := by
  induction h with
  | nil u => exact .nil u
  | step e hnb he _ ih =>
      exact walkAvoid_trans ih (.step e hnb he.symm (.nil _))

/-- Flip edges along a `WalkAvoid`, toggling `parityAt` only at endpoints `u, v` and leaving all
edges in `banned` untouched. -/
private theorem walkAvoid_flip {G : TseitinGraph} {banned : List (Fin G.numE)}
    {u v : Fin G.numV} (hw : WalkAvoid G banned u v) :
    ∀ a : Assignment G.numE, ∃ a' : Assignment G.numE,
      (∀ e ∈ banned, a' e = a e) ∧
      (∀ w, parityAt G w a' = xor (xor (decide (w = u)) (decide (w = v))) (parityAt G w a)) := by
  induction hw with
  | nil u =>
      intro a
      refine ⟨a, fun _ _ => rfl, fun w => ?_⟩
      rw [Bool.xor_self, Bool.false_xor]
  | @step u m v e hnb he _ ih =>
      intro a
      obtain ⟨a₁, hban₁, hpar₁⟩ := ih a
      refine ⟨flipEdge a₁ e, fun e' he' => ?_, fun w => ?_⟩
      · have hne : e' ≠ e := fun h => hnb (h ▸ he')
        dsimp only [flipEdge]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), hban₁ e' he']
      · rw [parityAt_flipEdge, hpar₁ w]
        have hpar : xor (decide ((G.endpoints e).1 = w)) (decide ((G.endpoints e).2 = w)) =
            xor (decide (w = u)) (decide (w = m)) := by
          rcases he with h | h <;> rw [h] <;> dsimp only <;>
            by_cases hwu : w = u <;> by_cases hwm : w = m
          · subst hwu; subst hwm; rfl
          · subst hwu; simp [hwm, Ne.symm hwm]
          · subst hwm; simp [hwu, Ne.symm hwu]
          · simp [hwu, hwm, Ne.symm hwu, Ne.symm hwm]
          · subst hwu; subst hwm; rfl
          · subst hwu; simp [hwm, Ne.symm hwm]
          · subst hwm; simp [hwu, Ne.symm hwu]
          · simp [hwu, hwm, Ne.symm hwu, Ne.symm hwm]
        rw [hpar]
        cases decide (w = u) <;> cases decide (w = m) <;> cases decide (w = v) <;>
          cases parityAt G w a <;> rfl

/-- Any `Walk G u v` lifts to `WalkAvoid G [] u v`. -/
private theorem walk_to_walkAvoid_nil {G : TseitinGraph} {u v : Fin G.numV} (hw : Walk G u v) :
    WalkAvoid G [] u v := by
  induction hw with
  | nil u => exact .nil u
  | step e he _ ih => exact .step e (by simp) he ih

/-- In a connected graph, every `tseitinSol G charge v₀` is nonempty. -/
theorem tseitinSol_nonempty (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (v₀ : Fin G.numV) :
    (tseitinSol G charge v₀).Nonempty := by
  let S := (List.finRange G.numV).filter fun u => decide (u ≠ v₀)
  have hv₀ : v₀ ∉ S := by
    intro hm
    have := of_decide_eq_true (List.mem_filter.mp hm).2
    exact this rfl
  obtain ⟨a, ha⟩ := connected_subcharge_sat G charge hconn S ⟨v₀, hv₀⟩
  refine ⟨a, (mem_tseitinSol_iff G charge v₀ a).mpr fun u hu => ?_⟩
  have huS : u ∈ S := List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true hu⟩
  exact of_decide_eq_true (List.all_eq_true.mp ha u huS)

/-- In a connected graph, all single-defect cosets `tseitinSol G charge v` have equal cardinality. -/
theorem tseitinSol_card_eq (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hodd : totalCharge G charge = true) (v₁ v₂ : Fin G.numV) :
    (tseitinSol G charge v₁).card = (tseitinSol G charge v₂).card := by
  obtain ⟨a₀, ha₀⟩ := tseitinSol_nonempty G charge hconn v₁
  obtain ⟨b₀, hb₀⟩ := tseitinSol_nonempty G charge hconn v₂
  let d : Assignment G.numE := assignXor a₀ b₀
  have hd_par : ∀ u : Fin G.numV, u ≠ v₁ → u ≠ v₂ → parityAt G u d = false := by
    intro u hu1 hu2
    rw [parityAt_assignXor, (mem_tseitinSol_iff _ _ _ _).mp ha₀ u hu1,
      (mem_tseitinSol_iff _ _ _ _).mp hb₀ u hu2, Bool.xor_self]
  -- Wait: `d` works for `u ≠ v₁, v₂`; what about `u = v₁` and `u = v₂`?
  -- When `v₁ = v₂`, the goal is `rfl`! When `v₁ ≠ v₂`, on `tseitinSol v₁` we ALREADY know
  -- `parityAt G v₁ a = !charge v₁` because total parity of `parityAt` is `false` while `totalCharge = true`!
  by_cases hveq : v₁ = v₂
  · subst hveq; rfl
  · -- Flip a walk from `v₁` to `v₂` on `fun _ => false` to get a pure parity-toggle mask `mask`!
    obtain ⟨mask, _, hmask⟩ :=
      walkAvoid_flip (walk_to_walkAvoid_nil (hconn v₁ v₂)) (fun _ => false)
    have hzero_par : ∀ w : Fin G.numV, parityAt G w (fun _ => false) = false := by
      intro w
      dsimp only [parityAt]
      have hgen : ∀ (es : List (Fin G.numE)), xorList (fun _ => false) es = false := by
        intro es; induction es with
        | nil => rfl
        | cons _ _ ih => dsimp only [xorList]; rw [ih]; rfl
      exact hgen _
    have hmask_par : ∀ w : Fin G.numV,
        parityAt G w mask = xor (decide (w = v₁)) (decide (w = v₂)) := by
      intro w; rw [hmask w, hzero_par w, Bool.xor_false]
    -- Every `a ∈ tseitinSol v` satisfies `parityAt G v a = !charge v` because `totalCharge = true`!
    have hdefect : ∀ (v : Fin G.numV) (a : Assignment G.numE),
        a ∈ tseitinSol G charge v → parityAt G v a = !charge v := by
      intro v a ha
      cases hpv : parityAt G v a == charge v with
      | true =>
          exfalso
          have hveq' : parityAt G v a = charge v := by
            cases h1 : parityAt G v a <;> cases h2 : charge v <;> simp_all
          have hall : ∀ u : Fin G.numV, parityAt G u a = charge u := fun u => by
            by_cases huv : u = v
            · subst huv; exact hveq'
            · exact (mem_tseitinSol_iff _ _ _ _).mp ha u huv
          have hsat : CNF.eval (tseitinCNF G charge) a = true :=
            (tseitinCNF_eval_iff G charge a).mpr hall
          have hunsat := tseitinCNF_unsat G charge hodd a
          rw [hsat] at hunsat; cases hunsat
      | false =>
          cases h1 : parityAt G v a <;> cases h2 : charge v <;> simp_all
    refine Finset.card_bij (fun a _ => assignXor a mask) ?_ ?_ ?_
    · intro a ha
      refine (mem_tseitinSol_iff _ _ _ _).mpr fun u hu2 => ?_
      rw [parityAt_assignXor, hmask_par u, decide_eq_false hu2, Bool.xor_false]
      by_cases hu1 : u = v₁
      · subst hu1
        rw [decide_eq_true rfl, hdefect u a ha]
        cases charge u <;> rfl
      · rw [decide_eq_false hu1, Bool.xor_false]
        exact (mem_tseitinSol_iff _ _ _ _).mp ha u hu1
    · intro a₁ _ a₂ _ heq
      funext e
      have he := congrFun heq e
      dsimp only [assignXor] at he
      cases h1 : a₁ e <;> cases h2 : a₂ e <;> cases h3 : mask e <;> simp_all
    · intro b hb
      refine ⟨assignXor b mask, ?_, ?_⟩
      · refine (mem_tseitinSol_iff _ _ _ _).mpr fun u hu1 => ?_
        rw [parityAt_assignXor, hmask_par u, decide_eq_false hu1, Bool.false_xor]
        by_cases hu2 : u = v₂
        · subst hu2
          rw [decide_eq_true rfl, hdefect u b hb]
          cases charge u <;> rfl
        · rw [decide_eq_false hu2, Bool.xor_false]
          exact (mem_tseitinSol_iff _ _ _ _).mp hb u hu2
      · funext e
        dsimp only [assignXor]
        cases b e <;> cases mask e <;> rfl

/-- **Affine Coset Density Lemma (`tseitin_clause_falsify_density`):**
If a clause `C` of width `≤ wAux` is falsified by at least one assignment in `tseitinSol G charge v₀`,
then it is falsified by at least a `2 ^ (-wAux)` fraction of `tseitinSol G charge v₀`. -/
theorem tseitin_clause_falsify_density (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (v₀ : Fin G.numV) (C : Clause G.numE) (wAux : Nat) (hw : clauseWidth C ≤ wAux)
    (a₀ : Assignment G.numE) (ha₀ : a₀ ∈ tseitinSol G charge v₀)
    (hf : Clause.eval C a₀ = false) :
    (tseitinSol G charge v₀).card ≤
      2 ^ wAux * ((tseitinSol G charge v₀).filter fun a => !Clause.eval C a).card := by
  classical
  let vars : List (Fin G.numE) := (dedupLits C).map Lit.var
  let k := vars.length
  have hk_le : k ≤ wAux := by
    dsimp only [k, vars]
    rw [List.length_map]
    exact hw
  let proj : Assignment G.numE → (Fin k → Bool) := fun a i => a (vars.get i)
  let F0 := (tseitinSol G charge v₀).filter fun a => proj a = proj a₀
  have hF0_sub : F0 ⊆ (tseitinSol G charge v₀).filter fun a => !Clause.eval C a := by
    intro a ha
    obtain ⟨haSol, hproj⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨haSol, ?_⟩
    have hagree : Clause.eval C a = Clause.eval C a₀ := by
      have hlit : ∀ l ∈ C, Lit.eval l a = Lit.eval l a₀ := by
        intro l hl
        have hmem : l.var ∈ vars := List.mem_map.mpr ⟨l, mem_dedupLits.mpr hl, rfl⟩
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
        have hv : a l.var = a₀ l.var := by
          rw [← hi]
          exact congrFun hproj i
        dsimp only [Lit.eval]; rw [hv]
      have hgen : ∀ (cs : Clause G.numE), (∀ l ∈ cs, Lit.eval l a = Lit.eval l a₀) →
          Clause.eval cs a = Clause.eval cs a₀ := by
        intro cs
        induction cs with
        | nil => intro _; rfl
        | cons l ls ih =>
            intro hall
            rw [Clause.eval_cons, Clause.eval_cons, hall l List.mem_cons_self,
              ih fun x hx => hall x (List.mem_cons_of_mem _ hx)]
      exact hgen C hlit
    rw [hagree, hf]; rfl
  have hfiber_le : ∀ y : Fin k → Bool,
      ((tseitinSol G charge v₀).filter fun a => proj a = y).card ≤ F0.card := by
    intro y
    by_cases hne : ((tseitinSol G charge v₀).filter fun a => proj a = y).Nonempty
    · obtain ⟨a₁, ha₁⟩ := hne
      obtain ⟨ha₁Sol, ha₁p⟩ := Finset.mem_filter.mp ha₁
      let shift : Assignment G.numE := assignXor a₁ a₀
      refine Finset.card_le_card_of_injOn (fun a => assignXor a shift) ?_ ?_
      · intro a ha
        obtain ⟨haSol, hap⟩ := Finset.mem_filter.mp ha
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · refine (mem_tseitinSol_iff _ _ _ _).mpr fun u hu => ?_
          rw [parityAt_assignXor, parityAt_assignXor,
            (mem_tseitinSol_iff _ _ _ _).mp haSol u hu,
            (mem_tseitinSol_iff _ _ _ _).mp ha₁Sol u hu,
            (mem_tseitinSol_iff _ _ _ _).mp ha₀ u hu]
          cases charge u <;> rfl
        · funext i
          dsimp only [proj, shift, assignXor]
          have h1 : a (vars.get i) = y i := congrFun hap i
          have h2 : a₁ (vars.get i) = y i := congrFun ha₁p i
          rw [h1, h2]
          cases y i <;> cases a₀ (vars.get i) <;> rfl
      · intro b₁ _ b₂ _ heq
        funext e
        have he := congrFun heq e
        dsimp only [assignXor] at he
        cases h1 : b₁ e <;> cases h2 : b₂ e <;> cases h3 : shift e <;> simp_all
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hpart : (tseitinSol G charge v₀).card =
      ∑ y : Fin k → Bool, ((tseitinSol G charge v₀).filter fun a => proj a = y).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun h => ⟨proj a, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    · intro y₁ _ y₂ _ hne
      refine Finset.disjoint_left.mpr fun a ha₁ ha₂ => ?_
      exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
  have hsum_le : (tseitinSol G charge v₀).card ≤ (Fintype.card (Fin k → Bool)) * F0.card := by
    rw [hpart]
    calc ∑ y : Fin k → Bool, ((tseitinSol G charge v₀).filter fun a => proj a = y).card
        ≤ ∑ _y : Fin k → Bool, F0.card := Finset.sum_le_sum fun y _ => hfiber_le y
      _ = Fintype.card (Fin k → Bool) * F0.card := by simp
  have hcard_fn : Fintype.card (Fin k → Bool) = 2 ^ k := by simp
  rw [hcard_fn] at hsum_le
  exact Nat.le_trans hsum_le (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk_le)
    (Finset.card_le_card hF0_sub))

/-- `Finset`-based minimal Tseitin vertex-support measure `tseitinMu G charge C`: minimum cardinality
of `S : Finset (Fin G.numV)` such that `ImpliesSub G charge C S.toList`. -/
private theorem tseitinMu_exists (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) (C : Clause G.numE) :
    ∃ k : Nat, ∃ S : Finset (Fin G.numV), S.card = k ∧ ImpliesSub G charge C S.toList := by
  refine ⟨(Finset.univ : Finset (Fin G.numV)).card, Finset.univ, rfl, fun a ha => ?_⟩
  exfalso
  have hall : ∀ v : Fin G.numV, parityAt G v a = charge v := fun v =>
    of_decide_eq_true (List.all_eq_true.mp ha v (Finset.mem_toList.mpr (Finset.mem_univ v)))
  have hsat := (tseitinCNF_eval_iff G charge a).mpr hall
  have hunsat := tseitinCNF_unsat G charge hodd a
  rw [hsat] at hunsat; cases hunsat

open Classical in
/-- Minimum number of vertex parity constraints of `tseitinCNF G charge` that semantically entail
the clause `C`. -/
noncomputable def tseitinMu (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) (C : Clause G.numE) : Nat :=
  Nat.find (tseitinMu_exists G charge hodd C)

open Classical in
private theorem tseitinMu_spec (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) (C : Clause G.numE) :
    (∃ S : Finset (Fin G.numV), S.card = tseitinMu G charge hodd C ∧ ImpliesSub G charge C S.toList) ∧
    (∀ S : Finset (Fin G.numV), ImpliesSub G charge C S.toList → tseitinMu G charge hodd C ≤ S.card) :=
  ⟨Nat.find_spec (tseitinMu_exists G charge hodd C),
   fun S hS => Nat.find_min' (tseitinMu_exists G charge hodd C) ⟨S, rfl, hS⟩⟩

private theorem tseitinMu_axiom_le_one (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) {C : Clause G.numE} (hC : C ∈ tseitinCNF G charge) :
    tseitinMu G charge hodd C ≤ 1 := by
  rw [tseitinCNF, List.mem_flatMap] at hC
  obtain ⟨v, _, hcv⟩ := hC
  have himp : ImpliesSub G charge C ({v} : Finset (Fin G.numV)).toList := by
    intro a ha
    have hv : parityAt G v a = charge v :=
      of_decide_eq_true (List.all_eq_true.mp ha v (Finset.mem_toList.mpr (Finset.mem_singleton_self v)))
    have hpe : (parityClausesAux (incEdges G v) (charge v)).eval a = true := by
      rw [parityClausesAux_eval]
      change (parityAt G v a == charge v) = true
      rw [hv]; cases charge v <;> rfl
    exact (CNF.eval_eq_true_iff _ a).mp hpe C hcv
  have hle := (tseitinMu_spec G charge hodd C).2 {v} himp
  simpa using hle

private theorem tseitinMu_nil (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hodd : totalCharge G charge = true) :
    tseitinMu G charge hodd [] = G.numV := by
  obtain ⟨S, hScard, hSimp⟩ := (tseitinMu_spec G charge hodd []).1
  have hle : tseitinMu G charge hodd [] ≤ G.numV := by
    rw [← hScard]
    calc S.card ≤ (Finset.univ : Finset (Fin G.numV)).card := Finset.card_le_univ S
      _ = G.numV := Fintype.card_fin G.numV
  have hge : G.numV ≤ S.card := by
    by_contra hlt
    have hne : S ≠ Finset.univ := by
      intro heq; rw [heq, Finset.card_univ, Fintype.card_fin] at hlt; omega
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin G.numV, v₀ ∉ S := by
      by_contra hall
      apply hne
      ext x; simp only [Finset.mem_univ, iff_true]
      by_contra hx; exact hall ⟨x, hx⟩
    have hv₀' : v₀ ∉ S.toList := fun h => hv₀ (Finset.mem_toList.mp h)
    obtain ⟨a, ha⟩ := connected_subcharge_sat G charge hconn S.toList ⟨v₀, hv₀'⟩
    have hbot := hSimp a ha
    cases hbot
  omega

private theorem tseitinMu_weaken (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) {C₁ C₂ : Clause G.numE}
    (hsub : ∀ l ∈ C₁, l ∈ C₂) :
    tseitinMu G charge hodd C₂ ≤ tseitinMu G charge hodd C₁ := by
  obtain ⟨S, hScard, hSimp⟩ := (tseitinMu_spec G charge hodd C₁).1
  rw [← hScard]
  refine (tseitinMu_spec G charge hodd C₂).2 S fun a ha => ?_
  obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff C₁ a).mp (hSimp a ha)
  exact (Clause.eval_eq_true_iff C₂ a).mpr ⟨l, hsub l hl, hlev⟩

private theorem tseitinMu_resolve (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) (v : Fin G.numE) {cL cR c : Clause G.numE}
    (hL : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c)
    (hR : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c) :
    tseitinMu G charge hodd c ≤ tseitinMu G charge hodd cL + tseitinMu G charge hodd cR := by
  classical
  obtain ⟨S₁, h1card, h1imp⟩ := (tseitinMu_spec G charge hodd cL).1
  obtain ⟨S₂, h2card, h2imp⟩ := (tseitinMu_spec G charge hodd cR).1
  have himp : ImpliesSub G charge c (S₁ ∪ S₂).toList := by
    intro a ha
    have ha1 : satSubset G charge S₁.toList a = true :=
      List.all_eq_true.mpr fun u hu => List.all_eq_true.mp ha u
        (Finset.mem_toList.mpr (Finset.mem_union_left _ (Finset.mem_toList.mp hu)))
    have ha2 : satSubset G charge S₂.toList a = true :=
      List.all_eq_true.mpr fun u hu => List.all_eq_true.mp ha u
        (Finset.mem_toList.mpr (Finset.mem_union_right _ (Finset.mem_toList.mp hu)))
    cases hav : a v with
    | false =>
        obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff cL a).mp (h1imp a ha1)
        rcases hL l hl with rfl | hinc
        · dsimp only [Lit.eval] at hlev; rw [hav] at hlev; cases hlev
        · exact (Clause.eval_eq_true_iff c a).mpr ⟨l, hinc, hlev⟩
    | true =>
        obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff cR a).mp (h2imp a ha2)
        rcases hR l hl with rfl | hinc
        · dsimp only [Lit.eval] at hlev; rw [hav] at hlev; cases hlev
        · exact (Clause.eval_eq_true_iff c a).mpr ⟨l, hinc, hlev⟩
  calc tseitinMu G charge hodd c
      ≤ (S₁ ∪ S₂).card := (tseitinMu_spec G charge hodd c).2 (S₁ ∪ S₂) himp
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ = tseitinMu G charge hodd cL + tseitinMu G charge hodd cR := by rw [h1card, h2card]

private theorem tseitinMu_boundary_width (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) (C : Clause G.numE)
    (S : Finset (Fin G.numV)) (hcard : S.card = tseitinMu G charge hodd C)
    (himp : ImpliesSub G charge C S.toList) :
    (cutEdges G S.toList).length ≤ clauseWidth C := by
  classical
  have htouch : ∀ e ∈ cutEdges G S.toList, e ∈ (dedupLits C).map Lit.var := by
    intro e he
    have he' : memBool (G.endpoints e).1 S.toList ≠ memBool (G.endpoints e).2 S.toList := by
      dsimp only [cutEdges] at he
      have hf := (List.mem_filter.mp he).2
      cases h1 : memBool (G.endpoints e).1 S.toList <;>
        cases h2 : memBool (G.endpoints e).2 S.toList <;> simp_all
    have hsplit : ∃ u w : Fin G.numV, u ∈ S ∧ w ∉ S ∧
        (G.endpoints e = (u, w) ∨ G.endpoints e = (w, u)) := by
      have hmb : ∀ v : Fin G.numV, memBool v S.toList = true ↔ v ∈ S := fun v => by
        constructor
        · intro h
          obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp h
          rw [of_decide_eq_true heq]; exact Finset.mem_toList.mp hy
        · intro hv
          exact List.any_eq_true.mpr ⟨v, Finset.mem_toList.mpr hv, decide_eq_true rfl⟩
      cases hm1 : memBool (G.endpoints e).1 S.toList <;>
        cases hm2 : memBool (G.endpoints e).2 S.toList
      · exact False.elim (he' (by rw [hm1, hm2]))
      · refine ⟨(G.endpoints e).2, (G.endpoints e).1, (hmb _).mp hm2, ?_, Or.inr (Prod.eta _).symm⟩
        intro hin; have := (hmb _).mpr hin; rw [hm1] at this; cases this
      · refine ⟨(G.endpoints e).1, (G.endpoints e).2, (hmb _).mp hm1, ?_, Or.inl (Prod.eta _).symm⟩
        intro hin; have := (hmb _).mpr hin; rw [hm2] at this; cases this
      · exact False.elim (he' (by rw [hm1, hm2]))
    obtain ⟨u, w, huS, hwS, hep⟩ := hsplit
    let S' := S.erase u
    have hS'_lt : S'.card < tseitinMu G charge hodd C := by
      rw [← hcard]; exact Finset.card_erase_lt_of_mem huS
    have hnot_imp : ¬ImpliesSub G charge C S'.toList := fun hi =>
      Nat.not_le.mpr hS'_lt ((tseitinMu_spec G charge hodd C).2 S' hi)
    have hex_a : ∃ a : Assignment G.numE,
        satSubset G charge S'.toList a = true ∧ Clause.eval C a = false := by
      by_contra hno
      apply hnot_imp
      intro a ha
      cases hCa : Clause.eval C a with
      | true => rfl
      | false => exact False.elim (hno ⟨a, ha, hCa⟩)
    obtain ⟨a, haS', hCa⟩ := hex_a
    have hu_fail : parityAt G u a ≠ charge u := by
      intro hu_ok
      have haS : satSubset G charge S.toList a = true := by
        refine List.all_eq_true.mpr fun x hx => decide_eq_true ?_
        have hxS : x ∈ S := Finset.mem_toList.mp hx
        by_cases hxu : x = u
        · subst hxu; exact hu_ok
        · exact of_decide_eq_true (List.all_eq_true.mp haS' x
            (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hxu, hxS⟩)))
      have ht := himp a haS
      rw [hCa] at ht; cases ht
    have ha'_sat : satSubset G charge S.toList (flipEdge a e) = true := by
      refine List.all_eq_true.mpr fun x hx => decide_eq_true ?_
      have hxS : x ∈ S := Finset.mem_toList.mp hx
      rw [parityAt_flipEdge]
      have hpar : xor (decide ((G.endpoints e).1 = x)) (decide ((G.endpoints e).2 = x)) =
          decide (x = u) := by
        have hxw : x ≠ w := fun h => hwS (h ▸ hxS)
        rcases hep with h | h <;> rw [h] <;> dsimp only
        · by_cases hxu : x = u
          · subst hxu; simp [hxw, Ne.symm hxw]
          · simp [hxu, Ne.symm hxu, hxw, Ne.symm hxw]
        · by_cases hxu : x = u
          · subst hxu; simp [hxw, Ne.symm hxw]
          · simp [hxu, Ne.symm hxu, hxw, Ne.symm hxw]
      rw [hpar]
      by_cases hxu : x = u
      · subst hxu; rw [decide_eq_true rfl]
        cases h1 : parityAt G x a <;> cases h2 : charge x <;> simp_all
      · rw [decide_eq_false hxu, Bool.false_xor]
        exact of_decide_eq_true (List.all_eq_true.mp haS' x
          (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hxu, hxS⟩)))
    have hCa' : Clause.eval C (flipEdge a e) = true := himp (flipEdge a e) ha'_sat
    obtain ⟨l, hlC, hlev'⟩ := (Clause.eval_eq_true_iff C (flipEdge a e)).mp hCa'
    have hlev : Lit.eval l a = false := by
      cases hv : Lit.eval l a with
      | false => rfl
      | true =>
          have ht := (Clause.eval_eq_true_iff C a).mpr ⟨l, hlC, hv⟩
          rw [ht] at hCa; cases hCa
    have heq_var : l.var = e := by
      by_contra hne
      dsimp only [Lit.eval, flipEdge] at hlev' hlev
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hlev'
      rw [hlev'] at hlev; cases hlev
    exact List.mem_map.mpr ⟨l, mem_dedupLits.mpr hlC, heq_var⟩
  have hnd : (cutEdges G S.toList).Nodup := List.Nodup.filter _ (List.nodup_finRange G.numE)
  have hle := nodup_length_le_of_subset _ _ hnd htouch
  rw [List.length_map] at hle
  exact hle

/-- **Giant-Component Dichotomy (`tseitin_narrow_clause_mu_le`):**
If `C` has `clauseWidth C < E_exp` and every assignment in `tseitinSol G charge v` satisfies `C`
for every `v` in a good vertex set `Good` with `2 * G.numV / 3 < Good.card` (even
`G.numV / 3 ≤ Good.card` suffices!), then `tseitinMu G charge hodd C ≤ G.numV / 3`. -/
theorem tseitin_narrow_clause_mu_le (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) (E_exp : Nat)
    (hexp : ∀ S : List (Fin G.numV), S.Nodup → G.numV / 3 < S.length →
      S.length ≤ 2 * G.numV / 3 → E_exp ≤ (cutEdges G S).length)
    (Good : Finset (Fin G.numV)) (hGood_card : G.numV / 3 < Good.card)
    (C : Clause G.numE) (hCw : clauseWidth C < E_exp)
    (hGood_sat : ∀ v ∈ Good, ∀ a ∈ tseitinSol G charge v, Clause.eval C a = true) :
    tseitinMu G charge hodd C ≤ G.numV / 3 := by
  classical
  by_contra hgt
  have hmu_gt1 : G.numV / 3 < tseitinMu G charge hodd C := Nat.lt_of_not_ge hgt
  have hmu_gt2 : 2 * G.numV / 3 < tseitinMu G charge hodd C := by
    by_contra hle2
    have hmu_le2 : tseitinMu G charge hodd C ≤ 2 * G.numV / 3 := Nat.le_of_not_lt hle2
    obtain ⟨S, hScard, hSimp⟩ := (tseitinMu_spec G charge hodd C).1
    have hbw := tseitinMu_boundary_width G charge hodd C S hScard hSimp
    have hcut := hexp S.toList S.nodup_toList (by rw [Finset.length_toList, hScard]; exact hmu_gt1)
      (by rw [Finset.length_toList, hScard]; exact hmu_le2)
    omega
  let banned : List (Fin G.numE) := (dedupLits C).map Lit.var
  have hban_len : banned.length = clauseWidth C := by
    simp [banned, clauseWidth]
  let comp : Fin G.numV → Finset (Fin G.numV) := fun u =>
    Finset.univ.filter fun v => WalkAvoid G banned u v
  have hcomp_closed : ∀ (S : Finset (Fin G.numV)),
      (∀ u ∈ S, ∀ v, WalkAvoid G banned u v → v ∈ S) →
      (cutEdges G S.toList).length ≤ clauseWidth C := by
    intro S hcl
    have hsub : ∀ e ∈ cutEdges G S.toList, e ∈ banned := by
      intro e he
      by_contra hnb
      dsimp only [cutEdges] at he
      have hf := (List.mem_filter.mp he).2
      have hmb : ∀ v : Fin G.numV, memBool v S.toList = true ↔ v ∈ S := fun v => by
        constructor
        · intro h
          obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp h
          rw [of_decide_eq_true heq]; exact Finset.mem_toList.mp hy
        · intro hv
          exact List.any_eq_true.mpr ⟨v, Finset.mem_toList.mpr hv, decide_eq_true rfl⟩
      cases hm1 : memBool (G.endpoints e).1 S.toList <;>
        cases hm2 : memBool (G.endpoints e).2 S.toList
      · rw [hm1, hm2] at hf; cases hf
      · have h2 : (G.endpoints e).2 ∈ S := (hmb _).mp hm2
        have h1 : (G.endpoints e).1 ∈ S :=
          hcl _ h2 _ (.step e hnb (Or.inr (Prod.eta _).symm) (.nil _))
        have := (hmb _).mpr h1; rw [hm1] at this; cases this
      · have h1 : (G.endpoints e).1 ∈ S := (hmb _).mp hm1
        have h2 : (G.endpoints e).2 ∈ S :=
          hcl _ h1 _ (.step e hnb (Or.inl (Prod.eta _).symm) (.nil _))
        have := (hmb _).mpr h2; rw [hm2] at this; cases this
      · rw [hm1, hm2] at hf; cases hf
    have hle : (cutEdges G S.toList).length ≤ banned.length :=
      nodup_length_le_of_subset _ _ (List.Nodup.filter _ (List.nodup_finRange G.numE)) hsub
    exact Nat.le_trans hle (Nat.le_of_eq hban_len)
  -- Find a giant component `K = comp u₀` with `2 * G.numV / 3 < K.card`.
  have hgiant : ∃ u₀ : Fin G.numV, 2 * G.numV / 3 < (comp u₀).card := by
    by_contra hno
    have hall_le : ∀ u : Fin G.numV, (comp u).card ≤ 2 * G.numV / 3 :=
      fun u => Nat.le_of_not_lt fun h => hno ⟨u, h⟩
    -- Build a closed set `S` with `G.numV / 3 < S.card ≤ 2 * G.numV / 3` by strong induction on `|V \ S|`.
    have hex_mid : ∀ (k : Nat) (S : Finset (Fin G.numV)),
        (Finset.univ \ S).card = k →
        (∀ u ∈ S, ∀ v, WalkAvoid G banned u v → v ∈ S) →
        S.card ≤ G.numV / 3 →
        ∃ S' : Finset (Fin G.numV),
          (∀ u ∈ S', ∀ v, WalkAvoid G banned u v → v ∈ S') ∧
          G.numV / 3 < S'.card ∧ S'.card ≤ 2 * G.numV / 3 := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
          intro S hrem hcl hSle
          have hpos_rem : 0 < (Finset.univ \ S).card := by
            have hcard_sdiff : (Finset.univ \ S).card = G.numV - S.card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
            have hVpos : 0 < G.numV := by
              have : 0 < Good.card := Nat.lt_of_le_of_lt (Nat.zero_le _) hGood_card
              have hle : Good.card ≤ G.numV := by
                calc Good.card ≤ (Finset.univ : Finset (Fin G.numV)).card := Finset.card_le_univ _
                  _ = G.numV := Fintype.card_fin G.numV
              omega
            omega
          obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos_rem
          have hu_not : u ∉ S := (Finset.mem_sdiff.mp hu).2
          have hu_in_comp : u ∈ comp u := Finset.mem_filter.mpr ⟨Finset.mem_univ u, .nil u⟩
          have hcomp_cl : ∀ x ∈ comp u, ∀ y, WalkAvoid G banned x y → y ∈ comp u := by
            intro x hx y hxy
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,
              walkAvoid_trans (Finset.mem_filter.mp hx).2 hxy⟩
          by_cases hcomp_big : G.numV / 3 < (comp u).card
          · exact ⟨comp u, hcomp_cl, hcomp_big, hall_le u⟩
          · let S1 := S ∪ comp u
            have hS1_cl : ∀ x ∈ S1, ∀ y, WalkAvoid G banned x y → y ∈ S1 := by
              intro x hx y hxy
              rcases Finset.mem_union.mp hx with hxS | hxC
              · exact Finset.mem_union_left _ (hcl x hxS y hxy)
              · exact Finset.mem_union_right _ (hcomp_cl x hxC y hxy)
            have hS1_le : S1.card ≤ 2 * G.numV / 3 := by
              have hu1 : S1.card ≤ S.card + (comp u).card := Finset.card_union_le S (comp u)
              have hc_le : (comp u).card ≤ G.numV / 3 := Nat.le_of_not_lt hcomp_big
              omega
            by_cases hS1_big : G.numV / 3 < S1.card
            · exact ⟨S1, hS1_cl, hS1_big, hS1_le⟩
            · have hrem_lt : (Finset.univ \ S1).card < k := by
                rw [← hrem]
                refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
                · intro x hx
                  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxS =>
                    (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hxS)⟩
                · intro heq
                  have hu1 : u ∈ Finset.univ \ S1 := heq ▸ hu
                  exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_union_right _ hu_in_comp)
              exact ih _ hrem_lt S1 rfl hS1_cl (Nat.le_of_not_lt hS1_big)
    obtain ⟨S', hS'_cl, hlo, hhi⟩ :=
      hex_mid (Finset.univ \ ∅).card ∅ rfl (fun _ h => by cases h) (Nat.zero_le _)
    have hcut1 := hexp S'.toList S'.nodup_toList
      (by rw [Finset.length_toList]; exact hlo)
      (by rw [Finset.length_toList]; exact hhi)
    have hcut2 := hcomp_closed S' hS'_cl
    omega
  obtain ⟨u₀, hK_big⟩ := hgiant
  let K := comp u₀
  let Sc := Finset.univ \ K
  have hSc_card : Sc.card = G.numV - K.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin]
  have hSc_lt : Sc.card < tseitinMu G charge hodd C := by dsimp only [K] at hSc_card; omega
  have hSc_not_imp : ¬ImpliesSub G charge C Sc.toList := fun hi =>
    Nat.not_le.mpr hSc_lt ((tseitinMu_spec G charge hodd C).2 Sc hi)
  have hex_a1 : ∃ a₁ : Assignment G.numE,
      satSubset G charge Sc.toList a₁ = true ∧ Clause.eval C a₁ = false := by
    by_contra hno
    apply hSc_not_imp
    intro a ha
    cases hCa : Clause.eval C a with
    | true => rfl
    | false => exact False.elim (hno ⟨a, ha, hCa⟩)
  obtain ⟨a₁, ha1_Sc, ha1_C⟩ := hex_a1
  -- Find `vStar ∈ K ∩ Good` by pigeonhole (`K.card + Good.card > G.numV`).
  have hinter : (K ∩ Good).Nonempty := by
    have hunion : (K ∪ Good).card ≤ G.numV := by
      calc (K ∪ Good).card ≤ (Finset.univ : Finset (Fin G.numV)).card := Finset.card_le_univ _
        _ = G.numV := Fintype.card_fin G.numV
    have hadd := Finset.card_union_add_card_inter K Good
    have hpos : 0 < (K ∩ Good).card := by dsimp only [K] at hunion hadd ⊢; omega
    exact Finset.card_pos.mp hpos
  obtain ⟨vStar, hvStar⟩ := hinter
  have hvStar_K : vStar ∈ K := (Finset.mem_inter.mp hvStar).1
  have hvStar_Good : vStar ∈ Good := (Finset.mem_inter.mp hvStar).2
  -- Iteratively fix every vertex `u ∈ K \ {vStar}` via `WalkAvoid G banned u vStar`.
  have hfix : ∀ (k : Nat) (a : Assignment G.numE),
      (K.filter fun u => u ≠ vStar ∧ parityAt G u a ≠ charge u).card = k →
      satSubset G charge Sc.toList a = true →
      Clause.eval C a = false →
      ∃ a' : Assignment G.numE, a' ∈ tseitinSol G charge vStar ∧ Clause.eval C a' = false := by
    intro k
    induction k with
    | zero =>
        intro a hcard hSc hCa
        refine ⟨a, (mem_tseitinSol_iff _ _ _ _).mpr fun u hu => ?_, hCa⟩
        by_cases huK : u ∈ K
        · by_contra hne
          have hmem : u ∈ K.filter fun x => x ≠ vStar ∧ parityAt G x a ≠ charge x :=
            Finset.mem_filter.mpr ⟨huK, hu, hne⟩
          have hpos : 0 < (K.filter fun x => x ≠ vStar ∧ parityAt G x a ≠ charge x).card :=
            Finset.card_pos.mpr ⟨u, hmem⟩
          omega
        · exact of_decide_eq_true (List.all_eq_true.mp hSc u
            (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huK⟩)))
    | succ k' ih =>
        intro a hcard hSc hCa
        have hne : (K.filter fun u => u ≠ vStar ∧ parityAt G u a ≠ charge u).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨u, hu⟩ := hne
        obtain ⟨huK, huv, hupar⟩ := Finset.mem_filter.mp hu
        have hwalk : WalkAvoid G banned u vStar :=
          walkAvoid_trans (walkAvoid_symm (Finset.mem_filter.mp huK).2)
            (Finset.mem_filter.mp hvStar_K).2
        obtain ⟨a', hban', hpar'⟩ := walkAvoid_flip hwalk a
        have hCa' : Clause.eval C a' = false := by
          have hlit : ∀ l ∈ C, Lit.eval l a' = Lit.eval l a := fun l hl => by
            have hb : l.var ∈ banned := List.mem_map.mpr ⟨l, mem_dedupLits.mpr hl, rfl⟩
            dsimp only [Lit.eval]; rw [hban' l.var hb]
          have hgen : ∀ (cs : Clause G.numE), (∀ l ∈ cs, Lit.eval l a' = Lit.eval l a) →
              Clause.eval cs a' = Clause.eval cs a := by
            intro cs; induction cs with
            | nil => intro _; rfl
            | cons l ls ihl =>
                intro h; rw [Clause.eval_cons, Clause.eval_cons, h l List.mem_cons_self,
                  ihl fun x hx => h x (List.mem_cons_of_mem _ hx)]
          rw [hgen C hlit, hCa]
        have hSc' : satSubset G charge Sc.toList a' = true := by
          refine List.all_eq_true.mpr fun x hx => decide_eq_true ?_
          have hxSc := Finset.mem_toList.mp hx
          have hxNotK : x ∉ K := (Finset.mem_sdiff.mp hxSc).2
          have hxu : x ≠ u := fun h => hxNotK (h ▸ huK)
          have hxv : x ≠ vStar := fun h => hxNotK (h ▸ hvStar_K)
          rw [hpar' x, decide_eq_false hxu, decide_eq_false hxv, Bool.false_xor, Bool.false_xor]
          exact of_decide_eq_true (List.all_eq_true.mp hSc x hx)
        have hset_eq : (K.filter fun x => x ≠ vStar ∧ parityAt G x a' ≠ charge x) =
            (K.filter fun x => x ≠ vStar ∧ parityAt G x a ≠ charge x).erase u := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase]
          by_cases hxu : x = u
          · subst hxu
            simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_and]
            intro _ _ hbad
            rw [hpar' x, decide_eq_true rfl, decide_eq_false huv, Bool.xor_false] at hbad
            cases h1 : parityAt G x a <;> cases h2 : charge x <;> simp_all
          · constructor
            · rintro ⟨hxK, hxv, hbad⟩
              rw [hpar' x, decide_eq_false hxu, decide_eq_false hxv, Bool.false_xor,
                Bool.false_xor] at hbad
              exact ⟨hxu, hxK, hxv, hbad⟩
            · rintro ⟨_, hxK, hxv, hbad⟩
              refine ⟨hxK, hxv, ?_⟩
              rw [hpar' x, decide_eq_false hxu, decide_eq_false hxv, Bool.false_xor, Bool.false_xor]
              exact hbad
        have hcard' : (K.filter fun x => x ≠ vStar ∧ parityAt G x a' ≠ charge x).card = k' := by
          rw [hset_eq, Finset.card_erase_of_mem hu, hcard]; omega
        exact ih a' hcard' hSc' hCa'
  obtain ⟨a₂, ha2_Sol, ha2_C⟩ := hfix _ a₁ rfl ha1_Sc ha1_C
  have htrue := hGood_sat vStar hvStar_Good a₂ ha2_Sol
  rw [ha2_C] at htrue; cases htrue

/-- Deterministic width lower bound on `tseitinCNF G charge ++ B` whenever every `C ∈ B` has
`tseitinMu G charge hodd C ≤ G.numV / 3`. -/
private theorem tseitin_plus_aux_width_lb (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hodd : totalCharge G charge = true) (hV : 3 ≤ G.numV)
    (E_exp : Nat)
    (hexp : ∀ S : List (Fin G.numV), S.Nodup → G.numV / 3 < S.length →
      S.length ≤ 2 * G.numV / 3 → E_exp ≤ (cutEdges G S).length)
    (B : CNF G.numE) (hBmu : ∀ C ∈ B, tseitinMu G charge hodd C ≤ G.numV / 3)
    (π : DAGResProof (tseitinCNF G charge ++ B)) :
    E_exp ≤ π.width := by
  let T := G.numV / 3
  have hT_pos : 1 ≤ T := by dsimp only [T]; omega
  have h2T_lt : 2 * T < G.numV := by dsimp only [T]; omega
  have h2T_le : 2 * T ≤ 2 * G.numV / 3 := by dsimp only [T]; omega
  have hex_mid : ∀ (ss : List (DAGResStep G.numE)) (prev : List (Clause G.numE)),
      dagStepsValid (tseitinCNF G charge ++ B) prev ss = true →
      (∀ c ∈ prev, tseitinMu G charge hodd c ≤ T) →
      ∀ (hne : ss ≠ []), (ss.getLast hne).clause = [] →
      ∃ s ∈ ss, T < tseitinMu G charge hodd s.clause ∧ tseitinMu G charge hodd s.clause ≤ 2 * T := by
    intro ss
    induction ss with
    | nil => intro _ _ _ hne _; exact False.elim (hne rfl)
    | cons s ss ih =>
        intro prev hval hprev hne hlast
        simp only [dagStepsValid, Bool.and_eq_true] at hval
        by_cases hgt : T < tseitinMu G charge hodd s.clause
        · cases s with
          | axiomClause c =>
              exfalso
              have hmem : c ∈ tseitinCNF G charge ++ B := of_decide_eq_true hval.1
              dsimp only [DAGResStep.clause] at hgt
              rcases List.mem_append.mp hmem with hT | hB
              · have := tseitinMu_axiom_le_one G charge hodd hT; omega
              · have := hBmu c hB; omega
          | weaken idx c =>
              exfalso
              dsimp only [DAGResStep.isValid] at hval
              cases hget : prev[idx]? with
              | none => rw [hget] at hval; cases hval.1
              | some c₀ =>
                  rw [hget] at hval
                  have hsub : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt =>
                    of_decide_eq_true (List.all_eq_true.mp hval.1 lt hlt)
                  have hle := tseitinMu_weaken G charge hodd hsub
                  have h0 := hprev c₀ (List.mem_of_getElem? hget)
                  dsimp only [DAGResStep.clause] at hgt
                  omega
          | resolve v iL iR c =>
              dsimp only [DAGResStep.isValid] at hval
              cases hL : prev[iL]? with
              | none => rw [hL] at hval; cases hval.1
              | some cL =>
                  cases hR : prev[iR]? with
                  | none => rw [hL, hR] at hval; cases hval.1
                  | some cR =>
                      rw [hL, hR] at hval
                      have hcond := hval.1
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                        Bool.or_eq_true] at hcond
                      have hres := tseitinMu_resolve G charge hodd v hcond.1.2 hcond.2
                      have h1 := hprev cL (List.mem_of_getElem? hL)
                      have h2 := hprev cR (List.mem_of_getElem? hR)
                      exact ⟨.resolve v iL iR c, List.mem_cons_self, hgt, by
                        dsimp only [DAGResStep.clause]; omega⟩
        · have hs_le : tseitinMu G charge hodd s.clause ≤ T := Nat.le_of_not_lt hgt
          cases ss with
          | nil =>
              exfalso
              have hnil : s.clause = [] := by simpa using hlast
              rw [hnil, tseitinMu_nil G charge hconn hodd] at hs_le
              omega
          | cons s2 ss2 =>
              have hprev' : ∀ c ∈ prev ++ [s.clause], tseitinMu G charge hodd c ≤ T := by
                intro c hc
                rcases List.mem_append.mp hc with hp | hs'
                · exact hprev c hp
                · rcases List.mem_singleton.mp hs' with rfl; exact hs_le
              have hlast' : ((s2 :: ss2).getLast (List.cons_ne_nil _ _)).clause = [] := by
                simpa using hlast
              obtain ⟨st, hst, h1, h2⟩ :=
                ih (prev ++ [s.clause]) hval.2 hprev' (List.cons_ne_nil _ _) hlast'
              exact ⟨st, List.mem_cons_of_mem _ hst, h1, h2⟩
  obtain ⟨st, hst, hlo, hhi⟩ :=
    hex_mid π.steps [] π.valid (fun _ h => by cases h) π.nonempty π.last_nil
  obtain ⟨S, hScard, hSimp⟩ := (tseitinMu_spec G charge hodd st.clause).1
  have hbw := tseitinMu_boundary_width G charge hodd st.clause S hScard hSimp
  have hcut := hexp S.toList S.nodup_toList
    (by rw [Finset.length_toList, hScard]; exact hlo)
    (by rw [Finset.length_toList, hScard]; exact Nat.le_trans hhi h2T_le)
  exact Nat.le_trans (Nat.le_trans hcut hbw) (clauseWidth_le_dagStepsWidth hst)

/-- **Unconditional Tseitin `RandRes` Width & Exponential Size Lower Bound
(`randRes_tseitin_exp_lb`):**
For any connected `TseitinGraph G` (`3 ≤ G.numV`, max degree `≤ D`, odd `charge`, balanced-cut
expansion `E_exp`) and any `π : RandResProof (tseitinCNF G charge) S w errNum errDen` with
`π.AuxWidthLe wAux`, `wAux < E_exp`, and `3 * errNum * 2 ^ wAux < errDen`:
1. `E_exp ≤ w`, and
2. `2 ^ ((E_exp - max D wAux) ^ 2 / (8 * G.numE)) ≤ S`. -/
theorem randRes_tseitin_exp_lb (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hodd : totalCharge G charge = true) (hV : 3 ≤ G.numV)
    (D E_exp : Nat) (hdeg : ∀ v, (incEdges G v).length ≤ D)
    (hexp : ∀ S : List (Fin G.numV), S.Nodup → G.numV / 3 < S.length →
      S.length ≤ 2 * G.numV / 3 → E_exp ≤ (cutEdges G S).length)
    {S w wAux errNum errDen : Nat}
    (π : RandResProof (tseitinCNF G charge) S w errNum errDen)
    (hwAux : π.AuxWidthLe wAux) (hwLt : wAux < E_exp)
    (herr : 3 * errNum * 2 ^ wAux < errDen) :
    E_exp ≤ w ∧ 2 ^ ((E_exp - max D wAux) ^ 2 / (8 * G.numE)) ≤ S := by
  classical
  let v0 : Fin G.numV := ⟨0, by omega⟩
  let M := (tseitinSol G charge v0).card
  have hM_pos : 0 < M := Finset.card_pos.mpr (tseitinSol_nonempty G charge hconn v0)
  let μ : List (Assignment G.numE) :=
    (List.finRange G.numV).flatMap fun v => (tseitinSol G charge v).toList
  have hμ_len : μ.length = G.numV * M := by
    have hgen : ∀ (vs : List (Fin G.numV)),
        (vs.flatMap fun v => (tseitinSol G charge v).toList).length = vs.length * M := by
      intro vs
      induction vs with
      | nil => simp
      | cons v vt ih =>
          simp only [List.flatMap_cons, List.length_append, Finset.length_toList, ih,
            List.length_cons, Nat.succ_mul]
          rw [tseitinSol_card_eq G charge hconn hodd v v0, Nat.add_comm]
    simpa [μ] using hgen (List.finRange G.numV)
  have hadv : ∀ B : CNF G.numE, cnfWidth B ≤ wAux →
      (μ.filter fun a => !CNF.eval B a).length * errDen ≤ errNum * μ.length →
      ∀ δ : DAGResProof (tseitinCNF G charge ++ B), E_exp ≤ δ.width := by
    intro B hBw hBerr δ
    let badCnt : Fin G.numV → Nat := fun v =>
      ((tseitinSol G charge v).filter fun a => !CNF.eval B a).card
    have hfilt_sum : (μ.filter fun a => !CNF.eval B a).length = ∑ v : Fin G.numV, badCnt v := by
      have hgen : ∀ (vs : List (Fin G.numV)),
          ((vs.flatMap fun v => (tseitinSol G charge v).toList).filter
            fun a => !CNF.eval B a).length = (vs.map badCnt).sum := by
        intro vs
        induction vs with
        | nil => simp
        | cons v vt ih =>
            simp only [List.flatMap_cons, List.filter_append, List.length_append, ih,
              List.map_cons, List.sum_cons]
            congr 1
            dsimp only [badCnt]
            -- Both are `Nodup` with the same membership!
            have h1 : (((tseitinSol G charge v).toList.filter fun a => !CNF.eval B a)).length ≤
                (((tseitinSol G charge v).filter fun a => !CNF.eval B a).toList).length := by
              refine nodup_length_le_of_subset _ _
                (List.Nodup.filter _ (tseitinSol G charge v).nodup_toList) fun a ha => ?_
              obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
              exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_toList.mp ha1, ha2⟩)
            have h2 : (((tseitinSol G charge v).filter fun a => !CNF.eval B a).toList).length ≤
                (((tseitinSol G charge v).toList.filter fun a => !CNF.eval B a)).length := by
              refine nodup_length_le_of_subset _ _ (Finset.nodup_toList _) fun a ha => ?_
              obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp ha)
              exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr ha1, ha2⟩
            rw [Finset.length_toList] at h1 h2
            omega
      rw [hgen (List.finRange G.numV)]
      have hfin : ((List.finRange G.numV).map badCnt).sum = ∑ v : Fin G.numV, badCnt v := by
        simpa [Finset.sum_map] using (List.sum_toFinset _ (List.nodup_finRange G.numV)).symm
      -- Simpler direct conversion via `Fin.sum_univ_def`:
      exact (Fin.sum_univ_def badCnt).symm
    let Bad : Finset (Fin G.numV) := Finset.univ.filter fun v => M ≤ 2 ^ wAux * badCnt v
    let Good : Finset (Fin G.numV) := Finset.univ \ Bad
    have hBad_bound : Bad.card * M * errDen ≤ 2 ^ wAux * (errNum * (G.numV * M)) := by
      have h1 : Bad.card * M ≤ 2 ^ wAux * ∑ v ∈ Bad, badCnt v := by
        calc Bad.card * M = ∑ _v ∈ Bad, M := by simp
          _ ≤ ∑ v ∈ Bad, 2 ^ wAux * badCnt v :=
              Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
          _ = 2 ^ wAux * ∑ v ∈ Bad, badCnt v := (Finset.mul_sum _ _ _).symm
      have h2 : ∑ v ∈ Bad, badCnt v ≤ ∑ v : Fin G.numV, badCnt v :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      calc Bad.card * M * errDen
          ≤ (2 ^ wAux * ∑ v ∈ Bad, badCnt v) * errDen := Nat.mul_le_mul_right errDen h1
        _ ≤ (2 ^ wAux * ∑ v : Fin G.numV, badCnt v) * errDen :=
            Nat.mul_le_mul_right errDen (Nat.mul_le_mul_left _ h2)
        _ = 2 ^ wAux * ((∑ v : Fin G.numV, badCnt v) * errDen) := by ac_rfl
        _ = 2 ^ wAux * ((μ.filter fun a => !CNF.eval B a).length * errDen) := by rw [hfilt_sum]
        _ ≤ 2 ^ wAux * (errNum * μ.length) := Nat.mul_le_mul_left _ hBerr
        _ = 2 ^ wAux * (errNum * (G.numV * M)) := by rw [hμ_len]
    have hBad_lt : 3 * Bad.card < G.numV := by
      have h1 : (3 * Bad.card) * (errDen * M) ≤ (3 * errNum * 2 ^ wAux) * G.numV * M := by
        calc (3 * Bad.card) * (errDen * M)
            = 3 * (Bad.card * M * errDen) := by ac_rfl
          _ ≤ 3 * (2 ^ wAux * (errNum * (G.numV * M))) := Nat.mul_le_mul_left 3 hBad_bound
          _ = (3 * errNum * 2 ^ wAux) * G.numV * M := by ac_rfl
      have h2 : (3 * errNum * 2 ^ wAux) * G.numV * M < errDen * G.numV * M := by
        have hVpos : 0 < G.numV := by omega
        exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right herr hVpos) hM_pos
      have h3 : (3 * Bad.card) * (errDen * M) < G.numV * (errDen * M) := by
        calc (3 * Bad.card) * (errDen * M)
            < errDen * G.numV * M := Nat.lt_of_le_of_lt h1 h2
          _ = G.numV * (errDen * M) := by ac_rfl
      exact Nat.lt_of_mul_lt_mul_right h3
    have hGood_card : G.numV / 3 < Good.card := by
      have hgc : Good.card = G.numV - Bad.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ Bad), Finset.card_univ, Fintype.card_fin]
      omega
    have hGood_sat : ∀ C ∈ B, ∀ v ∈ Good, ∀ a ∈ tseitinSol G charge v, Clause.eval C a = true := by
      intro C hCB v hvGood a haSol
      have hvNotBad : v ∉ Bad := (Finset.mem_sdiff.mp hvGood).2
      have hlt : 2 ^ wAux * badCnt v < M :=
        Nat.lt_of_not_ge fun hge => hvNotBad (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hge⟩)
      cases hCa : Clause.eval C a with
      | true => rfl
      | false =>
          exfalso
          have hdens := tseitin_clause_falsify_density G charge v C wAux
            (Nat.le_trans (clauseWidth_le_cnfWidth hCB) hBw) a haSol hCa
          rw [tseitinSol_card_eq G charge hconn hodd v v0] at hdens
          have hsub : ((tseitinSol G charge v).filter fun x => !Clause.eval C x).card ≤ badCnt v := by
            refine Finset.card_le_card fun x hx => ?_
            obtain ⟨hxSol, hxC⟩ := Finset.mem_filter.mp hx
            refine Finset.mem_filter.mpr ⟨hxSol, ?_⟩
            have hCx : Clause.eval C x = false := by
              cases h : Clause.eval C x with
              | false => rfl
              | true => rw [h] at hxC; cases hxC
            have hBx : CNF.eval B x = false := by
              cases hB : CNF.eval B x with
              | false => rfl
              | true =>
                  have := (CNF.eval_eq_true_iff B x).mp hB C hCB
                  rw [hCx] at this; cases this
            rw [hBx]; rfl
          have hle := Nat.le_trans hdens (Nat.mul_le_mul_left _ hsub)
          omega
    have hBmu : ∀ C ∈ B, tseitinMu G charge hodd C ≤ G.numV / 3 := fun C hCB =>
      tseitin_narrow_clause_mu_le G charge hodd E_exp hexp Good hGood_card C
        (Nat.lt_of_le_of_lt (Nat.le_trans (clauseWidth_le_cnfWidth hCB) hBw) hwLt)
        (hGood_sat C hCB)
    exact tseitin_plus_aux_width_lb G charge hconn hodd hV E_exp hexp B hBmu δ
  obtain ⟨hwLB, hszLB⟩ := randRes_width_size_tradeoff μ hadv π hwAux
  have hcwF : cnfWidth (tseitinCNF G charge) ≤ D := tseitinCNF_width_le G charge D hdeg
  have hmax : max (cnfWidth (tseitinCNF G charge)) wAux ≤ max D wAux :=
    Nat.max_le.mpr ⟨Nat.le_trans hcwF (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  have hsub : E_exp - max D wAux ≤ E_exp - max (cnfWidth (tseitinCNF G charge)) wAux :=
    Nat.sub_le_sub_left hmax E_exp
  have hpow : 2 ^ ((E_exp - max D wAux) ^ 2 / (8 * G.numE)) ≤
      2 ^ ((E_exp - max (cnfWidth (tseitinCNF G charge)) wAux) ^ 2 / (8 * G.numE)) :=
    Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.pow_le_pow_left hsub 2))
  exact ⟨hwLB, Nat.le_trans hpow hszLB⟩

private theorem mem_simpleGraphEdges_iff {n : Nat}
    (G : PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n) (p : Fin n × Fin n) :
    p ∈ simpleGraphEdges G ↔ p.1.val < p.2.val ∧ G.adj p.1 p.2 = true := by
  simp only [simpleGraphEdges, List.mem_filter, List.mem_flatMap, List.mem_map,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨p.1, List.mem_finRange p.1, p.2, List.mem_finRange p.2, Prod.eta p⟩, h1, h2⟩

private theorem local_simpleGraphToTseitin_connected {n : Nat}
    (G : PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n)
    (hconn : PNP.GraphOrderingPrincipleCore.GraphConnected G) :
    IsConnected (simpleGraphToTseitin G) := by
  intro (u : Fin n) (v : Fin n)
  have hreach := hconn u v
  induction hreach with
  | refl _ => exact .nil _
  | @step a b c _ hadj _ ih =>
      have hne : a ≠ b := fun heq => by
        subst heq; have hir := G.irrefl a; rw [hir] at hadj; cases hadj
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · obtain ⟨idx, hlt_len, hidx⟩ :=
          List.mem_iff_getElem.mp ((mem_simpleGraphEdges_iff G (a, b)).mpr ⟨hlt, hadj⟩)
        exact .step ⟨idx, hlt_len⟩ (Or.inl hidx) ih
      · have hadj' : G.adj b a = true := by rw [G.symm]; exact hadj
        obtain ⟨idx, hlt_len, hidx⟩ :=
          List.mem_iff_getElem.mp ((mem_simpleGraphEdges_iff G (b, a)).mpr ⟨hgt, hadj'⟩)
        exact .step ⟨idx, hlt_len⟩ (Or.inr hidx) ih

private theorem local_length_filterMap_le {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.filterMap f).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      dsimp only [List.filterMap]
      cases f x <;> simp [List.length_cons] <;> omega

private theorem local_simpleGraphToTseitin_cutEdges_ge_extNbrs {n : Nat}
    (G : PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n) (U : List (Fin n)) :
    (extNbrs G U).length ≤ (cutEdges (simpleGraphToTseitin G) U).length := by
  let ext := extNbrs G U
  let cut := cutEdges (simpleGraphToTseitin G) U
  have hnd_ext : ext.Nodup := (List.nodup_finRange n).filter _
  let outerVert : Fin (simpleGraphToTseitin G).numE → Option (Fin n) := fun e =>
    let p1 : Fin n := ((simpleGraphToTseitin G).endpoints e).1
    let p2 : Fin n := ((simpleGraphToTseitin G).endpoints e).2
    if !memBool p1 U then some p1 else if !memBool p2 U then some p2 else none
  have hsub : ∀ w ∈ ext, w ∈ cut.filterMap outerVert := by
    intro w hw
    obtain ⟨hw_nU, u, huU, hadj⟩ :=
      (PNP.GraphOrderingPrincipleCore.mem_extNbrs_iff G U w).mp hw
    have hne : u ≠ w := fun heq => hw_nU (heq ▸ huU)
    have hex_e : ∃ e : Fin (simpleGraphToTseitin G).numE,
        ((simpleGraphToTseitin G).endpoints e = (u, w) ∨
         (simpleGraphToTseitin G).endpoints e = (w, u)) := by
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · obtain ⟨idx, hlt_len, hidx⟩ :=
          List.mem_iff_getElem.mp ((mem_simpleGraphEdges_iff G (u, w)).mpr ⟨hlt, hadj⟩)
        exact ⟨⟨idx, hlt_len⟩, Or.inl hidx⟩
      · have hadj' : G.adj w u = true := by rw [G.symm]; exact hadj
        obtain ⟨idx, hlt_len, hidx⟩ :=
          List.mem_iff_getElem.mp ((mem_simpleGraphEdges_iff G (w, u)).mpr ⟨hgt, hadj'⟩)
        exact ⟨⟨idx, hlt_len⟩, Or.inr hidx⟩
    obtain ⟨e, hep⟩ := hex_e
    have hmb_iff : ∀ v : Fin n, memBool v U = true ↔ v ∈ U := fun v => by
      dsimp only [memBool]
      constructor
      · intro h; obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp h
        rw [of_decide_eq_true heq]; exact hy
      · intro hv; exact List.any_eq_true.mpr ⟨v, hv, decide_eq_true rfl⟩
    have hu_t : memBool u U = true := (hmb_iff u).mpr huU
    have hw_f : memBool w U = false := by
      cases h : memBool w U with
      | false => rfl
      | true => exact False.elim (hw_nU ((hmb_iff w).mp h))
    have he_cut : e ∈ cut := by
      dsimp only [cut, cutEdges]
      refine List.mem_filter.mpr ⟨List.mem_finRange e, ?_⟩
      rcases hep with h | h
      · rw [h]; change (memBool u U ^^ memBool w U) = true; rw [hu_t, hw_f]; rfl
      · rw [h]; change (memBool w U ^^ memBool u U) = true; rw [hw_f, hu_t]; rfl
    have hout : outerVert e = some w := by
      simp only [outerVert]
      rcases hep with h | h <;> (rw [h]; dsimp only; rw [hu_t, hw_f]; rfl)
    exact List.mem_filterMap.mpr ⟨e, he_cut, hout⟩
  exact Nat.le_trans (nodup_length_le_of_subset ext (cut.filterMap outerVert) hnd_ext hsub)
    (local_length_filterMap_le outerVert cut)

private theorem list_length_filter_add_not {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xt ih =>
      rw [List.filter_cons, List.filter_cons, List.length_cons]
      cases p x <;> simp [List.length_cons] <;> omega

/-- **Explicit MGT Expander Tseitin `2 ^ Ω(n)` `RandRes` Lower Bound
(`randRes_explicit_mgt_tseitin_exp_lb`):**
On `G := simpleGraphToTseitin (explicitMGTGraph n)` (`n ≥ 64`, max degree `≤ 22`, `G.numE ≤ 22 * n`,
expansion `≥ n / 93`), every `RandResProof (tseitinCNF G charge) S w errNum errDen` with
`AuxWidthLe wAux`, `wAux < n / 93`, and `3 * errNum * 2 ^ wAux < errDen` satisfies
`n / 93 ≤ w` and `2 ^ ((n / 93 - max 22 wAux) ^ 2 / (176 * n)) ≤ S`. -/
theorem randRes_explicit_mgt_tseitin_exp_lb (n : Nat) (hn : 64 ≤ n)
    (charge : Fin (simpleGraphToTseitin (explicitMGTGraph n)).numV → Bool)
    (hodd : totalCharge (simpleGraphToTseitin (explicitMGTGraph n)) charge = true)
    {S w wAux errNum errDen : Nat}
    (π : RandResProof (tseitinCNF (simpleGraphToTseitin (explicitMGTGraph n)) charge)
      S w errNum errDen)
    (hwAux : π.AuxWidthLe wAux) (hwLt : wAux < n / 93)
    (herr : 3 * errNum * 2 ^ wAux < errDen) :
    n / 93 ≤ w ∧ 2 ^ ((n / 93 - max 22 wAux) ^ 2 / (176 * n)) ≤ S := by
  let G := simpleGraphToTseitin (explicitMGTGraph n)
  have hdeg : ∀ v, (incEdges G v).length ≤ 22 :=
    (explicit_mgt_tseitin_dagRes_exp_lb n hn charge hodd).1
  have hnumE : G.numE ≤ 22 * n :=
    (explicit_mgt_tseitin_dagRes_exp_lb n hn charge hodd).2.1
  have hconn : IsConnected G :=
    local_simpleGraphToTseitin_connected (explicitMGTGraph n)
      (explicitMGTGraph_connected n (by omega))
  have hV : 3 ≤ G.numV := by change 3 ≤ n; omega
  have hexp_vtx := explicitMGTGraph_vertexExpander n hn
  have hexp : ∀ S : List (Fin G.numV), S.Nodup → G.numV / 3 < S.length →
      S.length ≤ 2 * G.numV / 3 → n / 93 ≤ (cutEdges G S).length := by
    intro S hS_nd hlo hhi
    let S' : List (Fin n) := S
    have hS'_nd : S'.Nodup := hS_nd
    have hlo' : n / 3 < S'.length := hlo
    have hhi' : S'.length ≤ 2 * n / 3 := hhi
    by_cases hhalf : S'.length ≤ n / 2
    · have hex : S'.length ≤ 31 * (extNbrs (explicitMGTGraph n) S').length :=
        hexp_vtx S' hS'_nd (by omega) hhalf
      have hcut : (extNbrs (explicitMGTGraph n) S').length ≤ (cutEdges G S).length :=
        local_simpleGraphToTseitin_cutEdges_ge_extNbrs (explicitMGTGraph n) S'
      have h93 : n / 3 ≤ 31 * (cutEdges G S).length := by omega
      have hdiv := Nat.div_le_div_right (c := 31) h93
      rw [Nat.mul_div_right _ (by decide), Nat.div_div_eq_div_mul] at hdiv
      exact hdiv
    · let Sc : List (Fin n) := (List.finRange n).filter fun v => !memBool v S'
      have hSc_nd : Sc.Nodup := (List.nodup_finRange n).filter _
      have hSc_len : Sc.length + S'.length = n := by
        have hpart : ((List.finRange n).filter fun v => memBool v S').length + Sc.length = n := by
          have hsum := list_length_filter_add_not (List.finRange n) (fun v => memBool v S')
          rw [List.length_finRange] at hsum
          exact hsum
        have hfilt_eq : ((List.finRange n).filter fun v => memBool v S').length = S'.length := by
          have h1 : ((List.finRange n).filter fun v => memBool v S').length ≤ S'.length :=
            nodup_length_le_of_subset _ _ (List.Nodup.filter _ (List.nodup_finRange n)) fun x hx =>
              by
                obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp (List.mem_filter.mp hx).2
                rw [of_decide_eq_true heq]; exact hy
          have h2 : S'.length ≤ ((List.finRange n).filter fun v => memBool v S').length :=
            nodup_length_le_of_subset _ _ hS'_nd fun x hx =>
              List.mem_filter.mpr ⟨List.mem_finRange x,
                List.any_eq_true.mpr ⟨x, hx, decide_eq_true rfl⟩⟩
          omega
        omega
      have hex : Sc.length ≤ 31 * (extNbrs (explicitMGTGraph n) Sc).length :=
        hexp_vtx Sc hSc_nd (by omega) (by omega)
      have hcut_c : (extNbrs (explicitMGTGraph n) Sc).length ≤ (cutEdges G Sc).length :=
        local_simpleGraphToTseitin_cutEdges_ge_extNbrs (explicitMGTGraph n) Sc
      have hcut_eq : (cutEdges G Sc).length = (cutEdges G S).length := by
        have hflip : ∀ v : Fin G.numV, memBool v Sc = !memBool v S := fun v => by
          cases hv : memBool v S with
          | true =>
              cases hc : memBool v Sc with
              | false => rfl
              | true =>
                  obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp hc
                  rw [of_decide_eq_true heq] at hv
                  have hy' := (List.mem_filter.mp hy).2
                  change (!memBool y S) = true at hy'
                  rw [hv] at hy'; cases hy'
          | false =>
              have hmem : v ∈ Sc := List.mem_filter.mpr ⟨List.mem_finRange v, by
                change (!memBool v S) = true; rw [hv]; rfl⟩
              exact List.any_eq_true.mpr ⟨v, hmem, decide_eq_true rfl⟩
        have hsub1 : ∀ e ∈ cutEdges G Sc, e ∈ cutEdges G S := by
          intro e he
          dsimp only [cutEdges] at he ⊢
          have hf := (List.mem_filter.mp he).2
          refine List.mem_filter.mpr ⟨List.mem_finRange e, ?_⟩
          rw [hflip, hflip] at hf
          cases h1 : memBool (G.endpoints e).1 S <;> cases h2 : memBool (G.endpoints e).2 S <;>
            simp_all
        have hsub2 : ∀ e ∈ cutEdges G S, e ∈ cutEdges G Sc := by
          intro e he
          dsimp only [cutEdges] at he ⊢
          have hf := (List.mem_filter.mp he).2
          refine List.mem_filter.mpr ⟨List.mem_finRange e, ?_⟩
          rw [hflip, hflip]
          cases h1 : memBool (G.endpoints e).1 S <;> cases h2 : memBool (G.endpoints e).2 S <;>
            simp_all
        have h1 : (cutEdges G Sc).length ≤ (cutEdges G S).length :=
          nodup_length_le_of_subset _ _ (List.Nodup.filter _ (List.nodup_finRange _)) hsub1
        have h2 : (cutEdges G S).length ≤ (cutEdges G Sc).length :=
          nodup_length_le_of_subset _ _ (List.Nodup.filter _ (List.nodup_finRange _)) hsub2
        omega
      have h93 : n / 3 ≤ 31 * (cutEdges G S).length := by omega
      have hdiv := Nat.div_le_div_right (c := 31) h93
      rw [Nat.mul_div_right _ (by decide), Nat.div_div_eq_div_mul] at hdiv
      exact hdiv
  obtain ⟨hwLB, hszLB⟩ :=
    randRes_tseitin_exp_lb G charge hconn hodd hV 22 (n / 93) hdeg hexp π hwAux hwLt herr
  refine ⟨hwLB, Nat.le_trans ?_ hszLB⟩
  have h8e : 8 * G.numE ≤ 176 * n := by omega
  by_cases hE0 : G.numE = 0
  · have hno : 0 < G.numE := by
      let half : List (Fin G.numV) := (List.finRange n).take (n / 2)
      have hnd : half.Nodup := (List.nodup_finRange n).sublist (List.take_sublist _ _)
      have hlen : half.length = n / 2 := by
        change ((List.finRange n).take (n / 2)).length = n / 2
        rw [List.length_take, List.length_finRange]; omega
      have hc := hexp half hnd (by change n / 3 < half.length; omega)
        (by change half.length ≤ 2 * n / 3; omega)
      have hle : (cutEdges G half).length ≤ (List.finRange G.numE).length :=
        nodup_length_le_of_subset _ _ (List.Nodup.filter _ (List.nodup_finRange G.numE))
          (fun e _ => List.mem_finRange e)
      rw [List.length_finRange] at hle
      omega
    omega
  · apply Nat.pow_le_pow_right (by decide)
    exact Nat.div_le_div_left h8e (by omega)

/-- **4D-Grid Tseitin `2 ^ Ω(√N)` `RandRes` Lower Bound (`randRes_grid4_tseitin_exp_lb`):**
On `gridTseitinCNF m hm` (`N = m ^ 4` vertices, max degree `≤ 8`, expansion `≥ m ^ 3 / 9`),
every `RandResProof` with `AuxWidthLe wAux`, `wAux < m ^ 3 / 9`, and
`3 * errNum * 2 ^ wAux < errDen` satisfies `m ^ 3 / 9 ≤ w` and
`2 ^ ((m ^ 3 / 9 - max 8 wAux) ^ 2 / (32 * m ^ 4)) ≤ S`. -/
theorem randRes_grid4_tseitin_exp_lb (m : Nat) (hm : 2 ≤ m)
    {S w wAux errNum errDen : Nat}
    (π : RandResProof (gridTseitinCNF m hm) S w errNum errDen)
    (hwAux : π.AuxWidthLe wAux) (hwLt : wAux < m ^ 3 / 9)
    (herr : 3 * errNum * 2 ^ wAux < errDen) :
    m ^ 3 / 9 ≤ w ∧ 2 ^ ((m ^ 3 / 9 - max 8 wAux) ^ 2 / (32 * m ^ 4)) ≤ S := by
  let G := grid4Graph m hm
  have hV : 3 ≤ G.numV := by
    change 3 ≤ m ^ 4
    calc 3 ≤ 2 ^ 4 := by decide
      _ ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
  obtain ⟨hwLB, hszLB⟩ := randRes_tseitin_exp_lb G (grid4OddCharge m hm)
    (grid4Graph_connected m hm) (grid4OddCharge_total m hm) hV 8 (m ^ 3 / 9)
    (grid4_maxDeg_le_8 m hm) (grid4_expansion m hm) π hwAux hwLt herr
  refine ⟨hwLB, Nat.le_trans ?_ hszLB⟩
  have hEpos : 0 < G.numE := by
    change 0 < 4 * (m * (m * (m * (m - 1))))
    have : 0 < m - 1 := by omega
    positivity
  have hEle : 8 * G.numE ≤ 32 * m ^ 4 := by
    change 8 * (4 * (m * (m * (m * (m - 1))))) ≤ 32 * m ^ 4
    have hsub : m - 1 ≤ m := Nat.sub_le m 1
    have h1 : m * (m * (m * (m - 1))) ≤ m * (m * (m * m)) :=
      Nat.mul_le_mul_left m (Nat.mul_le_mul_left m (Nat.mul_le_mul_left m hsub))
    have h2 : m * (m * (m * m)) = m ^ 4 := by ring
    omega
  exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left hEle (by omega))

/-! ## Section 3: Unconditional `PHP_n` Exponential `RandRes` Lower Bounds -/

/-- Near-bijection assignment on `phpCNF n` encoded by a permutation `p : Equiv.Perm (Fin (n + 1))`:
pigeon `i` goes to hole `j` iff `(p i).val = j.val`, leaving `p.symm ⟨n, _⟩` unmapped. -/
def permAssign (n : Nat) (p : Equiv.Perm (Fin (n + 1))) : Assignment ((n + 1) * n) :=
  fun v =>
    if hn : 0 < n then
      decide ((p (decodeWphpPigeon hn v)).val = (decodeWphpHole hn v).val)
    else false

/-- Evaluate `permAssign n p` directly at `phpVar n i j`. -/
theorem permAssign_phpVar {n : Nat} (p : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) (j : Fin n) :
    permAssign n p (phpVar n i j) = decide ((p i).val = j.val) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  dsimp only [permAssign]
  simp only [hn, ↓reduceDIte]
  have hv : phpVar n i j = wphpVar (n + 1) n i j := rfl
  rw [hv, decodeWphpPigeon_wphpVar hn i j, decodeWphpHole_wphpVar hn i j]

/-- The unique unmapped pigeon of permutation `p : Equiv.Perm (Fin (n + 1))`. -/
def unmappedPigeon (n : Nat) (p : Equiv.Perm (Fin (n + 1))) : Fin (n + 1) :=
  p.symm ⟨n, Nat.lt_succ_self n⟩

/-- All permutations in `Equiv.Perm (Fin (n + 1))` leaving pigeon `i₀` unmapped. -/
noncomputable def phpPermsAt (n : Nat) (i₀ : Fin (n + 1)) :
    Finset (Equiv.Perm (Fin (n + 1))) := by
  classical
  exact Finset.univ.filter fun p => unmappedPigeon n p = i₀

/-- Every `phpPermsAt n i₀` has exact cardinality `n!`. -/
theorem phpPermsAt_card (n : Nat) (i₀ : Fin (n + 1)) :
    (phpPermsAt n i₀).card = Nat.factorial n := by
  classical
  -- Bijection with `Equiv.Perm (Fin n)` via swapping `i₀` with `⟨n, _⟩`!
  let sw : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₀ ⟨n, Nat.lt_succ_self n⟩
  have hcard_eq : (phpPermsAt n i₀).card = (phpPermsAt n ⟨n, Nat.lt_succ_self n⟩).card := by
    refine Finset.card_bij (fun p _ => p * sw) ?_ ?_ ?_
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [unmappedPigeon] at hp' ⊢
      change sw.symm (p.symm ⟨n, Nat.lt_succ_self n⟩) = ⟨n, Nat.lt_succ_self n⟩
      rw [hp', Equiv.symm_swap]
      exact Equiv.swap_apply_left i₀ ⟨n, Nat.lt_succ_self n⟩
    · intro p₁ _ p₂ _ heq
      exact mul_right_cancel heq
    · intro q hq
      have hq' := (Finset.mem_filter.mp hq).2
      refine ⟨q * sw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp only [unmappedPigeon] at hq' ⊢
        change sw.symm (q.symm ⟨n, Nat.lt_succ_self n⟩) = i₀
        rw [hq', Equiv.symm_swap]
        exact Equiv.swap_apply_right i₀ ⟨n, Nat.lt_succ_self n⟩
      · rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  rw [hcard_eq]
  -- Now `phpPermsAt n ⟨n, _⟩` is `{ p | p ⟨n, _⟩ = ⟨n, _⟩ }`, in bijection with `Equiv.Perm (Fin n)`!
  have hbij : (phpPermsAt n ⟨n, Nat.lt_succ_self n⟩).card = Fintype.card (Equiv.Perm (Fin n)) := by
    let emb : Equiv.Perm (Fin n) → Equiv.Perm (Fin (n + 1)) := fun q =>
      { toFun := fun x => if hx : x.val < n then ⟨(q ⟨x.val, hx⟩).val, Nat.lt_succ_of_lt (q _).isLt⟩
          else ⟨n, Nat.lt_succ_self n⟩
        invFun := fun x => if hx : x.val < n then ⟨(q.symm ⟨x.val, hx⟩).val, Nat.lt_succ_of_lt (q.symm _).isLt⟩
          else ⟨n, Nat.lt_succ_self n⟩
        left_inv := fun x => by
          apply Fin.ext
          by_cases hx : x.val < n
          · simp [hx, (q ⟨x.val, hx⟩).isLt]
          · have hxn : x.val = n := by omega
            simp [hx, hxn]
        right_inv := fun x => by
          apply Fin.ext
          by_cases hx : x.val < n
          · simp [hx, (q.symm ⟨x.val, hx⟩).isLt]
          · have hxn : x.val = n := by omega
            simp [hx, hxn] }
    symm
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun q _ => emb q) ?_ ?_ ?_
    · intro q _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [unmappedPigeon, emb]
      apply Fin.ext; simp
    · intro q₁ _ q₂ _ heq
      ext x
      have hx := congrArg (fun (f : Equiv.Perm (Fin (n + 1))) => (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val) heq
      dsimp only [emb] at hx
      simpa [x.isLt] using hx
    · intro p hp
      have hpn : p ⟨n, Nat.lt_succ_self n⟩ = ⟨n, Nat.lt_succ_self n⟩ := by
        have h := (Finset.mem_filter.mp hp).2
        dsimp only [unmappedPigeon] at h
        exact (Equiv.symm_apply_eq p).mp h |>.symm
      have hlt_map : ∀ (x : Fin n), (p ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < n := by
        intro x
        have hne : p ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro heq
          have h2 : (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ :=
            p.injective (heq.trans hpn.symm)
          have hval : x.val = n := congrArg Fin.val h2
          have hxlt := x.isLt; omega
        have := (p ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt
        have : (p ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ n := fun h => hne (Fin.ext h)
        omega
      have hlt_inv : ∀ (x : Fin n), (p.symm ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < n := by
        intro x
        have hne : p.symm ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro heq
          have := congrArg p heq
          rw [Equiv.apply_symm_apply, hpn] at this
          have hval : x.val = n := congrArg Fin.val this
          have hxlt := x.isLt; omega
        have := (p.symm ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt
        have : (p.symm ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ n := fun h => hne (Fin.ext h)
        omega
      let q : Equiv.Perm (Fin n) :=
        { toFun := fun x => ⟨(p ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, hlt_map x⟩
          invFun := fun x => ⟨(p.symm ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, hlt_inv x⟩
          left_inv := fun x => by
            apply Fin.ext; dsimp only
            have := p.symm_apply_apply ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
            exact congrArg Fin.val this
          right_inv := fun x => by
            apply Fin.ext; dsimp only
            have := p.apply_symm_apply ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
            exact congrArg Fin.val this }
      refine ⟨q, Finset.mem_univ q, ?_⟩
      ext x
      dsimp only [emb, q]
      by_cases hx : x.val < n
      · simp [hx]
      · have hxn : x = ⟨n, Nat.lt_succ_self n⟩ := by
          apply Fin.ext; dsimp only; have := x.isLt; omega
        subst hxn; simp [hpn]
  rw [hbij, Fintype.card_perm, Fintype.card_fin]

/-- Simple factorial ratio bound: `n! ≤ n ^ k * (n - k)!` for all `k ≤ n`. -/
private theorem factorial_le_pow_mul_sub (n : Nat) :
    ∀ k, k ≤ n → Nat.factorial n ≤ n ^ k * Nat.factorial (n - k)
  | 0, _ => by simp
  | k + 1, hk => by
      have ih := factorial_le_pow_mul_sub n k (by omega)
      have hstep : Nat.factorial (n - k) = (n - k) * Nat.factorial (n - (k + 1)) := by
        have hpos : n - k = (n - (k + 1)) + 1 := by omega
        rw [hpos, Nat.factorial_succ]
      have hle1 : n - k ≤ n := Nat.sub_le n k
      calc Nat.factorial n
          ≤ n ^ k * Nat.factorial (n - k) := ih
        _ = n ^ k * ((n - k) * Nat.factorial (n - (k + 1))) := by rw [hstep]
        _ ≤ n ^ k * (n * Nat.factorial (n - (k + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle1)
        _ = n ^ (k + 1) * Nat.factorial (n - (k + 1)) := by ring

/-- **Permutation Coset Density Lemma (`php_perm_coset_density`):**
If a clause `C` of width `≤ wAux` is falsified by some permutation `p₀ ∈ phpPermsAt n i₀`,
then `n! ≤ n ^ wAux * ((phpPermsAt n i₀).filter fun p => !Clause.eval C (permAssign n p)).card`. -/
theorem php_perm_coset_density (n : Nat) (hn : 1 ≤ n) (i₀ : Fin (n + 1))
    (C : Clause ((n + 1) * n)) (wAux : Nat) (hw : clauseWidth C ≤ wAux) (hwle : wAux ≤ n)
    (p₀ : Equiv.Perm (Fin (n + 1))) (hp₀ : p₀ ∈ phpPermsAt n i₀)
    (hf : Clause.eval C (permAssign n p₀) = false) :
    Nat.factorial n ≤
      n ^ wAux * ((phpPermsAt n i₀).filter fun p => !Clause.eval C (permAssign n p)).card := by
  classical
  have hn_pos : 0 < n := by omega
  let pigList : List (Fin (n + 1)) := (dedupLits C).map (fun l => decodeWphpPigeon hn_pos l.var)
  let fixedSet : Finset (Fin (n + 1)) := pigList.toFinset ∪ {i₀}
  have hfixed_card : fixedSet.card ≤ wAux + 1 := by
    calc fixedSet.card ≤ pigList.toFinset.card + ({i₀} : Finset (Fin (n + 1))).card :=
          Finset.card_union_le _ _
      _ ≤ pigList.length + 1 := Nat.add_le_add_right (List.toFinset_card_le pigList) 1
      _ = clauseWidth C + 1 := by simp [pigList, clauseWidth]
      _ ≤ wAux + 1 := Nat.add_le_add_right hw 1
  -- Every permutation `p` agreeing with `p₀` on `fixedSet` belongs to `phpPermsAt n i₀` and
  -- agrees with `p₀` on every variable in `C`, hence falsifies `C`.
  let agreeSet := (phpPermsAt n i₀).filter fun p => ∀ x ∈ fixedSet, p x = p₀ x
  have hagree_sub : agreeSet ⊆ (phpPermsAt n i₀).filter fun p => !Clause.eval C (permAssign n p) := by
    intro p hp
    obtain ⟨hpAt, hEq⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpAt, ?_⟩
    have hCEq : Clause.eval C (permAssign n p) = Clause.eval C (permAssign n p₀) := by
      have hlit : ∀ l ∈ C, Lit.eval l (permAssign n p) = Lit.eval l (permAssign n p₀) := by
        intro l hl
        have hmem : decodeWphpPigeon hn_pos l.var ∈ fixedSet :=
          Finset.mem_union_left _ (List.mem_toFinset.mpr
            (List.mem_map.mpr ⟨l, mem_dedupLits.mpr hl, rfl⟩))
        have hpx := hEq _ hmem
        dsimp only [Lit.eval, permAssign]
        simp only [hn_pos, ↓reduceDIte, hpx]
      have hgen : ∀ (cs : Clause ((n + 1) * n)),
          (∀ l ∈ cs, Lit.eval l (permAssign n p) = Lit.eval l (permAssign n p₀)) →
          Clause.eval cs (permAssign n p) = Clause.eval cs (permAssign n p₀) := by
        intro cs; induction cs with
        | nil => intro _; rfl
        | cons l ls ih =>
            intro h; rw [Clause.eval_cons, Clause.eval_cons, h l List.mem_cons_self,
              ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
      exact hgen C hlit
    rw [hCEq, hf]; rfl
  -- Count `agreeSet`: it is in bijection with `Equiv.Perm { x : Fin (n + 1) // x ∉ fixedSet }`!
  let remType := { x : Fin (n + 1) // x ∉ fixedSet }
  have hrem_card : Fintype.card remType = (n + 1) - fixedSet.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hcard_agree : Fintype.card (Equiv.Perm remType) ≤ agreeSet.card := by
    let liftPerm : Equiv.Perm remType → Equiv.Perm (Fin (n + 1)) := fun q =>
      p₀ *
      { toFun := fun x => if hx : x ∈ fixedSet then x else (q ⟨x, hx⟩).val
        invFun := fun x => if hx : x ∈ fixedSet then x else (q.symm ⟨x, hx⟩).val
        left_inv := fun x => by
          by_cases hx : x ∈ fixedSet
          · simp [hx]
          · simp [hx, (q ⟨x, hx⟩).property]
        right_inv := fun x => by
          by_cases hx : x ∈ fixedSet
          · simp [hx]
          · simp [hx, (q.symm ⟨x, hx⟩).property] }
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn liftPerm ?_ ?_
    · intro q _
      have hi0_in : i₀ ∈ fixedSet := Finset.mem_union_right _ (Finset.mem_singleton_self i₀)
      have hfix_q : ∀ x ∈ fixedSet, liftPerm q x = p₀ x := fun x hx => by
        dsimp only [liftPerm, Equiv.Perm.mul_apply]; simp [hx]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hfix_q⟩
      have hp0_i0 : p₀ i₀ = ⟨n, Nat.lt_succ_self n⟩ := by
        have h := (Finset.mem_filter.mp hp₀).2
        dsimp only [unmappedPigeon] at h
        exact ((Equiv.symm_apply_eq p₀).mp h).symm
      dsimp only [unmappedPigeon]
      rw [Equiv.symm_apply_eq]
      exact (hfix_q i₀ hi0_in).trans hp0_i0 |>.symm
    · intro q₁ _ q₂ _ heq
      have hcancel := mul_left_cancel heq
      ext ⟨x, hx⟩
      have hval := congrArg (fun f : Equiv.Perm (Fin (n + 1)) => f x) hcancel
      exact congrArg Fin.val (by simpa [hx] using hval)
  have hfac_le : Nat.factorial (n - wAux) ≤ agreeSet.card := by
    rw [Fintype.card_perm, hrem_card] at hcard_agree
    have hle_sub : n - wAux ≤ (n + 1) - fixedSet.card := by omega
    exact Nat.le_trans (Nat.factorial_le hle_sub) hcard_agree
  calc Nat.factorial n
      ≤ n ^ wAux * Nat.factorial (n - wAux) := factorial_le_pow_mul_sub n wAux hwle
    _ ≤ n ^ wAux * agreeSet.card := Nat.mul_le_mul_left _ hfac_le
    _ ≤ n ^ wAux * ((phpPermsAt n i₀).filter fun p => !Clause.eval C (permAssign n p)).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hagree_sub)

/-- Avoiding `< r` forbidden edges in `K_{r + 1, r}`: there always exists an injection
`Fin r ↪ Fin (r + 1)` avoiding any forbidden relation `forb : Fin (r + 1) → Fin r → Bool` with
strictly fewer than `r` forbidden pairs! -/
private theorem exists_matching_avoiding_edges :
    ∀ (r : Nat) (forb : Fin (r + 1) → Fin r → Bool),
      ((Finset.univ : Finset (Fin (r + 1) × Fin r)).filter fun ij => forb ij.1 ij.2).card < r →
      ∃ f : Fin r → Fin (r + 1), Function.Injective f ∧ ∀ j : Fin r, forb (f j) j = false := by
  intro r
  induction r with
  | zero =>
      intro _ hlt; cases hlt
  | succ r' ih =>
      intro forb hlt
      classical
      let F := (Finset.univ : Finset (Fin (r' + 2) × Fin (r' + 1))).filter fun ij => forb ij.1 ij.2
      by_cases hF0 : F.card = 0
      · refine ⟨fun j => ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩,
          fun a b h => Fin.ext (by simpa using congrArg Fin.val h), fun j => ?_⟩
        cases hfj : forb ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ j with
        | false => rfl
        | true =>
            exfalso
            have hmem : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, j) ∈ F :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfj⟩
            have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
            omega
      · obtain ⟨⟨i1, j1⟩, h1⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hF0)
        have h1_forb : forb i1 j1 = true := (Finset.mem_filter.mp h1).2
        -- Pick a pigeon `iStar` NOT forbidden from `j1` (at most `r'` pigeons are forbidden from `j1`
        -- out of `r' + 2` pigeons!).
        let badAtJ1 := (Finset.univ : Finset (Fin (r' + 2))).filter fun i => forb i j1
        have hbad_le : badAtJ1.card ≤ F.card := by
          refine Finset.card_le_card_of_injOn (fun i => (i, j1)) ?_ (fun _ _ _ _ h => (Prod.mk.inj h).1)
          intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        have hex_good : ∃ iStar : Fin (r' + 2), forb iStar j1 = false := by
          by_contra hno
          have hall : badAtJ1 = Finset.univ := by
            ext i; simp only [badAtJ1, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            cases h : forb i j1 with
            | true => rfl
            | false => exact False.elim (hno ⟨i, h⟩)
          rw [hall, Finset.card_univ, Fintype.card_fin] at hbad_le
          have hFlt : F.card < r' + 1 := hlt
          omega
        obtain ⟨iStar, hiStar⟩ := hex_good
        cases r' with
        | zero =>
            refine ⟨fun _ => iStar, fun a b _ => Fin.ext (by omega), fun j => ?_⟩
            have hj : j = j1 := Fin.ext (by omega)
            rw [hj]; exact hiStar
        | succ r'' =>
            -- Remove `iStar` and `j1` via `Fin.succAbove` equivalences!
            let eP : Fin (r'' + 2) → Fin (r'' + 3) := iStar.succAbove
            let eH : Fin (r'' + 1) → Fin (r'' + 2) := j1.succAbove
            let forb' : Fin (r'' + 2) → Fin (r'' + 1) → Bool := fun i j => forb (eP i) (eH j)
            let F' := (Finset.univ : Finset (Fin (r'' + 2) × Fin (r'' + 1))).filter
              fun ij => forb' ij.1 ij.2
            have hF'_lt : F'.card < r'' + 1 := by
              have hle : F'.card + 1 ≤ F.card := by
                let img := F'.image fun ij => (eP ij.1, eH ij.2)
                have himg_card : img.card = F'.card := by
                  refine Finset.card_image_of_injective F' fun a b h => ?_
                  obtain ⟨h1', h2'⟩ := Prod.mk.inj h
                  exact Prod.ext (Fin.succAbove_right_injective h1') (Fin.succAbove_right_injective h2')
                have himg_sub : img ⊆ F.erase (i1, j1) := by
                  intro x hx
                  obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hx
                  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩⟩
                  intro heq
                  exact Fin.succAbove_ne j1 j (Prod.mk.inj heq).2
                have hcard_er := Finset.card_le_card himg_sub
                rw [himg_card, Finset.card_erase_of_mem h1] at hcard_er
                have hFpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨_, h1⟩
                omega
              have hFlt : F.card < r'' + 2 := hlt
              omega
            obtain ⟨f', hf'_inj, hf'_forb⟩ := ih forb' hF'_lt
            -- Combine `j1 ↦ iStar` and `eH j ↦ eP (f' j)`!
            -- Use `Fin.succAboveOrderEmb` / `Fin.exists_succAbove_eq` for cleanest inverse:
            have hsurj : ∀ j : Fin (r'' + 2), j ≠ j1 → ∃ j' : Fin (r'' + 1), eH j' = j :=
              fun j hne => Fin.exists_succAbove_eq hne
            let g : Fin (r'' + 2) → Fin (r'' + 3) := fun j =>
              if hj : j = j1 then iStar
              else eP (f' (Classical.choose (hsurj j hj)))
            refine ⟨g, ?_, ?_⟩
            · intro a b hab
              dsimp only [g] at hab
              split_ifs at hab with ha hb hb
              · rw [ha, hb]
              · exact False.elim (Fin.succAbove_ne iStar _ hab.symm)
              · exact False.elim (Fin.succAbove_ne iStar _ hab)
              · have h1' := hf'_inj (Fin.succAbove_right_injective hab)
                have ha' := Classical.choose_spec (hsurj a ha)
                have hb' := Classical.choose_spec (hsurj b hb)
                rw [← ha', ← hb', h1']
            · intro j
              dsimp only [g]
              split_ifs with hj
              · rw [hj]; exact hiStar
              · have hj' := Classical.choose_spec (hsurj j hj)
                have hres := hf'_forb (Classical.choose (hsurj j hj))
                dsimp only [forb'] at hres
                rwa [hj'] at hres

/-- A clause `C` is a syntactic tautology if some variable appears with both signs. -/
def isTautClause {N : Nat} (C : Clause N) : Prop :=
  ∃ v : Fin N, ⟨v, true⟩ ∈ C ∧ ⟨v, false⟩ ∈ C

/-- **Classification of Narrow Bijection-Valid Clauses (`php_narrow_clause_valid_on_bijections_iff`):**
Every clause `C : Clause ((n + 1) * n)` with `clauseWidth C < n` that is satisfied by EVERY
near-bijection `permAssign n p` (`p : Equiv.Perm (Fin (n + 1))`) is either:
1. a syntactic tautology, OR
2. a weakening of an injectivity clause of `phpCNF n`, OR
3. a weakening of a functionality clause of `pigeonFuncCNF n`. -/
theorem php_narrow_clause_valid_on_bijections_iff (n : Nat) (C : Clause ((n + 1) * n))
    (hCw : clauseWidth C < n)
    (hvalid : ∀ p : Equiv.Perm (Fin (n + 1)), Clause.eval C (permAssign n p) = true) :
    isTautClause C ∨
    (∃ (i₁ i₂ : Fin (n + 1)) (j : Fin n), i₁.val < i₂.val ∧
      ∀ lt ∈ phpInjectivityClause n i₁ i₂ j, lt ∈ C) ∨
    (∃ (i : Fin (n + 1)) (j₁ j₂ : Fin n), j₁.val < j₂.val ∧
      ∀ lt ∈ pigeonFuncClause n i j₁ j₂, lt ∈ C) := by
  classical
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hCw
  by_contra hno
  push Not at hno
  obtain ⟨hNotTaut, hNotInj, hNotFunc⟩ := hno
  -- Helper: no two distinct negative literals share a hole or a pigeon!
  have hneg_pigeon_inj : ∀ (i₁ i₂ : Fin (n + 1)) (j : Fin n),
      ⟨phpVar n i₁ j, false⟩ ∈ C → ⟨phpVar n i₂ j, false⟩ ∈ C → i₁ = i₂ := by
    intro i₁ i₂ j h1 h2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
    · obtain ⟨lt, hlt_mem, hlt_nin⟩ := hNotInj i₁ i₂ j hlt
      simp only [phpInjectivityClause, List.mem_cons, List.not_mem_nil, or_false] at hlt_mem
      rcases hlt_mem with rfl | rfl <;> contradiction
    · obtain ⟨lt, hlt_mem, hlt_nin⟩ := hNotInj i₂ i₁ j hgt
      simp only [phpInjectivityClause, List.mem_cons, List.not_mem_nil, or_false] at hlt_mem
      rcases hlt_mem with rfl | rfl <;> contradiction
  have hneg_hole_inj : ∀ (i : Fin (n + 1)) (j₁ j₂ : Fin n),
      ⟨phpVar n i j₁, false⟩ ∈ C → ⟨phpVar n i j₂, false⟩ ∈ C → j₁ = j₂ := by
    intro i j₁ j₂ h1 h2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
    · obtain ⟨lt, hlt_mem, hlt_nin⟩ := hNotFunc i j₁ j₂ hlt
      simp only [pigeonFuncClause, List.mem_cons, List.not_mem_nil, or_false] at hlt_mem
      rcases hlt_mem with rfl | rfl <;> contradiction
    · obtain ⟨lt, hlt_mem, hlt_nin⟩ := hNotFunc i j₂ j₁ hgt
      simp only [pigeonFuncClause, List.mem_cons, List.not_mem_nil, or_false] at hlt_mem
      rcases hlt_mem with rfl | rfl <;> contradiction
  -- Collect negative pairs `M` and positive pairs `F_pos`.
  let negLits : Finset (Lit ((n + 1) * n)) := (dedupLits C).toFinset.filter fun l => !l.sign
  let posLits : Finset (Lit ((n + 1) * n)) := (dedupLits C).toFinset.filter fun l => l.sign
  have hsum_card : negLits.card + posLits.card = clauseWidth C := by
    have hdisj : Disjoint negLits posLits := Finset.disjoint_left.mpr fun l h1 h2 => by
      have s1 := (Finset.mem_filter.mp h1).2
      have s2 := (Finset.mem_filter.mp h2).2
      rw [s2] at s1; cases s1
    have hunion : negLits ∪ posLits = (dedupLits C).toFinset := by
      ext l; simp only [Finset.mem_union, negLits, posLits, Finset.mem_filter]
      cases l.sign <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, List.toFinset_card_of_nodup (nodup_dedupLits C)]
    rfl
  let negPigs : Finset (Fin (n + 1)) := negLits.image fun l => decodeWphpPigeon hn_pos l.var
  let negHoles : Finset (Fin n) := negLits.image fun l => decodeWphpHole hn_pos l.var
  have hnegP_card : negPigs.card = negLits.card := by
    refine Finset.card_image_of_injOn fun l₁ h1 l₂ h2 heq => ?_
    obtain ⟨hl1, hs1⟩ := Finset.mem_filter.mp h1
    obtain ⟨hl2, hs2⟩ := Finset.mem_filter.mp h2
    have hsign1 : l₁.sign = false := by cases h : l₁.sign <;> simp_all
    have hsign2 : l₂.sign = false := by cases h : l₂.sign <;> simp_all
    have hC1 : ⟨phpVar n (decodeWphpPigeon hn_pos l₁.var) (decodeWphpHole hn_pos l₁.var), false⟩ ∈ C := by
      have := mem_dedupLits.mp (List.mem_toFinset.mp hl1)
      have hv : phpVar n (decodeWphpPigeon hn_pos l₁.var) (decodeWphpHole hn_pos l₁.var) = l₁.var :=
        wphpVar_decode hn_pos l₁.var
      rw [hv, ← hsign1]; exact this
    have hC2 : ⟨phpVar n (decodeWphpPigeon hn_pos l₁.var) (decodeWphpHole hn_pos l₂.var), false⟩ ∈ C := by
      have := mem_dedupLits.mp (List.mem_toFinset.mp hl2)
      have hv : phpVar n (decodeWphpPigeon hn_pos l₁.var) (decodeWphpHole hn_pos l₂.var) = l₂.var := by
        rw [heq]; exact wphpVar_decode hn_pos l₂.var
      rw [hv, ← hsign2]; exact this
    have hjeq := hneg_hole_inj _ _ _ hC1 hC2
    cases l₁ with
    | mk v₁ s₁ =>
        cases l₂ with
        | mk v₂ s₂ =>
            simp only [Lit.mk.injEq] at *
            refine ⟨?_, hsign1.trans hsign2.symm⟩
            rw [← wphpVar_decode hn_pos v₁, ← wphpVar_decode hn_pos v₂, heq, hjeq]
  have hnegH_card : negHoles.card = negLits.card := by
    refine Finset.card_image_of_injOn fun l₁ h1 l₂ h2 heq => ?_
    obtain ⟨hl1, hs1⟩ := Finset.mem_filter.mp h1
    obtain ⟨hl2, hs2⟩ := Finset.mem_filter.mp h2
    have hsign1 : l₁.sign = false := by cases h : l₁.sign <;> simp_all
    have hsign2 : l₂.sign = false := by cases h : l₂.sign <;> simp_all
    have hC1 : ⟨phpVar n (decodeWphpPigeon hn_pos l₁.var) (decodeWphpHole hn_pos l₁.var), false⟩ ∈ C := by
      have := mem_dedupLits.mp (List.mem_toFinset.mp hl1)
      have hv : phpVar n (decodeWphpPigeon hn_pos l₁.var) (decodeWphpHole hn_pos l₁.var) = l₁.var :=
        wphpVar_decode hn_pos l₁.var
      rw [hv, ← hsign1]; exact this
    have hC2 : ⟨phpVar n (decodeWphpPigeon hn_pos l₂.var) (decodeWphpHole hn_pos l₁.var), false⟩ ∈ C := by
      have := mem_dedupLits.mp (List.mem_toFinset.mp hl2)
      have hv : phpVar n (decodeWphpPigeon hn_pos l₂.var) (decodeWphpHole hn_pos l₁.var) = l₂.var := by
        rw [heq]; exact wphpVar_decode hn_pos l₂.var
      rw [hv, ← hsign2]; exact this
    have hieq := hneg_pigeon_inj _ _ _ hC1 hC2
    cases l₁ with
    | mk v₁ s₁ =>
        cases l₂ with
        | mk v₂ s₂ =>
            simp only [Lit.mk.injEq] at *
            refine ⟨?_, hsign1.trans hsign2.symm⟩
            rw [← wphpVar_decode hn_pos v₁, ← wphpVar_decode hn_pos v₂, hieq, heq]
  -- Remaining holes `remH` (size `r = n - negLits.card`) and remaining pigeons `remP` (size `r + 1`).
  let s := negLits.card
  let r := n - s
  have hr_pos : 0 < r := by omega
  let remH : Finset (Fin n) := Finset.univ \ negHoles
  let remP : Finset (Fin (n + 1)) := Finset.univ \ negPigs
  have hremH_card : remH.card = r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hnegH_card]
  have hremP_card : remP.card = r + 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hnegP_card]
    omega
  let eH : Fin r ≃ { j : Fin n // j ∈ remH } :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hremH_card])).symm
  let eP : Fin (r + 1) ≃ { i : Fin (n + 1) // i ∈ remP } :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hremP_card])).symm
  let forb : Fin (r + 1) → Fin r → Bool := fun a b =>
    decide (⟨phpVar n (eP a).val (eH b).val, true⟩ ∈ C)
  have hforb_lt : ((Finset.univ : Finset (Fin (r + 1) × Fin r)).filter fun ab => forb ab.1 ab.2).card < r := by
    have hle : ((Finset.univ : Finset (Fin (r + 1) × Fin r)).filter fun ab => forb ab.1 ab.2).card ≤
        posLits.card := by
      refine Finset.card_le_card_of_injOn (fun ab => ⟨phpVar n (eP ab.1).val (eH ab.2).val, true⟩) ?_ ?_
      · intro ab hab
        have hf := of_decide_eq_true (Finset.mem_filter.mp hab).2
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_dedupLits.mpr hf), rfl⟩
      · intro a₁ _ a₂ _ heq
        have hv : phpVar n (eP a₁.1).val (eH a₁.2).val = phpVar n (eP a₂.1).val (eH a₂.2).val :=
          congrArg Lit.var heq
        obtain ⟨hi, hj⟩ := wphpVar_inj hv
        exact Prod.ext (eP.injective (Subtype.ext hi)) (eH.injective (Subtype.ext hj))
    omega
  obtain ⟨fRem, hfRem_inj, hfRem_forb⟩ := exists_matching_avoiding_edges r forb hforb_lt
  -- Combine `negLits` matching with `fRem` to obtain an injection `φ : Fin n → Fin (n + 1)`
  -- (mapping each hole `j : Fin n` to a distinct pigeon `φ j : Fin (n + 1)`!).
  have hneg_for_hole : ∀ j ∈ negHoles, ∃ i : Fin (n + 1), ⟨phpVar n i j, false⟩ ∈ C := by
    intro j hj
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hl1, hs1⟩ := Finset.mem_filter.mp hl
    have hsf : l.sign = false := by cases h : l.sign <;> simp_all
    refine ⟨decodeWphpPigeon hn_pos l.var, ?_⟩
    have hv : phpVar n (decodeWphpPigeon hn_pos l.var) (decodeWphpHole hn_pos l.var) = l.var :=
      wphpVar_decode hn_pos l.var
    rw [hv, ← hsf]
    exact mem_dedupLits.mp (List.mem_toFinset.mp hl1)
  let φ : Fin n → Fin (n + 1) := fun j =>
    if hj : j ∈ negHoles then Classical.choose (hneg_for_hole j hj)
    else (eP (fRem (eH.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩))).val
  have hφ_inj : Function.Injective φ := by
    intro j₁ j₂ heq
    dsimp only [φ] at heq
    split_ifs at heq with h1 h2 h2
    · have hc1 := Classical.choose_spec (hneg_for_hole j₁ h1)
      have hc2 := Classical.choose_spec (hneg_for_hole j₂ h2)
      rw [heq] at hc1
      exact hneg_hole_inj _ _ _ hc1 hc2
    · exfalso
      have hc1 := Classical.choose_spec (hneg_for_hole j₁ h1)
      have hinP : Classical.choose (hneg_for_hole j₁ h1) ∈ negPigs := by
        refine Finset.mem_image.mpr ⟨⟨phpVar n (Classical.choose (hneg_for_hole j₁ h1)) j₁, false⟩,
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_dedupLits.mpr hc1), rfl⟩,
          decodeWphpPigeon_wphpVar hn_pos _ _⟩
      have hnotP := (Finset.mem_sdiff.mp
        (eP (fRem (eH.symm ⟨j₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₂, h2⟩⟩))).property).2
      exact hnotP (heq ▸ hinP)
    · exfalso
      have hc2 := Classical.choose_spec (hneg_for_hole j₂ h2)
      have hinP : Classical.choose (hneg_for_hole j₂ h2) ∈ negPigs := by
        refine Finset.mem_image.mpr ⟨⟨phpVar n (Classical.choose (hneg_for_hole j₂ h2)) j₂, false⟩,
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_dedupLits.mpr hc2), rfl⟩,
          decodeWphpPigeon_wphpVar hn_pos _ _⟩
      have hnotP := (Finset.mem_sdiff.mp
        (eP (fRem (eH.symm ⟨j₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₁, h1⟩⟩))).property).2
      exact hnotP (heq.symm ▸ hinP)
    · have hsub := eH.symm.injective (hfRem_inj (eP.injective (Subtype.ext heq)))
      exact congrArg Subtype.val hsub
  -- Extend injection `φ : Fin n → Fin (n + 1)` to a permutation `p : Equiv.Perm (Fin (n + 1))`
  -- with `p (φ j) = ⟨j.val, _⟩` for all `j : Fin n`!
  let imgφ : Finset (Fin (n + 1)) := Finset.univ.image φ
  have himg_card : imgφ.card = n := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
  have hex_left : ∃ iLeft : Fin (n + 1), iLeft ∉ imgφ := by
    by_contra hno
    have hall : imgφ = Finset.univ := by
      ext i; simp only [Finset.mem_univ, iff_true]
      by_contra hi; exact hno ⟨i, hi⟩
    rw [hall, Finset.card_univ, Fintype.card_fin] at himg_card
    omega
  obtain ⟨iLeft, hiLeft⟩ := hex_left
  let psi : Fin (n + 1) → Fin (n + 1) := fun k =>
    if hk : k.val < n then φ ⟨k.val, hk⟩ else iLeft
  have hpsi_inj : Function.Injective psi := by
    intro a b hab
    dsimp only [psi] at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (congrArg (Fin.val : Fin n → Nat) (hφ_inj hab))
    · exfalso; exact hiLeft (hab ▸ Finset.mem_image.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, rfl⟩)
    · exfalso; exact hiLeft (hab.symm ▸ Finset.mem_image.mpr ⟨⟨b.val, hb⟩, Finset.mem_univ _, rfl⟩)
    · apply Fin.ext; omega
  let pInv : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective psi (Finite.injective_iff_bijective.mp hpsi_inj)
  let p : Equiv.Perm (Fin (n + 1)) := pInv.symm
  have hp_phi : ∀ j : Fin n, p (φ j) = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := by
    intro j
    dsimp only [p]
    rw [Equiv.symm_apply_eq]
    change φ j = psi ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    simp [psi, j.isLt]
  -- Check that `permAssign n p` falsifies EVERY literal in `C`!
  have hC_false : Clause.eval C (permAssign n p) = false := by
    cases hce : Clause.eval C (permAssign n p) with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨l, hlC, hlev⟩ := (Clause.eval_eq_true_iff C (permAssign n p)).mp hce
        let i := decodeWphpPigeon hn_pos l.var
        let j := decodeWphpHole hn_pos l.var
        have hvar : l.var = phpVar n i j := (wphpVar_decode hn_pos l.var).symm
        cases hs : l.sign with
        | false =>
            have hneg_mem : ⟨phpVar n i j, false⟩ ∈ C := by
              rw [← hvar, ← hs]; exact hlC
            have hj_neg : j ∈ negHoles := Finset.mem_image.mpr ⟨⟨phpVar n i j, false⟩,
              Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_dedupLits.mpr hneg_mem), rfl⟩,
              decodeWphpHole_wphpVar hn_pos i j⟩
            have hphi_eq : φ j = i := by
              simp only [φ, hj_neg, ↓reduceDIte]
              exact hneg_pigeon_inj _ _ _ (Classical.choose_spec (hneg_for_hole j hj_neg)) hneg_mem
            have hpi : (p i).val = j.val := by
              rw [← hphi_eq, hp_phi j]
            dsimp only [Lit.eval] at hlev
            rw [hvar, hs, permAssign_phpVar, decide_eq_true hpi] at hlev
            cases hlev
        | true =>
            have hpos_mem : ⟨phpVar n i j, true⟩ ∈ C := by
              rw [← hvar, ← hs]; exact hlC
            dsimp only [Lit.eval] at hlev
            rw [hvar, hs, permAssign_phpVar] at hlev
            have hpi : (p i).val = j.val := by
              cases hd : decide ((p i).val = j.val) with
              | true => exact of_decide_eq_true hd
              | false => rw [hd] at hlev; cases hlev
            have hiphi : i = φ j := by
              apply p.injective
              rw [hp_phi j]
              exact Fin.ext hpi
            dsimp only [φ] at hiphi
            split_ifs at hiphi with hj_neg
            · have hc := Classical.choose_spec (hneg_for_hole j hj_neg)
              rw [← hiphi] at hc
              exact hNotTaut ⟨phpVar n i j, hpos_mem, hc⟩
            · let b := eH.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_neg⟩⟩
              have hb : (eH b).val = j := congrArg Subtype.val (eH.apply_symm_apply _)
              have hff := hfRem_forb b
              dsimp only [forb] at hff
              rw [hb, ← hiphi] at hff
              rw [decide_eq_true hpos_mem] at hff
              cases hff
  have hvt := hvalid p
  rw [hC_false] at hvt; cases hvt

/-- Eliminate syntactic tautologies and lift weakened axioms in a `DAGResProof (F ++ B)` into
a `DAGResProof G` of size `≤ 2 * π.size` whenever every clause of `F` is in `G` and every
clause of `B` is either a tautology or a weakening of some clause in `G`. -/
theorem dagRes_elim_tautologies_and_lift {N : Nat} {F B G : CNF N}
    (hFG : ∀ c ∈ F, c ∈ G)
    (hBG : ∀ c ∈ B, isTautClause c ∨ ∃ g ∈ G, ∀ lt ∈ g, lt ∈ c)
    (π : DAGResProof (F ++ B)) :
    ∃ δ : DAGResProof G, δ.size ≤ 2 * π.size := by
  classical
  let isTautBool : Clause N → Bool := fun c =>
    c.any fun l => decide (⟨l.var, !l.sign⟩ ∈ c)
  have hisTaut_iff : ∀ c : Clause N, isTautBool c = true ↔ isTautClause c := by
    intro c
    constructor
    · intro h
      obtain ⟨l, hl, hneg⟩ := List.any_eq_true.mp h
      have hneg' := of_decide_eq_true hneg
      rcases l with ⟨v, (_ | _)⟩
      · exact ⟨v, hneg', hl⟩
      · exact ⟨v, hl, hneg'⟩
    · rintro ⟨v, hT, hF⟩
      exact List.any_eq_true.mpr ⟨⟨v, true⟩, hT, decide_eq_true hF⟩
  have haux : ∀ (steps : List (DAGResStep N)) (origPrev : List (Clause N))
      (mapped : List (Option Nat)) (dstPrev : List (Clause N)),
      mapped.length = origPrev.length →
      (∀ (i : Nat) (c : Clause N), origPrev[i]? = some c →
        match mapped[i]? with
        | some none => isTautClause c
        | some (some k) => dstPrev[k]? = some c
        | none => False) →
      dagStepsValid (F ++ B) origPrev steps = true →
      ∃ (out : List (DAGResStep N)) (outMap : List (Option Nat)),
        dagStepsValid G dstPrev out = true ∧
        out.length ≤ 2 * steps.length ∧
        outMap.length = origPrev.length + steps.length ∧
        (∀ (i : Nat) (c : Clause N),
          GetElem?.getElem? (origPrev ++ steps.map DAGResStep.clause) i = some c →
          match outMap[i]? with
          | some none => isTautClause c
          | some (some k) => GetElem?.getElem? (dstPrev ++ out.map DAGResStep.clause) k = some c
          | none => False) := by
    intro steps
    induction steps with
    | nil =>
        intro origPrev mapped dstPrev hlen hinv _
        refine ⟨[], mapped, rfl, Nat.le_refl 0, by simpa using hlen, ?_⟩
        simpa using hinv
    | cons s ss ih =>
        intro origPrev mapped dstPrev hlen hinv hval
        simp only [dagStepsValid, Bool.and_eq_true] at hval
        have hs_val := hval.1
        have hss_val := hval.2
        have hone : ∃ (batch : List (DAGResStep N)) (mVal : Option Nat),
            dagStepsValid G dstPrev batch = true ∧
            batch.length ≤ 2 ∧
            (match mVal with
             | none => isTautClause s.clause
             | some k => GetElem?.getElem? (dstPrev ++ batch.map DAGResStep.clause) k = some s.clause) := by
          cases s with
          | axiomClause c =>
              have hc : c ∈ F ++ B := of_decide_eq_true hs_val
              rcases List.mem_append.mp hc with hF | hB
              · refine ⟨[.axiomClause c], some dstPrev.length, ?_, by simp, ?_⟩
                · simp [dagStepsValid, DAGResStep.isValid, hFG c hF]
                · simp [DAGResStep.clause]
              · rcases hBG c hB with htaut | ⟨g, hgG, hgsub⟩
                · exact ⟨[], none, rfl, Nat.zero_le 2, htaut⟩
                · refine ⟨[.axiomClause g, .weaken dstPrev.length c], some (dstPrev.length + 1),
                    ?_, by simp, ?_⟩
                  · simp only [dagStepsValid, DAGResStep.isValid, DAGResStep.clause,
                      decide_eq_true hgG, Bool.true_and, Bool.and_true]
                    have hget : GetElem?.getElem? (dstPrev ++ [g]) dstPrev.length = some g := by
                      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                    rw [hget]
                    exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (hgsub lt hlt)
                  · simp only [List.map_cons, List.map_nil, DAGResStep.clause]
                    rw [List.getElem?_append_right (by omega)]
                    have hsub : dstPrev.length + 1 - dstPrev.length = 1 := by omega
                    rw [hsub]; rfl
          | weaken idx c =>
              dsimp only [DAGResStep.isValid] at hs_val
              cases hget : origPrev[idx]? with
              | none => rw [hget] at hs_val; cases hs_val
              | some c₀ =>
                  rw [hget] at hs_val
                  have hsub : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt =>
                    of_decide_eq_true (List.all_eq_true.mp hs_val lt hlt)
                  have hmi := hinv idx c₀ hget
                  cases hm : mapped[idx]? with
                  | none => rw [hm] at hmi; exact False.elim hmi
                  | some o =>
                      rw [hm] at hmi
                      cases o with
                      | none =>
                          obtain ⟨v, hT, hF⟩ := hmi
                          exact ⟨[], none, rfl, Nat.zero_le 2, ⟨v, hsub _ hT, hsub _ hF⟩⟩
                      | some k =>
                          refine ⟨[.weaken k c], some dstPrev.length, ?_, by simp, ?_⟩
                          · simp only [dagStepsValid, DAGResStep.isValid, hmi, Bool.and_true]
                            exact hs_val
                          · simp [DAGResStep.clause]
          | resolve v iL iR c =>
              dsimp only [DAGResStep.isValid] at hs_val
              cases hL : origPrev[iL]? with
              | none => rw [hL] at hs_val; cases hs_val
              | some cL =>
                  cases hR : origPrev[iR]? with
                  | none => rw [hL, hR] at hs_val; cases hs_val
                  | some cR =>
                      rw [hL, hR] at hs_val
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                        Bool.or_eq_true] at hs_val
                      obtain ⟨⟨⟨hvT, hvF⟩, hsubL⟩, hsubR⟩ := hs_val
                      have hmiL := hinv iL cL hL
                      have hmiR := hinv iR cR hR
                      cases hmL : mapped[iL]? with
                      | none => rw [hmL] at hmiL; exact False.elim hmiL
                      | some oL =>
                          rw [hmL] at hmiL
                          cases hmR : mapped[iR]? with
                          | none => rw [hmR] at hmiR; exact False.elim hmiR
                          | some oR =>
                              rw [hmR] at hmiR
                              cases oL with
                              | none =>
                                  obtain ⟨u, huT, huF⟩ := hmiL
                                  by_cases huv : u = v
                                  · subst huv
                                    have hvF_in : ⟨u, false⟩ ∈ c := by
                                      rcases hsubL ⟨u, false⟩ huF with heq | hinc
                                      · cases heq
                                      · exact hinc
                                    have hcR_sub : ∀ lt ∈ cR, lt ∈ c := fun lt hlt => by
                                      rcases hsubR lt hlt with rfl | hinc
                                      · exact hvF_in
                                      · exact hinc
                                    cases oR with
                                    | none =>
                                        obtain ⟨w, hwT, hwF⟩ := hmiR
                                        exact ⟨[], none, rfl, Nat.zero_le 2, ⟨w, hcR_sub _ hwT, hcR_sub _ hwF⟩⟩
                                    | some kR =>
                                        refine ⟨[.weaken kR c], some dstPrev.length, ?_, by simp, ?_⟩
                                        · simp only [dagStepsValid, DAGResStep.isValid, hmiR, Bool.and_true]
                                          exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (hcR_sub lt hlt)
                                        · simp [DAGResStep.clause]
                                  · have hT_in : ⟨u, true⟩ ∈ c := by
                                      rcases hsubL ⟨u, true⟩ huT with heq | hinc
                                      · exact False.elim (huv (congrArg Lit.var heq))
                                      · exact hinc
                                    have hF_in : ⟨u, false⟩ ∈ c := by
                                      rcases hsubL ⟨u, false⟩ huF with heq | hinc
                                      · cases heq
                                      · exact hinc
                                    exact ⟨[], none, rfl, Nat.zero_le 2, ⟨u, hT_in, hF_in⟩⟩
                              | some kL =>
                                  cases oR with
                                  | none =>
                                      obtain ⟨u, huT, huF⟩ := hmiR
                                      by_cases huv : u = v
                                      · subst huv
                                        have hvT_in : ⟨u, true⟩ ∈ c := by
                                          rcases hsubR ⟨u, true⟩ huT with heq | hinc
                                          · cases heq
                                          · exact hinc
                                        have hcL_sub : ∀ lt ∈ cL, lt ∈ c := fun lt hlt => by
                                          rcases hsubL lt hlt with rfl | hinc
                                          · exact hvT_in
                                          · exact hinc
                                        refine ⟨[.weaken kL c], some dstPrev.length, ?_, by simp, ?_⟩
                                        · simp only [dagStepsValid, DAGResStep.isValid, hmiL, Bool.and_true]
                                          exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (hcL_sub lt hlt)
                                        · simp [DAGResStep.clause]
                                      · have hT_in : ⟨u, true⟩ ∈ c := by
                                          rcases hsubR ⟨u, true⟩ huT with heq | hinc
                                          · cases heq
                                          · exact hinc
                                        have hF_in : ⟨u, false⟩ ∈ c := by
                                          rcases hsubR ⟨u, false⟩ huF with heq | hinc
                                          · exact False.elim (huv (congrArg Lit.var heq))
                                          · exact hinc
                                        exact ⟨[], none, rfl, Nat.zero_le 2, ⟨u, hT_in, hF_in⟩⟩
                                  | some kR =>
                                      refine ⟨[.resolve v kL kR c], some dstPrev.length, ?_, by simp, ?_⟩
                                      · simp only [dagStepsValid, DAGResStep.isValid, hmiL, hmiR,
                                          Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
                                          List.all_eq_true, Bool.or_eq_true]
                                        exact ⟨⟨⟨hvT, hvF⟩, hsubL⟩, hsubR⟩
                                      · simp [DAGResStep.clause]
        obtain ⟨batch, mVal, hbv, hblen, hbm⟩ := hone
        let dstPrev' := dstPrev ++ batch.map DAGResStep.clause
        have hinv' : ∀ (i : Nat) (c : Clause N),
            GetElem?.getElem? (origPrev ++ [s.clause]) i = some c →
            match GetElem?.getElem? (mapped ++ [mVal]) i with
            | some none => isTautClause c
            | some (some k) => dstPrev'[k]? = some c
            | none => False := by
          intro i c hc
          by_cases hi : i < origPrev.length
          · rw [List.getElem?_append_left hi] at hc
            rw [List.getElem?_append_left (by omega)]
            have h0 := hinv i c hc
            cases hm : mapped[i]? with
            | none => rw [hm] at h0; exact False.elim h0
            | some o =>
                rw [hm] at h0
                cases o with
                | none => exact h0
                | some k =>
                    dsimp only at h0
                    have hklt : k < dstPrev.length := by
                      by_contra hge
                      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h0; cases h0
                    dsimp only [dstPrev']
                    rw [List.getElem?_append_left hklt]; exact h0
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hc
            cases hsub : i - origPrev.length with
            | zero =>
                rw [hsub] at hc
                have heq : s.clause = c := Option.some.inj hc
                subst heq
                have hieq : i = origPrev.length := by omega
                subst hieq
                rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
                simp only [List.getElem?_cons_zero]
                cases mVal <;> exact hbm
            | succ _ => rw [hsub] at hc; cases hc
        obtain ⟨rest, outMap, hrv, hrlen, hmlen, hrinv⟩ :=
          ih (origPrev ++ [s.clause]) (mapped ++ [mVal]) dstPrev' (by simp [hlen]) hinv' hss_val
        refine ⟨batch ++ rest, outMap, ?_, ?_, ?_, ?_⟩
        · have hdv : ∀ (bs : List (DAGResStep N)) (dp : List (Clause N)),
              dagStepsValid G dp bs = true →
              dagStepsValid G (dp ++ bs.map DAGResStep.clause) rest = true →
              dagStepsValid G dp (bs ++ rest) = true := by
            intro bs
            induction bs with
            | nil => intro dp _ hr; simpa [List.append_nil] using hr
            | cons b bs ihb =>
                intro dp h1 h2
                simp only [List.cons_append, dagStepsValid, Bool.and_eq_true] at h1 ⊢
                refine ⟨h1.1, ihb (dp ++ [b.clause]) h1.2 ?_⟩
                simpa [List.map_cons, List.append_assoc] using h2
          exact hdv batch dstPrev hbv hrv
        · rw [List.length_append, List.length_cons]; omega
        · simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil] at hmlen ⊢
          omega
        · intro i c hi
          have hsrc : origPrev ++ (s :: ss).map DAGResStep.clause =
              (origPrev ++ [s.clause]) ++ ss.map DAGResStep.clause := by simp [List.append_assoc]
          have hdst : dstPrev ++ (batch ++ rest).map DAGResStep.clause =
              dstPrev' ++ rest.map DAGResStep.clause := by
            simp [dstPrev', List.map_append, List.append_assoc]
          rw [hsrc] at hi
          rw [hdst]
          exact hrinv i c hi
  obtain ⟨out, outMap, hout_val, hout_len, _, hout_inv⟩ :=
    haux π.steps [] [] [] rfl (fun _ _ h => by cases h) π.valid
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_get : GetElem?.getElem? ([] ++ π.steps.map DAGResStep.clause) (π.steps.length - 1) = some [] := by
    simp only [List.nil_append]
    have hlt : π.steps.length - 1 < π.steps.length := by omega
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt]
    have heq : π.steps[π.steps.length - 1] = π.steps.getLast π.nonempty :=
      (List.getLast_eq_getElem π.nonempty).symm
    simp only [Option.map_some, heq, π.last_nil]
  have hlast_m := hout_inv (π.steps.length - 1) [] hlast_get
  cases hm : outMap[π.steps.length - 1]? with
  | none => rw [hm] at hlast_m; exact False.elim hlast_m
  | some o =>
      rw [hm] at hlast_m
      cases o with
      | none =>
          obtain ⟨_, hT, _⟩ := hlast_m; cases hT
      | some kLast =>
          dsimp only at hlast_m
          rw [List.nil_append] at hlast_m
          have hklt : kLast < out.length := by
            by_contra hge
            have hnone : GetElem?.getElem? (out.map DAGResStep.clause) kLast = none :=
              List.getElem?_eq_none (by rw [List.length_map]; exact Nat.le_of_not_lt hge)
            rw [hnone] at hlast_m; cases hlast_m
          let finalSteps := out.take (kLast + 1)
          have hfinal_val : dagStepsValid G [] finalSteps = true := by
            have hsplit : out = finalSteps ++ out.drop (kLast + 1) :=
              (List.take_append_drop _ _).symm
            have hgen : ∀ (s₁ s₂ : List (DAGResStep N)) (prev : List (Clause N)),
                dagStepsValid G prev (s₁ ++ s₂) = true → dagStepsValid G prev s₁ = true := by
              intro s₁
              induction s₁ with
              | nil => intro _ _ _; rfl
              | cons a as iha =>
                  intro s₂ prev h
                  simp only [List.cons_append, dagStepsValid, Bool.and_eq_true] at h ⊢
                  exact ⟨h.1, iha s₂ (prev ++ [a.clause]) h.2⟩
            rw [hsplit] at hout_val
            exact hgen finalSteps (out.drop (kLast + 1)) [] hout_val
          have hfinal_len : finalSteps.length = kLast + 1 :=
            List.length_take_of_le (Nat.succ_le_of_lt hklt)
          have hfinal_ne : finalSteps ≠ [] := by
            intro hnil; rw [hnil] at hfinal_len; cases hfinal_len
          have hfinal_last : (finalSteps.getLast hfinal_ne).clause = [] := by
            rw [List.getLast_eq_getElem]
            have hidx : finalSteps.length - 1 = kLast := by omega
            rw [List.getElem?_map, List.getElem?_eq_getElem hklt] at hlast_m
            have hc : (out[kLast]).clause = [] := Option.some.inj hlast_m
            have htk : finalSteps[finalSteps.length - 1] = out[kLast] := by
              simp only [finalSteps, List.getElem_take, hidx]
            rw [htk, hc]
          let δ : DAGResProof G :=
            { steps := finalSteps, valid := hfinal_val, nonempty := hfinal_ne, last_nil := hfinal_last }
          exact ⟨δ, by dsimp only [δ, DAGResProof.size]; omega⟩

/-- **Reduction of Narrow-Auxiliary `RandRes` on `phpCNF n` to Deterministic `DAGRes` on
`bijectivePHPCNF n'` (`randRes_php_to_bijective_dagRes`):**
Given `π : RandResProof (phpCNF n) S w errNum errDen` with `π.AuxWidthLe wAux`,
`3 * wAux < 2 * n`, and `3 * errNum * n ^ wAux < errDen`, Yao's minimax on the `(n + 1)!`
near-bijections plus a matching restriction on `Bad` (`|Bad| ≤ n / 3`) yields `n' ≥ n - n / 3`
and a deterministic `δ : DAGResProof (fphpCNF n')` (hence `DAGResProof (bijectivePHPCNF n')`)
of size `≤ 2 * S`! -/
theorem randRes_php_to_bijective_dagRes {n S w wAux errNum errDen : Nat}
    (hn : 2 ≤ n) (hwLt : wAux < n - n / 3)
    (herr : 3 * errNum * n ^ wAux < errDen)
    (π : RandResProof (phpCNF n) S w errNum errDen)
    (hwAux : π.AuxWidthLe wAux) :
    ∃ n' : Nat, n - n / 3 ≤ n' ∧ n' ≤ n ∧
      (∃ δ : DAGResProof (fwphpCNF (n' + 1) n'), δ.size ≤ 2 * S) ∧
      (∃ δ' : DAGResProof (bijectivePHPCNF n'), δ'.size ≤ 2 * S) := by
  classical
  have hn_pos : 0 < n := by omega
  let μ : List (Assignment ((n + 1) * n)) :=
    (List.finRange (n + 1)).flatMap fun i₀ => (phpPermsAt n i₀).toList.map (permAssign n)
  let M := Nat.factorial n
  have hM_pos : 0 < M := Nat.factorial_pos n
  have hμ_len : μ.length = (n + 1) * M := by
    have hgen : ∀ (is : List (Fin (n + 1))),
        (is.flatMap fun i₀ => (phpPermsAt n i₀).toList.map (permAssign n)).length = is.length * M := by
      intro is; induction is with
      | nil => simp
      | cons i it ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, Finset.length_toList,
            ih, List.length_cons, Nat.succ_mul]
          rw [phpPermsAt_card n i, Nat.add_comm]
    simpa [μ] using hgen (List.finRange (n + 1))
  obtain ⟨ωStar, hszStar, _, herrStar⟩ := randRes_yao_minimax π μ
  let B := π.aux ωStar
  let badCnt : Fin (n + 1) → Nat := fun i₀ =>
    ((phpPermsAt n i₀).filter fun p => !CNF.eval B (permAssign n p)).card
  have hfilt_sum : (μ.filter fun a => !CNF.eval B a).length = ∑ i₀ : Fin (n + 1), badCnt i₀ := by
    have hgen : ∀ (is : List (Fin (n + 1))),
        ((is.flatMap fun i₀ => (phpPermsAt n i₀).toList.map (permAssign n)).filter
          fun a => !CNF.eval B a).length = (is.map badCnt).sum := by
      intro is; induction is with
      | nil => simp
      | cons i it ih =>
          simp only [List.flatMap_cons, List.filter_append, List.length_append, ih,
            List.map_cons, List.sum_cons]
          congr 1
          rw [List.filter_map, List.length_map]
          have h1 : (((phpPermsAt n i).toList.filter fun p => !CNF.eval B (permAssign n p))).length ≤
              badCnt i := by
            have hle := nodup_length_le_of_subset
              ((phpPermsAt n i).toList.filter fun p => !CNF.eval B (permAssign n p))
              ((phpPermsAt n i).filter fun p => !CNF.eval B (permAssign n p)).toList
              (List.Nodup.filter _ (phpPermsAt n i).nodup_toList)
              fun p hp => by
                obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
                exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_toList.mp hp1, hp2⟩)
            rwa [Finset.length_toList] at hle
          have h2 : badCnt i ≤
              (((phpPermsAt n i).toList.filter fun p => !CNF.eval B (permAssign n p))).length := by
            have hle := nodup_length_le_of_subset
              ((phpPermsAt n i).filter fun p => !CNF.eval B (permAssign n p)).toList
              ((phpPermsAt n i).toList.filter fun p => !CNF.eval B (permAssign n p))
              (Finset.nodup_toList _) fun p hp => by
                obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
                exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr hp1, hp2⟩
            rwa [Finset.length_toList] at hle
          exact Nat.le_antisymm h1 h2
    rw [hgen (List.finRange (n + 1))]
    exact (Fin.sum_univ_def badCnt).symm
  let Bad : Finset (Fin (n + 1)) := Finset.univ.filter fun i₀ => M ≤ n ^ wAux * badCnt i₀
  have hBad_bound : Bad.card * M * errDen ≤ n ^ wAux * (errNum * ((n + 1) * M)) := by
    have h1 : Bad.card * M ≤ n ^ wAux * ∑ i₀ ∈ Bad, badCnt i₀ := by
      calc Bad.card * M = ∑ _i₀ ∈ Bad, M := by simp
        _ ≤ ∑ i₀ ∈ Bad, n ^ wAux * badCnt i₀ :=
            Finset.sum_le_sum fun i₀ hi₀ => (Finset.mem_filter.mp hi₀).2
        _ = n ^ wAux * ∑ i₀ ∈ Bad, badCnt i₀ := (Finset.mul_sum _ _ _).symm
    have h2 : ∑ i₀ ∈ Bad, badCnt i₀ ≤ ∑ i₀ : Fin (n + 1), badCnt i₀ :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    calc Bad.card * M * errDen
        ≤ (n ^ wAux * ∑ i₀ ∈ Bad, badCnt i₀) * errDen := Nat.mul_le_mul_right errDen h1
      _ ≤ (n ^ wAux * ∑ i₀ : Fin (n + 1), badCnt i₀) * errDen :=
          Nat.mul_le_mul_right errDen (Nat.mul_le_mul_left _ h2)
      _ = n ^ wAux * ((∑ i₀ : Fin (n + 1), badCnt i₀) * errDen) := by ac_rfl
      _ = n ^ wAux * ((μ.filter fun a => !CNF.eval B a).length * errDen) := by rw [hfilt_sum]
      _ ≤ n ^ wAux * (errNum * μ.length) := Nat.mul_le_mul_left _ herrStar
      _ = n ^ wAux * (errNum * ((n + 1) * M)) := by rw [hμ_len]
  have hBad_lt : 3 * Bad.card < n + 1 := by
    have h1 : (3 * Bad.card) * (errDen * M) ≤ (3 * errNum * n ^ wAux) * (n + 1) * M := by
      calc (3 * Bad.card) * (errDen * M)
          = 3 * (Bad.card * M * errDen) := by ac_rfl
        _ ≤ 3 * (n ^ wAux * (errNum * ((n + 1) * M))) := Nat.mul_le_mul_left 3 hBad_bound
        _ = (3 * errNum * n ^ wAux) * (n + 1) * M := by ac_rfl
    have h2 : (3 * errNum * n ^ wAux) * (n + 1) * M < errDen * (n + 1) * M :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right herr (Nat.succ_pos n)) hM_pos
    have h3 : (3 * Bad.card) * (errDen * M) < (n + 1) * (errDen * M) := by
      calc (3 * Bad.card) * (errDen * M)
          < errDen * (n + 1) * M := Nat.lt_of_le_of_lt h1 h2
        _ = (n + 1) * (errDen * M) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_right h3
  have hBad_le : Bad.card ≤ n / 3 := by omega
  let k := Bad.card
  let n' := n - k
  have hn'_ge : n - n / 3 ≤ n' := by omega
  have hn'_le : n' ≤ n := Nat.sub_le n k
  have hn'_pos : 0 < n' := by omega
  -- Every `i₀ ∉ Bad` has `∀ C ∈ B, ∀ p ∈ phpPermsAt n i₀, Clause.eval C (permAssign n p) = true`.
  have hGood_sat : ∀ i₀, i₀ ∉ Bad → ∀ C ∈ B, ∀ p ∈ phpPermsAt n i₀,
      Clause.eval C (permAssign n p) = true := by
    intro i₀ hi₀ C hCB p hp
    have hlt : n ^ wAux * badCnt i₀ < M :=
      Nat.lt_of_not_ge fun hge => hi₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hge⟩)
    cases hCp : Clause.eval C (permAssign n p) with
    | true => rfl
    | false =>
        exfalso
        have hdens := php_perm_coset_density n (by omega) i₀ C wAux
          (Nat.le_trans (clauseWidth_le_cnfWidth hCB) (hwAux ωStar)) (by omega) p hp hCp
        have hsub : ((phpPermsAt n i₀).filter fun q => !Clause.eval C (permAssign n q)).card ≤
            badCnt i₀ := by
          refine Finset.card_le_card fun q hq => ?_
          obtain ⟨hqAt, hqC⟩ := Finset.mem_filter.mp hq
          refine Finset.mem_filter.mpr ⟨hqAt, ?_⟩
          have hCq : Clause.eval C (permAssign n q) = false := by
            cases h : Clause.eval C (permAssign n q) with
            | false => rfl
            | true => rw [h] at hqC; cases hqC
          have hBq : CNF.eval B (permAssign n q) = false := by
            cases hB : CNF.eval B (permAssign n q) with
            | false => rfl
            | true =>
                have := (CNF.eval_eq_true_iff B _).mp hB C hCB
                rw [hCq] at this; cases this
          rw [hBq]; rfl
        have hle := Nat.le_trans hdens (Nat.mul_le_mul_left _ hsub)
        omega
  -- Build a deterministic matching restriction matching the `k` pigeons of `Bad` to holes `0..k-1`,
  -- leaving `n' + 1` pigeons (`Finset.univ \ Bad`) and `n'` holes (`k..n-1`).
  let badEquiv : { i : Fin (n + 1) // i ∈ Bad } ≃ Fin k :=
    Fintype.equivFinOfCardEq (Fintype.card_coe Bad)
  let goodSet : Finset (Fin (n + 1)) := Finset.univ \ Bad
  have hgood_card : goodSet.card = n' + 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Bad), Finset.card_univ, Fintype.card_fin]
    omega
  let goodEquiv : { i : Fin (n + 1) // i ∈ goodSet } ≃ Fin (n' + 1) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hgood_card])
  -- Order-preserving bijection on `goodSet` so `i₁ < i₂` in `Fin (n + 1)` preserves `<` in `Fin (n' + 1)`!
  let goodOrder : Fin (n' + 1) ≃o { i : Fin (n + 1) // i ∈ goodSet } :=
    (goodSet.orderIsoOfFin hgood_card)
  let varMapOf (i : Fin (n + 1)) (j : Fin n) : Sum Bool (Fin ((n' + 1) * n')) :=
    if hi : i ∈ Bad then
      Sum.inl (decide ((badEquiv ⟨i, hi⟩).val = j.val))
    else if hj : j.val < k then
      Sum.inl false
    else
      let i' : Fin (n' + 1) := goodOrder.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let j' : Fin n' := ⟨j.val - k, by omega⟩
      Sum.inr (phpVar n' i' j')
  let varMap : Fin ((n + 1) * n) → Sum Bool (Fin ((n' + 1) * n')) := fun v =>
    varMapOf (decodeWphpPigeon hn_pos v) (decodeWphpHole hn_pos v)
  have hvarMap_wphp : ∀ (i : Fin (n + 1)) (j : Fin n),
      varMap (wphpVar (n + 1) n i j) = varMapOf i j := fun i j => by
    dsimp only [varMap]
    rw [decodeWphpPigeon_wphpVar hn_pos i j, decodeWphpHole_wphpVar hn_pos i j]
  -- Lift any `q : Equiv.Perm (Fin (n' + 1))` to `p : Equiv.Perm (Fin (n + 1))` agreeing with `varMap`
  -- and leaving out `goodOrder (unmappedPigeon n' q) ∉ Bad`!
  have hlift_perm : ∀ q : Equiv.Perm (Fin (n' + 1)),
      ∃ p : Equiv.Perm (Fin (n + 1)),
        unmappedPigeon n p ∉ Bad ∧
        (∀ v : Fin ((n + 1) * n),
          match varMap v with
          | Sum.inl b => permAssign n p v = b
          | Sum.inr u => permAssign n p v = permAssign n' q u) := by
    intro q
    let f : Fin (n + 1) → Fin (n + 1) := fun i =>
      if hi : i ∈ Bad then ⟨(badEquiv ⟨i, hi⟩).val, by omega⟩
      else
        let i' := goodOrder.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
        let y := q i'
        if hy : y.val < n' then ⟨k + y.val, by omega⟩
        else ⟨n, Nat.lt_succ_self n⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      dsimp only [f] at hab
      by_cases ha : a ∈ Bad <;> by_cases hb : b ∈ Bad
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hval : (badEquiv ⟨a, ha⟩).val = (badEquiv ⟨b, hb⟩).val :=
          congrArg (Fin.val : Fin (n + 1) → Nat) hab
        exact congrArg Subtype.val (badEquiv.injective (Fin.ext hval))
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hlt := (badEquiv ⟨a, ha⟩).isLt
        split_ifs at hab with hyb
        · have hval : (badEquiv ⟨a, ha⟩).val = k + (q _).val :=
            congrArg (Fin.val : Fin (n + 1) → Nat) hab
          omega
        · have hval : (badEquiv ⟨a, ha⟩).val = n :=
            congrArg (Fin.val : Fin (n + 1) → Nat) hab
          omega
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hlt := (badEquiv ⟨b, hb⟩).isLt
        split_ifs at hab with hya
        · have hval : k + (q _).val = (badEquiv ⟨b, hb⟩).val :=
            congrArg (Fin.val : Fin (n + 1) → Nat) hab
          omega
        · have hval : n = (badEquiv ⟨b, hb⟩).val :=
            congrArg (Fin.val : Fin (n + 1) → Nat) hab
          omega
      · simp only [ha, hb, ↓reduceDIte] at hab
        split_ifs at hab with hya hyb hyb
        · have hval : k + (q (goodOrder.symm ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩)).val =
              k + (q (goodOrder.symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩)).val :=
            congrArg (Fin.val : Fin (n + 1) → Nat) hab
          have hq : q (goodOrder.symm ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩) =
              q (goodOrder.symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩) :=
            Fin.ext (by omega)
          exact congrArg Subtype.val (goodOrder.symm.injective (q.injective hq))
        · have hval : k + (q (goodOrder.symm ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩)).val = n :=
            congrArg (Fin.val : Fin (n + 1) → Nat) hab
          omega
        · have hval : n = k + (q (goodOrder.symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩)).val :=
            congrArg (Fin.val : Fin (n + 1) → Nat) hab
          omega
        · have ha_lt := (q (goodOrder.symm ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩)).isLt
          have hb_lt := (q (goodOrder.symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩)).isLt
          have hq : q (goodOrder.symm ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩) =
              q (goodOrder.symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩) :=
            Fin.ext (by omega)
          exact congrArg Subtype.val (goodOrder.symm.injective (q.injective hq))
    let p : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hunmap : unmappedPigeon n p ∉ Bad := by
      intro hbad
      have hp_eq : p (unmappedPigeon n p) = ⟨n, Nat.lt_succ_self n⟩ :=
        Equiv.apply_symm_apply p ⟨n, Nat.lt_succ_self n⟩
      have hf_eq : f (unmappedPigeon n p) = ⟨n, Nat.lt_succ_self n⟩ := hp_eq
      simp only [f, hbad, ↓reduceDIte] at hf_eq
      have hval : (badEquiv ⟨unmappedPigeon n p, hbad⟩).val = n :=
        congrArg (Fin.val : Fin (n + 1) → Nat) hf_eq
      have hlt := (badEquiv ⟨unmappedPigeon n p, hbad⟩).isLt
      omega
    refine ⟨p, hunmap, fun v => ?_⟩
    let i := decodeWphpPigeon hn_pos v
    let j := decodeWphpHole hn_pos v
    have hv_eq : v = phpVar n i j := (wphpVar_decode hn_pos v).symm
    rw [hv_eq, show varMap (phpVar n i j) = varMapOf i j from hvarMap_wphp i j]
    dsimp only [varMapOf]
    split_ifs with hi hj
    · dsimp only
      rw [permAssign_phpVar]
      change decide ((f i).val = j.val) = decide ((badEquiv ⟨i, hi⟩).val = j.val)
      simp only [f, hi, ↓reduceDIte]
    · dsimp only
      rw [permAssign_phpVar]
      change decide ((f i).val = j.val) = false
      simp only [f, hi, ↓reduceDIte]
      split_ifs <;> (dsimp only; exact decide_eq_false (by omega))
    · dsimp only
      rw [permAssign_phpVar, permAssign_phpVar]
      change decide ((f i).val = j.val) =
        decide ((q (goodOrder.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)).val = j.val - k)
      simp only [f, hi, ↓reduceDIte]
      split_ifs with hy
      · dsimp only; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
      · dsimp only; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  -- Evaluate `projClause varMap c` under `permAssign n' q` vs `c` under `permAssign n p`!
  have hproj_eval : ∀ (c : Clause ((n + 1) * n)) (q : Equiv.Perm (Fin (n' + 1)))
      (p : Equiv.Perm (Fin (n + 1))),
      (∀ v, match varMap v with
        | Sum.inl b => permAssign n p v = b
        | Sum.inr u => permAssign n p v = permAssign n' q u) →
      clauseFixedTrue varMap c = false →
      Clause.eval (projClause varMap c) (permAssign n' q) = Clause.eval c (permAssign n p) := by
    intro c q p hagree hnf
    induction c with
    | nil => rfl
    | cons l ls ih =>
        dsimp only [clauseFixedTrue, List.any_cons] at hnf
        rw [Bool.or_eq_false_iff] at hnf
        have ih' := ih hnf.2
        have hpc : projClause varMap (l :: ls) =
            match varMap l.var with
            | Sum.inl _ => projClause varMap ls
            | Sum.inr u => ⟨u, l.sign⟩ :: projClause varMap ls := by
          dsimp only [projClause, List.filterMap_cons]
          cases varMap l.var <;> rfl
        rw [hpc]
        have hl_ag := hagree l.var
        cases hvm : varMap l.var with
        | inl b =>
            rw [hvm] at hl_ag
            have hlf : Lit.eval l (permAssign n p) = false := by
              have hft := hnf.1
              dsimp only [litFixedTrue] at hft; rw [hvm] at hft
              dsimp only [Lit.eval]; rw [hl_ag]; exact hft
            rw [Clause.eval_cons, hlf, Bool.false_or]
            exact ih'
        | inr u =>
            rw [hvm] at hl_ag
            rw [Clause.eval_cons, Clause.eval_cons, ih']
            dsimp only [Lit.eval]; rw [hl_ag]
  -- Project `π.proof ωStar` along `varMap` into `phpCNF n' ++ B'`!
  let B' : CNF ((n' + 1) * n') :=
    (B.filter fun c => !clauseFixedTrue varMap c).map (projClause varMap)
  have hax_proj : ∀ c ∈ phpCNF n ++ B, clauseFixedTrue varMap c = false →
      projClause varMap c ∈ phpCNF n' ++ B' := by
    intro c hc hnf
    rcases List.mem_append.mp hc with hP | hB
    · refine List.mem_append_left _ ?_
      rw [← wphpSurplusCNF_succ_eq_phpCNF] at hP ⊢
      rcases mem_fwphpCNF_cases (mem_fwphpCNF_of_mem_wphpCNF hP) with
          ⟨i, rfl⟩ | ⟨i₁, i₂, j, hlt, rfl⟩ | ⟨ifun, j1fun, _, _, hfc⟩
      · by_cases hi : i ∈ Bad
        · exfalso
          let j₀ : Fin n := ⟨(badEquiv ⟨i, hi⟩).val, by omega⟩
          have hmem : ⟨wphpVar (n + 1) n i j₀, true⟩ ∈ wphpTotalityClause (n + 1) n i :=
            List.mem_map.mpr ⟨j₀, List.mem_finRange j₀, rfl⟩
          have hft : clauseFixedTrue varMap (wphpTotalityClause (n + 1) n i) = true := by
            refine List.any_eq_true.mpr ⟨_, hmem, ?_⟩
            dsimp only [litFixedTrue]
            rw [hvarMap_wphp]
            simp only [varMapOf, hi, ↓reduceDIte, j₀, decide_true, beq_self_eq_true]
          rw [hft] at hnf; cases hnf
        · let i' := goodOrder.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
          have heq : projClause varMap (wphpTotalityClause (n + 1) n i) =
              wphpTotalityClause (n' + 1) n' i' := by
            dsimp only [projClause, wphpTotalityClause, ParallelKtAndWeakProofBarrier.weakPhpTotalityClause]
            rw [List.filterMap_map]
            have hstep : ∀ (t u : Nat) (ht : t ≤ n) (hu : u = t - k),
                ((List.finRange t).filterMap fun j =>
                  match varMap (ParallelKtAndWeakProofBarrier.weakPhpVar (n + 1) n i ⟨j.val, by omega⟩) with
                  | Sum.inl _ => none
                  | Sum.inr w => some (⟨w, true⟩ : Lit ((n' + 1) * n'))) =
                (List.finRange u).map fun j' =>
                  (⟨ParallelKtAndWeakProofBarrier.weakPhpVar (n' + 1) n' i' ⟨j'.val, by omega⟩, true⟩ :
                    Lit ((n' + 1) * n')) := by
              intro t
              induction t with
              | zero =>
                  intro u _ hu
                  have hu0 : u = 0 := by omega
                  subst hu0; rfl
              | succ t' iht =>
                  intro u ht hu
                  rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map,
                    List.filterMap_cons, List.filterMap_nil]
                  have hhead := iht (t' - k) (by omega) rfl
                  have hmap_cast : (List.finRange t').filterMap ((fun j : Fin (t' + 1) =>
                      match varMap (ParallelKtAndWeakProofBarrier.weakPhpVar (n + 1) n i
                        ⟨j.val, by omega⟩) with
                      | Sum.inl _ => none
                      | Sum.inr w => some (⟨w, true⟩ : Lit ((n' + 1) * n'))) ∘ Fin.castSucc) =
                    (List.finRange (t' - k)).map fun j' =>
                      (⟨ParallelKtAndWeakProofBarrier.weakPhpVar (n' + 1) n' i' ⟨j'.val, by omega⟩,
                        true⟩ : Lit ((n' + 1) * n')) := hhead
                  rw [hmap_cast]
                  have hmap_last : varMap (ParallelKtAndWeakProofBarrier.weakPhpVar (n + 1) n i ⟨t', ht⟩) =
                      if htk : t' < k then Sum.inl false
                      else Sum.inr (phpVar n' i' ⟨t' - k, by omega⟩) := by
                    change varMap (wphpVar (n + 1) n i ⟨t', ht⟩) = _
                    rw [hvarMap_wphp]
                    simp only [varMapOf, hi, ↓reduceDIte]
                    rfl
                  by_cases htk : t' < k
                  · have hu0 : u = 0 := by omega
                    have htk0 : t' - k = 0 := by omega
                    subst hu0
                    have hnil : List.finRange (t' - k) = [] := by rw [htk0]; rfl
                    simp only [Fin.val_last, hmap_last, htk, ↓reduceDIte, hnil, List.map_nil,
                      List.finRange_zero, List.append_nil]
                  · have hu1 : u = (t' - k) + 1 := by omega
                    subst hu1
                    simp only [Fin.val_last, hmap_last, htk, ↓reduceDIte]
                    rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_cons,
                      List.map_nil]
                    rfl
            convert hstep n n' (Nat.le_refl n) rfl
            rename_i j _
            simp only [Function.comp_apply, Fin.eta]
            cases varMap (ParallelKtAndWeakProofBarrier.weakPhpVar (n + 1) n i j) <;> rfl
          rw [heq]
          exact wphpTotalityClause_mem i'
      · by_cases hi1 : i₁ ∈ Bad
        · by_cases hj : (badEquiv ⟨i₁, hi1⟩).val = j.val
          · by_cases hi2 : i₂ ∈ Bad
            · exfalso
              have hne : (badEquiv ⟨i₁, hi1⟩).val ≠ (badEquiv ⟨i₂, hi2⟩).val := fun h => by
                have h1 : (⟨i₁, hi1⟩ : { x // x ∈ Bad }) = ⟨i₂, hi2⟩ :=
                  badEquiv.injective (Fin.ext h)
                have h2 : i₁ = i₂ := congrArg Subtype.val h1
                have h3 : i₁.val = i₂.val := congrArg Fin.val h2
                omega
              have hne2 : (badEquiv ⟨i₂, hi2⟩).val ≠ j.val := by omega
              have hft : clauseFixedTrue varMap (wphpInjectivityClause (n + 1) n i₁ i₂ j) = true := by
                refine List.any_eq_true.mpr ⟨⟨wphpVar (n + 1) n i₂ j, false⟩, by
                  simp [wphpInjectivityClause, ParallelKtAndWeakProofBarrier.weakPhpInjectivityClause,
                    wphpVar], ?_⟩
                dsimp only [litFixedTrue]
                rw [hvarMap_wphp]
                simp only [varMapOf, hi2, ↓reduceDIte, hne2, decide_false, beq_self_eq_true]
              rw [hft] at hnf; cases hnf
            · exfalso
              have hjk : j.val < k := by rw [← hj]; exact (badEquiv ⟨i₁, hi1⟩).isLt
              have hft : clauseFixedTrue varMap (wphpInjectivityClause (n + 1) n i₁ i₂ j) = true := by
                refine List.any_eq_true.mpr ⟨⟨wphpVar (n + 1) n i₂ j, false⟩, by
                  simp [wphpInjectivityClause, ParallelKtAndWeakProofBarrier.weakPhpInjectivityClause,
                    wphpVar], ?_⟩
                dsimp only [litFixedTrue]
                rw [hvarMap_wphp]
                simp only [varMapOf, hi2, hjk, ↓reduceDIte, beq_self_eq_true]
              rw [hft] at hnf; cases hnf
          · exfalso
            have hft : clauseFixedTrue varMap (wphpInjectivityClause (n + 1) n i₁ i₂ j) = true := by
              refine List.any_eq_true.mpr ⟨⟨wphpVar (n + 1) n i₁ j, false⟩, by
                simp [wphpInjectivityClause, ParallelKtAndWeakProofBarrier.weakPhpInjectivityClause,
                  wphpVar], ?_⟩
              dsimp only [litFixedTrue]
              rw [hvarMap_wphp]
              simp only [varMapOf, hi1, ↓reduceDIte, hj, decide_false, beq_self_eq_true]
            rw [hft] at hnf; cases hnf
        · by_cases hj : j.val < k
          · exfalso
            have hft : clauseFixedTrue varMap (wphpInjectivityClause (n + 1) n i₁ i₂ j) = true := by
              refine List.any_eq_true.mpr ⟨⟨wphpVar (n + 1) n i₁ j, false⟩, by
                simp [wphpInjectivityClause, ParallelKtAndWeakProofBarrier.weakPhpInjectivityClause,
                  wphpVar], ?_⟩
              dsimp only [litFixedTrue]
              rw [hvarMap_wphp]
              simp only [varMapOf, hi1, hj, ↓reduceDIte, beq_self_eq_true]
            rw [hft] at hnf; cases hnf
          · by_cases hi2 : i₂ ∈ Bad
            · exfalso
              have hne : (badEquiv ⟨i₂, hi2⟩).val ≠ j.val := by
                have := (badEquiv ⟨i₂, hi2⟩).isLt; omega
              have hft : clauseFixedTrue varMap (wphpInjectivityClause (n + 1) n i₁ i₂ j) = true := by
                refine List.any_eq_true.mpr ⟨⟨wphpVar (n + 1) n i₂ j, false⟩, by
                  simp [wphpInjectivityClause, ParallelKtAndWeakProofBarrier.weakPhpInjectivityClause,
                    wphpVar], ?_⟩
                dsimp only [litFixedTrue]
                rw [hvarMap_wphp]
                simp only [varMapOf, hi2, ↓reduceDIte, hne, decide_false, beq_self_eq_true]
              rw [hft] at hnf; cases hnf
            · let i₁' := goodOrder.symm ⟨i₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₁, hi1⟩⟩
              let i₂' := goodOrder.symm ⟨i₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, hi2⟩⟩
              let j' : Fin n' := ⟨j.val - k, by omega⟩
              have hlt' : i₁'.val < i₂'.val := by
                have hlt_sub : (⟨i₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₁, hi1⟩⟩ :
                    { x : Fin (n + 1) // x ∈ goodSet }) <
                    ⟨i₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, hi2⟩⟩ := hlt
                exact goodOrder.symm.strictMono hlt_sub
              have heq : projClause varMap (wphpInjectivityClause (n + 1) n i₁ i₂ j) =
                  wphpInjectivityClause (n' + 1) n' i₁' i₂' j' := by
                have h1 : varMap (ParallelKtAndWeakProofBarrier.weakPhpVar (n + 1) n i₁ j) =
                    Sum.inr (phpVar n' i₁' j') := by
                  change varMap (wphpVar (n + 1) n i₁ j) = _
                  rw [hvarMap_wphp]
                  simp only [varMapOf, hi1, hj, ↓reduceDIte]
                  rfl
                have h2 : varMap (ParallelKtAndWeakProofBarrier.weakPhpVar (n + 1) n i₂ j) =
                    Sum.inr (phpVar n' i₂' j') := by
                  change varMap (wphpVar (n + 1) n i₂ j) = _
                  rw [hvarMap_wphp]
                  simp only [varMapOf, hi2, hj, ↓reduceDIte]
                  rfl
                dsimp only [projClause, wphpInjectivityClause,
                  ParallelKtAndWeakProofBarrier.weakPhpInjectivityClause, List.filterMap_cons,
                  List.filterMap_nil]
                rw [h1, h2]
                rfl
              rw [heq]
              exact wphpInjectivityClause_mem hlt' j'
      · -- `wphpSurplusCNF` has no functionality clauses, impossible by `mem_fwphpCNF_cases`?
        -- Wait: `wphpCNF` is a subset of `fwphpCNF`, so check directly via `wphpSurplusCNF`:
        exfalso
        dsimp only [wphpSurplusCNF, ParallelKtAndWeakProofBarrier.weakPhpCNF] at hP
        rcases List.mem_append.mp hP with ht | hi
        · obtain ⟨i₀, _, heq⟩ := List.mem_map.mp ht
          have hsign : (⟨wphpVar (n + 1) n ifun j1fun, false⟩ : Lit ((n + 1) * n)) ∈
              ParallelKtAndWeakProofBarrier.weakPhpTotalityClause (n + 1) n i₀ := by
            rw [heq, hfc]; exact List.mem_cons_self
          obtain ⟨j₀, _, hlit⟩ := List.mem_map.mp hsign
          have hsf : true = false := congrArg Lit.sign hlit
          cases hsf
        · obtain ⟨a1, _, h1⟩ := List.mem_flatMap.mp hi
          obtain ⟨a2, ha2, h2⟩ := List.mem_flatMap.mp h1
          obtain ⟨jj, _, heq⟩ := List.mem_map.mp h2
          rw [hfc] at heq
          dsimp only [ParallelKtAndWeakProofBarrier.weakPhpInjectivityClause,
            fwphpFunctionalityClause] at heq
          simp only [List.cons.injEq, Lit.mk.injEq, and_true, true_and] at heq
          have h1' := wphpVar_inj heq.1
          have h2' := wphpVar_inj heq.2
          have hne : a1.val < a2.val := of_decide_eq_true (List.mem_filter.mp ha2).2
          have ha_eq : a1 = a2 := h1'.1.trans h2'.1.symm
          subst ha_eq; exact Nat.lt_irrefl _ hne
    · refine List.mem_append_right _ ?_
      exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hB, by rw [hnf]; rfl⟩, rfl⟩
  let πProj : DAGResProof (phpCNF n' ++ B') := projectDAGResProof varMap hax_proj (π.proof ωStar)
  have hπProj_sz : πProj.size ≤ S :=
    Nat.le_trans (projectDAGResProof_size_and_width_le varMap hax_proj (π.proof ωStar)).1 hszStar
  -- Classify every clause `c' ∈ B'` via `php_narrow_clause_valid_on_bijections_iff`!
  have hB'_class : ∀ c' ∈ B', isTautClause c' ∨ ∃ g ∈ fwphpCNF (n' + 1) n', ∀ lt ∈ g, lt ∈ c' := by
    intro c' hc'
    obtain ⟨c, hcF, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨hcB, hnf⟩ := List.mem_filter.mp hcF
    have hnf' : clauseFixedTrue varMap c = false := by
      cases h : clauseFixedTrue varMap c with
      | false => rfl
      | true => rw [h] at hnf; cases hnf
    have hcw' : clauseWidth (projClause varMap c) < n' :=
      Nat.lt_of_le_of_lt (Nat.le_trans (clauseWidth_projClause_le varMap c)
        (Nat.le_trans (clauseWidth_le_cnfWidth hcB) (hwAux ωStar))) (by omega)
    have hval' : ∀ q : Equiv.Perm (Fin (n' + 1)), Clause.eval (projClause varMap c) (permAssign n' q) = true := by
      intro q
      obtain ⟨p, hunmap, hagree⟩ := hlift_perm q
      rw [hproj_eval c q p hagree hnf']
      exact hGood_sat (unmappedPigeon n p) hunmap c hcB p
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩)
    rcases php_narrow_clause_valid_on_bijections_iff n' (projClause varMap c) hcw' hval' with
        htaut | ⟨i₁, i₂, j, hlt, hsub⟩ | ⟨i, j₁, j₂, hlt, hsub⟩
    · exact Or.inl htaut
    · refine Or.inr ⟨phpInjectivityClause n' i₁ i₂ j, ?_, hsub⟩
      exact mem_fwphpCNF_of_mem_wphpCNF (wphpInjectivityClause_mem hlt j)
    · refine Or.inr ⟨fwphpFunctionalityClause (n' + 1) n' i j₁ j₂,
        fwphpFunctionalityClause_mem i hlt, hsub⟩
  have hphp_sub : ∀ c ∈ phpCNF n', c ∈ fwphpCNF (n' + 1) n' := fun c hc => by
    rw [← wphpSurplusCNF_succ_eq_phpCNF] at hc
    exact mem_fwphpCNF_of_mem_wphpCNF hc
  obtain ⟨δ, hδ⟩ := dagRes_elim_tautologies_and_lift hphp_sub hB'_class πProj
  have hfw_sub_bij : ∀ c ∈ fwphpCNF (n' + 1) n', c ∈ bijectivePHPCNF n' := by
    intro c hc
    apply fphpCNF_subset_bijectivePHPCNF
    rcases List.mem_append.mp hc with hw | hf
    · change c ∈ wphpSurplusCNF (n' + 1) n' at hw
      rw [wphpSurplusCNF_succ_eq_phpCNF] at hw
      exact phpCNF_subset_fphpCNF n' c hw
    · exact List.mem_append_right _ hf
  let δ' : DAGResProof (bijectivePHPCNF n') := dagResProof_mono hfw_sub_bij δ
  exact ⟨n', hn'_ge, hn'_le, ⟨δ, Nat.le_trans hδ (Nat.mul_le_mul_left 2 hπProj_sz)⟩,
    ⟨δ', Nat.le_trans hδ (Nat.mul_le_mul_left 2 hπProj_sz)⟩⟩

/-- **Linear Pigeon-Width Lower Bound for `RandRes` on `phpCNF n` (`randRes_php_pigeonWidth_lb`):**
For `n ≥ 6`, every `RandResProof (phpCNF n) S w errNum errDen` with `AuxWidthLe wAux`,
`wAux < n - n / 3`, and `3 * errNum * n ^ wAux < errDen` induces a deterministic refutation of
`fwphpCNF (n' + 1) n'` (`n' ≥ n - n / 3`) containing a clause of pigeon-width `≥ (n' + 2) / 3`. -/
theorem randRes_php_pigeonWidth_lb {n S w wAux errNum errDen : Nat}
    (hn : 6 ≤ n) (hwLt : wAux < n - n / 3)
    (herr : 3 * errNum * n ^ wAux < errDen)
    (π : RandResProof (phpCNF n) S w errNum errDen)
    (hwAux : π.AuxWidthLe wAux) :
    ∃ n' : Nat, n - n / 3 ≤ n' ∧
      ∃ δ : DAGResProof (fwphpCNF (n' + 1) n'),
        δ.size ≤ 2 * S ∧
        ∃ C ∈ δ.steps.map DAGResStep.clause, (n' + 2) / 3 ≤ pigeonWidth C := by
  obtain ⟨n', hge, _, ⟨δ, hδ⟩, _⟩ := randRes_php_to_bijective_dagRes (by omega) hwLt herr π hwAux
  exact ⟨n', hge, δ, hδ, fwphp_dagRes_pigeonWidth_lb (n' + 1) n' (by omega) δ⟩

private theorem bijectivePHPCNF_clause_len_le (n : Nat) :
    ∀ c ∈ bijectivePHPCNF n, c.length ≤ n + 1 := by
  intro c hc
  dsimp only [bijectivePHPCNF, AC0FregeTseitinCore.fOntoPhpCNF] at hc
  rcases List.mem_append.mp hc with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · rw [← wphpSurplusCNF_succ_eq_phpCNF] at h1
      dsimp only [wphpSurplusCNF, ParallelKtAndWeakProofBarrier.weakPhpCNF] at h1
      rcases List.mem_append.mp h1 with ht | hi
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
        simp [ParallelKtAndWeakProofBarrier.weakPhpTotalityClause]
      · obtain ⟨_, _, h1'⟩ := List.mem_flatMap.mp hi
        obtain ⟨_, _, h2'⟩ := List.mem_flatMap.mp h1'
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2'
        dsimp only [ParallelKtAndWeakProofBarrier.weakPhpInjectivityClause]
        cases n with
        | zero => simp at h2'
        | succ _ => simp
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
      simp [AC0FregeTseitinCore.ontoHoleClause]
  · obtain ⟨_, _, h1'⟩ := List.mem_flatMap.mp h3
    obtain ⟨_, _, h2'⟩ := List.mem_flatMap.mp h1'
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2'
    dsimp only [pigeonFuncClause]
    cases n with
    | zero => simp at h2'
    | succ _ => simp

/-- **Unconditional Exponential `RandRes` Size Lower Bound on `phpCNF n` (`randRes_php_exp_lb`):**
For every `n, m` with `4 ≤ m` and `m ^ 125 ≤ n - n / 3`, and every
`π : RandResProof (phpCNF n) S w errNum errDen` with `AuxWidthLe wAux`, `wAux < n - n / 3`,
and `3 * errNum * n ^ wAux < errDen`:
`2 ^ m ≤ (2 * S * (3 * (n + 1) + 4) + 1) * (2 * ((n + 1) * n) + 2 * (n + 1) + 5) + 1`! -/
theorem randRes_php_exp_lb {n m S w wAux errNum errDen : Nat}
    (hm : 4 ≤ m) (hn : m ^ 125 ≤ n - n / 3)
    (hwLt : wAux < n - n / 3) (herr : 3 * errNum * n ^ wAux < errDen)
    (π : RandResProof (phpCNF n) S w errNum errDen)
    (hwAux : π.AuxWidthLe wAux) :
    2 ^ m ≤ (2 * S * (3 * (n + 1) + 4) + 1) * (2 * ((n + 1) * n) + 2 * (n + 1) + 5) + 1 := by
  have hn2 : 2 ≤ n := by
    have h4 : 4 ≤ m ^ 125 := by
      calc 4 = 4 ^ 1 := by decide
        _ ≤ m ^ 1 := by simpa using hm
        _ ≤ m ^ 125 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  obtain ⟨n', hge, hle, _, ⟨δ', hδ'⟩⟩ :=
    randRes_php_to_bijective_dagRes hn2 hwLt herr π hwAux
  obtain ⟨ρ, hρ⟩ := dagRes_to_ac0Frege_depth1 δ' (n' + 1) (bijectivePHPCNF_clause_len_le n')
  have hlb := bijectivePHP_ac0Frege_exp_lb 1 n' m hm (by
    have h5 : 5 ^ (1 + 2) = 125 := by decide
    rw [h5]; exact Nat.le_trans hn hge) ρ
  have h1 : δ'.size * (3 * (n' + 1) + 4) + 1 ≤ 2 * S * (3 * (n + 1) + 4) + 1 := by
    refine Nat.succ_le_succ (Nat.mul_le_mul hδ' (by omega))
  have h2 : 2 * ((n' + 1) * n') + 2 * (n' + 1) + 5 ≤ 2 * ((n + 1) * n) + 2 * (n + 1) + 5 := by
    have hmul : (n' + 1) * n' ≤ (n + 1) * n := Nat.mul_le_mul (by omega) hle
    omega
  exact Nat.le_trans hlb (Nat.le_trans hρ (Nat.succ_le_succ (Nat.mul_le_mul h1 h2)))

/-! ## Section 4: Strict Proof-Complexity Hierarchy `DAGRes ⊊_p RandRes ⊊_p {Res(⊕), AC⁰[2]-Frege, Frege}` -/

/-- **Unconditional Separation Hierarchy (`randRes_strictly_between_dagRes_and_strong_systems`):**
Unites the two-sided strict positioning of Pudlák–Thapen Random Resolution:
1. **`DAGRes ⊊_p RandRes`:** `DAGRes` embeds with error `0`, while `wphpCNF (2 * n) n` admits
   `O(n²)` error-`1/2` `RandResProof`s against `2 ^ Ω(√n)` deterministic `DAGRes` lower bounds.
2. **`RandRes ⊊_p Res(⊕)` on Expander Tseitin:** `explicitMGTGraph n` Tseitin admits linear-size
   `≤ 2 * n + 1` `ParityExtendedResProof`s, while every `RandResProof` with `AuxWidthLe wAux`
   (`wAux < n / 93`, `3 * errNum * 2 ^ wAux < errDen`) requires width `≥ n / 93` and size
   `≥ 2 ^ ((n / 93 - max 22 wAux) ^ 2 / (176 * n))`.
3. **`RandRes ⊊_p AC⁰[2]-Frege` on 4D-Grid Tseitin:** `gridTseitinCNF m hm` (`N = m ^ 4`) admits
   polynomial-size depth-`6` `AC⁰[2]`-Frege refutations (`≤ 130000000000 * m ^ 12`), while every
   `RandResProof` with `AuxWidthLe wAux` (`wAux < m ^ 3 / 9`, `3 * errNum * 2 ^ wAux < errDen`)
   requires size `≥ 2 ^ ((m ^ 3 / 9 - max 8 wAux) ^ 2 / (32 * m ^ 4))`.
4. **`RandRes ⊊_p Frege` on `phpCNF n`:** `phpCNF n` admits polynomial-size `Frege` refutations
   (`≤ 2 ^ 49 * (n + 2) ^ 19`), while every `RandResProof` with `AuxWidthLe wAux`,
   `wAux < n - n / 3`, and `3 * errNum * n ^ wAux < errDen` requires exponential size
   `2 ^ Ω(n ^ (1 / 125))`. -/
theorem randRes_strictly_between_dagRes_and_strong_systems :
    (∀ {n : Nat} {F : CNF n} (δ : DAGResProof F),
      ∃ π : RandResProof F δ.size δ.width 0 1, π.numOutcomes = 1) ∧
    (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → 1 ≤ n →
      (∃ π : RandResProof (wphpCNF (2 * n) n) (4 * n ^ 2 + n + 2) (2 * n) 1 2,
        π.numOutcomes = 2 * n) ∧
      (∀ δ : DAGResProof (wphpCNF (2 * n) n),
        2 ^ PNP.AC0FregePHPLowerBound.natRoot 2 n < 55 * (n + 1) ^ 4 * δ.size)) ∧
    (∀ (n : Nat), 64 ≤ n →
      ∀ (charge : Fin (simpleGraphToTseitin (explicitMGTGraph n)).numV → Bool),
      totalCharge (simpleGraphToTseitin (explicitMGTGraph n)) charge = true →
      (∃ ρ : ParityExtendedResProof (tseitinCNF (simpleGraphToTseitin (explicitMGTGraph n)) charge),
        ρ.size ≤ 2 * n + 1) ∧
      (∀ {S w wAux errNum errDen : Nat}
        (π : RandResProof (tseitinCNF (simpleGraphToTseitin (explicitMGTGraph n)) charge)
          S w errNum errDen),
        π.AuxWidthLe wAux → wAux < n / 93 → 3 * errNum * 2 ^ wAux < errDen →
        n / 93 ≤ w ∧ 2 ^ ((n / 93 - max 22 wAux) ^ 2 / (176 * n)) ≤ S)) ∧
    (∀ (m : Nat) (hm : 2 ≤ m),
      (∃ ρ : AC02BoundedProof (gridTseitinCNF m hm) 6,
        ρ.proof.symbolSize ≤ 130000000000 * m ^ 12) ∧
      (∀ {S w wAux errNum errDen : Nat}
        (π : RandResProof (gridTseitinCNF m hm) S w errNum errDen),
        π.AuxWidthLe wAux → wAux < m ^ 3 / 9 → 3 * errNum * 2 ^ wAux < errDen →
        m ^ 3 / 9 ≤ w ∧ 2 ^ ((m ^ 3 / 9 - max 8 wAux) ^ 2 / (32 * m ^ 4)) ≤ S)) ∧
    (∀ (n m : Nat), 4 ≤ m → m ^ 125 ≤ n - n / 3 →
      (∃ ρ : FregeRefutation (phpCNF n), ρ.symbolSize ≤ 2 ^ 49 * (n + 2) ^ 19) ∧
      (∀ {S w wAux errNum errDen : Nat}
        (π : RandResProof (phpCNF n) S w errNum errDen),
        π.AuxWidthLe wAux → wAux < n - n / 3 → 3 * errNum * n ^ wAux < errDen →
        2 ^ m ≤ (2 * S * (3 * (n + 1) + 4) + 1) * (2 * ((n + 1) * n) + 2 * (n + 1) + 5) + 1)) := by
  refine ⟨fun δ => ⟨dagRes_le_randRes δ, rfl⟩, dagRes_strictly_below_randRes_via_wphp.2.1,
    ?_, ?_, ?_⟩
  · intro n hn charge hodd
    refine ⟨?_, fun π hwA hwLt herr =>
      randRes_explicit_mgt_tseitin_exp_lb n hn charge hodd π hwA hwLt herr⟩
    simpa [simpleGraphToTseitin] using tseitin_parity_refutation_linear
      (simpleGraphToTseitin (explicitMGTGraph n)) charge hodd
  · intro m hm
    obtain ⟨ρ, _, hsym⟩ := gridTseitin_ac02_poly_refutation m hm
    exact ⟨⟨ρ, hsym⟩, fun π hwA hwLt herr =>
      randRes_grid4_tseitin_exp_lb m hm π hwA hwLt herr⟩
  · intro n m hm hnm
    exact ⟨buss_frege_php_poly_proof n, fun π hwA hwLt herr =>
      randRes_php_exp_lb hm hnm hwLt herr π hwA⟩

end PNP.PudlakThapenRandResLowerBounds
