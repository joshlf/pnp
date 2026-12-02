/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AtseriasOchremiakCSPReductionCore

/-!
# Atserias–Ochremiak Proof-Complexity Simulations Across `Res`, `NS`, `PC`, & `SA`

This module mechanizes the core proof-complexity invariance and preservation theorems of
Albert Atserias and Joanna Ochremiak (*ACM Trans. Comput. Logic* **20**(1), Article 1, pp. 1–46,
2019, `doi:10.1145/3265985`; preliminary version *LICS 2017*) across all four proof systems
`Resolution` (narrow width), `Nullstellensatz` (`NS_R` degree), `Polynomial Calculus` (`PC_R`
degree), and `Sherali–Adams` (`SA` rank):

1. **Sherali–Adams Conical Substitution Engine & Unified CSP Transfer (`Section 1`):**
   - Proves Boolean-evaluation extensionality (`mlPoly_equiv_of_eval_eq`), conical derivability
     (`SADerivesAtDeg`), two-sided zero ideals (`SAZeroDerives`), and the general junta-substitution
     theorem (`sa_junta_subst_deg_le`) lifting `SAProof` degree bounds across positive-junta
     substitutions.
   - Establishes the CSP domain partition-of-unity (`cspCNF_domain_partition_saZero`), exclusivity
     (`cspCNF_excl_saZero`), relation-forbidding (`cspCNF_relForbid_saZero`), telescoping
     clause-transfer (`sum_q_sub_one_add_prod_p_saDerives`), and unified CSP substitution lift
     (`csp_junta_subst_saRank`).
2. **Homomorphic Equivalence & Core Invariance (`Section 2`):**
   - Proves `homEquiv_preserves_resWidth`, `homEquiv_preserves_nsDeg`, `homEquiv_preserves_pcDeg`,
     and `homEquiv_preserves_saRank` (with template-only additive constants), plus the corollaries
     `coreRetract_preserves_all`.
3. **Gadget Expansion for `pp`-Definitions & `pp`-Interpretations (`Section 3`):**
   - Constructs the finite relational expansion `ppInterpExpand I A` (and `ppDefExpand D A`)
     by adjoining witness vertices for `domFormula` and `relFormula` and quotienting equality atoms
     via finite reflexive-symmetric-transitive closure.
   - Proves exact equisatisfiability (`ppInterpExpand_sat_iff`, `ppDefExpand_sat_iff`).
4. **Atserias–Ochremiak Main Invariance Theorems (`Section 4`):**
   - Proves `ppInterp_preserves_resWidth`, `ppInterp_preserves_nsDeg`, `ppInterp_preserves_pcDeg`,
     and `ppInterp_preserves_saRank` for arbitrary `PPInterpWitness B B'`, using sliding-window
     equality-chain consistency for `Res` and constant-degree local witness polynomials for
     `NS`/`PC`/`SA`.
   - Derives `ppDef_preserves_*`, `finitePower_preserves_*`, and `ppConstruct_preserves_*` as
     direct corollaries.

## References

- Albert Atserias and Joanna Ochremiak (2019), *Proof complexity meets algebra*, ACM Trans.
  Comput. Logic 20(1), Article 1, pp. 1–46, `doi:10.1145/3265985` (*LICS 2017*).
- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution width*,
  J. Comput. System Sci. 74(3), 323–334.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace PNP.AtseriasOchremiakProofSimulations

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ThresholdAndNaturalProofsFrontier
  (intSum intSum_nil intSum_cons intSum_append intSum_map intSum_congr
   intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_comm)
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.GalesiThapenPebbleGameCore
open PNP.SheraliAdamsCore hiding litPoly clausePoly
open PNP.AlgebraicProofCore
  (polyDeg polyDeg_X_le polyDeg_neg polyDeg_sum_le polyDeg_bind₁_le
   litPoly clausePoly boolAssign eval_litPoly eval_clausePoly polyDeg_litPoly_le
   polyDeg_clausePoly_le eval_boolAxiom AlgNSRefutation PCProof)
open PNP.MaltsevLinearCSPLowerBounds
  (PCDerivesAtDeg pcDerives_of_eval_bool_zero pc_subst_deg_le)
open PNP.CSPProofComplexityCore (finTupleCons allFinTuples mem_allFinTuples)
open PNP.AtseriasOchremiakCSPReductionCore

/-! ## Section 1: Sherali–Adams Junta-Substitution Engine & Unified CSP Transfer -/

/-- Sum of a list of `JuntaTerm`s as an `MLPoly`. -/
def sumJuntas {n : Nat} (js : List (JuntaTerm n)) : MLPoly n :=
  js.foldr (fun J acc => J.toMLPoly.add acc) (MLPoly.zero n)

/-- Degree bound for `sumJuntas`. -/
theorem sumJuntas_maxDeg_le {n B : Nat} (js : List (JuntaTerm n))
    (hB : ∀ J ∈ js, J.deg ≤ B) : (sumJuntas js).maxDeg ≤ B := by
  induction js with
  | nil => simp [sumJuntas, MLPoly.zero, MLPoly.maxDeg]
  | cons J rest ih =>
      dsimp only [sumJuntas]; rw [List.foldr_cons]
      exact Nat.le_trans (MLPoly.maxDeg_add_le _ _)
        (Nat.max_le.mpr ⟨Nat.le_trans (JuntaTerm.toMLPoly_maxDeg_le J) (hB J List.mem_cons_self),
          ih fun K hK => hB K (List.mem_cons_of_mem _ hK)⟩)

/-- `SADerivesAtDeg` is closed under multiplication by `sumJuntas js` when every `J ∈ js` has
`J.deg ≤ B`. -/
theorem saDerives_mul_sumJuntas {n B d : Nat} {cnf : CNF n}
    (js : List (JuntaTerm n)) (hB : ∀ J ∈ js, J.deg ≤ B) {p : MLPoly n}
    (hp : SADerivesAtDeg cnf d p) :
    SADerivesAtDeg cnf (B + d) ((sumJuntas js).mul p) := by
  induction js with
  | nil =>
      refine saDerives_of_equiv ?_ (saDerives_zero cnf (B + d))
      apply mlPoly_equiv_of_eval_eq; intro a
      simp [sumJuntas, MLPoly.eval_zero, MLPoly.eval_mul]
  | cons J rest ih =>
      have h1 := saDerives_mono (Nat.add_le_add_right (hB J List.mem_cons_self) d)
        (saDerives_mul_junta J hp)
      have h2 := ih fun K hK => hB K (List.mem_cons_of_mem _ hK)
      refine saDerives_of_equiv ?_ (saDerives_add h1 h2)
      apply mlPoly_equiv_of_eval_eq; intro a
      dsimp only [sumJuntas]; simp only [List.foldr_cons, MLPoly.eval_add, MLPoly.eval_mul]; ring

/-- Every `sumJuntas js` with `∀ J ∈ js, J.deg ≤ B` is itself `SADerivesAtDeg cnf B`. -/
theorem saDerives_sumJuntas {n B : Nat} (cnf : CNF n) (js : List (JuntaTerm n))
    (hB : ∀ J ∈ js, J.deg ≤ B) : SADerivesAtDeg cnf B (sumJuntas js) := by
  induction js with
  | nil => exact saDerives_zero cnf B
  | cons J rest ih =>
      exact saDerives_add (saDerives_junta cnf J (hB J List.mem_cons_self))
        (ih fun K hK => hB K (List.mem_cons_of_mem _ hK))

/-- Substitute `P : Fin N_big → MLPoly N_0` into a multilinear polynomial `p : MLPoly N_big`. -/
def substMLPoly {N_big N_0 : Nat} (P : Fin N_big → MLPoly N_0) (p : MLPoly N_big) : MLPoly N_0 :=
  p.terms.foldr (fun mc acc =>
    (MLPoly.scale mc.2 (mc.1.vars.foldr (fun u acc' => (P u).mul acc') (MLPoly.one N_0))).add acc)
    (MLPoly.zero N_0)

/-- Exact evaluation of `substMLPoly P p` at a Boolean assignment `a : Assignment N_0`. -/
theorem substMLPoly_eval {N_big N_0 : Nat} (P : Fin N_big → MLPoly N_0)
    (p : MLPoly N_big) (a : Assignment N_0) :
    (substMLPoly P p).eval a =
      intSum p.terms (fun mc => mc.2 *
        (mc.1.vars.foldr (fun u acc => (P u).eval a * acc) 1)) := by
  have hprod : ∀ us : List (Fin N_big),
      (us.foldr (fun u acc => (P u).mul acc) (MLPoly.one N_0)).eval a =
      us.foldr (fun u acc => (P u).eval a * acc) 1 := by
    intro us; induction us with
    | nil => simp [MLPoly.eval_one]
    | cons u rest ih => simp [MLPoly.eval_mul, ih]
  dsimp only [substMLPoly]
  induction p.terms with
  | nil => simp [MLPoly.eval_zero, intSum_nil]
  | cons mc rest ih =>
      simp only [List.foldr_cons, MLPoly.eval_add, MLPoly.eval_scale, hprod, ih, intSum_cons]

/-- `substMLPoly P` respects `MLPoly.Equiv`. -/
theorem substMLPoly_equiv_of_equiv {N_big N_0 : Nat} (P : Fin N_big → MLPoly N_0)
    {p q : MLPoly N_big} (hpq : p.Equiv q) :
    (substMLPoly P p).Equiv (substMLPoly P q) := by
  apply mlPoly_equiv_of_eval_eq; intro a
  let S := dedupLits ((p.terms ++ q.terms).map Prod.fst)
  have hnd : S.Nodup := nodup_dedupLits _
  have hpS : ∀ mc ∈ p.terms, mc.1 ∈ S := fun mc hm =>
    mem_dedupLits.mpr (List.mem_map.mpr ⟨mc, List.mem_append_left _ hm, rfl⟩)
  have hqS : ∀ mc ∈ q.terms, mc.1 ∈ S := fun mc hm =>
    mem_dedupLits.mpr (List.mem_map.mpr ⟨mc, List.mem_append_right _ hm, rfl⟩)
  let g : Monomial N_big → Int := fun m => m.vars.foldr (fun u acc => (P u).eval a * acc) 1
  rw [substMLPoly_eval, substMLPoly_eval,
    MLPoly.intSum_terms_eq_on_support p S hnd hpS g,
    MLPoly.intSum_terms_eq_on_support q S hnd hqS g]
  exact intSum_congr fun m _ => by rw [hpq m]

/-- `substMLPoly P` preserves constants. -/
theorem substMLPoly_const {N_big N_0 : Nat} (P : Fin N_big → MLPoly N_0) (c : Int) :
    (substMLPoly P (MLPoly.const N_big c)).Equiv (MLPoly.const N_0 c) := by
  apply mlPoly_equiv_of_eval_eq; intro a
  rw [substMLPoly_eval, MLPoly.eval_const]
  dsimp only [MLPoly.const]
  split_ifs with hc
  · subst hc; exact intSum_nil _
  · rw [intSum_cons, intSum_nil]; simp [Monomial.one]

/-- `substMLPoly P` preserves addition. -/
theorem substMLPoly_add {N_big N_0 : Nat} (P : Fin N_big → MLPoly N_0) (p q : MLPoly N_big) :
    (substMLPoly P (p.add q)).Equiv ((substMLPoly P p).add (substMLPoly P q)) := by
  apply mlPoly_equiv_of_eval_eq; intro a
  rw [MLPoly.eval_add, substMLPoly_eval, substMLPoly_eval, substMLPoly_eval]
  exact intSum_append p.terms q.terms _

/-- `substMLPoly P` preserves scaling. -/
theorem substMLPoly_scale {N_big N_0 : Nat} (P : Fin N_big → MLPoly N_0) (c : Int)
    (p : MLPoly N_big) :
    (substMLPoly P (MLPoly.scale c p)).Equiv (MLPoly.scale c (substMLPoly P p)) := by
  apply mlPoly_equiv_of_eval_eq; intro a
  rw [MLPoly.eval_scale, substMLPoly_eval, substMLPoly_eval]
  dsimp only [MLPoly.scale]
  split_ifs with hc
  · subst hc; rw [intSum_nil, zero_mul]
  · rw [intSum_map, intSum_mul_left]; exact intSum_congr fun mc _ => by ring

private theorem substMLPoly_sub {N_big N_0 : Nat} (P : Fin N_big → MLPoly N_0)
    (p q : MLPoly N_big) :
    (substMLPoly P (p.sub q)).Equiv ((substMLPoly P p).sub (substMLPoly P q)) := by
  apply mlPoly_equiv_of_eval_eq; intro a
  dsimp only [MLPoly.sub, MLPoly.neg]
  rw [MLPoly.eval_eq_of_equiv (substMLPoly_add P p _) a, MLPoly.eval_add,
    MLPoly.eval_eq_of_equiv (substMLPoly_scale P (-1) q) a, MLPoly.eval_scale,
    MLPoly.eval_add, MLPoly.eval_scale]

private theorem substMLPoly_one {N_big N_0 : Nat} (P : Fin N_big → MLPoly N_0) :
    (substMLPoly P (MLPoly.one N_big)).Equiv (MLPoly.one N_0) := by
  apply mlPoly_equiv_of_eval_eq; intro a
  rw [substMLPoly_eval, MLPoly.eval_one]; dsimp only [MLPoly.one]
  rw [intSum_cons, intSum_nil]; simp [Monomial.one]

private theorem substMLPoly_var {N_big N_0 : Nat} (P : Fin N_big → MLPoly N_0) (u : Fin N_big) :
    (substMLPoly P (MLPoly.var u)).Equiv (P u) := by
  apply mlPoly_equiv_of_eval_eq; intro a
  rw [substMLPoly_eval]; dsimp only [MLPoly.var]
  rw [intSum_cons, intSum_nil]; simp [Monomial.var]

/-- Degree bound for `substMLPoly P p`. -/
theorem substMLPoly_maxDeg_le {N_big N_0 B : Nat} (P : Fin N_big → MLPoly N_0)
    (hB : ∀ u, (P u).maxDeg ≤ B) (p : MLPoly N_big) :
    (substMLPoly P p).maxDeg ≤ B * p.maxDeg := by
  have hprod : ∀ us : List (Fin N_big),
      (us.foldr (fun u acc => (P u).mul acc) (MLPoly.one N_0)).maxDeg ≤ B * us.length := by
    intro us; induction us with
    | nil =>
        simp only [List.foldr_nil, List.length_nil, Nat.mul_zero]
        rw [MLPoly.maxDeg_le_iff]; intro mc hmc _
        obtain rfl := List.mem_singleton.mp hmc; exact Nat.le_refl 0
    | cons u rest ih =>
        rw [List.foldr_cons, List.length_cons]
        have h1 := MLPoly.maxDeg_mul_le (P u)
          (rest.foldr (fun v acc' => (P v).mul acc') (MLPoly.one N_0))
        have h2 := hB u; have : B * (rest.length + 1) = B + B * rest.length := by ring
        omega
  have hgo : ∀ ts : List (Monomial N_big × Int),
      (∀ mc ∈ ts, mc.2 ≠ 0 → mc.1.vars.length ≤ p.maxDeg) →
      (ts.foldr (fun mc acc =>
          (MLPoly.scale mc.2 (mc.1.vars.foldr (fun u acc' => (P u).mul acc')
            (MLPoly.one N_0))).add acc)
        (MLPoly.zero N_0)).maxDeg ≤ B * p.maxDeg := by
    intro ts hts; induction ts with
    | nil => simp [MLPoly.zero, MLPoly.maxDeg]
    | cons mc rest ih =>
        rw [List.foldr_cons]
        refine Nat.le_trans (MLPoly.maxDeg_add_le _ _)
          (Nat.max_le.mpr ⟨?_, ih fun x hx => hts x (List.mem_cons_of_mem _ hx)⟩)
        by_cases hc : mc.2 = 0
        · rw [MLPoly.maxDeg_le_iff]; intro x hx hx0
          dsimp only [MLPoly.scale] at hx; simp [hc] at hx
        · exact Nat.le_trans (MLPoly.maxDeg_scale_le _ _)
            (Nat.le_trans (hprod mc.1.vars) (Nat.mul_le_mul_left B (hts mc List.mem_cons_self hc)))
  exact hgo p.terms fun mc hmc hne => MLPoly.deg_le_maxDeg_of_mem hmc hne

/-- **Multiplicativity of `substMLPoly` Modulo `SAZeroDerives` (`substMLPoly_mul_saZero`):**
if every `P u` has degree `≤ B` and `(P u).mul (P u) - P u` is `SAZeroDerives cnf_0 D_idem`, then
`(substMLPoly P p).mul (substMLPoly P q) - substMLPoly P (p.mul q)` is
`SAZeroDerives cnf_0 (B * (p.maxDeg + q.maxDeg) + D_idem)`. -/
theorem substMLPoly_mul_saZero {N_big N_0 B D_idem : Nat} {cnf_0 : CNF N_0}
    (P : Fin N_big → MLPoly N_0) (hB : ∀ u, (P u).maxDeg ≤ B)
    (hidem : ∀ u : Fin N_big, SAZeroDerives cnf_0 D_idem (((P u).mul (P u)).sub (P u)))
    (p q : MLPoly N_big) :
    SAZeroDerives cnf_0 (B * (p.maxDeg + q.maxDeg) + D_idem)
      (((substMLPoly P p).mul (substMLPoly P q)).sub (substMLPoly P (p.mul q))) := by
  let evalList (us : List (Fin N_big)) : MLPoly N_0 := us.foldr (fun u acc => (P u).mul acc) (MLPoly.one N_0)
  have hevalList_deg : ∀ us : List (Fin N_big), (evalList us).maxDeg ≤ B * us.length := fun us => by
    induction us with
    | nil =>
        rw [List.length_nil, Nat.mul_zero, MLPoly.maxDeg_le_iff]; intro mc hmc _
        obtain rfl := List.mem_singleton.mp hmc; exact Nat.le_refl 0
    | cons u rest ih =>
        change ((P u).mul (evalList rest)).maxDeg ≤ B * (rest.length + 1)
        have := MLPoly.maxDeg_mul_le (P u) (evalList rest); have := hB u
        have : B * (rest.length + 1) = B + B * rest.length := by ring
        omega
  have hevalList_eval : ∀ (us : List (Fin N_big)) (a : Assignment N_0),
      (evalList us).eval a = us.foldr (fun u acc => (P u).eval a * acc) 1 := fun us a => by
    induction us with | nil => simp [evalList, MLPoly.eval_one] | cons u rest ih => simp [evalList, MLPoly.eval_mul, ih]
  have hevalList_perm : ∀ {xs ys : List (Fin N_big)}, xs.Perm ys → (evalList xs).Equiv (evalList ys) := fun hperm =>
    mlPoly_equiv_of_eval_eq fun a => by
      rw [hevalList_eval, hevalList_eval]
      induction hperm with
      | nil => rfl | cons x _ ih => simp [ih] | swap x y l => simp; ring | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hevalList_mem_dup : ∀ (u : Fin N_big) (xs : List (Fin N_big)), u ∈ xs →
      SAZeroDerives cnf_0 (B * xs.length + D_idem) (((P u).mul (evalList xs)).sub (evalList xs)) := fun u xs hmem => by
    induction xs with
    | nil => cases hmem
    | cons x rest ih =>
        rcases List.mem_cons.mp hmem with rfl | hrest
        · refine saZero_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
              simp [evalList, MLPoly.eval_mul, mlPoly_eval_sub]; ring)
            (saZero_mono (by
              have := hevalList_deg rest; have := Nat.mul_le_mul_left B (show rest.length ≤ rest.length + 1 by omega)
              simp only [List.length_cons]; omega) (saZero_mul_left (evalList rest) (hidem u)))
        · refine saZero_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
              simp [evalList, MLPoly.eval_mul, mlPoly_eval_sub]; ring)
            (saZero_mono (by
              have := hB x; have : B * (rest.length + 1) = B + B * rest.length := by ring
              simp only [List.length_cons]; omega) (saZero_mul_left (P x) (ih hrest)))
  have hmerge : ∀ (xs ys : List (Fin N_big)), ys.Nodup →
      ∃ zs : List (Fin N_big), zs.Nodup ∧ (∀ v, v ∈ zs ↔ v ∈ xs ∨ v ∈ ys) ∧ zs.length ≤ xs.length + ys.length ∧
        SAZeroDerives cnf_0 (B * (xs.length + ys.length) + D_idem)
          (((evalList xs).mul (evalList ys)).sub (evalList zs)) := fun xs ys hys => by
    induction xs with
    | nil =>
        exact ⟨ys, hys, fun _ => by simp, by simp, saZero_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
          simp [evalList, MLPoly.eval_zero, mlPoly_eval_sub, MLPoly.eval_mul, MLPoly.eval_one]) (saZero_zero cnf_0 _)⟩
    | cons x rest ih =>
        obtain ⟨zs, hzs_nd, hzs_iff, hzs_len, hzs_der⟩ := ih
        have hdeg1 : (P x).maxDeg + (B * (rest.length + ys.length) + D_idem) ≤
            B * ((x :: rest).length + ys.length) + D_idem := by
          have := hB x; simp only [List.length_cons]
          have : B * (rest.length + 1 + ys.length) = B + B * (rest.length + ys.length) := by ring
          omega
        by_cases hx : x ∈ zs
        · refine ⟨zs, hzs_nd, (fun v => by
              rw [List.mem_cons, hzs_iff]; constructor
              · rintro (h | h); · exact Or.inl (Or.inr h)
                · exact Or.inr h
              · rintro ((rfl | h) | h); · exact (hzs_iff _).mp hx
                · exact Or.inl h
                · exact Or.inr h),
            by simp only [List.length_cons]; omega, ?_⟩
          refine saZero_of_equiv ?_ (saZero_add (saZero_mono hdeg1 (saZero_mul_left (P x) hzs_der))
            (saZero_mono (by
              have := Nat.mul_le_mul_left B (show zs.length ≤ (x :: rest).length + ys.length by
                simp only [List.length_cons]; omega); omega) (hevalList_mem_dup x zs hx)))
          apply mlPoly_equiv_of_eval_eq; intro a
          simp [evalList, MLPoly.eval_add, mlPoly_eval_sub, MLPoly.eval_mul]; ring
        · refine ⟨x :: zs, List.nodup_cons.mpr ⟨hx, hzs_nd⟩,
            (fun v => by rw [List.mem_cons, List.mem_cons, hzs_iff]; tauto),
            by simp only [List.length_cons]; omega, ?_⟩
          refine saZero_of_equiv ?_ (saZero_mono hdeg1 (saZero_mul_left (P x) hzs_der))
          apply mlPoly_equiv_of_eval_eq; intro a
          simp [evalList, mlPoly_eval_sub, MLPoly.eval_mul]; ring
  have hmono_mul : ∀ (m₁ m₂ : Monomial N_big),
      SAZeroDerives cnf_0 (B * (m₁.vars.length + m₂.vars.length) + D_idem)
        (((evalList m₁.vars).mul (evalList m₂.vars)).sub (evalList (m₁.mul m₂).vars)) := fun m₁ m₂ => by
    obtain ⟨zs, hzs_nd, hzs_iff, _, hzs_der⟩ := hmerge m₁.vars m₂.vars (nodup_of_isMonoSorted m₂.sorted)
    have hmem_mul : ∀ v : Fin N_big, v ∈ (m₁.mul m₂).vars ↔ v ∈ m₁.vars ∨ v ∈ m₂.vars := fun v => by
      let av : Assignment N_big := fun u => decide (u ≠ v)
      have h1 : (m₁.mul m₂).eval av = (m₁.eval av && m₂.eval av) := Monomial.eval_mul m₁ m₂ av
      have hiff : ∀ m : Monomial N_big, v ∈ m.vars ↔ m.eval av = false := fun m => by
        constructor
        · intro hv; cases h : m.eval av with
          | false => rfl | true => have := (monomial_eval_eq_true_iff _ _).mp h v hv; simp [av] at this
        · intro hf; by_contra hnin
          have htr : m.eval av = true :=
            (monomial_eval_eq_true_iff _ _).mpr fun u hu => decide_eq_true fun h => hnin (h ▸ hu)
          rw [htr] at hf; cases hf
      rw [hiff, hiff, hiff, h1]; cases m₁.eval av <;> cases m₂.eval av <;> simp
    have hperm : zs.Perm (m₁.mul m₂).vars :=
      (List.perm_ext_iff_of_nodup hzs_nd (nodup_of_isMonoSorted (m₁.mul m₂).sorted)).mpr fun v => by
        rw [hzs_iff, hmem_mul]
    exact saZero_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
      rw [mlPoly_eval_sub, mlPoly_eval_sub, MLPoly.eval_eq_of_equiv (hevalList_perm hperm) a]) hzs_der
  have hpair_list : ∀ (ts₁ ts₂ : List (Monomial N_big × Int)),
      (∀ mc ∈ ts₁, mc.2 ≠ 0 → mc.1.vars.length ≤ p.maxDeg) → (∀ mc ∈ ts₂, mc.2 ≠ 0 → mc.1.vars.length ≤ q.maxDeg) →
      SAZeroDerives cnf_0 (B * (p.maxDeg + q.maxDeg) + D_idem)
        (((substMLPoly P ⟨ts₁⟩).mul (substMLPoly P ⟨ts₂⟩)).sub (substMLPoly P (MLPoly.mul ⟨ts₁⟩ ⟨ts₂⟩))) := by
    intro ts₁ ts₂ h1 h2; induction ts₁ with
    | nil =>
        exact saZero_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
          rw [MLPoly.eval_zero, mlPoly_eval_sub, MLPoly.eval_mul, substMLPoly_eval, substMLPoly_eval]
          simp [MLPoly.mul, intSum_nil]; rw [substMLPoly_eval, intSum_nil]) (saZero_zero cnf_0 _)
    | cons mc₁ rest₁ ih₁ =>
        have hrest := ih₁ fun x hx => h1 x (List.mem_cons_of_mem _ hx)
        have hhead : SAZeroDerives cnf_0 (B * (p.maxDeg + q.maxDeg) + D_idem)
            (((MLPoly.scale mc₁.2 (evalList mc₁.1.vars)).mul (substMLPoly P ⟨ts₂⟩)).sub
              (substMLPoly P ⟨ts₂.map fun mc₂ => (mc₁.1.mul mc₂.1, mc₁.2 * mc₂.2)⟩)) := by
          by_cases hc₁ : mc₁.2 = 0
          · refine saZero_of_equiv (mlPoly_equiv_of_eval_eq fun a => ?_) (saZero_zero cnf_0 _)
            rw [MLPoly.eval_zero, mlPoly_eval_sub, MLPoly.eval_mul, MLPoly.eval_scale, hc₁,
              zero_mul, zero_mul, substMLPoly_eval, intSum_map]
            have hz : intSum ts₂ (fun mc₂ => (0 * mc₂.2) *
                ((mc₁.1.mul mc₂.1).vars.foldr (fun u acc => (P u).eval a * acc) 1)) = 0 := by
              clear hrest ih₁ h2 h1; induction ts₂ with
              | nil => exact intSum_nil _ | cons _ _ ih => rw [intSum_cons, ih]; simp
            rw [hz]; simp
          · have hlen₁ := h1 mc₁ List.mem_cons_self hc₁
            clear hrest ih₁ h1; induction ts₂ with
            | nil =>
                exact saZero_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
                  simp [substMLPoly, MLPoly.eval_zero, mlPoly_eval_sub, MLPoly.eval_mul]) (saZero_zero cnf_0 _)
            | cons mc₂ rest₂ ih₂ =>
                have hr2 := ih₂ fun x hx => h2 x (List.mem_cons_of_mem _ hx)
                have hsingle : SAZeroDerives cnf_0 (B * (p.maxDeg + q.maxDeg) + D_idem)
                    (((MLPoly.scale mc₁.2 (evalList mc₁.1.vars)).mul (MLPoly.scale mc₂.2 (evalList mc₂.1.vars))).sub
                      (MLPoly.scale (mc₁.2 * mc₂.2) (evalList (mc₁.1.mul mc₂.1).vars))) := by
                  by_cases hc₂ : mc₂.2 = 0
                  · exact saZero_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
                        simp [MLPoly.eval_zero, mlPoly_eval_sub, MLPoly.eval_mul, MLPoly.eval_scale, hc₂])
                      (saZero_zero cnf_0 _)
                  · have hle := Nat.mul_le_mul_left B (Nat.add_le_add hlen₁ (h2 mc₂ List.mem_cons_self hc₂))
                    exact saZero_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
                      simp [mlPoly_eval_sub, MLPoly.eval_mul, MLPoly.eval_scale]; ring)
                      (saZero_scale (mc₁.2 * mc₂.2) (saZero_mono (by omega) (hmono_mul mc₁.1 mc₂.1)))
                exact saZero_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
                  simp only [substMLPoly, List.map_cons, List.foldr_cons, MLPoly.eval_add, mlPoly_eval_sub,
                    MLPoly.eval_mul, MLPoly.eval_scale]; ring) (saZero_add hsingle hr2)
        refine saZero_of_equiv (mlPoly_equiv_of_eval_eq fun a => ?_) (saZero_add hhead hrest)
        have happ : (substMLPoly P (MLPoly.mul ⟨mc₁ :: rest₁⟩ ⟨ts₂⟩)).eval a =
            (substMLPoly P ⟨ts₂.map fun mc₂ => (mc₁.1.mul mc₂.1, mc₁.2 * mc₂.2)⟩).eval a +
            (substMLPoly P (MLPoly.mul ⟨rest₁⟩ ⟨ts₂⟩)).eval a := by
          have hml : (MLPoly.mul ⟨mc₁ :: rest₁⟩ ⟨ts₂⟩) =
              (MLPoly.mk (ts₂.map fun mc₂ => (mc₁.1.mul mc₂.1, mc₁.2 * mc₂.2))).add (MLPoly.mul ⟨rest₁⟩ ⟨ts₂⟩) := rfl
          rw [hml, MLPoly.eval_eq_of_equiv (substMLPoly_add P _ _) a, MLPoly.eval_add]
        have hcons_s : (substMLPoly P ⟨mc₁ :: rest₁⟩).eval a =
            (MLPoly.scale mc₁.2 (evalList mc₁.1.vars)).eval a + (substMLPoly P ⟨rest₁⟩).eval a := by
          simp [substMLPoly, evalList, MLPoly.eval_add]
        rw [MLPoly.eval_add, mlPoly_eval_sub, mlPoly_eval_sub, mlPoly_eval_sub,
          MLPoly.eval_mul, MLPoly.eval_mul, MLPoly.eval_mul, happ, hcons_s]; ring
  exact hpair_list p.terms q.terms
    (fun mc hmc hne => MLPoly.deg_le_maxDeg_of_mem hmc hne) (fun mc hmc hne => MLPoly.deg_le_maxDeg_of_mem hmc hne)

/-- **General Sherali–Adams Junta-Substitution Theorem (`sa_junta_subst_deg_le`):**
given positive/negative junta realizations `posJ, negJ : Fin N_big → List (JuntaTerm N_0)` of
degree `≤ B` with `P u := sumJuntas (posJ u)` and `Q u := sumJuntas (negJ u)`, if:
1. `P u + Q u - 1` is `SAZeroDerives cnf_0 D_comp`,
2. `P u * P u - P u` is `SAZeroDerives cnf_0 D_idem`, and
3. for every clause `c ∈ cnf_big`, `substMLPoly P (saClausePoly c)` is `SADerivesAtDeg cnf_0 D_cl`,
then every `π : SAProof cnf_big` translates into `π' : SAProof cnf_0` with
`π'.degree ≤ B * π.degree + (B + D_cl + D_comp + D_idem)`. -/
theorem sa_junta_subst_deg_le {N_big N_0 B D_cl D_comp D_idem : Nat}
    {cnf_big : CNF N_big} {cnf_0 : CNF N_0} (posJ negJ : Fin N_big → List (JuntaTerm N_0))
    (hBpos : ∀ u, ∀ J ∈ posJ u, J.deg ≤ B) (hBneg : ∀ u, ∀ J ∈ negJ u, J.deg ≤ B)
    (hcomp : ∀ u : Fin N_big, SAZeroDerives cnf_0 D_comp
      (((sumJuntas (posJ u)).add (sumJuntas (negJ u))).sub (MLPoly.one N_0)))
    (hidem : ∀ u : Fin N_big, SAZeroDerives cnf_0 D_idem
      (((sumJuntas (posJ u)).mul (sumJuntas (posJ u))).sub (sumJuntas (posJ u))))
    (hcl : ∀ c ∈ cnf_big, SADerivesAtDeg cnf_0 D_cl (substMLPoly (fun u => sumJuntas (posJ u)) (saClausePoly c)))
    (π : SAProof cnf_big) :
    ∃ π' : SAProof cnf_0, π'.degree ≤ B * π.degree + (B + D_cl + D_comp + D_idem) := by
  let P : Fin N_big → MLPoly N_0 := fun u => sumJuntas (posJ u)
  let Q : Fin N_big → MLPoly N_0 := fun u => sumJuntas (negJ u)
  have hBP : ∀ u, (P u).maxDeg ≤ B := fun u => sumJuntas_maxDeg_le (posJ u) (hBpos u)
  have hBQ : ∀ u, (Q u).maxDeg ≤ B := fun u => sumJuntas_maxDeg_le (negJ u) (hBneg u)
  let D := B * π.degree + (B + D_cl + D_comp + D_idem)
  have hlit_sub : ∀ l : Lit N_big, SAZeroDerives cnf_0 D_comp
      ((substMLPoly P (saLitPoly l)).sub (if l.sign then P l.var else Q l.var)) := fun l => by
    cases hp : l.sign with
    | true =>
        exact saZero_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
          have hlt : saLitPoly l = MLPoly.var l.var := by simp [saLitPoly, PNP.SheraliAdamsCore.litPoly, hp]
          rw [MLPoly.eval_zero, mlPoly_eval_sub, hlt, MLPoly.eval_eq_of_equiv (substMLPoly_var P l.var) a]; simp [P])
          (saZero_zero cnf_0 D_comp)
    | false =>
        refine saZero_of_equiv (mlPoly_equiv_of_eval_eq fun a => ?_) (saZero_neg (hcomp l.var))
        have hlt : (saLitPoly l).Equiv ((MLPoly.one N_big).sub (MLPoly.var l.var)) :=
          mlPoly_equiv_of_eval_eq fun β => by
            rw [PNP.SheraliAdamsCore.litPoly_eval, mlPoly_eval_sub, MLPoly.eval_one, mlPoly_eval_var]
            cases h : β l.var <;> simp [Lit.eval, hp, h]
        rw [mlPoly_eval_neg, mlPoly_eval_sub, MLPoly.eval_add, MLPoly.eval_one, mlPoly_eval_sub,
          MLPoly.eval_eq_of_equiv (substMLPoly_equiv_of_equiv P hlt) a,
          MLPoly.eval_eq_of_equiv (substMLPoly_sub P _ _) a, mlPoly_eval_sub,
          MLPoly.eval_eq_of_equiv (substMLPoly_one P) a, MLPoly.eval_one,
          MLPoly.eval_eq_of_equiv (substMLPoly_var P l.var) a]
        dsimp only [P, Q]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  have hjunta_mul_der : ∀ (ls : List (Lit N_big)) (d₀ : Nat) (q : MLPoly N_0), SADerivesAtDeg cnf_0 d₀ q →
      SADerivesAtDeg cnf_0 (B * ls.length + d₀)
        ((ls.foldr (fun l acc => (if l.sign then P l.var else Q l.var).mul acc) (MLPoly.one N_0)).mul q) := by
    intro ls d₀ q hq; induction ls with
    | nil =>
        simp only [List.foldr_nil, List.length_nil, Nat.mul_zero, Nat.zero_add]
        exact saDerives_of_equiv (MLPoly.one_mul_equiv q).symm hq
    | cons l rest ih =>
        rw [List.foldr_cons, List.length_cons]
        have hstep : SADerivesAtDeg cnf_0 (B + (B * rest.length + d₀))
            ((if l.sign then P l.var else Q l.var).mul
              ((rest.foldr (fun l' acc => (if l'.sign then P l'.var else Q l'.var).mul acc)
                (MLPoly.one N_0)).mul q)) := by
          cases l.sign with
          | true => exact saDerives_mul_sumJuntas (posJ l.var) (hBpos l.var) ih
          | false => exact saDerives_mul_sumJuntas (negJ l.var) (hBneg l.var) ih
        have : B * (rest.length + 1) = B + B * rest.length := by ring
        exact saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => by simp [MLPoly.eval_mul]; ring)
          (saDerives_mono (by omega) hstep)
  have hlist_diff : ∀ (ls : List (Lit N_big)), SAZeroDerives cnf_0 (B * ls.length + D_comp + D_idem)
      ((substMLPoly P (ls.foldr (fun l acc => (saLitPoly l).mul acc) (MLPoly.one N_big))).sub
        (ls.foldr (fun l acc => (if l.sign then P l.var else Q l.var).mul acc) (MLPoly.one N_0))) := fun ls => by
    induction ls with
    | nil =>
        exact saZero_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
          rw [MLPoly.eval_zero, mlPoly_eval_sub, List.foldr_nil, List.foldr_nil,
            MLPoly.eval_eq_of_equiv (substMLPoly_one P) a, MLPoly.eval_one]; ring) (saZero_zero cnf_0 _)
    | cons l rest ih =>
        let tailBig := rest.foldr (fun l' acc => (saLitPoly l').mul acc) (MLPoly.one N_big)
        let R := rest.foldr (fun l' acc => (if l'.sign then P l'.var else Q l'.var).mul acc) (MLPoly.one N_0)
        let L := if l.sign then P l.var else Q l.var
        have hLdeg : L.maxDeg ≤ B := by dsimp only [L]; split_ifs <;> [exact hBP _; exact hBQ _]
        have htailDeg : tailBig.maxDeg ≤ rest.length := by
          clear ih R L hLdeg; induction rest with
          | nil =>
              rw [MLPoly.maxDeg_le_iff]; intro mc hmc _
              obtain rfl := List.mem_singleton.mp hmc; exact Nat.le_refl 0
          | cons l' rs ihr =>
              change ((saLitPoly l').mul _).maxDeg ≤ rs.length + 1
              have := MLPoly.maxDeg_mul_le (saLitPoly l')
                (rs.foldr (fun l'' acc => (saLitPoly l'').mul acc) (MLPoly.one N_big))
              have : (saLitPoly l').maxDeg ≤ 1 := litPoly_maxDeg_le l'
              omega
        have h1 : SAZeroDerives cnf_0 (B * (rest.length + 1) + D_comp + D_idem)
            ((substMLPoly P ((saLitPoly l).mul tailBig)).sub
              ((substMLPoly P (saLitPoly l)).mul (substMLPoly P tailBig))) := by
          have : (saLitPoly l).maxDeg ≤ 1 := litPoly_maxDeg_le l
          have := Nat.mul_le_mul_left B
            (show (saLitPoly l).maxDeg + tailBig.maxDeg ≤ rest.length + 1 by omega)
          exact saZero_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
              rw [mlPoly_eval_neg, mlPoly_eval_sub, mlPoly_eval_sub]; ring)
            (saZero_neg (saZero_mono (by omega) (substMLPoly_mul_saZero P hBP hidem (saLitPoly l) tailBig)))
        have h2 : SAZeroDerives cnf_0 (B * (rest.length + 1) + D_comp + D_idem)
            (((substMLPoly P (saLitPoly l)).sub L).mul (substMLPoly P tailBig)) := by
          have := substMLPoly_maxDeg_le P hBP tailBig
          have := Nat.mul_le_mul_left B (show tailBig.maxDeg ≤ rest.length + 1 by omega)
          exact saZero_of_equiv (mlPoly_equiv_of_eval_eq fun a => by simp [MLPoly.eval_mul, mlPoly_eval_sub]; ring)
            (saZero_mono (by omega) (saZero_mul_left (substMLPoly P tailBig) (hlit_sub l)))
        have h3 : SAZeroDerives cnf_0 (B * (rest.length + 1) + D_comp + D_idem)
            (L.mul ((substMLPoly P tailBig).sub R)) := by
          have : B * (rest.length + 1) = B + B * rest.length := by ring
          exact saZero_mono (by omega) (saZero_mul_left L ih)
        exact saZero_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
            simp only [List.foldr_cons, MLPoly.eval_add, mlPoly_eval_sub, MLPoly.eval_mul]
            dsimp only [L, R, tailBig]; ring)
          (saZero_add h1 (saZero_add h2 h3))
  have hjunta_eq_fold : ∀ J : JuntaTerm N_big,
      J.toMLPoly.Equiv ((dedupLits J.lits).foldr (fun l acc => (saLitPoly l).mul acc) (MLPoly.one N_big)) := fun J =>
    mlPoly_equiv_of_eval_eq fun a => by
      rw [JuntaTerm.toMLPoly_eval]
      have hgo : ∀ ls : List (Lit N_big), (if ls.all (fun l => l.eval a) then (1 : Int) else 0) =
          (ls.foldr (fun l acc => (saLitPoly l).mul acc) (MLPoly.one N_big)).eval a := fun ls => by
        induction ls with
        | nil => simp [MLPoly.eval_one]
        | cons l rest ih =>
            rw [List.all_cons, List.foldr_cons, MLPoly.eval_mul, ← ih, PNP.SheraliAdamsCore.litPoly_eval]
            cases l.eval a <;> simp
      have hded : J.evalBool a = (dedupLits J.lits).all (fun l => l.eval a) := by
        rw [Bool.eq_iff_iff, junta_evalBool_eq_true_iff, List.all_eq_true]
        exact ⟨fun h l hl => h l (mem_dedupLits.mp hl), fun h l hl => h l (mem_dedupLits.mpr hl)⟩
      rw [hded, hgo]
  have hax_term : ∀ t ∈ π.axiomTerms,
      SADerivesAtDeg cnf_0 D
        (substMLPoly P (MLPoly.scale (t.coeff : Int) (t.junta.toMLPoly.mul (saClausePoly t.clause)))) := by
    intro t ht
    have hcl_t : t.clause ∈ cnf_big := of_decide_eq_true (List.all_eq_true.mp π.clauses_valid t ht)
    have hdeg_t : t.junta.deg + clauseAxDeg t.clause ≤ π.degree := π.axiomTerm_deg_le ht
    let ls := dedupLits t.junta.lits
    let prodL := ls.foldr (fun l acc => (if l.sign then P l.var else Q l.var).mul acc) (MLPoly.one N_0)
    have hmul_ls := Nat.mul_le_mul_left B (show ls.length ≤ π.degree by change t.junta.deg ≤ π.degree; omega)
    have h1 : SADerivesAtDeg cnf_0 D (prodL.mul (substMLPoly P (saClausePoly t.clause))) :=
      saDerives_mono (by dsimp only [D]; omega) (hjunta_mul_der ls D_cl _ (hcl t.clause hcl_t))
    have h2 : SAZeroDerives cnf_0 D
        (((substMLPoly P t.junta.toMLPoly).sub prodL).mul (substMLPoly P (saClausePoly t.clause))) := by
      have hcl_deg : (substMLPoly P (saClausePoly t.clause)).maxDeg ≤ B := by
        have hc1 : clauseAxDeg t.clause ≤ 1 := by dsimp only [clauseAxDeg]; split_ifs <;> omega
        simpa using Nat.le_trans (substMLPoly_maxDeg_le P hBP _)
          (Nat.mul_le_mul_left B (Nat.le_trans (clausePoly_maxDeg_le _) hc1))
      have hdiff_j : SAZeroDerives cnf_0 (B * ls.length + D_comp + D_idem)
          ((substMLPoly P t.junta.toMLPoly).sub prodL) :=
        saZero_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
          rw [mlPoly_eval_sub, mlPoly_eval_sub,
            MLPoly.eval_eq_of_equiv (substMLPoly_equiv_of_equiv P (hjunta_eq_fold t.junta)) a])
          (hlist_diff ls)
      refine saZero_of_equiv ?_ (saZero_mono (by dsimp only [D]; omega)
        (saZero_mul_left (substMLPoly P (saClausePoly t.clause)) hdiff_j))
      apply mlPoly_equiv_of_eval_eq; intro a; simp [MLPoly.eval_mul, mlPoly_eval_sub]; ring
    have h3 : SAZeroDerives cnf_0 D (((substMLPoly P t.junta.toMLPoly).mul (substMLPoly P (saClausePoly t.clause))).sub
        (substMLPoly P (t.junta.toMLPoly.mul (saClausePoly t.clause)))) := by
      have := JuntaTerm.toMLPoly_maxDeg_le t.junta
      have : (saClausePoly t.clause).maxDeg ≤ clauseAxDeg t.clause := clausePoly_maxDeg_le t.clause
      have := Nat.mul_le_mul_left B
        (show t.junta.toMLPoly.maxDeg + (saClausePoly t.clause).maxDeg ≤ π.degree by omega)
      exact saZero_mono (by dsimp only [D]; omega)
        (substMLPoly_mul_saZero P hBP hidem t.junta.toMLPoly (saClausePoly t.clause))
    exact saDerives_of_equiv (substMLPoly_scale P (t.coeff : Int) _).symm (saDerives_scale_nat t.coeff
      (saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
          simp [MLPoly.eval_add, mlPoly_eval_sub, MLPoly.eval_mul, mlPoly_eval_neg]; ring)
        (saDerives_add h1 (saDerives_add h2.1 h3.2))))
  have hju_term : ∀ h ∈ π.juntaTerms,
      SADerivesAtDeg cnf_0 D (substMLPoly P (MLPoly.scale (h.coeff : Int) h.junta.toMLPoly)) := by
    intro h hh
    let ls := dedupLits h.junta.lits
    have hmul_ls := Nat.mul_le_mul_left B (show ls.length ≤ π.degree from π.juntaTerm_deg_le hh)
    let prodL := ls.foldr (fun l acc => (if l.sign then P l.var else Q l.var).mul acc) (MLPoly.one N_0)
    have h1 : SADerivesAtDeg cnf_0 D prodL := saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
        rw [MLPoly.eval_mul, JuntaTerm.toMLPoly_eval]; simp [JuntaTerm.one, JuntaTerm.evalBool]; rfl)
      (saDerives_mono (by dsimp only [D]; omega)
        (hjunta_mul_der ls 0 (JuntaTerm.one N_0).toMLPoly (saDerives_junta cnf_0 _ (Nat.zero_le 0))))
    have h2 : SAZeroDerives cnf_0 D ((substMLPoly P h.junta.toMLPoly).sub prodL) :=
      saZero_mono (by dsimp only [D]; omega) (saZero_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
        rw [mlPoly_eval_sub, mlPoly_eval_sub,
          MLPoly.eval_eq_of_equiv (substMLPoly_equiv_of_equiv P (hjunta_eq_fold h.junta)) a]) (hlist_diff ls))
    exact saDerives_of_equiv (substMLPoly_scale P (h.coeff : Int) _).symm (saDerives_scale_nat h.coeff
      (saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => by rw [MLPoly.eval_add, mlPoly_eval_sub]; ring)
        (saDerives_add h1 h2.1)))
  have hfold_der : ∀ {α : Type} (f : α → MLPoly N_big) (ls : List α),
      (∀ x ∈ ls, SADerivesAtDeg cnf_0 D (substMLPoly P (f x))) →
      SADerivesAtDeg cnf_0 D (substMLPoly P (ls.foldr (fun x acc => (f x).add acc) (MLPoly.zero N_big))) := by
    intro α f ls hls; induction ls with
    | nil => exact saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
        rw [List.foldr_nil, MLPoly.eval_zero, substMLPoly_eval]
        simp [MLPoly.zero, intSum_nil]) (saDerives_zero cnf_0 D)
    | cons x xs ih =>
        exact saDerives_of_equiv (substMLPoly_add P _ _).symm
          (saDerives_add (hls x List.mem_cons_self) (ih fun y hy => hls y (List.mem_cons_of_mem _ hy)))
  have htotal : SADerivesAtDeg cnf_0 D (substMLPoly P (saCombPoly π.axiomTerms π.juntaTerms)) :=
    saDerives_of_equiv (substMLPoly_add P _ _).symm
      (saDerives_add (hfold_der _ π.axiomTerms hax_term) (hfold_der _ π.juntaTerms hju_term))
  obtain ⟨axT, juT, hcl', hdeg', heq'⟩ := saDerives_of_equiv
    ((substMLPoly_equiv_of_equiv P ((MLPoly.equivBool_eq_true_iff _ _).mp π.refutes)).trans
      (substMLPoly_const P _)) htotal
  exact ⟨⟨π.denom, π.denom_pos, axT, juT, List.all_eq_true.mpr fun t ht => decide_eq_true (hcl' t ht),
    (MLPoly.equivBool_eq_true_iff _ _).mpr heq'⟩, hdeg'⟩

/-- Pairwise exclusivity `x_{v, a₁} * x_{v, a₂}` is `SAZeroDerives (cspCNF A B) 2` for `a₁ ≠ a₂`. -/
theorem cspCNF_excl_saZero {σ : RelSig} (A B : RelStruct σ) (v : Fin A.dom)
    {a₁ a₂ : Fin B.dom} (hne : a₁ ≠ a₂) :
    SAZeroDerives (cspCNF A B) 2 ((MLPoly.var (cspVar A B v a₁)).mul (MLPoly.var (cspVar A B v a₂))) := by
  have hcl_mem : SADerivesAtDeg (cspCNF A B) 1
      (((MLPoly.one (A.dom * B.dom)).sub (MLPoly.var (cspVar A B v a₁))).sub (MLPoly.var (cspVar A B v a₂))) := by
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
        rw [PNP.SheraliAdamsCore.clausePoly_eval_eq]
        simp only [uniqClause, intSum_cons, intSum_nil, mlPoly_eval_sub, MLPoly.eval_one, mlPoly_eval_var]
        cases h1 : a (cspVar A B v a₁) <;> cases h2 : a (cspVar A B v a₂) <;> simp [Lit.eval, h1, h2])
        (saDerives_clause (uniqClause_mem_cspCNF A B v hlt) (by dsimp only [clauseAxDeg, uniqClause]; simp))
    · exact saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
        rw [PNP.SheraliAdamsCore.clausePoly_eval_eq]
        simp only [uniqClause, intSum_cons, intSum_nil, mlPoly_eval_sub, MLPoly.eval_one, mlPoly_eval_var]
        cases h1 : a (cspVar A B v a₁) <;> cases h2 : a (cspVar A B v a₂) <;> simp [Lit.eval, h1, h2])
        (saDerives_clause (uniqClause_mem_cspCNF A B v hgt) (by dsimp only [clauseAxDeg, uniqClause]; simp))
  refine ⟨saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
      rw [JuntaTerm.toMLPoly_eval, MLPoly.eval_mul, mlPoly_eval_var, mlPoly_eval_var]
      cases h1 : a (cspVar A B v a₁) <;> cases h2 : a (cspVar A B v a₂) <;> simp [JuntaTerm.evalBool, Lit.eval, h1, h2])
    (saDerives_junta (cspCNF A B) ⟨[⟨cspVar A B v a₁, true⟩, ⟨cspVar A B v a₂, true⟩]⟩
      (Nat.le_trans (length_dedupLits_le _) (by simp))), ?_⟩
  let J₁ : JuntaTerm (A.dom * B.dom) := JuntaTerm.ofLit ⟨cspVar A B v a₁, true⟩
  exact saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
      rw [MLPoly.eval_mul, mlPoly_eval_neg, MLPoly.eval_mul, mlPoly_eval_sub, mlPoly_eval_sub,
        MLPoly.eval_one, mlPoly_eval_var, mlPoly_eval_var, JuntaTerm.toMLPoly_eval]
      cases h1 : a (cspVar A B v a₁) <;> cases h2 : a (cspVar A B v a₂) <;>
        simp [J₁, JuntaTerm.ofLit, JuntaTerm.evalBool, Lit.eval, h1])
    (saDerives_mono (by simp [J₁, JuntaTerm.deg_ofLit]) (saDerives_mul_junta J₁ hcl_mem))

/-- **CSP Domain Partition of Unity in Sherali–Adams (`cspCNF_domain_partition_saZero`):**
for every vertex `v : Fin A.dom`, `(∑_{a ∈ B} x_{v, a}) - 1` is `SAZeroDerives` at degree
`max B.dom 2`. -/
theorem cspCNF_domain_partition_saZero {σ : RelSig} (A B : RelStruct σ) (v : Fin A.dom) :
    SAZeroDerives (cspCNF A B) (max B.dom 2)
      (((List.finRange B.dom).foldr (fun a acc => (MLPoly.var (cspVar A B v a)).add acc)
          (MLPoly.zero (A.dom * B.dom))).sub (MLPoly.one (A.dom * B.dom))) := by
  let S := (List.finRange B.dom).foldr (fun a acc => (MLPoly.var (cspVar A B v a)).add acc)
    (MLPoly.zero (A.dom * B.dom))
  have hpos : SADerivesAtDeg (cspCNF A B) (max B.dom 2) (S.sub (MLPoly.one (A.dom * B.dom))) := by
    refine saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => ?_) (saDerives_clause (domainClause_mem_cspCNF A B v)
      (show clauseAxDeg (domainClause A B v) ≤ max B.dom 2 by dsimp only [clauseAxDeg]; split_ifs <;> omega))
    rw [PNP.SheraliAdamsCore.clausePoly_eval_eq, mlPoly_eval_sub, MLPoly.eval_one]
    suffices intSum (domainClause A B v) (fun l => if l.eval a then 1 else 0) = S.eval a by omega
    dsimp only [domainClause, S]
    induction (List.finRange B.dom) with
    | nil => simp [intSum_nil, MLPoly.eval_zero]
    | cons x xs ih =>
        rw [List.map_cons, intSum_cons, List.foldr_cons, MLPoly.eval_add, mlPoly_eval_var, ih]
        cases hx : a (cspVar A B v x) <;> simp [Lit.eval, hx]
  let rec prodSub : ∀ (as : List (Fin B.dom)), as.Nodup →
      SAZeroDerives (cspCNF A B) (max as.length 2)
        ((as.foldr (fun a acc => ((MLPoly.one _).sub (MLPoly.var (cspVar A B v a))).mul acc)
            (MLPoly.one (A.dom * B.dom))).sub
          ((MLPoly.one (A.dom * B.dom)).sub
            (as.foldr (fun a acc => (MLPoly.var (cspVar A B v a)).add acc) (MLPoly.zero (A.dom * B.dom)))))
    | [], _ => saZero_of_equiv (mlPoly_equiv_of_eval_eq fun α => by
        simp [MLPoly.eval_zero, mlPoly_eval_sub, MLPoly.eval_one]) (saZero_zero _ _)
    | [a], _ => saZero_of_equiv (mlPoly_equiv_of_eval_eq fun α => by
        simp [MLPoly.eval_zero, mlPoly_eval_sub, MLPoly.eval_add, MLPoly.eval_mul, MLPoly.eval_one]) (saZero_zero _ _)
    | [a, b], hnd =>
        have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
        saZero_of_equiv (mlPoly_equiv_of_eval_eq fun α => by
          simp [MLPoly.eval_zero, mlPoly_eval_sub, MLPoly.eval_add, MLPoly.eval_mul, MLPoly.eval_one]; ring)
          (cspCNF_excl_saZero A B v hab)
    | a :: b :: c :: rest, hnd => by
        obtain ⟨ha_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
        let Xa := MLPoly.var (cspVar A B v a)
        have h1Xa_deg : ((MLPoly.one (A.dom * B.dom)).sub Xa).maxDeg ≤ 1 :=
          Nat.le_trans (MLPoly.maxDeg_add_le _ _) (Nat.max_le.mpr
            ⟨by rw [MLPoly.maxDeg_le_iff]; intro mc hmc _; obtain rfl := List.mem_singleton.mp hmc; exact Nat.zero_le 1,
             Nat.le_trans (MLPoly.maxDeg_scale_le _ _) (by
               rw [MLPoly.maxDeg_le_iff]; intro m hm _; obtain rfl := List.mem_singleton.mp hm; exact Nat.le_refl 1)⟩)
        have ht1 := saZero_mono (show ((MLPoly.one _).sub Xa).maxDeg + max (b :: c :: rest).length 2 ≤
            max (a :: b :: c :: rest).length 2 by simp only [List.length_cons]; omega)
          (saZero_mul_left ((MLPoly.one _).sub Xa) (prodSub (b :: c :: rest) hrest_nd))
        have hgo : ∀ bs : List (Fin B.dom), (∀ u ∈ bs, a ≠ u) → SAZeroDerives (cspCNF A B) 2
            (Xa.mul (bs.foldr (fun u acc => (MLPoly.var (cspVar A B v u)).add acc) (MLPoly.zero _))) := by
          intro bs hbs; induction bs with
          | nil =>
              exact saZero_of_equiv (mlPoly_equiv_of_eval_eq fun α => by simp [MLPoly.eval_zero, MLPoly.eval_mul])
                (saZero_zero _ 2)
          | cons u bs' ihb =>
              exact saZero_of_equiv (mlPoly_equiv_of_eval_eq fun α => by
                  simp [MLPoly.eval_add, MLPoly.eval_mul, Xa]; ring)
                (saZero_add (cspCNF_excl_saZero A B v (hbs u List.mem_cons_self))
                  (ihb fun w hw => hbs w (List.mem_cons_of_mem _ hw)))
        exact saZero_of_equiv (mlPoly_equiv_of_eval_eq fun α => by
            simp only [List.foldr_cons, MLPoly.eval_add, mlPoly_eval_sub, MLPoly.eval_mul, MLPoly.eval_one, Xa]; ring)
          (saZero_add ht1 (saZero_mono (Nat.le_max_right _ _) (hgo (b :: c :: rest) fun u hu heq => ha_nin (heq ▸ hu))))
  refine ⟨hpos, ?_⟩
  let Jall : JuntaTerm (A.dom * B.dom) := ⟨(List.finRange B.dom).map fun a => ⟨cspVar A B v a, false⟩⟩
  have hJdeg : Jall.deg ≤ max B.dom 2 := by
    have := length_dedupLits_le ((List.finRange B.dom).map fun a => (⟨cspVar A B v a, false⟩ : Lit (A.dom * B.dom)))
    rw [List.length_map, List.length_finRange] at this; dsimp only [Jall, JuntaTerm.deg]; omega
  have hps := prodSub (List.finRange B.dom) (List.nodup_finRange B.dom); rw [List.length_finRange] at hps
  refine saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun α => ?_)
    (saDerives_add (saDerives_junta (cspCNF A B) Jall hJdeg) hps.2)
  have hJeq : Jall.toMLPoly.eval α = ((List.finRange B.dom).foldr
      (fun a acc => ((MLPoly.one _).sub (MLPoly.var (cspVar A B v a))).mul acc)
      (MLPoly.one (A.dom * B.dom))).eval α := by
    rw [JuntaTerm.toMLPoly_eval]
    suffices hgo : ∀ as : List (Fin B.dom),
        (if (as.map fun a => (⟨cspVar A B v a, false⟩ : Lit _)).all (fun l => l.eval α) then (1 : Int) else 0) =
        (as.foldr (fun a acc => ((MLPoly.one _).sub (MLPoly.var (cspVar A B v a))).mul acc) (MLPoly.one _)).eval α by
      simpa [Jall, JuntaTerm.evalBool] using hgo (List.finRange B.dom)
    intro as; induction as with
    | nil => simp [MLPoly.eval_one]
    | cons x xs ih =>
        simp only [List.map_cons, List.all_cons, List.foldr_cons, MLPoly.eval_mul, mlPoly_eval_sub,
          MLPoly.eval_one, mlPoly_eval_var, Lit.eval, ← ih]; cases α (cspVar A B v x) <;> simp
  rw [MLPoly.eval_add, hJeq, mlPoly_eval_neg, mlPoly_eval_sub, mlPoly_eval_neg,
    mlPoly_eval_sub, mlPoly_eval_sub, MLPoly.eval_one]; ring

/-- For every forbidden constraint `(r, t, b)` with `A.rel r t = true` and `B.rel r b = false`,
the monomial product `∏_i x_{t_i, b_i}` is `SAZeroDerives (cspCNF A B) (σ.arity r + 1)`. -/
theorem cspCNF_relForbid_saZero {σ : RelSig} (A B : RelStruct σ) (r : Fin σ.numRel)
    (t : Fin (σ.arity r) → Fin A.dom) (b : Fin (σ.arity r) → Fin B.dom)
    (hA : A.rel r t = true) (hB : B.rel r b = false) :
    SAZeroDerives (cspCNF A B) (σ.arity r + 1)
      ((List.finRange (σ.arity r)).foldr
        (fun i acc => (MLPoly.var (cspVar A B (t i) (b i))).mul acc) (MLPoly.one (A.dom * B.dom))) := by
  let J : JuntaTerm (A.dom * B.dom) := ⟨(List.finRange (σ.arity r)).map fun i => ⟨cspVar A B (t i) (b i), true⟩⟩
  have hJdeg : J.deg ≤ σ.arity r := by
    have := length_dedupLits_le ((List.finRange (σ.arity r)).map fun i => (⟨cspVar A B (t i) (b i), true⟩ : Lit _))
    rw [List.length_map, List.length_finRange] at this; exact this
  have hJeq : J.toMLPoly.Equiv ((List.finRange (σ.arity r)).foldr
      (fun i acc => (MLPoly.var (cspVar A B (t i) (b i))).mul acc) (MLPoly.one (A.dom * B.dom))) :=
    mlPoly_equiv_of_eval_eq fun α => by
      rw [JuntaTerm.toMLPoly_eval]
      suffices hgo : ∀ is : List (Fin (σ.arity r)),
          (if (is.map fun i => (⟨cspVar A B (t i) (b i), true⟩ : Lit _)).all (·.eval α) then (1 : Int) else 0) =
          (is.foldr (fun i acc => (MLPoly.var (cspVar A B (t i) (b i))).mul acc) (MLPoly.one _)).eval α by
        simpa [J, JuntaTerm.evalBool] using hgo (List.finRange (σ.arity r))
      intro is; induction is with
      | nil => simp [MLPoly.eval_one]
      | cons i rest ih =>
          simp only [List.map_cons, List.all_cons, List.foldr_cons, MLPoly.eval_mul, mlPoly_eval_var, Lit.eval, ← ih]
          cases α (cspVar A B (t i) (b i)) <;> simp
  refine ⟨saDerives_of_equiv hJeq (saDerives_junta (cspCNF A B) J (by omega)), ?_⟩
  have hcl := saDerives_clause (relForbidClause_mem_cspCNF A B r t b hA hB)
    (show clauseAxDeg (relForbidClause A B r t b) ≤ 1 by dsimp only [clauseAxDeg]; split_ifs <;> omega)
  refine saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun α => ?_)
    (saDerives_mono (by omega) (saDerives_mul_junta J hcl))
  rw [MLPoly.eval_mul, mlPoly_eval_neg, ← MLPoly.eval_eq_of_equiv hJeq α,
    PNP.SheraliAdamsCore.clausePoly_eval_eq, JuntaTerm.toMLPoly_eval]
  cases hJ : J.evalBool α with
  | false => simp
  | true =>
      have hall : ∀ i : Fin (σ.arity r), α (cspVar A B (t i) (b i)) = true := fun i => by
        simpa [Lit.eval] using (junta_evalBool_eq_true_iff J α).mp hJ
          ⟨cspVar A B (t i) (b i), true⟩ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      have hsum0 : intSum (relForbidClause A B r t b) (fun l => if l.eval α then 1 else 0) = 0 := by
        dsimp only [relForbidClause]
        suffices hgo : ∀ is : List (Fin (σ.arity r)),
            intSum (is.map fun i => (⟨cspVar A B (t i) (b i), false⟩ : Lit _))
              (fun l => if l.eval α then 1 else 0) = 0 from hgo _
        intro is; induction is with
        | nil => exact intSum_nil _
        | cons i rest ih => rw [List.map_cons, intSum_cons, ih]; simp [Lit.eval, hall i]
      rw [hsum0]; simp

/-- **Telescoping Clause-Transfer Lemma (`sum_q_sub_one_add_prod_p_saDerives`):**
for any list of nonnegative junta-sums `(p_i, q_i)` of degree `≤ B` satisfying `p_i + q_i ≡ 1`
modulo `SAZeroDerives cnf D_comp`, `(∑_i q_i) - 1 + ∏_i p_i` is
`SADerivesAtDeg cnf (B * ls.length + D_comp)`. -/
theorem sum_q_sub_one_add_prod_p_saDerives {n B D_comp : Nat} {α : Type} {cnf : CNF n}
    (posJ negJ : α → List (JuntaTerm n)) (hBpos : ∀ x, ∀ J ∈ posJ x, J.deg ≤ B)
    (hBneg : ∀ x, ∀ J ∈ negJ x, J.deg ≤ B)
    (hcomp : ∀ x, SAZeroDerives cnf D_comp (((sumJuntas (posJ x)).add (sumJuntas (negJ x))).sub (MLPoly.one n))) :
    ∀ (ls : List α), SADerivesAtDeg cnf (B * ls.length + D_comp)
      (((ls.foldr (fun x acc => (sumJuntas (negJ x)).add acc) (MLPoly.zero n)).sub (MLPoly.one n)).add
        (ls.foldr (fun x acc => (sumJuntas (posJ x)).mul acc) (MLPoly.one n))) := by
  have h1sub : ∀ (ls : List α), SADerivesAtDeg cnf (B * ls.length + D_comp)
      ((MLPoly.one n).sub (ls.foldr (fun x acc => (sumJuntas (posJ x)).mul acc) (MLPoly.one n))) := fun ls => by
    induction ls with
    | nil =>
        exact saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
          simp [MLPoly.eval_zero, mlPoly_eval_sub, MLPoly.eval_one]) (saDerives_zero cnf _)
    | cons x rest ih =>
        have hstep1 := saDerives_mono (show B + (B * rest.length + D_comp) ≤
            B * (x :: rest).length + D_comp by
            simp only [List.length_cons]
            have : B * (rest.length + 1) = B + B * rest.length := by ring
            omega) (saDerives_mul_sumJuntas (posJ x) (hBpos x) ih)
        have hstep2 : SADerivesAtDeg cnf (B * (x :: rest).length + D_comp) ((MLPoly.one n).sub (sumJuntas (posJ x))) :=
          saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
              simp [MLPoly.eval_add, mlPoly_eval_sub, mlPoly_eval_neg, MLPoly.eval_one]; ring)
            (saDerives_add (saDerives_mono (by
                have : B * (x :: rest).length = B + B * rest.length := by simp only [List.length_cons]; ring
                omega) (saDerives_sumJuntas cnf (negJ x) (hBneg x)))
              (saDerives_mono (Nat.le_add_left _ _) (hcomp x).2))
        exact saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
          simp [List.foldr_cons, MLPoly.eval_add, mlPoly_eval_sub, MLPoly.eval_mul, MLPoly.eval_one]; ring)
          (saDerives_add hstep1 hstep2)
  intro ls; induction ls with
  | nil =>
      exact saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun a => by
        simp [MLPoly.eval_zero, MLPoly.eval_add, mlPoly_eval_sub, MLPoly.eval_one]) (saDerives_zero cnf _)
  | cons x rest ih =>
      have hmul_le : B * rest.length + B ≤ B * (x :: rest).length := by
        simp only [List.length_cons]
        have : B * (rest.length + 1) = B + B * rest.length := by ring
        omega
      have hprod_deg : (rest.foldr (fun y acc => (sumJuntas (posJ y)).mul acc) (MLPoly.one n)).maxDeg ≤
          B * rest.length := by
        clear ih hmul_le; induction rest with
        | nil =>
            rw [List.foldr_nil, MLPoly.maxDeg_le_iff]; intro mc hmc _
            obtain rfl := List.mem_singleton.mp hmc; exact Nat.zero_le _
        | cons y ys ihy =>
            rw [List.foldr_cons, List.length_cons]
            have := MLPoly.maxDeg_mul_le (sumJuntas (posJ y))
              (ys.foldr (fun z acc => (sumJuntas (posJ z)).mul acc) (MLPoly.one n))
            have := sumJuntas_maxDeg_le (posJ y) (hBpos y)
            have : B * (ys.length + 1) = B + B * ys.length := by ring
            omega
      refine saDerives_of_equiv ?_
        (saDerives_add (saDerives_mono (by omega) ih)
          (saDerives_add (saDerives_mono (by omega) (saDerives_mul_sumJuntas (negJ x) (hBneg x) (h1sub rest)))
            (saZero_mono (by omega)
              (saZero_mul_left (rest.foldr (fun y acc => (sumJuntas (posJ y)).mul acc) (MLPoly.one n)) (hcomp x))).1))
      apply mlPoly_equiv_of_eval_eq; intro a
      simp [List.foldr_cons, MLPoly.eval_add, mlPoly_eval_sub, MLPoly.eval_mul, MLPoly.eval_one]; ring

/-- **Unified CSP Sherali–Adams Transfer Theorem (`csp_junta_subst_saRank`):**
given any CSP instance `cspCNF A₁ B₁` and target `cnf₀ : CNF N₀` with nonnegative degree-`≤ B`
junta realizations `posJ, negJ : Fin A₁.dom → Fin B₁.dom → List (JuntaTerm N₀)`, if:
1. `P v a + Q v a - 1` is `SAZeroDerives cnf₀ D_comp`,
2. `P v a * P v a - P v a` is `SAZeroDerives cnf₀ D_idem`,
3. `(∑_a P v a) - 1` is `SAZeroDerives cnf₀ D_dom`, and
4. for every forbidden constraint `(r, t, b)`, `∏_i P (t i) (b i)` is `SAZeroDerives cnf₀ D_rel`,
then `SARankRed B (B + max D_dom (max (B * σ₁.maxArity + D_comp) D_rel) + D_comp + D_idem)`
holds from `cspCNF A₁ B₁` to `cnf₀`. -/
theorem csp_junta_subst_saRank {σ₁ : RelSig} {N₀ B D_comp D_idem D_dom D_rel : Nat}
    (A₁ B₁ : RelStruct σ₁) (cnf₀ : CNF N₀)
    (posJ negJ : Fin A₁.dom → Fin B₁.dom → List (JuntaTerm N₀))
    (hBpos : ∀ v a, ∀ J ∈ posJ v a, J.deg ≤ B) (hBneg : ∀ v a, ∀ J ∈ negJ v a, J.deg ≤ B)
    (hcomp : ∀ v a, SAZeroDerives cnf₀ D_comp (((sumJuntas (posJ v a)).add (sumJuntas (negJ v a))).sub (MLPoly.one N₀)))
    (hidem : ∀ v a, SAZeroDerives cnf₀ D_idem
      (((sumJuntas (posJ v a)).mul (sumJuntas (posJ v a))).sub (sumJuntas (posJ v a))))
    (hdom : ∀ v : Fin A₁.dom, SAZeroDerives cnf₀ D_dom
      (((List.finRange B₁.dom).foldr (fun a acc => (sumJuntas (posJ v a)).add acc)
        (MLPoly.zero N₀)).sub (MLPoly.one N₀)))
    (hrel : ∀ (r : Fin σ₁.numRel) (t : Fin (σ₁.arity r) → Fin A₁.dom) (b : Fin (σ₁.arity r) → Fin B₁.dom),
      A₁.rel r t = true → B₁.rel r b = false → SAZeroDerives cnf₀ D_rel
        ((List.finRange (σ₁.arity r)).foldr (fun i acc => (sumJuntas (posJ (t i) (b i))).mul acc) (MLPoly.one N₀))) :
    SARankRed B (B + max (max D_dom B) (max (B * σ₁.maxArity + D_comp) D_rel) + D_comp + D_idem)
      (cspCNF A₁ B₁) cnf₀ := by
  let posU : Fin (A₁.dom * B₁.dom) → List (JuntaTerm N₀) := fun u => posJ (cspVarVert A₁ B₁ u) (cspVarVal A₁ B₁ u)
  let negU : Fin (A₁.dom * B₁.dom) → List (JuntaTerm N₀) := fun u => negJ (cspVarVert A₁ B₁ u) (cspVarVal A₁ B₁ u)
  let P : Fin (A₁.dom * B₁.dom) → MLPoly N₀ := fun u => sumJuntas (posU u)
  let D_cl := max (max D_dom B) (max (B * σ₁.maxArity + D_comp) D_rel)
  have hcl : ∀ c ∈ cspCNF A₁ B₁, SADerivesAtDeg cnf₀ D_cl (substMLPoly P (saClausePoly c)) := by
    intro c hc; dsimp only [cspCNF] at hc
    rcases List.mem_append.mp hc with h12 | hrel_c
    · rcases List.mem_append.mp h12 with hdom_c | huniq_c
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hdom_c
        refine saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun α => ?_)
          (saDerives_mono (show D_dom ≤ D_cl by dsimp only [D_cl]; omega) (hdom v).1)
        have h1 : (saClausePoly (domainClause A₁ B₁ v)).Equiv
            (((List.finRange B₁.dom).foldr (fun a acc => (MLPoly.var (cspVar A₁ B₁ v a)).add acc)
              (MLPoly.zero _)).sub (MLPoly.one _)) :=
          mlPoly_equiv_of_eval_eq fun β => by
            rw [PNP.SheraliAdamsCore.clausePoly_eval_eq, mlPoly_eval_sub, MLPoly.eval_one]; dsimp only [domainClause]
            suffices hgo : ∀ as : List (Fin B₁.dom),
                intSum (as.map fun a => (⟨cspVar A₁ B₁ v a, true⟩ : Lit _)) (fun l => if l.eval β then 1 else 0) =
                (as.foldr (fun a acc => (MLPoly.var (cspVar A₁ B₁ v a)).add acc) (MLPoly.zero _)).eval β by rw [hgo]
            intro as; induction as with
            | nil => simp [intSum_nil, MLPoly.eval_zero]
            | cons a rest ih =>
                rw [List.map_cons, intSum_cons, List.foldr_cons, MLPoly.eval_add, mlPoly_eval_var, ih]
                cases hba : β (cspVar A₁ B₁ v a) <;> simp [Lit.eval, hba]
        rw [mlPoly_eval_sub, MLPoly.eval_one, MLPoly.eval_eq_of_equiv (substMLPoly_equiv_of_equiv P h1) α,
          MLPoly.eval_eq_of_equiv (substMLPoly_sub P _ _) α, mlPoly_eval_sub,
          MLPoly.eval_eq_of_equiv (substMLPoly_one P) α, MLPoly.eval_one]
        suffices hgo : ∀ as : List (Fin B₁.dom),
            (substMLPoly P (as.foldr (fun a acc => (MLPoly.var (cspVar A₁ B₁ v a)).add acc) (MLPoly.zero _))).eval α =
            (as.foldr (fun a acc => (sumJuntas (posJ v a)).add acc) (MLPoly.zero N₀)).eval α by rw [hgo]
        intro as; induction as with
        | nil => rw [List.foldr_nil, List.foldr_nil, MLPoly.eval_zero, substMLPoly_eval]; simp [MLPoly.zero, intSum_nil]
        | cons a rest ih =>
            rw [List.foldr_cons, List.foldr_cons, MLPoly.eval_eq_of_equiv (substMLPoly_add P _ _) α,
              MLPoly.eval_add, MLPoly.eval_add, ih, MLPoly.eval_eq_of_equiv (substMLPoly_var P _) α]; simp [P, posU]
      · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp huniq_c
        obtain ⟨a₁, _, ha₁⟩ := List.mem_flatMap.mp hv
        obtain ⟨a₂, _, ha₂⟩ := List.mem_filterMap.mp ha₁
        split_ifs at ha₂ with hlt; injection ha₂ with hceq; subst hceq
        have hne : a₁ ≠ a₂ := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
        let remSum : MLPoly N₀ := ((List.finRange B₁.dom).filter fun a => decide (a ≠ a₁ ∧ a ≠ a₂)).foldr
          (fun a acc => (sumJuntas (posJ v a)).add acc) (MLPoly.zero N₀)
        have hrem_der : SADerivesAtDeg cnf₀ B remSum := by
          suffices hgo : ∀ as : List (Fin B₁.dom),
              SADerivesAtDeg cnf₀ B (as.foldr (fun a acc => (sumJuntas (posJ v a)).add acc) (MLPoly.zero N₀)) from hgo _
          intro as; induction as with
          | nil => exact saDerives_zero cnf₀ B
          | cons a rest ih => exact saDerives_add (saDerives_sumJuntas cnf₀ (posJ v a) (hBpos v a)) ih
        refine saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun α => ?_)
          (saDerives_add (saDerives_mono (show B ≤ D_cl by dsimp only [D_cl]; omega) hrem_der)
            (saDerives_mono (show D_dom ≤ D_cl by dsimp only [D_cl]; omega) (hdom v).2))
        have hcl_eq : (saClausePoly (uniqClause A₁ B₁ v a₁ a₂)).Equiv
            (((MLPoly.one _).sub (MLPoly.var (cspVar A₁ B₁ v a₁))).sub (MLPoly.var (cspVar A₁ B₁ v a₂))) :=
          mlPoly_equiv_of_eval_eq fun β => by
            rw [PNP.SheraliAdamsCore.clausePoly_eval_eq]
            simp only [uniqClause, intSum_cons, intSum_nil, mlPoly_eval_sub, MLPoly.eval_one, mlPoly_eval_var]
            cases h1 : β (cspVar A₁ B₁ v a₁) <;> cases h2 : β (cspVar A₁ B₁ v a₂) <;> simp [Lit.eval, h1, h2]
        rw [MLPoly.eval_eq_of_equiv (substMLPoly_equiv_of_equiv P hcl_eq) α,
          MLPoly.eval_eq_of_equiv (substMLPoly_sub P _ _) α, mlPoly_eval_sub,
          MLPoly.eval_eq_of_equiv (substMLPoly_sub P _ _) α, mlPoly_eval_sub,
          MLPoly.eval_eq_of_equiv (substMLPoly_one P) α, MLPoly.eval_one,
          MLPoly.eval_eq_of_equiv (substMLPoly_var P _) α, MLPoly.eval_eq_of_equiv (substMLPoly_var P _) α,
          MLPoly.eval_add, mlPoly_eval_neg, mlPoly_eval_sub, MLPoly.eval_one]
        simp only [P, posU, cspVarVert_cspVar, cspVarVal_cspVar]
        have hgen : ∀ (xs : List (Fin B₁.dom)), xs.Nodup →
            (xs.foldr (fun a acc => (sumJuntas (posJ v a)).add acc) (MLPoly.zero N₀)).eval α =
            (if a₁ ∈ xs then (sumJuntas (posJ v a₁)).eval α else 0) +
            (if a₂ ∈ xs then (sumJuntas (posJ v a₂)).eval α else 0) +
            ((xs.filter fun a => decide (a ≠ a₁ ∧ a ≠ a₂)).foldr
              (fun a acc => (sumJuntas (posJ v a)).add acc) (MLPoly.zero N₀)).eval α := by
          intro xs hxs; induction xs with
          | nil => simp [MLPoly.eval_zero]
          | cons a rest ih =>
              obtain ⟨ha_nin, hrest_nd⟩ := List.nodup_cons.mp hxs
              rw [List.foldr_cons, MLPoly.eval_add, List.filter_cons, ih hrest_nd]
              by_cases h1 : a = a₁
              · subst h1
                simp only [ne_eq, not_true_eq_false, false_and, decide_false, Bool.false_eq_true, ↓reduceIte,
                  List.mem_cons, true_or, hne.symm, false_or, ha_nin]; ring
              · by_cases h2 : a = a₂
                · subst h2
                  simp only [ne_eq, not_true_eq_false, and_false, decide_false, Bool.false_eq_true, ↓reduceIte,
                    List.mem_cons, true_or, hne, false_or, ha_nin]; ring
                · have htr : decide (a ≠ a₁ ∧ a ≠ a₂) = true := decide_eq_true ⟨h1, h2⟩
                  rw [htr]
                  simp only [↓reduceIte, List.foldr_cons, MLPoly.eval_add, List.mem_cons,
                    Ne.symm h1, Ne.symm h2, false_or]; ring
        have hg := hgen (List.finRange B₁.dom) (List.nodup_finRange _)
        simp only [List.mem_finRange, ↓reduceIte] at hg; dsimp only [remSum]; omega
    · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hrel_c
      obtain ⟨t, ht, hbt⟩ := List.mem_flatMap.mp hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hbt
      have hAt : A₁.rel r t = true := (List.mem_filter.mp ht).2
      have hBb : B₁.rel r b = false := by
        have h0 := (List.mem_filter.mp hb).2; cases h2 : B₁.rel r b <;> simp [h2] at h0 ⊢
      have htel := sum_q_sub_one_add_prod_p_saDerives (cnf := cnf₀) (fun i : Fin (σ₁.arity r) => posJ (t i) (b i))
        (fun i : Fin (σ₁.arity r) => negJ (t i) (b i)) (fun i => hBpos _ _) (fun i => hBneg _ _)
        (fun i => hcomp _ _) (List.finRange (σ₁.arity r))
      rw [List.length_finRange] at htel
      have hdeg1 : B * σ₁.arity r + D_comp ≤ D_cl := by
        have := Nat.mul_le_mul_left B (σ₁.arity_le_maxArity r); dsimp only [D_cl]; omega
      have hdiff_q : SAZeroDerives cnf₀ D_comp
          (((List.finRange (σ₁.arity r)).foldr
              (fun i acc => ((MLPoly.one N₀).sub (sumJuntas (posJ (t i) (b i)))).add acc) (MLPoly.zero N₀)).sub
            ((List.finRange (σ₁.arity r)).foldr
              (fun i acc => (sumJuntas (negJ (t i) (b i))).add acc) (MLPoly.zero N₀))) := by
        suffices hgo : ∀ is : List (Fin (σ₁.arity r)), SAZeroDerives cnf₀ D_comp
            ((is.foldr (fun i acc => ((MLPoly.one N₀).sub (sumJuntas (posJ (t i) (b i)))).add acc) (MLPoly.zero N₀)).sub
              (is.foldr (fun i acc => (sumJuntas (negJ (t i) (b i))).add acc) (MLPoly.zero N₀))) from hgo _
        intro is; induction is with
        | nil =>
            exact saZero_of_equiv (mlPoly_equiv_of_eval_eq fun α => by simp [MLPoly.eval_zero, mlPoly_eval_sub])
              (saZero_zero _ _)
        | cons i rest ih =>
            exact saZero_of_equiv (mlPoly_equiv_of_eval_eq fun α => by
                simp [List.foldr_cons, MLPoly.eval_add, mlPoly_eval_sub, mlPoly_eval_neg, MLPoly.eval_one]; ring)
              (saZero_add (saZero_neg (hcomp (t i) (b i))) ih)
      refine saDerives_of_equiv (mlPoly_equiv_of_eval_eq fun α => ?_) (saDerives_add (saDerives_mono hdeg1 htel)
        (saDerives_add (saDerives_mono (show D_rel ≤ D_cl by dsimp only [D_cl]; omega) (hrel r t b hAt hBb).2)
          (saDerives_mono (show D_comp ≤ D_cl by dsimp only [D_cl]; omega) hdiff_q.1)))
      have h1 : (saClausePoly (relForbidClause A₁ B₁ r t b)).Equiv
          (((List.finRange (σ₁.arity r)).foldr (fun i acc =>
            ((MLPoly.one _).sub (MLPoly.var (cspVar A₁ B₁ (t i) (b i)))).add acc)
            (MLPoly.zero _)).sub (MLPoly.one _)) :=
        mlPoly_equiv_of_eval_eq fun β => by
          rw [PNP.SheraliAdamsCore.clausePoly_eval_eq, mlPoly_eval_sub, MLPoly.eval_one]; dsimp only [relForbidClause]
          suffices hgo : ∀ is : List (Fin (σ₁.arity r)),
              intSum (is.map fun i => (⟨cspVar A₁ B₁ (t i) (b i), false⟩ : Lit _))
                (fun l => if l.eval β then 1 else 0) =
              (is.foldr (fun i acc => ((MLPoly.one _).sub (MLPoly.var (cspVar A₁ B₁ (t i) (b i)))).add acc)
                (MLPoly.zero _)).eval β by rw [hgo]
          intro is; induction is with
          | nil => simp [intSum_nil, MLPoly.eval_zero]
          | cons i rest ih =>
              rw [List.map_cons, intSum_cons, List.foldr_cons, MLPoly.eval_add, mlPoly_eval_sub,
                MLPoly.eval_one, mlPoly_eval_var, ih]
              cases hbi : β (cspVar A₁ B₁ (t i) (b i)) <;> simp [Lit.eval, hbi]
      rw [MLPoly.eval_eq_of_equiv (substMLPoly_equiv_of_equiv P h1) α,
        MLPoly.eval_eq_of_equiv (substMLPoly_sub P _ _) α, mlPoly_eval_sub,
        MLPoly.eval_eq_of_equiv (substMLPoly_one P) α, MLPoly.eval_one]
      suffices hgo : ∀ is : List (Fin (σ₁.arity r)),
          (substMLPoly P (is.foldr (fun i acc =>
            ((MLPoly.one _).sub (MLPoly.var (cspVar A₁ B₁ (t i) (b i)))).add acc) (MLPoly.zero _))).eval α =
          (is.foldr (fun i acc =>
            ((MLPoly.one N₀).sub (sumJuntas (posJ (t i) (b i)))).add acc) (MLPoly.zero N₀)).eval α by
        rw [hgo, MLPoly.eval_add, MLPoly.eval_add, MLPoly.eval_add, mlPoly_eval_sub,
          MLPoly.eval_one, mlPoly_eval_neg, mlPoly_eval_sub]; ring
      intro is; induction is with
      | nil => rw [List.foldr_nil, List.foldr_nil, MLPoly.eval_zero, substMLPoly_eval]; simp [MLPoly.zero, intSum_nil]
      | cons i rest ih =>
          rw [List.foldr_cons, List.foldr_cons, MLPoly.eval_eq_of_equiv (substMLPoly_add P _ _) α,
            MLPoly.eval_add, MLPoly.eval_add, ih]
          congr 1
          rw [MLPoly.eval_eq_of_equiv (substMLPoly_sub P _ _) α, mlPoly_eval_sub,
            MLPoly.eval_eq_of_equiv (substMLPoly_one P) α, MLPoly.eval_one,
            MLPoly.eval_eq_of_equiv (substMLPoly_var P _) α, mlPoly_eval_sub, MLPoly.eval_one]; simp [P, posU]
  refine ⟨fun {d} ⟨π, hπ⟩ => ?_⟩
  obtain ⟨π', hπ'⟩ := sa_junta_subst_deg_le posU negU
    (fun u => hBpos _ _) (fun u => hBneg _ _) (fun u => hcomp _ _) (fun u => hidem _ _) hcl π
  refine ⟨π', le_trans hπ' ?_⟩; have := Nat.mul_le_mul_left B hπ; dsimp only [D_cl] at *; omega

private theorem isMonoSorted_filter_of_chain {n : Nat} (p : Fin n → Bool) :
    ∀ {ls : List (Fin n)}, List.IsChain (fun a b => a.val < b.val) ls →
      IsMonoSorted (ls.filter p) = true := by
  intro ls hch
  have hch_f : List.IsChain (fun a b => a.val < b.val) (ls.filter p) := by
    induction ls with
    | nil => simp
    | cons x xs ih =>
        rw [List.filter_cons]; cases p x with
        | false => exact ih (List.IsChain.tail hch)
        | true =>
            exact List.isChain_iff_pairwise.mpr (List.pairwise_cons.mpr
              ⟨fun y hy => (List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hch)).1 y
                  (List.mem_filter.mp hy).1,
                List.isChain_iff_pairwise.mp (ih (List.IsChain.tail hch))⟩)
  suffices hgo : ∀ xs : List (Fin n), List.IsChain (fun a b : Fin n => a.val < b.val) xs → IsMonoSorted xs from
    hgo _ hch_f
  intro xs; induction xs with
  | nil => intro _; rfl
  | cons a rest ih =>
      intro hch'; cases rest with
      | nil => rfl
      | cons b bs =>
          dsimp only [IsMonoSorted]
          have hab : a.val < b.val :=
            ((List.isChain_cons_cons (R := fun x y : Fin n => x.val < y.val)).mp hch').1
          simp only [decide_eq_true hab, Bool.true_and]; exact ih (List.IsChain.tail hch')

private def monomialOfFinsupp {n : Nat} (μ : Fin n →₀ Nat) : Monomial n where
  vars := (List.finRange n).filter fun i => decide (0 < μ i)
  sorted := isMonoSorted_filter_of_chain _ (by
    rw [List.isChain_iff_pairwise, List.pairwise_iff_getElem]; intro i j hi hj hij; simpa using hij)

private theorem monomialOfFinsupp_len_le {n : Nat} (μ : Fin n →₀ Nat) :
    (monomialOfFinsupp μ).vars.length ≤ μ.sum fun _ e => e := by
  dsimp only [monomialOfFinsupp]
  have hcard : ((List.finRange n).filter fun i => decide (0 < μ i)).length ≤ μ.support.card := by
    simpa [Finset.length_toList] using nodup_length_le_of_subset _ μ.support.toList
      ((List.nodup_finRange n).filter _) fun i hi => Finset.mem_toList.mpr
        (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (of_decide_eq_true (List.mem_filter.mp hi).2)))
  exact le_trans hcard (by
    change μ.support.card ≤ ∑ i ∈ μ.support, μ i
    simpa using Finset.card_nsmul_le_sum μ.support (fun i => μ i) 1
      (fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)))

/-- Multilinearization of an integer `MvPolynomial` into an `MLPoly` agreeing on all `{0, 1}`
assignments. -/
noncomputable def mvToML {n : Nat} (p : MvPolynomial (Fin n) Int) : MLPoly n :=
  ⟨p.support.toList.map fun μ => (monomialOfFinsupp μ, p.coeff μ)⟩

/-- `mvToML` preserves the total-degree bound: `(mvToML p).maxDeg ≤ polyDeg p`. -/
theorem mvToML_maxDeg_le {n : Nat} (p : MvPolynomial (Fin n) Int) :
    (mvToML p).maxDeg ≤ polyDeg p := by
  rw [MLPoly.maxDeg_le_iff]; intro mc hmc _
  obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hmc
  exact le_trans (monomialOfFinsupp_len_le μ)
    (Finset.le_sup (f := fun s => s.sum fun _ e => e) (Finset.mem_toList.mp hμ))

/-- `mvToML p` evaluates identically to `p` on every `{0, 1}` assignment `α`. -/
theorem mvToML_eval {n : Nat} (p : MvPolynomial (Fin n) Int) (α : Assignment n) :
    (mvToML p).eval α = MvPolynomial.eval (boolAssign Int α) p := by
  dsimp only [mvToML, MLPoly.eval]; rw [intSum_map, MvPolynomial.eval_eq']
  have hgo : ∀ (ls : List (Fin n →₀ Nat)) (f : (Fin n →₀ Nat) → Int), intSum ls f = (ls.map f).sum := by
    intro ls f; induction ls with
    | nil => exact intSum_nil f
    | cons x xs ih => rw [intSum_cons, List.map_cons, List.sum_cons, ih]
  rw [hgo, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList, ← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hprod : ∏ i ∈ μ.support, (boolAssign Int α i) ^ (μ i) =
      if (monomialOfFinsupp μ).eval α then 1 else 0 := by
    by_cases hall : ∀ i ∈ μ.support, α i = true
    · have hm : (monomialOfFinsupp μ).eval α = true := (monomial_eval_eq_true_iff _ _).mpr fun i hi =>
        hall i (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (of_decide_eq_true (List.mem_filter.mp hi).2)))
      rw [hm]; simp only [↓reduceIte]; exact Finset.prod_eq_one fun i hi => by simp [boolAssign, hall i hi]
    · push Not at hall; obtain ⟨i, hi, hfa⟩ := hall
      have hpos : 0 < μ i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hmf : (monomialOfFinsupp μ).eval α = false := by
        cases h : (monomialOfFinsupp μ).eval α with
        | false => rfl
        | true => exact absurd ((monomial_eval_eq_true_iff _ _).mp h i
            (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hpos⟩)) hfa
      have hαf : α i = false := by cases hv : α i <;> simp [hv] at hfa ⊢
      rw [hmf]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact Finset.prod_eq_zero hi (by simp [boolAssign, hαf, Nat.ne_of_gt hpos])
  have hpu : ∏ i : Fin n, (boolAssign Int α i) ^ (μ i) = ∏ i ∈ μ.support, (boolAssign Int α i) ^ (μ i) :=
    (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
      simp [Finsupp.notMem_support_iff.mp hi]).symm
  rw [hpu, hprod]; split_ifs <;> ring

private theorem polyDeg_prod_X_int_eq {n k : Nat} (f : Fin k → Fin n) :
    polyDeg (∏ i : Fin k, (MvPolynomial.X (f i) : MvPolynomial (Fin n) Int)) = k := by
  have hmono : ∀ (s : Finset (Fin k)), (∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial (Fin n) Int)) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (f i) 1) (1 : Int) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hmono, polyDeg, MvPolynomial.totalDegree_monomial _ (by decide : (1 : Int) ≠ 0)]
  have hsum : ∀ (s : Finset (Fin k)), (∑ i ∈ s, Finsupp.single (f i) 1).sum (fun _ e => e) = s.card := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, ih, Nat.add_comm]
  simpa using hsum Finset.univ

/-- **Integer Nullstellensatz to Sherali–Adams Zero-Ideal Bridge (`saZero_of_nsDerives_int`):**
every degree-`≤ d` integer Nullstellensatz derivation from `cspPolySys Int A B` yields a
degree-`≤ d + max B.dom 2` two-sided Sherali–Adams zero derivation from `cspCNF A B` of its
multilinearization `mvToML p`. -/
theorem saZero_of_nsDerives_int {σ : RelSig} (A B : RelStruct σ) {d : Nat}
    {p : MvPolynomial (Fin (A.dom * B.dom)) Int}
    (h : NSDerivesAtDeg Int (cspPolySys Int A B) d p) :
    SAZeroDerives (cspCNF A B) (d + max B.dom 2) (mvToML p) := by
  obtain ⟨axP, hl, bP, hsum, haxd, _⟩ := h
  let sys := cspPolySys Int A B; let nAx := sys.length
  have hterm : ∀ j ∈ List.finRange nAx, SAZeroDerives (cspCNF A B) (d + max B.dom 2)
      ((mvToML (axP[j.val]'(hl.symm ▸ j.isLt))).mul (mvToML (sys[j.val]))) := by
    intro j _
    let q := axP[j.val]'(hl.symm ▸ j.isLt); let a := sys[j.val]
    have ha_mem : a ∈ cspPolySys Int A B := List.getElem_mem j.isLt
    rcases haxd j with hq0 | ha0 | hdeg
    · exact saZero_of_equiv (mlPoly_equiv_of_eval_eq fun α => by
        rw [MLPoly.eval_zero, MLPoly.eval_mul, mvToML_eval, hq0, map_zero, zero_mul]) (saZero_zero _ _)
    · exact saZero_of_equiv (mlPoly_equiv_of_eval_eq fun α => by
        have ha0' : sys[j.val] = 0 := ha0
        rw [MLPoly.eval_zero, MLPoly.eval_mul, mvToML_eval, mvToML_eval, ha0', map_zero, mul_zero]) (saZero_zero _ _)
    · have hdeg' : polyDeg q + polyDeg a ≤ d := hdeg
      have hqm := mvToML_maxDeg_le q
      dsimp only [cspPolySys] at ha_mem
      rcases List.mem_append.mp ha_mem with h12 | hrel_m
      · rcases List.mem_append.mp h12 with hdom_m | hexcl_m
        · obtain ⟨v, _, hav⟩ := List.mem_map.mp hdom_m
          have hav' : domainPoly Int A B v = sys[j.val] := hav
          refine saZero_mono (by omega) (saZero_mul_left (mvToML q)
            (saZero_of_equiv (mlPoly_equiv_of_eval_eq fun α => ?_) (cspCNF_domain_partition_saZero A B v)))
          rw [mlPoly_eval_sub, MLPoly.eval_one, mvToML_eval, ← hav', domainPoly, map_sub, map_sum, map_one]
          congr 1; rw [Fin.sum_univ_def]
          induction (List.finRange B.dom) with
          | nil => simp [MLPoly.eval_zero]
          | cons x xs ih =>
              rw [List.foldr_cons, List.map_cons, List.sum_cons, MLPoly.eval_add, mlPoly_eval_var, ih]
              simp [boolAssign]
        · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hexcl_m
          obtain ⟨a₁, _, ha₁⟩ := List.mem_flatMap.mp hv
          obtain ⟨a₂, _, ha₂⟩ := List.mem_filterMap.mp ha₁
          split_ifs at ha₂ with hne; injection ha₂ with hae
          have hae' : exclPoly Int A B v a₁ a₂ = sys[j.val] := hae
          refine saZero_mono (by omega) (saZero_mul_left (mvToML q)
            (saZero_of_equiv (mlPoly_equiv_of_eval_eq fun α => by
              rw [MLPoly.eval_mul, mlPoly_eval_var, mlPoly_eval_var, mvToML_eval, ← hae', exclPoly, map_mul]
              simp [boolAssign]) (cspCNF_excl_saZero A B v hne)))
      · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hrel_m
        obtain ⟨t, ht, hbt⟩ := List.mem_flatMap.mp hr
        obtain ⟨b, hb, hab⟩ := List.mem_map.mp hbt
        have hAt : A.rel r t = true := (List.mem_filter.mp ht).2
        have hBb : B.rel r b = false := by
          have h0 := (List.mem_filter.mp hb).2; cases h2 : B.rel r b <;> simp [h2] at h0 ⊢
        have hab' : relForbidPoly Int A B r t b = sys[j.val] := hab
        have hdeg_a : polyDeg a = σ.arity r := by rw [← hab]; exact polyDeg_prod_X_int_eq _
        refine saZero_mono (by omega) (saZero_mul_left (mvToML q)
          (saZero_of_equiv (mlPoly_equiv_of_eval_eq fun α => ?_) (cspCNF_relForbid_saZero A B r t b hAt hBb)))
        rw [mvToML_eval, ← hab', relForbidPoly, map_prod, Fin.prod_univ_def]
        induction (List.finRange (σ.arity r)) with
        | nil => simp [MLPoly.eval_one]
        | cons i rs ih =>
            rw [List.foldr_cons, List.map_cons, List.prod_cons, MLPoly.eval_mul, mlPoly_eval_var, ih]
            simp [boolAssign]
  refine saZero_of_equiv (mlPoly_equiv_of_eval_eq fun α => ?_) (saZero_sum (List.finRange nAx) _ hterm)
  rw [mvToML_eval, ← hsum, map_add, map_sum, map_sum]
  have hbool0 : ∑ i : Fin (A.dom * B.dom), MvPolynomial.eval (boolAssign Int α)
      (bP i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [map_mul, eval_boolAxiom, mul_zero]
  rw [hbool0, add_zero, Fin.sum_univ_def]
  induction (List.finRange nAx) with
  | nil => simp [MLPoly.eval_zero]
  | cons j rest ih =>
      rw [List.foldr_cons, List.map_cons, List.sum_cons, MLPoly.eval_add, MLPoly.eval_mul,
        mvToML_eval, mvToML_eval, ih, map_mul]

/-- **Generic Integer-NS to `SARankRed` Transfer (`csp_saRank_of_ns_juntas`):** given any degree-`≤ D`
integer Nullstellensatz polynomial substitution `θ` from `cspPolySys Int A₁ B₁` to
`cspPolySys Int A₂ B₂` whose coordinate images are realized by degree-`≤ m` nonnegative junta sums
`posJ u b`, derives `SARankRed` automatically by setting `negJ u b := ∑_{b' ≠ b} posJ u b'` and
invoking `saZero_of_nsDerives_int` + `csp_junta_subst_saRank`. -/
theorem csp_saRank_of_ns_juntas {σ₁ σ₂ : RelSig} {m D : Nat}
    (A₁ B₁ : RelStruct σ₁) (A₂ B₂ : RelStruct σ₂)
    (θ : Fin (A₁.dom * B₁.dom) → MvPolynomial (Fin (A₂.dom * B₂.dom)) Int)
    (posJ : Fin A₁.dom → Fin B₁.dom → List (JuntaTerm (A₂.dom * B₂.dom)))
    (hBpos : ∀ u b, ∀ J ∈ posJ u b, J.deg ≤ m)
    (heval : ∀ u b α,
      (sumJuntas (posJ u b)).eval α = MvPolynomial.eval (boolAssign Int α) (θ (cspVar A₁ B₁ u b)))
    (hax : ∀ p ∈ cspPolySys Int A₁ B₁,
      NSDerivesAtDeg Int (cspPolySys Int A₂ B₂) D (MvPolynomial.bind₁ θ p))
    (hbool : ∀ u, NSDerivesAtDeg Int (cspPolySys Int A₂ B₂) D (θ u ^ 2 - θ u)) :
    let D' := D + max B₂.dom 2
    SARankRed m (m + max (max D' m) (max (m * σ₁.maxArity + D') D') + D' + D')
      (cspCNF A₁ B₁) (cspCNF A₂ B₂) := by
  intro D'
  let negJ : Fin A₁.dom → Fin B₁.dom → List (JuntaTerm (A₂.dom * B₂.dom)) := fun u b =>
    ((List.finRange B₁.dom).filter fun b' => decide (b' ≠ b)).flatMap fun b' => posJ u b'
  have hBneg : ∀ u b, ∀ J ∈ negJ u b, J.deg ≤ m := fun u b J hJ => by
    obtain ⟨b', _, hJ'⟩ := List.mem_flatMap.mp hJ; exact hBpos u b' J hJ'
  have hdom_sa : ∀ u, SAZeroDerives (cspCNF A₂ B₂) D'
      (((List.finRange B₁.dom).foldr (fun b acc => (sumJuntas (posJ u b)).add acc)
          (MLPoly.zero _)).sub (MLPoly.one _)) := fun u => by
    refine saZero_of_equiv (mlPoly_equiv_of_eval_eq fun α => ?_)
      (saZero_of_nsDerives_int A₂ B₂ (hax _ (domainPoly_mem_cspPolySys Int A₁ B₁ u)))
    rw [mvToML_eval, domainPoly, map_sub, map_sum, map_one, map_sub, map_sum, map_one,
      mlPoly_eval_sub, MLPoly.eval_one, Fin.sum_univ_def]; congr 1
    induction (List.finRange B₁.dom) with
    | nil => simp [MLPoly.eval_zero]
    | cons b bs ih =>
        rw [List.foldr_cons, List.map_cons, List.sum_cons, MLPoly.eval_add, ih, MvPolynomial.bind₁_X_right, heval]
  refine csp_junta_subst_saRank (B := m) (D_comp := D') (D_idem := D') (D_dom := D') (D_rel := D')
    A₁ B₁ (cspCNF A₂ B₂) posJ negJ hBpos hBneg ?_ ?_ hdom_sa ?_
  · intro u b
    refine saZero_of_equiv (mlPoly_equiv_of_eval_eq fun α => ?_) (hdom_sa u)
    rw [mlPoly_eval_sub, mlPoly_eval_sub, MLPoly.eval_add, MLPoly.eval_one]; congr 1
    have hflat : ∀ ls : List (Fin B₁.dom), (sumJuntas (ls.flatMap fun b' => posJ u b')).eval α =
        (ls.foldr (fun b' acc => (sumJuntas (posJ u b')).add acc) (MLPoly.zero _)).eval α := fun ls => by
      induction ls with
      | nil => simp [sumJuntas, MLPoly.eval_zero]
      | cons b' bs ih =>
          rw [List.flatMap_cons, List.foldr_cons, MLPoly.eval_add, ← ih]; clear ih; dsimp only [sumJuntas]
          induction (posJ u b') with
          | nil => simp [MLPoly.eval_zero]
          | cons J Js ihJ =>
              rw [List.cons_append, List.foldr_cons, List.foldr_cons, MLPoly.eval_add, MLPoly.eval_add, ihJ]; ring
    have hsplit : ∀ ls : List (Fin B₁.dom), ls.Nodup → b ∈ ls →
        (ls.foldr (fun b' acc => (sumJuntas (posJ u b')).add acc) (MLPoly.zero _)).eval α =
        (sumJuntas (posJ u b)).eval α + ((ls.filter fun b' => decide (b' ≠ b)).foldr
          (fun b' acc => (sumJuntas (posJ u b')).add acc) (MLPoly.zero _)).eval α := by
      intro ls hnd hmem; induction ls with
      | nil => cases hmem
      | cons x xs ih =>
          obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
          rw [List.foldr_cons, MLPoly.eval_add, List.filter_cons]
          rcases List.mem_cons.mp hmem with hbx | hrest
          · subst hbx
            have hflt : xs.filter (fun b' => decide (b' ≠ b)) = xs :=
              List.filter_eq_self.mpr fun y hy => decide_eq_true fun heq => hx_nin (heq ▸ hy)
            rw [decide_eq_false (not_not.mpr rfl), hflt]; simp only [Bool.false_eq_true, ↓reduceIte]
          · have hne : x ≠ b := fun heq => hx_nin (heq ▸ hrest)
            simp [hne, MLPoly.eval_add, ih hxs_nd hrest]; ring
    rw [hflat, hsplit (List.finRange B₁.dom) (List.nodup_finRange _) (List.mem_finRange b)]
  · intro u b
    refine saZero_of_equiv (mlPoly_equiv_of_eval_eq fun α => by
      rw [mvToML_eval, map_sub, map_pow, mlPoly_eval_sub, MLPoly.eval_mul, ← heval]; ring)
      (saZero_of_nsDerives_int A₂ B₂ (hbool (cspVar A₁ B₁ u b)))
  · intro r tup a hEt hBa
    refine saZero_of_equiv (mlPoly_equiv_of_eval_eq fun α => ?_)
      (saZero_of_nsDerives_int A₂ B₂ (hax _ (relForbidPoly_mem_cspPolySys Int A₁ B₁ r tup a hEt hBa)))
    rw [mvToML_eval, relForbidPoly, map_prod, map_prod, Fin.prod_univ_def]
    induction (List.finRange (σ₁.arity r)) with
    | nil => simp [MLPoly.eval_one]
    | cons i rs ih =>
        rw [List.foldr_cons, List.map_cons, List.prod_cons, MLPoly.eval_mul, ih, MvPolynomial.bind₁_X_right, heval]

/-! ## Section 2: Homomorphic Equivalence & Core Invariance (`Res`, `NS`, `PC`, `SA`) -/

/-- Helper: in any `KConsistencyFamily (cspCNF A B) M` (`M ≥ assignCard ρ + B.dom`), every vertex
`v : Fin A.dom` can be extended to assign some positive value `a : Fin B.dom` (`x_{v,a} = true`). -/
theorem kConsistency_cspCNF_assign_vertex {σ : RelSig} {A B : RelStruct σ} {M : Nat}
    (H : KConsistencyFamily (cspCNF A B) M) {ρ : PartialAssign (A.dom * B.dom)}
    (hρ : H.mem ρ) (hroom : assignCard ρ + B.dom ≤ M) (v : Fin A.dom) :
    ∃ a : Fin B.dom, H.mem (assignSet ρ (cspVar A B v a) true) ∧
      SubAssign ρ (assignSet ρ (cspVar A B v a) true) := by
  have hgo : ∀ (as : List (Fin B.dom)) (σ₀ : PartialAssign (A.dom * B.dom)),
      H.mem σ₀ → assignCard σ₀ + as.length ≤ M →
      (∀ a ∈ List.finRange B.dom, a ∉ as → σ₀ (cspVar A B v a) = some false) →
      ∃ (a : Fin B.dom) (σ₁ : PartialAssign (A.dom * B.dom)),
        H.mem σ₁ ∧ SubAssign σ₀ σ₁ ∧ σ₁ (cspVar A B v a) = some true := by
    intro as; induction as with
    | nil =>
        intro σ₀ hσ₀ _ hall_false; exfalso
        have hlc := (locallyConsistent_iff _ _).mp (H.locally_consistent hσ₀)
          (domainClause A B v) (domainClause_mem_cspCNF A B v)
        have hf : (domainClause A B v).falsifiedBy σ₀ = true := by
          rw [Clause.falsifiedBy_iff]; intro l hl
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
          simp [hall_false a (List.mem_finRange a) (by simp)]
        rw [hf] at hlc; cases hlc
    | cons a rest ih =>
        intro σ₀ hσ₀ hcap hall_false
        cases hcur : σ₀ (cspVar A B v a) with
        | some b =>
            cases b with
            | true => exact ⟨a, σ₀, hσ₀, SubAssign.refl σ₀, hcur⟩
            | false =>
                exact ih σ₀ hσ₀ (by simp only [List.length_cons] at hcap; omega) fun c hc hnin => by
                  by_cases hca : c = a
                  · subst hca; exact hcur
                  · exact hall_false c hc (fun hm => by
                      rcases List.mem_cons.mp hm with rfl | hr
                      · exact hca rfl
                      · exact hnin hr)
        | none =>
            have hcap1 : assignCard σ₀ + 1 ≤ M := by simp only [List.length_cons] at hcap; omega
            obtain ⟨b, hb⟩ := H.forth (cspVar A B v a) hσ₀ hcap1
            have hsub := subAssign_assignSet_of_none hcur b
            cases b with
            | true => exact ⟨a, assignSet σ₀ (cspVar A B v a) true, hb, hsub, by simp [assignSet]⟩
            | false =>
                have hcap' : assignCard (assignSet σ₀ (cspVar A B v a) false) + rest.length ≤ M := by
                  have := assignCard_assignSet_le σ₀ (cspVar A B v a) false
                  simp only [List.length_cons] at hcap; omega
                obtain ⟨a', σ₁, hσ₁, hsub1, ha'⟩ :=
                  ih (assignSet σ₀ (cspVar A B v a) false) hb hcap' fun c hc hnin => by
                    by_cases hca : c = a
                    · subst hca; simp [assignSet]
                    · have hne : cspVar A B v c ≠ cspVar A B v a := fun h => hca (cspVar_inj h).2
                      simp only [assignSet, hne, ↓reduceIte]
                      exact hall_false c hc (fun hm => by
                        rcases List.mem_cons.mp hm with rfl | hr
                        · exact hca rfl
                        · exact hnin hr)
                exact ⟨a', σ₁, hσ₁, SubAssign.trans hsub hsub1, ha'⟩
  obtain ⟨a, σ₁, hσ₁, hsub, ha⟩ := hgo (List.finRange B.dom) ρ hρ
    (by rw [List.length_finRange]; exact hroom) (fun _ h1 h2 => absurd h1 h2)
  refine ⟨a, H.downward_closed hσ₁ fun u val hu => ?_, fun u val hu => ?_⟩
  · by_cases hue : u = cspVar A B v a
    · subst hue; simp only [assignSet, ↓reduceIte] at hu; injection hu with hval; subst hval; exact ha
    · simp only [assignSet, hue, ↓reduceIte] at hu; exact hsub u val hu
  · by_cases hue : u = cspVar A B v a
    · subst hue; simp only [assignSet, ↓reduceIte]
      have h1 := hsub _ val hu; rw [ha] at h1; exact h1
    · simp only [assignSet, hue, ↓reduceIte]; exact hu

/-- In any locally consistent partial assignment `ρ` for `cspCNF A B`, a vertex `v` cannot be
assigned `true` for two distinct values `a₁ ≠ a₂`. -/
theorem locallyConsistent_cspCNF_unique {σ : RelSig} {A B : RelStruct σ}
    {ρ : PartialAssign (A.dom * B.dom)} (hloc : LocallyConsistent (cspCNF A B) ρ)
    (v : Fin A.dom) {a₁ a₂ : Fin B.dom}
    (h1 : ρ (cspVar A B v a₁) = some true) (h2 : ρ (cspVar A B v a₂) = some true) :
    a₁ = a₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · have hlc := (locallyConsistent_iff _ _).mp hloc (uniqClause A B v a₁ a₂)
      (uniqClause_mem_cspCNF A B v hlt)
    have hf : (uniqClause A B v a₁ a₂).falsifiedBy ρ = true := by
      rw [Clause.falsifiedBy_iff]; intro l hl
      simp only [uniqClause, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [h1, h2]
    rw [hf] at hlc; cases hlc
  · have hlc := (locallyConsistent_iff _ _).mp hloc (uniqClause A B v a₂ a₁)
      (uniqClause_mem_cspCNF A B v hgt)
    have hf : (uniqClause A B v a₂ a₁).falsifiedBy ρ = true := by
      rw [Clause.falsifiedBy_iff]; intro l hl
      simp only [uniqClause, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [h1, h2]
    rw [hf] at hlc; cases hlc

private theorem lit_falsified_eq {n : Nat} {ρ : PartialAssign n} {u : Fin n} {s : Bool}
    (h : Lit.falsifiedBy ρ ⟨u, s⟩ = true) : ρ u = some (!s) := by
  cases hv : ρ u with
  | none => simp [Lit.falsifiedBy, hv] at h
  | some b => cases b <;> cases s <;> simp [Lit.falsifiedBy, hv] at h ⊢

/-- **One-Way Homomorphism Pullback for `Res` Width (`hom_pullback_resWidth`):**
any homomorphism `f : Hom B B'` yields `CNFWidthRed 1 B.dom (cspCNF A B') (cspCNF A B)`. -/
theorem hom_pullback_resWidth {σ : RelSig} (A : RelStruct σ) {B B' : RelStruct σ}
    (f : Hom B B') : CNFWidthRed 1 B.dom (cspCNF A B') (cspCNF A B) := by
  refine ⟨fun {k} href => ?_⟩
  rw [Nat.one_mul, HasNarrowRes, (atserias_dalmau_width_duality (cspCNF A B) (k + B.dom)).2.1]
  rw [HasNarrowRes, (atserias_dalmau_width_duality (cspCNF A B') k).2.1] at href
  refine ⟨fun H => href.elim ?_⟩
  let pushMem : PartialAssign (A.dom * B'.dom) → Prop := fun ρ' =>
    assignCard ρ' ≤ k + 1 ∧ ∃ (ρ : PartialAssign (A.dom * B.dom)),
      H.mem ρ ∧ assignCard ρ ≤ assignCard ρ' ∧
      (∀ (v : Fin A.dom) (b' : Fin B'.dom) (val : Bool), ρ' (cspVar A B' v b') = some val →
        ∃ a : Fin B.dom, ρ (cspVar A B v a) = some true ∧ decide (f.toFun a = b') = val)
  refine
    { mem := pushMem
      witness := emptyAssign (A.dom * B'.dom)
      witness_mem := ⟨by simp [assignCard_emptyAssign], emptyAssign _, H.emptyAssign_mem,
        by simp [assignCard_emptyAssign], fun _ _ _ h => by simp [emptyAssign] at h⟩
      card_le := fun h => h.1
      locally_consistent := fun {ρ'} ⟨_, ρ, hρ, _, hcov⟩ => by
        rw [locallyConsistent_iff]; intro c hc
        cases hfals_b : c.falsifiedBy ρ' with
        | false => rfl
        | true =>
        exfalso
        have hfals := (Clause.falsifiedBy_iff _ _).mp hfals_b
        dsimp only [cspCNF] at hc
        rcases List.mem_append.mp hc with h12 | hrel
        · rcases List.mem_append.mp h12 with hdom | huniq
          · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hdom
            obtain ⟨a, ha_ρ, _⟩ := hcov v _ false (hfals ⟨cspVar A B' v (f.toFun ⟨0, B.dom_pos⟩), true⟩
              (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩))
            obtain ⟨a', ha'_ρ, heq_f⟩ := hcov v (f.toFun a) false
              (hfals ⟨cspVar A B' v (f.toFun a), true⟩ (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩))
            have haeq := locallyConsistent_cspCNF_unique (H.locally_consistent hρ) v ha'_ρ ha_ρ
            subst haeq; simp at heq_f
          · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp huniq
            obtain ⟨b₁, _, hb₁⟩ := List.mem_flatMap.mp hv
            obtain ⟨b₂, _, hb₂⟩ := List.mem_filterMap.mp hb₁
            split_ifs at hb₂ with hlt; injection hb₂ with hceq; subst hceq
            obtain ⟨a₁, ha₁, hf1⟩ := hcov v b₁ true (hfals ⟨cspVar A B' v b₁, false⟩ (by simp [uniqClause]))
            obtain ⟨a₂, ha₂, hf2⟩ := hcov v b₂ true (hfals ⟨cspVar A B' v b₂, false⟩ (by simp [uniqClause]))
            have haeq := locallyConsistent_cspCNF_unique (H.locally_consistent hρ) v ha₁ ha₂
            subst haeq
            exact Nat.ne_of_lt hlt (congrArg Fin.val
              ((of_decide_eq_true hf1).symm.trans (of_decide_eq_true hf2)))
        · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hrel
          obtain ⟨t, ht, hbt⟩ := List.mem_flatMap.mp hr
          obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hbt
          have hAt : A.rel r t = true := (List.mem_filter.mp ht).2
          have hB'b : B'.rel r b' = false := by
            have h0 := (List.mem_filter.mp hb').2; cases h2 : B'.rel r b' <;> simp [h2] at h0 ⊢
          have hex_a : ∀ i : Fin (σ.arity r), ∃ a : Fin B.dom,
              ρ (cspVar A B (t i) a) = some true ∧ f.toFun a = b' i := fun i => by
            obtain ⟨a, ha, hfa⟩ := hcov (t i) (b' i) true
              (hfals ⟨cspVar A B' (t i) (b' i), false⟩ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
            exact ⟨a, ha, of_decide_eq_true hfa⟩
          choose a ha hfa using hex_a
          have hBa : B.rel r a = false := by
            cases h2 : B.rel r a with
            | false => rfl
            | true => have hfb := f.map_rel r a h2; rw [funext hfa, hB'b] at hfb; cases hfb
          have hlc := (locallyConsistent_iff _ _).mp (H.locally_consistent hρ)
            (relForbidClause A B r t a) (relForbidClause_mem_cspCNF A B r t a hAt hBa)
          have hf : (relForbidClause A B r t a).falsifiedBy ρ = true := by
            rw [Clause.falsifiedBy_iff]; intro l hl
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl; simp [ha i]
          rw [hf] at hlc; cases hlc
      downward_closed := fun {ρ'₁ ρ'₂} ⟨hcard₂, ρ, hρ, _, hcov₂⟩ hsub => by
        have hcard₁ := Nat.le_trans (assignCard_mono_of_subAssign hsub) hcard₂
        let domVerts : List (Fin A.dom) := (assignDom ρ'₁).map (cspVarVert A B')
        let ρ_res : PartialAssign (A.dom * B.dom) := fun u =>
          if cspVarVert A B u ∈ domVerts ∧ ρ u = some true then some true else none
        have hsub_ρ : SubAssign ρ_res ρ := fun u val hu => by
          dsimp only [ρ_res] at hu; split_ifs at hu with hc; injection hu with hval; subst hval; exact hc.2
        have hcard_res : assignCard ρ_res ≤ assignCard ρ'₁ := by
          have hinj : ∀ u₁ u₂, u₁ ∈ assignDom ρ_res → u₂ ∈ assignDom ρ_res →
              cspVarVert A B u₁ = cspVarVert A B u₂ → u₁ = u₂ := fun u₁ u₂ hu₁ hu₂ hveq => by
            have h1 := (mem_assignDom_iff ρ_res u₁).mp hu₁
            have h2 := (mem_assignDom_iff ρ_res u₂).mp hu₂
            dsimp only [ρ_res] at h1 h2
            split_ifs at h1 with hc1 <;> [split_ifs at h2 with hc2; simp at h1]
            · have hve := locallyConsistent_cspCNF_unique (H.locally_consistent hρ) (cspVarVert A B u₁)
                (by rw [cspVar_vert_val]; exact hc1.2) (by rw [hveq, cspVar_vert_val]; exact hc2.2)
              rw [← cspVar_vert_val A B u₁, ← cspVar_vert_val A B u₂, hveq, hve]
            · simp at h2
          have hlen := nodup_length_le_of_subset ((assignDom ρ_res).map (cspVarVert A B)) domVerts
            ((List.nodup_map_iff_inj_on (assignDom_nodup ρ_res)).mpr fun _ h1 _ h2 => hinj _ _ h1 h2)
            fun v hv => by
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
              have h1 := (mem_assignDom_iff ρ_res u).mp hu; dsimp only [ρ_res] at h1
              split_ifs at h1 with hc; · exact hc.1
              · simp at h1
          dsimp only [assignCard, domVerts] at hlen ⊢; rw [List.length_map, List.length_map] at hlen; exact hlen
        refine ⟨hcard₁, ρ_res, H.downward_closed hρ hsub_ρ, hcard_res, fun v b' val hval => ?_⟩
        obtain ⟨a, ha, hfa⟩ := hcov₂ v b' val (hsub _ _ hval)
        have hv_mem : v ∈ domVerts := List.mem_map.mpr
          ⟨cspVar A B' v b', (mem_assignDom_iff ρ'₁ _).mpr (by rw [hval]; simp), cspVarVert_cspVar _ _ _ _⟩
        exact ⟨a, by simp [ρ_res, cspVarVert_cspVar, hv_mem, ha], hfa⟩
      forth := fun {ρ'} u ⟨hcard, ρ, hρ, hleρ, hcov⟩ hcap => by
        let v := cspVarVert A B' u; let b' := cspVarVal A B' u
        cases h : ρ' u with
        | some val => exact ⟨val, by rw [assignSet_eq_self_of_some h]; exact ⟨hcard, ρ, hρ, hleρ, hcov⟩⟩
        | none =>
          obtain ⟨a, ha, _⟩ := kConsistency_cspCNF_assign_vertex H hρ (by omega) v
          refine ⟨decide (f.toFun a = b'), ?_, assignSet ρ (cspVar A B v a) true, ha, ?_, ?_⟩
          · have := assignCard_assignSet_le ρ' u (decide (f.toFun a = b')); omega
          · have := assignCard_assignSet_le ρ (cspVar A B v a) true
            have := assignCard_assignSet_of_none h (decide (f.toFun a = b')); omega
          · intro v₀ b₀ val₀ hval₀
            by_cases heq_u : cspVar A B' v₀ b₀ = u
            · rw [heq_u] at hval₀; simp only [assignSet, ↓reduceIte] at hval₀
              injection hval₀ with hveq; subst hveq
              have hv0 : v₀ = v := by simpa [v] using congrArg (cspVarVert A B') heq_u
              have hb0 : b₀ = b' := by simpa [b'] using congrArg (cspVarVal A B') heq_u
              subst hv0; subst hb0; exact ⟨a, by simp [assignSet], rfl⟩
            · simp only [assignSet, heq_u, ↓reduceIte] at hval₀
              obtain ⟨a₀, ha₀, hfa₀⟩ := hcov v₀ b₀ val₀ hval₀
              by_cases hsame : cspVar A B v₀ a₀ = cspVar A B v a
              · obtain ⟨hv0, ha_eq⟩ := cspVar_inj hsame; subst hv0; subst ha_eq
                exact ⟨a₀, by simp [assignSet], hfa₀⟩
              · exact ⟨a₀, by simp [assignSet, hsame, ha₀], hfa₀⟩ }

/-- **Homomorphic Equivalence Invariance for `Res` Width (`homEquiv_preserves_resWidth`):**
if `HomEquiv B B'`, `cspCNF A B` and `cspCNF A B'` have the same narrow Resolution width up to
template-only additive constants `B.dom` and `B'.dom`. -/
theorem homEquiv_preserves_resWidth {σ : RelSig} (A : RelStruct σ) {B B' : RelStruct σ}
    (heq : HomEquiv B B') :
    CNFWidthRed 1 B.dom (cspCNF A B') (cspCNF A B) ∧
    CNFWidthRed 1 B'.dom (cspCNF A B) (cspCNF A B') :=
  ⟨let ⟨f⟩ := heq.1; hom_pullback_resWidth A f,
   let ⟨g⟩ := heq.2; hom_pullback_resWidth A g⟩

private theorem sum_ite_sq_sub_eq (R : Type) [CommRing R] {n : Nat} {β : Type}
    [Fintype β] [DecidableEq β] (P : β → Prop) [DecidablePred P]
    (g : β → MvPolynomial (Fin n) R) :
    (∑ x : β, if P x then g x else 0) ^ 2 - (∑ x : β, if P x then g x else 0) =
      (∑ x : β, if P x then g x ^ 2 - g x else 0) +
      ∑ x₁ : β, ∑ x₂ : β, if x₁ ≠ x₂ ∧ P x₁ ∧ P x₂ then g x₁ * g x₂ else 0 := by
  rw [sq, Finset.sum_mul]
  have h1 : ∀ x₁ : β,
      (if P x₁ then g x₁ else 0) * (∑ x₂ : β, if P x₂ then g x₂ else 0) =
      (if P x₁ then g x₁ ^ 2 else 0) +
      ∑ x₂ : β, if x₁ ≠ x₂ ∧ P x₁ ∧ P x₂ then g x₁ * g x₂ else 0 := by
    intro x₁; rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ x₁)]; congr 1
    · split_ifs <;> ring
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₁)]
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun x₂ hx₂ => ?_
      have hne : x₁ ≠ x₂ := (Finset.mem_erase.mp hx₂).1.symm
      by_cases h1' : P x₁ <;> by_cases h2' : P x₂ <;> simp [hne, h1', h2']
  rw [Finset.sum_congr rfl fun x₁ _ => h1 x₁, Finset.sum_add_distrib, add_sub_right_comm,
    ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring

/-- **One-Way Homomorphism Pullback for `NS_R` and `PC_R` (`hom_pullback_polyRed`):**
any homomorphism `f : Hom B B'` yields a linear degree-`1` polynomial substitution giving
`PolyRed R 1 (max 2 σ.maxArity + 1) (cspPolySys R A B') (cspPolySys R A B)`. -/
private theorem homTheta_ns_valid (R : Type) [CommRing R] {σ : RelSig}
    (A : RelStruct σ) {B B' : RelStruct σ} (f : Hom B B') :
    let θ : Fin (A.dom * B'.dom) → MvPolynomial (Fin (A.dom * B.dom)) R := fun u =>
      ∑ a : Fin B.dom, if f.toFun a = cspVarVal A B' u then MvPolynomial.X (cspVar A B (cspVarVert A B' u) a) else 0
    (∀ u, polyDeg (θ u) ≤ 1) ∧
    (∀ p ∈ cspPolySys R A B', NSDerivesAtDeg R (cspPolySys R A B) (max 2 σ.maxArity) (MvPolynomial.bind₁ θ p)) ∧
    (∀ u, NSDerivesAtDeg R (cspPolySys R A B) (max 2 σ.maxArity) (θ u ^ 2 - θ u)) := by
  intro θ
  refine ⟨fun u => le_trans (polyDeg_sum_le Finset.univ _) (Finset.sup_le fun a _ => by
      split_ifs; · exact polyDeg_X_le (R := R) _
      · simp [polyDeg]), ?_, fun u => by
    dsimp only [θ]; rw [sum_ite_sq_sub_eq R (fun a : Fin B.dom => f.toFun a = cspVarVal A B' u)]
    refine nsDerives_add (nsDerives_sum Finset.univ _ fun a _ => ?_)
      (nsDerives_sum Finset.univ _ fun a₁ _ => nsDerives_sum Finset.univ _ fun a₂ _ => ?_)
    · split_ifs
      · exact nsDerives_bool (cspPolySys R A B) (cspVar A B (cspVarVert A B' u) a) (Nat.le_max_left _ _)
      · exact nsDerives_zero _ _
    · split_ifs with hc
      · exact nsDerives_axiom_mem (exclPoly_mem_cspPolySys R A B (cspVarVert A B' u) hc.1)
          (le_trans (polyDeg_exclPoly_le R A B _ a₁ a₂) (Nat.le_max_left _ _))
      · exact nsDerives_zero _ _⟩
  intro p hp; dsimp only [cspPolySys] at hp
  rcases List.mem_append.mp hp with h12 | hrel
  · rcases List.mem_append.mp h12 with hdom | hexcl
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hdom
      have hbind : MvPolynomial.bind₁ θ (domainPoly R A B' v) = domainPoly R A B v := by
        dsimp only [domainPoly]; rw [map_sub, map_sum, map_one]; congr 1
        simp only [MvPolynomial.bind₁_X_right, θ, cspVarVert_cspVar, cspVarVal_cspVar]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single (f.toFun a)]
        · simp
        · intro b' _ hne; simp [Ne.symm hne]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      rw [hbind]
      exact nsDerives_axiom_mem (domainPoly_mem_cspPolySys R A B v)
        (le_trans (polyDeg_domainPoly_le R A B v) (by omega))
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hexcl
      obtain ⟨b₁, _, hb₁⟩ := List.mem_flatMap.mp hv
      obtain ⟨b₂, _, hb₂⟩ := List.mem_filterMap.mp hb₁
      split_ifs at hb₂ with hne; injection hb₂ with hpeq; subst hpeq
      have hbind : MvPolynomial.bind₁ θ (exclPoly R A B' v b₁ b₂) =
          ∑ a₁ : Fin B.dom, ∑ a₂ : Fin B.dom,
            if f.toFun a₁ = b₁ ∧ f.toFun a₂ = b₂ then exclPoly R A B v a₁ a₂ else 0 := by
        dsimp only [exclPoly]; rw [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right]
        dsimp only [θ]; simp only [cspVarVert_cspVar, cspVarVal_cspVar]
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => ?_
        by_cases h1 : f.toFun a₁ = b₁ <;> by_cases h2 : f.toFun a₂ = b₂ <;> simp [h1, h2]
      rw [hbind]
      refine nsDerives_sum Finset.univ _ fun a₁ _ => nsDerives_sum Finset.univ _ fun a₂ _ => ?_
      split_ifs with hc
      · exact nsDerives_axiom_mem (exclPoly_mem_cspPolySys R A B v
            (fun heq => hne (hc.1.symm.trans (by rw [heq]; exact hc.2))))
          (le_trans (polyDeg_exclPoly_le R A B v a₁ a₂) (Nat.le_max_left _ _))
      · exact nsDerives_zero _ _
  · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hrel
    obtain ⟨t, ht, hbt⟩ := List.mem_flatMap.mp hr
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hbt
    have hAt : A.rel r t = true := (List.mem_filter.mp ht).2
    have hB'b : B'.rel r b' = false := by
      have h0 := (List.mem_filter.mp hb').2; cases h2 : B'.rel r b' <;> simp [h2] at h0 ⊢
    have hbind : MvPolynomial.bind₁ θ (relForbidPoly R A B' r t b') =
        ∑ a : Fin (σ.arity r) → Fin B.dom,
          if (∀ i, f.toFun (a i) = b' i) then relForbidPoly R A B r t a else 0 := by
      dsimp only [relForbidPoly]; rw [map_prod]
      simp only [MvPolynomial.bind₁_X_right, θ, cspVarVert_cspVar, cspVarVal_cspVar]
      rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hall : ∀ i : Fin (σ.arity r), f.toFun (a i) = b' i
      · simp only [hall, implies_true, ↓reduceIte]
      · simp only [hall, ↓reduceIte]; push Not at hall; obtain ⟨i, hi⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hbind]; refine nsDerives_sum Finset.univ _ fun a _ => ?_
    split_ifs with hall
    · have hBa : B.rel r a = false := by
        cases h2 : B.rel r a with
        | false => rfl
        | true => have hfb := f.map_rel r a h2; rw [funext hall, hB'b] at hfb; cases hfb
      exact nsDerives_axiom_mem (relForbidPoly_mem_cspPolySys R A B r t a hAt hBa)
        (le_trans (polyDeg_relForbidPoly_le R A B r t a) (le_trans (σ.arity_le_maxArity r) (Nat.le_max_right _ _)))
    · exact nsDerives_zero _ _

/-- **One-Way Homomorphism Pullback for `NS_R` and `PC_R` (`hom_pullback_polyRed`):**
any homomorphism `f : Hom B B'` yields a linear degree-`1` polynomial substitution giving
`PolyRed R 1 (max 2 σ.maxArity + 1) (cspPolySys R A B') (cspPolySys R A B)`. -/
theorem hom_pullback_polyRed (R : Type) [CommRing R] {σ : RelSig}
    (A : RelStruct σ) {B B' : RelStruct σ} (f : Hom B B') :
    PolyRed R 1 (max 2 σ.maxArity + 1) (cspPolySys R A B') (cspPolySys R A B) :=
  let ⟨hdeg, hax, hbool⟩ := homTheta_ns_valid R A f
  by simpa only [max_self] using polyRed_of_subst R _ hdeg hax hbool

/-- **Homomorphic Equivalence Invariance for `NS_R` Degree (`homEquiv_preserves_nsDeg`):**
if `HomEquiv B B'`, `cspPolySys R A B'` and `cspPolySys R A B` have the same `NS_R` degree up to
the template-only additive constant `max 2 σ.maxArity + 1`. -/
theorem homEquiv_preserves_nsDeg (R : Type) [CommRing R] {σ : RelSig}
    (A : RelStruct σ) {B B' : RelStruct σ} (heq : HomEquiv B B') :
    (∀ {d : Nat}, (∃ π : AlgNSRefutation R (cspPolySys R A B'), π.deg ≤ d) →
      ∃ π' : AlgNSRefutation R (cspPolySys R A B), π'.deg ≤ d + (max 2 σ.maxArity + 1)) ∧
    (∀ {d : Nat}, (∃ π : AlgNSRefutation R (cspPolySys R A B), π.deg ≤ d) →
      ∃ π' : AlgNSRefutation R (cspPolySys R A B'), π'.deg ≤ d + (max 2 σ.maxArity + 1)) :=
  ⟨let ⟨f⟩ := heq.1; fun h => by simpa [Nat.one_mul] using (hom_pullback_polyRed R A f).liftNS h,
   let ⟨g⟩ := heq.2; fun h => by simpa [Nat.one_mul] using (hom_pullback_polyRed R A g).liftNS h⟩

/-- **Homomorphic Equivalence Invariance for `PC_R` Degree (`homEquiv_preserves_pcDeg`):**
if `HomEquiv B B'`, `cspPolySys R A B'` and `cspPolySys R A B` have the same `PC_R` degree up to
the template-only additive constant `max 2 σ.maxArity + 1`. -/
theorem homEquiv_preserves_pcDeg (R : Type) [CommRing R] {σ : RelSig}
    (A : RelStruct σ) {B B' : RelStruct σ} (heq : HomEquiv B B') :
    (∀ {d : Nat}, (∃ π : PCProof R (cspPolySys R A B'), π.deg ≤ d) →
      ∃ π' : PCProof R (cspPolySys R A B), π'.deg ≤ d + (max 2 σ.maxArity + 1)) ∧
    (∀ {d : Nat}, (∃ π : PCProof R (cspPolySys R A B), π.deg ≤ d) →
      ∃ π' : PCProof R (cspPolySys R A B'), π'.deg ≤ d + (max 2 σ.maxArity + 1)) :=
  ⟨let ⟨f⟩ := heq.1; fun h => by simpa [Nat.one_mul] using (hom_pullback_polyRed R A f).liftPC h,
   let ⟨g⟩ := heq.2; fun h => by simpa [Nat.one_mul] using (hom_pullback_polyRed R A g).liftPC h⟩

/-- **One-Way Homomorphism Pullback for `SA` Rank (`hom_pullback_saRank`):**
any homomorphism `f : Hom B B'` yields a degree-preserving `SARankRed` with multiplicative factor
`1` and template-only additive constant. -/
theorem hom_pullback_saRank {σ : RelSig} (A : RelStruct σ) {B B' : RelStruct σ}
    (f : Hom B B') :
    let D' := max 2 σ.maxArity + max B.dom 2
    SARankRed 1 (1 + max (max D' 1) (max (1 * σ.maxArity + D') D') + D' + D')
      (cspCNF A B') (cspCNF A B) := by
  obtain ⟨_, hax, hbool⟩ := homTheta_ns_valid Int A f
  let posJ : Fin A.dom → Fin B'.dom → List (JuntaTerm (A.dom * B.dom)) := fun v b' =>
    ((List.finRange B.dom).filter fun a => decide (f.toFun a = b')).map fun a =>
      JuntaTerm.ofLit ⟨cspVar A B v a, true⟩
  refine csp_saRank_of_ns_juntas (m := 1) A B' A B _ posJ
    (fun _ _ _ hJ => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hJ; simp [JuntaTerm.deg_ofLit])
    (fun v b' α => ?_) hax hbool
  rw [map_sum, Fin.sum_univ_def]; simp only [cspVarVert_cspVar, cspVarVal_cspVar]
  suffices hgo : ∀ as : List (Fin B.dom),
      (sumJuntas ((as.filter fun a => decide (f.toFun a = b')).map fun a =>
        JuntaTerm.ofLit ⟨cspVar A B v a, true⟩)).eval α =
      (as.map fun a => (MvPolynomial.eval (boolAssign Int α))
        (if f.toFun a = b' then MvPolynomial.X (cspVar A B v a) else 0)).sum from hgo _
  intro as; induction as with
  | nil => simp [sumJuntas, MLPoly.eval_zero]
  | cons a rest ih =>
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases h : f.toFun a = b'
      · simp [h, sumJuntas, MLPoly.eval_add, JuntaTerm.toMLPoly_eval, JuntaTerm.ofLit,
          JuntaTerm.evalBool, Lit.eval, boolAssign, ← ih]
      · simp [h, ih]

/-- **Homomorphic Equivalence Invariance for `SA` Rank (`homEquiv_preserves_saRank`):**
if `HomEquiv B B'`, `cspCNF A B'` and `cspCNF A B` have the same Sherali–Adams degree up to
template-only additive constants. -/
theorem homEquiv_preserves_saRank {σ : RelSig} (A : RelStruct σ) {B B' : RelStruct σ}
    (heq : HomEquiv B B') :
    let D₁ := max 2 σ.maxArity + max B.dom 2
    let D₂ := max 2 σ.maxArity + max B'.dom 2
    SARankRed 1 (1 + max (max D₁ 1) (max (1 * σ.maxArity + D₁) D₁) + D₁ + D₁)
      (cspCNF A B') (cspCNF A B) ∧
    SARankRed 1 (1 + max (max D₂ 1) (max (1 * σ.maxArity + D₂) D₂) + D₂ + D₂)
      (cspCNF A B) (cspCNF A B') :=
  ⟨let ⟨f⟩ := heq.1; hom_pullback_saRank A f, let ⟨g⟩ := heq.2; hom_pullback_saRank A g⟩

/-- **Core Retraction Invariance Across All Four Proof Systems (`coreRetract_preserves_all`):**
every core retraction `CoreRetract B C` preserves `Res` width, `NS_R` degree, `PC_R` degree, and
`SA` rank up to template-only additive constants. -/
theorem coreRetract_preserves_all (R : Type) [CommRing R] {σ : RelSig}
    (A : RelStruct σ) {B C : RelStruct σ} (rc : CoreRetract B C) :
    let D₁ := max 2 σ.maxArity + max B.dom 2
    let D₂ := max 2 σ.maxArity + max C.dom 2
    (CNFWidthRed 1 B.dom (cspCNF A C) (cspCNF A B) ∧
     CNFWidthRed 1 C.dom (cspCNF A B) (cspCNF A C)) ∧
    (PolyRed R 1 (max 2 σ.maxArity + 1) (cspPolySys R A C) (cspPolySys R A B) ∧
     PolyRed R 1 (max 2 σ.maxArity + 1) (cspPolySys R A B) (cspPolySys R A C)) ∧
    (SARankRed 1 (1 + max (max D₁ 1) (max (1 * σ.maxArity + D₁) D₁) + D₁ + D₁)
       (cspCNF A C) (cspCNF A B) ∧
     SARankRed 1 (1 + max (max D₂ 1) (max (1 * σ.maxArity + D₂) D₂) + D₂ + D₂)
       (cspCNF A B) (cspCNF A C)) :=
  let heq := coreRetract_homEquiv rc
  ⟨homEquiv_preserves_resWidth A heq,
   ⟨hom_pullback_polyRed R A rc.retract, hom_pullback_polyRed R A rc.incl⟩,
   homEquiv_preserves_saRank A heq⟩

/-! ## Section 3: Gadget Expansion for `pp`-Definitions & `pp`-Interpretations -/

/-- Flat enumeration of all active constraints `⟨r', t⟩` (`A.rel r' t = true`) of `A`. -/
def allConstraints {σ' : RelSig} (A : RelStruct σ') :
    List (Σ r' : Fin σ'.numRel, Fin (σ'.arity r') → Fin A.dom) :=
  (List.finRange σ'.numRel).flatMap fun r' =>
    ((allFinTuples (σ'.arity r') A.dom).filter fun t => A.rel r' t).map fun t => ⟨r', t⟩

/-- Membership characterization of `allConstraints A`. -/
theorem mem_allConstraints_iff {σ' : RelSig} (A : RelStruct σ')
    (c : Σ r' : Fin σ'.numRel, Fin (σ'.arity r') → Fin A.dom) :
    c ∈ allConstraints A ↔ A.rel c.1 c.2 = true := by
  dsimp only [allConstraints]
  constructor
  · intro hc
    obtain ⟨r', _, hr'⟩ := List.mem_flatMap.mp hc
    obtain ⟨t, ht, hceq⟩ := List.mem_map.mp hr'
    subst hceq; exact (List.mem_filter.mp ht).2
  · intro hrel
    refine List.mem_flatMap.mpr ⟨c.1, List.mem_finRange c.1,
      List.mem_map.mpr ⟨c.2, List.mem_filter.mpr ⟨mem_allFinTuples c.2, hrel⟩, rfl⟩⟩

/-- Uniform upper bound on existential-quantifier counts across all `I.relFormula r'`. -/
def maxRelExist {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') : Nat :=
  (List.finRange σ'.numRel).foldl (fun m r' => max m (I.relFormula r').numExist) 0

/-- Every `(I.relFormula r').numExist` is bounded by `maxRelExist I`. -/
theorem le_maxRelExist {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (r' : Fin σ'.numRel) :
    (I.relFormula r').numExist ≤ maxRelExist I := by
  have hgo : ∀ (rs : List (Fin σ'.numRel)) (acc : Nat),
      (∀ r ∈ rs, (I.relFormula r).numExist ≤
        rs.foldl (fun m r' => max m (I.relFormula r').numExist) acc) ∧
      acc ≤ rs.foldl (fun m r' => max m (I.relFormula r').numExist) acc := by
    intro rs; induction rs with
    | nil => intro acc; exact ⟨(fun _ h => by cases h), Nat.le_refl acc⟩
    | cons x xs ih =>
        intro acc
        obtain ⟨h1, h2⟩ := ih (max acc (I.relFormula x).numExist)
        refine ⟨fun r hr => ?_, le_trans (Nat.le_max_left _ _) h2⟩
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact le_trans (Nat.le_max_right _ _) h2
        · exact h1 r hmem
  exact (hgo (List.finRange σ'.numRel) 0).1 r' (List.mem_finRange r')

/-- Total vertex count of the `pp`-interpretation gadget expansion `ppInterpExpand I A`. -/
def ppExpandDom {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') : Nat :=
  A.dom * I.dim + A.dom * I.domFormula.numExist + (allConstraints A).length * maxRelExist I

/-- `ppExpandDom I A` is strictly positive. -/
theorem ppExpandDom_pos {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') : 0 < ppExpandDom I A := by
  have h := Nat.mul_pos A.dom_pos I.dim_pos; dsimp only [ppExpandDom]; omega

/-- Base coordinate vertex `(v, j)` inside `ppInterpExpand I A`. -/
def ppBaseVert {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (v : Fin A.dom) (j : Fin I.dim) :
    Fin (ppExpandDom I A) :=
  ⟨v.val * I.dim + j.val, by
    have h1 : (v.val + 1) * I.dim ≤ A.dom * I.dim := Nat.mul_le_mul_right I.dim v.isLt
    have h2 : v.val * I.dim + j.val < (v.val + 1) * I.dim := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
    dsimp only [ppExpandDom]; omega⟩

/-- Domain-formula existential witness vertex `(v, l)` inside `ppInterpExpand I A`. -/
def ppDomExistVert {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (v : Fin A.dom)
    (l : Fin I.domFormula.numExist) : Fin (ppExpandDom I A) :=
  ⟨A.dom * I.dim + v.val * I.domFormula.numExist + l.val, by
    have h1 : (v.val + 1) * I.domFormula.numExist ≤ A.dom * I.domFormula.numExist :=
      Nat.mul_le_mul_right _ v.isLt
    have h2 : v.val * I.domFormula.numExist + l.val < (v.val + 1) * I.domFormula.numExist := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left l.isLt _
    dsimp only [ppExpandDom]; omega⟩

/-- Constraint-formula existential witness vertex `(cIdx, l)` inside `ppInterpExpand I A`. -/
def ppRelExistVert {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (cIdx : Fin (allConstraints A).length)
    (l : Fin (I.relFormula ((allConstraints A).get cIdx).1).numExist) : Fin (ppExpandDom I A) :=
  ⟨A.dom * I.dim + A.dom * I.domFormula.numExist + cIdx.val * maxRelExist I + l.val, by
    have hl : l.val < maxRelExist I := Nat.lt_of_lt_of_le l.isLt (le_maxRelExist I _)
    have h1 : (cIdx.val + 1) * maxRelExist I ≤ (allConstraints A).length * maxRelExist I :=
      Nat.mul_le_mul_right _ cIdx.isLt
    have h2 : cIdx.val * maxRelExist I + l.val < (cIdx.val + 1) * maxRelExist I := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hl _
    dsimp only [ppExpandDom]; omega⟩

/-- Instantiate a variable index of `I.domFormula` at source vertex `v : Fin A.dom`. -/
def instDomArg {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (v : Fin A.dom)
    (k : Fin (I.dim + I.domFormula.numExist)) : Fin (ppExpandDom I A) :=
  if h : k.val < I.dim then ppBaseVert I A v ⟨k.val, h⟩
  else ppDomExistVert I A v ⟨k.val - I.dim, by omega⟩

/-- Instantiate a variable index of `I.relFormula r'` at constraint index `cIdx`. -/
def instRelArg {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (cIdx : Fin (allConstraints A).length)
    (k : Fin (σ'.arity ((allConstraints A).get cIdx).1 * I.dim +
      (I.relFormula ((allConstraints A).get cIdx).1).numExist)) : Fin (ppExpandDom I A) :=
  if h : k.val < σ'.arity ((allConstraints A).get cIdx).1 * I.dim then
    ppBaseVert I A
      (((allConstraints A).get cIdx).2
        ⟨k.val / I.dim, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h (Nat.mul_comm _ _))⟩)
      ⟨k.val % I.dim, Nat.mod_lt k.val I.dim_pos⟩
  else
    ppRelExistVert I A cIdx ⟨k.val - σ'.arity ((allConstraints A).get cIdx).1 * I.dim, by omega⟩

/-- Single equality edge induced by a `PPAtom.eq` atom in `I.domFormula` or `I.relFormula`. -/
def ppEqEdge {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (u w : Fin (ppExpandDom I A)) : Prop :=
  (∃ (v : Fin A.dom) (a₁ a₂ : Fin (I.dim + I.domFormula.numExist)),
    PPAtom.eq a₁ a₂ ∈ I.domFormula.atoms ∧ instDomArg I A v a₁ = u ∧ instDomArg I A v a₂ = w) ∨
  (∃ (cIdx : Fin (allConstraints A).length)
    (a₁ a₂ : Fin (σ'.arity ((allConstraints A).get cIdx).1 * I.dim +
      (I.relFormula ((allConstraints A).get cIdx).1).numExist)),
    PPAtom.eq a₁ a₂ ∈ (I.relFormula ((allConstraints A).get cIdx).1).atoms ∧
      instRelArg I A cIdx a₁ = u ∧ instRelArg I A cIdx a₂ = w)

/-- Symmetrized equality edge relation for `ppInterpExpand I A`. -/
def ppEqEdgeSymm {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (u w : Fin (ppExpandDom I A)) : Prop :=
  ppEqEdge I A u w ∨ ppEqEdge I A w u

/-- Equivalence relation generated by all `PPAtom.eq` atoms in `ppInterpExpand I A`. -/
def ppEqv {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') :
    Fin (ppExpandDom I A) → Fin (ppExpandDom I A) → Prop :=
  Relation.ReflTransGen (ppEqEdgeSymm I A)

/-- `ppEqv I A` is symmetric. -/
theorem ppEqv_symm {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') {u w : Fin (ppExpandDom I A)}
    (h : ppEqv I A u w) : ppEqv I A w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.head (hstep.elim Or.inr Or.inl) ih

/-- Canonical minimum equivalence-class representative `ppRep I A u`. -/
noncomputable def ppRep {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (u : Fin (ppExpandDom I A)) :
    Fin (ppExpandDom I A) :=
  (Finset.univ.filter fun w => ppEqv I A u w).min'
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩⟩

/-- Every vertex is equivalent to its canonical representative `ppRep I A u`. -/
theorem ppEqv_ppRep {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (u : Fin (ppExpandDom I A)) :
    ppEqv I A u (ppRep I A u) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

/-- Equivalent vertices share the exact same canonical representative. -/
theorem ppRep_eq_of_ppEqv {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') {u w : Fin (ppExpandDom I A)}
    (h : ppEqv I A u w) : ppRep I A u = ppRep I A w := by
  have hS : Finset.univ.filter (fun z => ppEqv I A u z) =
      Finset.univ.filter (fun z => ppEqv I A w z) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun huz => (ppEqv_symm I A h).trans huz, fun hwz => h.trans hwz⟩
  dsimp only [ppRep]; congr 1

/-- `ppRep I A` is idempotent. -/
theorem ppRep_idemp {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (u : Fin (ppExpandDom I A)) :
    ppRep I A (ppRep I A u) = ppRep I A u :=
  (ppRep_eq_of_ppEqv I A (ppEqv_ppRep I A u)).symm

/-- **Atserias–Ochremiak `pp`-Interpretation Gadget Expansion (`ppInterpExpand I A`):**
replaces each vertex `v` of `A` with an `I.dim`-tuple plus `I.domFormula` existentials, replaces
each active constraint `cIdx` with `I.relFormula` existentials, quotients equality atoms via
`ppRep I A`, and inserts all resulting `σ`-relation tuples. -/
noncomputable def ppInterpExpand {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') : RelStruct σ where
  dom := ppExpandDom I A
  dom_pos := ppExpandDom_pos I A
  rel := fun r tup =>
    decide (
      (∃ (v : Fin A.dom) (args : Fin (σ.arity r) → Fin (I.dim + I.domFormula.numExist)),
        PPAtom.rel r args ∈ I.domFormula.atoms ∧
        (fun i => ppRep I A (instDomArg I A v (args i))) = tup) ∨
      (∃ (cIdx : Fin (allConstraints A).length)
        (args : Fin (σ.arity r) → Fin (σ'.arity ((allConstraints A).get cIdx).1 * I.dim +
          (I.relFormula ((allConstraints A).get cIdx).1).numExist)),
        PPAtom.rel r args ∈ (I.relFormula ((allConstraints A).get cIdx).1).atoms ∧
        (fun i => ppRep I A (instRelArg I A cIdx (args i))) = tup))

/-- `pp`-definition gadget expansion `ppDefExpand D A`, defined as the dimension-`1`
specialization `ppInterpExpand (ppDef_to_ppInterp D) A`. -/
noncomputable def ppDefExpand {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (D : PPDefWitness B B') (A : RelStruct σ') : RelStruct σ :=
  ppInterpExpand (ppDef_to_ppInterp D) A

private noncomputable def ppDomWit {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (b' : Fin B'.dom) : Fin I.domFormula.numExist → Fin B.dom :=
  Classical.choose ((I.dom_spec (I.sec b')).mpr (by rw [I.proj_sec b']; rfl))

private theorem ppDomWit_spec {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (b' : Fin B'.dom) :
    ∀ a ∈ I.domFormula.atoms, a.eval B (ppJoin (I.sec b') (ppDomWit I b')) = true :=
  Classical.choose_spec ((I.dom_spec (I.sec b')).mpr (by rw [I.proj_sec b']; rfl))

private noncomputable def ppRelWit {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (r' : Fin σ'.numRel) (a' : Fin (σ'.arity r') → Fin B'.dom)
    (ha' : B'.rel r' a' = true) : Fin (I.relFormula r').numExist → Fin B.dom :=
  Classical.choose ((I.rel_spec r' (fun i => I.sec (a' i))).mpr ⟨a', fun i => I.proj_sec (a' i), ha'⟩)

private theorem ppRelWit_spec {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (r' : Fin σ'.numRel) (a' : Fin (σ'.arity r') → Fin B'.dom)
    (ha' : B'.rel r' a' = true) :
    ∀ a ∈ (I.relFormula r').atoms,
      a.eval B (ppJoin (flattenBlock fun i => I.sec (a' i)) (ppRelWit I r' a' ha')) = true :=
  Classical.choose_spec
    ((I.rel_spec r' (fun i => I.sec (a' i))).mpr ⟨a', fun i => I.proj_sec (a' i), ha'⟩)

private inductive PPVertSpec {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') where
  | single (v : Fin A.dom) (val : Fin B'.dom → Fin B.dom)
  | relC (cIdx : Fin (allConstraints A).length)
      (val : (a' : Fin (σ'.arity ((allConstraints A).get cIdx).1) → Fin B'.dom) →
        B'.rel ((allConstraints A).get cIdx).1 a' = true → Fin B.dom)
  | const (b₀ : Fin B.dom)

private noncomputable def ppVertSpec {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (u : Fin (ppExpandDom I A)) :
    PPVertSpec I A :=
  if h1 : u.val < A.dom * I.dim then
    PPVertSpec.single
      ⟨u.val / I.dim, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ h1)⟩
      (fun b' => I.sec b' ⟨u.val % I.dim, Nat.mod_lt u.val I.dim_pos⟩)
  else if h2 : u.val < A.dom * I.dim + A.dom * I.domFormula.numExist then
    have hpos : 0 < I.domFormula.numExist := by
      by_contra h0; have hz : I.domFormula.numExist = 0 := by omega
      rw [hz, Nat.mul_zero, Nat.add_zero] at h2; exact h1 h2
    let off := u.val - A.dom * I.dim
    PPVertSpec.single
      ⟨off / I.domFormula.numExist,
        Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ (show off < A.dom * I.domFormula.numExist by omega))⟩
      (fun b' => ppDomWit I b' ⟨off % I.domFormula.numExist, Nat.mod_lt off hpos⟩)
  else if hpos : 0 < maxRelExist I then
    let off := u.val - (A.dom * I.dim + A.dom * I.domFormula.numExist)
    let cIdx : Fin (allConstraints A).length := ⟨off / maxRelExist I,
      Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ (by have := u.isLt; dsimp only [ppExpandDom] at this; omega))⟩
    let lval := off % maxRelExist I
    if hl : lval < (I.relFormula ((allConstraints A).get cIdx).1).numExist then
      PPVertSpec.relC cIdx (fun a' ha' => ppRelWit I _ a' ha' ⟨lval, hl⟩)
    else PPVertSpec.const ⟨0, B.dom_pos⟩
  else PPVertSpec.const ⟨0, B.dom_pos⟩

private theorem ppVertSpec_base {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (v : Fin A.dom) (j : Fin I.dim) :
    ppVertSpec I A (ppBaseVert I A v j) = PPVertSpec.single v (fun b' => I.sec b' j) := by
  have hlt : (ppBaseVert I A v j).val < A.dom * I.dim := by
    have h1 : (v.val + 1) * I.dim ≤ A.dom * I.dim := Nat.mul_le_mul_right I.dim v.isLt
    have h2 : v.val * I.dim + j.val < (v.val + 1) * I.dim := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
    exact Nat.lt_of_lt_of_le h2 h1
  dsimp only [ppVertSpec]; simp only [hlt, ↓reduceDIte]
  have hd : (v.val * I.dim + j.val) / I.dim = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_div I.dim_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hm : (v.val * I.dim + j.val) % I.dim = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  congr 1; · exact Fin.ext hd
  · funext b'; congr 1; exact Fin.ext hm

private theorem ppVertSpec_domExist {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (v : Fin A.dom)
    (l : Fin I.domFormula.numExist) :
    ppVertSpec I A (ppDomExistVert I A v l) = PPVertSpec.single v (fun b' => ppDomWit I b' l) := by
  have hge : ¬ (ppDomExistVert I A v l).val < A.dom * I.dim := by dsimp only [ppDomExistVert]; omega
  have hlt : (ppDomExistVert I A v l).val < A.dom * I.dim + A.dom * I.domFormula.numExist := by
    have h1 : (v.val + 1) * I.domFormula.numExist ≤ A.dom * I.domFormula.numExist :=
      Nat.mul_le_mul_right _ v.isLt
    have h2 : v.val * I.domFormula.numExist + l.val < (v.val + 1) * I.domFormula.numExist := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left l.isLt _
    dsimp only [ppDomExistVert]; omega
  dsimp only [ppVertSpec]; simp only [hge, hlt, ↓reduceDIte]
  have hpos : 0 < I.domFormula.numExist := Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt
  have hoff : (ppDomExistVert I A v l).val - A.dom * I.dim = v.val * I.domFormula.numExist + l.val := by
    dsimp only [ppDomExistVert]; omega
  have hd : ((ppDomExistVert I A v l).val - A.dom * I.dim) / I.domFormula.numExist = v.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt l.isLt, Nat.add_zero]
  have hm : ((ppDomExistVert I A v l).val - A.dom * I.dim) % I.domFormula.numExist = l.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt l.isLt]
  congr 1; · exact Fin.ext hd
  · funext b'; congr 1; exact Fin.ext hm

private theorem ppVertSpec_relExist {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (cIdx : Fin (allConstraints A).length)
    (l : Fin (I.relFormula ((allConstraints A).get cIdx).1).numExist) :
    ppVertSpec I A (ppRelExistVert I A cIdx l) =
      PPVertSpec.relC cIdx (fun a' ha' => ppRelWit I _ a' ha' l) := by
  have hge1 : ¬ (ppRelExistVert I A cIdx l).val < A.dom * I.dim := by dsimp only [ppRelExistVert]; omega
  have hge2 : ¬ (ppRelExistVert I A cIdx l).val < A.dom * I.dim + A.dom * I.domFormula.numExist := by
    dsimp only [ppRelExistVert]; omega
  have hlm : l.val < maxRelExist I := Nat.lt_of_lt_of_le l.isLt (le_maxRelExist I _)
  have hpos : 0 < maxRelExist I := Nat.lt_of_le_of_lt (Nat.zero_le _) hlm
  dsimp only [ppVertSpec]; simp only [hge1, hge2, hpos, ↓reduceDIte]
  have hoff : (ppRelExistVert I A cIdx l).val - (A.dom * I.dim + A.dom * I.domFormula.numExist) =
      cIdx.val * maxRelExist I + l.val := by dsimp only [ppRelExistVert]; omega
  have hd : ((ppRelExistVert I A cIdx l).val -
      (A.dom * I.dim + A.dom * I.domFormula.numExist)) / maxRelExist I = cIdx.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlm, Nat.add_zero]
  have hm : ((ppRelExistVert I A cIdx l).val -
      (A.dom * I.dim + A.dom * I.domFormula.numExist)) % maxRelExist I = l.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlm]
  have hdiv_lt : ((ppRelExistVert I A cIdx l).val -
      (A.dom * I.dim + A.dom * I.domFormula.numExist)) / maxRelExist I < (allConstraints A).length :=
    hd.symm ▸ cIdx.isLt
  have hc_eq : (⟨((ppRelExistVert I A cIdx l).val -
      (A.dom * I.dim + A.dom * I.domFormula.numExist)) / maxRelExist I, hdiv_lt⟩ :
      Fin (allConstraints A).length) = cIdx := Fin.ext hd
  have hhl : ((ppRelExistVert I A cIdx l).val -
      (A.dom * I.dim + A.dom * I.domFormula.numExist)) % maxRelExist I <
      (I.relFormula ((allConstraints A).get ⟨_, hdiv_lt⟩).1).numExist := by
    rw [hm, hc_eq]; exact l.isLt
  simp only [hhl, ↓reduceDIte]
  have hcast : ∀ (c₁ c₂ : Fin (allConstraints A).length) (he : c₁ = c₂)
      (l₁ : Fin (I.relFormula ((allConstraints A).get c₁).1).numExist)
      (l₂ : Fin (I.relFormula ((allConstraints A).get c₂).1).numExist),
      l₁.val = l₂.val →
      PPVertSpec.relC (I := I) (A := A) c₁ (fun a' ha' => ppRelWit I _ a' ha' l₁) =
      PPVertSpec.relC c₂ (fun a' ha' => ppRelWit I _ a' ha' l₂) := by
    intro c₁ c₂ he l₁ l₂ hv; subst he; congr 1; funext a' ha'; congr 1; exact Fin.ext hv
  exact hcast _ cIdx hc_eq _ l hm

/-- **Equisatisfiability of `ppInterpExpand` (`ppInterpExpand_sat_iff`):**
`CSPSat (ppInterpExpand I A) B ↔ CSPSat A B'`. -/
theorem ppInterpExpand_sat_iff {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') :
    CSPSat (ppInterpExpand I A) B ↔ CSPSat A B' := by
  constructor
  · rintro ⟨h⟩
    let h' : Fin (ppExpandDom I A) → Fin B.dom := fun u => h.toFun (ppRep I A u)
    have hdom_ok : ∀ v : Fin A.dom, ∃ b' : Fin B'.dom,
        I.proj (fun j => h' (ppBaseVert I A v j)) = some b' := by
      intro v
      have hev : I.domFormula.eval B (fun j => h' (ppBaseVert I A v j)) := by
        refine ⟨fun l => h' (ppDomExistVert I A v l), fun a ha => ?_⟩
        have harg : ∀ k, ppJoin (fun j => h' (ppBaseVert I A v j))
            (fun l => h' (ppDomExistVert I A v l)) k = h' (instDomArg I A v k) := fun k => by
          dsimp only [ppJoin, instDomArg]; split_ifs <;> rfl
        cases a with
        | eq a₁ a₂ =>
            dsimp only [PPAtom.eval]; rw [harg a₁, harg a₂]
            have heq : ppEqv I A (instDomArg I A v a₁) (instDomArg I A v a₂) :=
              Relation.ReflTransGen.single (Or.inl (Or.inl ⟨v, a₁, a₂, ha, rfl, rfl⟩))
            exact decide_eq_true (congrArg h.toFun (ppRep_eq_of_ppEqv I A heq))
        | rel r args =>
            dsimp only [PPAtom.eval]
            rw [show (fun i => ppJoin (fun j => h' (ppBaseVert I A v j))
                (fun l => h' (ppDomExistVert I A v l)) (args i)) =
                fun i => h.toFun (ppRep I A (instDomArg I A v (args i))) from
              funext fun i => harg (args i)]
            exact h.map_rel r _ (decide_eq_true (Or.inl ⟨v, args, ha, rfl⟩))
      exact Option.isSome_iff_exists.mp ((I.dom_spec _).mp hev)
    let g : Fin A.dom → Fin B'.dom := fun v => Classical.choose (hdom_ok v)
    have hg : ∀ v, I.proj (fun j => h' (ppBaseVert I A v j)) = some (g v) :=
      fun v => Classical.choose_spec (hdom_ok v)
    refine ⟨⟨g, fun r' t hAt => ?_⟩⟩
    obtain ⟨cFin, hc_eq⟩ := List.mem_iff_get.mp ((mem_allConstraints_iff A ⟨r', t⟩).mpr hAt)
    have hrel_ev : (I.relFormula r').eval B (flattenBlock fun i j => h' (ppBaseVert I A (t i) j)) := by
      have hgen : ∀ (c : Σ r : Fin σ'.numRel, Fin (σ'.arity r) → Fin A.dom),
          (allConstraints A).get cFin = c →
          (I.relFormula c.1).eval B (flattenBlock fun i j => h' (ppBaseVert I A (c.2 i) j)) := by
        rintro ⟨r₀, t₀⟩ hce
        have h_base : (I.relFormula ((allConstraints A).get cFin).1).eval B
            (flattenBlock fun i j => h' (ppBaseVert I A (((allConstraints A).get cFin).2 i) j)) := by
          refine ⟨fun l => h' (ppRelExistVert I A cFin l), fun a ha => ?_⟩
          have harg : ∀ k, ppJoin
                (flattenBlock fun i j => h' (ppBaseVert I A (((allConstraints A).get cFin).2 i) j))
                (fun l => h' (ppRelExistVert I A cFin l)) k =
              h' (instRelArg I A cFin k) := fun k => by
            dsimp only [ppJoin, instRelArg, flattenBlock]
            by_cases hk : k.val < σ'.arity ((allConstraints A).get cFin).1 * I.dim
            · simp only [hk, I.dim_pos, ↓reduceDIte]
            · simp only [hk, ↓reduceDIte]
          cases a with
          | eq a₁ a₂ =>
              dsimp only [PPAtom.eval]; rw [harg a₁, harg a₂]
              have heq : ppEqv I A (instRelArg I A cFin a₁) (instRelArg I A cFin a₂) :=
                Relation.ReflTransGen.single (Or.inl (Or.inr ⟨cFin, a₁, a₂, ha, rfl, rfl⟩))
              exact decide_eq_true (congrArg h.toFun (ppRep_eq_of_ppEqv I A heq))
          | rel r args =>
              dsimp only [PPAtom.eval]
              rw [show (fun i => ppJoin
                  (flattenBlock fun i' j => h' (ppBaseVert I A (((allConstraints A).get cFin).2 i') j))
                  (fun l => h' (ppRelExistVert I A cFin l)) (args i)) =
                  fun i => h.toFun (ppRep I A (instRelArg I A cFin (args i))) from
                funext fun i => harg (args i)]
              exact h.map_rel r _ (decide_eq_true (Or.inr ⟨cFin, args, ha, rfl⟩))
        rw [hce] at h_base; exact h_base
      exact hgen ⟨r', t⟩ hc_eq
    obtain ⟨b', hb', hB'b⟩ := (I.rel_spec r' _).mp hrel_ev
    rw [show (fun i => g (t i)) = b' from funext fun i => by
      have h1 := hg (t i); rw [hb' i] at h1; exact Option.some.inj h1.symm]
    exact hB'b
  · rintro ⟨g⟩
    let h₀ : Fin (ppExpandDom I A) → Fin B.dom := fun u =>
      match ppVertSpec I A u with
      | PPVertSpec.single v val => val (g.toFun v)
      | PPVertSpec.relC cIdx val =>
          let c := (allConstraints A).get cIdx
          val (fun i => g.toFun (c.2 i))
            (g.map_rel c.1 c.2 ((mem_allConstraints_iff A c).mp (List.get_mem _ _)))
      | PPVertSpec.const b₀ => b₀
    have hh₀_domArg : ∀ v k, h₀ (instDomArg I A v k) =
        ppJoin (I.sec (g.toFun v)) (ppDomWit I (g.toFun v)) k := fun v k => by
      dsimp only [instDomArg, ppJoin, h₀]; split_ifs with hk
      · rw [ppVertSpec_base]
      · rw [ppVertSpec_domExist]
    have hh₀_relArg : ∀ cIdx k, h₀ (instRelArg I A cIdx k) =
        ppJoin (flattenBlock fun i => I.sec (g.toFun (((allConstraints A).get cIdx).2 i)))
          (ppRelWit I _ (fun i => g.toFun (((allConstraints A).get cIdx).2 i))
            (g.map_rel _ _ ((mem_allConstraints_iff A _).mp (List.get_mem _ _)))) k := fun cIdx k => by
      dsimp only [instRelArg, ppJoin, flattenBlock, h₀]
      by_cases hk : k.val < σ'.arity ((allConstraints A).get cIdx).1 * I.dim
      · simp only [hk, I.dim_pos, ↓reduceDIte]; rw [ppVertSpec_base]
      · simp only [hk, ↓reduceDIte]; rw [ppVertSpec_relExist]
    have hh₀_eqv : ∀ {u w}, ppEqv I A u w → h₀ u = h₀ w := by
      have hedge : ∀ {u w}, ppEqEdge I A u w → h₀ u = h₀ w := by
        rintro u w (⟨v, a₁, a₂, ha, rfl, rfl⟩ | ⟨cIdx, a₁, a₂, ha, rfl, rfl⟩)
        · have he := ppDomWit_spec I (g.toFun v) (PPAtom.eq a₁ a₂) ha
          dsimp only [PPAtom.eval] at he; rw [hh₀_domArg, hh₀_domArg]; exact of_decide_eq_true he
        · have he := ppRelWit_spec I _ _
            (g.map_rel _ _ ((mem_allConstraints_iff A _).mp (List.get_mem _ _))) (PPAtom.eq a₁ a₂) ha
          dsimp only [PPAtom.eval] at he; rw [hh₀_relArg, hh₀_relArg]; exact of_decide_eq_true he
      intro u w h; induction h with
      | refl => rfl
      | tail _ hstep ih => exact ih.trans (hstep.elim hedge fun h' => (hedge h').symm)
    refine ⟨⟨h₀, fun r tup htup => ?_⟩⟩
    simp only [ppInterpExpand, decide_eq_true_eq] at htup
    rcases htup with ⟨v, args, ha, rfl⟩ | ⟨cIdx, args, ha, rfl⟩
    · rw [show (fun i => h₀ (ppRep I A (instDomArg I A v (args i)))) =
          fun i => ppJoin (I.sec (g.toFun v)) (ppDomWit I (g.toFun v)) (args i) from
        funext fun i => by rw [← hh₀_eqv (ppEqv_ppRep I A _), hh₀_domArg]]
      exact ppDomWit_spec I (g.toFun v) (PPAtom.rel r args) ha
    · rw [show (fun i => h₀ (ppRep I A (instRelArg I A cIdx (args i)))) =
          fun i => ppJoin (flattenBlock fun i' => I.sec (g.toFun (((allConstraints A).get cIdx).2 i')))
            (ppRelWit I _ (fun i' => g.toFun (((allConstraints A).get cIdx).2 i'))
              (g.map_rel _ _ ((mem_allConstraints_iff A _).mp (List.get_mem _ _)))) (args i) from
        funext fun i => by rw [← hh₀_eqv (ppEqv_ppRep I A _), hh₀_relArg]]
      exact ppRelWit_spec I _ _
        (g.map_rel _ _ ((mem_allConstraints_iff A _).mp (List.get_mem _ _))) (PPAtom.rel r args) ha

/-- **Equisatisfiability of `ppDefExpand` (`ppDefExpand_sat_iff`):**
`CSPSat (ppDefExpand D A) B ↔ CSPSat A B'`. -/
theorem ppDefExpand_sat_iff {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (D : PPDefWitness B B') (A : RelStruct σ') :
    CSPSat (ppDefExpand D A) B ↔ CSPSat A B' :=
  ppInterpExpand_sat_iff (ppDef_to_ppInterp D) A

/-! ## Section 4: Atserias–Ochremiak Main Invariance Theorems (`PPInterp`, `PPDef`, `PPConstruct`) -/

private theorem kConsistency_cspCNF_assign_list {σ' : RelSig} {A B' : RelStruct σ'} {M : Nat}
    (H' : KConsistencyFamily (cspCNF A B') M) :
    ∀ (vs : List (Fin A.dom)) {ρ : PartialAssign (A.dom * B'.dom)},
      H'.mem ρ → assignCard ρ + vs.length + B'.dom ≤ M →
      ∃ ρ₁ : PartialAssign (A.dom * B'.dom),
        H'.mem ρ₁ ∧ SubAssign ρ ρ₁ ∧ assignCard ρ₁ ≤ assignCard ρ + vs.length ∧
        ∀ v ∈ vs, ∃ b' : Fin B'.dom, ρ₁ (cspVar A B' v b') = some true
  | [], ρ, hρ, _ => ⟨ρ, hρ, SubAssign.refl ρ, Nat.le_refl _, fun _ h => by cases h⟩
  | v :: rest, ρ, hρ, hroom => by
      obtain ⟨b', hb', hsub1⟩ := kConsistency_cspCNF_assign_vertex H' hρ (by simp at hroom; omega) v
      have hcard1 : assignCard (assignSet ρ (cspVar A B' v b') true) ≤ assignCard ρ + 1 :=
        assignCard_assignSet_le ρ _ true
      obtain ⟨ρ₁, hρ₁, hsub2, hcard2, hall⟩ :=
        kConsistency_cspCNF_assign_list H' rest hb' (by simp at hroom; omega)
      refine ⟨ρ₁, hρ₁, SubAssign.trans hsub1 hsub2, by simp; omega, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact ⟨b', hsub2 _ _ (by simp [assignSet])⟩
      · exact hall w hmem

private def ppSpecSupport {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') : PPVertSpec I A → List (Fin A.dom)
  | PPVertSpec.single v _ => [v]
  | PPVertSpec.relC cIdx _ =>
      (List.finRange (σ'.arity ((allConstraints A).get cIdx).1)).map ((allConstraints A).get cIdx).2
  | PPVertSpec.const _ => []

private theorem ppSpecSupport_length_le {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (s : PPVertSpec I A) :
    (ppSpecSupport I A s).length ≤ max 1 σ'.maxArity := by
  cases s with
  | single _ _ => exact Nat.le_max_left _ _
  | relC cIdx _ =>
      dsimp only [ppSpecSupport]; rw [List.length_map, List.length_finRange]
      exact le_trans (σ'.arity_le_maxArity _) (Nat.le_max_right _ _)
  | const _ => exact Nat.zero_le _

private def ppSpecEvalAt {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (ρ' : PartialAssign (A.dom * B'.dom)) :
    PPVertSpec I A → Fin B.dom → Prop
  | PPVertSpec.single v val, b => ∃ b' : Fin B'.dom, ρ' (cspVar A B' v b') = some true ∧ val b' = b
  | PPVertSpec.relC cIdx val, b =>
      ∃ (a' : Fin (σ'.arity ((allConstraints A).get cIdx).1) → Fin B'.dom)
        (ha' : B'.rel ((allConstraints A).get cIdx).1 a' = true),
        (∀ i, ρ' (cspVar A B' (((allConstraints A).get cIdx).2 i) (a' i)) = some true) ∧ val a' ha' = b
  | PPVertSpec.const b₀, b => b = b₀

private theorem ppSpecEvalAt_unique {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') {ρ' : PartialAssign (A.dom * B'.dom)}
    (hloc : LocallyConsistent (cspCNF A B') ρ') {s : PPVertSpec I A} {b₁ b₂ : Fin B.dom}
    (h1 : ppSpecEvalAt I A ρ' s b₁) (h2 : ppSpecEvalAt I A ρ' s b₂) : b₁ = b₂ := by
  cases s with
  | single v val =>
      obtain ⟨a₁, ha₁, rfl⟩ := h1; obtain ⟨a₂, ha₂, rfl⟩ := h2
      rw [locallyConsistent_cspCNF_unique hloc v ha₁ ha₂]
  | relC cIdx val =>
      obtain ⟨a₁, ha₁, hρ₁, rfl⟩ := h1; obtain ⟨a₂, ha₂, hρ₂, rfl⟩ := h2
      have heq : a₁ = a₂ := funext fun i => locallyConsistent_cspCNF_unique hloc _ (hρ₁ i) (hρ₂ i)
      subst heq; rfl
  | const b₀ => exact h1.trans h2.symm

private theorem ppSpecEvalAt_mono {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') {ρ₁ ρ₂ : PartialAssign (A.dom * B'.dom)}
    (hsub : SubAssign ρ₁ ρ₂) {s : PPVertSpec I A} {b : Fin B.dom}
    (h : ppSpecEvalAt I A ρ₁ s b) : ppSpecEvalAt I A ρ₂ s b := by
  cases s with
  | single _ _ => obtain ⟨b', hb', rfl⟩ := h; exact ⟨b', hsub _ _ hb', rfl⟩
  | relC _ _ => obtain ⟨a', ha', hρ', rfl⟩ := h; exact ⟨a', ha', fun i => hsub _ _ (hρ' i), rfl⟩
  | const _ => exact h

private theorem ppSpecEvalAt_of_verts {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') {ρ' : PartialAssign (A.dom * B'.dom)}
    (hloc : LocallyConsistent (cspCNF A B') ρ') (s : PPVertSpec I A)
    (hcov : ∀ v ∈ ppSpecSupport I A s, ∃ b' : Fin B'.dom, ρ' (cspVar A B' v b') = some true) :
    ∃ b : Fin B.dom, ppSpecEvalAt I A ρ' s b := by
  cases s with
  | single v val =>
      obtain ⟨b', hb'⟩ := hcov v List.mem_cons_self; exact ⟨val b', b', hb', rfl⟩
  | relC cIdx val =>
      have hch : ∀ i, ∃ b' : Fin B'.dom, ρ' (cspVar A B' (((allConstraints A).get cIdx).2 i) b') = some true :=
        fun i => hcov _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      let a' : Fin (σ'.arity ((allConstraints A).get cIdx).1) → Fin B'.dom := fun i => Classical.choose (hch i)
      have ha'_ρ : ∀ i, ρ' (cspVar A B' (((allConstraints A).get cIdx).2 i) (a' i)) = some true :=
        fun i => Classical.choose_spec (hch i)
      have ha'_rel : B'.rel ((allConstraints A).get cIdx).1 a' = true := by
        cases hrel : B'.rel ((allConstraints A).get cIdx).1 a' with
        | true => rfl
        | false =>
            exfalso
            have hAt := (mem_allConstraints_iff A _).mp (List.get_mem (allConstraints A) cIdx)
            have hlc := (locallyConsistent_iff _ _).mp hloc
              (relForbidClause A B' ((allConstraints A).get cIdx).1 ((allConstraints A).get cIdx).2 a')
              (relForbidClause_mem_cspCNF A B' ((allConstraints A).get cIdx).1
                ((allConstraints A).get cIdx).2 a' hAt hrel)
            have hf : (relForbidClause A B' ((allConstraints A).get cIdx).1
                ((allConstraints A).get cIdx).2 a').falsifiedBy ρ' = true := by
              rw [Clause.falsifiedBy_iff]; intro l hl
              obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl; simp only [ha'_ρ i]; rfl
            rw [hf] at hlc; cases hlc
      exact ⟨val a' ha'_rel, a', ha'_rel, ha'_ρ, rfl⟩
  | const b₀ => exact ⟨b₀, rfl⟩

private theorem assignCard_union_restrictToVerts_le {σ' : RelSig} (A B' : RelStruct σ')
    {ρ₀ ρ' : PartialAssign (A.dom * B'.dom)} (hloc : LocallyConsistent (cspCNF A B') ρ')
    (vs : List (Fin A.dom)) :
    assignCard (fun u => if (ρ₀ u).isSome ∨ (cspVarVert A B' u ∈ vs ∧ ρ' u = some true) then
      ρ' u else none) ≤ assignCard ρ₀ + vs.length := by
  let ρ_u : PartialAssign (A.dom * B'.dom) := fun u =>
    if (ρ₀ u).isSome ∨ (cspVarVert A B' u ∈ vs ∧ ρ' u = some true) then ρ' u else none
  let posDom : List (Fin (A.dom * B'.dom)) :=
    (assignDom ρ_u).filter fun u => decide (u ∉ assignDom ρ₀)
  have hnd_pos : posDom.Nodup := (assignDom_nodup ρ_u).filter _
  have hinj : ∀ u₁ ∈ posDom, ∀ u₂ ∈ posDom, cspVarVert A B' u₁ = cspVarVert A B' u₂ → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ hveq
    have h1 := List.mem_filter.mp hu₁; have h2 := List.mem_filter.mp hu₂
    have hnin1 : (ρ₀ u₁).isSome = false := by
      cases h : ρ₀ u₁ with
      | none => rfl
      | some val => exfalso; exact of_decide_eq_true h1.2 ((mem_assignDom_iff ρ₀ u₁).mpr (by simp [h]))
    have hnin2 : (ρ₀ u₂).isSome = false := by
      cases h : ρ₀ u₂ with
      | none => rfl
      | some val => exfalso; exact of_decide_eq_true h2.2 ((mem_assignDom_iff ρ₀ u₂).mpr (by simp [h]))
    have hd1 := (mem_assignDom_iff ρ_u u₁).mp h1.1
    have hd2 := (mem_assignDom_iff ρ_u u₂).mp h2.1
    dsimp only [ρ_u] at hd1 hd2; simp only [hnin1, hnin2, Bool.false_eq_true, false_or] at hd1 hd2
    split_ifs at hd1 with hc1
    · split_ifs at hd2 with hc2
      · have hv1 : ρ' (cspVar A B' (cspVarVert A B' u₁) (cspVarVal A B' u₁)) = some true := by
          rw [cspVar_vert_val]; exact hc1.2
        have hv2 : ρ' (cspVar A B' (cspVarVert A B' u₁) (cspVarVal A B' u₂)) = some true := by
          rw [hveq, cspVar_vert_val]; exact hc2.2
        have hev := locallyConsistent_cspCNF_unique hloc _ hv1 hv2
        rw [← cspVar_vert_val A B' u₁, ← cspVar_vert_val A B' u₂, hveq, hev]
      · simp at hd2
    · simp at hd1
  have hpos_le : posDom.length ≤ vs.length := by
    have hnd_m : (posDom.map (cspVarVert A B')).Nodup :=
      (List.nodup_map_iff_inj_on hnd_pos).mpr hinj
    have hlen := nodup_length_le_of_subset (posDom.map (cspVarVert A B')) vs hnd_m fun v hv => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      have h1 := List.mem_filter.mp hu
      have hnin1 : (ρ₀ u).isSome = false := by
        cases h : ρ₀ u with
        | none => rfl
        | some val => exfalso; exact of_decide_eq_true h1.2 ((mem_assignDom_iff ρ₀ u).mpr (by simp [h]))
      have hd1 := (mem_assignDom_iff ρ_u u).mp h1.1
      dsimp only [ρ_u] at hd1; simp only [hnin1, Bool.false_eq_true, false_or] at hd1
      split_ifs at hd1 with hc1; · exact hc1.1
      · simp at hd1
    simpa [List.length_map] using hlen
  have hsub_all : ∀ u ∈ assignDom ρ_u, u ∈ assignDom ρ₀ ++ posDom := fun u hu => by
    by_cases hm : u ∈ assignDom ρ₀
    · exact List.mem_append_left _ hm
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hu, decide_eq_true hm⟩)
  have htot := nodup_length_le_of_subset (assignDom ρ_u) (assignDom ρ₀ ++ posDom)
    (assignDom_nodup ρ_u) hsub_all
  rw [List.length_append] at htot
  change (assignDom ρ_u).length ≤ assignCard ρ₀ + vs.length
  dsimp only [assignCard] at *; omega

private theorem ppSpecEvalAt_restrict_union {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ')
    (ρ₀ ρ' : PartialAssign (A.dom * B'.dom)) (vs : List (Fin A.dom))
    (sp : PPVertSpec I A) {b : Fin B.dom}
    (hmem : ∀ v ∈ ppSpecSupport I A sp, v ∈ vs) (hsp : ppSpecEvalAt I A ρ' sp b) :
    ppSpecEvalAt I A (fun w => if (ρ₀ w).isSome ∨ (cspVarVert A B' w ∈ vs ∧ ρ' w = some true) then ρ' w else none)
      sp b := by
  cases sp with
  | single v val =>
      obtain ⟨b', hb', rfl⟩ := hsp
      have hc : (ρ₀ (cspVar A B' v b')).isSome = true ∨
          (cspVarVert A B' (cspVar A B' v b') ∈ vs ∧ ρ' (cspVar A B' v b') = some true) :=
        Or.inr ⟨by rw [cspVarVert_cspVar]; exact hmem v (by simp [ppSpecSupport]), hb'⟩
      exact ⟨b', by simp only [hc, ↓reduceIte]; exact hb', rfl⟩
  | relC cIdx val =>
      obtain ⟨a', ha', hρ', rfl⟩ := hsp
      refine ⟨a', ha', fun i => ?_, rfl⟩
      have hc : (ρ₀ (cspVar A B' (((allConstraints A).get cIdx).2 i) (a' i))).isSome = true ∨
          (cspVarVert A B' (cspVar A B' (((allConstraints A).get cIdx).2 i) (a' i)) ∈ vs ∧
            ρ' (cspVar A B' (((allConstraints A).get cIdx).2 i) (a' i)) = some true) :=
        Or.inr ⟨by rw [cspVarVert_cspVar]; exact hmem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩), hρ' i⟩
      simp only [hc, ↓reduceIte]; exact hρ' i
  | const b₀ => exact hsp

private theorem kConsistency_ppEqv_agree {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') {M K : Nat}
    (H' : KConsistencyFamily (cspCNF A B') M) {ρ₀ : PartialAssign (A.dom * B'.dom)}
    (_hρ₀ : H'.mem ρ₀) (hK : assignCard ρ₀ ≤ K)
    (hM : K + 2 * max 1 σ'.maxArity + B'.dom ≤ M)
    {u w : Fin (ppExpandDom I A)} (heqv : ppEqv I A u w) :
    ∀ {ρ₁ : PartialAssign (A.dom * B'.dom)} {b : Fin B.dom},
      H'.mem ρ₁ → SubAssign ρ₀ ρ₁ → assignCard ρ₁ ≤ K + max 1 σ'.maxArity →
      ppSpecEvalAt I A ρ₁ (ppVertSpec I A u) b →
      ∃ ρ₂ : PartialAssign (A.dom * B'.dom),
        H'.mem ρ₂ ∧ SubAssign ρ₀ ρ₂ ∧ assignCard ρ₂ ≤ K + max 1 σ'.maxArity ∧
        ppSpecEvalAt I A ρ₂ (ppVertSpec I A w) b := by
  have hstep_edge : ∀ {x y : Fin (ppExpandDom I A)}, ppEqEdge I A x y →
      ∀ {ρ₁ : PartialAssign (A.dom * B'.dom)} {b : Fin B.dom},
        H'.mem ρ₁ → SubAssign ρ₀ ρ₁ → assignCard ρ₁ ≤ K + max 1 σ'.maxArity →
        (ppSpecEvalAt I A ρ₁ (ppVertSpec I A x) b →
          ∃ ρ₂, H'.mem ρ₂ ∧ SubAssign ρ₀ ρ₂ ∧ assignCard ρ₂ ≤ K + max 1 σ'.maxArity ∧
            ppSpecEvalAt I A ρ₂ (ppVertSpec I A y) b) ∧
        (ppSpecEvalAt I A ρ₁ (ppVertSpec I A y) b →
          ∃ ρ₂, H'.mem ρ₂ ∧ SubAssign ρ₀ ρ₂ ∧ assignCard ρ₂ ≤ K + max 1 σ'.maxArity ∧
            ppSpecEvalAt I A ρ₂ (ppVertSpec I A x) b) := by
    intro x y hedge ρ₁ b hρ₁ hsub₀₁ hcard₁
    have hboth : ∃ ρ_b : PartialAssign (A.dom * B'.dom),
        H'.mem ρ_b ∧ SubAssign ρ₁ ρ_b ∧
        ∃ b_c : Fin B.dom, ppSpecEvalAt I A ρ_b (ppVertSpec I A x) b_c ∧
          ppSpecEvalAt I A ρ_b (ppVertSpec I A y) b_c := by
      rcases hedge with ⟨v, a₁, a₂, ha, rfl, rfl⟩ | ⟨cIdx, a₁, a₂, ha, rfl, rfl⟩
      · obtain ⟨ρ_b, hρ_b, hsub_b, _, hcov_b⟩ := kConsistency_cspCNF_assign_list H' [v] hρ₁ (by
          simp only [List.length_singleton]; have : 1 ≤ max 1 σ'.maxArity := Nat.le_max_left _ _; omega)
        obtain ⟨b', hb'⟩ := hcov_b v List.mem_cons_self
        have heq_a := of_decide_eq_true (ppDomWit_spec I b' (PPAtom.eq a₁ a₂) ha)
        have hspec_arg : ∀ k, ppSpecEvalAt I A ρ_b (ppVertSpec I A (instDomArg I A v k))
            (ppJoin (I.sec b') (ppDomWit I b') k) := fun k => by
          dsimp only [instDomArg, ppJoin]; split_ifs with hk
          · rw [ppVertSpec_base]; exact ⟨b', hb', rfl⟩
          · rw [ppVertSpec_domExist]; exact ⟨b', hb', rfl⟩
        exact ⟨ρ_b, hρ_b, hsub_b, _, hspec_arg a₁, heq_a ▸ hspec_arg a₂⟩
      · let c := (allConstraints A).get cIdx
        let vs := (List.finRange (σ'.arity c.1)).map c.2
        have hvslen : vs.length ≤ max 1 σ'.maxArity := by
          dsimp only [vs]; rw [List.length_map, List.length_finRange]
          exact le_trans (σ'.arity_le_maxArity _) (Nat.le_max_right _ _)
        obtain ⟨ρ_b, hρ_b, hsub_b, _, hcov_b⟩ := kConsistency_cspCNF_assign_list H' vs hρ₁ (by omega)
        have hch : ∀ i, ∃ b' : Fin B'.dom, ρ_b (cspVar A B' (c.2 i) b') = some true :=
          fun i => hcov_b _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
        let a' : Fin (σ'.arity c.1) → Fin B'.dom := fun i => Classical.choose (hch i)
        have ha'_ρ : ∀ i, ρ_b (cspVar A B' (c.2 i) (a' i)) = some true :=
          fun i => Classical.choose_spec (hch i)
        have ha'_rel : B'.rel c.1 a' = true := by
          cases hr : B'.rel c.1 a' with
          | true => rfl
          | false =>
              exfalso
              have hAt := (mem_allConstraints_iff A c).mp (List.get_mem (allConstraints A) cIdx)
              have hlc := (locallyConsistent_iff _ _).mp (H'.locally_consistent hρ_b)
                (relForbidClause A B' c.1 c.2 a') (relForbidClause_mem_cspCNF A B' c.1 c.2 a' hAt hr)
              have hf : (relForbidClause A B' c.1 c.2 a').falsifiedBy ρ_b = true := by
                rw [Clause.falsifiedBy_iff]; intro l hl
                obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl; simp [ha'_ρ i]
              rw [hf] at hlc; cases hlc
        have heq_a := of_decide_eq_true (ppRelWit_spec I c.1 a' ha'_rel (PPAtom.eq a₁ a₂) ha)
        have hspec_arg : ∀ k, ppSpecEvalAt I A ρ_b (ppVertSpec I A (instRelArg I A cIdx k))
            (ppJoin (flattenBlock fun i => I.sec (a' i)) (ppRelWit I c.1 a' ha'_rel) k) := fun k => by
          dsimp only [instRelArg, ppJoin, flattenBlock, c]
          by_cases hk : k.val < σ'.arity ((allConstraints A).get cIdx).1 * I.dim
          · simp only [hk, I.dim_pos, ↓reduceDIte]; rw [ppVertSpec_base]
            exact ⟨a' _, ha'_ρ _, rfl⟩
          · simp only [hk, ↓reduceDIte]; rw [ppVertSpec_relExist]
            exact ⟨a', ha'_rel, ha'_ρ, rfl⟩
        exact ⟨ρ_b, hρ_b, hsub_b, _, hspec_arg a₁, heq_a ▸ hspec_arg a₂⟩
    obtain ⟨ρ_b, hρ_b, hsub_b, b_c, hbx, hby⟩ := hboth
    have hrestrict : ∀ (z : Fin (ppExpandDom I A)),
        ppSpecEvalAt I A ρ_b (ppVertSpec I A z) b →
        ∃ ρ₂, H'.mem ρ₂ ∧ SubAssign ρ₀ ρ₂ ∧ assignCard ρ₂ ≤ K + max 1 σ'.maxArity ∧
          ppSpecEvalAt I A ρ₂ (ppVertSpec I A z) b := by
      intro z hbz
      let vs := ppSpecSupport I A (ppVertSpec I A z)
      let ρ₂ : PartialAssign (A.dom * B'.dom) := fun u =>
        if (ρ₀ u).isSome ∨ (cspVarVert A B' u ∈ vs ∧ ρ_b u = some true) then ρ_b u else none
      have hsub_2b : SubAssign ρ₂ ρ_b := fun u val hu => by
        dsimp only [ρ₂] at hu; split_ifs at hu; exact hu
      have hsub_02 : SubAssign ρ₀ ρ₂ := fun u val hu => by
        dsimp only [ρ₂]
        have hc : (ρ₀ u).isSome = true ∨ (cspVarVert A B' u ∈ vs ∧ ρ_b u = some true) :=
          Or.inl (by simp [hu])
        simp only [hc, ↓reduceIte]; exact hsub_b u val (hsub₀₁ u val hu)
      have hcard2 : assignCard ρ₂ ≤ K + max 1 σ'.maxArity :=
        le_trans (assignCard_union_restrictToVerts_le A B' (H'.locally_consistent hρ_b) vs)
          (Nat.add_le_add hK (ppSpecSupport_length_le I A _))
      refine ⟨ρ₂, H'.downward_closed hρ_b hsub_2b, hsub_02, hcard2,
        ppSpecEvalAt_restrict_union I A ρ₀ ρ_b vs (ppVertSpec I A z) (fun _ h => h) hbz⟩
    constructor
    · intro hx1
      have hbc : b_c = b := ppSpecEvalAt_unique I A (H'.locally_consistent hρ_b) hbx
        (ppSpecEvalAt_mono I A hsub_b hx1)
      exact hrestrict y (hbc ▸ hby)
    · intro hy1
      have hbc : b_c = b := ppSpecEvalAt_unique I A (H'.locally_consistent hρ_b) hby
        (ppSpecEvalAt_mono I A hsub_b hy1)
      exact hrestrict x (hbc ▸ hbx)
  induction heqv with
  | refl => intro ρ₁ b hρ₁ hsub₁ hcard₁ hbx; exact ⟨ρ₁, hρ₁, hsub₁, hcard₁, hbx⟩
  | tail _ hstep ih =>
      intro ρ₁ b hρ₁ hsub₁ hcard₁ hbx
      obtain ⟨ρm, hρm, hsubm, hcardm, hbm⟩ := ih hρ₁ hsub₁ hcard₁ hbx
      rcases hstep with he | he
      · exact (hstep_edge he hρm hsubm hcardm).1 hbm
      · exact (hstep_edge he hρm hsubm hcardm).2 hbm

/-- **Atserias–Ochremiak `pp`-Interpretation Preservation for `Res` Width (`ppInterp_preserves_resWidth`):**
any `PPInterpWitness B B'` lifts narrow Resolution refutations of `cspCNF (ppInterpExpand I A) B`
at width `k` to narrow Resolution refutations of `cspCNF A B'` at width
`max 1 σ'.maxArity * k + (4 * max 1 σ'.maxArity + B'.dom)`. -/
theorem ppInterp_preserves_resWidth {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') :
    CNFWidthRed (max 1 σ'.maxArity) (4 * max 1 σ'.maxArity + B'.dom)
      (cspCNF (ppInterpExpand I A) B) (cspCNF A B') := by
  let E := ppInterpExpand I A
  let m := max 1 σ'.maxArity
  refine ⟨fun {k} href => ?_⟩
  rw [HasNarrowRes, (atserias_dalmau_width_duality (cspCNF A B') (m * k + (4 * m + B'.dom))).2.1]
  rw [HasNarrowRes, (atserias_dalmau_width_duality (cspCNF E B) k).2.1] at href
  refine ⟨fun H' => href.elim ?_⟩
  have hM_ge : m * (k + 1) + 3 * m + B'.dom ≤ m * k + (4 * m + B'.dom) + 1 := by
    have : m * (k + 1) = m * k + m := by ring
    omega
  refine
    { mem := fun ρ =>
        assignCard ρ ≤ k + 1 ∧
        ∃ ρ' : PartialAssign (A.dom * B'.dom),
          H'.mem ρ' ∧ assignCard ρ' ≤ m * assignCard ρ ∧
          ∀ (u : Fin E.dom) (b : Fin B.dom) (val : Bool),
            ρ (cspVar E B u b) = some val →
            ∃ b₀ : Fin B.dom, ppSpecEvalAt I A ρ' (ppVertSpec I A (ppRep I A u)) b₀ ∧
              val = decide (b₀ = b)
      witness := emptyAssign (E.dom * B.dom)
      witness_mem := ⟨by simp [assignCard_emptyAssign], emptyAssign (A.dom * B'.dom),
        H'.downward_closed H'.witness_mem (emptyAssign_subAssign _),
        by simp [assignCard_emptyAssign], fun _ _ _ h => by cases h⟩
      card_le := fun h => h.1
      locally_consistent := fun {ρ} ⟨hcard, ρ', hρ', hleρ', hcov⟩ => by
        rw [locallyConsistent_iff]; intro c hc
        by_contra hnotf
        have hf : c.falsifiedBy ρ = true := by cases h : c.falsifiedBy ρ <;> simp [h] at hnotf ⊢
        dsimp only [cspCNF] at hc
        rcases List.mem_append.mp hc with h12 | hrel_c
        · rcases List.mem_append.mp h12 with hdom_c | huniq_c
          · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hdom_c
            have hall : ∀ b : Fin B.dom, ρ (cspVar E B u b) = some false := fun b =>
              lit_falsified_eq ((List.all_eq_true.mp hf) ⟨cspVar E B u b, true⟩
                (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩))
            obtain ⟨b₀, hb₀, _⟩ := hcov u ⟨0, B.dom_pos⟩ false (hall ⟨0, B.dom_pos⟩)
            obtain ⟨b₁, hb₁, heq1⟩ := hcov u b₀ false (hall b₀)
            rw [ppSpecEvalAt_unique I A (H'.locally_consistent hρ') hb₀ hb₁] at heq1; simp at heq1
          · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp huniq_c
            obtain ⟨b₁, _, hb₁⟩ := List.mem_flatMap.mp hu
            obtain ⟨b₂, _, hb₂⟩ := List.mem_filterMap.mp hb₁
            split_ifs at hb₂ with hlt; injection hb₂ with hceq; subst hceq
            obtain ⟨c₁, hc₁, heq1⟩ := hcov u b₁ true
              (lit_falsified_eq ((List.all_eq_true.mp hf) ⟨cspVar E B u b₁, false⟩ (by simp [uniqClause])))
            obtain ⟨c₂, hc₂, heq2⟩ := hcov u b₂ true
              (lit_falsified_eq ((List.all_eq_true.mp hf) ⟨cspVar E B u b₂, false⟩ (by simp [uniqClause])))
            have heqc := ppSpecEvalAt_unique I A (H'.locally_consistent hρ') hc₁ hc₂
            exact Nat.ne_of_lt hlt (congrArg Fin.val
              ((of_decide_eq_true heq1.symm).symm.trans (heqc.trans (of_decide_eq_true heq2.symm))))
        · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hrel_c
          obtain ⟨tup, htup, hbtup⟩ := List.mem_flatMap.mp hr
          obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp hbtup
          have hEt : E.rel r tup = true := (List.mem_filter.mp htup).2
          have hBa : B.rel r a = false := by
            have h0 := (List.mem_filter.mp ha_m).2; cases h2 : B.rel r a <;> simp [h2] at h0 ⊢
          have hρ_a : ∀ i, ∃ b₀, ppSpecEvalAt I A ρ' (ppVertSpec I A (ppRep I A (tup i))) b₀ ∧ b₀ = a i := fun i => by
            obtain ⟨b₀, hb₀, heq⟩ := hcov (tup i) (a i) true (lit_falsified_eq ((List.all_eq_true.mp hf)
              ⟨cspVar E B (tup i) (a i), false⟩ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
            exact ⟨b₀, hb₀, of_decide_eq_true heq.symm⟩
          have hcardρ' : assignCard ρ' ≤ m * (k + 1) :=
            le_trans hleρ' (Nat.mul_le_mul_left m hcard)
          simp only [E, ppInterpExpand, decide_eq_true_eq] at hEt
          rcases hEt with ⟨v, args, hatom, rfl⟩ | ⟨cIdx, args, hatom, rfl⟩
          · obtain ⟨ρ_g, hρ_g, hsub_g, hcard_g, hcov_g⟩ := kConsistency_cspCNF_assign_list H' [v] hρ'
              (by simp only [List.length_singleton]; have : 1 ≤ m := Nat.le_max_left _ _; omega)
            obtain ⟨b', hb'⟩ := hcov_g v List.mem_cons_self
            have heq_a : ∀ i, ppJoin (I.sec b') (ppDomWit I b') (args i) = a i := by
              intro i
              have hsp_i : ppSpecEvalAt I A ρ_g (ppVertSpec I A (instDomArg I A v (args i)))
                  (ppJoin (I.sec b') (ppDomWit I b') (args i)) := by
                dsimp only [instDomArg, ppJoin]; split_ifs with hk
                · rw [ppVertSpec_base]; exact ⟨b', hb', rfl⟩
                · rw [ppVertSpec_domExist]; exact ⟨b', hb', rfl⟩
              have hcard_g' : assignCard ρ_g ≤ m * (k + 1) + m := by
                simp only [List.length_singleton] at hcard_g; have : 1 ≤ m := Nat.le_max_left _ _; omega
              obtain ⟨ρ₂, hρ₂, hsub₂, _, hrep_i⟩ := kConsistency_ppEqv_agree I A H' hρ_g hcard_g'
                (by omega) (ppEqv_ppRep I A (instDomArg I A v (args i))) hρ_g (SubAssign.refl _)
                (by omega) hsp_i
              obtain ⟨b₀, hb₀, rfl⟩ := hρ_a i
              rw [ppRep_idemp] at hb₀
              exact ppSpecEvalAt_unique I A (H'.locally_consistent hρ₂) hrep_i
                (ppSpecEvalAt_mono I A (SubAssign.trans hsub_g hsub₂) hb₀)
            have hBrel := ppDomWit_spec I b' (PPAtom.rel r args) hatom
            dsimp only [PPAtom.eval] at hBrel; rw [funext heq_a, hBa] at hBrel; cases hBrel
          · let c := (allConstraints A).get cIdx
            let vs := (List.finRange (σ'.arity c.1)).map c.2
            have hvslen : vs.length ≤ m := by
              dsimp only [vs, m]; rw [List.length_map, List.length_finRange]
              exact le_trans (σ'.arity_le_maxArity _) (Nat.le_max_right _ _)
            obtain ⟨ρ_g, hρ_g, hsub_g, hcard_g, hcov_g⟩ := kConsistency_cspCNF_assign_list H' vs hρ' (by omega)
            have hch : ∀ i, ∃ b' : Fin B'.dom, ρ_g (cspVar A B' (c.2 i) b') = some true :=
              fun i => hcov_g _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
            let a' : Fin (σ'.arity c.1) → Fin B'.dom := fun i => Classical.choose (hch i)
            have ha'_ρ : ∀ i, ρ_g (cspVar A B' (c.2 i) (a' i)) = some true :=
              fun i => Classical.choose_spec (hch i)
            have ha'_rel : B'.rel c.1 a' = true := by
              cases hr : B'.rel c.1 a' with
              | true => rfl
              | false =>
                  exfalso
                  have hAt := (mem_allConstraints_iff A c).mp (List.get_mem (allConstraints A) cIdx)
                  have hlc := (locallyConsistent_iff _ _).mp (H'.locally_consistent hρ_g)
                    (relForbidClause A B' c.1 c.2 a') (relForbidClause_mem_cspCNF A B' c.1 c.2 a' hAt hr)
                  have hf2 : (relForbidClause A B' c.1 c.2 a').falsifiedBy ρ_g = true := by
                    rw [Clause.falsifiedBy_iff]; intro l hl
                    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl; simp [ha'_ρ i]
                  rw [hf2] at hlc; cases hlc
            have heq_a : ∀ i, ppJoin (flattenBlock fun j => I.sec (a' j))
                (ppRelWit I c.1 a' ha'_rel) (args i) = a i := by
              intro i
              have hsp_i : ppSpecEvalAt I A ρ_g (ppVertSpec I A (instRelArg I A cIdx (args i)))
                  (ppJoin (flattenBlock fun j => I.sec (a' j)) (ppRelWit I c.1 a' ha'_rel) (args i)) := by
                dsimp only [instRelArg, ppJoin, flattenBlock, c]
                by_cases hk : (args i).val < σ'.arity ((allConstraints A).get cIdx).1 * I.dim
                · simp only [hk, I.dim_pos, ↓reduceDIte]; rw [ppVertSpec_base]; exact ⟨a' _, ha'_ρ _, rfl⟩
                · simp only [hk, ↓reduceDIte]; rw [ppVertSpec_relExist]; exact ⟨a', ha'_rel, ha'_ρ, rfl⟩
              have hcard_g' : assignCard ρ_g ≤ m * (k + 1) + m := by omega
              obtain ⟨ρ₂, hρ₂, hsub₂, _, hrep_i⟩ := kConsistency_ppEqv_agree I A H' hρ_g hcard_g'
                (by omega) (ppEqv_ppRep I A (instRelArg I A cIdx (args i))) hρ_g (SubAssign.refl _)
                (by omega) hsp_i
              obtain ⟨b₀, hb₀, rfl⟩ := hρ_a i
              rw [ppRep_idemp] at hb₀
              exact ppSpecEvalAt_unique I A (H'.locally_consistent hρ₂) hrep_i
                (ppSpecEvalAt_mono I A (SubAssign.trans hsub_g hsub₂) hb₀)
            have hBrel := ppRelWit_spec I c.1 a' ha'_rel (PPAtom.rel r args) hatom
            dsimp only [PPAtom.eval] at hBrel; rw [funext heq_a, hBa] at hBrel; cases hBrel
      downward_closed := fun {ρ₁ ρ₂} ⟨hcard₂, ρ', hρ', _, hcov₂⟩ hsub => by
        have hcard₁ := le_trans (assignCard_mono_of_subAssign hsub) hcard₂
        let vs : List (Fin A.dom) := (assignDom ρ₁).flatMap fun u =>
          ppSpecSupport I A (ppVertSpec I A (ppRep I A (cspVarVert E B u)))
        let ρ'_res : PartialAssign (A.dom * B'.dom) := fun w =>
          if (emptyAssign (A.dom * B'.dom) w).isSome ∨ (cspVarVert A B' w ∈ vs ∧ ρ' w = some true) then
            ρ' w else none
        have hsub_ρ' : SubAssign ρ'_res ρ' := fun w val hw => by
          dsimp only [ρ'_res] at hw; split_ifs at hw; exact hw
        have hvs_len : vs.length ≤ m * assignCard ρ₁ := by
          dsimp only [vs, assignCard]
          induction (assignDom ρ₁) with
          | nil => simp
          | cons u us ih =>
              rw [List.flatMap_cons, List.length_append, List.length_cons]
              have h1 := ppSpecSupport_length_le I A (ppVertSpec I A (ppRep I A (cspVarVert E B u)))
              have h2 : m * (us.length + 1) = m * us.length + m := by ring
              omega
        have hcard_res : assignCard ρ'_res ≤ m * assignCard ρ₁ := by
          have h1 := assignCard_union_restrictToVerts_le (ρ₀ := emptyAssign (A.dom * B'.dom)) A B'
            (H'.locally_consistent hρ') vs
          rw [assignCard_emptyAssign, Nat.zero_add] at h1; exact le_trans h1 hvs_len
        refine ⟨hcard₁, ρ'_res, H'.downward_closed hρ' hsub_ρ', hcard_res, fun u b val hval => ?_⟩
        obtain ⟨b₀, hb₀, heq⟩ := hcov₂ u b val (hsub _ _ hval)
        have hu_dom : cspVar E B u b ∈ assignDom ρ₁ := (mem_assignDom_iff ρ₁ _).mpr (by rw [hval]; simp)
        exact ⟨b₀, ppSpecEvalAt_restrict_union I A (emptyAssign _) ρ' vs _
          (fun v hv => List.mem_flatMap.mpr ⟨cspVar E B u b, hu_dom, by simpa [cspVarVert_cspVar] using hv⟩) hb₀, heq⟩
      forth := fun {ρ} var ⟨hcard, ρ', hρ', hleρ', hcov⟩ hcap => by
        let u := cspVarVert E B var; let b := cspVarVal E B var
        cases hnone : ρ var with
        | some val => exact ⟨val, by rw [assignSet_eq_self_of_some hnone]; exact ⟨hcard, ρ', hρ', hleρ', hcov⟩⟩
        | none =>
          let vs := ppSpecSupport I A (ppVertSpec I A (ppRep I A u))
          have hvslen : vs.length ≤ m := ppSpecSupport_length_le I A _
          have hcardρ' : assignCard ρ' ≤ m * k := le_trans hleρ' (Nat.mul_le_mul_left m (by omega))
          obtain ⟨ρ₁', hρ₁', hsub₁', hcard₁', hcov₁'⟩ :=
            kConsistency_cspCNF_assign_list H' vs hρ' (by omega)
          obtain ⟨b₀, hb₀⟩ := ppSpecEvalAt_of_verts I A (H'.locally_consistent hρ₁')
            (ppVertSpec I A (ppRep I A u)) hcov₁'
          refine ⟨decide (b₀ = b), ?_, ρ₁', hρ₁', ?_, ?_⟩
          · have := assignCard_assignSet_le ρ var (decide (b₀ = b)); omega
          · have h1 := assignCard_assignSet_of_none hnone (decide (b₀ = b))
            have h2 : m * (assignCard ρ + 1) = m * assignCard ρ + m := by ring
            rw [h1, h2]; omega
          · intro u₀ b₁ val₀ hval₀
            by_cases heq_v : cspVar E B u₀ b₁ = var
            · rw [heq_v] at hval₀; simp only [assignSet, ↓reduceIte] at hval₀
              injection hval₀ with hveq; subst hveq
              have hu0 : u₀ = u := by simpa [u] using congrArg (cspVarVert E B) heq_v
              have hb1 : b₁ = b := by simpa [b] using congrArg (cspVarVal E B) heq_v
              subst hu0; subst hb1; exact ⟨b₀, hb₀, rfl⟩
            · simp only [assignSet, heq_v, ↓reduceIte] at hval₀
              obtain ⟨c₀, hc₀, heqc⟩ := hcov u₀ b₁ val₀ hval₀
              exact ⟨c₀, ppSpecEvalAt_mono I A hsub₁' hc₀, heqc⟩ }

private theorem polyDeg_prod_le (R : Type) [CommRing R] {n B : Nat} {α : Type}
    (s : Finset α) (f : α → MvPolynomial (Fin n) R) (hf : ∀ i ∈ s, polyDeg (f i) ≤ B) :
    polyDeg (∏ i ∈ s, f i) ≤ B * s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyDeg]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have h1 := MvPolynomial.totalDegree_mul (f a) (∏ i ∈ s, f i)
      have h2 := hf a (Finset.mem_insert_self a s)
      have h3 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have h4 : B * (s.card + 1) = B + B * s.card := by ring
      dsimp only [polyDeg] at *; omega

private theorem polyDeg_prod_X_le (R : Type) [CommRing R] {n : Nat} {α : Type}
    (s : Finset α) (f : α → Fin n) :
    polyDeg (∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial (Fin n) R)) ≤ s.card := by
  simpa [Nat.one_mul] using polyDeg_prod_le R (B := 1) s (fun i => MvPolynomial.X (f i))
    (fun i _ => polyDeg_X_le (R := R) (f i))

private theorem nsDerives_tuple_partition (R : Type) [CommRing R] {σ' : RelSig}
    (A B' : RelStruct σ') {k : Nat} (t : Fin k → Fin A.dom) :
    NSDerivesAtDeg R (cspPolySys R A B') (max 1 k)
      ((∑ a' : Fin k → Fin B'.dom, ∏ i : Fin k, MvPolynomial.X (cspVar A B' (t i) (a' i))) - 1) := by
  have hps := Fintype.prod_sum (fun (i : Fin k) (b' : Fin B'.dom) =>
    (MvPolynomial.X (cspVar A B' (t i) b') : MvPolynomial (Fin (A.dom * B'.dom)) R))
  rw [← hps]
  have hgo : ∀ (s : Finset (Fin k)),
      NSDerivesAtDeg R (cspPolySys R A B') (max 1 s.card)
        ((∏ i ∈ s, ∑ b' : Fin B'.dom, MvPolynomial.X (cspVar A B' (t i) b')) - 1) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, sub_self]; exact nsDerives_zero _ _
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        let S_a : MvPolynomial (Fin (A.dom * B'.dom)) R :=
          ∑ b' : Fin B'.dom, MvPolynomial.X (cspVar A B' (t a) b')
        let P_s : MvPolynomial (Fin (A.dom * B'.dom)) R :=
          ∏ i ∈ s, ∑ b' : Fin B'.dom, MvPolynomial.X (cspVar A B' (t i) b')
        have hP_deg : polyDeg P_s ≤ s.card := by
          simpa [Nat.one_mul] using polyDeg_prod_le R (B := 1) s
            (fun i => ∑ b' : Fin B'.dom, (MvPolynomial.X (cspVar A B' (t i) b') : MvPolynomial _ R))
            (fun _ _ => le_trans (polyDeg_sum_le Finset.univ _) (Finset.sup_le fun _ _ => polyDeg_X_le _))
        have hdom_a : NSDerivesAtDeg R (cspPolySys R A B') 1 (S_a - 1) :=
          nsDerives_axiom_mem (domainPoly_mem_cspPolySys R A B' (t a)) (polyDeg_domainPoly_le R A B' (t a))
        have hmul := nsDerives_mul_poly P_s hdom_a
        have h1 : NSDerivesAtDeg R (cspPolySys R A B') (max 1 (s.card + 1)) (P_s * (S_a - 1)) :=
          nsDerives_mono (by omega) hmul
        have h2 : NSDerivesAtDeg R (cspPolySys R A B') (max 1 (s.card + 1)) (P_s - 1) :=
          nsDerives_mono (by omega) ih
        have hcomb := nsDerives_add h1 h2
        convert hcomb using 1; dsimp only [S_a, P_s]; ring
  simpa using hgo Finset.univ

private theorem nsDerives_tuple_mul_excl (R : Type) [CommRing R] {σ' : RelSig}
    (A B' : RelStruct σ') {k : Nat} (t : Fin k → Fin A.dom)
    {a' c' : Fin k → Fin B'.dom} (hne : a' ≠ c') :
    NSDerivesAtDeg R (cspPolySys R A B') (2 * k)
      ((∏ i : Fin k, MvPolynomial.X (cspVar A B' (t i) (a' i))) *
        (∏ i : Fin k, MvPolynomial.X (cspVar A B' (t i) (c' i)))) := by
  have hex : ∃ i₀ : Fin k, a' i₀ ≠ c' i₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  let rest : MvPolynomial (Fin (A.dom * B'.dom)) R :=
    (∏ i ∈ Finset.univ.erase i₀, MvPolynomial.X (cspVar A B' (t i) (a' i))) *
    (∏ i ∈ Finset.univ.erase i₀, MvPolynomial.X (cspVar A B' (t i) (c' i)))
  have hrest_deg : polyDeg rest ≤ 2 * (k - 1) := by
    have h1 := polyDeg_prod_X_le R (Finset.univ.erase i₀) (fun i => cspVar A B' (t i) (a' i))
    have h2 := polyDeg_prod_X_le R (Finset.univ.erase i₀) (fun i => cspVar A B' (t i) (c' i))
    have hc : (Finset.univ.erase i₀).card = k - 1 := by simp [Finset.card_erase_of_mem]
    have hm := MvPolynomial.totalDegree_mul
      (∏ i ∈ Finset.univ.erase i₀, (MvPolynomial.X (cspVar A B' (t i) (a' i)) : MvPolynomial _ R))
      (∏ i ∈ Finset.univ.erase i₀, MvPolynomial.X (cspVar A B' (t i) (c' i)))
    dsimp only [rest, polyDeg] at *; omega
  have hexcl := nsDerives_axiom_mem (exclPoly_mem_cspPolySys R A B' (t i₀) hi₀)
    (polyDeg_exclPoly_le R A B' (t i₀) (a' i₀) (c' i₀))
  have hkpos : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt)
  have hmul := nsDerives_mono (show polyDeg rest + 2 ≤ 2 * k by omega) (nsDerives_mul_poly rest hexcl)
  convert hmul using 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  dsimp only [rest, exclPoly]; ring

private theorem nsDerives_tuple_bool (R : Type) [CommRing R] {σ' : RelSig}
    (A B' : RelStruct σ') {k : Nat} (t : Fin k → Fin A.dom) (a' : Fin k → Fin B'.dom) :
    NSDerivesAtDeg R (cspPolySys R A B') (2 * k + 1)
      ((∏ i : Fin k, MvPolynomial.X (cspVar A B' (t i) (a' i))) ^ 2 -
        ∏ i : Fin k, MvPolynomial.X (cspVar A B' (t i) (a' i))) := by
  have hgo : ∀ (s : Finset (Fin k)),
      NSDerivesAtDeg R (cspPolySys R A B') (2 * s.card + 1)
        ((∏ i ∈ s, MvPolynomial.X (cspVar A B' (t i) (a' i))) ^ 2 -
          ∏ i ∈ s, MvPolynomial.X (cspVar A B' (t i) (a' i))) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, one_pow, sub_self]; exact nsDerives_zero _ _
    | insert x xs hx ih =>
        rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
        let Xx : MvPolynomial (Fin (A.dom * B'.dom)) R := MvPolynomial.X (cspVar A B' (t x) (a' x))
        let Pxs : MvPolynomial (Fin (A.dom * B'.dom)) R :=
          ∏ i ∈ xs, MvPolynomial.X (cspVar A B' (t i) (a' i))
        have hP : polyDeg Pxs ≤ xs.card := polyDeg_prod_X_le R xs _
        have hP2 : polyDeg (Pxs ^ 2) ≤ 2 * xs.card := by
          rw [sq]; have := MvPolynomial.totalDegree_mul Pxs Pxs; dsimp only [polyDeg] at *; omega
        have h1 := nsDerives_mono (show polyDeg (Pxs ^ 2) + 2 ≤ 2 * (xs.card + 1) + 1 by omega)
          (nsDerives_mul_poly (Pxs ^ 2) (nsDerives_bool (cspPolySys R A B') (cspVar A B' (t x) (a' x)) (le_refl 2)))
        have h2 := nsDerives_mono
          (show polyDeg Xx + (2 * xs.card + 1) ≤ 2 * (xs.card + 1) + 1 by
            have := polyDeg_X_le (R := R) (cspVar A B' (t x) (a' x))
            dsimp only [Xx]; omega)
          (nsDerives_mul_poly Xx ih)
        have hcomb := nsDerives_add h1 h2
        convert hcomb using 1; dsimp only [Xx, Pxs]; ring
  simpa using hgo Finset.univ

private theorem nsDerives_prod_sub_prod (R : Type) [CommRing R] {n B D : Nat}
    {ax : List (MvPolynomial (Fin n) R)} {α : Type} [DecidableEq α]
    (s : Finset α) (f g : α → MvPolynomial (Fin n) R)
    (hf : ∀ x ∈ s, polyDeg (f x) ≤ B) (hg : ∀ x ∈ s, polyDeg (g x) ≤ B)
    (hdiff : ∀ x ∈ s, NSDerivesAtDeg R ax D (f x - g x)) :
    NSDerivesAtDeg R ax (B * s.card + D) ((∏ x ∈ s, f x) - (∏ x ∈ s, g x)) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, sub_self]; exact nsDerives_zero _ _
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hPf : polyDeg (∏ x ∈ s, f x) ≤ B * s.card :=
        polyDeg_prod_le R s f fun x hx => hf x (Finset.mem_insert_of_mem hx)
      have hBstep : B * (s.card + 1) = B + B * s.card := by ring
      have h1 := nsDerives_mono (show polyDeg (∏ x ∈ s, f x) + D ≤ B * (s.card + 1) + D by omega)
        (nsDerives_mul_poly (∏ x ∈ s, f x) (hdiff a (Finset.mem_insert_self a s)))
      have h2 := nsDerives_mono
        (show polyDeg (g a) + (B * s.card + D) ≤ B * (s.card + 1) + D by
          have := hg a (Finset.mem_insert_self a s); omega)
        (nsDerives_mul_poly (g a) (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
          (fun x hx => hg x (Finset.mem_insert_of_mem hx))
          (fun x hx => hdiff x (Finset.mem_insert_of_mem hx))))
      have hcomb := nsDerives_add h1 h2
      convert hcomb using 1; ring

private noncomputable def ppTheta0 (R : Type) [CommRing R] {σ σ' : RelSig}
    {B : RelStruct σ} {B' : RelStruct σ'} (I : PPInterpWitness B B') (A : RelStruct σ')
    (w : Fin (ppExpandDom I A)) (b : Fin B.dom) : MvPolynomial (Fin (A.dom * B'.dom)) R :=
  match ppVertSpec I A w with
  | PPVertSpec.single v val =>
      ∑ b' : Fin B'.dom, if val b' = b then MvPolynomial.X (cspVar A B' v b') else 0
  | PPVertSpec.relC cIdx val =>
      ∑ a' : Fin (σ'.arity ((allConstraints A).get cIdx).1) → Fin B'.dom,
        if ha' : B'.rel ((allConstraints A).get cIdx).1 a' = true then
          if val a' ha' = b then
            ∏ i, MvPolynomial.X (cspVar A B' (((allConstraints A).get cIdx).2 i) (a' i))
          else 0
        else 0
  | PPVertSpec.const b₀ => if b₀ = b then 1 else 0

private theorem polyDeg_ppTheta0_le (R : Type) [CommRing R] {σ σ' : RelSig}
    {B : RelStruct σ} {B' : RelStruct σ'} (I : PPInterpWitness B B') (A : RelStruct σ')
    (w : Fin (ppExpandDom I A)) (b : Fin B.dom) :
    polyDeg (ppTheta0 R I A w b) ≤ max 1 σ'.maxArity := by
  dsimp only [ppTheta0]
  cases ppVertSpec I A w with
  | single v val =>
      refine le_trans (polyDeg_sum_le Finset.univ _) (Finset.sup_le fun b' _ => ?_)
      split_ifs; · exact le_trans (polyDeg_X_le _) (Nat.le_max_left _ _)
      · simp [polyDeg]
  | relC cIdx val =>
      refine le_trans (polyDeg_sum_le Finset.univ _) (Finset.sup_le fun a' _ => ?_)
      split_ifs
      · exact le_trans (polyDeg_prod_X_le R Finset.univ _)
          (by simpa using le_trans (σ'.arity_le_maxArity _) (Nat.le_max_right 1 _))
      · simp [polyDeg]
      · simp [polyDeg]
  | const b₀ => dsimp only; split_ifs <;> simp [polyDeg]

private theorem nsDerives_prod_sum_ite_of_pair_excl (R : Type) [CommRing R]
    {n k B_g D_mul : Nat} {ax : List (MvPolynomial (Fin n) R)} {β : Type}
    [Fintype β] [DecidableEq β] (hk : 0 < k)
    (P : Fin k → β → Prop) [∀ i, DecidablePred (P i)] (g : β → MvPolynomial (Fin n) R)
    (hBg : ∀ x, polyDeg (g x) ≤ B_g)
    (hexcl : ∀ x₁ x₂, x₁ ≠ x₂ → NSDerivesAtDeg R ax D_mul (g x₁ * g x₂))
    (hno_all : ∀ x : β, ¬ ∀ i : Fin k, P i x) :
    NSDerivesAtDeg R ax (B_g * (k - 2) + D_mul)
      (∏ i : Fin k, ∑ x : β, if P i x then g x else 0) := by
  rw [Fintype.prod_sum]
  refine nsDerives_sum Finset.univ _ fun xs _ => ?_
  by_cases hall : ∀ i : Fin k, P i (xs i)
  · have hdiff : ∃ i₁ i₂ : Fin k, xs i₁ ≠ xs i₂ := by
      by_contra hnone; push Not at hnone
      exact hno_all (xs ⟨0, hk⟩) fun i => by rw [← hnone i ⟨0, hk⟩]; exact hall i
    obtain ⟨i₁, i₂, hne⟩ := hdiff
    have hne_i : i₁ ≠ i₂ := fun heq => hne (by rw [heq])
    let restP : MvPolynomial (Fin n) R :=
      ∏ i ∈ (Finset.univ.erase i₁).erase i₂, if P i (xs i) then g (xs i) else 0
    have hrest_deg : polyDeg restP ≤ B_g * (k - 2) := by
      have hcard : ((Finset.univ.erase i₁).erase i₂).card = k - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_i.symm, Finset.mem_univ i₂⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_fin]; omega
      rw [← hcard]
      exact polyDeg_prod_le R _ _ fun i _ => by
        split_ifs
        · exact hBg _
        · simp [polyDeg]
    refine nsDerives_mono (show polyDeg restP + D_mul ≤ B_g * (k - 2) + D_mul by omega) ?_
    convert nsDerives_mul_poly restP (hexcl (xs i₁) (xs i₂) hne) using 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) _
        (Finset.mem_erase.mpr ⟨hne_i.symm, Finset.mem_univ i₂⟩)]
    simp only [hall i₁, hall i₂, ↓reduceIte]; dsimp only [restP]; ring
  · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])]; exact nsDerives_zero _ _

private theorem ppTheta_ns_valid (R : Type) [CommRing R] {σ σ' : RelSig}
    {B : RelStruct σ} {B' : RelStruct σ'} (I : PPInterpWitness B B') (A : RelStruct σ') :
    let E := ppInterpExpand I A
    let m := max 1 σ'.maxArity
    let D_ax := (σ.maxArity + 3) * m + 2
    let θ : Fin (E.dom * B.dom) → MvPolynomial (Fin (A.dom * B'.dom)) R := fun u =>
      ppTheta0 R I A (ppRep I A (cspVarVert E B u)) (cspVarVal E B u)
    (∀ u, polyDeg (θ u) ≤ m) ∧
    (∀ p ∈ cspPolySys R E B, NSDerivesAtDeg R (cspPolySys R A B') D_ax (MvPolynomial.bind₁ θ p)) ∧
    (∀ u, NSDerivesAtDeg R (cspPolySys R A B') D_ax (θ u ^ 2 - θ u)) := by
  intro E m D_ax θ
  have hm1 : 1 ≤ m := Nat.le_max_left _ _
  let D_eq := 2 * m + 1
  have h3m : 3 * m ≤ (σ.maxArity + 3) * m := Nat.mul_le_mul_right m (by omega)
  have hrel_lift : ∀ (cIdx : Fin (allConstraints A).length)
      (k : Fin (σ'.arity ((allConstraints A).get cIdx).1 * I.dim +
        (I.relFormula ((allConstraints A).get cIdx).1).numExist)) (b : Fin B.dom),
      NSDerivesAtDeg R (cspPolySys R A B') D_eq
        (ppTheta0 R I A (instRelArg I A cIdx k) b -
          ∑ a' : Fin (σ'.arity ((allConstraints A).get cIdx).1) → Fin B'.dom,
            if ha' : B'.rel ((allConstraints A).get cIdx).1 a' = true then
              if ppJoin (flattenBlock fun i => I.sec (a' i))
                  (ppRelWit I ((allConstraints A).get cIdx).1 a' ha') k = b then
                ∏ i, MvPolynomial.X (cspVar A B' (((allConstraints A).get cIdx).2 i) (a' i))
              else 0 else 0) := by
    intro cIdx k b
    let r' := ((allConstraints A).get cIdx).1; let t := ((allConstraints A).get cIdx).2
    have hAt : A.rel r' t = true := (mem_allConstraints_iff A _).mp (List.get_mem _ _)
    have har : σ'.arity r' ≤ m := le_trans (σ'.arity_le_maxArity r') (Nat.le_max_right 1 _)
    dsimp only [instRelArg, ppJoin, flattenBlock]
    by_cases hk : k.val < σ'.arity ((allConstraints A).get cIdx).1 * I.dim
    · simp only [hk, I.dim_pos, ↓reduceDIte]
      let i₀ : Fin (σ'.arity r') :=
        ⟨k.val / I.dim, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hk (Nat.mul_comm _ _))⟩
      let j₀ : Fin I.dim := ⟨k.val % I.dim, Nat.mod_lt k.val I.dim_pos⟩
      have hth : ppTheta0 R I A (ppBaseVert I A (t i₀) j₀) b =
          ∑ b' : Fin B'.dom, if I.sec b' j₀ = b then MvPolynomial.X (cspVar A B' (t i₀) b') else 0 := by
        dsimp only [ppTheta0]; rw [ppVertSpec_base]
      have hpart' : NSDerivesAtDeg R (cspPolySys R A B') D_eq
          (ppTheta0 R I A (ppBaseVert I A (t i₀) j₀) b *
            (1 - ∑ a' : Fin (σ'.arity r') → Fin B'.dom, ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)))) := by
        have hpart := nsDerives_mul_poly (ppTheta0 R I A (ppBaseVert I A (t i₀) j₀) b)
          (nsDerives_neg (nsDerives_tuple_partition R A B' t))
        have := polyDeg_ppTheta0_le R I A (ppBaseVert I A (t i₀) j₀) b
        exact nsDerives_mono
          (show polyDeg (ppTheta0 R I A (ppBaseVert I A (t i₀) j₀) b) + max 1 (σ'.arity r') ≤ D_eq by
            dsimp only [D_eq]; omega)
          (by convert hpart using 1; ring)
      have hprod_eq : NSDerivesAtDeg R (cspPolySys R A B') D_eq
          (ppTheta0 R I A (ppBaseVert I A (t i₀) j₀) b *
              (∑ a' : Fin (σ'.arity r') → Fin B'.dom, ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i))) -
            ∑ a' : Fin (σ'.arity r') → Fin B'.dom, if ha' : B'.rel r' a' = true then
                if I.sec (a' i₀) j₀ = b then ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) else 0 else 0) := by
        rw [hth, Finset.sum_mul]
        have hrew : (∑ b' : Fin B'.dom,
              (if I.sec b' j₀ = b then (MvPolynomial.X (cspVar A B' (t i₀) b') : MvPolynomial _ R) else 0) *
                ∑ a' : Fin (σ'.arity r') → Fin B'.dom, ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i))) -
            (∑ a' : Fin (σ'.arity r') → Fin B'.dom, if ha' : B'.rel r' a' = true then
                if I.sec (a' i₀) j₀ = b then ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) else 0 else 0) =
            ∑ a' : Fin (σ'.arity r') → Fin B'.dom,
              ((∑ b' : Fin B'.dom,
                (if I.sec b' j₀ = b then MvPolynomial.X (cspVar A B' (t i₀) b') else 0) *
                  ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i))) -
                (if ha' : B'.rel r' a' = true then
                  if I.sec (a' i₀) j₀ = b then ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) else 0 else 0)) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_sub_distrib]
        rw [hrew]; refine nsDerives_sum Finset.univ _ fun a' _ => ?_
        let restP : MvPolynomial (Fin (A.dom * B'.dom)) R :=
          ∏ i ∈ Finset.univ.erase i₀, MvPolynomial.X (cspVar A B' (t i) (a' i))
        have hrest_deg : polyDeg restP ≤ σ'.arity r' :=
          le_trans (polyDeg_prod_X_le R _ _) (by simp [Finset.card_erase_of_mem])
        have hsplit : ∑ b' : Fin B'.dom,
            (if I.sec b' j₀ = b then (MvPolynomial.X (cspVar A B' (t i₀) b') : MvPolynomial _ R) else 0) *
              ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) =
            (if I.sec (a' i₀) j₀ = b then restP * (MvPolynomial.X (cspVar A B' (t i₀) (a' i₀)) ^ 2 -
                MvPolynomial.X (cspVar A B' (t i₀) (a' i₀))) +
              ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) else 0) +
            ∑ b' ∈ Finset.univ.erase (a' i₀),
              if I.sec b' j₀ = b then restP * exclPoly R A B' (t i₀) b' (a' i₀) else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a' i₀))]; congr 1
          · split_ifs
            · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]; dsimp only [restP]; ring
            · rfl
          · refine Finset.sum_congr rfl fun b' _ => ?_
            split_ifs
            · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]; dsimp only [restP, exclPoly]; ring
            · simp
        rw [hsplit]
        have hexcl_sum : NSDerivesAtDeg R (cspPolySys R A B') D_eq
            (∑ b' ∈ Finset.univ.erase (a' i₀),
              if I.sec b' j₀ = b then restP * exclPoly R A B' (t i₀) b' (a' i₀) else 0) :=
          nsDerives_sum _ _ fun b' hb' => by
            split_ifs
            · exact nsDerives_mono (show polyDeg restP + 2 ≤ D_eq by dsimp only [D_eq]; omega)
                (nsDerives_mul_poly restP (nsDerives_axiom_mem
                  (exclPoly_mem_cspPolySys R A B' (t i₀) (Finset.mem_erase.mp hb').1)
                  (polyDeg_exclPoly_le _ _ _ _ _ _)))
            · exact nsDerives_zero _ _
        have hbool_t : NSDerivesAtDeg R (cspPolySys R A B') D_eq
            (if I.sec (a' i₀) j₀ = b then restP * (MvPolynomial.X (cspVar A B' (t i₀) (a' i₀)) ^ 2 -
              MvPolynomial.X (cspVar A B' (t i₀) (a' i₀))) else 0) := by
          split_ifs
          · exact nsDerives_mono (show polyDeg restP + 2 ≤ D_eq by dsimp only [D_eq]; omega)
              (nsDerives_mul_poly restP (nsDerives_bool _ _ (le_refl 2)))
          · exact nsDerives_zero _ _
        by_cases hrel : B'.rel r' a' = true
        · simp only [hrel, ↓reduceDIte]; convert nsDerives_add hbool_t hexcl_sum using 1; split_ifs <;> ring
        · have hfa : B'.rel r' a' = false := by cases h : B'.rel r' a' <;> simp [h] at hrel ⊢
          have hd0 : (if ha' : B'.rel r' a' = true then if I.sec (a' i₀) j₀ = b then
              (∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) : MvPolynomial _ R) else 0 else 0) = 0 := by
            split_ifs; rfl
          rw [hd0, sub_zero]
          have hrf : NSDerivesAtDeg R (cspPolySys R A B') D_eq
              (if I.sec (a' i₀) j₀ = b then ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) else 0) := by
            split_ifs
            · exact nsDerives_axiom_mem (relForbidPoly_mem_cspPolySys R A B' r' t a' hAt hfa)
                (le_trans (polyDeg_relForbidPoly_le R A B' r' t a') (by dsimp only [D_eq]; omega))
            · exact nsDerives_zero _ _
          convert nsDerives_add (nsDerives_add hbool_t hrf) hexcl_sum using 1; split_ifs <;> ring
      convert nsDerives_add hpart' hprod_eq using 1; ring
    · simp only [hk, ↓reduceDIte]
      have hk_sub : k.val - σ'.arity ((allConstraints A).get cIdx).1 * I.dim <
          (I.relFormula ((allConstraints A).get cIdx).1).numExist := by have := k.isLt; omega
      have hth : ppTheta0 R I A (ppRelExistVert I A cIdx ⟨_, hk_sub⟩) b =
          ∑ a' : Fin (σ'.arity r') → Fin B'.dom, if ha' : B'.rel r' a' = true then
              if ppRelWit I r' a' ha' ⟨_, hk_sub⟩ = b then
                ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) else 0 else 0 := by
        dsimp only [ppTheta0]; rw [ppVertSpec_relExist]
      rw [hth, sub_self]; exact nsDerives_zero _ _
  have hppEqv_ns : ∀ {u w : Fin (ppExpandDom I A)} (b : Fin B.dom),
      ppEqv I A u w → NSDerivesAtDeg R (cspPolySys R A B') D_eq (ppTheta0 R I A u b - ppTheta0 R I A w b) := by
    have hedge : ∀ {u w : Fin (ppExpandDom I A)} (b : Fin B.dom),
        ppEqEdge I A u w → NSDerivesAtDeg R (cspPolySys R A B') D_eq (ppTheta0 R I A u b - ppTheta0 R I A w b) := by
      intro u w b he
      rcases he with ⟨v, a₁, a₂, ha, rfl, rfl⟩ | ⟨cIdx, a₁, a₂, ha, rfl, rfl⟩
      · have h1 : ∀ k, ppTheta0 R I A (instDomArg I A v k) b = ∑ b' : Fin B'.dom,
            if ppJoin (I.sec b') (ppDomWit I b') k = b then MvPolynomial.X (cspVar A B' v b') else 0 := fun k => by
          dsimp only [instDomArg, ppJoin, ppTheta0]; split_ifs <;> [rw [ppVertSpec_base]; rw [ppVertSpec_domExist]]
        rw [h1 a₁, h1 a₂, Finset.sum_congr rfl fun b' _ => by
          rw [of_decide_eq_true (ppDomWit_spec I b' (PPAtom.eq a₁ a₂) ha)], sub_self]
        exact nsDerives_zero _ _
      · have hsame : (∑ a' : Fin (σ'.arity ((allConstraints A).get cIdx).1) → Fin B'.dom,
            if ha' : B'.rel ((allConstraints A).get cIdx).1 a' = true then
              if ppJoin (flattenBlock fun i => I.sec (a' i)) (ppRelWit I _ a' ha') a₁ = b then
                (∏ i, MvPolynomial.X (cspVar A B' (((allConstraints A).get cIdx).2 i) (a' i)) :
                  MvPolynomial _ R) else 0 else 0) =
          (∑ a' : Fin (σ'.arity ((allConstraints A).get cIdx).1) → Fin B'.dom,
            if ha' : B'.rel ((allConstraints A).get cIdx).1 a' = true then
              if ppJoin (flattenBlock fun i => I.sec (a' i)) (ppRelWit I _ a' ha') a₂ = b then
                ∏ i, MvPolynomial.X (cspVar A B' (((allConstraints A).get cIdx).2 i) (a' i)) else 0 else 0) :=
          Finset.sum_congr rfl fun a' _ => by
            by_cases ha' : B'.rel ((allConstraints A).get cIdx).1 a' = true
            · simp only [ha', ↓reduceDIte]; rw [of_decide_eq_true (ppRelWit_spec I _ a' ha' (PPAtom.eq a₁ a₂) ha)]
            · split_ifs; rfl
        have hcomb := nsDerives_add (hrel_lift cIdx a₁ b) (nsDerives_neg (hrel_lift cIdx a₂ b))
        rw [hsame] at hcomb; convert hcomb using 1; ring
    intro u w b heqv; induction heqv with
    | refl => rw [sub_self]; exact nsDerives_zero _ _
    | tail _ hstep ih =>
        have hs : NSDerivesAtDeg R (cspPolySys R A B') D_eq (ppTheta0 R I A _ b - ppTheta0 R I A _ b) :=
          hstep.elim (hedge b) fun h' => by convert nsDerives_neg (hedge b h') using 1; ring
        convert nsDerives_add ih hs using 1; ring
  refine ⟨fun u => polyDeg_ppTheta0_le R I A _ _, ?_, fun u => ?_⟩
  · intro p hp; dsimp only [cspPolySys] at hp
    rcases List.mem_append.mp hp with h12 | hrel_p
    · rcases List.mem_append.mp h12 with hdom_p | hexcl_p
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hdom_p
        dsimp only [domainPoly]; rw [map_sub, map_sum, map_one]
        simp only [MvPolynomial.bind₁_X_right, θ, cspVarVert_cspVar, cspVarVal_cspVar]
        refine nsDerives_mono (show m ≤ D_ax by dsimp only [D_ax]; omega) ?_
        dsimp only [ppTheta0]; cases ppVertSpec I A (ppRep I A u) with
        | single v val =>
            rw [Finset.sum_comm]
            have h1 : (∑ b' : Fin B'.dom, ∑ b : Fin B.dom,
                if val b' = b then (MvPolynomial.X (cspVar A B' v b') : MvPolynomial _ R) else 0) - 1 =
                domainPoly R A B' v := by
              dsimp only [domainPoly]; congr 1; refine Finset.sum_congr rfl fun b' _ => ?_
              rw [Finset.sum_eq_single (val b') (fun _ _ hne => by simp [Ne.symm hne])
                (fun h => absurd (Finset.mem_univ _) h)]; simp
            rw [h1]
            exact nsDerives_axiom_mem (domainPoly_mem_cspPolySys R A B' v)
              (le_trans (polyDeg_domainPoly_le R A B' v) hm1)
        | relC cIdx val =>
            let r' := ((allConstraints A).get cIdx).1; let t := ((allConstraints A).get cIdx).2
            have hAt : A.rel r' t = true := (mem_allConstraints_iff A _).mp (List.get_mem _ _)
            have har : σ'.arity r' ≤ m := le_trans (σ'.arity_le_maxArity r') (Nat.le_max_right 1 _)
            rw [Finset.sum_comm]
            have h1 : (∑ a' : Fin (σ'.arity r') → Fin B'.dom, ∑ b : Fin B.dom,
                if ha' : B'.rel r' a' = true then if val a' ha' = b then
                    (∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) : MvPolynomial _ R) else 0 else 0) - 1 =
                ((∑ a' : Fin (σ'.arity r') → Fin B'.dom, ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i))) - 1) -
                ∑ a' : Fin (σ'.arity r') → Fin B'.dom,
                  if B'.rel r' a' = false then relForbidPoly R A B' r' t a' else 0 := by
              have hsum : ∀ a', (∑ b : Fin B.dom, if ha' : B'.rel r' a' = true then if val a' ha' = b then
                    (∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) : MvPolynomial _ R) else 0 else 0) =
                  (∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i))) -
                  (if B'.rel r' a' = false then relForbidPoly R A B' r' t a' else 0) := fun a' => by
                by_cases ha' : B'.rel r' a' = true
                · simp only [ha', Bool.true_eq_false, ↓reduceDIte, ↓reduceIte, sub_zero]
                  rw [Finset.sum_eq_single (val a' ha') (fun _ _ hne => by simp [Ne.symm hne])
                    (fun h => absurd (Finset.mem_univ _) h)]; simp
                · have hfa : B'.rel r' a' = false := by cases h : B'.rel r' a' <;> simp [h] at ha' ⊢
                  rw [Finset.sum_eq_zero fun _ _ => by split_ifs; rfl]
                  simp only [hfa, ↓reduceIte, relForbidPoly]; ring
              rw [Finset.sum_congr rfl fun a' _ => hsum a', Finset.sum_sub_distrib]; ring
            rw [h1]
            refine nsDerives_sub (nsDerives_mono (show max 1 (σ'.arity r') ≤ m by omega)
                (nsDerives_tuple_partition R A B' t)) (nsDerives_sum Finset.univ _ fun a' _ => ?_)
            split_ifs with hfa
            · exact nsDerives_axiom_mem (relForbidPoly_mem_cspPolySys R A B' r' t a' hAt hfa)
                (le_trans (polyDeg_relForbidPoly_le R A B' r' t a') har)
            · exact nsDerives_zero _ _
        | const b₀ =>
            dsimp only
            rw [Finset.sum_eq_single b₀ (fun _ _ hne => by simp [Ne.symm hne])
              (fun h => absurd (Finset.mem_univ _) h)]
            simp only [↓reduceIte, sub_self]; exact nsDerives_zero _ _
      · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hexcl_p
        obtain ⟨b₁, _, hb₁⟩ := List.mem_flatMap.mp hu
        obtain ⟨b₂, _, hb₂⟩ := List.mem_filterMap.mp hb₁
        split_ifs at hb₂ with hne; injection hb₂ with hpeq; subst hpeq
        dsimp only [exclPoly]; rw [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right]
        simp only [θ, cspVarVert_cspVar, cspVarVal_cspVar]
        refine nsDerives_mono (show max 2 (2 * m) ≤ D_ax by dsimp only [D_ax]; omega) ?_
        dsimp only [ppTheta0]; cases ppVertSpec I A (ppRep I A u) with
        | single v val =>
            dsimp only; rw [Finset.sum_mul]; refine nsDerives_sum Finset.univ _ fun a₁ _ => ?_
            rw [Finset.mul_sum]; refine nsDerives_sum Finset.univ _ fun a₂ _ => ?_
            by_cases h1 : val a₁ = b₁ <;> by_cases h2 : val a₂ = b₂
            · simp only [h1, h2, ↓reduceIte]
              exact nsDerives_axiom_mem (exclPoly_mem_cspPolySys R A B' v
                  fun heq => hne (h1.symm.trans (by rw [heq]; exact h2)))
                (le_trans (polyDeg_exclPoly_le _ _ _ _ _ _) (Nat.le_max_left _ _))
            all_goals simp [h1, h2]; exact nsDerives_zero _ _
        | relC cIdx val =>
            dsimp only
            let r' := ((allConstraints A).get cIdx).1; let t := ((allConstraints A).get cIdx).2
            have har : σ'.arity r' ≤ m := le_trans (σ'.arity_le_maxArity r') (Nat.le_max_right 1 _)
            rw [Finset.sum_mul]; refine nsDerives_sum Finset.univ _ fun a₁ _ => ?_
            rw [Finset.mul_sum]; refine nsDerives_sum Finset.univ _ fun a₂ _ => ?_
            split_ifs with h1 hv1 h2 hv2
            all_goals first
              | (rw [mul_zero]; exact nsDerives_zero _ _)
              | (rw [zero_mul]; exact nsDerives_zero _ _)
              | (have hnea : a₁ ≠ a₂ := fun heq => by subst heq; exact hne (hv1.symm.trans hv2)
                 exact nsDerives_mono (show 2 * σ'.arity r' ≤ max 2 (2 * m) by omega)
                   (nsDerives_tuple_mul_excl R A B' t hnea))
        | const b₀ =>
            dsimp only; by_cases h1 : b₀ = b₁
            · subst h1; simp only [↓reduceIte, hne, mul_zero]; exact nsDerives_zero _ _
            · simp only [h1, ↓reduceIte, zero_mul]; exact nsDerives_zero _ _
    · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hrel_p
      obtain ⟨tup, htup, hbtup⟩ := List.mem_flatMap.mp hr
      obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp hbtup
      have hEt : E.rel r tup = true := (List.mem_filter.mp htup).2
      have hBa : B.rel r a = false := by
        have h0 := (List.mem_filter.mp ha_m).2; cases h2 : B.rel r a <;> simp [h2] at h0 ⊢
      have har_r : σ.arity r ≤ σ.maxArity := σ.arity_le_maxArity r
      dsimp only [relForbidPoly]; rw [map_prod]
      simp only [MvPolynomial.bind₁_X_right, θ, cspVarVert_cspVar, cspVarVal_cspVar]
      simp only [E, ppInterpExpand, decide_eq_true_eq] at hEt
      have htel_deg : m * (Finset.univ : Finset (Fin (σ.arity r))).card + D_eq ≤ D_ax := by
        rw [Finset.card_fin]; have := Nat.mul_le_mul_right m har_r
        have : (σ.maxArity + 3) * m = σ.maxArity * m + 3 * m := by ring
        have : m * σ.arity r = σ.arity r * m := by ring
        dsimp only [D_eq, D_ax]; omega
      rcases hEt with ⟨v, args, hatom, rfl⟩ | ⟨cIdx, args, hatom, rfl⟩
      · have htel := nsDerives_prod_sub_prod R (Finset.univ : Finset (Fin (σ.arity r)))
          (fun i => ppTheta0 R I A (ppRep I A (ppRep I A (instDomArg I A v (args i)))) (a i))
          (fun i => ppTheta0 R I A (instDomArg I A v (args i)) (a i))
          (fun i _ => polyDeg_ppTheta0_le R I A _ _) (fun i _ => polyDeg_ppTheta0_le R I A _ _)
          (fun i _ => by rw [ppRep_idemp]; exact hppEqv_ns (a i) (ppEqv_symm I A (ppEqv_ppRep I A _)))
        have hbase : NSDerivesAtDeg R (cspPolySys R A B') D_ax
            (∏ i : Fin (σ.arity r), ppTheta0 R I A (instDomArg I A v (args i)) (a i)) := by
          have harg_eq : ∀ i, ppTheta0 R I A (instDomArg I A v (args i)) (a i) = ∑ b' : Fin B'.dom,
              if ppJoin (I.sec b') (ppDomWit I b') (args i) = a i then
                MvPolynomial.X (cspVar A B' v b') else 0 := fun i => by
            dsimp only [instDomArg, ppJoin, ppTheta0]; split_ifs <;> [rw [ppVertSpec_base]; rw [ppVertSpec_domExist]]
          simp_rw [harg_eq]; by_cases h0 : 0 < σ.arity r
          · refine nsDerives_mono (show 1 * (σ.arity r - 2) + 2 ≤ D_ax by
                have : σ.arity r ≤ σ.maxArity * m := le_trans har_r (by
                  calc σ.maxArity = σ.maxArity * 1 := (Nat.mul_one _).symm
                    _ ≤ σ.maxArity * m := Nat.mul_le_mul_left _ hm1)
                have : (σ.maxArity + 3) * m = σ.maxArity * m + 3 * m := by ring
                dsimp only [D_ax]; omega)
              (nsDerives_prod_sum_ite_of_pair_excl R h0
                (fun i b' => ppJoin (I.sec b') (ppDomWit I b') (args i) = a i)
                (fun b' => MvPolynomial.X (cspVar A B' v b')) (fun _ => polyDeg_X_le _)
                (fun _ _ hne => nsDerives_axiom_mem (exclPoly_mem_cspPolySys R A B' v hne)
                  (polyDeg_exclPoly_le _ _ _ _ _ _))
                (fun b₀ hall => by
                  have hBr := ppDomWit_spec I b₀ (PPAtom.rel r args) hatom
                  dsimp only [PPAtom.eval] at hBr; rw [funext hall, hBa] at hBr; cases hBr))
          · exfalso; have hBr := ppDomWit_spec I ⟨0, B'.dom_pos⟩ (PPAtom.rel r args) hatom
            dsimp only [PPAtom.eval] at hBr
            rw [show (fun i => ppJoin (I.sec ⟨0, B'.dom_pos⟩) (ppDomWit I ⟨0, B'.dom_pos⟩) (args i)) = a from
              funext fun i => absurd i.isLt (by omega), hBa] at hBr; cases hBr
        convert nsDerives_add (nsDerives_mono htel_deg htel) hbase using 1; ring
      · let r' := ((allConstraints A).get cIdx).1; let t := ((allConstraints A).get cIdx).2
        have hAt : A.rel r' t = true := (mem_allConstraints_iff A _).mp (List.get_mem _ _)
        have har : σ'.arity r' ≤ m := le_trans (σ'.arity_le_maxArity r') (Nat.le_max_right 1 _)
        let P_rel : Fin (σ.arity r) → (Fin (σ'.arity r') → Fin B'.dom) → Prop := fun i a' =>
          ∃ ha' : B'.rel r' a' = true, ppJoin (flattenBlock fun j => I.sec (a' j)) (ppRelWit I r' a' ha') (args i) = a i
        let lifted : Fin (σ.arity r) → MvPolynomial (Fin (A.dom * B'.dom)) R := fun i =>
          ∑ a' : Fin (σ'.arity r') → Fin B'.dom,
            if P_rel i a' then ∏ j, MvPolynomial.X (cspVar A B' (t j) (a' j)) else 0
        have hlifted_eq : ∀ i, lifted i = ∑ a' : Fin (σ'.arity r') → Fin B'.dom,
            if ha' : B'.rel r' a' = true then
              if ppJoin (flattenBlock fun j => I.sec (a' j)) (ppRelWit I r' a' ha') (args i) = a i then
                ∏ j, MvPolynomial.X (cspVar A B' (t j) (a' j)) else 0 else 0 := fun i =>
          Finset.sum_congr rfl fun a' _ => by
          by_cases ha' : B'.rel r' a' = true
          · by_cases hv : ppJoin (flattenBlock fun j => I.sec (a' j)) (ppRelWit I r' a' ha') (args i) = a i
            · have hp : P_rel i a' := ⟨ha', hv⟩; simp only [ha', hv, hp, ↓reduceDIte, ↓reduceIte]
            · have hp : ¬ P_rel i a' := fun ⟨_, h⟩ => hv h; simp only [ha', hv, hp, ↓reduceDIte, ↓reduceIte]
          · have hp : ¬ P_rel i a' := fun ⟨h, _⟩ => ha' h; split_ifs; rfl
        have hlifted_deg : ∀ i, polyDeg (lifted i) ≤ m := fun i =>
          le_trans (polyDeg_sum_le Finset.univ _) (Finset.sup_le fun a' _ => by
            split_ifs; · exact le_trans (polyDeg_prod_X_le R Finset.univ _) (by rw [Finset.card_fin]; exact har)
            · simp [polyDeg])
        have htel := nsDerives_prod_sub_prod R (Finset.univ : Finset (Fin (σ.arity r)))
          (fun i => ppTheta0 R I A (ppRep I A (ppRep I A (instRelArg I A cIdx (args i)))) (a i))
          lifted (fun i _ => polyDeg_ppTheta0_le R I A _ _) (fun i _ => hlifted_deg i)
          (fun i _ => by
            rw [ppRep_idemp, hlifted_eq i]
            convert nsDerives_add (hppEqv_ns (a i) (ppEqv_symm I A (ppEqv_ppRep I A (instRelArg I A cIdx (args i)))))
              (hrel_lift cIdx (args i) (a i)) using 1; ring)
        have hbase : NSDerivesAtDeg R (cspPolySys R A B') D_ax (∏ i : Fin (σ.arity r), lifted i) := by
          by_cases h0 : 0 < σ.arity r
          · refine nsDerives_mono (show m * (σ.arity r - 2) + 2 * σ'.arity r' ≤ D_ax by
                have := Nat.mul_le_mul_left m (le_trans (Nat.sub_le (σ.arity r) 2) har_r)
                have : (σ.maxArity + 3) * m = m * σ.maxArity + 3 * m := by ring
                dsimp only [D_ax]; omega)
              (nsDerives_prod_sum_ite_of_pair_excl R h0 P_rel (fun a' => ∏ j, MvPolynomial.X (cspVar A B' (t j) (a' j)))
                (fun _ => le_trans (polyDeg_prod_X_le R Finset.univ _) (by rw [Finset.card_fin]; exact har))
                (fun _ _ hne => nsDerives_tuple_mul_excl R A B' t hne)
                (fun a₀ hall => by
                  obtain ⟨ha', _⟩ := hall ⟨0, h0⟩
                  have hBr := ppRelWit_spec I r' a₀ ha' (PPAtom.rel r args) hatom
                  dsimp only [PPAtom.eval] at hBr; rw [show (fun i => ppJoin (flattenBlock fun j => I.sec (a₀ j))
                    (ppRelWit I r' a₀ ha') (args i)) = a from funext fun i => (hall i).2, hBa] at hBr; cases hBr))
          · rw [Finset.prod_eq_one fun i _ => absurd i.isLt (by omega)]
            have hall_f : ∀ a' : Fin (σ'.arity r') → Fin B'.dom, B'.rel r' a' = false := fun a' => by
              cases hr' : B'.rel r' a' with
              | false => rfl
              | true =>
                  exfalso; have hBr := ppRelWit_spec I r' a' hr' (PPAtom.rel r args) hatom
                  dsimp only [PPAtom.eval] at hBr
                  rw [show (fun i => ppJoin (flattenBlock fun j => I.sec (a' j))
                      (ppRelWit I r' a' hr') (args i)) = a from funext fun i => absurd i.isLt (by omega),
                    hBa] at hBr; cases hBr
            have h1 := nsDerives_mono (show max 1 (σ'.arity r') ≤ D_ax by dsimp only [D_ax]; omega)
              (nsDerives_neg (nsDerives_tuple_partition R A B' t))
            have h2 : NSDerivesAtDeg R (cspPolySys R A B') D_ax
                (∑ a' : Fin (σ'.arity r') → Fin B'.dom, relForbidPoly R A B' r' t a') :=
              nsDerives_sum Finset.univ _ fun a' _ =>
                nsDerives_axiom_mem (relForbidPoly_mem_cspPolySys R A B' r' t a' hAt (hall_f a'))
                  (le_trans (polyDeg_relForbidPoly_le _ _ _ _ _ _) (by dsimp only [D_ax]; omega))
            convert nsDerives_add h1 h2 using 1; dsimp only [relForbidPoly]; ring
        convert nsDerives_add (nsDerives_mono htel_deg htel) hbase using 1; ring
  · dsimp only [θ]
    refine nsDerives_mono (show max 2 (2 * m + 1) ≤ D_ax by dsimp only [D_ax]; omega) ?_
    dsimp only [ppTheta0]; cases ppVertSpec I A (ppRep I A (cspVarVert E B u)) with
    | single v val =>
        dsimp only; rw [sum_ite_sq_sub_eq R (fun b' : Fin B'.dom => val b' = cspVarVal E B u)]
        refine nsDerives_add (nsDerives_sum Finset.univ _ fun b' _ => ?_)
          (nsDerives_sum Finset.univ _ fun b₁ _ => nsDerives_sum Finset.univ _ fun b₂ _ => ?_)
        · split_ifs; · exact nsDerives_bool _ _ (Nat.le_max_left _ _)
          · exact nsDerives_zero _ _
        · split_ifs with hc
          · exact nsDerives_axiom_mem (exclPoly_mem_cspPolySys R A B' v hc.1)
              (le_trans (polyDeg_exclPoly_le _ _ _ _ _ _) (Nat.le_max_left _ _))
          · exact nsDerives_zero _ _
    | relC cIdx val =>
        dsimp only
        let r' := ((allConstraints A).get cIdx).1; let t := ((allConstraints A).get cIdx).2
        have har : σ'.arity r' ≤ m := le_trans (σ'.arity_le_maxArity r') (Nat.le_max_right 1 _)
        let f : (Fin (σ'.arity r') → Fin B'.dom) → Prop := fun a' =>
          ∃ ha' : B'.rel r' a' = true, val a' ha' = cspVarVal E B u
        have hsum_eq : (∑ a' : Fin (σ'.arity r') → Fin B'.dom, if ha' : B'.rel r' a' = true then
              if val a' ha' = cspVarVal E B u then
                (∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) : MvPolynomial _ R) else 0 else 0) =
            ∑ a' : Fin (σ'.arity r') → Fin B'.dom, if f a' then ∏ i, MvPolynomial.X (cspVar A B' (t i) (a' i)) else 0 :=
          Finset.sum_congr rfl fun a' _ => by
            by_cases ha' : B'.rel r' a' = true
            · by_cases hv : val a' ha' = cspVarVal E B u
              · have hf : f a' := ⟨ha', hv⟩; simp only [ha', hv, hf, ↓reduceDIte, ↓reduceIte]
              · have hf : ¬ f a' := fun ⟨_, h⟩ => hv h; simp only [ha', hv, hf, ↓reduceDIte, ↓reduceIte]
            · have hf : ¬ f a' := fun ⟨h, _⟩ => ha' h; split_ifs; rfl
        rw [hsum_eq, sum_ite_sq_sub_eq R f]
        refine nsDerives_add (nsDerives_sum Finset.univ _ fun a' _ => ?_)
          (nsDerives_sum Finset.univ _ fun a₁ _ => nsDerives_sum Finset.univ _ fun a₂ _ => ?_)
        · split_ifs
          · exact nsDerives_mono (show 2 * σ'.arity r' + 1 ≤ max 2 (2 * m + 1) by omega)
              (nsDerives_tuple_bool R A B' t a')
          · exact nsDerives_zero _ _
        · split_ifs with hc
          · exact nsDerives_mono (show 2 * σ'.arity r' ≤ max 2 (2 * m + 1) by omega)
              (nsDerives_tuple_mul_excl R A B' t hc.1)
          · exact nsDerives_zero _ _
    | const b₀ =>
        dsimp only; split_ifs <;>
          (simp only [one_pow, zero_pow (by decide : 2 ≠ 0), sub_self]; exact nsDerives_zero _ _)

/-- **Atserias–Ochremiak `pp`-Interpretation Preservation for `NS_R` and `PC_R`
(`ppInterp_preserves_polyRed`):** any `PPInterpWitness B B'` induces a bounded-degree polynomial
reduction `PolyRed R (max 1 σ'.maxArity) ((σ.maxArity + 4) * max 1 σ'.maxArity + 2)` from
`cspPolySys R (ppInterpExpand I A) B` to `cspPolySys R A B'`. -/
theorem ppInterp_preserves_polyRed (R : Type) [CommRing R] {σ σ' : RelSig}
    {B : RelStruct σ} {B' : RelStruct σ'} (I : PPInterpWitness B B') (A : RelStruct σ') :
    PolyRed R (max 1 σ'.maxArity) ((σ.maxArity + 4) * max 1 σ'.maxArity + 2)
      (cspPolySys R (ppInterpExpand I A) B) (cspPolySys R A B') := by
  obtain ⟨hdeg, hax, hbool⟩ := ppTheta_ns_valid R I A
  have hred := polyRed_of_subst R _ hdeg hax hbool
  rw [max_self] at hred
  have hceq : (σ.maxArity + 3) * max 1 σ'.maxArity + 2 + max 1 σ'.maxArity =
      (σ.maxArity + 4) * max 1 σ'.maxArity + 2 := by ring
  rw [hceq] at hred; exact hred

/-- **Atserias–Ochremiak `pp`-Interpretation Preservation for `NS_R` Degree (`ppInterp_preserves_nsDeg`):**
lifts degree-`d` `NS_R` refutations of `cspPolySys R (ppInterpExpand I A) B` to `cspPolySys R A B'`. -/
theorem ppInterp_preserves_nsDeg (R : Type) [CommRing R] {σ σ' : RelSig}
    {B : RelStruct σ} {B' : RelStruct σ'} (I : PPInterpWitness B B') (A : RelStruct σ')
    {d : Nat} (h : ∃ π : AlgNSRefutation R (cspPolySys R (ppInterpExpand I A) B), π.deg ≤ d) :
    ∃ π' : AlgNSRefutation R (cspPolySys R A B'),
      π'.deg ≤ max 1 σ'.maxArity * d + ((σ.maxArity + 4) * max 1 σ'.maxArity + 2) :=
  (ppInterp_preserves_polyRed R I A).liftNS h

/-- **Atserias–Ochremiak `pp`-Interpretation Preservation for `PC_R` Degree (`ppInterp_preserves_pcDeg`):**
lifts degree-`d` `PC_R` refutations of `cspPolySys R (ppInterpExpand I A) B` to `cspPolySys R A B'`. -/
theorem ppInterp_preserves_pcDeg (R : Type) [CommRing R] {σ σ' : RelSig}
    {B : RelStruct σ} {B' : RelStruct σ'} (I : PPInterpWitness B B') (A : RelStruct σ')
    {d : Nat} (h : ∃ π : PCProof R (cspPolySys R (ppInterpExpand I A) B), π.deg ≤ d) :
    ∃ π' : PCProof R (cspPolySys R A B'),
      π'.deg ≤ max 1 σ'.maxArity * d + ((σ.maxArity + 4) * max 1 σ'.maxArity + 2) :=
  (ppInterp_preserves_polyRed R I A).liftPC h

private def tupleJunta {σ' : RelSig} (A B' : RelStruct σ') {k : Nat}
    (t : Fin k → Fin A.dom) (a' : Fin k → Fin B'.dom) : JuntaTerm (A.dom * B'.dom) :=
  ⟨(List.finRange k).map fun i => ⟨cspVar A B' (t i) (a' i), true⟩⟩

private theorem tupleJunta_eval {σ' : RelSig} (A B' : RelStruct σ') {k : Nat}
    (t : Fin k → Fin A.dom) (a' : Fin k → Fin B'.dom) (α : Assignment (A.dom * B'.dom)) :
    (tupleJunta A B' t a').toMLPoly.eval α =
      ∏ i : Fin k, MvPolynomial.eval (boolAssign Int α) (MvPolynomial.X (cspVar A B' (t i) (a' i))) := by
  rw [JuntaTerm.toMLPoly_eval, Fin.prod_univ_def]; dsimp only [tupleJunta, JuntaTerm.evalBool]
  suffices hgo : ∀ is : List (Fin k),
      (if (is.map fun i => (⟨cspVar A B' (t i) (a' i), true⟩ : Lit _)).all (·.eval α) then (1 : Int) else 0) =
      (is.map fun i => MvPolynomial.eval (boolAssign Int α) (MvPolynomial.X (cspVar A B' (t i) (a' i)))).prod from hgo _
  intro is; induction is with
  | nil => simp
  | cons i rest ih =>
      rw [List.map_cons, List.all_cons, List.map_cons, List.prod_cons, MvPolynomial.eval_X, ← ih]
      cases h : α (cspVar A B' (t i) (a' i)) <;> simp [Lit.eval, boolAssign, h]

private noncomputable def ppPosJ0 {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (w : Fin (ppExpandDom I A)) (b : Fin B.dom) :
    List (JuntaTerm (A.dom * B'.dom)) :=
  match ppVertSpec I A w with
  | PPVertSpec.single v val =>
      ((List.finRange B'.dom).filter fun b' => decide (val b' = b)).map fun b' =>
        JuntaTerm.ofLit ⟨cspVar A B' v b', true⟩
  | PPVertSpec.relC cIdx val =>
      ((Finset.univ : Finset (Fin (σ'.arity ((allConstraints A).get cIdx).1) → Fin B'.dom)).toList.filter
        fun a' => decide (∃ ha' : B'.rel ((allConstraints A).get cIdx).1 a' = true, val a' ha' = b)).map
        (tupleJunta A B' ((allConstraints A).get cIdx).2)
  | PPVertSpec.const b₀ => if b₀ = b then [JuntaTerm.one _] else []

private theorem ppPosJ0_eval_eq_ppTheta0 {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') (w : Fin (ppExpandDom I A)) (b : Fin B.dom)
    (α : Assignment (A.dom * B'.dom)) :
    (sumJuntas (ppPosJ0 I A w b)).eval α = MvPolynomial.eval (boolAssign Int α) (ppTheta0 Int I A w b) := by
  have hsum_flt : ∀ {β : Type} (ls : List β) (p : β → Bool) (J : β → JuntaTerm (A.dom * B'.dom)),
      (sumJuntas ((ls.filter p).map J)).eval α = (ls.map fun x => if p x then (J x).toMLPoly.eval α else 0).sum := by
    intro β ls p J; induction ls with
    | nil => simp [sumJuntas, MLPoly.eval_zero]
    | cons x rest ih =>
        rw [List.filter_cons, List.map_cons, List.sum_cons]
        cases p x <;> simp [sumJuntas, MLPoly.eval_add, ← ih]
  dsimp only [ppPosJ0, ppTheta0]
  cases ppVertSpec I A w with
  | single v val =>
      dsimp only; rw [hsum_flt, map_sum, Fin.sum_univ_def]; congr 1
      refine List.map_congr_left fun b' _ => ?_
      by_cases h : val b' = b <;>
        simp [h, JuntaTerm.toMLPoly_eval, JuntaTerm.ofLit, JuntaTerm.evalBool, Lit.eval, boolAssign]
  | relC cIdx val =>
      dsimp only
      rw [hsum_flt, map_sum, Finset.sum_eq_multiset_sum, ← Finset.coe_toList Finset.univ,
        Multiset.map_coe, Multiset.sum_coe]; congr 1
      refine List.map_congr_left fun a' _ => ?_
      by_cases ha' : B'.rel ((allConstraints A).get cIdx).1 a' = true
      · by_cases hv : val a' ha' = b
        · simp only [ha', hv, ↓reduceDIte, ↓reduceIte, decide_eq_true_eq, exists_true_left, map_prod]
          exact tupleJunta_eval A B' _ a' α
        · simp only [ha', hv, ↓reduceDIte, ↓reduceIte, decide_eq_true_eq, exists_true_left, map_zero]
      · split_ifs with h1
        · exfalso; obtain ⟨h, _⟩ := of_decide_eq_true h1; exact ha' h
        · simp
  | const b₀ =>
      dsimp only; by_cases h : b₀ = b <;>
        simp [h, sumJuntas, MLPoly.eval_add, MLPoly.eval_zero, JuntaTerm.toMLPoly_eval,
          JuntaTerm.one, JuntaTerm.evalBool]

/-- **Atserias–Ochremiak `pp`-Interpretation Preservation for `SA` Rank (`ppInterp_preserves_saRank`):**
any `PPInterpWitness B B'` induces a bounded-rank Sherali–Adams reduction from
`cspCNF (ppInterpExpand I A) B` to `cspCNF A B'` with multiplicative factor `max 1 σ'.maxArity`
and template-only additive overhead (derived uniformly from `ppTheta_ns_valid Int` via
`csp_saRank_of_ns_juntas`). -/
theorem ppInterp_preserves_saRank {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (A : RelStruct σ') :
    let m := max 1 σ'.maxArity
    let D := (σ.maxArity + 3) * m + 2 + max B'.dom 2
    SARankRed m (m + max (max D m) (max (m * σ.maxArity + D) D) + D + D)
      (cspCNF (ppInterpExpand I A) B) (cspCNF A B') := by
  intro m D
  obtain ⟨_, hax, hbool⟩ := ppTheta_ns_valid Int I A
  refine csp_saRank_of_ns_juntas (m := m) (ppInterpExpand I A) B A B' _
    (fun u b => ppPosJ0 I A (ppRep I A u) b) (fun u b J hJ => ?_)
    (fun u b α => by rw [cspVarVert_cspVar, cspVarVal_cspVar]; exact ppPosJ0_eval_eq_ppTheta0 I A _ b α)
    hax hbool
  dsimp only [ppPosJ0] at hJ
  cases hsp : ppVertSpec I A (ppRep I A u) with
  | single _ _ =>
      rw [hsp] at hJ; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hJ
      exact le_trans (by simp [JuntaTerm.deg_ofLit]) (Nat.le_max_left 1 σ'.maxArity)
  | relC _ _ =>
      rw [hsp] at hJ; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hJ
      exact le_trans (length_dedupLits_le _) (by
        simp only [tupleJunta, List.length_map, List.length_finRange]
        exact le_trans (σ'.arity_le_maxArity _) (Nat.le_max_right 1 _))
  | const _ =>
      rw [hsp] at hJ; dsimp only at hJ; split_ifs at hJ
      · obtain rfl := List.mem_singleton.mp hJ; simp [JuntaTerm.one, JuntaTerm.deg, dedupLits]
      · cases hJ

/-- **Atserias–Ochremiak `pp`-Definition Preservation for `Res` Width (`ppDef_preserves_resWidth`):**
dimension-`1` specialization of `ppInterp_preserves_resWidth`. -/
theorem ppDef_preserves_resWidth {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (D : PPDefWitness B B') (A : RelStruct σ') :
    CNFWidthRed (max 1 σ'.maxArity) (4 * max 1 σ'.maxArity + B'.dom)
      (cspCNF (ppDefExpand D A) B) (cspCNF A B') :=
  ppInterp_preserves_resWidth (ppDef_to_ppInterp D) A

/-- **Atserias–Ochremiak `pp`-Definition Preservation for `NS_R` & `PC_R` (`ppDef_preserves_polyRed`):**
dimension-`1` specialization of `ppInterp_preserves_polyRed`. -/
theorem ppDef_preserves_polyRed (R : Type) [CommRing R] {σ σ' : RelSig}
    {B : RelStruct σ} {B' : RelStruct σ'} (D : PPDefWitness B B') (A : RelStruct σ') :
    PolyRed R (max 1 σ'.maxArity) ((σ.maxArity + 4) * max 1 σ'.maxArity + 2)
      (cspPolySys R (ppDefExpand D A) B) (cspPolySys R A B') :=
  ppInterp_preserves_polyRed R (ppDef_to_ppInterp D) A

/-- **Atserias–Ochremiak `pp`-Definition Preservation for `NS_R` Degree (`ppDef_preserves_nsDeg`):**
lifts degree-`d` `NS_R` refutations across `ppDefExpand D A`. -/
theorem ppDef_preserves_nsDeg (R : Type) [CommRing R] {σ σ' : RelSig}
    {B : RelStruct σ} {B' : RelStruct σ'} (D : PPDefWitness B B') (A : RelStruct σ')
    {d : Nat} (h : ∃ π : AlgNSRefutation R (cspPolySys R (ppDefExpand D A) B), π.deg ≤ d) :
    ∃ π' : AlgNSRefutation R (cspPolySys R A B'),
      π'.deg ≤ max 1 σ'.maxArity * d + ((σ.maxArity + 4) * max 1 σ'.maxArity + 2) :=
  (ppDef_preserves_polyRed R D A).liftNS h

/-- **Atserias–Ochremiak `pp`-Definition Preservation for `PC_R` Degree (`ppDef_preserves_pcDeg`):**
lifts degree-`d` `PC_R` refutations across `ppDefExpand D A`. -/
theorem ppDef_preserves_pcDeg (R : Type) [CommRing R] {σ σ' : RelSig}
    {B : RelStruct σ} {B' : RelStruct σ'} (D : PPDefWitness B B') (A : RelStruct σ')
    {d : Nat} (h : ∃ π : PCProof R (cspPolySys R (ppDefExpand D A) B), π.deg ≤ d) :
    ∃ π' : PCProof R (cspPolySys R A B'),
      π'.deg ≤ max 1 σ'.maxArity * d + ((σ.maxArity + 4) * max 1 σ'.maxArity + 2) :=
  (ppDef_preserves_polyRed R D A).liftPC h

/-- **Atserias–Ochremiak `pp`-Definition Preservation for `SA` Rank (`ppDef_preserves_saRank`):**
dimension-`1` specialization of `ppInterp_preserves_saRank`. -/
theorem ppDef_preserves_saRank {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (D : PPDefWitness B B') (A : RelStruct σ') :
    let m := max 1 σ'.maxArity
    let D₀ := (σ.maxArity + 3) * m + 2 + max B'.dom 2
    SARankRed m (m + max (max D₀ m) (max (m * σ.maxArity + D₀) D₀) + D₀ + D₀)
      (cspCNF (ppDefExpand D A) B) (cspCNF A B') :=
  ppInterp_preserves_saRank (ppDef_to_ppInterp D) A

/-- **Finite-Power Invariance Across All Four Systems (`finitePower_preserves_all`):**
every finite direct power `finitePower B m` (`0 < m`) admits equisatisfiable bounded-width /
bounded-degree / bounded-rank reductions from `ppInterpExpand (finitePower_ppInterp B m hm) A`
to `A` across `Res`, `NS_R`, `PC_R`, and `SA`. -/
theorem finitePower_preserves_all (R : Type) [CommRing R] {σ : RelSig}
    (B : RelStruct σ) {m : Nat} (hm : 0 < m) (A : RelStruct σ) :
    let I := finitePower_ppInterp B m hm
    let E := ppInterpExpand I A
    (CSPSat E B ↔ CSPSat A (finitePower B m)) ∧
    CNFWidthRed (max 1 σ.maxArity) (4 * max 1 σ.maxArity + (finitePower B m).dom)
      (cspCNF E B) (cspCNF A (finitePower B m)) ∧
    PolyRed R (max 1 σ.maxArity) ((σ.maxArity + 4) * max 1 σ.maxArity + 2)
      (cspPolySys R E B) (cspPolySys R A (finitePower B m)) ∧
    (∃ c : Nat, SARankRed (max 1 σ.maxArity) c (cspCNF E B) (cspCNF A (finitePower B m))) :=
  ⟨ppInterpExpand_sat_iff _ A, ppInterp_preserves_resWidth _ A,
   ppInterp_preserves_polyRed R _ A, ⟨_, ppInterp_preserves_saRank _ A⟩⟩

/-- **Atserias–Ochremiak `pp`-Constructibility Invariance Across All Four Systems
(`ppConstruct_preserves_all`):** if `HasPPConstruct B B'` (there exists `C` with `HasPPInterp B C`
and `HomEquiv C B'`), then there exist template-only constants `m_w, c_w, m_p, c_p, m_s, c_s` such
that every instance `A : RelStruct σ'` expands to `E : RelStruct σ` with `CSPSat E B ↔ CSPSat A B'`
and simultaneous bounded `Res` width, `NS_R`/`PC_R` degree, and `SA` rank reductions from `E` to `A`. -/
theorem ppConstruct_preserves_all (R : Type) [CommRing R] {σ σ' : RelSig}
    {B : RelStruct σ} {B' : RelStruct σ'} (hpc : HasPPConstruct B B') :
    ∃ (m_w c_w m_p c_p m_s c_s : Nat),
      ∀ A : RelStruct σ', ∃ E : RelStruct σ,
        (CSPSat E B ↔ CSPSat A B') ∧
        CNFWidthRed m_w c_w (cspCNF E B) (cspCNF A B') ∧
        PolyRed R m_p c_p (cspPolySys R E B) (cspPolySys R A B') ∧
        SARankRed m_s c_s (cspCNF E B) (cspCNF A B') := by
  obtain ⟨C, ⟨I⟩, heq⟩ := hpc
  obtain ⟨f⟩ := heq.2
  let m := max 1 σ'.maxArity
  let D := (σ.maxArity + 3) * m + 2 + max C.dom 2
  let c1 := m + max (max D m) (max (m * σ.maxArity + D) D) + D + D
  let D2 := max 2 σ'.maxArity + max B'.dom 2
  let c2 := 1 + max (max D2 1) (max (1 * σ'.maxArity + D2) D2) + D2 + D2
  refine ⟨1 * m, 1 * (4 * m + C.dom) + B'.dom,
    1 * m, 1 * ((σ.maxArity + 4) * m + 2) + (max 2 σ'.maxArity + 1),
    1 * m, 1 * c1 + c2, fun A => ?_⟩
  refine ⟨ppInterpExpand I A,
    (ppInterpExpand_sat_iff I A).trans ⟨fun ⟨h⟩ => let ⟨g⟩ := heq.1; ⟨g.comp h⟩, fun ⟨h⟩ => ⟨f.comp h⟩⟩,
    cnfWidthRed_trans (ppInterp_preserves_resWidth I A) (hom_pullback_resWidth A f),
    polyRed_trans R (ppInterp_preserves_polyRed R I A) (hom_pullback_polyRed R A f),
    saRankRed_trans (ppInterp_preserves_saRank I A) (hom_pullback_saRank A f)⟩

end PNP.AtseriasOchremiakProofSimulations
