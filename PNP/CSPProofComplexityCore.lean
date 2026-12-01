/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BerkholzResolutionWidthHardness

/-!
# Finite-Domain CSP Proof Complexity Core: Encodings, Polymorphisms, & `pp`-Definition Transfer

This module establishes the universal-algebraic and propositional proof-complexity foundations of
Albert Atserias and Joanna Ochremiak (*LICS* 2018 / *ACM Trans. Comput. Logic* 20(1):Article 1,
2019, *"Proof Complexity Meets Algebra"*) for finite-domain Constraint Satisfaction Problems
`CSP(Γ)`:

1. **Finite-Domain Relational Templates, Instances, & Direct Indicator CNF Encoding (`Sections 1–2`):**
   - Defines finite-domain constraint languages (`RelSymbol d`, `RelTemplate d`), instances
     (`CSPConstraint Γ n`, `CSPInstance Γ n`), satisfaction (`CSPSat`, `CSPUnsat`), and the direct
     indicator encoding `cspToCNF I : CNF (n * d)` unified definitionally with `homCNF (cspToRelHom I)`
     from `PNP.BerkholzResolutionWidthHardness`.
   - Proves exact equisatisfiability (`cspToCNF_sat_iff_cspSat`, `cspToCNF_unsat_iff_cspUnsat`) and
     structural width/clause-count bounds (`cspToCNF_width_le`, `cspToCNF_length_le`).

2. **Polymorphisms & Concrete Constraint Templates (`Section 3`):**
   - Defines `PreservesRel`, `IsPolymorphism`, `HasSemilattice`, `HasNearUnanimity`, `HasMajority`,
     and `HasMaltsev`, proving `hasMajority_iff_hasNearUnanimity_three`.
   - Exhibits explicit Boolean and prime-modulus templates with exact polymorphism classifications:
     - `horn3Template` admits a semilattice polymorphism (`min` / Boolean conjunction) and admits
       neither a majority nor a Maltsev polymorphism;
     - `twoSatTemplate` admits a majority polymorphism (`maj₃`);
     - `linTemplate p k` (`k`-LIN over `ℤ/pℤ`) admits the affine Maltsev polymorphism
       `m(x, y, z) = x - y + z (mod p)` (`linTemplate_has_maltsev`), and for `2 ≤ p`, `3 ≤ k`
       admits no semilattice, no majority, and no `m`-ary near-unanimity polymorphism for any `m`
       (`linTemplate_no_nearUnanimity`);
     - `oneInThreeTemplate` (`1-in-3 SAT`) and `threeSatTemplate` (`3-SAT`) admit none of
       semilattice, majority, or Maltsev polymorphisms.

3. **Primitive-Positive Definitions, Algebraic Invariance, & `DAGRes` Transfer (`Section 4`):**
   - Defines primitive-positive definitions (`PPDef`, `PPDefTemplate`) and gadget reductions
     (`ppReduce`), proving exact equisatisfiability (`ppReduce_sat_iff`) and polymorphism invariance
     (`ppDef_preserves_polymorphism`).
   - Proves the Atserias–Ochremiak (*LICS* 2018 / *ToCL* 2019) Resolution simulation theorem
     (`pp_def_poly_dagRes_transfer`): whenever `Γ₁` is pp-definable from `Γ₂`, every `DAGResProof`
     of `cspToCNF I₁` compiles constructively into a `DAGResProof` of `cspToCNF (ppReduce D I₁)`
     with constant-factor size blowup `≤ (d + 2) ^ (D.maxExCount + 1) * π.size` and
     constant-additive width overhead `≤ max π.width (Γ₁.maxArity + D.maxExCount + d)`.

## Prior-Art Context

Constructively complements `cslib-community/cslib-frontier` (`Logics/Polymorphism.lean`,
`Logics/Polymorphism/BooleanClone.lean`, and
`Logics/Propositional/CSP/PrimitivePositive/Polymorphism.lean` for polymorphism and clone
definitions) and builds on our published modules `PNP.AtseriasDalmauWidthDuality`,
`PNP.ExistentialPebbleConsistencyCore`, `PNP.BerkholzResolutionWidthHardness`, and
`PNP.ResolutionWidthGameAndSAAtlas`.

## References

- Albert Atserias and Joanna Ochremiak (2019), *Proof complexity meets algebra*, ACM Trans.
  Comput. Logic 20(1), Article 1 (preliminary version in *LICS* 2018, 65–74).
- Thomas J. Schaefer (1978), *The complexity of satisfiability problems*, STOC 1978, 216–226.
- Víctor Dalmau and Justin Pearson (1999), *Closure functions and width 1 problems*, CP 1999,
  159–173.
- Andrei A. Bulatov (2017), *A dichotomy theorem for nonuniform CSPs*, FOCS 2017, 319–330;
  Dmitriy Zhuk (2020), *A proof of the CSP dichotomy conjecture*, J. ACM 67(5), Article 30.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CSPProofComplexityCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.BerkholzResolutionWidthHardness

/-! ## Section 1: Finite-Domain Relational Templates, `CSP(Γ)` Instances, & Tuple Enumeration -/

/-- A finite-domain relation symbol of finite `arity` over domain `Fin d`. -/
structure RelSymbol (d : Nat) where
  arity : Nat
  holds : (Fin arity → Fin d) → Bool

/-- A finite constraint language (relational template) `Γ` over domain `Fin d`. -/
structure RelTemplate (d : Nat) where
  rels : List (RelSymbol d)

/-- Maximum arity of all relations in template `Γ` (`0` for the empty template). -/
def RelTemplate.maxArity {d : Nat} (Γ : RelTemplate d) : Nat :=
  Γ.rels.foldl (fun acc R => max acc R.arity) 0

/-- Every relation in `Γ.rels` has arity at most `Γ.maxArity`. -/
theorem RelTemplate.arity_le_maxArity {d : Nat} {Γ : RelTemplate d} {R : RelSymbol d}
    (hR : R ∈ Γ.rels) : R.arity ≤ Γ.maxArity := by
  suffices h : ∀ (rs : List (RelSymbol d)) (init : Nat),
      (∀ S ∈ rs, S.arity ≤ rs.foldl (fun acc T => max acc T.arity) init) ∧
      init ≤ rs.foldl (fun acc T => max acc T.arity) init from
    (h Γ.rels 0).1 R hR
  intro rs
  induction rs with
  | nil => intro init; exact ⟨(fun _ hx => nomatch hx), Nat.le_refl init⟩
  | cons S rest ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init S.arity)
      refine ⟨fun T hT => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hT with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 T hmem

/-- A single `CSP(Γ)` constraint applying a template relation `rel ∈ Γ.rels` to `scope`. -/
structure CSPConstraint {d : Nat} (Γ : RelTemplate d) (n : Nat) where
  rel : RelSymbol d
  rel_mem : rel ∈ Γ.rels
  scope : Fin rel.arity → Fin n

/-- A finite `CSP(Γ)` instance over `n` variables with domain `Fin d`. -/
structure CSPInstance {d : Nat} (Γ : RelTemplate d) (n : Nat) where
  constraints : List (CSPConstraint Γ n)

/-- Evaluate a single constraint `c` under assignment `φ : Fin n → Fin d`. -/
def CSPConstraint.satisfiedBy {d n : Nat} {Γ : RelTemplate d}
    (c : CSPConstraint Γ n) (φ : Fin n → Fin d) : Bool :=
  c.rel.holds (fun i => φ (c.scope i))

/-- Evaluate an entire `CSP(Γ)` instance under assignment `φ : Fin n → Fin d`. -/
def CSPInstance.eval {d n : Nat} {Γ : RelTemplate d}
    (I : CSPInstance Γ n) (φ : Fin n → Fin d) : Bool :=
  I.constraints.all (fun c => c.satisfiedBy φ)

/-- `I.eval φ = true` iff every constraint `c ∈ I.constraints` is satisfied by `φ`. -/
theorem CSPInstance.eval_eq_true_iff {d n : Nat} {Γ : RelTemplate d}
    (I : CSPInstance Γ n) (φ : Fin n → Fin d) :
    I.eval φ = true ↔ ∀ c ∈ I.constraints, c.satisfiedBy φ = true := by
  simp only [CSPInstance.eval, List.all_eq_true]

/-- Satisfiability of a `CSP(Γ)` instance. -/
def CSPSat {d n : Nat} {Γ : RelTemplate d} (I : CSPInstance Γ n) : Prop :=
  ∃ φ : Fin n → Fin d, I.eval φ = true

/-- Unsatisfiability of a `CSP(Γ)` instance. -/
def CSPUnsat {d n : Nat} {Γ : RelTemplate d} (I : CSPInstance Γ n) : Prop :=
  ∀ φ : Fin n → Fin d, I.eval φ = false

/-- `CSPUnsat I` is equivalent to `¬ CSPSat I`. -/
theorem cspUnsat_iff_not_cspSat {d n : Nat} {Γ : RelTemplate d} (I : CSPInstance Γ n) :
    CSPUnsat I ↔ ¬ CSPSat I := by
  constructor
  · rintro hunsat ⟨φ, hsat⟩
    rw [hunsat φ] at hsat
    cases hsat
  · intro hnot φ
    cases hev : I.eval φ with
    | false => rfl
    | true => exact False.elim (hnot ⟨φ, hev⟩)

/-- Prepend a head element `a : Fin d` to an `r`-tuple `τ : Fin r → Fin d`. -/
def finTupleCons {r d : Nat} (a : Fin d) (τ : Fin r → Fin d) : Fin (r + 1) → Fin d :=
  fun i => if h : i.val = 0 then a else τ ⟨i.val - 1, by omega⟩

/-- Constructive enumeration of all `d ^ r` tuples `Fin r → Fin d`. -/
def allFinTuples : (r d : Nat) → List (Fin r → Fin d)
  | 0, _ => [Fin.elim0]
  | r + 1, d =>
      (List.finRange d).flatMap fun a =>
        (allFinTuples r d).map (finTupleCons a)

/-- Every tuple `τ : Fin r → Fin d` belongs to `allFinTuples r d`. -/
theorem mem_allFinTuples : ∀ {r d : Nat} (τ : Fin r → Fin d), τ ∈ allFinTuples r d
  | 0, _, τ => by
      simp only [allFinTuples, List.mem_singleton]
      funext i
      exact Fin.elim0 i
  | r + 1, d, τ => by
      dsimp only [allFinTuples]
      refine List.mem_flatMap.mpr ⟨τ ⟨0, Nat.zero_lt_succ r⟩, List.mem_finRange _, ?_⟩
      let tail : Fin r → Fin d := fun j => τ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      refine List.mem_map.mpr ⟨tail, mem_allFinTuples tail, ?_⟩
      funext i
      dsimp only [finTupleCons, tail]
      split_ifs with h0
      · congr 1
        exact Fin.ext h0.symm
      · congr 1
        apply Fin.ext
        dsimp only
        omega

/-- Exact cardinality `(allFinTuples r d).length = d ^ r`. -/
theorem allFinTuples_length : ∀ (r d : Nat), (allFinTuples r d).length = d ^ r
  | 0, _ => rfl
  | r + 1, d => by
      dsimp only [allFinTuples]
      have hfm : ∀ (xs : List (Fin d)),
          (xs.flatMap fun a => (allFinTuples r d).map (finTupleCons a)).length =
            xs.length * (allFinTuples r d).length := by
        intro xs
        induction xs with
        | nil => simp
        | cons x rest ih =>
            rw [List.flatMap_cons, List.length_append, List.length_map, ih,
              List.length_cons, Nat.succ_mul, Nat.add_comm]
      rw [hfm, List.length_finRange, allFinTuples_length r d, Nat.pow_succ, Nat.mul_comm]

/-! ## Section 2: Direct Indicator CNF Encoding `cspToCNF` & Exact Equisatisfiability -/

/-- Indicator variable `x_{v, a} : Fin (n * d)` representing `φ(v) = a`, unified with `homVar`. -/
abbrev cspVar {n d : Nat} (v : Fin n) (a : Fin d) : Fin (n * d) :=
  homVar v a

/-- Injectivity of `cspVar v a`. -/
theorem cspVar_inj {n d : Nat} {v₁ v₂ : Fin n} {a₁ a₂ : Fin d}
    (h : cspVar v₁ a₁ = cspVar v₂ a₂) : v₁ = v₂ ∧ a₁ = a₂ := by
  have hv : v₁.val * d + a₁.val = v₂.val * d + a₂.val := congrArg Fin.val h
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) a₁.isLt
  have hdiv1 : (v₁.val * d + a₁.val) / d = v₁.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt a₁.isLt, Nat.add_zero]
  have hdiv2 : (v₂.val * d + a₂.val) / d = v₂.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt a₂.isLt, Nat.add_zero]
  have hv_eq : v₁.val = v₂.val := by rw [← hdiv1, hv, hdiv2]
  have ha_eq : a₁.val = a₂.val := by rw [hv_eq] at hv; omega
  exact ⟨Fin.ext hv_eq, Fin.ext ha_eq⟩

/-- Right-inverse identity `cspVar (decodeHomVar hd u).1 (decodeHomVar hd u).2 = u`. -/
theorem cspVar_decodeHomVar {n d : Nat} (hd : 0 < d) (u : Fin (n * d)) :
    cspVar (decodeHomVar hd u).1 (decodeHomVar hd u).2 = u := by
  apply Fin.ext
  dsimp only [cspVar, homVar, decodeHomVar]
  have h := Nat.div_add_mod u.val d
  rw [Nat.mul_comm] at h
  exact h

/-- Left-inverse identity `decodeHomVar hd (cspVar v a) = (v, a)`. -/
theorem decodeHomVar_cspVar {n d : Nat} (hd : 0 < d) (v : Fin n) (a : Fin d) :
    decodeHomVar hd (cspVar v a) = (v, a) := by
  have h := cspVar_inj (cspVar_decodeHomVar hd (cspVar v a))
  exact Prod.ext h.1 h.2

/-- Forbidden `(variable, value)` assignment tuples induced by a single constraint `c`. -/
def constraintForbiddenTuples {d n : Nat} {Γ : RelTemplate d}
    (c : CSPConstraint Γ n) : List (List (Fin n × Fin d)) :=
  ((allFinTuples c.rel.arity d).filter fun τ => !c.rel.holds τ).map fun τ =>
    (List.finRange c.rel.arity).map fun i => (c.scope i, τ i)

/-- View a `CSP(Γ)` instance as a `RelHomInstance n d` (Atserias–Dalmau / Kolaitis–Vardi). -/
def cspToRelHom {d n : Nat} {Γ : RelTemplate d} (I : CSPInstance Γ n) : RelHomInstance n d where
  forbiddenHomTuples := I.constraints.flatMap constraintForbiddenTuples

/-- Direct indicator CNF encoding `cspToCNF I : CNF (n * d)` of `CSP(Γ)`:
domain-value clauses `⋁_a x_{v, a}`, pairwise uniqueness `¬x_{v, a₁} ∨ ¬x_{v, a₂}` (`a₁ ≠ a₂`),
and forbidden-tuple constraint clauses `⋁_i ¬x_{scope i, τ i}` (unified with `homCNF`). -/
def cspToCNF {d n : Nat} {Γ : RelTemplate d} (I : CSPInstance Γ n) : CNF (n * d) :=
  homCNF (cspToRelHom I)

/-- Encode a CSP assignment `φ : Fin n → Fin d` as a Boolean indicator assignment on `n * d` vars. -/
def encodeCSPAssign {n d : Nat} (φ : Fin n → Fin d) : Assignment (n * d) :=
  fun u =>
    if hd : 0 < d then
      let va := decodeHomVar hd u
      decide (φ va.1 = va.2)
    else false

/-- `encodeCSPAssign φ` evaluates indicator variable `cspVar v a` to `decide (φ v = a)`. -/
@[simp] theorem encodeCSPAssign_cspVar {n d : Nat} (φ : Fin n → Fin d) (v : Fin n) (a : Fin d) :
    encodeCSPAssign φ (cspVar v a) = decide (φ v = a) := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  dsimp only [encodeCSPAssign]
  simp only [hd, ↓reduceDIte, decodeHomVar_cspVar hd v a]

/-- Decode a Boolean indicator assignment `a : Assignment (n * d)` into a CSP assignment
`Fin n → Fin d`, picking the first domain value `b` with `a (cspVar v b) = true` (or `0`). -/
def decodeCSPAssign {n d : Nat} (hd : 0 < d) (a : Assignment (n * d)) : Fin n → Fin d :=
  fun v =>
    match (List.finRange d).find? (fun b => a (cspVar v b)) with
    | some b => b
    | none => ⟨0, hd⟩

/-- Exact evaluation of `cspToCNF I` on the encoded indicator assignment `encodeCSPAssign φ`. -/
theorem cspToCNF_eval_encodeCSPAssign {d n : Nat} {Γ : RelTemplate d}
    (I : CSPInstance Γ n) (φ : Fin n → Fin d) :
    (cspToCNF I).eval (encodeCSPAssign φ) = I.eval φ := by
  cases hev : I.eval φ with
  | true =>
      rw [CNF.eval_eq_true_iff]
      intro c hc
      dsimp only [cspToCNF, homCNF, cspToRelHom] at hc
      rcases List.mem_append.mp hc with h12 | hforb
      · rcases List.mem_append.mp h12 with htot | hexcl
        · obtain ⟨v, _, rfl⟩ := List.mem_map.mp htot
          rw [Clause.eval_eq_true_iff]
          refine ⟨⟨cspVar v (φ v), true⟩,
            List.mem_map.mpr ⟨φ v, List.mem_finRange _, rfl⟩, ?_⟩
          simp [Lit.eval]
        · obtain ⟨v, _, hb1⟩ := List.mem_flatMap.mp hexcl
          obtain ⟨a₁, _, hb2⟩ := List.mem_flatMap.mp hb1
          obtain ⟨a₂, ha₂_f, rfl⟩ := List.mem_map.mp hb2
          have hne : a₁ ≠ a₂ := of_decide_eq_true (List.mem_filter.mp ha₂_f).2
          rw [Clause.eval_eq_true_iff]
          by_cases h1 : φ v = a₁
          · refine ⟨⟨cspVar v a₂, false⟩,
              List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
            have hne2 : φ v ≠ a₂ := h1 ▸ hne
            simp [Lit.eval, hne2]
          · refine ⟨⟨cspVar v a₁, false⟩, List.mem_cons_self, ?_⟩
            simp [Lit.eval, h1]
      · obtain ⟨t, ht_in, rfl⟩ := List.mem_map.mp hforb
        obtain ⟨con, hcon_in, ht_con⟩ := List.mem_flatMap.mp ht_in
        obtain ⟨τ, hτ_f, rfl⟩ := List.mem_map.mp ht_con
        have hτ_false : con.rel.holds τ = false := by
          have hb := (List.mem_filter.mp hτ_f).2
          cases hr : con.rel.holds τ with
          | false => rfl
          | true => rw [hr] at hb; cases hb
        have hcon_sat : con.rel.holds (fun i => φ (con.scope i)) = true :=
          (CSPInstance.eval_eq_true_iff I φ).mp hev con hcon_in
        have hdiff : ∃ i : Fin con.rel.arity, φ (con.scope i) ≠ τ i := by
          by_contra hall
          have hfun : (fun i => φ (con.scope i)) = τ := by
            funext i
            by_contra hne
            exact hall ⟨i, hne⟩
          rw [hfun, hτ_false] at hcon_sat
          cases hcon_sat
        obtain ⟨i, hi⟩ := hdiff
        rw [Clause.eval_eq_true_iff]
        refine ⟨⟨cspVar (con.scope i) (τ i), false⟩,
          List.mem_map.mpr ⟨(con.scope i, τ i),
            List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, rfl⟩, ?_⟩
        simp [Lit.eval, hi]
  | false =>
      cases hcnf : (cspToCNF I).eval (encodeCSPAssign φ) with
      | false => rfl
      | true =>
          exfalso
          have hsat_all : ∀ con ∈ I.constraints, con.satisfiedBy φ = true := by
            intro con hcon
            cases hcs : con.satisfiedBy φ with
            | true => rfl
            | false =>
                exfalso
                dsimp only [CSPConstraint.satisfiedBy] at hcs
                let τ : Fin con.rel.arity → Fin d := fun i => φ (con.scope i)
                have hτ_f : τ ∈ (allFinTuples con.rel.arity d).filter (fun s => !con.rel.holds s) :=
                  List.mem_filter.mpr ⟨mem_allFinTuples τ, by dsimp only [τ]; rw [hcs]; rfl⟩
                let t := (List.finRange con.rel.arity).map fun i => (con.scope i, τ i)
                let cl : Clause (n * d) := t.map fun ab => ⟨cspVar ab.1 ab.2, false⟩
                have hcl_in : cl ∈ cspToCNF I := by
                  refine List.mem_append_right _ (List.mem_map.mpr ⟨t, ?_, rfl⟩)
                  exact List.mem_flatMap.mpr ⟨con, hcon, List.mem_map.mpr ⟨τ, hτ_f, rfl⟩⟩
                have hcl_ev := (CNF.eval_eq_true_iff _ _).mp hcnf cl hcl_in
                obtain ⟨lt, hlt_in, hlt_ev⟩ := (Clause.eval_eq_true_iff cl _).mp hcl_ev
                obtain ⟨ab, hab_in, rfl⟩ := List.mem_map.mp hlt_in
                obtain ⟨i, _, rfl⟩ := List.mem_map.mp hab_in
                simp [Lit.eval, τ] at hlt_ev
          have hev_true := (CSPInstance.eval_eq_true_iff I φ).mpr hsat_all
          rw [hev] at hev_true
          cases hev_true

/-- **Exact Equisatisfiability of `cspToCNF` (`cspToCNF_sat_iff_cspSat`):**
For every finite domain `Fin d` (`0 < d`) and every `I : CSPInstance Γ n`,
`CSPSat I ↔ ∃ a : Assignment (n * d), (cspToCNF I).eval a = true`. -/
theorem cspToCNF_sat_iff_cspSat {d n : Nat} {Γ : RelTemplate d}
    (hd : 0 < d) (I : CSPInstance Γ n) :
    CSPSat I ↔ ∃ a : Assignment (n * d), (cspToCNF I).eval a = true := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨encodeCSPAssign φ, by rw [cspToCNF_eval_encodeCSPAssign, hφ]⟩
  · rintro ⟨a, ha⟩
    have ha_all := (CNF.eval_eq_true_iff _ _).mp ha
    let φ := decodeCSPAssign hd a
    have hphi_true : ∀ v : Fin n, a (cspVar v (φ v)) = true := by
      intro v
      dsimp only [φ, decodeCSPAssign]
      cases hfind : (List.finRange d).find? (fun b => a (cspVar v b)) with
      | some b => exact List.find?_some (p := fun b => a (cspVar v b)) hfind
      | none =>
          exfalso
          let cl_tot : Clause (n * d) := (List.finRange d).map fun b => ⟨cspVar v b, true⟩
          have htot_in : cl_tot ∈ cspToCNF I :=
            List.mem_append_left _ (List.mem_append_left _
              (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩))
          obtain ⟨lt, hlt_in, hlt_ev⟩ := (Clause.eval_eq_true_iff cl_tot a).mp (ha_all cl_tot htot_in)
          obtain ⟨b, hb_in, rfl⟩ := List.mem_map.mp hlt_in
          have hnone := List.find?_eq_none.mp hfind b hb_in
          simp only [Lit.eval, beq_true] at hlt_ev
          rw [hlt_ev] at hnone
          exact hnone rfl
    refine ⟨φ, (CSPInstance.eval_eq_true_iff I φ).mpr fun con hcon => ?_⟩
    cases hcs : con.satisfiedBy φ with
    | true => rfl
    | false =>
        exfalso
        dsimp only [CSPConstraint.satisfiedBy] at hcs
        let τ : Fin con.rel.arity → Fin d := fun i => φ (con.scope i)
        have hτ_f : τ ∈ (allFinTuples con.rel.arity d).filter (fun s => !con.rel.holds s) :=
          List.mem_filter.mpr ⟨mem_allFinTuples τ, by dsimp only [τ]; rw [hcs]; rfl⟩
        let t := (List.finRange con.rel.arity).map fun i => (con.scope i, τ i)
        let cl : Clause (n * d) := t.map fun ab => ⟨cspVar ab.1 ab.2, false⟩
        have hcl_in : cl ∈ cspToCNF I :=
          List.mem_append_right _ (List.mem_map.mpr
            ⟨t, List.mem_flatMap.mpr ⟨con, hcon, List.mem_map.mpr ⟨τ, hτ_f, rfl⟩⟩, rfl⟩)
        obtain ⟨lt, hlt_in, hlt_ev⟩ := (Clause.eval_eq_true_iff cl a).mp (ha_all cl hcl_in)
        obtain ⟨ab, hab_in, rfl⟩ := List.mem_map.mp hlt_in
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hab_in
        have ht := hphi_true (con.scope i)
        dsimp only [Lit.eval, τ] at hlt_ev
        rw [ht] at hlt_ev
        cases hlt_ev

/-- **Exact Equi-Unsatisfiability of `cspToCNF` (`cspToCNF_unsat_iff_cspUnsat`):**
For `0 < d`, `(cspToCNF I).Unsatisfiable ↔ CSPUnsat I`. -/
theorem cspToCNF_unsat_iff_cspUnsat {d n : Nat} {Γ : RelTemplate d}
    (hd : 0 < d) (I : CSPInstance Γ n) :
    (cspToCNF I).Unsatisfiable ↔ CSPUnsat I := by
  rw [cspUnsat_iff_not_cspSat, cspToCNF_sat_iff_cspSat hd I]
  constructor
  · rintro hunsat ⟨a, ha⟩
    rw [hunsat a] at ha
    cases ha
  · intro hnot a
    cases hev : (cspToCNF I).eval a with
    | false => rfl
    | true => exact False.elim (hnot ⟨a, hev⟩)

/-- Every clause of `cspToCNF I` has raw length at most `max d (max 2 Γ.maxArity)`. -/
theorem cspToCNF_clause_len_le {d n : Nat} {Γ : RelTemplate d} (I : CSPInstance Γ n) :
    ∀ c ∈ cspToCNF I, c.length ≤ max d (max 2 Γ.maxArity) := by
  intro c hc
  dsimp only [cspToCNF, homCNF, cspToRelHom] at hc
  rcases List.mem_append.mp hc with h12 | hforb
  · rcases List.mem_append.mp h12 with htot | hexcl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp htot
      rw [List.length_map, List.length_finRange]
      exact Nat.le_max_left _ _
    · obtain ⟨_, _, hb1⟩ := List.mem_flatMap.mp hexcl
      obtain ⟨_, _, hb2⟩ := List.mem_flatMap.mp hb1
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb2
      exact Nat.le_trans (Nat.le_max_left 2 _) (Nat.le_max_right d _)
  · obtain ⟨t, ht_in, rfl⟩ := List.mem_map.mp hforb
    obtain ⟨con, _, ht_con⟩ := List.mem_flatMap.mp ht_in
    obtain ⟨τ, _, rfl⟩ := List.mem_map.mp ht_con
    rw [List.length_map, List.length_map, List.length_finRange]
    exact Nat.le_trans (Γ.arity_le_maxArity con.rel_mem)
      (Nat.le_trans (Nat.le_max_right 2 _) (Nat.le_max_right d _))

/-- Maximum clause width of `cspToCNF I` is bounded by `max d (max 2 Γ.maxArity)`. -/
theorem cspToCNF_width_le {d n : Nat} {Γ : RelTemplate d} (I : CSPInstance Γ n) :
    cnfWidth (cspToCNF I) ≤ max d (max 2 Γ.maxArity) :=
  cnfWidth_le_of_all fun c hc =>
    Nat.le_trans (length_dedupLits_le c) (cspToCNF_clause_len_le I c hc)

/-- Clause-count bound for `cspToCNF I`: linear in `n` and `I.constraints.length` for fixed `Γ`. -/
theorem cspToCNF_length_le {d n : Nat} {Γ : RelTemplate d} (hd : 0 < d) (I : CSPInstance Γ n) :
    (cspToCNF I).length ≤ n + n * (d * d) + I.constraints.length * d ^ Γ.maxArity := by
  dsimp only [cspToCNF, homCNF, cspToRelHom]
  rw [List.length_append, List.length_append, List.length_map, List.length_finRange, List.length_map]
  have hexcl_le :
      ((List.finRange n).flatMap fun a =>
        (List.finRange d).flatMap fun b₁ =>
          ((List.finRange d).filter fun b₂ => decide (b₁ ≠ b₂)).map fun b₂ =>
            ([⟨homVar a b₁, false⟩, ⟨homVar a b₂, false⟩] : Clause (n * d))).length ≤
      n * (d * d) := by
    have hinner : ∀ (a : Fin n) (bs : List (Fin d)),
        (bs.flatMap fun b₁ =>
          ((List.finRange d).filter fun b₂ => decide (b₁ ≠ b₂)).map fun b₂ =>
            ([⟨homVar a b₁, false⟩, ⟨homVar a b₂, false⟩] : Clause (n * d))).length ≤
        bs.length * d := by
      intro a bs
      induction bs with
      | nil => simp
      | cons b rest ih =>
          rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
          have hf := List.length_filter_le (fun b₂ => decide (b ≠ b₂)) (List.finRange d)
          rw [List.length_finRange] at hf
          omega
    have houter : ∀ (vs : List (Fin n)),
        (vs.flatMap fun a =>
          (List.finRange d).flatMap fun b₁ =>
            ((List.finRange d).filter fun b₂ => decide (b₁ ≠ b₂)).map fun b₂ =>
              ([⟨homVar a b₁, false⟩, ⟨homVar a b₂, false⟩] : Clause (n * d))).length ≤
        vs.length * (d * d) := by
      intro vs
      induction vs with
      | nil => simp
      | cons v rest ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have h1 := hinner v (List.finRange d)
          rw [List.length_finRange] at h1
          omega
    have h := houter (List.finRange n)
    rwa [List.length_finRange] at h
  have hforb_le :
      (I.constraints.flatMap constraintForbiddenTuples).length ≤
        I.constraints.length * d ^ Γ.maxArity := by
    have hgo : ∀ (cs : List (CSPConstraint Γ n)),
        (cs.flatMap constraintForbiddenTuples).length ≤ cs.length * d ^ Γ.maxArity := by
      intro cs
      induction cs with
      | nil => simp
      | cons con rest ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have hcon_le : (constraintForbiddenTuples con).length ≤ d ^ Γ.maxArity := by
            dsimp only [constraintForbiddenTuples]
            rw [List.length_map]
            have h1 := List.length_filter_le (fun τ => !con.rel.holds τ)
              (allFinTuples con.rel.arity d)
            rw [allFinTuples_length] at h1
            exact Nat.le_trans h1 (Nat.pow_le_pow_right hd (Γ.arity_le_maxArity con.rel_mem))
          omega
    exact hgo I.constraints
  omega

/-! ## Section 3: Polymorphisms & Concrete Constraint Templates -/

/-- A `k`-ary operation `f : (Fin k → Fin d) → Fin d` preserves relation `R` iff coordinatewise
application of `f` to any `k` tuples satisfying `R` produces a tuple satisfying `R`. -/
def PreservesRel {d k : Nat} (R : RelSymbol d) (f : (Fin k → Fin d) → Fin d) : Prop :=
  ∀ (M : Fin k → Fin R.arity → Fin d),
    (∀ j : Fin k, R.holds (M j) = true) →
    R.holds (fun i => f (fun j => M j i)) = true

/-- Operation `f : (Fin k → Fin d) → Fin d` is a polymorphism of constraint template `Γ`. -/
def IsPolymorphism {d k : Nat} (Γ : RelTemplate d) (f : (Fin k → Fin d) → Fin d) : Prop :=
  ∀ R ∈ Γ.rels, PreservesRel R f

/-- Binary semilattice laws (associative, commutative, idempotent) on `Fin d`. -/
def IsSemilatticeOp {d : Nat} (op : Fin d → Fin d → Fin d) : Prop :=
  (∀ x y z : Fin d, op (op x y) z = op x (op y z)) ∧
  (∀ x y : Fin d, op x y = op y x) ∧
  (∀ x : Fin d, op x x = x)

/-- Constraint language `Γ` admits a semilattice polymorphism. -/
def HasSemilattice {d : Nat} (Γ : RelTemplate d) : Prop :=
  ∃ op : Fin d → Fin d → Fin d,
    IsSemilatticeOp op ∧ IsPolymorphism Γ (fun t : Fin 2 → Fin d => op (t 0) (t 1))

/-- `k`-ary near-unanimity identity (`k ≥ 3` and `f(x, ..., x, y, x, ..., x) = x`). -/
def IsNearUnanimityOp {d : Nat} (k : Nat) (f : (Fin k → Fin d) → Fin d) : Prop :=
  3 ≤ k ∧ ∀ (x y : Fin d) (idx : Fin k), f (fun j => if j = idx then y else x) = x

/-- Every near-unanimity operation is idempotent (`f(x, ..., x) = x`). -/
theorem IsNearUnanimityOp.idempotent {d k : Nat} {f : (Fin k → Fin d) → Fin d}
    (hnu : IsNearUnanimityOp k f) (x : Fin d) : f (fun _ => x) = x := by
  have hk : 0 < k := by have := hnu.1; omega
  have h := hnu.2 x x ⟨0, hk⟩
  simpa using h

/-- Constraint language `Γ` admits a `k`-ary near-unanimity polymorphism. -/
def HasNearUnanimity {d : Nat} (k : Nat) (Γ : RelTemplate d) : Prop :=
  ∃ f : (Fin k → Fin d) → Fin d, IsNearUnanimityOp k f ∧ IsPolymorphism Γ f

/-- Ternary majority identity (`maj(x, x, y) = maj(x, y, x) = maj(y, x, x) = x`). -/
def IsMajorityOp {d : Nat} (f : (Fin 3 → Fin d) → Fin d) : Prop :=
  ∀ x y : Fin d,
    f (fun j => if j.val = 0 then y else x) = x ∧
    f (fun j => if j.val = 1 then y else x) = x ∧
    f (fun j => if j.val = 2 then y else x) = x

/-- `IsMajorityOp f` is equivalent to `IsNearUnanimityOp 3 f`. -/
theorem isMajorityOp_iff_isNearUnanimityOp_three {d : Nat} (f : (Fin 3 → Fin d) → Fin d) :
    IsMajorityOp f ↔ IsNearUnanimityOp 3 f := by
  constructor
  · intro hm
    refine ⟨Nat.le_refl 3, fun x y idx => ?_⟩
    obtain ⟨h0, h1, h2⟩ := hm x y
    match idx with
    | ⟨0, _⟩ =>
        have heq : (fun j : Fin 3 => if j = ⟨0, by decide⟩ then y else x) =
            (fun j : Fin 3 => if j.val = 0 then y else x) := by
          funext j; fin_cases j <;> rfl
        rw [heq]; exact h0
    | ⟨1, _⟩ =>
        have heq : (fun j : Fin 3 => if j = ⟨1, by decide⟩ then y else x) =
            (fun j : Fin 3 => if j.val = 1 then y else x) := by
          funext j; fin_cases j <;> rfl
        rw [heq]; exact h1
    | ⟨2, _⟩ =>
        have heq : (fun j : Fin 3 => if j = ⟨2, by decide⟩ then y else x) =
            (fun j : Fin 3 => if j.val = 2 then y else x) := by
          funext j; fin_cases j <;> rfl
        rw [heq]; exact h2
  · intro hnu x y
    refine ⟨?_, ?_, ?_⟩
    · have heq : (fun j : Fin 3 => if j.val = 0 then y else x) =
          (fun j : Fin 3 => if j = ⟨0, by decide⟩ then y else x) := by
        funext j; fin_cases j <;> rfl
      rw [heq]; exact hnu.2 x y ⟨0, by decide⟩
    · have heq : (fun j : Fin 3 => if j.val = 1 then y else x) =
          (fun j : Fin 3 => if j = ⟨1, by decide⟩ then y else x) := by
        funext j; fin_cases j <;> rfl
      rw [heq]; exact hnu.2 x y ⟨1, by decide⟩
    · have heq : (fun j : Fin 3 => if j.val = 2 then y else x) =
          (fun j : Fin 3 => if j = ⟨2, by decide⟩ then y else x) := by
        funext j; fin_cases j <;> rfl
      rw [heq]; exact hnu.2 x y ⟨2, by decide⟩

/-- Constraint language `Γ` admits a ternary majority polymorphism. -/
def HasMajority {d : Nat} (Γ : RelTemplate d) : Prop :=
  ∃ f : (Fin 3 → Fin d) → Fin d, IsMajorityOp f ∧ IsPolymorphism Γ f

/-- `HasMajority Γ` is equivalent to `HasNearUnanimity 3 Γ`. -/
theorem hasMajority_iff_hasNearUnanimity_three {d : Nat} (Γ : RelTemplate d) :
    HasMajority Γ ↔ HasNearUnanimity 3 Γ := by
  constructor
  · rintro ⟨f, hm, hp⟩
    exact ⟨f, (isMajorityOp_iff_isNearUnanimityOp_three f).mp hm, hp⟩
  · rintro ⟨f, hnu, hp⟩
    exact ⟨f, (isMajorityOp_iff_isNearUnanimityOp_three f).mpr hnu, hp⟩

/-- Maltsev identity (`m(x, y, y) = x` and `m(x, x, y) = y`). -/
def IsMaltsevOp {d : Nat} (m : Fin d → Fin d → Fin d → Fin d) : Prop :=
  ∀ x y : Fin d, m x y y = x ∧ m x x y = y

/-- Constraint language `Γ` admits a Maltsev polymorphism. -/
def HasMaltsev {d : Nat} (Γ : RelTemplate d) : Prop :=
  ∃ m : Fin d → Fin d → Fin d → Fin d,
    IsMaltsevOp m ∧ IsPolymorphism Γ (fun t : Fin 3 → Fin d => m (t 0) (t 1) (t 2))

/-! ### Concrete Templates: `Horn-3-SAT`, `2-SAT`, `k-LIN_p`, `1-in-3 SAT`, & `3-SAT` -/

/-- Canonical Boolean `0` in `Fin 2`. -/
def fin2Zero : Fin 2 := ⟨0, by decide⟩

/-- Canonical Boolean `1` in `Fin 2`. -/
def fin2One : Fin 2 := ⟨1, by decide⟩

/-- Boolean conjunction (minimum) on `Fin 2`. -/
def fin2Min (x y : Fin 2) : Fin 2 :=
  if x.val = 1 ∧ y.val = 1 then fin2One else fin2Zero

/-- Boolean ternary majority on `Fin 2`. -/
def fin2Maj (t : Fin 3 → Fin 2) : Fin 2 :=
  if (t 0).val + (t 1).val + (t 2).val ≥ 2 then fin2One else fin2Zero

/-- Boolean Horn-3-SAT template containing unit literals, binary/ternary Horn implications, and
purely negative binary/ternary clauses. -/
def horn3Template : RelTemplate 2 where
  rels :=
    [ ⟨1, fun t => decide ((t 0).val = 1)⟩,
      ⟨1, fun t => decide ((t 0).val = 0)⟩,
      ⟨2, fun t => decide ((t 0).val = 0 ∨ (t 1).val = 1)⟩,
      ⟨2, fun t => decide ((t 0).val = 0 ∨ (t 1).val = 0)⟩,
      ⟨3, fun t => decide ((t 0).val = 0 ∨ (t 1).val = 0 ∨ (t 2).val = 1)⟩,
      ⟨3, fun t => decide ((t 0).val = 0 ∨ (t 1).val = 0 ∨ (t 2).val = 0)⟩ ]

/-- `fin2Min` is a semilattice operation on `Fin 2`. -/
theorem fin2Min_isSemilattice : IsSemilatticeOp fin2Min := by
  refine ⟨fun x y z => ?_, fun x y => ?_, fun x => ?_⟩
  · fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  · fin_cases x <;> fin_cases y <;> decide
  · fin_cases x <;> decide

/-- **`Horn-3-SAT` Admits a Semilattice Polymorphism (`horn3Template_has_semilattice`):**
Boolean conjunction (`fin2Min`) preserves every relation in `horn3Template`. -/
theorem horn3Template_has_semilattice : HasSemilattice horn3Template := by
  refine ⟨fin2Min, fin2Min_isSemilattice, fun R hR M hM => ?_⟩
  simp only [horn3Template, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 := of_decide_eq_true (hM 0)
    have h1 := of_decide_eq_true (hM 1)
    simp [fin2Min, fin2One, h0, h1]
  · have h0 := of_decide_eq_true (hM 0)
    simp [fin2Min, fin2Zero, h0]
  · have h0 := of_decide_eq_true (hM 0)
    have h1 := of_decide_eq_true (hM 1)
    dsimp only [fin2Min]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      simp [fin2One, fin2Zero, h0, h1]
  · have h0 := of_decide_eq_true (hM 0)
    have h1 := of_decide_eq_true (hM 1)
    dsimp only [fin2Min]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      simp [fin2One, fin2Zero, h0, h1]
  · have h0 := of_decide_eq_true (hM 0)
    have h1 := of_decide_eq_true (hM 1)
    dsimp only [fin2Min]
    rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
      simp [fin2One, fin2Zero, h0, h1]
  · have h0 := of_decide_eq_true (hM 0)
    have h1 := of_decide_eq_true (hM 1)
    dsimp only [fin2Min]
    rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
      simp [fin2One, fin2Zero, h0, h1]

/-- `horn3Template` admits no majority polymorphism (witnessed by `¬x ∨ ¬y ∨ z`). -/
theorem horn3Template_no_majority : ¬ HasMajority horn3Template := by
  rintro ⟨f, hm, hp⟩
  let R : RelSymbol 2 := ⟨3, fun t => decide ((t 0).val = 0 ∨ (t 1).val = 0 ∨ (t 2).val = 1)⟩
  have hR : R ∈ horn3Template.rels := by simp [horn3Template, R]
  let M : Fin 3 → Fin 3 → Fin 2 := fun j i =>
    match j.val, i.val with
    | 0, 0 => fin2One  | 0, 1 => fin2Zero | 0, 2 => fin2Zero
    | 1, 0 => fin2Zero | 1, 1 => fin2One  | 1, 2 => fin2Zero
    | _, 0 => fin2One  | _, 1 => fin2One  | _, _ => fin2One
  have hM : ∀ j : Fin 3, R.holds (M j) = true := fun j => by
    fin_cases j <;> decide
  have hres := hp R hR M hM
  have hc0 : f (fun j => M j 0) = fin2One := by
    have heq : (fun j : Fin 3 => M j 0) = (fun j => if j.val = 1 then fin2Zero else fin2One) := by
      funext j; fin_cases j <;> rfl
    rw [heq]; exact (hm fin2One fin2Zero).2.1
  have hc1 : f (fun j => M j 1) = fin2One := by
    have heq : (fun j : Fin 3 => M j 1) = (fun j => if j.val = 0 then fin2Zero else fin2One) := by
      funext j; fin_cases j <;> rfl
    rw [heq]; exact (hm fin2One fin2Zero).1
  have hc2 : f (fun j => M j 2) = fin2Zero := by
    have heq : (fun j : Fin 3 => M j 2) = (fun j => if j.val = 2 then fin2One else fin2Zero) := by
      funext j; fin_cases j <;> rfl
    rw [heq]; exact (hm fin2Zero fin2One).2.2
  have hbad := of_decide_eq_true hres
  dsimp only [R] at hbad
  rw [hc0, hc1, hc2] at hbad
  simp [fin2One, fin2Zero] at hbad

/-- `horn3Template` admits no Maltsev polymorphism (witnessed by `¬x ∨ ¬y ∨ ¬z`). -/
theorem horn3Template_no_maltsev : ¬ HasMaltsev horn3Template := by
  rintro ⟨m, hm, hp⟩
  let R : RelSymbol 2 := ⟨3, fun t => decide ((t 0).val = 0 ∨ (t 1).val = 0 ∨ (t 2).val = 0)⟩
  have hR : R ∈ horn3Template.rels := by simp [horn3Template, R]
  let M : Fin 3 → Fin 3 → Fin 2 := fun j i =>
    match j.val, i.val with
    | 0, 0 => fin2One  | 0, 1 => fin2Zero | 0, 2 => fin2One
    | 1, 0 => fin2Zero | 1, 1 => fin2Zero | 1, 2 => fin2One
    | _, 0 => fin2Zero | _, 1 => fin2One  | _, _ => fin2One
  have hM : ∀ j : Fin 3, R.holds (M j) = true := fun j => by
    fin_cases j <;> decide
  have hres := hp R hR M hM
  have hc0 : m (M 0 0) (M 1 0) (M 2 0) = fin2One := (hm fin2One fin2Zero).1
  have hc1 : m (M 0 1) (M 1 1) (M 2 1) = fin2One := (hm fin2Zero fin2One).2
  have hc2 : m (M 0 2) (M 1 2) (M 2 2) = fin2One := (hm fin2One fin2One).1
  have hbad := of_decide_eq_true hres
  dsimp only at hbad
  rw [hc0, hc1, hc2] at hbad
  simp [fin2One] at hbad

/-- Boolean `2-SAT` template containing all unary and binary propositional clauses. -/
def twoSatTemplate : RelTemplate 2 where
  rels :=
    [ ⟨1, fun t => decide ((t 0).val = 1)⟩,
      ⟨1, fun t => decide ((t 0).val = 0)⟩,
      ⟨2, fun t => decide ((t 0).val = 1 ∨ (t 1).val = 1)⟩,
      ⟨2, fun t => decide ((t 0).val = 0 ∨ (t 1).val = 1)⟩,
      ⟨2, fun t => decide ((t 0).val = 1 ∨ (t 1).val = 0)⟩,
      ⟨2, fun t => decide ((t 0).val = 0 ∨ (t 1).val = 0)⟩ ]

/-- `fin2Maj` is a majority operation on `Fin 2`. -/
theorem fin2Maj_isMajority : IsMajorityOp fin2Maj := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

/-- **`2-SAT` Admits a Majority Polymorphism (`twoSatTemplate_has_majority`):**
Boolean ternary majority (`fin2Maj`) preserves every relation in `twoSatTemplate`. -/
theorem twoSatTemplate_has_majority : HasMajority twoSatTemplate := by
  refine ⟨fin2Maj, fin2Maj_isMajority, fun R hR M hM => ?_⟩
  simp only [twoSatTemplate, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 := of_decide_eq_true (hM 0)
    have h1 := of_decide_eq_true (hM 1)
    have h2 := of_decide_eq_true (hM 2)
    simp [fin2Maj, fin2One, h0, h1, h2]
  · have h0 := of_decide_eq_true (hM 0)
    have h1 := of_decide_eq_true (hM 1)
    have h2 := of_decide_eq_true (hM 2)
    simp [fin2Maj, fin2Zero, h0, h1, h2]
  · have h0 := of_decide_eq_true (hM 0)
    have h1 := of_decide_eq_true (hM 1)
    have h2 := of_decide_eq_true (hM 2)
    have hb : ∀ j i, (M j i).val ≤ 1 := fun j i => Nat.lt_succ_iff.mp (M j i).isLt
    have := hb 0 0; have := hb 0 1; have := hb 1 0; have := hb 1 1; have := hb 2 0; have := hb 2 1
    dsimp only [fin2Maj]
    split_ifs <;> simp [fin2One, fin2Zero]
    omega
  · have h0 := of_decide_eq_true (hM 0)
    have h1 := of_decide_eq_true (hM 1)
    have h2 := of_decide_eq_true (hM 2)
    have hb : ∀ j i, (M j i).val ≤ 1 := fun j i => Nat.lt_succ_iff.mp (M j i).isLt
    have := hb 0 0; have := hb 0 1; have := hb 1 0; have := hb 1 1; have := hb 2 0; have := hb 2 1
    dsimp only [fin2Maj]
    split_ifs <;> simp [fin2One, fin2Zero]
    omega
  · have h0 := of_decide_eq_true (hM 0)
    have h1 := of_decide_eq_true (hM 1)
    have h2 := of_decide_eq_true (hM 2)
    have hb : ∀ j i, (M j i).val ≤ 1 := fun j i => Nat.lt_succ_iff.mp (M j i).isLt
    have := hb 0 0; have := hb 0 1; have := hb 1 0; have := hb 1 1; have := hb 2 0; have := hb 2 1
    dsimp only [fin2Maj]
    split_ifs <;> simp [fin2One, fin2Zero]
    omega
  · have h0 := of_decide_eq_true (hM 0)
    have h1 := of_decide_eq_true (hM 1)
    have h2 := of_decide_eq_true (hM 2)
    have hb : ∀ j i, (M j i).val ≤ 1 := fun j i => Nat.lt_succ_iff.mp (M j i).isLt
    have := hb 0 0; have := hb 0 1; have := hb 1 0; have := hb 1 1; have := hb 2 0; have := hb 2 1
    dsimp only [fin2Maj]
    split_ifs <;> simp [fin2One, fin2Zero]
    omega

/-- Sum of `r` entries in `Fin p` (represented in `Nat`). -/
def finSumNat {r p : Nat} (t : Fin r → Fin p) : Nat :=
  ((List.finRange r).map fun i => (t i).val).sum

/-- Linear equation relation `∑_{i : Fin r} x_i ≡ rhs (mod p)` over `Fin p`. -/
def linRel (p r : Nat) (rhs : Fin p) : RelSymbol p where
  arity := r
  holds := fun t => decide (finSumNat t % p = rhs.val)

/-- Affine `k`-LIN constraint language over `ℤ/pℤ`: all unit-coefficient linear equations
`∑_{i : Fin r} x_i ≡ rhs (mod p)` of arity `r ≤ k`. -/
def linTemplate (p k : Nat) : RelTemplate p where
  rels :=
    (List.range (k + 1)).flatMap fun r =>
      (List.finRange p).map fun rhs => linRel p r rhs

/-- Standard `3`-LIN template over `ℤ/pℤ`. -/
abbrev lin3Template (p : Nat) : RelTemplate p := linTemplate p 3

/-- Every `linRel p r rhs` with `r ≤ k` belongs to `(linTemplate p k).rels`. -/
theorem linRel_mem_linTemplate {p k r : Nat} (hr : r ≤ k) (rhs : Fin p) :
    linRel p r rhs ∈ (linTemplate p k).rels :=
  List.mem_flatMap.mpr ⟨r, List.mem_range.mpr (Nat.lt_succ_of_le hr),
    List.mem_map.mpr ⟨rhs, List.mem_finRange rhs, rfl⟩⟩

/-- Affine Maltsev operation `m(x, y, z) = (x + (p - y) + z) mod p` on `Fin p`. -/
def affineMaltsevOp {p : Nat} (hp : 0 < p) (x y z : Fin p) : Fin p :=
  ⟨(x.val + (p - y.val) + z.val) % p, Nat.mod_lt _ hp⟩

/-- `affineMaltsevOp hp` satisfies the Maltsev identities `m(x, y, y) = x` and `m(x, x, y) = y`. -/
theorem affineMaltsevOp_isMaltsev {p : Nat} (hp : 0 < p) :
    IsMaltsevOp (affineMaltsevOp hp) := by
  intro x y
  constructor
  · apply Fin.ext
    dsimp only [affineMaltsevOp]
    have hy : y.val ≤ p := Nat.le_of_lt y.isLt
    have heq : x.val + (p - y.val) + y.val = x.val + p := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  · apply Fin.ext
    dsimp only [affineMaltsevOp]
    have hx : x.val ≤ p := Nat.le_of_lt x.isLt
    have heq : x.val + (p - x.val) + y.val = p + y.val := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt y.isLt]

private theorem finSumNat_affine_mod {r p : Nat} (hp : 0 < p)
    (a b c : Fin r → Fin p) :
    (finSumNat (fun i => affineMaltsevOp hp (a i) (b i) (c i)) + finSumNat b) % p =
      (finSumNat a + finSumNat c) % p := by
  dsimp only [finSumNat]
  have hgo : ∀ (xs : List (Fin r)),
      ((xs.map fun i => (affineMaltsevOp hp (a i) (b i) (c i)).val).sum +
        (xs.map fun i => (b i).val).sum) % p =
      ((xs.map fun i => (a i).val).sum + (xs.map fun i => (c i).val).sum) % p := by
    intro xs
    induction xs with
    | nil => simp
    | cons i rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hstep :
            ((affineMaltsevOp hp (a i) (b i) (c i)).val + (b i).val) % p =
              ((a i).val + (c i).val) % p := by
          dsimp only [affineMaltsevOp]
          rw [Nat.mod_add_mod]
          have hb : (b i).val ≤ p := Nat.le_of_lt (b i).isLt
          have heq : (a i).val + (p - (b i).val) + (c i).val + (b i).val =
              ((a i).val + (c i).val) + p := by omega
          rw [heq, Nat.add_mod_right]
        have hL :
            ((affineMaltsevOp hp (a i) (b i) (c i)).val +
              (rest.map fun i => (affineMaltsevOp hp (a i) (b i) (c i)).val).sum) +
            ((b i).val + (rest.map fun i => (b i).val).sum) =
            ((affineMaltsevOp hp (a i) (b i) (c i)).val + (b i).val) +
            ((rest.map fun i => (affineMaltsevOp hp (a i) (b i) (c i)).val).sum +
              (rest.map fun i => (b i).val).sum) := by omega
        have hR :
            ((a i).val + (rest.map fun i => (a i).val).sum) +
            ((c i).val + (rest.map fun i => (c i).val).sum) =
            ((a i).val + (c i).val) +
            ((rest.map fun i => (a i).val).sum + (rest.map fun i => (c i).val).sum) := by omega
        rw [hL, hR, Nat.add_mod, hstep, ih, ← Nat.add_mod]
  exact hgo (List.finRange r)

/-- **Affine `k`-LIN Admits a Maltsev Polymorphism (`linTemplate_has_maltsev`):**
For every `0 < p` and `k`, `m(x, y, z) = x - y + z (mod p)` is a Maltsev polymorphism of
`linTemplate p k`. -/
theorem linTemplate_has_maltsev {p : Nat} (hp : 0 < p) (k : Nat) :
    HasMaltsev (linTemplate p k) := by
  refine ⟨affineMaltsevOp hp, affineMaltsevOp_isMaltsev hp, fun R hR M hM => ?_⟩
  obtain ⟨r, _, hR'⟩ := List.mem_flatMap.mp hR
  obtain ⟨rhs, _, rfl⟩ := List.mem_map.mp hR'
  dsimp only [linRel] at hM ⊢
  have h0 : finSumNat (M 0) % p = rhs.val := of_decide_eq_true (hM 0)
  have h1 : finSumNat (M 1) % p = rhs.val := of_decide_eq_true (hM 1)
  have h2 : finSumNat (M 2) % p = rhs.val := of_decide_eq_true (hM 2)
  have hsum := finSumNat_affine_mod hp (M 0) (M 1) (M 2)
  rw [Nat.add_mod (finSumNat _), h1] at hsum
  rw [Nat.add_mod (finSumNat (M 0)), h0, h2] at hsum
  let s := finSumNat (fun i => affineMaltsevOp hp (M 0 i) (M 1 i) (M 2 i)) % p
  have hs_lt : s < p := Nat.mod_lt _ hp
  have hr_lt : rhs.val < p := rhs.isLt
  have hmod_eq : (s + rhs.val) % p = (rhs.val + rhs.val) % p := hsum
  have heq : s = rhs.val := by
    by_cases h1lt : s + rhs.val < p
    · by_cases h2lt : rhs.val + rhs.val < p
      · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod_eq; omega
      · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
    · by_cases h2lt : rhs.val + rhs.val < p
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt h2lt] at hmod_eq; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
  exact decide_eq_true heq

/-- Modular addition on `Fin p`. -/
def finModAdd {p : Nat} (hp : 0 < p) (x y : Fin p) : Fin p :=
  ⟨(x.val + y.val) % p, Nat.mod_lt _ hp⟩

/-- Modular negation on `Fin p`. -/
def finModNeg {p : Nat} (hp : 0 < p) (x : Fin p) : Fin p :=
  ⟨(p - x.val) % p, Nat.mod_lt _ hp⟩

private theorem finSumNat_three_eq {p : Nat} (t : Fin 3 → Fin p) :
    finSumNat t = (t 0).val + (t 1).val + (t 2).val := by
  have hfr : List.finRange 3 = [0, 1, 2] := by decide
  rw [finSumNat, hfr]
  simp [Nat.add_assoc]

private theorem finModAdd_finModNeg {p : Nat} (hp : 0 < p) (x : Fin p) :
    ((x.val + (finModNeg hp x).val) % p) = 0 := by
  dsimp only [finModNeg]
  rw [Nat.add_mod_mod]
  have hx : x.val ≤ p := Nat.le_of_lt x.isLt
  have heq : x.val + (p - x.val) = p := by omega
  rw [heq, Nat.mod_self]

/-- **No Near-Unanimity Polymorphism for `k`-LIN (`linTemplate_no_nearUnanimity`):**
For every `2 ≤ p`, `3 ≤ k`, and every arity `m`, `linTemplate p k` admits NO `m`-ary
near-unanimity polymorphism (in particular no majority polymorphism). -/
theorem linTemplate_no_nearUnanimity {p k : Nat} (hp : 2 ≤ p) (hk : 3 ≤ k) (m : Nat) :
    ¬ HasNearUnanimity m (linTemplate p k) := by
  rintro ⟨f, hnu, hpoly⟩
  have hp0 : 0 < p := by omega
  let z0 : Fin p := ⟨0, hp0⟩
  let z1 : Fin p := ⟨1, by omega⟩
  let R0 : RelSymbol p := linRel p 3 z0
  have hR0 : R0 ∈ (linTemplate p k).rels := linRel_mem_linTemplate hk z0
  have hpres := hpoly R0 hR0
  have hf0 : f (fun _ => z0) = z0 := hnu.idempotent z0
  have hf1 : f (fun _ => z1) = z1 := hnu.idempotent z1
  have hneg : ∀ a : Fin m → Fin p,
      ((f a).val + (f (fun j => finModNeg hp0 (a j))).val) % p = 0 := by
    intro a
    let M : Fin m → Fin 3 → Fin p := fun j i =>
      match i.val with
      | 0 => a j
      | 1 => z0
      | _ => finModNeg hp0 (a j)
    have hM : ∀ j : Fin m, R0.holds (M j) = true := by
      intro j
      dsimp only [R0, linRel]
      rw [finSumNat_three_eq]
      have h0 := finModAdd_finModNeg hp0 (a j)
      simpa [M, z0] using h0
    have hr : finSumNat (fun i => f (fun j => M j i)) % p = z0.val :=
      of_decide_eq_true (hpres M hM)
    rw [finSumNat_three_eq] at hr
    have hmid : f (fun j => M j 1) = z0 := hf0
    have hleft : (fun j => M j 0) = a := rfl
    have hright : (fun j => M j 2) = (fun j => finModNeg hp0 (a j)) := rfl
    rw [hleft, hmid, hright] at hr
    simpa [z0] using hr
  have hadd : ∀ a b : Fin m → Fin p,
      (f (fun j => finModAdd hp0 (a j) (b j))).val = ((f a).val + (f b).val) % p := by
    intro a b
    let c : Fin m → Fin p := fun j => finModAdd hp0 (a j) (b j)
    let M : Fin m → Fin 3 → Fin p := fun j i =>
      match i.val with
      | 0 => a j
      | 1 => b j
      | _ => finModNeg hp0 (c j)
    have hM : ∀ j : Fin m, R0.holds (M j) = true := by
      intro j
      dsimp only [R0, linRel]
      rw [finSumNat_three_eq]
      have hcj := finModAdd_finModNeg hp0 (c j)
      have hsum_eq : (M j 0).val + (M j 1).val + (M j 2).val =
          (a j).val + (b j).val + (p - ((a j).val + (b j).val) % p) % p := rfl
      rw [hsum_eq]
      have heq : ((a j).val + (b j).val + (p - ((a j).val + (b j).val) % p) % p) % p =
          (((a j).val + (b j).val) % p + (p - ((a j).val + (b j).val) % p) % p) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact decide_eq_true (heq.trans hcj)
    have hr : finSumNat (fun i => f (fun j => M j i)) % p = z0.val :=
      of_decide_eq_true (hpres M hM)
    rw [finSumNat_three_eq] at hr
    have h0 : (fun j => M j 0) = a := rfl
    have h1 : (fun j => M j 1) = b := rfl
    have h2 : (fun j => M j 2) = (fun j => finModNeg hp0 (c j)) := rfl
    rw [h0, h1, h2] at hr
    have hnc := hneg c
    let s1 := (f c).val
    let s2 := ((f a).val + (f b).val) % p
    let s3 := (f (fun j => finModNeg hp0 (c j))).val
    have hfc_lt : s1 < p := (f c).isLt
    have hfn_lt : s3 < p := (f (fun j => finModNeg hp0 (c j))).isLt
    have hab_lt : s2 < p := Nat.mod_lt _ hp0
    have hnc' : (s1 + s3) % p = 0 := hnc
    have hhr : (s2 + s3) % p = 0 := by
      dsimp only [s2, s3]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      simpa [z0] using hr
    change s1 = s2
    by_cases hlt1 : s1 + s3 < p
    · have hz1 : s1 + s3 = 0 := by rwa [Nat.mod_eq_of_lt hlt1] at hnc'
      have hfn0 : s3 = 0 := by omega
      rw [hfn0, Nat.add_zero, Nat.mod_eq_of_lt hab_lt] at hhr
      omega
    · have hs1 : s1 + s3 = p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hnc'
        omega
      by_cases hlt2 : s2 + s3 < p
      · rw [Nat.mod_eq_of_lt hlt2] at hhr; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hhr; omega
  have hpref : ∀ t : Nat, t ≤ m →
      f (fun j : Fin m => if j.val < t then z1 else z0) = z0 := by
    intro t
    induction t with
    | zero =>
        intro _
        simpa using hf0
    | succ t ih =>
        intro htm
        let idx : Fin m := ⟨t, htm⟩
        let a : Fin m → Fin p := fun j => if j.val < t then z1 else z0
        let b : Fin m → Fin p := fun j => if j = idx then z1 else z0
        have heq_ab : (fun j : Fin m => if j.val < t + 1 then z1 else z0) =
            (fun j => finModAdd hp0 (a j) (b j)) := by
          funext j
          apply Fin.ext
          dsimp only [a, b, finModAdd, idx, z0, z1]
          by_cases hjt : j.val < t
          · have hne : j ≠ ⟨t, htm⟩ := fun h => by
              have hv := congrArg Fin.val h; dsimp only at hv; omega
            have hlt1 : j.val < t + 1 := by omega
            simp [hjt, hne, hlt1, Nat.mod_eq_of_lt (by omega : 1 < p)]
          · by_cases hje : j = ⟨t, htm⟩
            · have hlt1 : j.val < t + 1 := by rw [hje]; dsimp only; omega
              simp [hjt, hje, hlt1, Nat.mod_eq_of_lt (by omega : 1 < p)]
            · have hne_v : j.val ≠ t := fun h => hje (Fin.ext h)
              have hnot1 : ¬ (j.val < t + 1) := by omega
              simp [hjt, hje, hnot1]
        rw [heq_ab]
        apply Fin.ext
        rw [hadd a b, ih (Nat.le_of_succ_le htm)]
        have hfb : f b = z0 := hnu.2 z0 z1 idx
        rw [hfb]
        simp [z0]
  have hall : f (fun _ => z1) = z0 := by
    have h := hpref m (Nat.le_refl m)
    have hfun : (fun _ : Fin m => z1) = (fun j : Fin m => if j.val < m then z1 else z0) := by
      funext j; simp [j.isLt]
    rw [hfun]
    exact h
  rw [hf1] at hall
  have h10 : (1 : Nat) = 0 := congrArg Fin.val hall
  omega

/-- `linTemplate p k` (`2 ≤ p`, `3 ≤ k`) admits no majority polymorphism. -/
theorem linTemplate_no_majority {p k : Nat} (hp : 2 ≤ p) (hk : 3 ≤ k) :
    ¬ HasMajority (linTemplate p k) := by
  rw [hasMajority_iff_hasNearUnanimity_three]
  exact linTemplate_no_nearUnanimity hp hk 3

/-- `linTemplate p k` (`2 ≤ p`, `3 ≤ k`) admits no semilattice polymorphism. -/
theorem linTemplate_no_semilattice {p k : Nat} (hp : 2 ≤ p) (hk : 3 ≤ k) :
    ¬ HasSemilattice (linTemplate p k) := by
  rintro ⟨op, ⟨hassoc, hcomm, hidem⟩, hpoly⟩
  have hp0 : 0 < p := by omega
  let z0 : Fin p := ⟨0, hp0⟩
  let z1 : Fin p := ⟨1, by omega⟩
  let R1 : RelSymbol p := linRel p 3 z1
  have hR1 : R1 ∈ (linTemplate p k).rels := linRel_mem_linTemplate hk z1
  let c := op z0 z1
  have hc0 : op c z0 = c := by
    dsimp only [c]; rw [hcomm z0 z1, hassoc, hcomm z0 z0, hidem, hcomm z1 z0]
  have hc1 : op c z1 = c := by
    dsimp only [c]; rw [hassoc, hidem]
  -- Apply `op` to `(1, 0, 0)` and `(0, 1, 0)` in `x + y + z ≡ 1 (mod p)` → `(c, c, 0) ∈ R1`
  let M₁ : Fin 2 → Fin 3 → Fin p := fun j i =>
    match j.val, i.val with
    | 0, 0 => z1 | 0, 1 => z0 | 0, _ => z0
    | _, 0 => z0 | _, 1 => z1 | _, _ => z0
  have hM₁ : ∀ j : Fin 2, R1.holds (M₁ j) = true := by
    intro j
    dsimp only [R1, linRel]
    rw [finSumNat_three_eq]
    fin_cases j <;> simp [M₁, z0, z1, Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hr₁ : finSumNat (fun i : Fin 3 => op (M₁ 0 i) (M₁ 1 i)) % p = z1.val :=
    of_decide_eq_true (hpoly R1 hR1 M₁ hM₁)
  rw [finSumNat_three_eq] at hr₁
  have hm1_0 : op (M₁ 0 0) (M₁ 1 0) = c := hcomm z1 z0
  have hm1_1 : op (M₁ 0 1) (M₁ 1 1) = c := rfl
  have hm1_2 : op (M₁ 0 2) (M₁ 1 2) = z0 := hidem z0
  rw [hm1_0, hm1_1, hm1_2] at hr₁
  have h2c : (c.val + c.val) % p = 1 := by simpa [z0, z1] using hr₁
  -- Apply `op` to `(c, c, 0) ∈ R1` and `(0, 0, 1) ∈ R1` → `(c, c, c) ∈ R1`, so `3 * c ≡ 1 (mod p)`
  let M₂ : Fin 2 → Fin 3 → Fin p := fun j i =>
    match j.val, i.val with
    | 0, 0 => c  | 0, 1 => c  | 0, _ => z0
    | _, 0 => z0 | _, 1 => z0 | _, _ => z1
  have hM₂ : ∀ j : Fin 2, R1.holds (M₂ j) = true := by
    intro j
    dsimp only [R1, linRel]
    rw [finSumNat_three_eq]
    fin_cases j
    · simp [M₂, z0, z1, h2c]
    · simp [M₂, z0, z1, Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hr₂ : finSumNat (fun i : Fin 3 => op (M₂ 0 i) (M₂ 1 i)) % p = z1.val :=
    of_decide_eq_true (hpoly R1 hR1 M₂ hM₂)
  rw [finSumNat_three_eq] at hr₂
  have hm2_0 : op (M₂ 0 0) (M₂ 1 0) = c := hc0
  have hm2_1 : op (M₂ 0 1) (M₂ 1 1) = c := hc0
  have hm2_2 : op (M₂ 0 2) (M₂ 1 2) = c := rfl
  rw [hm2_0, hm2_1, hm2_2] at hr₂
  have h3c : ((c.val + c.val) % p + c.val) % p = 1 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simpa [z1] using hr₂
  rw [h2c] at h3c
  -- `(1 + c.val) % p = 1` with `c.val < p` forces `c.val = 0`, contradicting `(0 + 0) % p = 1`
  have hc_lt : c.val < p := c.isLt
  have hc_zero : c.val = 0 := by
    by_cases hlt : 1 + c.val < p
    · rw [Nat.mod_eq_of_lt hlt] at h3c; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h3c; omega
  rw [hc_zero] at h2c
  simp at h2c

/-- The Boolean `1-in-3 SAT` relation `R_{1/3}(x, y, z) ↔ x + y + z = 1`. -/
def oneInThreeRel : RelSymbol 2 where
  arity := 3
  holds := fun t => decide ((t 0).val + (t 1).val + (t 2).val = 1)

/-- The `1-in-3 SAT` constraint template (a single ternary relation `oneInThreeRel`). -/
def oneInThreeTemplate : RelTemplate 2 where
  rels := [oneInThreeRel]

/-- `oneInThreeTemplate` admits no semilattice polymorphism. -/
theorem oneInThreeTemplate_no_semilattice : ¬ HasSemilattice oneInThreeTemplate := by
  rintro ⟨op, ⟨_, hcomm, hidem⟩, hpoly⟩
  have hpres := hpoly oneInThreeRel List.mem_cons_self
  let M : Fin 2 → Fin 3 → Fin 2 := fun j i =>
    match j.val, i.val with
    | 0, 0 => fin2One  | 0, 1 => fin2Zero | 0, _ => fin2Zero
    | _, 0 => fin2Zero | _, 1 => fin2One  | _, _ => fin2Zero
  have hM : ∀ j : Fin 2, oneInThreeRel.holds (M j) = true := fun j => by
    fin_cases j <;> decide
  have hres := of_decide_eq_true (hpres M hM)
  have h0 : op (M 0 0) (M 1 0) = op fin2Zero fin2One := hcomm fin2One fin2Zero
  have h1 : op (M 0 1) (M 1 1) = op fin2Zero fin2One := rfl
  have h2 : op (M 0 2) (M 1 2) = fin2Zero := hidem fin2Zero
  dsimp only [oneInThreeRel] at hres
  rw [h0, h1, h2] at hres
  simp only [fin2Zero] at hres
  omega

/-- `oneInThreeTemplate` admits no majority polymorphism. -/
theorem oneInThreeTemplate_no_majority : ¬ HasMajority oneInThreeTemplate := by
  rintro ⟨f, hm, hpoly⟩
  have hpres := hpoly oneInThreeRel List.mem_cons_self
  let M : Fin 3 → Fin 3 → Fin 2 := fun j i =>
    match j.val, i.val with
    | 0, 0 => fin2One  | 0, 1 => fin2Zero | 0, _ => fin2Zero
    | 1, 0 => fin2Zero | 1, 1 => fin2One  | 1, _ => fin2Zero
    | _, 0 => fin2Zero | _, 1 => fin2Zero | _, _ => fin2One
  have hM : ∀ j : Fin 3, oneInThreeRel.holds (M j) = true := fun j => by
    fin_cases j <;> decide
  have hres := of_decide_eq_true (hpres M hM)
  have hc0 : f (fun j => M j 0) = fin2Zero := by
    have heq : (fun j : Fin 3 => M j 0) = (fun j => if j.val = 0 then fin2One else fin2Zero) := by
      funext j; fin_cases j <;> rfl
    rw [heq]; exact (hm fin2Zero fin2One).1
  have hc1 : f (fun j => M j 1) = fin2Zero := by
    have heq : (fun j : Fin 3 => M j 1) = (fun j => if j.val = 1 then fin2One else fin2Zero) := by
      funext j; fin_cases j <;> rfl
    rw [heq]; exact (hm fin2Zero fin2One).2.1
  have hc2 : f (fun j => M j 2) = fin2Zero := by
    have heq : (fun j : Fin 3 => M j 2) = (fun j => if j.val = 2 then fin2One else fin2Zero) := by
      funext j; fin_cases j <;> rfl
    rw [heq]; exact (hm fin2Zero fin2One).2.2
  dsimp only [oneInThreeRel] at hres
  rw [hc0, hc1, hc2] at hres
  simp [fin2Zero] at hres

/-- `oneInThreeTemplate` admits no Maltsev polymorphism. -/
theorem oneInThreeTemplate_no_maltsev : ¬ HasMaltsev oneInThreeTemplate := by
  rintro ⟨m, hm, hpoly⟩
  have hpres := hpoly oneInThreeRel List.mem_cons_self
  let M : Fin 3 → Fin 3 → Fin 2 := fun j i =>
    match j.val, i.val with
    | 0, 0 => fin2One  | 0, 1 => fin2Zero | 0, _ => fin2Zero
    | 1, 0 => fin2Zero | 1, 1 => fin2Zero | 1, _ => fin2One
    | _, 0 => fin2Zero | _, 1 => fin2One  | _, _ => fin2Zero
  have hM : ∀ j : Fin 3, oneInThreeRel.holds (M j) = true := fun j => by
    fin_cases j <;> decide
  have hres := of_decide_eq_true (hpres M hM)
  dsimp only [oneInThreeRel] at hres
  have hc0 : m (M 0 0) (M 1 0) (M 2 0) = fin2One := (hm fin2One fin2Zero).1
  have hc1 : m (M 0 1) (M 1 1) (M 2 1) = fin2One := (hm fin2Zero fin2One).2
  rw [hc0, hc1] at hres
  simp only [fin2One] at hres
  omega

/-- Boolean `3-SAT` template containing all `8` ternary clauses `(±x ∨ ±y ∨ ±z)`. -/
def threeSatTemplate : RelTemplate 2 where
  rels :=
    (allFinTuples 3 2).map fun forb =>
      ⟨3, fun t => decide (t 0 ≠ forb 0 ∨ t 1 ≠ forb 1 ∨ t 2 ≠ forb 2)⟩

/-- `threeSatTemplate` admits no semilattice polymorphism. -/
theorem threeSatTemplate_no_semilattice : ¬ HasSemilattice threeSatTemplate := by
  rintro ⟨op, ⟨_, hcomm, hidem⟩, hpoly⟩
  let Rpos : RelSymbol 2 := ⟨3, fun t => decide (t 0 ≠ fin2Zero ∨ t 1 ≠ fin2Zero ∨ t 2 ≠ fin2Zero)⟩
  let Rneg : RelSymbol 2 := ⟨3, fun t => decide (t 0 ≠ fin2One ∨ t 1 ≠ fin2One ∨ t 2 ≠ fin2One)⟩
  have hRpos : Rpos ∈ threeSatTemplate.rels :=
    List.mem_map.mpr ⟨fun _ => fin2Zero, mem_allFinTuples _, rfl⟩
  have hRneg : Rneg ∈ threeSatTemplate.rels :=
    List.mem_map.mpr ⟨fun _ => fin2One, mem_allFinTuples _, rfl⟩
  have hcases : (op fin2Zero fin2One).val = 0 ∨ (op fin2Zero fin2One).val = 1 := by
    have hlt := (op fin2Zero fin2One).isLt; omega
  rcases hcases with h0 | h1
  · have hop01 : op fin2Zero fin2One = fin2Zero := Fin.ext h0
    have hop10 : op fin2One fin2Zero = fin2Zero := by rw [hcomm]; exact hop01
    let M : Fin 2 → Fin 3 → Fin 2 := fun j i =>
      match j.val, i.val with
      | 0, 0 => fin2One  | 0, 1 => fin2Zero | 0, _ => fin2Zero
      | _, 0 => fin2Zero | _, 1 => fin2One  | _, _ => fin2Zero
    have hM : ∀ j : Fin 2, Rpos.holds (M j) = true := fun j => by
      fin_cases j <;> decide
    have hres := of_decide_eq_true (hpoly Rpos hRpos M hM)
    have hc0 : op (M 0 0) (M 1 0) = fin2Zero := hop10
    have hc1 : op (M 0 1) (M 1 1) = fin2Zero := hop01
    have hc2 : op (M 0 2) (M 1 2) = fin2Zero := hidem fin2Zero
    dsimp only [Rpos] at hres
    rw [hc0, hc1, hc2] at hres
    simp at hres
  · have hop01 : op fin2Zero fin2One = fin2One := Fin.ext h1
    have hop10 : op fin2One fin2Zero = fin2One := by rw [hcomm]; exact hop01
    let M : Fin 2 → Fin 3 → Fin 2 := fun j i =>
      match j.val, i.val with
      | 0, 0 => fin2Zero | 0, 1 => fin2One  | 0, _ => fin2One
      | _, 0 => fin2One  | _, 1 => fin2Zero | _, _ => fin2One
    have hM : ∀ j : Fin 2, Rneg.holds (M j) = true := fun j => by
      fin_cases j <;> decide
    have hres := of_decide_eq_true (hpoly Rneg hRneg M hM)
    have hc0 : op (M 0 0) (M 1 0) = fin2One := hop01
    have hc1 : op (M 0 1) (M 1 1) = fin2One := hop10
    have hc2 : op (M 0 2) (M 1 2) = fin2One := hidem fin2One
    dsimp only [Rneg] at hres
    rw [hc0, hc1, hc2] at hres
    simp at hres

/-- `threeSatTemplate` admits no majority polymorphism. -/
theorem threeSatTemplate_no_majority : ¬ HasMajority threeSatTemplate := by
  rintro ⟨f, hm, hpoly⟩
  let Rpos : RelSymbol 2 := ⟨3, fun t => decide (t 0 ≠ fin2Zero ∨ t 1 ≠ fin2Zero ∨ t 2 ≠ fin2Zero)⟩
  have hRpos : Rpos ∈ threeSatTemplate.rels :=
    List.mem_map.mpr ⟨fun _ => fin2Zero, mem_allFinTuples _, rfl⟩
  let M : Fin 3 → Fin 3 → Fin 2 := fun j i =>
    match j.val, i.val with
    | 0, 0 => fin2One  | 0, 1 => fin2Zero | 0, _ => fin2Zero
    | 1, 0 => fin2Zero | 1, 1 => fin2One  | 1, _ => fin2Zero
    | _, 0 => fin2Zero | _, 1 => fin2Zero | _, _ => fin2One
  have hM : ∀ j : Fin 3, Rpos.holds (M j) = true := fun j => by
    fin_cases j <;> decide
  have hres := of_decide_eq_true (hpoly Rpos hRpos M hM)
  have hc0 : f (fun j => M j 0) = fin2Zero := by
    have heq : (fun j : Fin 3 => M j 0) = (fun j => if j.val = 0 then fin2One else fin2Zero) := by
      funext j; fin_cases j <;> rfl
    rw [heq]; exact (hm fin2Zero fin2One).1
  have hc1 : f (fun j => M j 1) = fin2Zero := by
    have heq : (fun j : Fin 3 => M j 1) = (fun j => if j.val = 1 then fin2One else fin2Zero) := by
      funext j; fin_cases j <;> rfl
    rw [heq]; exact (hm fin2Zero fin2One).2.1
  have hc2 : f (fun j => M j 2) = fin2Zero := by
    have heq : (fun j : Fin 3 => M j 2) = (fun j => if j.val = 2 then fin2One else fin2Zero) := by
      funext j; fin_cases j <;> rfl
    rw [heq]; exact (hm fin2Zero fin2One).2.2
  dsimp only [Rpos] at hres
  rw [hc0, hc1, hc2] at hres
  simp at hres

/-- `threeSatTemplate` admits no Maltsev polymorphism. -/
theorem threeSatTemplate_no_maltsev : ¬ HasMaltsev threeSatTemplate := by
  rintro ⟨m, hm, hpoly⟩
  let Rpos : RelSymbol 2 := ⟨3, fun t => decide (t 0 ≠ fin2Zero ∨ t 1 ≠ fin2Zero ∨ t 2 ≠ fin2Zero)⟩
  have hRpos : Rpos ∈ threeSatTemplate.rels :=
    List.mem_map.mpr ⟨fun _ => fin2Zero, mem_allFinTuples _, rfl⟩
  let M : Fin 3 → Fin 3 → Fin 2 := fun j i =>
    match j.val, i.val with
    | 0, 0 => fin2Zero | 0, 1 => fin2One  | 0, _ => fin2Zero
    | 1, 0 => fin2One  | 1, 1 => fin2One  | 1, _ => fin2Zero
    | _, 0 => fin2One  | _, 1 => fin2Zero | _, _ => fin2Zero
  have hM : ∀ j : Fin 3, Rpos.holds (M j) = true := fun j => by
    fin_cases j <;> decide
  have hres := of_decide_eq_true (hpoly Rpos hRpos M hM)
  dsimp only [Rpos] at hres
  have hc0 : m (M 0 0) (M 1 0) (M 2 0) = fin2Zero := (hm fin2Zero fin2One).1
  have hc1 : m (M 0 1) (M 1 1) (M 2 1) = fin2Zero := (hm fin2One fin2Zero).2
  have hc2 : m (M 0 2) (M 1 2) (M 2 2) = fin2Zero := (hm fin2Zero fin2Zero).1
  rw [hc0, hc1, hc2] at hres
  simp at hres

/-! ## Section 4: Primitive-Positive Definitions, Gadget Reductions, & `DAGRes` Transfer -/

/-- Concatenate an `r`-tuple `x` and an `e`-tuple `y` into an `(r + e)`-tuple. -/
def finAppend {r e : Nat} {α : Type} (x : Fin r → α) (y : Fin e → α) : Fin (r + e) → α :=
  fun i => if h : i.val < r then x ⟨i.val, h⟩ else y ⟨i.val - r, by omega⟩

/-- Left projection of `finAppend`. -/
@[simp] theorem finAppend_left {r e : Nat} {α : Type} (x : Fin r → α) (y : Fin e → α)
    (i : Fin r) : finAppend x y ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right r e)⟩ = x i := by
  simp [finAppend, i.isLt]

/-- Right projection of `finAppend`. -/
@[simp] theorem finAppend_right {r e : Nat} {α : Type} (x : Fin r → α) (y : Fin e → α)
    (j : Fin e) : finAppend x y ⟨r + j.val, Nat.add_lt_add_left j.isLt r⟩ = y j := by
  have hnot : ¬ (r + j.val < r) := by omega
  simp [finAppend, hnot]

/-- A primitive-positive definition (`∃ y₁ ... y_e, body(x, y)`) of relation `R` from `Γ₂`. -/
structure PPDef {d : Nat} (Γ₂ : RelTemplate d) (R : RelSymbol d) where
  exCount : Nat
  body : CSPInstance Γ₂ (R.arity + exCount)
  spec : ∀ x : Fin R.arity → Fin d,
    R.holds x = true ↔ ∃ y : Fin exCount → Fin d, body.eval (finAppend x y) = true

/-- A primitive-positive definition of every relation in `Γ₁` from `Γ₂`, with explicit uniform
existential-variable and gadget-size bounds `maxExCount` and `maxBodyLen`. -/
structure PPDefTemplate {d : Nat} (Γ₁ Γ₂ : RelTemplate d) where
  defOf : (R : RelSymbol d) → R ∈ Γ₁.rels → PPDef Γ₂ R
  maxExCount : Nat
  exCount_le : ∀ (R : RelSymbol d) (hR : R ∈ Γ₁.rels), (defOf R hR).exCount ≤ maxExCount
  maxBodyLen : Nat
  bodyLen_le : ∀ (R : RelSymbol d) (hR : R ∈ Γ₁.rels),
    (defOf R hR).body.constraints.length ≤ maxBodyLen

/-- **Algebraic Invariance under Primitive-Positive Definitions (`ppDef_preserves_polymorphism`):**
If `Γ₁` is pp-definable from `Γ₂`, then every polymorphism of `Γ₂` is also a polymorphism of `Γ₁`. -/
theorem ppDef_preserves_polymorphism {d k : Nat} {Γ₁ Γ₂ : RelTemplate d}
    (D : PPDefTemplate Γ₁ Γ₂) {f : (Fin k → Fin d) → Fin d}
    (hf : IsPolymorphism Γ₂ f) : IsPolymorphism Γ₁ f := by
  intro R hR M hM
  let pp := D.defOf R hR
  have hex : ∀ j : Fin k, ∃ y : Fin pp.exCount → Fin d,
      pp.body.eval (finAppend (M j) y) = true := fun j => (pp.spec (M j)).mp (hM j)
  choose Y hY using hex
  rw [pp.spec]
  refine ⟨fun u => f (fun j => Y j u), (CSPInstance.eval_eq_true_iff _ _).mpr fun con hcon => ?_⟩
  have hcon_j : ∀ j : Fin k, con.rel.holds (fun i => finAppend (M j) (Y j) (con.scope i)) = true :=
    fun j => (CSPInstance.eval_eq_true_iff _ _).mp (hY j) con hcon
  have hpres := hf con.rel con.rel_mem (fun j i => finAppend (M j) (Y j) (con.scope i)) hcon_j
  dsimp only [CSPConstraint.satisfiedBy]
  have hfun : (fun i => finAppend (fun i => f (fun j => M j i))
      (fun u => f (fun j => Y j u)) (con.scope i)) =
      (fun i => f (fun j => finAppend (M j) (Y j) (con.scope i))) := by
    funext i
    dsimp only [finAppend]
    split_ifs <;> rfl
  rw [hfun]
  exact hpres

/-- Embed an original variable `v : Fin n` into the `ppReduce` variable space. -/
def ppOrigVar {n m E : Nat} (v : Fin n) : Fin (n + m * E) :=
  ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n (m * E))⟩

/-- Auxiliary variable `(idx, j)` allocated to the `idx`-th constraint gadget in `ppReduce`. -/
def ppAuxVar {n m E : Nat} (idx : Fin m) (j : Fin E) : Fin (n + m * E) :=
  ⟨n + idx.val * E + j.val, by
    have hi : idx.val + 1 ≤ m := idx.isLt
    have hj : j.val < E := j.isLt
    calc n + idx.val * E + j.val < n + idx.val * E + E := Nat.add_lt_add_left hj _
      _ = n + (idx.val + 1) * E := by rw [Nat.add_assoc, Nat.add_mul, Nat.one_mul]
      _ ≤ n + m * E := Nat.add_le_add_left (Nat.mul_le_mul_right E hi) n⟩

/-- Map a gadget variable `u : Fin (c.rel.arity + e)` into `Fin (n + m * E)`. -/
def ppSubstVar {d n m E : Nat} {Γ₁ : RelTemplate d}
    (c : CSPConstraint Γ₁ n) (idx : Fin m) (e : Nat) (he : e ≤ E)
    (u : Fin (c.rel.arity + e)) : Fin (n + m * E) :=
  if h : u.val < c.rel.arity then
    ppOrigVar (c.scope ⟨u.val, h⟩)
  else
    ppAuxVar idx ⟨u.val - c.rel.arity, by omega⟩

/-- Instantiate all gadget constraints for the `idx`-th constraint of `I`. -/
def ppGadgetConstraints {d n : Nat} {Γ₁ Γ₂ : RelTemplate d}
    (D : PPDefTemplate Γ₁ Γ₂) (I : CSPInstance Γ₁ n)
    (idx : Fin I.constraints.length) :
    List (CSPConstraint Γ₂ (n + I.constraints.length * D.maxExCount)) :=
  let c := I.constraints[idx.val]
  let pp := D.defOf c.rel c.rel_mem
  let he := D.exCount_le c.rel c.rel_mem
  pp.body.constraints.map fun g =>
    { rel := g.rel
      rel_mem := g.rel_mem
      scope := fun i => ppSubstVar c idx pp.exCount he (g.scope i) }

/-- **Primitive-Positive Gadget Reduction (`ppReduce`):**
Compiles any `I : CSPInstance Γ₁ n` into a `Γ₂`-instance on `n + |I| * D.maxExCount` variables
by replacing each constraint with its fresh `PPDef` gadget. -/
def ppReduce {d n : Nat} {Γ₁ Γ₂ : RelTemplate d}
    (D : PPDefTemplate Γ₁ Γ₂) (I : CSPInstance Γ₁ n) :
    CSPInstance Γ₂ (n + I.constraints.length * D.maxExCount) where
  constraints := (List.finRange I.constraints.length).flatMap (ppGadgetConstraints D I)

/-- Linear constraint-count bound for `ppReduce D I`. -/
theorem ppReduce_constraints_length_le {d n : Nat} {Γ₁ Γ₂ : RelTemplate d}
    (D : PPDefTemplate Γ₁ Γ₂) (I : CSPInstance Γ₁ n) :
    (ppReduce D I).constraints.length ≤ I.constraints.length * D.maxBodyLen := by
  dsimp only [ppReduce]
  have hgo : ∀ (xs : List (Fin I.constraints.length)),
      (xs.flatMap (ppGadgetConstraints D I)).length ≤ xs.length * D.maxBodyLen := by
    intro xs
    induction xs with
    | nil => simp
    | cons idx rest ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have hlen : (ppGadgetConstraints D I idx).length ≤ D.maxBodyLen := by
          dsimp only [ppGadgetConstraints]
          rw [List.length_map]
          exact D.bodyLen_le _ _
        omega
  have h := hgo (List.finRange I.constraints.length)
  rwa [List.length_finRange] at h

/-- **Exact Equisatisfiability of `ppReduce` (`ppReduce_sat_iff`):**
For `0 < d`, `CSPSat (ppReduce D I) ↔ CSPSat I`. -/
theorem ppReduce_sat_iff {d n : Nat} {Γ₁ Γ₂ : RelTemplate d}
    (hd : 0 < d) (D : PPDefTemplate Γ₁ Γ₂) (I : CSPInstance Γ₁ n) :
    CSPSat (ppReduce D I) ↔ CSPSat I := by
  constructor
  · rintro ⟨ψ, hψ⟩
    let φ : Fin n → Fin d := fun v => ψ (ppOrigVar v)
    refine ⟨φ, (CSPInstance.eval_eq_true_iff I φ).mpr fun c hc => ?_⟩
    obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hc
    subst hk_eq
    let idx : Fin I.constraints.length := ⟨k, hk_lt⟩
    let c₀ := I.constraints[idx.val]
    let pp := D.defOf c₀.rel c₀.rel_mem
    have he := D.exCount_le c₀.rel c₀.rel_mem
    change c₀.rel.holds (fun i => φ (c₀.scope i)) = true
    rw [pp.spec]
    refine ⟨fun j => ψ (ppAuxVar idx ⟨j.val, Nat.lt_of_lt_of_le j.isLt he⟩),
      (CSPInstance.eval_eq_true_iff _ _).mpr fun g hg => ?_⟩
    let g_red : CSPConstraint Γ₂ (n + I.constraints.length * D.maxExCount) :=
      { rel := g.rel
        rel_mem := g.rel_mem
        scope := fun i => ppSubstVar c₀ idx pp.exCount he (g.scope i) }
    have hg_in : g_red ∈ (ppReduce D I).constraints :=
      List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, List.mem_map.mpr ⟨g, hg, rfl⟩⟩
    have hsat := (CSPInstance.eval_eq_true_iff _ _).mp hψ g_red hg_in
    dsimp only [CSPConstraint.satisfiedBy, g_red] at hsat ⊢
    have hfun : (fun i => finAppend (fun i => φ (c₀.scope i))
        (fun j => ψ (ppAuxVar idx ⟨j.val, Nat.lt_of_lt_of_le j.isLt he⟩)) (g.scope i)) =
        (fun i => ψ (ppSubstVar c₀ idx pp.exCount he (g.scope i))) := by
      funext i
      dsimp only [finAppend, ppSubstVar, φ]
      split_ifs <;> rfl
    rw [hfun]
    exact hsat
  · rintro ⟨φ, hφ⟩
    have hsat_each : ∀ idx : Fin I.constraints.length,
        let c := I.constraints[idx.val]
        ∃ y : Fin (D.defOf c.rel c.rel_mem).exCount → Fin d,
          (D.defOf c.rel c.rel_mem).body.eval (finAppend (fun i => φ (c.scope i)) y) = true := by
      intro idx
      let c := I.constraints[idx.val]
      exact ((D.defOf c.rel c.rel_mem).spec (fun i => φ (c.scope i))).mp
        ((CSPInstance.eval_eq_true_iff I φ).mp hφ c (List.getElem_mem idx.isLt))
    choose Y hY using hsat_each
    let Ypad : Fin I.constraints.length → Fin D.maxExCount → Fin d := fun idx j =>
      if hj : j.val < (D.defOf (I.constraints[idx.val]).rel
          (I.constraints[idx.val]).rel_mem).exCount then
        Y idx ⟨j.val, hj⟩
      else ⟨0, hd⟩
    let ψ : Fin (n + I.constraints.length * D.maxExCount) → Fin d := fun u =>
      if h : u.val < n then
        φ ⟨u.val, h⟩
      else if hE : 0 < D.maxExCount then
        let off := u.val - n
        let idxVal := off / D.maxExCount
        let jVal := off % D.maxExCount
        if hidx : idxVal < I.constraints.length then
          Ypad ⟨idxVal, hidx⟩ ⟨jVal, Nat.mod_lt off hE⟩
        else ⟨0, hd⟩
      else ⟨0, hd⟩
    refine ⟨ψ, (CSPInstance.eval_eq_true_iff _ _).mpr fun g hg => ?_⟩
    obtain ⟨idx, _, hg_gad⟩ := List.mem_flatMap.mp hg
    obtain ⟨g0, hg0_in, rfl⟩ := List.mem_map.mp hg_gad
    have hsat0 := (CSPInstance.eval_eq_true_iff _ _).mp (hY idx) g0 hg0_in
    dsimp only [CSPConstraint.satisfiedBy] at hsat0 ⊢
    have hfun : (fun i => ψ (ppSubstVar I.constraints[idx.val] idx
        (D.defOf I.constraints[idx.val].rel I.constraints[idx.val].rel_mem).exCount
        (D.exCount_le _ _) (g0.scope i))) =
        (fun i => finAppend (fun i => φ (I.constraints[idx.val].scope i)) (Y idx) (g0.scope i)) := by
      funext i
      dsimp only [ppSubstVar, finAppend]
      split_ifs with hu
      · dsimp only [ψ, ppOrigVar]
        have hlt : (I.constraints[idx.val].scope ⟨(g0.scope i).val, hu⟩).val < n :=
          (I.constraints[idx.val].scope ⟨(g0.scope i).val, hu⟩).isLt
        simp [hlt]
      · have hE : 0 < D.maxExCount := by
          have hlt := (g0.scope i).isLt
          have he := D.exCount_le (I.constraints[idx.val]).rel (I.constraints[idx.val]).rel_mem
          omega
        dsimp only [ψ, ppAuxVar]
        have hnotn :
            ¬ (n + idx.val * D.maxExCount + ((g0.scope i).val - I.constraints[idx.val].rel.arity) < n) := by
          omega
        have hj_lt : (g0.scope i).val - I.constraints[idx.val].rel.arity <
            (D.defOf (I.constraints[idx.val]).rel (I.constraints[idx.val]).rel_mem).exCount := by
          have hlt := (g0.scope i).isLt; omega
        have hj_ltE : (g0.scope i).val - I.constraints[idx.val].rel.arity < D.maxExCount :=
          Nat.lt_of_lt_of_le hj_lt (D.exCount_le _ _)
        have hoff : n + idx.val * D.maxExCount +
            ((g0.scope i).val - I.constraints[idx.val].rel.arity) - n =
            idx.val * D.maxExCount + ((g0.scope i).val - I.constraints[idx.val].rel.arity) := by omega
        have hdiv : (idx.val * D.maxExCount +
            ((g0.scope i).val - I.constraints[idx.val].rel.arity)) / D.maxExCount = idx.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hE, Nat.div_eq_of_lt hj_ltE, Nat.add_zero]
        have hmod : (idx.val * D.maxExCount +
            ((g0.scope i).val - I.constraints[idx.val].rel.arity)) % D.maxExCount =
            (g0.scope i).val - I.constraints[idx.val].rel.arity := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_ltE]
        simp only [hnotn, ↓reduceDIte, hE, hoff, hdiv, hmod, idx.isLt]
        dsimp only [Ypad]
        simp only [hj_lt, ↓reduceDIte]
    rw [hfun]
    exact hsat0

/-- Exact equi-unsatisfiability of `ppReduce`. -/
theorem ppReduce_unsat_iff {d n : Nat} {Γ₁ Γ₂ : RelTemplate d}
    (hd : 0 < d) (D : PPDefTemplate Γ₁ Γ₂) (I : CSPInstance Γ₁ n) :
    CSPUnsat (ppReduce D I) ↔ CSPUnsat I := by
  rw [cspUnsat_iff_not_cspSat, cspUnsat_iff_not_cspSat, ppReduce_sat_iff hd D I]

/-! ### Atserias–Ochremiak (*LICS* 2018 / *ToCL* 2019) `DAGRes` Simulation under `pp`-Definitions -/

/-- Lift an indicator variable of `cspToCNF I₁` into `cspToCNF (ppReduce D I₁)`. -/
def ppLiftVar {n m E d : Nat} (hd : 0 < d) (u : Fin (n * d)) : Fin ((n + m * E) * d) :=
  let va := decodeHomVar hd u
  cspVar (ppOrigVar (m := m) (E := E) va.1) va.2

/-- `ppLiftVar` maps `cspVar v a` to `cspVar (ppOrigVar v) a`. -/
@[simp] theorem ppLiftVar_cspVar {n m E d : Nat} (hd : 0 < d) (v : Fin n) (a : Fin d) :
    ppLiftVar (m := m) (E := E) hd (cspVar v a) = cspVar (ppOrigVar v) a := by
  dsimp only [ppLiftVar]
  rw [decodeHomVar_cspVar hd v a]

/-- Lift a literal from `cspToCNF I₁` into `cspToCNF (ppReduce D I₁)`. -/
def ppLiftLit {n m E d : Nat} (hd : 0 < d) (lt : Lit (n * d)) : Lit ((n + m * E) * d) :=
  ⟨ppLiftVar (m := m) (E := E) hd lt.var, lt.sign⟩

/-- Lift a clause from `cspToCNF I₁` into `cspToCNF (ppReduce D I₁)`. -/
def ppLiftClause {n m E d : Nat} (hd : 0 < d) (c : Clause (n * d)) : Clause ((n + m * E) * d) :=
  c.map (ppLiftLit (m := m) (E := E) hd)

/-- Lifting a clause never increases its literal width. -/
theorem clauseWidth_ppLiftClause_le {n m E d : Nat} (hd : 0 < d) (c : Clause (n * d)) :
    clauseWidth (ppLiftClause (m := m) (E := E) hd c) ≤ clauseWidth c := by
  have hsub : ∀ lt ∈ dedupLits (ppLiftClause (m := m) (E := E) hd c),
      lt ∈ (dedupLits c).map (ppLiftLit (m := m) (E := E) hd) := by
    intro lt hlt
    obtain ⟨lt₀, hlt₀, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hlt)
    exact List.mem_map.mpr ⟨lt₀, mem_dedupLits.mpr hlt₀, rfl⟩
  have hle := nodup_length_le_of_subset _ _ (nodup_dedupLits _) hsub
  simpa only [clauseWidth, List.length_map] using hle

private def shiftStep {N : Nat} (off : Nat) : DAGResStep N → DAGResStep N
  | .axiomClause c => .axiomClause c
  | .weaken i c => .weaken (off + i) c
  | .resolve v iL iR c => .resolve v (off + iL) (off + iR) c

private theorem shiftStep_clause {N : Nat} (off : Nat) (s : DAGResStep N) :
    (shiftStep off s).clause = s.clause := by
  cases s <;> rfl

private theorem dagStepsValid_append_local {N : Nat} {F : CNF N}
    (ss₁ ss₂ : List (DAGResStep N)) :
    ∀ (prev : List (Clause N)),
      dagStepsValid F prev (ss₁ ++ ss₂) =
        (dagStepsValid F prev ss₁ &&
          dagStepsValid F (prev ++ ss₁.map DAGResStep.clause) ss₂) := by
  induction ss₁ with
  | nil => intro prev; simp [dagStepsValid]
  | cons s rest ih =>
      intro prev
      simp only [List.cons_append, dagStepsValid, List.map_cons, ih, Bool.and_assoc,
        List.append_assoc, List.singleton_append, List.nil_append]

private theorem shiftStep_valid_local {N : Nat} {F : CNF N}
    {pref prev : List (Clause N)} {s : DAGResStep N}
    (hv : s.isValid F prev = true) :
    (shiftStep pref.length s).isValid F (pref ++ prev) = true := by
  cases s with
  | axiomClause c => exact hv
  | weaken i c =>
      dsimp only [DAGResStep.isValid] at hv
      cases hget : prev[i]? with
      | none => rw [hget] at hv; cases hv
      | some c₀ =>
          rw [hget] at hv
          dsimp only [shiftStep, DAGResStep.isValid]
          rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hget]
          exact hv
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hv
      cases hL : prev[iL]? with
      | none => rw [hL] at hv; cases hv
      | some cL =>
          cases hR : prev[iR]? with
          | none => rw [hL, hR] at hv; cases hv
          | some cR =>
              rw [hL, hR] at hv
              dsimp only [shiftStep, DAGResStep.isValid]
              rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hL,
                List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hR]
              exact hv

private theorem dagStepsValid_shift_local {N : Nat} {F : CNF N}
    (pref : List (Clause N)) (ss : List (DAGResStep N)) :
    ∀ {prev : List (Clause N)}, dagStepsValid F prev ss = true →
      dagStepsValid F (pref ++ prev) (ss.map (shiftStep pref.length)) = true := by
  induction ss with
  | nil => intro _ _; rfl
  | cons s rest ih =>
      intro prev hv
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, dagStepsValid, Bool.and_eq_true]
      refine ⟨shiftStep_valid_local hv.1, ?_⟩
      have h := ih hv.2
      rwa [← List.append_assoc, ← shiftStep_clause] at h

private theorem resolve_chain_domain {d N : Nat} {F : CNF N}
    (base : Clause N) (v_var : Fin d → Fin N) (W : Nat) (L : Nat) :
    ∀ (bs : List (Fin d)) (acc : List (DAGResStep N)) (hne : acc ≠ []),
      dagStepsValid F [] acc = true →
      (acc.getLast hne).clause = base ++ bs.map (fun b => ⟨v_var b, true⟩) →
      (∀ s ∈ acc, clauseWidth s.clause ≤ W) →
      (∀ b ∈ bs, ∃ sb : List (DAGResStep N),
        ∃ hne : sb ≠ [],
          dagStepsValid F [] sb = true ∧
          (sb.getLast hne).clause = base ++ [⟨v_var b, false⟩] ∧
          sb.length ≤ L ∧
          ∀ s ∈ sb, clauseWidth s.clause ≤ W) →
      (∀ bs_sub : List (Fin d), bs_sub.length ≤ bs.length →
        clauseWidth (base ++ bs_sub.map (fun b => ⟨v_var b, true⟩)) ≤ W) →
      ∃ out : List (DAGResStep N),
        ∃ hne : out ≠ [],
          dagStepsValid F [] out = true ∧
          (out.getLast hne).clause = base ∧
          out.length ≤ acc.length + bs.length * (L + 1) ∧
          ∀ s ∈ out, clauseWidth s.clause ≤ W := by
  intro bs
  induction bs with
  | nil =>
      intro acc hne hv hlast hw _ _
      exact ⟨acc, hne, hv, by simpa using hlast, by simp, hw⟩
  | cons b rest ih =>
      intro acc hne hv hlast hw hderiv hbw
      obtain ⟨sb, hne_sb, hvsb, hlast_sb, hlen_sb, hwsb⟩ := hderiv b List.mem_cons_self
      let sb_sh := sb.map (shiftStep acc.length)
      let iL := acc.length - 1
      let iR := acc.length + (sb.length - 1)
      let nextCl := base ++ rest.map (fun b' => ⟨v_var b', true⟩)
      let stepRes : DAGResStep N := .resolve (v_var b) iL iR nextCl
      let acc' := acc ++ sb_sh ++ [stepRes]
      have hne' : acc' ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hv_acc' : dagStepsValid F [] acc' = true := by
        rw [dagStepsValid_append_local, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · rw [dagStepsValid_append_local, Bool.and_eq_true]
          refine ⟨hv, ?_⟩
          rw [List.nil_append]
          have hsh := dagStepsValid_shift_local (acc.map DAGResStep.clause) sb (prev := []) hvsb
          rw [List.append_nil, List.length_map] at hsh
          exact hsh
        · dsimp only [dagStepsValid]
          rw [Bool.and_true, List.nil_append]
          let prev := (acc ++ sb_sh).map DAGResStep.clause
          change stepRes.isValid F prev = true
          have hposA : 0 < acc.length := List.length_pos_of_ne_nil hne
          have hposS : 0 < sb.length := List.length_pos_of_ne_nil hne_sb
          have hiL : iL < acc.length := Nat.sub_lt hposA Nat.one_pos
          have hiR_sub : sb.length - 1 < sb.length := Nat.sub_lt hposS Nat.one_pos
          have hgetL : prev[iL]? = some (base ++ (b :: rest).map (fun b' => ⟨v_var b', true⟩)) := by
            dsimp only [prev]
            rw [List.map_append, List.getElem?_append_left (by rw [List.length_map]; exact hiL),
              List.getElem?_map, List.getElem?_eq_getElem hiL, Option.map_some,
              ← List.getLast_eq_getElem hne, hlast]
          have hgetR : prev[iR]? = some (base ++ [⟨v_var b, false⟩]) := by
            dsimp only [prev, iR, sb_sh]
            rw [List.map_append,
              List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_add_right _ _),
              List.length_map, Nat.add_sub_cancel_left, List.map_map, List.getElem?_map,
              List.getElem?_eq_getElem hiR_sub, Option.map_some, Function.comp_apply,
              shiftStep_clause, ← List.getLast_eq_getElem hne_sb, hlast_sb]
          dsimp only [stepRes, DAGResStep.isValid]
          rw [hgetL, hgetR]
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
          refine ⟨⟨⟨List.mem_append_right _ List.mem_cons_self,
              List.mem_append_right _ List.mem_cons_self⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
          · rcases List.mem_append.mp hlt with hbase | hmap
            · exact Or.inr (List.mem_append_left _ hbase)
            · rcases List.mem_cons.mp hmap with rfl | hrest
              · exact Or.inl rfl
              · exact Or.inr (List.mem_append_right _ hrest)
          · rcases List.mem_append.mp hlt with hbase | hsing
            · exact Or.inr (List.mem_append_left _ hbase)
            · exact Or.inl (List.mem_singleton.mp hsing)
      have hlast' : (acc'.getLast hne').clause = nextCl := by
        dsimp only [acc']
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rfl
      have hw' : ∀ s ∈ acc', clauseWidth s.clause ≤ W := by
        intro s hs
        rcases List.mem_append.mp hs with h12 | h3
        · rcases List.mem_append.mp h12 with ha | hsh
          · exact hw s ha
          · obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hsh
            rw [shiftStep_clause]
            exact hwsb s₀ hs₀
        · obtain rfl := List.mem_singleton.mp h3
          exact hbw rest (Nat.le_succ _)
      obtain ⟨out, hne_out, hv_out, hlast_out, hlen_out, hw_out⟩ :=
        ih acc' hne' hv_acc' hlast' hw'
          (fun b' hb' => hderiv b' (List.mem_cons_of_mem b hb'))
          (fun sub hsub => hbw sub (Nat.le_trans hsub (Nat.le_succ _)))
      refine ⟨out, hne_out, hv_out, hlast_out, ?_, hw_out⟩
      have hlen_acc' : acc'.length = acc.length + sb.length + 1 := by
        simp [acc', sb_sh, Nat.add_assoc]
      rw [hlen_acc'] at hlen_out
      rw [List.length_cons, Nat.succ_mul]
      omega

private theorem derive_ppGadget_forb_clause {d n : Nat} {Γ₁ Γ₂ : RelTemplate d}
    (hd : 0 < d) (D : PPDefTemplate Γ₁ Γ₂) (I₁ : CSPInstance Γ₁ n)
    (idx : Fin I₁.constraints.length)
    (τ : Fin (I₁.constraints[idx.val]).rel.arity → Fin d)
    (hforb : (I₁.constraints[idx.val]).rel.holds τ = false) :
    let con := I₁.constraints[idx.val]
    let base : Clause ((n + I₁.constraints.length * D.maxExCount) * d) :=
      (List.finRange con.rel.arity).map fun i => ⟨cspVar (ppOrigVar (con.scope i)) (τ i), false⟩
    ∃ steps : List (DAGResStep ((n + I₁.constraints.length * D.maxExCount) * d)),
      ∃ hne : steps ≠ [],
        dagStepsValid (cspToCNF (ppReduce D I₁)) [] steps = true ∧
        (steps.getLast hne).clause = base ∧
        steps.length ≤ (d + 2) ^ (D.maxExCount + 1) ∧
        ∀ s ∈ steps, clauseWidth s.clause ≤ Γ₁.maxArity + D.maxExCount + d := by
  intro con base
  let pp := D.defOf con.rel con.rel_mem
  have he : pp.exCount ≤ D.maxExCount := D.exCount_le con.rel con.rel_mem
  let E := D.maxExCount
  let n₂ := n + I₁.constraints.length * E
  let F₂ := cspToCNF (ppReduce D I₁)
  let W := Γ₁.maxArity + E + d
  have hrec : ∀ (rem t : Nat) (ht : t + rem = pp.exCount) (y_pref : Fin t → Fin d),
      let prefCl : Clause (n₂ * d) :=
        base ++ (List.finRange t).map fun j =>
          ⟨cspVar (ppAuxVar idx ⟨j.val, by omega⟩) (y_pref j), false⟩
      ∃ steps : List (DAGResStep (n₂ * d)),
        ∃ hne : steps ≠ [],
          dagStepsValid F₂ [] steps = true ∧
          (steps.getLast hne).clause = prefCl ∧
          steps.length ≤ (d + 2) ^ (rem + 1) ∧
          ∀ s ∈ steps, clauseWidth s.clause ≤ W := by
    intro rem
    induction rem with
    | zero =>
        intro t ht y_pref prefCl
        have hte : t = pp.exCount := by omega
        let y : Fin pp.exCount → Fin d := fun j => y_pref ⟨j.val, by omega⟩
        have hunsat_body : pp.body.eval (finAppend τ y) = false := by
          cases hev : pp.body.eval (finAppend τ y) with
          | false => rfl
          | true =>
              have htrue := (pp.spec τ).mpr ⟨y, hev⟩
              rw [hforb] at htrue
              cases htrue
        have hex_g : ∃ g ∈ pp.body.constraints, g.satisfiedBy (finAppend τ y) = false := by
          by_contra hall
          have htrue : pp.body.eval (finAppend τ y) = true :=
            (CSPInstance.eval_eq_true_iff _ _).mpr fun g hg => by
              cases hgs : g.satisfiedBy (finAppend τ y) with
              | true => rfl
              | false => exact False.elim (hall ⟨g, hg, hgs⟩)
          rw [hunsat_body] at htrue; cases htrue
        obtain ⟨g, hg_in, hg_false⟩ := hex_g
        dsimp only [CSPConstraint.satisfiedBy] at hg_false
        let g_red : CSPConstraint Γ₂ n₂ :=
          { rel := g.rel
            rel_mem := g.rel_mem
            scope := fun i => ppSubstVar con idx pp.exCount he (g.scope i) }
        have hg_red_in : g_red ∈ (ppReduce D I₁).constraints :=
          List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, List.mem_map.mpr ⟨g, hg_in, rfl⟩⟩
        let τ' : Fin g.rel.arity → Fin d := fun i => finAppend τ y (g.scope i)
        have hτ'_f : τ' ∈ (allFinTuples g.rel.arity d).filter (fun s => !g.rel.holds s) :=
          List.mem_filter.mpr ⟨mem_allFinTuples τ', by dsimp only [τ']; rw [hg_false]; rfl⟩
        let t_forb := (List.finRange g.rel.arity).map fun i => (g_red.scope i, τ' i)
        let axCl : Clause (n₂ * d) := t_forb.map fun ab => ⟨cspVar ab.1 ab.2, false⟩
        have hax_in : axCl ∈ F₂ :=
          List.mem_append_right _ (List.mem_map.mpr
            ⟨t_forb, List.mem_flatMap.mpr ⟨g_red, hg_red_in, List.mem_map.mpr ⟨τ', hτ'_f, rfl⟩⟩, rfl⟩)
        have hsub : ∀ lt ∈ axCl, lt ∈ prefCl := by
          intro lt hlt
          obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hlt
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hab
          dsimp only [g_red, τ', ppSubstVar, finAppend, prefCl]
          split_ifs with hlt_r
          · refine List.mem_append_left _ (List.mem_map.mpr ⟨⟨(g.scope i).val, hlt_r⟩,
              List.mem_finRange _, rfl⟩)
          · have hj_lt : (g.scope i).val - con.rel.arity < t := by
              have hgi := (g.scope i).isLt; omega
            refine List.mem_append_right _ (List.mem_map.mpr ⟨⟨(g.scope i).val - con.rel.arity, hj_lt⟩,
              List.mem_finRange _, rfl⟩)
        have hpref_w : clauseWidth prefCl ≤ W := by
          have hlen : prefCl.length ≤ W := by
            dsimp only [prefCl, base, W]
            rw [List.length_append, List.length_map, List.length_finRange,
              List.length_map, List.length_finRange]
            have har := Γ₁.arity_le_maxArity con.rel_mem
            omega
          exact Nat.le_trans (length_dedupLits_le prefCl) hlen
        have hax_w : clauseWidth axCl ≤ W :=
          Nat.le_trans (clauseWidth_subset_le hsub) hpref_w
        refine ⟨[.axiomClause axCl, .weaken 0 prefCl], List.cons_ne_nil _ _, ?_, rfl, ?_, ?_⟩
        · simp only [dagStepsValid, DAGResStep.isValid, hax_in, decide_true, List.nil_append,
            DAGResStep.clause, List.getElem?_cons_zero, List.all_eq_true, decide_eq_true_eq,
            Bool.true_and, Bool.and_true]
          exact hsub
        · simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.pow_one]
          omega
        · intro s hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · exact hax_w
          · exact hpref_w
    | succ rem ih =>
        intro t ht y_pref prefCl
        let v_aux : Fin n₂ := ppAuxVar idx ⟨t, by omega⟩
        let totCl : Clause (n₂ * d) := (List.finRange d).map fun a => ⟨cspVar v_aux a, true⟩
        have htot_in : totCl ∈ F₂ :=
          List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨v_aux, List.mem_finRange v_aux, rfl⟩))
        let initCl := prefCl ++ totCl
        let acc0 : List (DAGResStep (n₂ * d)) := [.axiomClause totCl, .weaken 0 initCl]
        have hne0 : acc0 ≠ [] := List.cons_ne_nil _ _
        have hv0 : dagStepsValid F₂ [] acc0 = true := by
          simp only [acc0, dagStepsValid, DAGResStep.isValid, htot_in, decide_true, List.nil_append,
            DAGResStep.clause, List.getElem?_cons_zero, List.all_eq_true, decide_eq_true_eq,
            Bool.true_and, Bool.and_true, initCl]
          exact fun lt hlt => List.mem_append_right _ hlt
        have hpref_len : prefCl.length ≤ Γ₁.maxArity + E := by
          dsimp only [prefCl, base]
          rw [List.length_append, List.length_map, List.length_finRange,
            List.length_map, List.length_finRange]
          have har := Γ₁.arity_le_maxArity con.rel_mem
          omega
        have hbw : ∀ bs_sub : List (Fin d), bs_sub.length ≤ (List.finRange d).length →
            clauseWidth (prefCl ++ bs_sub.map (fun b => ⟨cspVar v_aux b, true⟩)) ≤ W := by
          intro bs_sub hblen
          rw [List.length_finRange] at hblen
          refine Nat.le_trans (length_dedupLits_le _) ?_
          rw [List.length_append, List.length_map]
          dsimp only [W]; omega
        have hw0 : ∀ s ∈ acc0, clauseWidth s.clause ≤ W := by
          intro s hs
          simp only [acc0, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · refine Nat.le_trans (length_dedupLits_le _) ?_
            dsimp only [DAGResStep.clause, totCl]
            rw [List.length_map, List.length_finRange]; dsimp only [W]; omega
          · exact hbw (List.finRange d) (Nat.le_refl _)
        have hderiv : ∀ a ∈ List.finRange d,
            ∃ sb : List (DAGResStep (n₂ * d)),
              ∃ hne : sb ≠ [],
                dagStepsValid F₂ [] sb = true ∧
                (sb.getLast hne).clause = prefCl ++ [⟨cspVar v_aux a, false⟩] ∧
                sb.length ≤ (d + 2) ^ (rem + 1) ∧
                ∀ s ∈ sb, clauseWidth s.clause ≤ W := by
          intro a _
          let y_ext : Fin (t + 1) → Fin d := fun j =>
            if h : j.val < t then y_pref ⟨j.val, h⟩ else a
          obtain ⟨sb, hne_sb, hvsb, hlast_sb, hlen_sb, hwsb⟩ :=
            ih (t + 1) (by omega) y_ext
          have hcl_eq :
              base ++ (List.finRange (t + 1)).map (fun j =>
                ⟨cspVar (ppAuxVar idx ⟨j.val, by omega⟩) (y_ext j), false⟩) =
              prefCl ++ [⟨cspVar v_aux a, false⟩] := by
            dsimp only [prefCl]
            rw [List.append_assoc]
            congr 1
            rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.map_map]
            congr 1
            · apply List.map_congr_left
              intro j _
              dsimp only [Function.comp_apply, y_ext]
              simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]
            · dsimp only [y_ext, Fin.last, v_aux]
              have hnt : ¬ (t < t) := Nat.lt_irrefl t
              simp only [hnt, ↓reduceDIte]
          rw [hcl_eq] at hlast_sb
          exact ⟨sb, hne_sb, hvsb, hlast_sb, hlen_sb, hwsb⟩
        obtain ⟨out, hne_out, hv_out, hlast_out, hlen_out, hw_out⟩ :=
          resolve_chain_domain prefCl (fun a => cspVar v_aux a) W ((d + 2) ^ (rem + 1))
            (List.finRange d) acc0 hne0 hv0 rfl hw0 hderiv hbw
        refine ⟨out, hne_out, hv_out, hlast_out, ?_, hw_out⟩
        rw [List.length_finRange] at hlen_out
        have hacc0_len : acc0.length = 2 := rfl
        rw [hacc0_len] at hlen_out
        let P := (d + 2) ^ (rem + 1)
        have hP_ge2 : d + 2 ≤ P := by
          calc d + 2 = (d + 2) ^ 1 := (Nat.pow_one _).symm
            _ ≤ (d + 2) ^ (rem + 1) :=
              Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (Nat.zero_le _))
        have hP_succ : (d + 2) ^ (rem + 2) = d * P + 2 * P := by
          dsimp only [P]
          rw [Nat.pow_succ, Nat.mul_comm _ (d + 2), Nat.add_mul]
        have hstep_bound : 2 + d * (P + 1) ≤ (d + 2) ^ (rem + 2) := by
          rw [hP_succ, Nat.mul_add, Nat.mul_one]
          omega
        exact Nat.le_trans hlen_out hstep_bound
  obtain ⟨steps, hne, hv, hlast, hlen, hw⟩ := hrec pp.exCount 0 (Nat.zero_add _) Fin.elim0
  have hbase_eq :
      base ++ (List.finRange 0).map (fun j =>
        ⟨cspVar (ppAuxVar idx ⟨j.val, by omega⟩) (Fin.elim0 j), false⟩) = base := by
    simp
  rw [hbase_eq] at hlast
  have hpow_mono : (d + 2) ^ (pp.exCount + 1) ≤ (d + 2) ^ (D.maxExCount + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right he 1)
  exact ⟨steps, hne, hv, hlast, Nat.le_trans hlen hpow_mono, hw⟩

private theorem derive_ppLift_axiom_clause {d n : Nat} {Γ₁ Γ₂ : RelTemplate d}
    (hd : 0 < d) (D : PPDefTemplate Γ₁ Γ₂) (I₁ : CSPInstance Γ₁ n)
    {c : Clause (n * d)} (hc : c ∈ cspToCNF I₁) :
    ∃ steps : List (DAGResStep ((n + I₁.constraints.length * D.maxExCount) * d)),
      ∃ hne : steps ≠ [],
        dagStepsValid (cspToCNF (ppReduce D I₁)) [] steps = true ∧
        (steps.getLast hne).clause = ppLiftClause hd c ∧
        steps.length ≤ (d + 2) ^ (D.maxExCount + 1) ∧
        ∀ s ∈ steps, clauseWidth s.clause ≤ max (clauseWidth c) (Γ₁.maxArity + D.maxExCount + d) := by
  let E := D.maxExCount
  let n₂ := n + I₁.constraints.length * E
  let F₂ := cspToCNF (ppReduce D I₁)
  have hpow_pos : 1 ≤ (d + 2) ^ (E + 1) := Nat.one_le_pow _ _ (by omega)
  dsimp only [cspToCNF, homCNF, cspToRelHom] at hc
  rcases List.mem_append.mp hc with h12 | hforb
  · rcases List.mem_append.mp h12 with htot | hexcl
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp htot
      have hcl_eq : ppLiftClause (m := I₁.constraints.length) (E := E) hd
          ((List.finRange d).map fun b => ⟨homVar v b, true⟩) =
          (List.finRange d).map fun b => ⟨homVar (ppOrigVar v) b, true⟩ := by
        dsimp only [ppLiftClause, ppLiftLit]
        rw [List.map_map]
        apply List.map_congr_left
        intro b _
        simp only [Function.comp_apply, ppLiftLit, ppLiftVar_cspVar]
      have hmem : ppLiftClause (m := I₁.constraints.length) (E := E) hd
          ((List.finRange d).map fun b => ⟨homVar v b, true⟩) ∈ F₂ := by
        rw [hcl_eq]
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨ppOrigVar v, List.mem_finRange _, rfl⟩))
      refine ⟨[.axiomClause (ppLiftClause hd _)], List.cons_ne_nil _ _, ?_, rfl, hpow_pos, ?_⟩
      · change dagStepsValid F₂ [] [.axiomClause (ppLiftClause hd _)] = true
        simp only [dagStepsValid, DAGResStep.isValid, hmem, decide_true, Bool.and_true]
      · intro s hs
        obtain rfl := List.mem_singleton.mp hs
        exact Nat.le_trans (clauseWidth_ppLiftClause_le hd _) (Nat.le_max_left _ _)
    · obtain ⟨v, _, hb1⟩ := List.mem_flatMap.mp hexcl
      obtain ⟨a₁, _, hb2⟩ := List.mem_flatMap.mp hb1
      obtain ⟨a₂, ha₂_f, rfl⟩ := List.mem_map.mp hb2
      have hcl_eq : ppLiftClause (m := I₁.constraints.length) (E := E) hd
          [⟨homVar v a₁, false⟩, ⟨homVar v a₂, false⟩] =
          [⟨homVar (ppOrigVar v) a₁, false⟩, ⟨homVar (ppOrigVar v) a₂, false⟩] := by
        simp [ppLiftClause, ppLiftLit]
      have hmem : ppLiftClause (m := I₁.constraints.length) (E := E) hd
          [⟨homVar v a₁, false⟩, ⟨homVar v a₂, false⟩] ∈ F₂ := by
        rw [hcl_eq]
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        refine List.mem_flatMap.mpr ⟨ppOrigVar v, List.mem_finRange _, ?_⟩
        refine List.mem_flatMap.mpr ⟨a₁, List.mem_finRange _, ?_⟩
        exact List.mem_map.mpr ⟨a₂, ha₂_f, rfl⟩
      refine ⟨[.axiomClause (ppLiftClause hd _)], List.cons_ne_nil _ _, ?_, rfl, hpow_pos, ?_⟩
      · change dagStepsValid F₂ [] [.axiomClause (ppLiftClause hd _)] = true
        simp only [dagStepsValid, DAGResStep.isValid, hmem, decide_true, Bool.and_true]
      · intro s hs
        obtain rfl := List.mem_singleton.mp hs
        exact Nat.le_trans (clauseWidth_ppLiftClause_le hd _) (Nat.le_max_left _ _)
  · obtain ⟨t, ht_in, rfl⟩ := List.mem_map.mp hforb
    obtain ⟨con, hcon_in, ht_con⟩ := List.mem_flatMap.mp ht_in
    obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hcon_in
    subst hk_eq
    let idx : Fin I₁.constraints.length := ⟨k, hk_lt⟩
    obtain ⟨τ, hτ_f, rfl⟩ := List.mem_map.mp ht_con
    have hτ_false : (I₁.constraints[idx.val]).rel.holds τ = false := by
      have hb := (List.mem_filter.mp hτ_f).2
      cases hr : (I₁.constraints[idx.val]).rel.holds τ with
      | false => rfl
      | true => rw [hr] at hb; cases hb
    obtain ⟨steps, hne, hv, hlast, hlen, hw⟩ := derive_ppGadget_forb_clause hd D I₁ idx τ hτ_false
    have hcl_eq :
        ppLiftClause (m := I₁.constraints.length) (E := E) hd
          (((List.finRange (I₁.constraints[idx.val]).rel.arity).map
            fun i => ((I₁.constraints[idx.val]).scope i, τ i)).map fun ab =>
              ⟨homVar ab.1 ab.2, false⟩) =
        (List.finRange (I₁.constraints[idx.val]).rel.arity).map fun i =>
          ⟨cspVar (ppOrigVar ((I₁.constraints[idx.val]).scope i)) (τ i), false⟩ := by
      dsimp only [ppLiftClause]
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, ppLiftLit, ppLiftVar_cspVar]
    rw [← hcl_eq] at hlast
    exact ⟨steps, hne, hv, hlast, hlen, fun s hs => Nat.le_trans (hw s hs) (Nat.le_max_right _ _)⟩

/-- **Atserias–Ochremiak (*LICS* 2018 / *ToCL* 2019) `pp`-Definition `DAGRes` Transfer
(`pp_def_poly_dagRes_transfer`):**
Whenever `Γ₁` is primitive-positively definable from `Γ₂` via `D : PPDefTemplate Γ₁ Γ₂` (`0 < d`),
every `DAGResProof (cspToCNF I₁)` translates constructively into a `DAGResProof (cspToCNF (ppReduce D I₁))`
with constant-factor size blowup `≤ (d + 2) ^ (D.maxExCount + 1) * π.size` and additive-constant
width overhead `≤ max π.width (Γ₁.maxArity + D.maxExCount + d)`. -/
theorem pp_def_poly_dagRes_transfer {d n : Nat} {Γ₁ Γ₂ : RelTemplate d}
    (hd : 0 < d) (D : PPDefTemplate Γ₁ Γ₂) (I₁ : CSPInstance Γ₁ n)
    (π : DAGResProof (cspToCNF I₁)) :
    ∃ pi2 : DAGResProof (cspToCNF (ppReduce D I₁)),
      pi2.size ≤ (d + 2) ^ (D.maxExCount + 1) * π.size ∧
      pi2.width ≤ max π.width (Γ₁.maxArity + D.maxExCount + d) := by
  let E := D.maxExCount
  let n₂ := n + I₁.constraints.length * E
  let F₁ := cspToCNF I₁
  let F₂ := cspToCNF (ppReduce D I₁)
  let K := (d + 2) ^ (E + 1)
  have hK_pos : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
  let W := max π.width (Γ₁.maxArity + E + d)
  have hcompile :
      ∀ (rem : List (DAGResStep (n * d)))
        (origPrev : List (Clause (n * d)))
        (acc : List (DAGResStep (n₂ * d)))
        (idxMap : List Nat),
        dagStepsValid F₁ origPrev rem = true →
        (∀ s ∈ rem, clauseWidth s.clause ≤ π.width) →
        dagStepsValid F₂ [] acc = true →
        idxMap.length = origPrev.length →
        (∀ i : Nat, i < origPrev.length →
          ∃ hlt : idxMap.getD i 0 < acc.length,
            (acc[idxMap.getD i 0]'hlt).clause = ppLiftClause hd (origPrev.getD i [])) →
        (∀ s ∈ acc, clauseWidth s.clause ≤ W) →
        ∃ (out : List (DAGResStep (n₂ * d))) (idxMap' : List Nat),
          dagStepsValid F₂ [] out = true ∧
          out.length ≤ acc.length + K * rem.length ∧
          (∀ s ∈ out, clauseWidth s.clause ≤ W) ∧
          idxMap'.length = origPrev.length + rem.length ∧
          (∀ hne : rem ≠ [], ∃ hne_out : out ≠ [],
            (out.getLast hne_out).clause = ppLiftClause hd (rem.getLast hne).clause) := by
    intro rem
    induction rem with
    | nil =>
        intro origPrev acc idxMap _ _ hv_acc hlen _ hw_acc
        exact ⟨acc, idxMap, hv_acc, by simp, hw_acc, by simpa using hlen, fun h => absurd rfl h⟩
    | cons s rest ih =>
        intro origPrev acc idxMap hv_rem hw_rem hv_acc hlen hinv hw_acc
        simp only [dagStepsValid, Bool.and_eq_true] at hv_rem
        obtain ⟨hs_val, hrest_val⟩ := hv_rem
        have hs_w : clauseWidth s.clause ≤ π.width := hw_rem s List.mem_cons_self
        have hstep :
            ∃ (addSteps : List (DAGResStep (n₂ * d))),
              ∃ hne_add : addSteps ≠ [],
                dagStepsValid F₂ (acc.map DAGResStep.clause) addSteps = true ∧
                (addSteps.getLast hne_add).clause = ppLiftClause hd s.clause ∧
                addSteps.length ≤ K ∧
                ∀ st ∈ addSteps, clauseWidth st.clause ≤ W := by
          cases s with
          | axiomClause c =>
              have hc_mem : c ∈ F₁ := of_decide_eq_true hs_val
              obtain ⟨sb, hne_sb, hv_sb, hlast_sb, hlen_sb, hw_sb⟩ :=
                derive_ppLift_axiom_clause hd D I₁ hc_mem
              let sb_sh := sb.map (shiftStep acc.length)
              have hne_sh : sb_sh ≠ [] := fun h => hne_sb (List.map_eq_nil_iff.mp h)
              have hv_sh : dagStepsValid F₂ (acc.map DAGResStep.clause) sb_sh = true := by
                have h := dagStepsValid_shift_local (acc.map DAGResStep.clause) sb (prev := []) hv_sb
                simpa [sb_sh] using h
              have hlast_sh : (sb_sh.getLast hne_sh).clause = ppLiftClause hd c := by
                dsimp only [sb_sh]
                rw [List.getLast_map, shiftStep_clause, hlast_sb]
              refine ⟨sb_sh, hne_sh, hv_sh, hlast_sh, by simpa [sb_sh] using hlen_sb, ?_⟩
              intro st hst
              obtain ⟨st₀, hst₀, rfl⟩ := List.mem_map.mp hst
              rw [shiftStep_clause]
              exact Nat.le_trans (hw_sb st₀ hst₀) (Nat.max_le.mpr
                ⟨Nat.le_trans hs_w (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)
          | weaken i c =>
              dsimp only [DAGResStep.isValid] at hs_val
              cases hget : origPrev[i]? with
              | none => rw [hget] at hs_val; cases hs_val
              | some c₀ =>
                  rw [hget] at hs_val
                  have hi_lt : i < origPrev.length := by
                    by_contra hge
                    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
                    cases hget
                  obtain ⟨hj_lt, hj_cl⟩ := hinv i hi_lt
                  have hc₀_eq : origPrev.getD i [] = c₀ := by
                    simp [List.getD_eq_getElem?_getD, hget]
                  rw [hc₀_eq] at hj_cl
                  let j := idxMap.getD i 0
                  let st : DAGResStep (n₂ * d) := .weaken j (ppLiftClause hd c)
                  let prevAcc := acc.map DAGResStep.clause
                  refine ⟨[st], List.cons_ne_nil _ _, ?_, rfl, hK_pos, ?_⟩
                  · simp only [dagStepsValid, Bool.and_true, st, DAGResStep.isValid]
                    have hget' : prevAcc[j]? = some (ppLiftClause hd c₀) := by
                      dsimp only [prevAcc]
                      rw [List.getElem?_map, List.getElem?_eq_getElem hj_lt, Option.map_some, hj_cl]
                    dsimp only [prevAcc] at hget'
                    rw [hget', List.all_eq_true]
                    intro lt hlt
                    obtain ⟨lt₀, hlt₀, rfl⟩ := List.mem_map.mp hlt
                    have hsub := of_decide_eq_true (List.all_eq_true.mp hs_val lt₀ hlt₀)
                    exact decide_eq_true (List.mem_map.mpr ⟨lt₀, hsub, rfl⟩)
                  · intro st' hst'
                    obtain rfl := List.mem_singleton.mp hst'
                    exact Nat.le_trans (clauseWidth_ppLiftClause_le hd c)
                      (Nat.le_trans hs_w (Nat.le_max_left _ _))
          | resolve v iL iR c =>
              dsimp only [DAGResStep.isValid] at hs_val
              cases hL : origPrev[iL]? with
              | none => rw [hL] at hs_val; cases hs_val
              | some cL =>
                  cases hR : origPrev[iR]? with
                  | none => rw [hL, hR] at hs_val; cases hs_val
                  | some cR =>
                      rw [hL, hR] at hs_val
                      have hiL_lt : iL < origPrev.length := by
                        by_contra hge
                        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hL; cases hL
                      have hiR_lt : iR < origPrev.length := by
                        by_contra hge
                        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hR; cases hR
                      obtain ⟨hjL_lt, hjL_cl⟩ := hinv iL hiL_lt
                      obtain ⟨hjR_lt, hjR_cl⟩ := hinv iR hiR_lt
                      have hcL_eq : origPrev.getD iL [] = cL := by
                        simp [List.getD_eq_getElem?_getD, hL]
                      have hcR_eq : origPrev.getD iR [] = cR := by
                        simp [List.getD_eq_getElem?_getD, hR]
                      rw [hcL_eq] at hjL_cl
                      rw [hcR_eq] at hjR_cl
                      let jL := idxMap.getD iL 0
                      let jR := idxMap.getD iR 0
                      let st : DAGResStep (n₂ * d) :=
                        .resolve (ppLiftVar hd v) jL jR (ppLiftClause hd c)
                      let prevAcc := acc.map DAGResStep.clause
                      refine ⟨[st], List.cons_ne_nil _ _, ?_, rfl, hK_pos, ?_⟩
                      · simp only [dagStepsValid, Bool.and_true, st, DAGResStep.isValid]
                        have hgetL' : prevAcc[jL]? = some (ppLiftClause hd cL) := by
                          dsimp only [prevAcc]
                          rw [List.getElem?_map, List.getElem?_eq_getElem hjL_lt, Option.map_some, hjL_cl]
                        have hgetR' : prevAcc[jR]? = some (ppLiftClause hd cR) := by
                          dsimp only [prevAcc]
                          rw [List.getElem?_map, List.getElem?_eq_getElem hjR_lt, Option.map_some, hjR_cl]
                        dsimp only [prevAcc] at hgetL' hgetR'
                        rw [hgetL', hgetR']
                        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                          Bool.or_eq_true] at hs_val ⊢
                        obtain ⟨⟨⟨hxL, hxR⟩, hsubL⟩, hsubR⟩ := hs_val
                        refine ⟨⟨⟨List.mem_map.mpr ⟨⟨v, true⟩, hxL, rfl⟩,
                          List.mem_map.mpr ⟨⟨v, false⟩, hxR, rfl⟩⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
                        · obtain ⟨lt₀, hlt₀, rfl⟩ := List.mem_map.mp hlt
                          rcases hsubL lt₀ hlt₀ with rfl | hmem
                          · exact Or.inl rfl
                          · exact Or.inr (List.mem_map.mpr ⟨lt₀, hmem, rfl⟩)
                        · obtain ⟨lt₀, hlt₀, rfl⟩ := List.mem_map.mp hlt
                          rcases hsubR lt₀ hlt₀ with rfl | hmem
                          · exact Or.inl rfl
                          · exact Or.inr (List.mem_map.mpr ⟨lt₀, hmem, rfl⟩)
                      · intro st' hst'
                        obtain rfl := List.mem_singleton.mp hst'
                        exact Nat.le_trans (clauseWidth_ppLiftClause_le hd c)
                          (Nat.le_trans hs_w (Nat.le_max_left _ _))
        obtain ⟨addSteps, hne_add, hv_add, hlast_add, hlen_add, hw_add⟩ := hstep
        let acc' := acc ++ addSteps
        let lastIdx := acc.length + (addSteps.length - 1)
        let idxMap' := idxMap ++ [lastIdx]
        have hv_acc' : dagStepsValid F₂ [] acc' = true := by
          rw [dagStepsValid_append_local, Bool.and_eq_true, List.nil_append]
          exact ⟨hv_acc, hv_add⟩
        have hw_acc' : ∀ st ∈ acc', clauseWidth st.clause ≤ W := fun st hst =>
          (List.mem_append.mp hst).elim (hw_acc st) (hw_add st)
        have hinv' : ∀ i : Nat, i < (origPrev ++ [s.clause]).length →
            ∃ hlt : idxMap'.getD i 0 < acc'.length,
              (acc'[idxMap'.getD i 0]'hlt).clause =
                ppLiftClause hd ((origPrev ++ [s.clause]).getD i []) := by
          intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < origPrev.length
          · obtain ⟨hj_lt, hj_cl⟩ := hinv i hlt
            have hm_eq : idxMap'.getD i 0 = idxMap.getD i 0 := by
              simp only [idxMap', List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega : i < idxMap.length)]
            have ho_eq : (origPrev ++ [s.clause]).getD i [] = origPrev.getD i [] := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            refine ⟨by rw [hm_eq, List.length_append]; omega, ?_⟩
            rw [ho_eq]
            have hj_lt' : idxMap'.getD i 0 < acc.length := by rw [hm_eq]; exact hj_lt
            have hget_acc : (acc'[idxMap'.getD i 0]'(by rw [hm_eq, List.length_append]; omega)) =
                acc[idxMap.getD i 0]'hj_lt := by
              dsimp only [acc']
              rw [List.getElem_append_left hj_lt']
              simp only [hm_eq]
            rw [hget_acc]
            exact hj_cl
          · have heq : i = origPrev.length := by omega
            subst heq
            have hm_eq : idxMap'.getD origPrev.length 0 = lastIdx := by
              simp only [idxMap', List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : idxMap.length ≤ origPrev.length),
                hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            have ho_eq : (origPrev ++ [s.clause]).getD origPrev.length [] = s.clause := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            have hpos : 0 < addSteps.length := List.length_pos_of_ne_nil hne_add
            have hlast_lt : lastIdx < acc'.length := by
              dsimp only [lastIdx, acc']; rw [List.length_append]; omega
            refine ⟨by rw [hm_eq]; exact hlast_lt, ?_⟩
            rw [ho_eq]
            have hget_last : (acc'[lastIdx]'hlast_lt).clause = ppLiftClause hd s.clause := by
              dsimp only [acc', lastIdx]
              simp only [List.getElem_append_right (Nat.le_add_right _ _),
                Nat.add_sub_cancel_left, ← List.getLast_eq_getElem hne_add, hlast_add]
            simpa only [hm_eq] using hget_last
        cases rest with
        | nil =>
            have hne_acc' : acc' ≠ [] := List.append_ne_nil_of_right_ne_nil _ hne_add
            refine ⟨acc', idxMap', hv_acc', ?_, hw_acc', by simp [idxMap', hlen], fun _ => ⟨hne_acc', ?_⟩⟩
            · dsimp only [acc']; rw [List.length_append, List.length_singleton, Nat.mul_one]; omega
            · dsimp only [acc']
              rw [List.getLast_append_of_ne_nil _ hne_add, hlast_add, List.getLast_singleton]
        | cons s2 rest2 =>
            obtain ⟨out, idxMap'', hv_out, hlen_out, hw_out, hlen_m'', hlast_out⟩ :=
              ih (origPrev ++ [s.clause]) acc' idxMap' hrest_val
                (fun st hst => hw_rem st (List.mem_cons_of_mem s hst))
                hv_acc' (by simp [idxMap', hlen]) hinv' hw_acc'
            refine ⟨out, idxMap'', hv_out, ?_, hw_out, ?_, fun _ => ?_⟩
            · have hlen_a : acc'.length = acc.length + addSteps.length := List.length_append
              rw [hlen_a] at hlen_out
              rw [List.length_cons, Nat.mul_succ]
              omega
            · simp only [List.length_append, List.length_cons, List.length_nil] at hlen_m'' ⊢
              omega
            · obtain ⟨hne_o, hlo⟩ := hlast_out (List.cons_ne_nil s2 rest2)
              refine ⟨hne_o, ?_⟩
              rw [hlo, List.getLast_cons (List.cons_ne_nil s2 rest2)]
  have hw_all : ∀ s ∈ π.steps, clauseWidth s.clause ≤ π.width := by
    intro s hs
    exact clauseWidth_le_dagStepsWidth hs
  obtain ⟨out, _, hv_out, hlen_out, hw_out, _, hlast_out⟩ :=
    hcompile π.steps [] [] [] π.valid hw_all rfl rfl (fun _ hi => by cases hi) (fun _ h => nomatch h)
  obtain ⟨hne_out, hlast_eq⟩ := hlast_out π.nonempty
  rw [π.last_nil] at hlast_eq
  let pi2 : DAGResProof F₂ :=
    { steps := out
      valid := hv_out
      nonempty := hne_out
      last_nil := by simpa [ppLiftClause] using hlast_eq }
  refine ⟨pi2, ?_, ?_⟩
  · simpa [DAGResProof.size, pi2, K] using hlen_out
  · exact dagStepsWidth_le_of_all hw_out

end PNP.CSPProofComplexityCore
