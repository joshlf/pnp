/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DAGResolutionWidthSize
import PNP.ExtendedFregeTFNPWitnessing
import PNP.BussFregePHPPolyProof

/-!
# Tseitin Extended Resolution (`ER`), Unit Propagation (`RUP`), and Propagation Redundancy (`PR`) Core

This module formalizes Tseitin (1968) Extended Resolution (`ERProof`), polynomial-time checkable
Unit Propagation (`unitProp`, `RUP`), and the Heule–Biere–Wetzler (2017) interference-based clausal
proof hierarchy **without new variables** (`RAT`, `SPR`, and `PR`), together with unconditional
satisfiability-preserving soundness (`prStep_preserves_sat`, `prProof_sound`, `sprProof_sound`,
`ratProof_sound`) and hierarchy simulations (`dagRes_p_equiv_rup`,
`interference_hierarchy_p_simulations`). Companion modules `PNP.ExtendedResEquivEF` and
`PNP.PRWithoutNewVarsEquiv` establish `ER ≡_p EF`, `ER` `p`-simulating `PR`, explicit `O(n^3)`
`PR` refutations of `PHP_n` without new variables, and Kiesl–Rebola-Pardo–Heule `PR`-without-new-vars
`p`-simulating `ER`. Every definition and theorem here is constructive (`[propext, Quot.sound]`).

## Main Components

1. **Tseitin (1968) Extended Resolution (`ERProof`) and Unconditional Soundness (`er_sound`):**
   - Sequential extension definitions `z ↔ (ℓ₁ ∧ ℓ₂)` encoded by the three Tseitin clauses
     `(¬z ∨ ℓ₁)`, `(¬z ∨ ℓ₂)`, `(z ∨ ¬ℓ₁ ∨ ¬ℓ₂)` (`tseitinAndClauses`, `erExtDefsValid`,
     `erExtendedCNF`), followed by general DAG Resolution (`DAGResProof`).
   - Constructive assignment extension `erExtendAssign` proving `er_sound` and `er_sound_unSatWord`,
     packaged as `erSystem : CNFProofSystem`.
2. **Unit Propagation (`unitProp`, `RUP`) and `DAGRes ≡_p RUP` (`dagRes_p_equiv_rup`):**
   - Deterministic `n`-sweep fixpoint propagation `unitProp` and explicit unit-propagation witness
     chains (`unitPropChain`, `RUPCert`, `RUP F C`).
   - Bidirectional polynomial simulation between `DAGResProof` and `RUPProof` (`dagResToRUP`,
     `rupToDAGRes`), establishing `PSimulates rupSystem dagResSystem ∧ PSimulates dagResSystem rupSystem`.
3. **Heule–Biere–Wetzler (2017) Redundancy Hierarchy Without New Variables (`RAT`, `SPR`, `PR`):**
   - Partial clause evaluation `evalClausePartial`, formula reduction `reduceCNF` (`F|_ω`), and
     witness-repaired assignments `patchAssign α ω`.
   - Concrete step certificates `RATStep F C ℓ`, `SPRStep F C ω` (`dom(ω) = vars(C)`), and
     `PRStep F C ω` (`ω ⊨ C` and `F ∧ ¬C ⊢_1 F|_ω`) strictly over the original `n` variables.
   - Witness-repair lemma `prStep_preserves_sat`, hierarchy embeddings `ratStep_to_sprStep` and
     `sprStep_to_prStep`, and refutation soundness `prProof_sound`, `sprProof_sound`,
     `ratProof_sound`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.ExtendedResAndPR

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.BussFregePHP
open PNP.OptimalProofSystems

/-! ## Section 1: Literals, Clause Lifting, and Tseitin (1968) Extended Resolution (`ERProof`) -/

private theorem ite_pos_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)

private theorem ite_neg_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : ¬p) :
    (if p then a else b) = b := by
  cases inst with
  | isTrue hp' => exact False.elim (hp hp')
  | isFalse _ => rfl

private theorem dite_pos_eq {α : Type} {p : Prop} [inst : Decidable p] {a : p → α} {b : ¬p → α}
    (hp : p) : (if h : p then a h else b h) = a hp := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)

private theorem dite_neg_eq {α : Type} {p : Prop} [inst : Decidable p] {a : p → α} {b : ¬p → α}
    (hp : ¬p) : (if h : p then a h else b h) = b hp := by
  cases inst with
  | isTrue hp' => exact False.elim (hp hp')
  | isFalse _ => rfl

private theorem bool_not_beq_self_false (b : Bool) : ((!b) == b) = false := by
  cases b <;> rfl

private theorem bool_beq_self (b : Bool) : (b == b) = true := by
  cases b <;> rfl

/-- Boolean list membership `memBool x xs = true` iff `x ∈ xs`. -/
theorem memBool_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  dsimp only [memBool]
  rw [List.any_eq_true]
  exact ⟨fun ⟨y, hy, hxy⟩ => (of_decide_eq_true hxy) ▸ hy, fun hx => ⟨x, hx, decide_eq_true rfl⟩⟩

/-- Complement of a literal `l`: flips polarity while keeping the underlying variable fixed. -/
def _root_.PNP.PigeonholeTreeResolution.Lit.neg {n : Nat} (l : Lit n) : Lit n :=
  ⟨l.var, !l.sign⟩

/-- Double complement of a literal is the identity. -/
@[simp] theorem lit_neg_neg {n : Nat} (l : Lit n) : l.neg.neg = l := by
  rcases l with ⟨v, (_ | _)⟩ <;> rfl

/-- Evaluating `l.neg` under assignment `a` negates `l.eval a`. -/
@[simp] theorem lit_eval_neg {n : Nat} (l : Lit n) (a : Assignment n) :
    l.neg.eval a = !(l.eval a) := by
  rcases l with ⟨v, (_ | _)⟩ <;> cases h : a v <;> simp only [Lit.neg, Lit.eval, h] <;> rfl

/-- No literal equals its own complement. -/
theorem lit_neg_ne_self {n : Nat} (l : Lit n) : l.neg ≠ l := by
  rcases l with ⟨v, (_ | _)⟩ <;> intro h <;> injection h with _ hs <;> cases hs

/-- No literal equals its own complement (symmetric orientation). -/
theorem lit_self_ne_neg {n : Nat} (l : Lit n) : l ≠ l.neg :=
  fun h => lit_neg_ne_self l h.symm

/-- Lift a literal over `n` variables into `n + k` variables via `Fin.castAdd k`. -/
def liftLit {n : Nat} (k : Nat) (l : Lit n) : Lit (n + k) :=
  ⟨Fin.castAdd k l.var, l.sign⟩

/-- Lift a clause over `n` variables into `n + k` variables. -/
def liftClause {n : Nat} (k : Nat) (c : Clause n) : Clause (n + k) :=
  c.map (liftLit k)

/-- Lift a CNF over `n` variables into `n + k` variables. -/
def liftCNF {n : Nat} (k : Nat) (cnf : CNF n) : CNF (n + k) :=
  cnf.map (liftClause k)

/-- Evaluating a lifted literal depends only on the first `n` coordinates of `a`. -/
@[simp] theorem liftLit_eval {n k : Nat} (l : Lit n) (a : Assignment (n + k)) :
    (liftLit k l).eval a = l.eval (fun v => a (Fin.castAdd k v)) := rfl

/-- Evaluating a lifted clause depends only on the first `n` coordinates of `a`. -/
@[simp] theorem liftClause_eval {n k : Nat} (c : Clause n) (a : Assignment (n + k)) :
    (liftClause k c).eval a = c.eval (fun v => a (Fin.castAdd k v)) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [liftClause, List.map_cons, Clause.eval_cons, liftLit_eval]
      exact congrArg (l.eval (fun v => a (Fin.castAdd k v)) || ·) ih

/-- Evaluating a lifted CNF depends only on the first `n` coordinates of `a`. -/
@[simp] theorem liftCNF_eval {n k : Nat} (cnf : CNF n) (a : Assignment (n + k)) :
    (liftCNF k cnf).eval a = cnf.eval (fun v => a (Fin.castAdd k v)) := by
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      simp only [liftCNF, List.map_cons, CNF.eval, List.all_cons, liftClause_eval]
      exact congrArg (c.eval (fun v => a (Fin.castAdd k v)) && ·) ih

/-- Check whether variable `v` occurs syntactically in clause `c`. -/
def occursInClause {n : Nat} (v : Fin n) (c : Clause n) : Bool :=
  c.any (fun l => decide (l.var = v))

/-- Check whether variable `v` occurs syntactically in CNF `F`. -/
def occursInCNF {n : Nat} (v : Fin n) (F : CNF n) : Bool :=
  F.any (fun c => occursInClause v c)

/-- Check that every variable occurring in clause `C` also occurs in `F`. -/
def clauseVarsInCNF {n : Nat} (C : Clause n) (F : CNF n) : Bool :=
  C.all (fun l => occursInCNF l.var F)

/-- Check that every variable assigned by partial assignment `ω` occurs in `F`. -/
def assignDomInCNF {n : Nat} (ω : PartialAssign n) (F : CNF n) : Bool :=
  (List.finRange n).all (fun v => !(ω v).isSome || occursInCNF v F)

/-- A single Tseitin conjunction extension definition `z ↔ (lit1 ∧ lit2)` over `N` variables. -/
structure ERExtDef (N : Nat) where
  lit1 : Lit N
  lit2 : Lit N
  deriving DecidableEq, Repr

/-- Acyclicity check for `k` Extended Resolution definitions starting at extension offset `idx`:
definition `idx` (`z_{n + idx}`) may only reference variables strictly below `n + idx`. -/
def erExtDefsValid (n k : Nat) : Nat → List (ERExtDef (n + k)) → Bool
  | _, [] => true
  | idx, d :: rest =>
      decide (d.lit1.var.val < n + idx) &&
      decide (d.lit2.var.val < n + idx) &&
      erExtDefsValid n k (idx + 1) rest

/-- The three Tseitin clauses encoding `z ↔ (d.lit1 ∧ d.lit2)`:
`(¬z ∨ ℓ₁)`, `(¬z ∨ ℓ₂)`, and `(z ∨ ¬ℓ₁ ∨ ¬ℓ₂)`. -/
def tseitinAndClauses {N : Nat} (z : Fin N) (d : ERExtDef N) : CNF N :=
  [ [⟨z, false⟩, d.lit1]
  , [⟨z, false⟩, d.lit2]
  , [⟨z, true⟩, d.lit1.neg, d.lit2.neg]
  ]

/-- All three Tseitin clauses of `z ↔ (ℓ₁ ∧ ℓ₂)` evaluate to `true` whenever
`a z = (ℓ₁.eval a && ℓ₂.eval a)`. -/
theorem tseitinAndClauses_eval_of_iff {N : Nat} {z : Fin N} {d : ERExtDef N} {a : Assignment N}
    (hz : a z = (d.lit1.eval a && d.lit2.eval a)) :
    (tseitinAndClauses z d).eval a = true := by
  rcases d with ⟨⟨v1, s1⟩, ⟨v2, s2⟩⟩
  dsimp only [tseitinAndClauses, CNF.eval, Clause.eval, Lit.eval, Lit.neg,
    List.all_cons, List.all_nil, List.any_cons, List.any_nil] at hz ⊢
  rw [hz]
  cases s1 <;> cases s2 <;> cases h1 : a v1 <;> cases h2 : a v2 <;> rfl

/-- Accumulate all Tseitin extension clauses for `defs` starting at extension index `idx`. -/
def erAllExtClauses (n k : Nat) : Nat → List (ERExtDef (n + k)) → CNF (n + k)
  | _, [] => []
  | idx, d :: rest =>
      if h : n + idx < n + k then
        tseitinAndClauses ⟨n + idx, h⟩ d ++ erAllExtClauses n k (idx + 1) rest
      else []

/-- Extended CNF combining the lifted base formula `cnf` with all Tseitin extension clauses. -/
def erExtendedCNF {n k : Nat} (cnf : CNF n) (defs : List (ERExtDef (n + k))) : CNF (n + k) :=
  liftCNF k cnf ++ erAllExtClauses n k 0 defs

/-- **Tseitin (1968) Extended Resolution Refutation (`ERProof`):**
introduces `extCount` fresh variables sequentially via `z_j ↔ (ℓ₁ ∧ ℓ₂)` (`tseitinAndClauses`)
and refutes the extended CNF via general `DAGResProof`. -/
structure ERProof {n : Nat} (cnf : CNF n) where
  extCount : Nat
  extDefs : List (ERExtDef (n + extCount))
  extLen : extDefs.length = extCount
  extValid : erExtDefsValid n extCount 0 extDefs = true
  resProof : DAGResProof (erExtendedCNF cnf extDefs)

/-- Size of an Extended Resolution refutation (`extCount + resProof.size`). -/
def ERProof.size {n : Nat} {cnf : CNF n} (π : ERProof cnf) : Nat :=
  π.extCount + π.resProof.size

/-- Every `ERProof` has size at least `1`. -/
theorem ERProof.one_le_size {n : Nat} {cnf : CNF n} (π : ERProof cnf) : 1 ≤ π.size := by
  have h := π.resProof.one_le_size
  dsimp only [ERProof.size]; omega

/-- Sequentially evaluate `ERExtDef`s to extend a bit-word `acc` of variable assignments. -/
def erExtendWordAux {N : Nat} (acc : List Bool) : List (ERExtDef N) → List Bool
  | [] => acc
  | d :: rest =>
      let cur := wordToAssign N acc
      erExtendWordAux (acc ++ [d.lit1.eval cur && d.lit2.eval cur]) rest

/-- Extend a base assignment `a : Assignment n` across `defs` by setting `z_j := ℓ₁ ∧ ℓ₂`. -/
def erExtendAssign {n k : Nat} (a : Assignment n) (defs : List (ERExtDef (n + k))) :
    Assignment (n + k) :=
  wordToAssign (n + k) (erExtendWordAux ((List.finRange n).map a) defs)

private theorem erExtendWordAux_prefix {N : Nat} (acc : List Bool) (defs : List (ERExtDef N))
    (i : Nat) (hi : i < acc.length) :
    (erExtendWordAux acc defs).getD i false = acc.getD i false := by
  induction defs generalizing acc with
  | nil => rfl
  | cons d rest ih =>
      have hi' : i < (acc ++ [d.lit1.eval (wordToAssign N acc) &&
          d.lit2.eval (wordToAssign N acc)]).length := by
        rw [List.length_append, List.length_singleton]; omega
      dsimp only [erExtendWordAux]
      rw [ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- `erExtendAssign` preserves the truth value of every original base variable `< n`. -/
theorem erExtendAssign_base {n k : Nat} (a : Assignment n)
    (defs : List (ERExtDef (n + k))) (v : Fin n) :
    erExtendAssign a defs (Fin.castAdd k v) = a v := by
  dsimp only [erExtendAssign, wordToAssign, Fin.val_castAdd]
  have hv : v.val < ((List.finRange n).map a).length := by simp
  simp only [← List.getD_eq_getElem?_getD]
  rw [erExtendWordAux_prefix ((List.finRange n).map a) defs v.val hv]
  simp [List.getD_eq_getElem?_getD]

private theorem erExtendWordAux_ext_eval {n k : Nat} (idx : Nat) (acc : List Bool)
    (defs : List (ERExtDef (n + k))) (hAcc : acc.length = n + idx)
    (hVal : erExtDefsValid n k idx defs = true) (hLen : idx + defs.length ≤ k) :
    (erAllExtClauses n k idx defs).eval (wordToAssign (n + k) (erExtendWordAux acc defs)) = true := by
  induction defs generalizing idx acc with
  | nil => rfl
  | cons d rest ih =>
      simp only [erExtDefsValid, Bool.and_eq_true, decide_eq_true_eq] at hVal
      obtain ⟨⟨hl1, hl2⟩, hrest⟩ := hVal
      have hlt : n + idx < n + k := by rw [List.length_cons] at hLen; omega
      set cur := wordToAssign (n + k) acc
      set bit := d.lit1.eval cur && d.lit2.eval cur
      set acc' := acc ++ [bit]
      set full := wordToAssign (n + k) (erExtendWordAux acc' rest)
      have hAcc' : acc'.length = n + (idx + 1) := by
        rw [List.length_append, List.length_singleton, hAcc]; omega
      have hLen' : (idx + 1) + rest.length ≤ k := by rw [List.length_cons] at hLen; omega
      dsimp only [erAllExtClauses, erExtendWordAux]
      simp only [hlt, ↓reduceDIte]
      rw [CNF.eval_eq_true_iff]
      intro c hc
      rcases List.mem_append.mp hc with hhead | htail
      · have hz : full ⟨n + idx, hlt⟩ = (d.lit1.eval full && d.lit2.eval full) := by
          have hpz := erExtendWordAux_prefix acc' rest (n + idx) (by rw [hAcc']; omega)
          have hacc_z : acc'.getD (n + idx) false = bit := by
            dsimp only [acc']
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hAcc), hAcc, Nat.sub_self]
            rfl
          have hfull_z : full ⟨n + idx, hlt⟩ = bit := by
            dsimp only [full, wordToAssign]
            simp only [← List.getD_eq_getElem?_getD]
            rw [hpz, hacc_z]
          have hagree : ∀ u : Fin (n + k), u.val < n + idx → full u = cur u := fun u hu => by
            dsimp only [full, cur, wordToAssign]
            simp only [← List.getD_eq_getElem?_getD]
            rw [erExtendWordAux_prefix acc' rest u.val (by rw [hAcc']; omega)]
            have hu' : u.val < acc.length := by rw [hAcc]; exact hu
            dsimp only [acc']
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hu', ← List.getD_eq_getElem?_getD]
          have he1 : d.lit1.eval full = d.lit1.eval cur := by
            dsimp only [Lit.eval]; rw [hagree d.lit1.var hl1]
          have he2 : d.lit2.eval full = d.lit2.eval cur := by
            dsimp only [Lit.eval]; rw [hagree d.lit2.var hl2]
          rw [hfull_z, he1, he2]
        exact (CNF.eval_eq_true_iff _ full).mp (tseitinAndClauses_eval_of_iff hz) c hhead
      · exact (CNF.eval_eq_true_iff _ full).mp (ih (idx + 1) acc' hAcc' hrest hLen') c htail

/-- **Unconditional Soundness of Extended Resolution (`er_sound`, `[propext, Quot.sound]`):**
any valid `ERProof cnf` certifies `cnf.Unsatisfiable`. -/
theorem er_sound {n : Nat} {cnf : CNF n} (π : ERProof cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      let a' := erExtendAssign a π.extDefs
      have hbase : (liftCNF π.extCount cnf).eval a' = true := by
        rw [liftCNF_eval]
        have hfn : (fun v => a' (Fin.castAdd π.extCount v)) = a :=
          funext (erExtendAssign_base a π.extDefs)
        rwa [hfn]
      have hext : (erAllExtClauses n π.extCount 0 π.extDefs).eval a' = true :=
        erExtendWordAux_ext_eval 0 ((List.finRange n).map a) π.extDefs
          (by simp) π.extValid (by rw [Nat.zero_add, π.extLen])
      have hall : (erExtendedCNF cnf π.extDefs).eval a' = true := by
        rw [CNF.eval_eq_true_iff] at hbase hext ⊢
        intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · exact hbase c h1
        · exact hext c h2
      have hunsat := dagRes_sound π.resProof a'
      rw [hall] at hunsat
      cases hunsat

/-- Soundness of Extended Resolution wired directly to `OptimalProofSystems.unSatWord`. -/
theorem er_sound_unSatWord {n : Nat} {cnf : CNF n} (π : ERProof cnf) :
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula cnf.toFormula) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (er_sound π)

/-- Tseitin Extended Resolution packaged as a `CNFProofSystem`. -/
def erSystem : CNFProofSystem where
  Proof := ERProof
  size := ERProof.size
  sound := er_sound

private theorem liftDAGStep_valid {n : Nat} {cnf : CNF n} {prev : List (Clause n)}
    {s : DAGResStep n} (hv : s.isValid cnf prev = true) :
    (match s with
     | .axiomClause c => DAGResStep.axiomClause (liftClause 0 c)
     | .weaken idx c => .weaken idx (liftClause 0 c)
     | .resolve v iL iR c => .resolve (Fin.castAdd 0 v) iL iR (liftClause 0 c)).isValid
       (erExtendedCNF (k := 0) cnf []) (prev.map (liftClause 0)) = true := by
  cases s with
  | axiomClause c =>
      have hc : c ∈ cnf := of_decide_eq_true hv
      dsimp only [DAGResStep.isValid, erExtendedCNF, erAllExtClauses]
      rw [List.append_nil]
      exact decide_eq_true (List.mem_map.mpr ⟨c, hc, rfl⟩)
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hv ⊢
      rcases hg : prev[idx]? with _ | c0
      · rw [hg] at hv; cases hv
      · rw [hg] at hv
        rw [List.getElem?_map, hg]
        dsimp only [Option.map]
        rw [List.all_eq_true] at hv ⊢
        intro lt hlt
        obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hlt
        exact decide_eq_true (List.mem_map.mpr ⟨l0, of_decide_eq_true (hv l0 hl0), rfl⟩)
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hv ⊢
      rcases hL : prev[iL]? with _ | cL
      · rw [hL] at hv; cases hv
      · rcases hR : prev[iR]? with _ | cR
        · rw [hL, hR] at hv; cases hv
        · rw [hL, hR] at hv
          rw [List.getElem?_map, List.getElem?_map, hL, hR]
          dsimp only [Option.map]
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv ⊢
          obtain ⟨⟨⟨hmL, hmR⟩, hsL⟩, hsR⟩ := hv
          refine ⟨⟨⟨List.mem_map.mpr ⟨⟨v, true⟩, hmL, rfl⟩,
            List.mem_map.mpr ⟨⟨v, false⟩, hmR, rfl⟩⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
          · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hlt
            rcases hsL l0 hl0 with rfl | hinc
            · exact Or.inl rfl
            · exact Or.inr (List.mem_map.mpr ⟨l0, hinc, rfl⟩)
          · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hlt
            rcases hsR l0 hl0 with rfl | hinc
            · exact Or.inl rfl
            · exact Or.inr (List.mem_map.mpr ⟨l0, hinc, rfl⟩)

/-- Embed any `DAGResProof cnf` into `ERProof cnf` with `0` extension variables and identical size. -/
def dagResToER {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : ERProof cnf :=
  let liftStep : DAGResStep n → DAGResStep (n + 0)
    | .axiomClause c => .axiomClause (liftClause 0 c)
    | .weaken idx c => .weaken idx (liftClause 0 c)
    | .resolve v iL iR c => .resolve (Fin.castAdd 0 v) iL iR (liftClause 0 c)
  have hcl : ∀ s : DAGResStep n, (liftStep s).clause = liftClause 0 s.clause := fun s => by
    cases s <;> rfl
  have hval : ∀ (ss : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid cnf prev ss = true →
      dagStepsValid (erExtendedCNF (k := 0) cnf []) (prev.map (liftClause 0))
        (ss.map liftStep) = true := by
    intro ss
    induction ss with
    | nil => intro _ _; rfl
    | cons s ss ih =>
        intro prev hv
        simp only [dagStepsValid, Bool.and_eq_true] at hv
        simp only [List.map_cons, dagStepsValid, Bool.and_eq_true]
        refine ⟨liftDAGStep_valid hv.1, ?_⟩
        have hih := ih (prev ++ [s.clause]) hv.2
        rwa [List.map_append, List.map_singleton, ← hcl s] at hih
  { extCount := 0
    extDefs := []
    extLen := rfl
    extValid := rfl
    resProof :=
      { steps := π.steps.map liftStep
        valid := hval π.steps [] π.valid
        nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
        last_nil := by
          rw [List.getLast_map, hcl, π.last_nil]; rfl } }

/-- Embedding `DAGResProof` via `dagResToER` preserves proof size identically. -/
@[simp] theorem dagResToER_size {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    (dagResToER π).size = π.size := by
  simp [dagResToER, ERProof.size, DAGResProof.size]

/-- Extended Resolution `p`-simulates general DAG Resolution with zero overhead. -/
theorem er_p_simulates_dagRes : PSimulates erSystem dagResSystem := by
  refine ⟨1, 1, fun {n cnf} (π : DAGResProof cnf) => ⟨dagResToER π, ?_⟩⟩
  dsimp only [erSystem, dagResSystem]
  rw [dagResToER_size, Nat.pow_one, Nat.one_mul]; omega

/-! ## Section 2: Unit Propagation (`unitProp`, `RUP`), `DAGRes ≡_p RUP`, and `RAT` / `SPR` / `PR` -/

/-- Test whether clause `C` contains a complementary pair of literals `l` and `l.neg`. -/
def isTautClause {n : Nat} (C : Clause n) : Bool :=
  C.any (fun l => memBool l.neg C)

/-- Partial assignment blocked by clause `C` (`¬C`), setting each literal `l ∈ C` to `false`. -/
def assignNegClause {n : Nat} : Clause n → PartialAssign n
  | [] => emptyAssign n
  | l :: ls => assignSet (assignNegClause ls) l.var (!l.sign)

/-- Agreement between a partial assignment `ρ` and a total assignment `α`. -/
def PartialAssign.Agrees {n : Nat} (ρ : PartialAssign n) (α : Assignment n) : Prop :=
  ∀ v b, ρ v = some b → α v = b

/-- The empty partial assignment agrees with every total assignment. -/
theorem emptyAssign_agrees {n : Nat} (α : Assignment n) :
    PartialAssign.Agrees (emptyAssign n) α :=
  fun _ _ h => by cases h

/-- Extending `ρ` by `v ↦ b` preserves agreement with `α` iff `α v = b`. -/
theorem assignSet_agrees {n : Nat} {ρ : PartialAssign n} {α : Assignment n} {v : Fin n} {b : Bool}
    (hρ : PartialAssign.Agrees ρ α) (hb : α v = b) :
    PartialAssign.Agrees (assignSet ρ v b) α := by
  intro u c huc
  refine if huv : u = v then ?_ else ?_
  · subst huv; rw [assignSet_self] at huc; injection huc with hcb; subst hcb; exact hb
  · rw [assignSet_ne _ huv] at huc; exact hρ u c huc

/-- Any clause falsified by `ρ` evaluates to `false` under every total assignment `α` agreeing with `ρ`. -/
theorem falsifiedBy_eval_false {n : Nat} {ρ : PartialAssign n} {α : Assignment n} {E : Clause n}
    (hρ : PartialAssign.Agrees ρ α) (hf : E.falsifiedBy ρ = true) :
    E.eval α = false := by
  cases hev : E.eval α with
  | false => rfl
  | true =>
      obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff E α).mp hev
      have hrf := (Clause.falsifiedBy_iff ρ E).mp hf l hl
      have hal := hρ l.var (!l.sign) hrf
      dsimp only [Lit.eval] at hle
      rw [hal, bool_not_beq_self_false] at hle
      cases hle

/-- If `C.eval α = false`, then `assignNegClause C` agrees with `α`. -/
theorem assignNegClause_agrees_of_eval_false {n : Nat} {C : Clause n} {α : Assignment n}
    (hC : C.eval α = false) : PartialAssign.Agrees (assignNegClause C) α := by
  induction C with
  | nil => exact emptyAssign_agrees α
  | cons l ls ih =>
      rw [Clause.eval_cons, Bool.or_eq_false_iff] at hC
      refine assignSet_agrees (ih hC.2) ?_
      dsimp only [Lit.eval] at hC
      rcases l with ⟨v, (_ | _)⟩ <;> cases h : α v <;> rw [h] at hC <;> first | rfl | cases hC.1

/-- On a non-tautological clause `C`, `assignNegClause C` falsifies every literal of `C`. -/
theorem assignNegClause_falsifies_of_not_taut {n : Nat} {C : Clause n}
    (hnt : isTautClause C = false) :
    ∀ l ∈ C, assignNegClause C l.var = some (!l.sign) := by
  have hno_comp : ∀ x ∈ C, ∀ y ∈ C, x.var = y.var → x.sign = y.sign := by
    intro x hx y hy hv
    cases hxs : x.sign <;> cases hys : y.sign
    · rfl
    · exfalso
      have hneg : x.neg = y := by
        rcases x with ⟨vx, sx⟩; rcases y with ⟨vy, sy⟩
        dsimp only at hv hxs hys; subst hv hxs hys; rfl
      have ht : isTautClause C = true :=
        List.any_eq_true.mpr ⟨x, hx, memBool_iff.mpr (hneg ▸ hy)⟩
      rw [hnt] at ht; cases ht
    · exfalso
      have hneg : x.neg = y := by
        rcases x with ⟨vx, sx⟩; rcases y with ⟨vy, sy⟩
        dsimp only at hv hxs hys; subst hv hxs hys; rfl
      have ht : isTautClause C = true :=
        List.any_eq_true.mpr ⟨x, hx, memBool_iff.mpr (hneg ▸ hy)⟩
      rw [hnt] at ht; cases ht
    · rfl
  suffices hrec : ∀ (cs : Clause n),
      (∀ x ∈ cs, ∀ y ∈ cs, x.var = y.var → x.sign = y.sign) →
      ∀ l ∈ cs, assignNegClause cs l.var = some (!l.sign) from
    hrec C hno_comp
  intro cs
  induction cs with
  | nil => intro _ _ hl; cases hl
  | cons m ms ih =>
      intro hnc l hl
      dsimp only [assignNegClause]
      refine if hmv : l.var = m.var then ?_ else ?_
      · rw [hmv, assignSet_self, hnc l hl m List.mem_cons_self hmv]
      · rw [assignSet_ne _ hmv]
        rcases List.mem_cons.mp hl with rfl | hlin
        · exact False.elim (hmv rfl)
        · exact ih (fun x hx y hy => hnc x (List.mem_cons_of_mem _ hx)
            y (List.mem_cons_of_mem _ hy)) l hlin

/-- Every variable assigned `some b` by `assignNegClause C` comes from a literal `⟨v, !b⟩ ∈ C`. -/
theorem assignNegClause_some_mem {n : Nat} :
    ∀ {C : Clause n} {v : Fin n} {b : Bool},
      assignNegClause C v = some b → (⟨v, !b⟩ : Lit n) ∈ C
  | [], _, _, h => by cases h
  | l :: ls, v, b, h => by
      dsimp only [assignNegClause] at h
      refine if hvl : v = l.var then ?_ else ?_
      · subst hvl
        rw [assignSet_self] at h
        injection h with hb
        subst hb
        rcases l with ⟨vl, (_ | _)⟩ <;> exact List.mem_cons_self
      · rw [assignSet_ne _ hvl] at h
        exact List.mem_cons_of_mem _ (assignNegClause_some_mem h)

/-- Test whether `E` propagates literal `u` under partial assignment `ρ`:
`u ∈ E` and every literal `l ∈ E` other than `u` is falsified by `ρ`. -/
def isUnitClauseUnder {n : Nat} (ρ : PartialAssign n) (E : Clause n) (u : Lit n) : Bool :=
  memBool u E && E.all (fun l => decide (l = u) || l.falsifiedBy ρ)

/-- Single deterministic unit-propagation scan across `F`, extending `ρ` by any newly forced unit literals. -/
def unitPropSweep {n : Nat} (F : CNF n) (ρ : PartialAssign n) : PartialAssign n :=
  F.foldl (fun cur E =>
    match E.filter (fun l => !(l.falsifiedBy cur)) with
    | [u] =>
        match cur u.var with
        | none => assignSet cur u.var u.sign
        | some _ => cur
    | _ => cur) ρ

/-- Deterministic `n`-round unit-propagation operator `unitProp F ρ`. -/
def unitProp {n : Nat} (F : CNF n) (ρ : PartialAssign n) : PartialAssign n :=
  (List.range n).foldl (fun cur _ => unitPropSweep F cur) ρ

/-- Soundness of `unitPropSweep`: any model `α` of `F` agreeing with `ρ` also agrees with `unitPropSweep F ρ`. -/
theorem unitPropSweep_agrees {n : Nat} {F : CNF n} {ρ : PartialAssign n} {α : Assignment n}
    (hF : F.eval α = true) (hρ : PartialAssign.Agrees ρ α) :
    PartialAssign.Agrees (unitPropSweep F ρ) α := by
  have hstep : ∀ (cs : CNF n) (cur : PartialAssign n),
      (∀ E ∈ cs, E.eval α = true) → PartialAssign.Agrees cur α →
      PartialAssign.Agrees (cs.foldl (fun acc E =>
        match E.filter (fun l => !(l.falsifiedBy acc)) with
        | [u] =>
            match acc u.var with
            | none => assignSet acc u.var u.sign
            | some _ => acc
        | _ => acc) cur) α := by
    intro cs
    induction cs with
    | nil => intro cur _ hcur; exact hcur
    | cons E Es ih =>
        intro cur hcs hcur
        dsimp only [List.foldl_cons]
        apply ih _ (fun D hD => hcs D (List.mem_cons_of_mem _ hD))
        cases hfilt : E.filter (fun l => !(l.falsifiedBy cur)) with
        | nil => exact hcur
        | cons u rest =>
            cases rest with
            | cons _ _ => exact hcur
            | nil =>
                dsimp only
                cases hcu : cur u.var with
                | some _ => exact hcur
                | none =>
                    refine assignSet_agrees hcur ?_
                    have hE := hcs E List.mem_cons_self
                    obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff E α).mp hE
                    cases hlf : l.falsifiedBy cur with
                    | true =>
                        have hfal : cur l.var = some (!l.sign) := beq_iff_eq.mp hlf
                        have hal := hcur l.var (!l.sign) hfal
                        dsimp only [Lit.eval] at hle
                        rw [hal, bool_not_beq_self_false] at hle
                        cases hle
                    | false =>
                        have hmem : l ∈ E.filter (fun x => !(x.falsifiedBy cur)) :=
                          List.mem_filter.mpr ⟨hl, by rw [hlf]; rfl⟩
                        rw [hfilt, List.mem_singleton] at hmem
                        subst hmem
                        dsimp only [Lit.eval] at hle
                        exact beq_iff_eq.mp hle
  exact hstep F ρ ((CNF.eval_eq_true_iff F α).mp hF) hρ

/-- Soundness of deterministic `unitProp`: any model `α` of `F` agreeing with `ρ` agrees with `unitProp F ρ`. -/
theorem unitProp_agrees {n : Nat} {F : CNF n} {ρ : PartialAssign n} {α : Assignment n}
    (hF : F.eval α = true) (hρ : PartialAssign.Agrees ρ α) :
    PartialAssign.Agrees (unitProp F ρ) α := by
  dsimp only [unitProp]
  suffices h : ∀ (ks : List Nat) (cur : PartialAssign n),
      PartialAssign.Agrees cur α →
      PartialAssign.Agrees (ks.foldl (fun acc _ => unitPropSweep F acc) cur) α from
    h (List.range n) ρ hρ
  intro ks
  induction ks with
  | nil => intro cur hcur; exact hcur
  | cons _ ks ih => intro cur hcur; exact ih _ (unitPropSweep_agrees hF hcur)

/-- Execute an explicit unit-propagation witness chain `steps : List (Clause n × Lit n)` over `F` from `ρ`. -/
def unitPropChain {n : Nat} (F : CNF n) (ρ : PartialAssign n) :
    List (Clause n × Lit n) → Option (PartialAssign n)
  | [] => some ρ
  | (E, u) :: rest =>
      if memBool E F && isUnitClauseUnder ρ E u then
        match ρ u.var with
        | some b => if b == u.sign then unitPropChain F ρ rest else none
        | none => unitPropChain F (assignSet ρ u.var u.sign) rest
      else none

/-- Monotonicity of `unitPropChain` output: every assignment in `ρ` is preserved in `ρ'`. -/
theorem unitPropChain_extends {n : Nat} {F : CNF n} :
    ∀ {steps : List (Clause n × Lit n)} {ρ ρ' : PartialAssign n},
      unitPropChain F ρ steps = some ρ' →
      ∀ v b, ρ v = some b → ρ' v = some b
  | [], _, _, h, _, _, hv => by
      injection h with heq
      subst heq
      exact hv
  | (E, u) :: rest, ρ, ρ', h, v, b, hv => by
      dsimp only [unitPropChain] at h
      cases hok : (memBool E F && isUnitClauseUnder ρ E u) with
      | false =>
          rw [hok] at h
          cases h
      | true =>
          rw [hok, ite_pos_eq rfl] at h
          cases hru : ρ u.var with
          | some bu =>
              rw [hru] at h
              dsimp only at h
              cases hbs : (bu == u.sign) with
              | false =>
                  rw [hbs] at h
                  cases h
              | true =>
                  rw [hbs, ite_pos_eq rfl] at h
                  exact unitPropChain_extends h v b hv
          | none =>
              rw [hru] at h
              dsimp only at h
              refine unitPropChain_extends h v b ?_
              have hvu : v ≠ u.var := fun heq => by
                subst heq
                rw [hru] at hv
                cases hv
              rw [assignSet_ne _ hvu]
              exact hv

/-- Soundness of `unitPropChain`: if `F.eval α = true` and `ρ` agrees with `α`, then `ρ'` agrees with `α`. -/
theorem unitPropChain_agrees {n : Nat} {F : CNF n} {α : Assignment n} (hF : F.eval α = true) :
    ∀ {steps : List (Clause n × Lit n)} {ρ ρ' : PartialAssign n},
      PartialAssign.Agrees ρ α →
      unitPropChain F ρ steps = some ρ' →
      PartialAssign.Agrees ρ' α
  | [], _, _, hρ, h => by
      injection h with heq
      subst heq
      exact hρ
  | (E, u) :: rest, ρ, ρ', hρ, h => by
      dsimp only [unitPropChain] at h
      cases hok : (memBool E F && isUnitClauseUnder ρ E u) with
      | false =>
          rw [hok] at h
          cases h
      | true =>
          rw [hok, ite_pos_eq rfl] at h
          simp only [Bool.and_eq_true, isUnitClauseUnder, List.all_eq_true, Bool.or_eq_true,
            decide_eq_true_eq] at hok
          obtain ⟨hEF, _, hallE⟩ := hok
          have hEeval : E.eval α = true :=
            (CNF.eval_eq_true_iff F α).mp hF E (memBool_iff.mp hEF)
          obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff E α).mp hEeval
          have hlu : l = u := by
            rcases hallE l hl with rfl | hfal
            · rfl
            · have hal := hρ l.var (!l.sign) (beq_iff_eq.mp hfal)
              dsimp only [Lit.eval] at hle
              rw [hal, bool_not_beq_self_false] at hle
              cases hle
          subst l
          have hau : α u.var = u.sign := beq_iff_eq.mp hle
          cases hru : ρ u.var with
          | some bu =>
              rw [hru] at h
              dsimp only at h
              cases hbs : (bu == u.sign) with
              | false =>
                  rw [hbs] at h
                  cases h
              | true =>
                  rw [hbs, ite_pos_eq rfl] at h
                  exact unitPropChain_agrees hF hρ h
          | none =>
              rw [hru] at h
              dsimp only at h
              exact unitPropChain_agrees hF (assignSet_agrees hρ hau) h

/-- Explicit polynomial-time checkable certificate for Reverse Unit Propagation (`F ∧ ¬C ⊢_1 ⊥`). -/
inductive RUPCert (n : Nat) where
  | taut (l : Lit n)
  | chain (steps : List (Clause n × Lit n)) (conflict : Clause n)
  deriving DecidableEq, Repr

/-- Step count of a `RUPCert` (`1` plus propagation chain length). -/
def RUPCert.size {n : Nat} : RUPCert n → Nat
  | .taut _ => 1
  | .chain steps _ => steps.length + 1

/-- Boolean validity check for `RUPCert`: either `C` is tautological on `l`, or `unitPropChain`
starting from `assignNegClause C` reaches a falsified `conflict ∈ F`. -/
def RUPCert.isValid {n : Nat} (F : CNF n) (C : Clause n) : RUPCert n → Bool
  | .taut l => memBool l C && memBool l.neg C
  | .chain steps conflict =>
      match unitPropChain F (assignNegClause C) steps with
      | none => false
      | some ρ' => memBool conflict F && conflict.falsifiedBy ρ'

/-- Reverse Unit Propagation (`RUP F C`, i.e., `F ∧ ¬C ⊢_1 ⊥`). -/
def RUP {n : Nat} (F : CNF n) (C : Clause n) : Prop :=
  ∃ cert : RUPCert n, cert.isValid F C = true

/-- **Soundness of Reverse Unit Propagation (`rupCert_sound`):**
any valid `RUPCert` for `C` over `F` guarantees `C.eval α = true` for every model `α` of `F`. -/
theorem rupCert_sound {n : Nat} {F : CNF n} {C : Clause n} {cert : RUPCert n}
    (hv : cert.isValid F C = true) (α : Assignment n) (hF : F.eval α = true) :
    C.eval α = true := by
  cases cert with
  | taut l =>
      simp only [RUPCert.isValid, Bool.and_eq_true] at hv
      have hl1 := memBool_iff.mp hv.1
      have hl2 := memBool_iff.mp hv.2
      cases hle : l.eval α with
      | true => exact (Clause.eval_eq_true_iff C α).mpr ⟨l, hl1, hle⟩
      | false =>
          refine (Clause.eval_eq_true_iff C α).mpr ⟨l.neg, hl2, ?_⟩
          rw [lit_eval_neg, hle]; rfl
  | chain steps conflict =>
      dsimp only [RUPCert.isValid] at hv
      cases hch : unitPropChain F (assignNegClause C) steps with
      | none => rw [hch] at hv; cases hv
      | some ρ' =>
          rw [hch, Bool.and_eq_true] at hv
          cases hCe : C.eval α with
          | true => rfl
          | false =>
              have hag0 := assignNegClause_agrees_of_eval_false hCe
              have hag' := unitPropChain_agrees hF hag0 hch
              have hconf_true := (CNF.eval_eq_true_iff F α).mp hF conflict (memBool_iff.mp hv.1)
              have hconf_false := falsifiedBy_eval_false hag' hv.2
              rw [hconf_true] at hconf_false
              cases hconf_false

/-- Proposition-level soundness of `RUP F C`. -/
theorem rup_sound {n : Nat} {F : CNF n} {C : Clause n} (h : RUP F C)
    (α : Assignment n) (hF : F.eval α = true) : C.eval α = true := by
  obtain ⟨cert, hv⟩ := h
  exact rupCert_sound hv α hF

/-- Monotonicity of `unitPropChain` with respect to CNF inclusion `F₁ ⊆ F₂`. -/
theorem unitPropChain_mono_cnf {n : Nat} {F₁ F₂ : CNF n} (hsub : ∀ E ∈ F₁, E ∈ F₂) :
    ∀ {steps : List (Clause n × Lit n)} {ρ ρ' : PartialAssign n},
      unitPropChain F₁ ρ steps = some ρ' → unitPropChain F₂ ρ steps = some ρ'
  | [], _, _, h => h
  | (E, u) :: rest, ρ, ρ', h => by
      dsimp only [unitPropChain] at h ⊢
      cases hok : (memBool E F₁ && isUnitClauseUnder ρ E u) with
      | false =>
          rw [hok] at h
          cases h
      | true =>
          rw [hok, ite_pos_eq rfl] at h
          simp only [Bool.and_eq_true] at hok
          have hEF2 : memBool E F₂ = true := memBool_iff.mpr (hsub E (memBool_iff.mp hok.1))
          simp only [hEF2, hok.2, Bool.and_self, ↓reduceIte]
          cases hru : ρ u.var with
          | some b =>
              rw [hru] at h
              dsimp only at h ⊢
              cases hbs : (b == u.sign) with
              | false =>
                  rw [hbs] at h
                  cases h
              | true =>
                  rw [hbs, ite_pos_eq rfl] at h
                  rw [ite_pos_eq rfl]
                  exact unitPropChain_mono_cnf hsub h
          | none =>
              rw [hru] at h
              dsimp only at h ⊢
              exact unitPropChain_mono_cnf hsub h

/-- Monotonicity of `RUPCert.isValid` under CNF inclusion `F₁ ⊆ F₂`. -/
theorem rupCert_mono_cnf {n : Nat} {F₁ F₂ : CNF n} (hsub : ∀ E ∈ F₁, E ∈ F₂)
    {C : Clause n} {cert : RUPCert n} (hv : cert.isValid F₁ C = true) :
    cert.isValid F₂ C = true := by
  cases cert with
  | taut l => exact hv
  | chain steps conflict =>
      dsimp only [RUPCert.isValid] at hv ⊢
      cases hch : unitPropChain F₁ (assignNegClause C) steps with
      | none => rw [hch] at hv; cases hv
      | some ρ' =>
          rw [hch, Bool.and_eq_true] at hv
          rw [unitPropChain_mono_cnf hsub hch]
          exact Bool.and_eq_true_iff.mpr
            ⟨memBool_iff.mpr (hsub conflict (memBool_iff.mp hv.1)), hv.2⟩

/-- Check sequential validity of a `RUP` derivation `lines : List (Clause n × RUPCert n)`. -/
def rupStepsValid {n : Nat} : CNF n → List (Clause n × RUPCert n) → Bool
  | _, [] => true
  | F, (C, cert) :: rest => cert.isValid F C && rupStepsValid (F ++ [C]) rest

/-- Clausal `RUP` refutation deriving `[]` from `cnf` without new variables. -/
structure RUPProof {n : Nat} (cnf : CNF n) where
  steps : List (Clause n × RUPCert n)
  valid : rupStepsValid cnf steps = true
  nonempty : steps ≠ []
  last_nil : (steps.getLast nonempty).1 = []

/-- Total step-plus-propagation size of a `RUPProof`. -/
def RUPProof.size {n : Nat} {cnf : CNF n} (π : RUPProof cnf) : Nat :=
  π.steps.foldl (fun acc p => acc + p.2.size) 0

/-- Soundness of `RUPProof`: any valid `RUPProof cnf` proves `cnf.Unsatisfiable`. -/
theorem rupProof_sound {n : Nat} {cnf : CNF n} (π : RUPProof cnf) : cnf.Unsatisfiable := by
  intro α
  cases hα : cnf.eval α with
  | false => rfl
  | true =>
      exfalso
      have hinv : ∀ (ss : List (Clause n × RUPCert n)) (F : CNF n),
          F.eval α = true → rupStepsValid F ss = true →
          ∀ p ∈ ss, p.1.eval α = true := by
        intro ss
        induction ss with
        | nil => intro _ _ _ _ hp; cases hp
        | cons hd tl ih =>
            intro F hF hv p hp
            simp only [rupStepsValid, Bool.and_eq_true] at hv
            have hC : hd.1.eval α = true := rupCert_sound hv.1 α hF
            rcases List.mem_cons.mp hp with rfl | hmem
            · exact hC
            · refine ih (F ++ [hd.1]) ?_ hv.2 p hmem
              rw [CNF.eval_eq_true_iff] at hF ⊢
              intro D hD
              rcases List.mem_append.mp hD with h1 | h2
              · exact hF D h1
              · obtain rfl := List.mem_singleton.mp h2; exact hC
      have hlast := hinv π.steps cnf hα π.valid
        (π.steps.getLast π.nonempty) (List.getLast_mem π.nonempty)
      rw [π.last_nil] at hlast
      cases hlast

/-- Clausal `RUP` packaged as a `CNFProofSystem`. -/
def rupSystem : CNFProofSystem where
  Proof := RUPProof
  size := RUPProof.size
  sound := rupProof_sound

/-! ### Equivalence `DAGRes ≡_p RUP` (`dagRes_p_equiv_rup`) -/

/-- Locate the first literal `l ∈ c` whose complement `l.neg` also belongs to `c`. -/
def firstTautLit {n : Nat} (c : Clause n) : Option (Lit n) :=
  c.find? (fun l : Lit n => memBool l.neg c)

/-- Build a `.taut` certificate if `c` contains complementary literals, otherwise return `fallback`. -/
def mkTautOrChain {n : Nat} (c : Clause n) (fallback : RUPCert n) : RUPCert n :=
  match firstTautLit c with
  | some l => .taut l
  | none => fallback

private def dagStepToRUPCert {n : Nat} (prev : List (Clause n)) : DAGResStep n → Clause n × RUPCert n
  | .axiomClause c =>
      if isTautClause c = true then (c, mkTautOrChain c (.chain [] c))
      else (c, .chain [] c)
  | .weaken idx c =>
      if isTautClause c = true then (c, mkTautOrChain c (.chain [] (prev.getD idx [])))
      else (c, .chain [] (prev.getD idx []))
  | .resolve v iL iR c =>
      if isTautClause c = true then
        (c, mkTautOrChain c (.chain [] (prev.getD iL [])))
      else if assignNegClause c v == some false then
        (c, .chain [] (prev.getD iL []))
      else
        (c, .chain [(prev.getD iL [], ⟨v, true⟩)] (prev.getD iR []))

/-- Validity and size bound (`≤ 2`) of `mkTautOrChain` on any tautological clause `c`. -/
theorem taut_find_valid {n : Nat} {F : CNF n} {c : Clause n} (fb : RUPCert n)
    (ht : isTautClause c = true) :
    (mkTautOrChain c fb).size ≤ 2 ∧ (mkTautOrChain c fb).isValid F c = true := by
  dsimp only [mkTautOrChain, firstTautLit]
  cases hf : c.find? (fun l : Lit n => memBool l.neg c) with
  | some l =>
      refine ⟨by dsimp only [RUPCert.size, List.length_nil, List.length_cons]; omega, ?_⟩
      dsimp only [RUPCert.isValid]
      exact Bool.and_eq_true_iff.mpr
        ⟨memBool_iff.mpr (List.mem_of_find?_eq_some hf),
         List.find?_some (p := fun x : Lit n => memBool x.neg c) hf⟩
  | none =>
      obtain ⟨l, hl, hnl⟩ := List.any_eq_true.mp ht
      exact False.elim (absurd hnl (List.find?_eq_none.mp hf l hl))

private theorem dagStepToRUPCert_valid {n : Nat} {cnf : CNF n} {prev : List (Clause n)}
    {s : DAGResStep n} (hv : s.isValid cnf prev = true) :
    (dagStepToRUPCert prev s).1 = s.clause ∧
    (dagStepToRUPCert prev s).2.size ≤ 2 ∧
    (dagStepToRUPCert prev s).2.isValid (cnf ++ prev) s.clause = true := by
  cases s with
  | axiomClause c =>
      have hc : c ∈ cnf := of_decide_eq_true hv
      dsimp only [dagStepToRUPCert, DAGResStep.clause]
      refine if ht : isTautClause c = true then ?_ else ?_
      · rw [ite_pos_eq ht]
        exact ⟨rfl, taut_find_valid _ ht⟩
      · rw [ite_neg_eq ht]
        have hnt : isTautClause c = false := Bool.eq_false_iff.mpr ht
        refine ⟨rfl, by dsimp only [RUPCert.size, List.length_nil, List.length_cons]; omega, ?_⟩
        dsimp only [RUPCert.isValid, unitPropChain]
        refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr (List.mem_append_left _ hc), ?_⟩
        exact (Clause.falsifiedBy_iff _ c).mpr (assignNegClause_falsifies_of_not_taut hnt)
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hv
      rcases hg : prev[idx]? with _ | c0
      · rw [hg] at hv; cases hv
      · rw [hg] at hv
        have hgd : prev.getD idx [] = c0 := by
          rw [List.getD_eq_getElem?_getD, hg]; rfl
        dsimp only [dagStepToRUPCert, DAGResStep.clause]
        refine if ht : isTautClause c = true then ?_ else ?_
        · rw [ite_pos_eq ht]
          exact ⟨rfl, taut_find_valid _ ht⟩
        · rw [ite_neg_eq ht, hgd]
          have hnt : isTautClause c = false := Bool.eq_false_iff.mpr ht
          refine ⟨rfl, by dsimp only [RUPCert.size, List.length_nil, List.length_cons]; omega, ?_⟩
          dsimp only [RUPCert.isValid, unitPropChain]
          refine Bool.and_eq_true_iff.mpr
            ⟨memBool_iff.mpr (List.mem_append_right _ (List.mem_of_getElem? hg)), ?_⟩
          refine (Clause.falsifiedBy_iff _ c0).mpr fun l hl => ?_
          have hlc : l ∈ c := of_decide_eq_true (List.all_eq_true.mp hv l hl)
          exact assignNegClause_falsifies_of_not_taut hnt l hlc
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hv
      rcases hL : prev[iL]? with _ | cL
      · rw [hL] at hv; cases hv
      · rcases hR : prev[iR]? with _ | cR
        · rw [hL, hR] at hv; cases hv
        · rw [hL, hR] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
          obtain ⟨⟨⟨hmL, _⟩, hsL⟩, hsR⟩ := hv
          have hgL : prev.getD iL [] = cL := by rw [List.getD_eq_getElem?_getD, hL]; rfl
          have hgR : prev.getD iR [] = cR := by rw [List.getD_eq_getElem?_getD, hR]; rfl
          dsimp only [dagStepToRUPCert, DAGResStep.clause]
          refine if ht : isTautClause c = true then ?_ else ?_
          · rw [ite_pos_eq ht]
            exact ⟨rfl, taut_find_valid _ ht⟩
          · rw [ite_neg_eq ht, hgL, hgR]
            have hnt : isTautClause c = false := Bool.eq_false_iff.mpr ht
            have hfalC := assignNegClause_falsifies_of_not_taut hnt
            have hcL_mem : memBool cL (cnf ++ prev) = true :=
              memBool_iff.mpr (List.mem_append_right _ (List.mem_of_getElem? hL))
            have hcR_mem : memBool cR (cnf ++ prev) = true :=
              memBool_iff.mpr (List.mem_append_right _ (List.mem_of_getElem? hR))
            refine if hfb : (assignNegClause c v == some false) = true then ?_ else ?_
            · rw [ite_pos_eq hfb]
              have hrv : assignNegClause c v = some false := beq_iff_eq.mp hfb
              refine ⟨rfl, by dsimp only [RUPCert.size, List.length_nil, List.length_cons]; omega, ?_⟩
              dsimp only [RUPCert.isValid, unitPropChain]
              rw [hcL_mem, Bool.true_and]
              refine (Clause.falsifiedBy_iff _ cL).mpr fun l hl => ?_
              rcases hsL l hl with rfl | hinc
              · exact hrv
              · exact hfalC l hinc
            · rw [ite_neg_eq hfb]
              refine ⟨rfl, by dsimp only [RUPCert.size, List.length_nil, List.length_cons]; omega, ?_⟩
              dsimp only [RUPCert.isValid, unitPropChain]
              have hunitL : isUnitClauseUnder (assignNegClause c) cL ⟨v, true⟩ = true := by
                dsimp only [isUnitClauseUnder]
                refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr hmL, List.all_eq_true.mpr ?_⟩
                intro l hl
                rcases hsL l hl with rfl | hinc
                · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true rfl))
                · exact Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr (hfalC l hinc)))
              rw [hcL_mem, hunitL, Bool.and_self, ite_pos_eq rfl]
              cases hrv : assignNegClause c v with
              | none =>
                  dsimp only [unitPropChain]
                  rw [hcR_mem, Bool.true_and]
                  refine (Clause.falsifiedBy_iff _ cR).mpr fun l hl => ?_
                  rcases hsR l hl with rfl | hinc
                  · exact assignSet_self _ v true
                  · have hne : l.var ≠ v := fun heq => by
                      have := hfalC l hinc; rw [heq, hrv] at this; cases this
                    rw [assignSet_ne _ hne]; exact hfalC l hinc
              | some b =>
                  cases b with
                  | false => exact False.elim (hfb (beq_iff_eq.mpr hrv))
                  | true =>
                      dsimp only [unitPropChain]
                      simp only [bool_beq_self, ↓reduceIte]
                      rw [hcR_mem, Bool.true_and]
                      refine (Clause.falsifiedBy_iff _ cR).mpr fun l hl => ?_
                      rcases hsR l hl with rfl | hinc
                      · exact hrv
                      · exact hfalC l hinc

private def dagStepsToRUPAux {n : Nat} (prev : List (Clause n)) :
    List (DAGResStep n) → List (Clause n × RUPCert n)
  | [] => []
  | s :: ss => dagStepToRUPCert prev s :: dagStepsToRUPAux (prev ++ [s.clause]) ss

private theorem dagStepsToRUPAux_spec {n : Nat} {cnf : CNF n} :
    ∀ (ss : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid cnf prev ss = true →
      rupStepsValid (cnf ++ prev) (dagStepsToRUPAux prev ss) = true ∧
      (dagStepsToRUPAux prev ss).map Prod.fst = ss.map DAGResStep.clause ∧
      (dagStepsToRUPAux prev ss).foldl (fun acc p => acc + p.2.size) 0 ≤ 2 * ss.length
  | [], _, _ => ⟨rfl, rfl, Nat.zero_le _⟩
  | s :: ss, prev, hv => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      obtain ⟨h1, hsz, hv1⟩ := dagStepToRUPCert_valid (cnf := cnf) hv.1
      obtain ⟨hval2, hmap2, hsz2⟩ := dagStepsToRUPAux_spec ss (prev ++ [s.clause]) hv.2
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [dagStepsToRUPAux, rupStepsValid]
        rw [h1, hv1, Bool.true_and, List.append_assoc]
        exact hval2
      · dsimp only [dagStepsToRUPAux, List.map_cons]
        exact congrArg₂ List.cons h1 hmap2
      · have hfold_add : ∀ (xs : List (Clause n × RUPCert n)) (init : Nat),
            xs.foldl (fun acc p => acc + p.2.size) init =
              init + xs.foldl (fun acc p => acc + p.2.size) 0 := by
          intro xs
          induction xs with
          | nil => intro init; exact (Nat.add_zero init).symm
          | cons p ps ih =>
              intro init
              simp only [List.foldl_cons, Nat.zero_add]
              rw [ih (init + p.2.size), ih p.2.size, Nat.add_assoc]
        dsimp only [dagStepsToRUPAux, List.foldl_cons]
        rw [Nat.zero_add, hfold_add, List.length_cons, Nat.mul_add, Nat.mul_one]
        omega

/-- Compile any `DAGResProof cnf` into a `RUPProof cnf` of size at most `2 * π.size`. -/
def dagResToRUP {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : RUPProof cnf :=
  let out := dagStepsToRUPAux [] π.steps
  have hspec := dagStepsToRUPAux_spec (cnf := cnf) π.steps [] π.valid
  have hmap : out.map Prod.fst = π.steps.map DAGResStep.clause := hspec.2.1
  have hne : out ≠ [] := fun h => by
    have hm := hmap
    rw [h, List.map_nil] at hm
    exact π.nonempty (List.map_eq_nil_iff.mp hm.symm)
  { steps := out
    valid := by simpa only [List.append_nil] using hspec.1
    nonempty := hne
    last_nil := by
      have hm := congrArg (fun l : List (Clause n) => l.getLast?) hmap
      have hne1 : out.map Prod.fst ≠ [] := fun h => hne (List.map_eq_nil_iff.mp h)
      have hne2 : π.steps.map DAGResStep.clause ≠ [] := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
      rw [List.getLast?_eq_some_getLast hne1,
          List.getLast?_eq_some_getLast hne2,
          List.getLast_map, List.getLast_map, Option.some.injEq] at hm
      exact hm.trans π.last_nil }

/-- `dagResToRUP` produces a `RUPProof` of size at most `2 * π.size`. -/
theorem dagResToRUP_size {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    (dagResToRUP π).size ≤ 2 * π.size :=
  (dagStepsToRUPAux_spec (cnf := cnf) π.steps [] π.valid).2.2

/-- Incremental validated `DAGRes` proof buffer for compiling clausal & `ER` derivations. -/
structure DAGResBuilder {n : Nat} (cnf : CNF n) where
  steps : List (DAGResStep n)
  lines : List (Clause n)
  valid : dagStepsValid cnf [] steps = true
  lines_eq : lines = steps.map DAGResStep.clause

/-- Empty `DAGResBuilder` with zero steps. -/
def DAGResBuilder.empty {n : Nat} (cnf : CNF n) : DAGResBuilder cnf where
  steps := []
  lines := []
  valid := rfl
  lines_eq := rfl

/-- Assertion that clause `D` sits at index `i` in `b.lines`. -/
def DAGResBuilder.HasClause {n : Nat} {cnf : CNF n} (b : DAGResBuilder cnf)
    (i : Nat) (D : Clause n) : Prop :=
  b.lines[i]? = some D

private theorem dagStepsValid_snoc {n : Nat} {cnf : CNF n} (steps : List (DAGResStep n))
    (s : DAGResStep n) (hv : dagStepsValid cnf [] steps = true)
    (hs : s.isValid cnf (steps.map DAGResStep.clause) = true) :
    dagStepsValid cnf [] (steps ++ [s]) = true := by
  suffices h : ∀ (ss : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid cnf prev ss = true →
      s.isValid cnf (prev ++ ss.map DAGResStep.clause) = true →
      dagStepsValid cnf prev (ss ++ [s]) = true from
    h steps [] hv (by simpa using hs)
  intro ss
  induction ss with
  | nil =>
      intro prev _ hs0
      simp only [List.map_nil, List.append_nil] at hs0
      simp only [List.nil_append, dagStepsValid, hs0, Bool.and_true]
  | cons t ts ih =>
      intro prev hvt hst
      simp only [dagStepsValid, Bool.and_eq_true] at hvt
      simp only [List.cons_append, dagStepsValid, Bool.and_eq_true]
      refine ⟨hvt.1, ih (prev ++ [t.clause]) hvt.2 ?_⟩
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hst

/-- Append one valid `DAGResStep` to `b`, returning `(b', idx)` with `b'.HasClause idx s.clause`. -/
def DAGResBuilder.push {n : Nat} {cnf : CNF n} (b : DAGResBuilder cnf) (s : DAGResStep n)
    (hs : s.isValid cnf b.lines = true) :
    { r : DAGResBuilder cnf × Nat //
      r.1.steps.length = b.steps.length + 1 ∧
      r.1.steps ≠ [] ∧
      r.2 = b.lines.length ∧
      r.1.HasClause r.2 s.clause ∧
      (∀ i D, b.HasClause i D → r.1.HasClause i D) ∧
      (∀ hne : r.1.steps ≠ [], (r.1.steps.getLast hne).clause = s.clause) } :=
  let b' : DAGResBuilder cnf :=
    { steps := b.steps ++ [s]
      lines := b.lines ++ [s.clause]
      valid := dagStepsValid_snoc b.steps s b.valid (b.lines_eq ▸ hs)
      lines_eq := by rw [b.lines_eq, List.map_append, List.map_singleton] }
  ⟨(b', b.lines.length), by simp [b'], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
   rfl,
   by dsimp only [DAGResBuilder.HasClause, b']
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl,
   fun i D hi => by
      dsimp only [DAGResBuilder.HasClause, b'] at hi ⊢
      have hlt : i < b.lines.length := (List.getElem?_eq_some_iff.mp hi).1
      rw [List.getElem?_append_left hlt]; exact hi,
   fun _ => by
      dsimp only [b']
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]⟩

/-- Constructively locate an index `i` with `lines[i]? = some D` given `D ∈ lines`. -/
def findClauseIdx {n : Nat} : (lines : List (Clause n)) → (D : Clause n) → D ∈ lines →
    { i : Nat // lines[i]? = some D }
  | [], _, h => False.elim (by cases h)
  | E :: rest, D, h =>
      if heq : E = D then
        ⟨0, by subst heq; rfl⟩
      else
        have hrest : D ∈ rest := (List.mem_cons.mp h).resolve_left (Ne.symm heq)
        let ⟨i, hi⟩ := findClauseIdx rest D hrest
        ⟨i + 1, hi⟩

/-- Ensure clause `D ∈ cnf ∨ D ∈ b.lines` is available at a concrete index in `DAGResBuilder`. -/
def emitAvailClause {n : Nat} {cnf : CNF n} (b : DAGResBuilder cnf) (D : Clause n)
    (h : D ∈ cnf ∨ D ∈ b.lines) :
    { r : DAGResBuilder cnf × Nat //
      r.1.steps.length ≤ b.steps.length + 1 ∧
      r.1.HasClause r.2 D ∧
      (∀ i E, b.HasClause i E → r.1.HasClause i E) } :=
  if hcnf : D ∈ cnf then
    let p := b.push (.axiomClause D) (decide_eq_true hcnf)
    ⟨p.1, Nat.le_of_eq p.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1⟩
  else
    have hlines : D ∈ b.lines := h.resolve_left hcnf
    let ⟨i, hi⟩ := findClauseIdx b.lines D hlines
    ⟨(b, i), Nat.le_succ _, hi, fun _ _ hx => hx⟩

private theorem not_taut_of_falsifiedBy {n : Nat} {ρ : PartialAssign n} {E : Clause n}
    (hf : E.falsifiedBy ρ = true) : isTautClause E = false := by
  cases ht : isTautClause E with
  | false => rfl
  | true =>
      obtain ⟨l, hl, hnl⟩ := List.any_eq_true.mp ht
      have h1 := (Clause.falsifiedBy_iff ρ E).mp hf l hl
      have h2 := (Clause.falsifiedBy_iff ρ E).mp hf l.neg (memBool_iff.mp hnl)
      dsimp only [Lit.neg] at h2
      rw [h1] at h2
      injection h2 with h2'
      cases hs : l.sign <;> simp [hs] at h2'

private theorem not_taut_of_unit_unassigned {n : Nat} {ρ : PartialAssign n} {E : Clause n}
    {u : Lit n} (hunit : isUnitClauseUnder ρ E u = true) (hu : ρ u.var = none) :
    isTautClause E = false := by
  cases ht : isTautClause E with
  | false => rfl
  | true =>
      simp only [isUnitClauseUnder, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hunit
      obtain ⟨x, hx, hnx⟩ := List.any_eq_true.mp ht
      have hnx' := memBool_iff.mp hnx
      rcases hunit.2 x hx with rfl | hfx
      · rcases hunit.2 x.neg hnx' with heq | hfnx
        · exact False.elim (lit_neg_ne_self x heq)
        · have h1 : ρ x.var = some (!x.neg.sign) := beq_iff_eq.mp hfnx
          rw [hu] at h1; cases h1
      · rcases hunit.2 x.neg hnx' with heq | hfnx
        · have h1 : ρ x.var = some (!x.sign) := beq_iff_eq.mp hfx
          have hv : x.var = u.var := by
            have := congrArg (fun y : Lit n => y.var) heq
            exact this
          rw [hv, hu] at h1; cases h1
        · have h1 : ρ x.var = some (!x.sign) := beq_iff_eq.mp hfx
          have h2 : ρ x.var = some (!x.neg.sign) := beq_iff_eq.mp hfnx
          dsimp only [Lit.neg] at h2
          rw [h1] at h2
          injection h2 with h2'
          cases hs : x.sign <;> simp [hs] at h2'

/-- Emit a single resolution step in `DAGResBuilder` resolving `u ∈ E` against `u.neg ∈ D1`. -/
def emitResolveOnLit {n : Nat} {cnf : CNF n} (b : DAGResBuilder cnf)
    (u : Lit n) (iE iD : Nat) (E D1 : Clause n)
    (hE : b.HasClause iE E) (hD : b.HasClause iD D1)
    (huE : u ∈ E) (hunD : u.neg ∈ D1) :
    { r : DAGResBuilder cnf × Nat × Clause n //
      r.1.steps.length = b.steps.length + 1 ∧
      r.1.HasClause r.2.1 r.2.2 ∧
      (∀ i X, b.HasClause i X → r.1.HasClause i X) ∧
      (∀ l ∈ r.2.2, (l ∈ E ∧ l ≠ u) ∨ (l ∈ D1 ∧ l ≠ u.neg)) } :=
  let outC : Clause n := E.filter (fun l => decide (l ≠ u)) ++ D1.filter (fun l => decide (l ≠ u.neg))
  if hus : u.sign = true then
    have hu_eq : u = ⟨u.var, true⟩ := by rcases u with ⟨v, s⟩; dsimp only at hus; subst hus; rfl
    have hun_eq : u.neg = ⟨u.var, false⟩ := by rcases u with ⟨v, s⟩; dsimp only at hus; subst hus; rfl
    have hv : (DAGResStep.resolve u.var iE iD outC).isValid cnf b.lines = true := by
      dsimp only [DAGResStep.isValid]
      rw [hE, hD]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      refine ⟨⟨⟨hu_eq ▸ huE, hun_eq ▸ hunD⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
      · refine if heq : lt = u then ?_ else ?_
        · exact Or.inl (heq.trans hu_eq)
        · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩))
      · refine if heq : lt = u.neg then ?_ else ?_
        · exact Or.inl (heq.trans hun_eq)
        · exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩))
    let p := b.push (.resolve u.var iE iD outC) hv
    ⟨(p.1.1, p.1.2, outC), p.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, fun l hl => by
      rcases List.mem_append.mp hl with h1 | h2
      · obtain ⟨hm, hne⟩ := List.mem_filter.mp h1
        exact Or.inl ⟨hm, of_decide_eq_true hne⟩
      · obtain ⟨hm, hne⟩ := List.mem_filter.mp h2
        exact Or.inr ⟨hm, of_decide_eq_true hne⟩⟩
  else
    have huf : u.sign = false := Bool.eq_false_iff.mpr hus
    have hu_eq : u = ⟨u.var, false⟩ := by rcases u with ⟨v, s⟩; dsimp only at huf; subst huf; rfl
    have hun_eq : u.neg = ⟨u.var, true⟩ := by rcases u with ⟨v, s⟩; dsimp only at huf; subst huf; rfl
    have hv : (DAGResStep.resolve u.var iD iE outC).isValid cnf b.lines = true := by
      dsimp only [DAGResStep.isValid]
      rw [hD, hE]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      refine ⟨⟨⟨hun_eq ▸ hunD, hu_eq ▸ huE⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
      · refine if heq : lt = u.neg then ?_ else ?_
        · exact Or.inl (heq.trans hun_eq)
        · exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩))
      · refine if heq : lt = u then ?_ else ?_
        · exact Or.inl (heq.trans hu_eq)
        · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩))
    let p := b.push (.resolve u.var iD iE outC) hv
    ⟨(p.1.1, p.1.2, outC), p.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, fun l hl => by
      rcases List.mem_append.mp hl with h1 | h2
      · obtain ⟨hm, hne⟩ := List.mem_filter.mp h1
        exact Or.inl ⟨hm, of_decide_eq_true hne⟩
      · obtain ⟨hm, hne⟩ := List.mem_filter.mp h2
        exact Or.inr ⟨hm, of_decide_eq_true hne⟩⟩

private def rupBacktrack {n : Nat} {cnf : CNF n} (F : CNF n) :
    (ch : List (Clause n × Lit n)) → (ρ ρ' : PartialAssign n) →
    unitPropChain F ρ ch = some ρ' →
    (b : DAGResBuilder cnf) →
    (∀ E ∈ F, isTautClause E = true ∨ E ∈ cnf ∨ E ∈ b.lines) →
    (idxD : Nat) → (D : Clause n) → b.HasClause idxD D → D.falsifiedBy ρ' = true →
    { r : DAGResBuilder cnf × Nat × Clause n //
      r.1.steps.length ≤ b.steps.length + 2 * ch.length ∧
      r.1.HasClause r.2.1 r.2.2 ∧
      (∀ i X, b.HasClause i X → r.1.HasClause i X) ∧
      r.2.2.falsifiedBy ρ = true }
  | [], ρ, _, hch, b, _, idxD, D, hD, hf =>
      ⟨(b, idxD, D), by simp, hD, fun _ _ hx => hx, by injection hch with heq; subst heq; exact hf⟩
  | (E, u) :: rest, ρ, ρ', hch, b, hF, idxD, D, hD, hf => by
      dsimp only [unitPropChain] at hch
      if hok : (memBool E F && isUnitClauseUnder ρ E u) = true then
        rw [ite_pos_eq hok] at hch
        have hok' := Bool.and_eq_true_iff.mp hok
        have hEF : E ∈ F := memBool_iff.mp hok'.1
        cases hru : ρ u.var with
        | some bu =>
            rw [hru] at hch
            dsimp only at hch
            if hbs : (bu == u.sign) = true then
              rw [ite_pos_eq hbs] at hch
              have sub := rupBacktrack F rest ρ ρ' hch b hF idxD D hD hf
              exact ⟨sub.1, Nat.le_trans sub.2.1 (by simp only [List.length_cons]; omega),
                sub.2.2.1, sub.2.2.2.1, sub.2.2.2.2⟩
            else
              rw [ite_neg_eq hbs] at hch
              cases hch
        | none =>
            rw [hru] at hch
            dsimp only at hch
            have sub := rupBacktrack F rest (assignSet ρ u.var u.sign) ρ' hch b hF idxD D hD hf
            obtain ⟨⟨b1, idx1, D1⟩, hlen1, hD1, hold1, hf1⟩ := sub
            dsimp only at hlen1 hD1 hold1 hf1
            have hF1 : ∀ X ∈ F, isTautClause X = true ∨ X ∈ cnf ∨ X ∈ b1.lines := fun X hX => by
              rcases hF X hX with ht | hc | hl
              · exact Or.inl ht
              · exact Or.inr (Or.inl hc)
              · obtain ⟨i, hi⟩ := findClauseIdx b.lines X hl
                exact Or.inr (Or.inr (List.mem_of_getElem? (hold1 i X hi)))
            if hun : memBool u.neg D1 = true then
              have hntE : isTautClause E = false := not_taut_of_unit_unassigned hok'.2 hru
              have hEavail : E ∈ cnf ∨ E ∈ b1.lines := by
                rcases hF1 E hEF with ht | h2
                · rw [hntE] at ht; cases ht
                · exact h2
              let eE := emitAvailClause b1 E hEavail
              have hD1' : eE.1.1.HasClause idx1 D1 := eE.2.2.2 idx1 D1 hD1
              have huE : u ∈ E := memBool_iff.mp (Bool.and_eq_true_iff.mp hok'.2).1
              let res := emitResolveOnLit eE.1.1 u eE.1.2 idx1 E D1 eE.2.2.1 hD1' huE
                (memBool_iff.mp hun)
              refine ⟨res.1, ?_, res.2.2.1, fun i X hi => res.2.2.2.1 i X (eE.2.2.2 i X (hold1 i X hi)), ?_⟩
              · have h1 := eE.2.1
                have h2 := res.2.1
                simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
                omega
              · refine (Clause.falsifiedBy_iff ρ res.1.2.2).mpr fun l hl => ?_
                rcases res.2.2.2.2 l hl with ⟨hlE, hlne⟩ | ⟨hlD1, hlne⟩
                · have hall := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hok'.2).2 l hlE
                  rcases Bool.or_eq_true_iff.mp hall with heq | hfal
                  · exact False.elim (hlne (of_decide_eq_true heq))
                  · exact beq_iff_eq.mp hfal
                · have hf_l := (Clause.falsifiedBy_iff _ D1).mp hf1 l hlD1
                  have hne_v : l.var ≠ u.var := fun hv => by
                    rw [hv, assignSet_self] at hf_l
                    injection hf_l with hs
                    apply hlne
                    rcases l with ⟨lv, ls⟩; rcases u with ⟨uv, us⟩
                    dsimp only [Lit.neg] at hv hs ⊢
                    subst hv
                    have hls : ls = !us := by cases ls <;> cases us <;> first | rfl | cases hs
                    subst hls; rfl
                  rwa [assignSet_ne _ hne_v] at hf_l
            else
              refine ⟨(b1, idx1, D1), Nat.le_trans hlen1 (by simp only [List.length_cons]; omega), hD1, hold1, ?_⟩
              refine (Clause.falsifiedBy_iff ρ D1).mpr fun l hl => ?_
              have hf_l := (Clause.falsifiedBy_iff _ D1).mp hf1 l hl
              have hne_v : l.var ≠ u.var := fun hv => by
                rw [hv, assignSet_self] at hf_l
                injection hf_l with hs
                have heq_neg : l = u.neg := by
                  rcases l with ⟨lv, ls⟩; rcases u with ⟨uv, us⟩
                  dsimp only [Lit.neg] at hv hs ⊢
                  subst hv
                  have hls : ls = !us := by cases ls <;> cases us <;> first | rfl | cases hs
                  subst hls; rfl
                exact hun (memBool_iff.mpr (heq_neg ▸ hl))
              rwa [assignSet_ne _ hne_v] at hf_l
      else
        rw [ite_neg_eq hok] at hch
        cases hch

/-- Compile a single valid `RUPCert` step over `F` into `≤ 2 * cert.size` `DAGResBuilder` steps. -/
def rupStepToDAG {n : Nat} {cnf : CNF n} (F : CNF n) (C : Clause n) (cert : RUPCert n)
    (hv : cert.isValid F C = true) (b : DAGResBuilder cnf)
    (hF : ∀ E ∈ F, isTautClause E = true ∨ E ∈ cnf ∨ E ∈ b.lines) :
    { b' : DAGResBuilder cnf //
      b'.steps.length ≤ b.steps.length + 2 * cert.size ∧
      (∀ i X, b.HasClause i X → b'.HasClause i X) ∧
      (isTautClause C = false → C ∈ b'.lines) ∧
      (∀ E ∈ F ++ [C], isTautClause E = true ∨ E ∈ cnf ∨ E ∈ b'.lines) } := by
  refine if ht : isTautClause C = true then ?_ else ?_
  · refine ⟨b, Nat.le_add_right _ _, fun _ _ hx => hx, (fun hf => by rw [ht] at hf; cases hf), ?_⟩
    intro E hE
    rcases List.mem_append.mp hE with h1 | h2
    · exact hF E h1
    · obtain rfl := List.mem_singleton.mp h2; exact Or.inl ht
  · have hnt : isTautClause C = false := Bool.eq_false_iff.mpr ht
    cases cert with
    | taut l =>
        simp only [RUPCert.isValid, Bool.and_eq_true] at hv
        have ht' : isTautClause C = true := List.any_eq_true.mpr ⟨l, memBool_iff.mp hv.1, hv.2⟩
        exact False.elim (ht ht')
    | chain ch conflict =>
        dsimp only [RUPCert.isValid] at hv
        cases hch : unitPropChain F (assignNegClause C) ch with
        | none => rw [hch] at hv; cases hv
        | some ρ' =>
            rw [hch, Bool.and_eq_true] at hv
            have hntConf : isTautClause conflict = false := not_taut_of_falsifiedBy hv.2
            have hConfAvail : conflict ∈ cnf ∨ conflict ∈ b.lines := by
              rcases hF conflict (memBool_iff.mp hv.1) with htc | h2
              · rw [hntConf] at htc; cases htc
              · exact h2
            let eConf := emitAvailClause b conflict hConfAvail
            have hF_conf : ∀ E ∈ F, isTautClause E = true ∨ E ∈ cnf ∨ E ∈ eConf.1.1.lines := fun E hE => by
              rcases hF E hE with htc | hc | hl
              · exact Or.inl htc
              · exact Or.inr (Or.inl hc)
              · obtain ⟨i, hi⟩ := findClauseIdx b.lines E hl
                exact Or.inr (Or.inr (List.mem_of_getElem? (eConf.2.2.2 i E hi)))
            let bt := rupBacktrack F ch (assignNegClause C) ρ' hch eConf.1.1 hF_conf
              eConf.1.2 conflict eConf.2.2.1 hv.2
            have hsubC : (DAGResStep.weaken bt.1.2.1 C).isValid cnf bt.1.1.lines = true := by
              dsimp only [DAGResStep.isValid]
              rw [bt.2.2.1]
              refine List.all_eq_true.mpr fun lt hlt => decide_eq_true ?_
              have hf0 := (Clause.falsifiedBy_iff _ bt.1.2.2).mp bt.2.2.2.2 lt hlt
              have hm := assignNegClause_some_mem hf0
              rcases lt with ⟨v, (_ | _)⟩ <;> exact hm
            let pW := bt.1.1.push (.weaken bt.1.2.1 C) hsubC
            refine ⟨pW.1.1, ?_, ?_, ?_, ?_⟩
            · have h1 := eConf.2.1
              have h2 := bt.2.1
              have h3 := pW.2.1
              dsimp only [RUPCert.size]
              omega
            · intro i X hi
              exact pW.2.2.2.2.2.1 i X (bt.2.2.2.1 i X (eConf.2.2.2 i X hi))
            · intro _
              exact List.mem_of_getElem? pW.2.2.2.2.1
            · intro E hE
              rcases List.mem_append.mp hE with h1 | h2
              · rcases hF E h1 with htc | hc | hl
                · exact Or.inl htc
                · exact Or.inr (Or.inl hc)
                · obtain ⟨i, hi⟩ := findClauseIdx b.lines E hl
                  exact Or.inr (Or.inr (List.mem_of_getElem?
                    (pW.2.2.2.2.2.1 i E (bt.2.2.2.1 i E (eConf.2.2.2 i E hi)))))
              · obtain rfl := List.mem_singleton.mp h2
                exact Or.inr (Or.inr (List.mem_of_getElem? pW.2.2.2.2.1))

private theorem rupCert_foldl_add {n : Nat} (xs : List (Clause n × RUPCert n)) (init : Nat) :
    xs.foldl (fun acc p => acc + p.2.size) init =
      init + xs.foldl (fun acc p => acc + p.2.size) 0 := by
  induction xs generalizing init with
  | nil => exact (Nat.add_zero init).symm
  | cons p ps ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + p.2.size), ih p.2.size, Nat.add_assoc]

private def rupStepsToDAGLoop {n : Nat} {cnf : CNF n}
    (ss : List (Clause n × RUPCert n)) :
    (F : CNF n) → rupStepsValid F ss = true → (b : DAGResBuilder cnf) →
    (∀ E ∈ F, isTautClause E = true ∨ E ∈ cnf ∨ E ∈ b.lines) →
    { b' : DAGResBuilder cnf //
      b'.steps.length ≤ b.steps.length + 2 * ss.foldl (fun acc p => acc + p.2.size) 0 ∧
      (∀ i X, b.HasClause i X → b'.HasClause i X) ∧
      (∀ p ∈ ss, isTautClause p.1 = false → p.1 ∈ b'.lines) } :=
  match ss with
  | [] => fun _ _ b _ =>
      ⟨b, by simp, fun _ _ hx => hx, fun _ hp => False.elim (by cases hp)⟩
  | (C, cert) :: rest => fun F hv b hF =>
      have hv' := Bool.and_eq_true_iff.mp hv
      let step1 := rupStepToDAG F C cert hv'.1 b hF
      let sub := rupStepsToDAGLoop rest (F ++ [C]) hv'.2 step1.1 step1.2.2.2.2
      ⟨sub.1,
       by
         have h1 := step1.2.1
         have h2 := sub.2.1
         dsimp only [List.foldl_cons]
         rw [Nat.zero_add, rupCert_foldl_add rest cert.size, Nat.mul_add]
         omega,
       fun i X hi => sub.2.2.1 i X (step1.2.2.1 i X hi),
       fun p hp hnt => by
         rcases List.mem_cons.mp hp with rfl | hmem
         · obtain ⟨i, hi⟩ := findClauseIdx step1.1.lines C (step1.2.2.2.1 hnt)
           exact List.mem_of_getElem? (sub.2.2.1 i C hi)
         · exact sub.2.2.2 p hmem hnt⟩
termination_by structural ss

/-- Compile any `RUPProof cnf` into a `DAGResProof cnf` of size at most `2 * π.size + 1`. -/
def rupToDAGRes {n : Nat} {cnf : CNF n} (π : RUPProof cnf) : DAGResProof cnf :=
  let b0 := DAGResBuilder.empty cnf
  let res := rupStepsToDAGLoop π.steps cnf π.valid b0 (fun _ hE => Or.inr (Or.inl hE))
  have hnil_mem : ([] : Clause n) ∈ res.1.lines := by
    have hlast := res.2.2.2 (π.steps.getLast π.nonempty) (List.getLast_mem π.nonempty)
    rw [π.last_nil] at hlast
    exact hlast rfl
  let ⟨idx0, hidx0⟩ := findClauseIdx res.1.lines [] hnil_mem
  have hwVal : (DAGResStep.weaken idx0 []).isValid cnf res.1.lines = true := by
    dsimp only [DAGResStep.isValid]; rw [hidx0]; rfl
  let fin := res.1.push (.weaken idx0 []) hwVal
  { steps := fin.1.1.steps
    valid := fin.1.1.valid
    nonempty := fin.2.2.1
    last_nil := fin.2.2.2.2.2.2 fin.2.2.1 }

/-- `rupToDAGRes` produces a `DAGResProof` of size at most `2 * π.size + 1`. -/
theorem rupToDAGRes_size {n : Nat} {cnf : CNF n} (π : RUPProof cnf) :
    (rupToDAGRes π).size ≤ 2 * π.size + 1 := by
  dsimp only [rupToDAGRes, DAGResProof.size, RUPProof.size]
  let b0 := DAGResBuilder.empty cnf
  let res := rupStepsToDAGLoop π.steps cnf π.valid b0 (fun _ hE => Or.inr (Or.inl hE))
  have h1 := res.2.1
  simp only [b0, DAGResBuilder.empty, List.length_nil, Nat.zero_add] at h1
  simp only [DAGResBuilder.push, List.length_append, List.length_singleton]
  exact Nat.succ_le_succ h1

/-- **`DAGRes ≡_p RUP` (`dagRes_p_equiv_rup`, `[propext, Quot.sound]`):**
general DAG Resolution and Reverse Unit Propagation (`RUP`) mutually `p`-simulate each other
with linear size bounds (`≤ 2 * S` and `≤ 2 * S + 1`). -/
theorem dagRes_p_equiv_rup :
    PSimulates rupSystem dagResSystem ∧ PSimulates dagResSystem rupSystem := by
  refine ⟨⟨2, 1, fun {n cnf} (π : DAGResProof cnf) => ⟨dagResToRUP π, ?_⟩⟩,
          ⟨2, 1, fun {n cnf} (π : RUPProof cnf) => ⟨rupToDAGRes π, ?_⟩⟩⟩
  · dsimp only [rupSystem, dagResSystem]
    have h := dagResToRUP_size π
    rw [Nat.pow_one]; omega
  · dsimp only [rupSystem, dagResSystem]
    have h := rupToDAGRes_size π
    rw [Nat.pow_one]; omega

/-! ### Heule–Biere–Wetzler (2017) `RAT`, `SPR`, and `PR` Without New Variables -/

/-- Evaluate a literal under a partial assignment `ω : PartialAssign n`. -/
def evalLitPartial {n : Nat} (ω : PartialAssign n) (l : Lit n) : Option Bool :=
  match ω l.var with
  | none => none
  | some b => some (b == l.sign)

/-- Evaluate a clause under a partial assignment `ω`:
returns `some true` if `ω` satisfies some literal of `C`, `some false` if `ω` falsifies all literals
of `C`, and `none` otherwise. -/
def evalClausePartial {n : Nat} (ω : PartialAssign n) (C : Clause n) : Option Bool :=
  if C.any (fun l => ω l.var == some l.sign) then some true
  else if C.falsifiedBy ω then some false
  else none

/-- `evalClausePartial ω C = some true` iff `ω` satisfies at least one literal of `C`. -/
theorem evalClausePartial_eq_some_true_iff {n : Nat} (ω : PartialAssign n) (C : Clause n) :
    evalClausePartial ω C = some true ↔ ∃ l ∈ C, ω l.var = some l.sign := by
  dsimp only [evalClausePartial]
  refine if h : C.any (fun l => ω l.var == some l.sign) = true then ?_ else ?_
  · rw [ite_pos_eq h]
    obtain ⟨l, hl, hb⟩ := List.any_eq_true.mp h
    exact ⟨fun _ => ⟨l, hl, beq_iff_eq.mp hb⟩, fun _ => rfl⟩
  · rw [ite_neg_eq h]
    constructor
    · intro hs
      cases hf : C.falsifiedBy ω with
      | true =>
          rw [hf, ite_pos_eq rfl] at hs
          injection hs with hs'
          cases hs'
      | false =>
          rw [hf] at hs
          cases hs
    · rintro ⟨l, hl, heq⟩
      exact False.elim (h (List.any_eq_true.mpr ⟨l, hl, beq_iff_eq.mpr heq⟩))

/-- Reduce a single clause `D` under partial assignment `ω` (`D|_ω`):
returns `none` if `ω` satisfies `D`, else removes all literals falsified by `ω`. -/
def reduceClause {n : Nat} (ω : PartialAssign n) (D : Clause n) : Option (Clause n) :=
  if evalClausePartial ω D == some true then none
  else some (D.filter (fun l => !(l.falsifiedBy ω)))

/-- Reduce a CNF formula `F` under partial assignment `ω` (`F|_ω`). -/
def reduceCNF {n : Nat} (ω : PartialAssign n) (F : CNF n) : CNF n :=
  F.filterMap (reduceClause ω)

/-- Witness-repaired total assignment `patchAssign α ω`:
takes `ω(v)` on `dom(ω)` and falls back to `α(v)` elsewhere. -/
def patchAssign {n : Nat} (α : Assignment n) (ω : PartialAssign n) : Assignment n :=
  fun v => (ω v).getD (α v)

/-- If `evalClausePartial ω C = some true`, then `patchAssign α ω` satisfies `C` for every `α`. -/
theorem eval_patchAssign_of_evalClausePartial_true {n : Nat} {ω : PartialAssign n} {C : Clause n}
    (hω : evalClausePartial ω C = some true) (α : Assignment n) :
    C.eval (patchAssign α ω) = true := by
  obtain ⟨l, hl, hlv⟩ := (evalClausePartial_eq_some_true_iff ω C).mp hω
  refine (Clause.eval_eq_true_iff C (patchAssign α ω)).mpr ⟨l, hl, ?_⟩
  dsimp only [Lit.eval, patchAssign]
  rw [hlv, Option.getD_some]
  exact bool_beq_self l.sign

/-- **Fundamental Reduction-vs-Patch Identity:**
evaluating `F|_ω` (`reduceCNF ω F`) on `α` equals evaluating `F` on `patchAssign α ω`. -/
theorem eval_reduceCNF_eq_patchAssign {n : Nat} (ω : PartialAssign n) (F : CNF n)
    (α : Assignment n) :
    (reduceCNF ω F).eval α = F.eval (patchAssign α ω) := by
  induction F with
  | nil => rfl
  | cons D Ds ih =>
      dsimp only [reduceCNF, List.filterMap_cons, reduceClause]
      refine if hsat : (evalClausePartial ω D == some true) = true then ?_ else ?_
      · rw [ite_pos_eq hsat]
        have hDsat : evalClausePartial ω D = some true := beq_iff_eq.mp hsat
        have hDpatch : D.eval (patchAssign α ω) = true :=
          eval_patchAssign_of_evalClausePartial_true hDsat α
        change CNF.eval (reduceCNF ω Ds) α = (D.eval (patchAssign α ω) && CNF.eval Ds (patchAssign α ω))
        rw [hDpatch, Bool.true_and]
        exact ih
      · rw [ite_neg_eq hsat]
        change (Clause.eval (D.filter (fun l => !(l.falsifiedBy ω))) α && CNF.eval (reduceCNF ω Ds) α) =
          (D.eval (patchAssign α ω) && CNF.eval Ds (patchAssign α ω))
        rw [ih]
        congr 1
        have hno_sat : ∀ l ∈ D, ω l.var ≠ some l.sign := fun l hl heq =>
          hsat (beq_iff_eq.mpr ((evalClausePartial_eq_some_true_iff ω D).mpr ⟨l, hl, heq⟩))
        apply Bool.eq_iff_iff.mpr
        rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
        constructor
        · rintro ⟨l, hlf, hle⟩
          obtain ⟨hlD, hnf⟩ := List.mem_filter.mp hlf
          refine ⟨l, hlD, ?_⟩
          cases hωv : ω l.var with
          | none =>
              dsimp only [Lit.eval, patchAssign]
              rw [hωv]; exact hle
          | some b =>
              cases hbs : (b == l.sign) with
              | true => exact False.elim (hno_sat l hlD (hωv.trans (congrArg some (beq_iff_eq.mp hbs))))
              | false =>
                  have hb_not : b = !l.sign := by
                    cases b <;> cases hs : l.sign <;> rw [hs] at hbs <;> first | rfl | cases hbs
                  have hfal : l.falsifiedBy ω = true := by
                    dsimp only [Lit.falsifiedBy]
                    rw [hωv, hb_not]
                    cases l.sign <;> rfl
                  rw [hfal] at hnf; cases hnf
        · rintro ⟨l, hlD, hle⟩
          cases hωv : ω l.var with
          | none =>
              have hnf : l.falsifiedBy ω = false := by dsimp only [Lit.falsifiedBy]; rw [hωv]; rfl
              refine ⟨l, List.mem_filter.mpr ⟨hlD, by rw [hnf]; rfl⟩, ?_⟩
              dsimp only [Lit.eval, patchAssign] at hle ⊢
              rwa [hωv] at hle
          | some b =>
              cases hbs : (b == l.sign) with
              | true => exact False.elim (hno_sat l hlD (hωv.trans (congrArg some (beq_iff_eq.mp hbs))))
              | false =>
                  dsimp only [Lit.eval, patchAssign] at hle
                  rw [hωv, Option.getD_some, hbs] at hle
                  cases hle

/-- Sum of `RUPCert.size` across an association list of clause certificates. -/
def certsSize {n : Nat} (certs : List (Clause n × RUPCert n)) : Nat :=
  certs.foldl (fun acc p => acc + p.2.size) 0

/-- **Resolution Asymmetric Tautology Step (`RATStep F C ℓ`, without new variables):**
pivot `ℓ ∈ C` such that for every `D ∈ F` containing `ℓ.neg`, `F ⊢_1 C ∪ (D \ {ℓ.neg})`. -/
structure RATStep {n : Nat} (F : CNF n) (C : Clause n) (ℓ : Lit n) where
  pivot_mem : ℓ ∈ C
  certs : List (Clause n × RUPCert n)
  valid_certs :
    (F.filter (fun D => memBool ℓ.neg D)).all (fun D =>
      certs.any (fun p =>
        decide (p.1 = D) &&
        p.2.isValid F (C ++ D.filter (fun m => decide (m ≠ ℓ.neg))))) = true

/-- **Propagation Redundancy Step (`PRStep F C ω`, Heule–Biere–Wetzler 2017, without new variables):**
partial assignment `ω` over `Fin n` satisfying `evalClausePartial ω C = some true` (`ω ⊨ C`) together
with polynomial-time checkable `RUP` certificates witnessing `F ∧ ¬C ⊢_1 F|_ω`. -/
structure PRStep {n : Nat} (F : CNF n) (C : Clause n) (ω : PartialAssign n) where
  sat_clause : evalClausePartial ω C = some true
  certs : List (Clause n × RUPCert n)
  valid_certs :
    (reduceCNF ω F).all (fun D' =>
      certs.any (fun p => decide (p.1 = D') && p.2.isValid F (C ++ D'))) = true

/-- **Subset Propagation Redundancy Step (`SPRStep F C ω`, without new variables):**
`PRStep F C ω` whose witness domain coincides with `vars(C)` (`dom(ω) = vars(C)`). -/
structure SPRStep {n : Nat} (F : CNF n) (C : Clause n) (ω : PartialAssign n) where
  dom_eq_vars : ∀ v : Fin n, (ω v).isSome = occursInClause v C
  toPRStep : PRStep F C ω

/-- **Theorem 1a (Witness-Repair Satisfiability Preservation, `prStep_preserves_sat`):**
if `α` satisfies `F` and `PRStep F C ω` holds, then either `α` already satisfies `C ∧ F`,
or the repaired assignment `patchAssign α ω` satisfies `C ∧ F` (`100%` `[propext, Quot.sound]`). -/
theorem prStep_preserves_sat {n : Nat} {F : CNF n} {C : Clause n} {ω : PartialAssign n}
    (st : PRStep F C ω) (α : Assignment n) (hF : F.eval α = true) :
    (C.eval α = true ∧ F.eval α = true) ∨
      (C.eval (patchAssign α ω) = true ∧ F.eval (patchAssign α ω) = true) := by
  cases hC : C.eval α with
  | true => exact Or.inl ⟨rfl, hF⟩
  | false =>
      right
      refine ⟨eval_patchAssign_of_evalClausePartial_true st.sat_clause α, ?_⟩
      rw [← eval_reduceCNF_eq_patchAssign ω F α, CNF.eval_eq_true_iff]
      intro D' hD'
      have hall := List.all_eq_true.mp st.valid_certs D' hD'
      obtain ⟨⟨p1, cert⟩, _, hpair⟩ := List.any_eq_true.mp hall
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpair
      have hcert : cert.isValid F (C ++ D') = true := hpair.1 ▸ hpair.2
      have hCD := rupCert_sound hcert α hF
      obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff (C ++ D') α).mp hCD
      rcases List.mem_append.mp hl with hlC | hlD'
      · have htrue : C.eval α = true := (Clause.eval_eq_true_iff C α).mpr ⟨l, hlC, hle⟩
        rw [hC] at htrue; cases htrue
      · exact (Clause.eval_eq_true_iff D' α).mpr ⟨l, hlD', hle⟩

/-- Exact satisfiability equivalence of `F` and `C :: F` under `PRStep F C ω`. -/
theorem prStep_equisatisfiable {n : Nat} {F : CNF n} {C : Clause n} {ω : PartialAssign n}
    (st : PRStep F C ω) :
    (∃ α : Assignment n, F.eval α = true) ↔ (∃ β : Assignment n, CNF.eval (C :: F) β = true) := by
  constructor
  · rintro ⟨α, hF⟩
    rcases prStep_preserves_sat st α hF with ⟨hC, hF'⟩ | ⟨hC, hF'⟩
    · exact ⟨α, by change (C.eval α && F.eval α) = true; rw [hC, hF']; rfl⟩
    · exact ⟨patchAssign α ω,
        by change (C.eval (patchAssign α ω) && F.eval (patchAssign α ω)) = true; rw [hC, hF']; rfl⟩
  · rintro ⟨β, hCF⟩
    change (C.eval β && F.eval β) = true at hCF
    exact ⟨β, (Bool.and_eq_true_iff.mp hCF).2⟩

/-- **Embedding `SPR` into `PR` (`sprStep_to_prStep`):** every `SPRStep` is directly a `PRStep`. -/
def sprStep_to_prStep {n : Nat} {F : CNF n} {C : Clause n} {ω : PartialAssign n}
    (st : SPRStep F C ω) : PRStep F C ω :=
  st.toPRStep

private theorem assignNegClause_isSome {n : Nat} :
    ∀ (C : Clause n) (v : Fin n), (assignNegClause C v).isSome = occursInClause v C
  | [], _ => rfl
  | l :: ls, v => by
      dsimp only [assignNegClause, occursInClause, List.any_cons]
      refine if hvl : v = l.var then ?_ else ?_
      · subst hvl
        rw [assignSet_self, decide_eq_true rfl, Bool.true_or]; rfl
      · rw [assignSet_ne _ hvl, decide_eq_false (Ne.symm hvl), Bool.false_or]
        exact assignNegClause_isSome ls v

private theorem assignNegClause_congr_mem {n : Nat} {C₁ C₂ : Clause n}
    (hnt₁ : isTautClause C₁ = false)
    (heq : ∀ l : Lit n, l ∈ C₁ ↔ l ∈ C₂) :
    assignNegClause C₁ = assignNegClause C₂ := by
  have hnt₂ : isTautClause C₂ = false := by
    cases ht : isTautClause C₂ with
    | false => rfl
    | true =>
        obtain ⟨l, hl2, hnl2⟩ := List.any_eq_true.mp ht
        have ht1 : isTautClause C₁ = true :=
          List.any_eq_true.mpr ⟨l, (heq l).mpr hl2, memBool_iff.mpr ((heq l.neg).mpr (memBool_iff.mp hnl2))⟩
        rw [hnt₁] at ht1; cases ht1
  funext v
  cases h1 : assignNegClause C₁ v with
  | some b =>
      have hm1 : (⟨v, !b⟩ : Lit n) ∈ C₁ := assignNegClause_some_mem h1
      have hm2 : (⟨v, !b⟩ : Lit n) ∈ C₂ := (heq _).mp hm1
      have hf2 := assignNegClause_falsifies_of_not_taut hnt₂ ⟨v, !b⟩ hm2
      dsimp only [ Bool.not_not] at hf2
      rw [Bool.not_not] at hf2
      exact hf2.symm
  | none =>
      cases h2 : assignNegClause C₂ v with
      | none => rfl
      | some b =>
          have hm2 : (⟨v, !b⟩ : Lit n) ∈ C₂ := assignNegClause_some_mem h2
          have hm1 : (⟨v, !b⟩ : Lit n) ∈ C₁ := (heq _).mpr hm2
          have hf1 := assignNegClause_falsifies_of_not_taut hnt₁ ⟨v, !b⟩ hm1
          rw [Bool.not_not, h1] at hf1
          cases hf1

/-- **Embedding `RAT` into `SPR` (`ratStep_to_sprStep`, Heule–Biere–Wetzler 2017 Theorem 2):**
every `RATStep F C ℓ` compiles constructively into an `SPRStep F C ω` with `dom(ω) = vars(C)`
and no certificate-size blowup beyond `O(|F|)`. -/
def ratStep_to_sprStep {n : Nat} {F : CNF n} {C : Clause n} {ℓ : Lit n}
    (st : RATStep F C ℓ) : Σ ω : PartialAssign n, SPRStep F C ω :=
  if ht : isTautClause C = true then
    let ω : PartialAssign n := fun v => if occursInClause v C then some true else none
    let tCert : RUPCert n := mkTautOrChain C (.chain [] [])
    let prCerts : List (Clause n × RUPCert n) := (reduceCNF ω F).map (fun D' => (D', tCert))
    ⟨ω,
     { dom_eq_vars := fun v => by
         dsimp only [ω]
         cases occursInClause v C <;> rfl
       toPRStep :=
         { sat_clause := by
             obtain ⟨l, hl, hnl⟩ := List.any_eq_true.mp ht
             have hnl' : l.neg ∈ C := memBool_iff.mp hnl
             have hoc : occursInClause l.var C = true :=
               List.any_eq_true.mpr ⟨l, hl, decide_eq_true rfl⟩
             refine (evalClausePartial_eq_some_true_iff ω C).mpr ?_
             cases hls : l.sign with
             | true =>
                 refine ⟨l, hl, ?_⟩
                 dsimp only [ω]; rw [hoc, hls]; rfl
             | false =>
                 refine ⟨l.neg, hnl', ?_⟩
                 dsimp only [ω, Lit.neg]; rw [hoc, hls]; rfl
           certs := prCerts
           valid_certs := by
             refine List.all_eq_true.mpr fun D' hD' => List.any_eq_true.mpr ?_
             refine ⟨(D', tCert), List.mem_map.mpr ⟨D', hD', rfl⟩, ?_⟩
             simp only [Bool.and_eq_true, decide_eq_true_eq, true_and]
             dsimp only [tCert, mkTautOrChain, firstTautLit]
             cases hf : C.find? (fun x : Lit n => memBool x.neg C) with
             | some x =>
                 dsimp only [RUPCert.isValid]
                 exact Bool.and_eq_true_iff.mpr
                   ⟨memBool_iff.mpr (List.mem_append_left _ (List.mem_of_find?_eq_some hf)),
                    memBool_iff.mpr (List.mem_append_left _
                      (memBool_iff.mp (List.find?_some (p := fun y : Lit n => memBool y.neg C) hf)))⟩
             | none =>
                 obtain ⟨l, hl, hnl⟩ := List.any_eq_true.mp ht
                 exact False.elim (absurd hnl (List.find?_eq_none.mp hf l hl)) } }⟩
  else
    let ω : PartialAssign n := assignSet (assignNegClause C) ℓ.var ℓ.sign
    let mkCertFor (D : Clause n) : Option (Clause n × RUPCert n) :=
      match reduceClause ω D with
      | none => none
      | some D' =>
          if isTautClause (C ++ D') = true then
            some (D', mkTautOrChain (C ++ D') (.chain [] D))
          else if memBool ℓ.neg D = true then
            match st.certs.find? (fun p =>
                decide (p.1 = D) &&
                p.2.isValid F (C ++ D.filter (fun m => decide (m ≠ ℓ.neg)))) with
            | some p => some (D', p.2)
            | none => some (D', .chain [] D)
          else
            some (D', .chain [] D)
    let prCerts := F.filterMap mkCertFor
    ⟨ω,
     { dom_eq_vars := fun v => by
         dsimp only [ω]
         refine if hv : v = ℓ.var then ?_ else ?_
         · subst hv
           dsimp only [occursInClause]
           rw [assignSet_self, List.any_eq_true.mpr ⟨ℓ, st.pivot_mem, decide_eq_true (rfl : ℓ.var = ℓ.var)⟩]
           rfl
         · rw [assignSet_ne _ hv]
           exact assignNegClause_isSome C v
       toPRStep :=
         { sat_clause :=
             (evalClausePartial_eq_some_true_iff ω C).mpr ⟨ℓ, st.pivot_mem, assignSet_self _ _ _⟩
           certs := prCerts
           valid_certs := by
             refine List.all_eq_true.mpr fun D' hD' => ?_
             obtain ⟨D, hDF, hred⟩ := List.mem_filterMap.mp hD'
             dsimp only [reduceClause] at hred
             refine if hDsat : (evalClausePartial ω D == some true) = true then ?_ else ?_
             · rw [ite_pos_eq hDsat] at hred; cases hred
             · rw [ite_neg_eq hDsat] at hred
               injection hred with hD'_eq
               have hno_sat : ∀ m ∈ D, ω m.var ≠ some m.sign := fun m hm heq =>
                 hDsat (beq_iff_eq.mpr ((evalClausePartial_eq_some_true_iff ω D).mpr ⟨m, hm, heq⟩))
               refine List.any_eq_true.mpr ?_
               refine if htCD : isTautClause (C ++ D') = true then ?_ else ?_
               · let c_out := mkTautOrChain (C ++ D') (.chain [] D)
                 have hm_cert : (D', c_out) ∈ prCerts := by
                   refine List.mem_filterMap.mpr ⟨D, hDF, ?_⟩
                   dsimp only [mkCertFor, reduceClause]
                   rw [ite_neg_eq hDsat, hD'_eq]; dsimp only
                   rw [ite_pos_eq htCD]
                 refine ⟨(D', c_out), hm_cert, ?_⟩
                 simp only [Bool.and_eq_true, decide_eq_true_eq, true_and]
                 exact (taut_find_valid _ htCD).2
               · have hntCD : isTautClause (C ++ D') = false := Bool.eq_false_iff.mpr htCD
                 refine if hnegMem : memBool ℓ.neg D = true then ?_ else ?_
                 · have hDFilt : D ∈ F.filter (fun X => memBool ℓ.neg X) :=
                     List.mem_filter.mpr ⟨hDF, hnegMem⟩
                   have hex := List.all_eq_true.mp st.valid_certs D hDFilt
                   cases hfind : st.certs.find? (fun p =>
                       decide (p.1 = D) &&
                       p.2.isValid F (C ++ D.filter (fun m => decide (m ≠ ℓ.neg)))) with
                   | none =>
                       obtain ⟨p, hp, hpv⟩ := List.any_eq_true.mp hex
                       exact False.elim (absurd hpv (List.find?_eq_none.mp hfind p hp))
                   | some p =>
                       have hp_ok := List.find?_some (p := fun q : Clause n × RUPCert n =>
                         decide (q.1 = D) &&
                         q.2.isValid F (C ++ D.filter (fun m => decide (m ≠ ℓ.neg)))) hfind
                       simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_ok
                       have hm_cert : (D', p.2) ∈ prCerts := by
                         refine List.mem_filterMap.mpr ⟨D, hDF, ?_⟩
                         dsimp only [mkCertFor, reduceClause]
                         rw [ite_neg_eq hDsat, hD'_eq]; dsimp only
                         rw [ite_neg_eq htCD, ite_pos_eq hnegMem, hfind]
                       refine ⟨(D', p.2), hm_cert, ?_⟩
                       simp only [Bool.and_eq_true, decide_eq_true_eq, true_and]
                       let C_rat := C ++ D.filter (fun m => decide (m ≠ ℓ.neg))
                       have hmem_iff : ∀ x : Lit n, x ∈ C ++ D' ↔ x ∈ C_rat := by
                         intro x
                         simp only [C_rat, ← hD'_eq, List.mem_append, List.mem_filter]
                         constructor
                         · rintro (hxC | ⟨hxD, hnf⟩)
                           · exact Or.inl hxC
                           · refine Or.inr ⟨hxD, decide_eq_true (fun hxeq => ?_)⟩
                             subst hxeq
                             dsimp only [Lit.falsifiedBy, Lit.neg, ω] at hnf
                             rw [assignSet_self, Bool.not_not] at hnf
                             cases hs : ℓ.sign <;> rw [hs] at hnf <;> cases hnf
                         · rintro (hxC | ⟨hxD, hxne⟩)
                           · exact Or.inl hxC
                           · have hxne' : x ≠ ℓ.neg := of_decide_eq_true hxne
                             cases hxf : x.falsifiedBy ω with
                             | false => exact Or.inr ⟨hxD, rfl⟩
                             | true =>
                                 have hωx : ω x.var = some (!x.sign) := beq_iff_eq.mp hxf
                                 have hxv : x.var ≠ ℓ.var := fun hveq => by
                                   dsimp only [ω] at hωx
                                   rw [hveq, assignSet_self] at hωx
                                   injection hωx with hseq
                                   apply hxne'
                                   rcases x with ⟨vx, sx⟩; rcases ℓ with ⟨vℓ, sℓ⟩
                                   dsimp only [Lit.neg] at hveq hseq ⊢
                                   subst hveq
                                   have hsx : sx = !sℓ := by
                                     cases sx <;> cases sℓ <;> first | rfl | cases hseq
                                   subst hsx; rfl
                                 dsimp only [ω] at hωx
                                 rw [assignSet_ne _ hxv] at hωx
                                 have hxC : x ∈ C := by
                                   have hm := assignNegClause_some_mem hωx
                                   rcases x with ⟨vx, (_ | _)⟩ <;> exact hm
                                 exact Or.inl hxC
                       have hasgn_eq : assignNegClause (C ++ D') = assignNegClause C_rat :=
                         assignNegClause_congr_mem hntCD hmem_iff
                       have hok2 : p.2.isValid F C_rat = true := hp_ok.2
                       cases hp2 : p.2 with
                       | taut lx =>
                           rw [hp2] at hok2
                           simp only [RUPCert.isValid, Bool.and_eq_true] at hok2
                           have ht' : isTautClause (C ++ D') = true :=
                             List.any_eq_true.mpr
                               ⟨lx, (hmem_iff lx).mpr (memBool_iff.mp hok2.1),
                                memBool_iff.mpr ((hmem_iff lx.neg).mpr (memBool_iff.mp hok2.2))⟩
                           exact False.elim (htCD ht')
                       | chain ch conf =>
                           rw [hp2] at hok2
                           dsimp only [RUPCert.isValid] at hok2 ⊢
                           rwa [hasgn_eq]
                 · have hm_cert : (D', RUPCert.chain [] D) ∈ prCerts := by
                     refine List.mem_filterMap.mpr ⟨D, hDF, ?_⟩
                     dsimp only [mkCertFor, reduceClause]
                     rw [ite_neg_eq hDsat, hD'_eq]; dsimp only
                     rw [ite_neg_eq htCD, ite_neg_eq hnegMem]
                   refine ⟨(D', .chain [] D), hm_cert, ?_⟩
                   simp only [Bool.and_eq_true, decide_eq_true_eq, true_and]
                   dsimp only [RUPCert.isValid, unitPropChain]
                   refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr hDF, ?_⟩
                   have hfalCD := assignNegClause_falsifies_of_not_taut hntCD
                   refine (Clause.falsifiedBy_iff _ D).mpr fun m hm => ?_
                   cases hmf : m.falsifiedBy ω with
                   | false =>
                       have hmD' : m ∈ D' := by
                         rw [← hD'_eq]; exact List.mem_filter.mpr ⟨hm, by rw [hmf]; rfl⟩
                       exact hfalCD m (List.mem_append_right C hmD')
                   | true =>
                       have hωm : ω m.var = some (!m.sign) := beq_iff_eq.mp hmf
                       have hmv : m.var ≠ ℓ.var := fun hveq => by
                         dsimp only [ω] at hωm
                         rw [hveq, assignSet_self] at hωm
                         injection hωm with hseq
                         have heq_neg : m = ℓ.neg := by
                           rcases m with ⟨vm, sm⟩; rcases ℓ with ⟨vℓ, sℓ⟩
                           dsimp only [Lit.neg] at hveq hseq ⊢
                           subst hveq
                           have hsm : sm = !sℓ := by
                             cases sm <;> cases sℓ <;> first | rfl | cases hseq
                           subst hsm; rfl
                         exact hnegMem (memBool_iff.mpr (heq_neg ▸ hm))
                       dsimp only [ω] at hωm
                       rw [assignSet_ne _ hmv] at hωm
                       have hmC : m ∈ C := by
                         have hmc := assignNegClause_some_mem hωm
                         rcases m with ⟨vm, (_ | _)⟩ <;> exact hmc
                       exact hfalCD m (List.mem_append_left D' hmC) } }⟩

/-! ### Clausal Refutation Systems `RATProof`, `SPRProof`, and `PRProof` Without New Variables -/

/-- Single line in a `RAT` derivation without new variables (either `RUP` or `RATStep`). -/
inductive RATLine (n : Nat) where
  | rup (C : Clause n) (cert : RUPCert n)
  | rat (C : Clause n) (pivot : Lit n) (certs : List (Clause n × RUPCert n))
  deriving DecidableEq, Repr

/-- Clause added by a `RATLine`. -/
def RATLine.clause {n : Nat} : RATLine n → Clause n
  | .rup C _ => C
  | .rat C _ _ => C

/-- Certificate size of a `RATLine`. -/
def RATLine.size {n : Nat} : RATLine n → Nat
  | .rup _ cert => cert.size
  | .rat _ _ certs => certsSize certs + 1

/-- Local validity of a `RATLine` relative to current CNF `F`. -/
def RATLine.isValid {n : Nat} (F : CNF n) : RATLine n → Bool
  | .rup C cert => cert.isValid F C
  | .rat C ℓ certs =>
      memBool ℓ C &&
      (F.filter (fun D => memBool ℓ.neg D)).all (fun D =>
        certs.any (fun p =>
          decide (p.1 = D) &&
          p.2.isValid F (C ++ D.filter (fun m => decide (m ≠ ℓ.neg)))))

/-- Sequential validity of a list of `RATLine`s starting from `F`. -/
def ratLinesValid {n : Nat} : CNF n → List (RATLine n) → Bool
  | _, [] => true
  | F, l :: ls => l.isValid F && ratLinesValid (F ++ [l.clause]) ls

/-- **`RAT` Refutation Without New Variables (`RATProof cnf`):**
sequence of `RAT` / `RUP` clause additions strictly over `Fin n` ending in `[]`. -/
structure RATProof {n : Nat} (cnf : CNF n) where
  lines : List (RATLine n)
  valid : ratLinesValid cnf lines = true
  nonempty : lines ≠ []
  last_nil : (lines.getLast nonempty).clause = []

/-- Proof size of a `RATProof`. -/
def RATProof.size {n : Nat} {cnf : CNF n} (π : RATProof cnf) : Nat :=
  π.lines.foldl (fun acc l => acc + l.size) 0

/-- Single line in an `SPR` derivation without new variables (either `RUP` or `SPR`). -/
inductive SPRLine (n : Nat) where
  | rup (C : Clause n) (cert : RUPCert n)
  | spr (C : Clause n) (ω : PartialAssign n) (certs : List (Clause n × RUPCert n))

/-- Clause added by an `SPRLine`. -/
def SPRLine.clause {n : Nat} : SPRLine n → Clause n
  | .rup C _ => C
  | .spr C _ _ => C

/-- Certificate size of an `SPRLine`. -/
def SPRLine.size {n : Nat} : SPRLine n → Nat
  | .rup _ cert => cert.size
  | .spr _ _ certs => certsSize certs + 1

/-- Local validity of an `SPRLine` relative to `F` (`dom(ω) = vars(C)`, `ω ⊨ C`, `F ∧ ¬C ⊢_1 F|_ω`). -/
def SPRLine.isValid {n : Nat} (F : CNF n) : SPRLine n → Bool
  | .rup C cert => cert.isValid F C
  | .spr C ω certs =>
      (List.finRange n).all (fun v => decide ((ω v).isSome = occursInClause v C)) &&
      (evalClausePartial ω C == some true) &&
      (reduceCNF ω F).all (fun D' =>
        certs.any (fun p => decide (p.1 = D') && p.2.isValid F (C ++ D')))

/-- Sequential validity of a list of `SPRLine`s starting from `F`. -/
def sprLinesValid {n : Nat} : CNF n → List (SPRLine n) → Bool
  | _, [] => true
  | F, l :: ls => l.isValid F && sprLinesValid (F ++ [l.clause]) ls

/-- **`SPR` Refutation Without New Variables (`SPRProof cnf`):**
sequence of `SPR` / `RUP` clause additions strictly over `Fin n` ending in `[]`. -/
structure SPRProof {n : Nat} (cnf : CNF n) where
  lines : List (SPRLine n)
  valid : sprLinesValid cnf lines = true
  nonempty : lines ≠ []
  last_nil : (lines.getLast nonempty).clause = []

/-- Proof size of an `SPRProof`. -/
def SPRProof.size {n : Nat} {cnf : CNF n} (π : SPRProof cnf) : Nat :=
  π.lines.foldl (fun acc l => acc + l.size) 0

/-- Single line in a `PR` derivation without new variables (either `RUP` or `PR`). -/
inductive PRLine (n : Nat) where
  | rup (C : Clause n) (cert : RUPCert n)
  | pr (C : Clause n) (ω : PartialAssign n) (certs : List (Clause n × RUPCert n))

/-- Clause added by a `PRLine`. -/
def PRLine.clause {n : Nat} : PRLine n → Clause n
  | .rup C _ => C
  | .pr C _ _ => C

/-- Certificate size of a `PRLine` (witness over `Fin n` + `RUP` certificate list). -/
def PRLine.size {n : Nat} : PRLine n → Nat
  | .rup _ cert => cert.size
  | .pr _ _ certs => certsSize certs + 1

/-- Local validity of a `PRLine` relative to `F` (`ω ⊨ C` and `F ∧ ¬C ⊢_1 F|_ω`). -/
def PRLine.isValid {n : Nat} (F : CNF n) : PRLine n → Bool
  | .rup C cert => cert.isValid F C
  | .pr C ω certs =>
      (evalClausePartial ω C == some true) &&
      (reduceCNF ω F).all (fun D' =>
        certs.any (fun p => decide (p.1 = D') && p.2.isValid F (C ++ D')))

/-- Sequential validity of a list of `PRLine`s starting from `F`. -/
def prLinesValid {n : Nat} : CNF n → List (PRLine n) → Bool
  | _, [] => true
  | F, l :: ls => l.isValid F && prLinesValid (F ++ [l.clause]) ls

/-- **`PR` Refutation Without New Variables (`PRProof cnf`, Heule–Biere–Wetzler 2017):**
sequence of propagation-redundant clause additions strictly over the `n` original variables
of `cnf` (`Fin n`, zero fresh variables) deriving the empty clause `[]`. -/
structure PRProof {n : Nat} (cnf : CNF n) where
  lines : List (PRLine n)
  valid : prLinesValid cnf lines = true
  nonempty : lines ≠ []
  last_nil : (lines.getLast nonempty).clause = []

/-- Proof size of a `PRProof` (total `RUP` propagation steps + `PR` steps). -/
def PRProof.size {n : Nat} {cnf : CNF n} (π : PRProof cnf) : Nat :=
  π.lines.foldl (fun acc l => acc + l.size) 0

private theorem prLine_preserves_sat {n : Nat} {F : CNF n} {l : PRLine n}
    (hv : l.isValid F = true) {α : Assignment n} (hF : F.eval α = true) :
    ∃ β : Assignment n, (F ++ [l.clause]).eval β = true := by
  cases l with
  | rup C cert =>
      have hC : C.eval α = true := rupCert_sound hv α hF
      refine ⟨α, (CNF.eval_eq_true_iff _ α).mpr fun D hD => ?_⟩
      rcases List.mem_append.mp hD with h1 | h2
      · exact (CNF.eval_eq_true_iff F α).mp hF D h1
      · obtain rfl := List.mem_singleton.mp h2; exact hC
  | pr C ω certs =>
      simp only [PRLine.isValid, Bool.and_eq_true] at hv
      let st : PRStep F C ω := ⟨beq_iff_eq.mp hv.1, certs, hv.2⟩
      rcases prStep_preserves_sat st α hF with ⟨hC, hF'⟩ | ⟨hC, hF'⟩
      · refine ⟨α, (CNF.eval_eq_true_iff _ α).mpr fun D hD => ?_⟩
        rcases List.mem_append.mp hD with h1 | h2
        · exact (CNF.eval_eq_true_iff F α).mp hF' D h1
        · obtain rfl := List.mem_singleton.mp h2; exact hC
      · refine ⟨patchAssign α ω, (CNF.eval_eq_true_iff _ _).mpr fun D hD => ?_⟩
        rcases List.mem_append.mp hD with h1 | h2
        · exact (CNF.eval_eq_true_iff F _).mp hF' D h1
        · obtain rfl := List.mem_singleton.mp h2; exact hC

/-- **Theorem 1b (Unconditional Soundness of `PRProof` Without New Variables, `prProof_sound`):**
any valid `PRProof cnf` proves `cnf.Unsatisfiable` (`100%` `[propext, Quot.sound]`). -/
theorem prProof_sound {n : Nat} {cnf : CNF n} (π : PRProof cnf) : cnf.Unsatisfiable := by
  intro α
  cases hα : cnf.eval α with
  | false => rfl
  | true =>
      exfalso
      have hinv : ∀ (ls : List (PRLine n)) (F : CNF n) (hne : ls ≠ []),
          (∃ γ : Assignment n, F.eval γ = true) →
          prLinesValid F ls = true →
          ∃ β : Assignment n, (ls.getLast hne).clause.eval β = true := by
        intro ls
        induction ls with
        | nil => intro _ hne; exact False.elim (hne rfl)
        | cons hd tl ih =>
            intro F _ ⟨γ, hγ⟩ hv
            simp only [prLinesValid, Bool.and_eq_true] at hv
            obtain ⟨γ', hγ'⟩ := prLine_preserves_sat hv.1 hγ
            cases tl with
            | nil =>
                exact ⟨γ', (CNF.eval_eq_true_iff _ γ').mp hγ' hd.clause
                  (List.mem_append_right F List.mem_cons_self)⟩
            | cons h2 t2 =>
                exact ih (F ++ [hd.clause]) (List.cons_ne_nil _ _) ⟨γ', hγ'⟩ hv.2
      obtain ⟨β, hbot⟩ := hinv π.lines cnf π.nonempty ⟨α, hα⟩ π.valid
      rw [π.last_nil] at hbot
      cases hbot

/-- Embed an `SPRLine` directly into a `PRLine` with identical clause and size. -/
def sprLineToPRLine {n : Nat} : SPRLine n → PRLine n
  | .rup C cert => .rup C cert
  | .spr C ω certs => .pr C ω certs

/-- Embed any `SPRProof cnf` into `PRProof cnf` with identical proof size. -/
def sprProof_to_prProof {n : Nat} {cnf : CNF n} (π : SPRProof cnf) : PRProof cnf :=
  have hcl : ∀ l : SPRLine n, (sprLineToPRLine l).clause = l.clause := fun l => by cases l <;> rfl
  have hval : ∀ (ls : List (SPRLine n)) (F : CNF n),
      sprLinesValid F ls = true → prLinesValid F (ls.map sprLineToPRLine) = true := by
    intro ls
    induction ls with
    | nil => intro _ _; rfl
    | cons l ls ih =>
        intro F hv
        simp only [sprLinesValid, Bool.and_eq_true] at hv
        simp only [List.map_cons, prLinesValid, Bool.and_eq_true]
        refine ⟨?_, by rw [hcl]; exact ih _ hv.2⟩
        cases l with
        | rup _ _ => exact hv.1
        | spr C ω certs =>
            dsimp only [SPRLine.isValid, PRLine.isValid] at hv ⊢
            have hv1 := Bool.and_eq_true_iff.mp hv.1
            have hv11 := Bool.and_eq_true_iff.mp hv1.1
            exact Bool.and_eq_true_iff.mpr ⟨hv11.2, hv1.2⟩
  { lines := π.lines.map sprLineToPRLine
    valid := hval π.lines cnf π.valid
    nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
    last_nil := by rw [List.getLast_map, hcl, π.last_nil] }

/-- `sprProof_to_prProof` preserves proof size identically. -/
@[simp] theorem sprProof_to_prProof_size {n : Nat} {cnf : CNF n} (π : SPRProof cnf) :
    (sprProof_to_prProof π).size = π.size := by
  dsimp only [sprProof_to_prProof, PRProof.size, SPRProof.size]
  suffices h : ∀ (ls : List (SPRLine n)) (init : Nat),
      (ls.map sprLineToPRLine).foldl (fun acc l => acc + l.size) init =
        ls.foldl (fun acc l => acc + l.size) init from h π.lines 0
  intro ls
  induction ls with
  | nil => intro _; rfl
  | cons l ls ih =>
      intro init
      have hsz : (sprLineToPRLine l).size = l.size := by cases l <;> rfl
      simp only [List.map_cons, List.foldl_cons, hsz, ih]

/-- **Unconditional Soundness of `SPRProof` (`sprProof_sound`):**
any valid `SPRProof cnf` proves `cnf.Unsatisfiable` (`100%` `[propext, Quot.sound]`). -/
theorem sprProof_sound {n : Nat} {cnf : CNF n} (π : SPRProof cnf) : cnf.Unsatisfiable :=
  prProof_sound (sprProof_to_prProof π)

/-- Compile a single `RATLine` over `F` into a valid `SPRLine` over `F`. -/
def ratLineToSPRLine {n : Nat} (F : CNF n) : RATLine n → SPRLine n
  | .rup C cert => .rup C cert
  | .rat C ℓ certs =>
      if h : RATLine.isValid F (.rat C ℓ certs) = true then
        have hm : ℓ ∈ C := memBool_iff.mp (Bool.and_eq_true_iff.mp h).1
        have hc := (Bool.and_eq_true_iff.mp h).2
        let ⟨ω, sprSt⟩ := ratStep_to_sprStep ⟨hm, certs, hc⟩
        .spr C ω sprSt.toPRStep.certs
      else
        .rup C (.chain [] [])

private theorem certsSize_le_add {n : Nat} (xs : List (Clause n × RUPCert n)) (init : Nat) :
    xs.foldl (fun acc p => acc + p.2.size) init =
      init + certsSize xs := by
  induction xs generalizing init with
  | nil => exact (Nat.add_zero init).symm
  | cons p ps ih =>
      have hcons : certsSize (p :: ps) = p.2.size + certsSize ps := by
        dsimp only [certsSize]
        simp only [List.foldl_cons, Nat.zero_add]
        exact ih p.2.size
      simp only [List.foldl_cons]
      rw [ih (init + p.2.size), hcons, Nat.add_assoc]

/-- Unfolding identity `certsSize (p :: ps) = p.2.size + certsSize ps`. -/
theorem certsSize_cons {n : Nat} (p : Clause n × RUPCert n)
    (ps : List (Clause n × RUPCert n)) :
    certsSize (p :: ps) = p.2.size + certsSize ps := by
  dsimp only [certsSize]
  simp only [List.foldl_cons, Nat.zero_add]
  exact certsSize_le_add ps p.2.size

private theorem ratLineToSPRLine_spec {n : Nat} (F : CNF n) (l : RATLine n)
    (hv : l.isValid F = true) :
    (ratLineToSPRLine F l).clause = l.clause ∧
    (ratLineToSPRLine F l).isValid F = true ∧
    (ratLineToSPRLine F l).size ≤ (F.length + 1) * (l.size + 1) := by
  cases l with
  | rup C cert =>
      refine ⟨rfl, hv, ?_⟩
      dsimp only [ratLineToSPRLine, SPRLine.size, RATLine.size]
      have h1 : 1 ≤ F.length + 1 := Nat.succ_pos _
      have h2 : cert.size ≤ (F.length + 1) * (cert.size + 1) := by
        calc cert.size ≤ 1 * (cert.size + 1) := by rw [Nat.one_mul]; omega
          _ ≤ (F.length + 1) * (cert.size + 1) := Nat.mul_le_mul_right _ h1
      exact h2
  | rat C ℓ certs =>
      dsimp only [ratLineToSPRLine]
      rw [dite_pos_eq hv]
      have hm : ℓ ∈ C := memBool_iff.mp (Bool.and_eq_true_iff.mp hv).1
      have hc := (Bool.and_eq_true_iff.mp hv).2
      let out := ratStep_to_sprStep ⟨hm, certs, hc⟩
      refine ⟨rfl, ?_, ?_⟩
      · dsimp only [SPRLine.isValid]
        refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, out.2.toPRStep.valid_certs⟩
        · exact List.all_eq_true.mpr fun v _ => decide_eq_true (out.2.dom_eq_vars v)
        · exact beq_iff_eq.mpr out.2.toPRStep.sat_clause
      · dsimp only [SPRLine.size, RATLine.size]
        have hcert_le : ∀ p ∈ out.2.toPRStep.certs, p.2.size ≤ certsSize certs + 1 := by
          intro p hp
          dsimp only [out, ratStep_to_sprStep] at hp
          refine if ht : isTautClause C = true then ?_ else ?_
          · rw [dite_pos_eq ht] at hp
            obtain ⟨D', _, rfl⟩ := List.mem_map.mp hp
            have h1 := (taut_find_valid (F := F) (.chain [] []) ht).1
            dsimp only [mkTautOrChain, firstTautLit] at h1 ⊢
            cases C.find? (fun x : Lit n => memBool x.neg C) <;>
              dsimp only [RUPCert.size, List.length_nil, List.length_cons] <;> omega
          · rw [dite_neg_eq ht] at hp
            obtain ⟨D, _, hmk⟩ := List.mem_filterMap.mp hp
            cases hrd : reduceClause (assignSet (assignNegClause C) ℓ.var ℓ.sign) D with
            | none => rw [hrd] at hmk; cases hmk
            | some D' =>
                rw [hrd] at hmk; dsimp only at hmk
                refine if htCD : isTautClause (C ++ D') = true then ?_ else ?_
                · rw [ite_pos_eq htCD] at hmk; injection hmk with hpeq; subst hpeq
                  have h1 := (taut_find_valid (F := F) (.chain [] D) htCD).1
                  dsimp only [mkTautOrChain, firstTautLit] at h1 ⊢
                  cases (C ++ D').find? (fun x : Lit n => memBool x.neg (C ++ D')) <;>
                    dsimp only [RUPCert.size, List.length_nil, List.length_cons] <;> omega
                · rw [ite_neg_eq htCD] at hmk
                  refine if hneg : memBool ℓ.neg D = true then ?_ else ?_
                  · rw [ite_pos_eq hneg] at hmk
                    cases hf : certs.find? (fun q =>
                        decide (q.1 = D) &&
                        q.2.isValid F (C ++ D.filter (fun m => decide (m ≠ ℓ.neg)))) with
                    | none =>
                        rw [hf] at hmk; injection hmk with hpeq; subst hpeq
                        dsimp only [RUPCert.size, List.length_nil, List.length_cons]; omega
                    | some q =>
                        rw [hf] at hmk; injection hmk with hpeq; subst hpeq
                        have hqmem : q ∈ certs := List.mem_of_find?_eq_some hf
                        have hqle : q.2.size ≤ certsSize certs := by
                          clear * - hqmem
                          induction certs with
                          | nil => cases hqmem
                          | cons x xs ih =>
                              rw [certsSize_cons]
                              rcases List.mem_cons.mp hqmem with rfl | hrest
                              · exact Nat.le_add_right _ _
                              · exact Nat.le_trans (ih hrest) (Nat.le_add_left _ _)
                        dsimp only
                        omega
                  · rw [ite_neg_eq hneg] at hmk; injection hmk with hpeq; subst hpeq
                    dsimp only [RUPCert.size, List.length_nil, List.length_cons]; omega
        have hlen_le : out.2.toPRStep.certs.length ≤ F.length := by
          dsimp only [out, ratStep_to_sprStep]
          refine if ht : isTautClause C = true then ?_ else ?_
          · rw [dite_pos_eq ht]
            rw [List.length_map]; exact List.length_filterMap_le _ _
          · rw [dite_neg_eq ht]
            exact List.length_filterMap_le _ _
        have hsum_le : ∀ (xs : List (Clause n × RUPCert n)),
            (∀ p ∈ xs, p.2.size ≤ certsSize certs + 1) →
            certsSize xs ≤ xs.length * (certsSize certs + 1) := by
          intro xs
          induction xs with
          | nil => intro _; exact Nat.zero_le _
          | cons x xs ih =>
              intro hall
              rw [certsSize_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
              have hx := hall x List.mem_cons_self
              have hxs := ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
              omega
        have hcs := Nat.le_trans (hsum_le _ hcert_le) (Nat.mul_le_mul_right _ hlen_le)
        dsimp only [out] at hcs
        have hmul : F.length * (certsSize certs + 1) ≤ F.length * (certsSize certs + 1 + 1) :=
          Nat.mul_le_mul_left F.length (Nat.le_succ _)
        have hcs2 := Nat.le_trans hcs hmul
        rw [Nat.add_mul, Nat.one_mul]
        omega

private def ratLinesToSPRLoop {n : Nat} : CNF n → List (RATLine n) → List (SPRLine n)
  | _, [] => []
  | F, l :: ls => ratLineToSPRLine F l :: ratLinesToSPRLoop (F ++ [l.clause]) ls

private theorem ratLinesToSPRLoop_spec {n : Nat} :
    ∀ (ls : List (RATLine n)) (F : CNF n),
      ratLinesValid F ls = true →
      sprLinesValid F (ratLinesToSPRLoop F ls) = true ∧
      (ratLinesToSPRLoop F ls).map SPRLine.clause = ls.map RATLine.clause ∧
      (ratLinesToSPRLoop F ls).foldl (fun acc l => acc + l.size) 0 ≤
        (F.length + ls.length + 1) *
          (ls.foldl (fun acc l => acc + l.size) 0 + ls.length)
  | [], _, _ => ⟨rfl, rfl, Nat.zero_le _⟩
  | l :: ls, F, hv => by
      simp only [ratLinesValid, Bool.and_eq_true] at hv
      obtain ⟨hcl, hvl, hszl⟩ := ratLineToSPRLine_spec F l hv.1
      obtain ⟨hv_rest, hmap_rest, hsz_rest⟩ := ratLinesToSPRLoop_spec ls (F ++ [l.clause]) hv.2
      have hfold_spr : ∀ (xs : List (SPRLine n)) (init : Nat),
          xs.foldl (fun acc x => acc + x.size) init =
            init + xs.foldl (fun acc x => acc + x.size) 0 := by
        intro xs
        induction xs with
        | nil => intro init; exact (Nat.add_zero init).symm
        | cons x xs ih =>
            intro init; simp only [List.foldl_cons, Nat.zero_add]
            rw [ih (init + x.size), ih x.size, Nat.add_assoc]
      have hfold_rat : ∀ (xs : List (RATLine n)) (init : Nat),
          xs.foldl (fun acc x => acc + x.size) init =
            init + xs.foldl (fun acc x => acc + x.size) 0 := by
        intro xs
        induction xs with
        | nil => intro init; exact (Nat.add_zero init).symm
        | cons x xs ih =>
            intro init; simp only [List.foldl_cons, Nat.zero_add]
            rw [ih (init + x.size), ih x.size, Nat.add_assoc]
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [ratLinesToSPRLoop, sprLinesValid]
        rw [hvl, hcl, Bool.true_and]; exact hv_rest
      · dsimp only [ratLinesToSPRLoop, List.map_cons]
        exact congrArg₂ List.cons hcl hmap_rest
      · dsimp only [ratLinesToSPRLoop, List.foldl_cons, List.length_cons]
        rw [Nat.zero_add, hfold_spr, hfold_rat]
        rw [List.length_append, List.length_singleton] at hsz_rest
        have hF_le : F.length + 1 ≤ F.length + (ls.length + 1) + 1 := by omega
        have hszl' := Nat.le_trans hszl (Nat.mul_le_mul_right _ hF_le)
        have heqF : F.length + 1 + ls.length + 1 = F.length + (ls.length + 1) + 1 := by omega
        rw [heqF] at hsz_rest
        have hadd := Nat.add_le_add hszl' hsz_rest
        rw [← Nat.mul_add] at hadd
        exact Nat.le_trans hadd (Nat.mul_le_mul_left _ (by omega))

/-- Compile any `RATProof cnf` into an `SPRProof cnf` with polynomial size bound. -/
def ratProof_to_sprProof {n : Nat} {cnf : CNF n} (π : RATProof cnf) : SPRProof cnf :=
  let out := ratLinesToSPRLoop cnf π.lines
  have hspec := ratLinesToSPRLoop_spec π.lines cnf π.valid
  have hmap : out.map SPRLine.clause = π.lines.map RATLine.clause := hspec.2.1
  have hne : out ≠ [] := fun h => by
    have hm := hmap; rw [h, List.map_nil] at hm
    exact π.nonempty (List.map_eq_nil_iff.mp hm.symm)
  { lines := out
    valid := hspec.1
    nonempty := hne
    last_nil := by
      have hm := congrArg (fun l : List (Clause n) => l.getLast?) hmap
      have hne1 : out.map SPRLine.clause ≠ [] := fun h => hne (List.map_eq_nil_iff.mp h)
      have hne2 : π.lines.map RATLine.clause ≠ [] := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
      rw [List.getLast?_eq_some_getLast hne1,
          List.getLast?_eq_some_getLast hne2,
          List.getLast_map, List.getLast_map, Option.some.injEq] at hm
      exact hm.trans π.last_nil }

/-- Polynomial size bound for `ratProof_to_sprProof`. -/
theorem ratProof_to_sprProof_size {n : Nat} {cnf : CNF n} (π : RATProof cnf) :
    (ratProof_to_sprProof π).size ≤
      (cnf.length + π.lines.length + 1) * (π.size + π.lines.length) :=
  (ratLinesToSPRLoop_spec π.lines cnf π.valid).2.2

/-- **Unconditional Soundness of `RATProof` (`ratProof_sound`):**
any valid `RATProof cnf` proves `cnf.Unsatisfiable` (`100%` `[propext, Quot.sound]`). -/
theorem ratProof_sound {n : Nat} {cnf : CNF n} (π : RATProof cnf) : cnf.Unsatisfiable :=
  sprProof_sound (ratProof_to_sprProof π)

/-- Embed any `RUPProof cnf` directly into `RATProof cnf` with identical size. -/
def rupProof_to_ratProof {n : Nat} {cnf : CNF n} (π : RUPProof cnf) : RATProof cnf :=
  have hval : ∀ (ss : List (Clause n × RUPCert n)) (F : CNF n),
      rupStepsValid F ss = true →
      ratLinesValid F (ss.map (fun p => RATLine.rup p.1 p.2)) = true := by
    intro ss
    induction ss with
    | nil => intro _ _; rfl
    | cons p ss ih =>
        intro F hv
        simp only [rupStepsValid, Bool.and_eq_true] at hv
        simp only [List.map_cons, ratLinesValid, Bool.and_eq_true, RATLine.isValid, RATLine.clause]
        exact ⟨hv.1, ih _ hv.2⟩
  { lines := π.steps.map (fun p => RATLine.rup p.1 p.2)
    valid := hval π.steps cnf π.valid
    nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
    last_nil := by rw [List.getLast_map, RATLine.clause, π.last_nil] }

/-- `rupProof_to_ratProof` preserves proof size identically. -/
@[simp] theorem rupProof_to_ratProof_size {n : Nat} {cnf : CNF n} (π : RUPProof cnf) :
    (rupProof_to_ratProof π).size = π.size := by
  dsimp only [rupProof_to_ratProof, RATProof.size, RUPProof.size]
  suffices h : ∀ (ss : List (Clause n × RUPCert n)) (init : Nat),
      (ss.map (fun p => RATLine.rup p.1 p.2)).foldl (fun acc l => acc + l.size) init =
        ss.foldl (fun acc p => acc + p.2.size) init from h π.steps 0
  intro ss
  induction ss with
  | nil => intro _; rfl
  | cons p ss ih =>
      intro init
      dsimp only [List.map_cons, List.foldl_cons, RATLine.size]
      exact ih (init + p.2.size)

/-- `RAT` without new variables packaged as a `CNFProofSystem`. -/
def ratSystem : CNFProofSystem where
  Proof := RATProof
  size := RATProof.size
  sound := ratProof_sound

/-- `SPR` without new variables packaged as a `CNFProofSystem`. -/
def sprSystem : CNFProofSystem where
  Proof := SPRProof
  size := SPRProof.size
  sound := sprProof_sound

/-- `PR` without new variables packaged as a `CNFProofSystem`. -/
def prSystem : CNFProofSystem where
  Proof := PRProof
  size := PRProof.size
  sound := prProof_sound

/-- The number of lines in a `RAT` derivation is bounded by its total certificate size. -/
theorem ratLines_len_le_size {n : Nat} (ls : List (RATLine n)) :
    ls.length ≤ ls.foldl (fun acc l => acc + l.size) 0 := by
  have h1 : ∀ l : RATLine n, 1 ≤ l.size := fun l => by
    cases l with
    | rup _ c => cases c <;> dsimp only [RATLine.size, RUPCert.size] <;> omega
    | rat _ _ _ => dsimp only [RATLine.size]; omega
  have hfold : ∀ (xs : List (RATLine n)) (init : Nat),
      init + xs.length ≤ xs.foldl (fun acc x => acc + x.size) init := by
    intro xs
    induction xs with
    | nil => intro init; exact Nat.le_of_eq (Nat.add_zero init)
    | cons x xs ih =>
        intro init
        simp only [List.length_cons, List.foldl_cons]
        have hx := h1 x
        have hrec := ih (init + x.size)
        omega
  have h0 := hfold ls 0
  rwa [Nat.zero_add] at h0

/-- The number of clauses in `cnf` is bounded by `cnfSize cnf`. -/
theorem cnf_length_le_cnfSize {n : Nat} : ∀ (cnf : CNF n), cnf.length ≤ cnfSize cnf
  | [] => Nat.zero_le _
  | c :: cs => by
      dsimp only [List.length_cons, cnfSize]
      have ih := cnf_length_le_cnfSize cs
      omega

/-- **`RUP ≤_p RAT ≤_p SPR ≤_p PR` Without New Variables (`[propext, Quot.sound]`):**
chain of polynomial simulations up the Heule–Biere–Wetzler interference hierarchy. -/
theorem interference_hierarchy_p_simulations :
    PSimulates ratSystem rupSystem ∧
    PSimulates sprSystem ratSystem ∧
    PSimulates prSystem sprSystem := by
  refine ⟨⟨1, 1, fun {n cnf} (π : RUPProof cnf) => ⟨rupProof_to_ratProof π, ?_⟩⟩,
          ⟨2, 2, fun {n cnf} (π : RATProof cnf) => ⟨ratProof_to_sprProof π, ?_⟩⟩,
          ⟨1, 1, fun {n cnf} (π : SPRProof cnf) => ⟨sprProof_to_prProof π, ?_⟩⟩⟩
  · dsimp only [ratSystem, rupSystem]
    rw [rupProof_to_ratProof_size, Nat.pow_one, Nat.one_mul]; omega
  · dsimp only [sprSystem, ratSystem]
    have h1 := ratProof_to_sprProof_size π
    have hlen : π.lines.length ≤ π.size := ratLines_len_le_size π.lines
    have hclen : cnf.length ≤ cnfSize cnf := cnf_length_le_cnfSize cnf
    let Z := π.size + cnfSize cnf + n + 2
    have hA : cnf.length + π.lines.length + 1 ≤ Z := by dsimp only [Z]; omega
    have hB : π.size + π.lines.length ≤ 2 * Z := by dsimp only [Z]; omega
    calc (ratProof_to_sprProof π).size
        ≤ (cnf.length + π.lines.length + 1) * (π.size + π.lines.length) := h1
      _ ≤ Z * (2 * Z) := Nat.mul_le_mul hA hB
      _ = 2 * Z ^ 2 := by rw [Nat.mul_left_comm, Nat.pow_two]
  · dsimp only [prSystem, sprSystem]
    rw [sprProof_to_prProof_size, Nat.pow_one, Nat.one_mul]; omega

end PNP.ExtendedResAndPR
