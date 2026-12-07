/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PRSimulatesInER
import PNP.OptimalProofSystems

/-!
# Polynomial-Size `PR` Refutations of `PHP_n` & Equivalence Without New Variables

This module completes the formalization of interference-based clausal proof systems without
extension variables, establishing polynomial-size refutations of the Pigeonhole Principle and the
Kiesl–Rebola-Pardo–Heule simulation of Extended Resolution without introducing fresh variables.

## Main Results

1. **Polynomial-Size `PR` Refutation of `PHP_n` Without Extension Variables (`phpPRProof`):**
   - Following Heule–Biere–Wetzler (2017, CADE-26), constructs an explicit `(n + 1)^3`-line
     (`≤ 16 * (n + 1)^6`-size) `PRProof (phpCNF n)` strictly over the original `(n + 1) * n`
     pigeonhole variables (`prProofUsesOnlyCNFVars = true`, `pr_proves_php_without_new_vars_poly_size`).
   - Combines with `PigeonholeTreeResolution` (`2^n` tree-like resolution lower bound) to prove
     unconditional exponential separation of `PR` without new variables over `TreeRes`
     (`pr_noNewVars_exponentially_separates_from_treeRes`), plus separation over `DAGRes` under
     Haken's `PHP_n` lower bound (`pr_noNewVars_strictly_stronger_than_dagRes_of_php_lower_bound`).

2. **Kiesl–Rebola-Pardo–Heule (2018, IJCAR / JAR) `PR` Without New Variables Simulating `ER`:**
   - Formalizes guarded extension-slot padding (`guardedExtPadCNF cnf k`), equisatisfiability
     (`guardedExtPadCNF_unsat_iff`), syntactic variable-occurrence preservation
     (`occursInCNF_guardedExtPadCNF`), and constructive compilers `erToRAT_guardedExtPad`
     (`size ≤ 11 * π.size`) and `erToPR_guardedExtPad` (`pr_noNewVars_p_simulates_er`).
   - Packages effective `p`-simulation (`EffPSimulates`) proving `rat_eff_p_simulates_er`,
     `pr_eff_p_simulates_er`, `rat_eff_p_simulates_ef`, and `pr_eff_p_simulates_ef`.

3. **Interference Proof Complexity Grand Synthesis (`interference_proof_complexity_grand_synthesis`):**
   - Bridges `PRProof` to `OptimalProofSystems.unSatWord` (`prProof_sound_unSatWord`), `PEFDeriv`
     (`prProofToPEFDeriv`), and `efRefutationVerifier` (`prProof_accepted_by_efRefutationVerifier`),
     and unifies the hierarchy `TreeRes ⊊_p DAGRes ≡_p RUP ≤_p RAT ≤_p SPR ≤_p PR ≤_p ER ≡_p EF`
     with the Kiesl–Rebola-Pardo–Heule converse simulation without new variables.

## Prior Art & Attribution

- Tseitin (1968), Heule–Biere–Wetzler (2017), and Kiesl–Rebola-Pardo–Heule (2018).
- Related mechanized developments of `LRAT` / `RUP` (`DAGRes`) and pseudo-Boolean redundance appear
  in `cslib` (`Logics/Propositional/Resolution/LRAT.lean`) and `open-goat/pequalnp-proofs`.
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
open PNP.ExtendedAndSubstitutionFrege
open PNP.BussFregePHP
open PNP.OptimalProofSystems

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

/-- Transitivity of `PSimulates` across `CNFProofSystem`s (`[propext, Quot.sound]`). -/
theorem pSimulates_trans {S1 S2 S3 : CNFProofSystem}
    (h12 : PSimulates S1 S2) (h23 : PSimulates S2 S3) : PSimulates S1 S3 := by
  obtain ⟨c1, k1, hs1⟩ := h12
  obtain ⟨c2, k2, hs2⟩ := h23
  refine ⟨(c1 + 1) * (c2 + 2) ^ k1, (k2 + 1) * k1, fun {n cnf} p3 => ?_⟩
  obtain ⟨p2, hsz2⟩ := hs2 p3
  obtain ⟨p1, hsz1⟩ := hs1 p2
  refine ⟨p1, ?_⟩
  let Z := S3.size p3 + cnfSize cnf + n + 2
  have hZ_pos : 1 ≤ Z := by dsimp only [Z]; omega
  have hZ_le_pow : Z ≤ Z ^ (k2 + 1) := by
    calc Z = Z ^ 1 := (Nat.pow_one Z).symm
      _ ≤ Z ^ (k2 + 1) := Nat.pow_le_pow_right hZ_pos (Nat.succ_pos k2)
  have hZk2_le : Z ^ k2 ≤ Z ^ (k2 + 1) :=
    Nat.pow_le_pow_right hZ_pos (Nat.le_succ k2)
  have hMid : S2.size p2 + cnfSize cnf + n + 2 ≤ (c2 + 2) * Z ^ (k2 + 1) := by
    have h1 : S2.size p2 ≤ c2 * Z ^ (k2 + 1) :=
      Nat.le_trans hsz2 (Nat.mul_le_mul_left c2 hZk2_le)
    have h2 : cnfSize cnf + n + 2 ≤ Z := by dsimp only [Z]; omega
    have h3 : cnfSize cnf + n + 2 ≤ 2 * Z ^ (k2 + 1) := by
      calc cnfSize cnf + n + 2 ≤ Z := h2
        _ ≤ Z ^ (k2 + 1) := hZ_le_pow
        _ ≤ 2 * Z ^ (k2 + 1) := by omega
    rw [Nat.add_mul]
    omega
  have hPow : (S2.size p2 + cnfSize cnf + n + 2) ^ k1 ≤
      (c2 + 2) ^ k1 * Z ^ ((k2 + 1) * k1) := by
    calc (S2.size p2 + cnfSize cnf + n + 2) ^ k1
        ≤ ((c2 + 2) * Z ^ (k2 + 1)) ^ k1 := Nat.pow_le_pow_left hMid k1
      _ = (c2 + 2) ^ k1 * (Z ^ (k2 + 1)) ^ k1 := Nat.mul_pow (c2 + 2) _ k1
      _ = (c2 + 2) ^ k1 * Z ^ ((k2 + 1) * k1) := by rw [← Nat.pow_mul]
  calc S1.size p1
      ≤ c1 * (S2.size p2 + cnfSize cnf + n + 2) ^ k1 := hsz1
    _ ≤ (c1 + 1) * ((c2 + 2) ^ k1 * Z ^ ((k2 + 1) * k1)) :=
        Nat.mul_le_mul (Nat.le_succ c1) hPow
    _ = (c1 + 1) * (c2 + 2) ^ k1 * Z ^ ((k2 + 1) * k1) :=
        (Nat.mul_assoc (c1 + 1) ((c2 + 2) ^ k1) _).symm

/-! ## Section 1: Theorem 2 — Polynomial-Size `PR` Refutation of `PHP_n` Without New Variables -/

/-- Check that every `PRLine` in a `PRProof cnf` mentions only variables syntactically occurring
in `cnf` both in its added clause and in its witness domain (`dom(ω) ⊆ vars(cnf)`). -/
def prProofUsesOnlyCNFVars {n : Nat} {cnf : CNF n} (π : PRProof cnf) : Bool :=
  π.lines.all fun l =>
    match l with
    | .rup C _ => clauseVarsInCNF C cnf
    | .pr C ω _ => clauseVarsInCNF C cnf && assignDomInCNF ω cnf

/-- Every variable `v : Fin ((n + 1) * n)` syntactically occurs in `phpCNF n`. -/
theorem occursInCNF_phpCNF (n : Nat) (v : Fin ((n + 1) * n)) :
    occursInCNF v (phpCNF n) = true := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ v.isLt)
  | succ m =>
      let ij := decodePhpVar (m + 1) v
      have hv : phpVar (m + 1) ij.1 ij.2 = v := phpVar_decodePhpVar (m + 1) v
      dsimp only [occursInCNF]
      refine List.any_eq_true.mpr ⟨phpTotalityClause (m + 1) ij.1,
        phpTotalityClause_mem_phpCNF (m + 1) ij.1, ?_⟩
      dsimp only [occursInClause]
      refine List.any_eq_true.mpr ⟨⟨v, true⟩, ?_, decide_eq_true rfl⟩
      rw [← hv]
      exact List.mem_map.mpr ⟨ij.2, List.mem_finRange ij.2, rfl⟩

/-- Every `PRProof (phpCNF n)` uses strictly variables occurring in `phpCNF n` with zero fresh
extension variables. -/
theorem prProofUsesOnlyCNFVars_phpCNF (n : Nat) (π : PRProof (phpCNF n)) :
    prProofUsesOnlyCNFVars π = true := by
  refine List.all_eq_true.mpr fun l _ => ?_
  cases l with
  | rup C _ =>
      exact List.all_eq_true.mpr fun x _ => occursInCNF_phpCNF n x.var
  | pr C ω _ =>
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · exact List.all_eq_true.mpr fun x _ => occursInCNF_phpCNF n x.var
      · exact List.all_eq_true.mpr fun v _ =>
          Bool.or_eq_true_iff.mpr (Or.inr (occursInCNF_phpCNF n v))

private theorem isTautClause_of_same_sign {N : Nat} {C : Clause N} (s : Bool)
    (hs : ∀ l ∈ C, l.sign = s) : isTautClause C = false := by
  cases ht : isTautClause C with
  | false => rfl
  | true =>
      obtain ⟨l, hl, hnl⟩ := List.any_eq_true.mp ht
      have h1 := hs l hl
      have h2 := hs l.neg (memBool_iff.mp hnl)
      dsimp only [Lit.neg] at h2
      rw [h1] at h2
      cases s <;> cases h2

/-- Zero-step `RUPCert` constructor: uses `mkTautOrChain` if `CD` is tautological, else locates a
clause `E ∈ F` falsified by `assignNegClause CD`. -/
def mkZeroStepCert {N : Nat} (F : CNF N) (CD : Clause N) : RUPCert N :=
  if isTautClause CD = true then
    mkTautOrChain CD (.chain [] [])
  else
    match F.find? (fun E => E.falsifiedBy (assignNegClause CD)) with
    | some E => .chain [] E
    | none => .chain [] []

private theorem mkZeroStepCert_size_le {N : Nat} (F : CNF N) (CD : Clause N) :
    (mkZeroStepCert F CD).size ≤ 2 := by
  dsimp only [mkZeroStepCert]
  refine if ht : isTautClause CD = true then ?_ else ?_
  · rw [ite_pos_eq ht]
    exact (taut_find_valid (F := F) (.chain [] []) ht).1
  · rw [ite_neg_eq ht]
    cases F.find? (fun E => E.falsifiedBy (assignNegClause CD)) <;>
      dsimp only [RUPCert.size, List.length_nil] <;> omega

private theorem mkZeroStepCert_valid_of_sub {N : Nat} {F : CNF N} {CD E : Clause N}
    (hEF : E ∈ F) (hsub : ∀ m ∈ E, m ∈ CD) :
    (mkZeroStepCert F CD).isValid F CD = true := by
  dsimp only [mkZeroStepCert]
  refine if ht : isTautClause CD = true then ?_ else ?_
  · rw [ite_pos_eq ht]
    exact (taut_find_valid (F := F) (.chain [] []) ht).2
  · rw [ite_neg_eq ht]
    have hnt : isTautClause CD = false := Bool.eq_false_iff.mpr ht
    have hfalCD := assignNegClause_falsifies_of_not_taut hnt
    have hfalE : E.falsifiedBy (assignNegClause CD) = true :=
      (Clause.falsifiedBy_iff _ E).mpr fun m hm => hfalCD m (hsub m hm)
    cases hf : F.find? (fun X => X.falsifiedBy (assignNegClause CD)) with
    | none => exact False.elim (absurd hfalE (List.find?_eq_none.mp hf E hEF))
    | some X =>
        dsimp only [RUPCert.isValid, unitPropChain]
        exact Bool.and_eq_true_iff.mpr
          ⟨memBool_iff.mpr (List.mem_of_find?_eq_some hf),
           List.find?_some (p := fun Y : Clause N => Y.falsifiedBy (assignNegClause CD)) hf⟩

/-- Prefix totality clause for pigeon `i` across holes `< k`: `⋁_{j < k} x_{i, j}`. -/
def phpPrefTot (n k : Nat) (i : Fin (n + 1)) : Clause ((n + 1) * n) :=
  ((List.finRange n).filter (fun j => decide (j.val < k))).map (fun j => ⟨phpVar n i j, true⟩)

/-- Symmetry-breaking binary diagonal clause `¬x_{i, hFin} ∨ ¬x_{pLast, j}` used in Heule–Biere–Wetzler's
variable-free `PR` reduction from `PHP_{h+1}` to `PHP_h`. -/
def phpDiagClause (n : Nat) (pLast : Fin (n + 1)) (hFin : Fin n)
    (i : Fin (n + 1)) (j : Fin n) : Clause ((n + 1) * n) :=
  [⟨phpVar n i hFin, false⟩, ⟨phpVar n pLast j, false⟩]

/-- Four-literal rectangle-transposition witness `ω` for `phpDiagClause n pLast hFin i j`:
sets `x_{i, hFin} ↦ false`, `x_{i, j} ↦ true`, `x_{pLast, hFin} ↦ true`, `x_{pLast, j} ↦ false`. -/
def phpSwapWitness (n : Nat) (pLast : Fin (n + 1)) (hFin : Fin n)
    (i : Fin (n + 1)) (j : Fin n) : PartialAssign ((n + 1) * n) :=
  fun v =>
    if v = phpVar n i hFin then some false
    else if v = phpVar n i j then some true
    else if v = phpVar n pLast hFin then some true
    else if v = phpVar n pLast j then some false
    else none

private theorem mem_phpPrefTot {n k : Nat} {i : Fin (n + 1)} {l : Lit ((n + 1) * n)} :
    l ∈ phpPrefTot n k i ↔ ∃ j : Fin n, j.val < k ∧ l = ⟨phpVar n i j, true⟩ := by
  dsimp only [phpPrefTot]
  constructor
  · intro hl
    obtain ⟨j, hjf, rfl⟩ := List.mem_map.mp hl
    obtain ⟨_, hjlt⟩ := List.mem_filter.mp hjf
    exact ⟨j, of_decide_eq_true hjlt, rfl⟩
  · rintro ⟨j, hjlt, rfl⟩
    exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hjlt⟩, rfl⟩

private theorem phpPrefTot_full (n : Nat) (i : Fin (n + 1)) :
    phpPrefTot n n i = phpTotalityClause n i := by
  dsimp only [phpPrefTot, phpTotalityClause]
  have hf : (List.finRange n).filter (fun j : Fin n => decide (j.val < n)) = List.finRange n :=
    List.filter_eq_self.mpr fun j _ => decide_eq_true j.isLt
  rw [hf]

private theorem isTautClause_phpPrefTot (n k : Nat) (i : Fin (n + 1)) :
    isTautClause (phpPrefTot n k i) = false :=
  isTautClause_of_same_sign true fun l hl => by
    obtain ⟨_, _, rfl⟩ := mem_phpPrefTot.mp hl; rfl

private theorem phpSymInjectivity_mem {n : Nat} {a b : Fin (n + 1)} (hne : a ≠ b) (r : Fin n) :
    ∃ E ∈ phpCNF n, ∀ m ∈ E, m = ⟨phpVar n a r, false⟩ ∨ m = ⟨phpVar n b r, false⟩ := by
  cases Nat.lt_trichotomy a.val b.val with
  | inl hlt =>
      refine ⟨phpInjectivityClause n a b r, phpInjectivityClause_mem_phpCNF hlt r, ?_⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | h2
      · exact Or.inl rfl
      · exact Or.inr (List.mem_singleton.mp h2)
  | inr hge =>
      rcases hge with heq | hgt
      · exact False.elim (hne (Fin.ext heq))
      · refine ⟨phpInjectivityClause n b a r, phpInjectivityClause_mem_phpCNF hgt r, ?_⟩
        intro m hm
        rcases List.mem_cons.mp hm with rfl | h2
        · exact Or.inr rfl
        · exact Or.inl (List.mem_singleton.mp h2)

/-- Clause-shape invariant maintained throughout stage `h` (`1 ≤ h < n`) of the `PHP_n` `PR` proof. -/
private def PhpStageClauseShape (n h : Nat) (D : Clause ((n + 1) * n)) : Prop :=
  D ∈ phpCNF n ∨
  (∃ m : Nat, ∃ q : Fin (n + 1), h + 1 ≤ m ∧ m ≤ n ∧ q.val ≤ m ∧ D = phpPrefTot n m q) ∨
  (∃ (m : Nat) (hm : m < n) (hm1 : m + 1 < n + 1) (q : Fin (n + 1)) (r : Fin n),
    h ≤ m ∧ q.val ≤ m ∧ r.val < m ∧
    D = phpDiagClause n ⟨m + 1, hm1⟩ ⟨m, hm⟩ q r)

private theorem phpCNF_sub_stageShape (n h : Nat) :
    ∀ D ∈ phpCNF n, PhpStageClauseShape n h D :=
  fun _ hD => Or.inl hD

private theorem mem_phpCNF_cases {n : Nat} {D : Clause ((n + 1) * n)} (hD : D ∈ phpCNF n) :
    (∃ q : Fin (n + 1), D = phpTotalityClause n q) ∨
    (∃ q₁ q₂ : Fin (n + 1), ∃ r : Fin n, q₁.val < q₂.val ∧ D = phpInjectivityClause n q₁ q₂ r) := by
  dsimp only [phpCNF] at hD
  rcases List.mem_append.mp hD with htot | hinj
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp htot
    exact Or.inl ⟨q, rfl⟩
  · obtain ⟨q₁, _, hrest1⟩ := List.mem_flatMap.mp hinj
    obtain ⟨q₂, hq₂f, hrest2⟩ := List.mem_flatMap.mp hrest1
    obtain ⟨_, hlt⟩ := List.mem_filter.mp hq₂f
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrest2
    exact Or.inr ⟨q₁, q₂, r, of_decide_eq_true hlt, rfl⟩

/-- Construct a single `PRLine.pr` deriving `phpDiagClause n pLast hFin i j` over `F`. -/
def mkPhpDiagPRLine (n : Nat) (pLast : Fin (n + 1)) (hFin : Fin n)
    (i : Fin (n + 1)) (j : Fin n) (F : CNF ((n + 1) * n)) : PRLine ((n + 1) * n) :=
  let C := phpDiagClause n pLast hFin i j
  let ω := phpSwapWitness n pLast hFin i j
  let certs := (reduceCNF ω F).map (fun D' => (D', mkZeroStepCert F (C ++ D')))
  .pr C ω certs

private theorem phpSwapWitness_vals {n : Nat} {pLast : Fin (n + 1)} {hFin : Fin n}
    {i : Fin (n + 1)} {j : Fin n} (hip : i ≠ pLast) (hjh : j ≠ hFin) :
    let ω := phpSwapWitness n pLast hFin i j
    ω (phpVar n i hFin) = some false ∧
    ω (phpVar n i j) = some true ∧
    ω (phpVar n pLast hFin) = some true ∧
    ω (phpVar n pLast j) = some false := by
  have h12 : phpVar n i j ≠ phpVar n i hFin := fun e => hjh (phpVar_inj e).2
  have h13 : phpVar n pLast hFin ≠ phpVar n i hFin := fun e => hip (phpVar_inj e).1.symm
  have h23 : phpVar n pLast hFin ≠ phpVar n i j := fun e => hip (phpVar_inj e).1.symm
  have h14 : phpVar n pLast j ≠ phpVar n i hFin := fun e => hip (phpVar_inj e).1.symm
  have h24 : phpVar n pLast j ≠ phpVar n i j := fun e => hip (phpVar_inj e).1.symm
  have h34 : phpVar n pLast j ≠ phpVar n pLast hFin := fun e => hjh (phpVar_inj e).2
  dsimp only [phpSwapWitness]
  refine ⟨by rw [ite_pos_eq rfl],
          by rw [ite_neg_eq h12, ite_pos_eq rfl],
          by rw [ite_neg_eq h13, ite_neg_eq h23, ite_pos_eq rfl],
          by rw [ite_neg_eq h14, ite_neg_eq h24, ite_neg_eq h34, ite_pos_eq rfl]⟩

private theorem phpSwapWitness_falsified_iff {n : Nat} {pLast : Fin (n + 1)} {hFin : Fin n}
    {i : Fin (n + 1)} {j : Fin n} (l : Lit ((n + 1) * n)) :
    l.falsifiedBy (phpSwapWitness n pLast hFin i j) = true →
    (l.var = phpVar n i hFin ∧ l.sign = true) ∨
    (l.var = phpVar n i j ∧ l.sign = false) ∨
    (l.var = phpVar n pLast hFin ∧ l.sign = false) ∨
    (l.var = phpVar n pLast j ∧ l.sign = true) := by
  intro hf
  have hω : phpSwapWitness n pLast hFin i j l.var = some (!l.sign) := beq_iff_eq.mp hf
  dsimp only [phpSwapWitness] at hω
  rcases l with ⟨v, s⟩
  dsimp only at hω ⊢
  refine if e1 : v = phpVar n i hFin then ?_ else ?_
  · rw [ite_pos_eq e1] at hω
    cases s <;> [cases hω; exact Or.inl ⟨e1, rfl⟩]
  · rw [ite_neg_eq e1] at hω
    refine if e2 : v = phpVar n i j then ?_ else ?_
    · rw [ite_pos_eq e2] at hω
      cases s <;> [exact Or.inr (Or.inl ⟨e2, rfl⟩); cases hω]
    · rw [ite_neg_eq e2] at hω
      refine if e3 : v = phpVar n pLast hFin then ?_ else ?_
      · rw [ite_pos_eq e3] at hω
        cases s <;> [exact Or.inr (Or.inr (Or.inl ⟨e3, rfl⟩)); cases hω]
      · rw [ite_neg_eq e3] at hω
        refine if e4 : v = phpVar n pLast j then ?_ else ?_
        · rw [ite_pos_eq e4] at hω
          cases s <;> [cases hω; exact Or.inr (Or.inr (Or.inr ⟨e4, rfl⟩))]
        · rw [ite_neg_eq e4] at hω; cases hω

private theorem mkPhpDiagPRLine_spec {n h : Nat} (hh_lt : h < n)
    {i : Fin (n + 1)} {j : Fin n} (hi : i.val ≤ h) (hj : j.val < h)
    {F : CNF ((n + 1) * n)}
    (hBase : ∀ E ∈ phpCNF n, E ∈ F)
    (hShape : ∀ D ∈ F, PhpStageClauseShape n h D) :
    let pLast : Fin (n + 1) := ⟨h + 1, Nat.succ_lt_succ hh_lt⟩
    let hFin : Fin n := ⟨h, hh_lt⟩
    let line := mkPhpDiagPRLine n pLast hFin i j F
    line.clause = phpDiagClause n pLast hFin i j ∧
    line.isValid F = true ∧
    line.size ≤ 2 * F.length + 1 := by
  intro pLast hFin line
  have hip : i ≠ pLast := fun e => by have := congrArg Fin.val e; dsimp only [pLast] at this; omega
  have hjh : j ≠ hFin := fun e => by have := congrArg Fin.val e; dsimp only [hFin] at this; omega
  obtain ⟨hω_ih, hω_ij, hω_ph, hω_pj⟩ :=
    phpSwapWitness_vals (n := n) (pLast := pLast) (hFin := hFin) hip hjh
  let C := phpDiagClause n pLast hFin i j
  let ω := phpSwapWitness n pLast hFin i j
  refine ⟨rfl, ?_, ?_⟩
  · dsimp only [line, mkPhpDiagPRLine, PRLine.isValid]
    have hsatC : (evalClausePartial ω C == some true) = true :=
      beq_iff_eq.mpr ((evalClausePartial_eq_some_true_iff ω C).mpr
        ⟨⟨phpVar n i hFin, false⟩, List.mem_cons_self, hω_ih⟩)
    rw [hsatC, Bool.true_and]
    refine List.all_eq_true.mpr fun D' hD' => ?_
    obtain ⟨D, hDF, hred⟩ := List.mem_filterMap.mp hD'
    dsimp only [reduceClause] at hred
    refine if hDsat : (evalClausePartial ω D == some true) = true then ?_ else ?_
    · rw [ite_pos_eq hDsat] at hred; cases hred
    · rw [ite_neg_eq hDsat] at hred
      injection hred with hD'_eq
      have hno_sat : ∀ m ∈ D, ω m.var ≠ some m.sign := fun m hm heq =>
        hDsat (beq_iff_eq.mpr ((evalClausePartial_eq_some_true_iff ω D).mpr ⟨m, hm, heq⟩))
      suffices hexE : ∃ E ∈ F, ∀ m ∈ E, m ∈ C ++ D' by
        obtain ⟨E, hEF, hsubE⟩ := hexE
        refine List.any_eq_true.mpr ⟨(D', mkZeroStepCert F (C ++ D')),
          List.mem_map.mpr ⟨D', hD', rfl⟩, ?_⟩
        exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, mkZeroStepCert_valid_of_sub hEF hsubE⟩
      have hunchanged : (∀ m ∈ D, m.falsifiedBy ω = false) → ∃ E ∈ F, ∀ m ∈ E, m ∈ C ++ D' := by
        intro hnf
        refine ⟨D, hDF, fun m hm => List.mem_append_right C ?_⟩
        rw [← hD'_eq]
        exact List.mem_filter.mpr ⟨hm, by rw [hnf m hm]; rfl⟩
      rcases hShape D hDF with hInPhp | ⟨m, q, hm_ge, hm_le, hq_le, rfl⟩ |
          ⟨m, hm_lt, hm1_lt, q, r, hm_ge, hq_le, hr_lt, rfl⟩
      · rcases mem_phpCNF_cases hInPhp with ⟨q, rfl⟩ | ⟨q₁, q₂, r, hlt12, rfl⟩
        · refine hunchanged fun l hl => ?_
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hl
          let lr : Lit ((n + 1) * n) := ⟨phpVar n q r, true⟩
          cases hlf : lr.falsifiedBy ω with
          | false => rfl
          | true =>
              rcases phpSwapWitness_falsified_iff lr hlf with
                  ⟨hv, _⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨hv, _⟩
              · have hqi : q = i := (phpVar_inj hv).1
                subst hqi
                exact False.elim (hno_sat ⟨phpVar n q j, true⟩
                  (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩) hω_ij)
              · cases hs
              · cases hs
              · have hqp : q = pLast := (phpVar_inj hv).1
                subst hqp
                exact False.elim (hno_sat ⟨phpVar n pLast hFin, true⟩
                  (List.mem_map.mpr ⟨hFin, List.mem_finRange hFin, rfl⟩) hω_ph)
        · let l1 : Lit ((n + 1) * n) := ⟨phpVar n q₁ r, false⟩
          let l2 : Lit ((n + 1) * n) := ⟨phpVar n q₂ r, false⟩
          have hne12 : q₁ ≠ q₂ := fun e => by rw [e] at hlt12; exact Nat.lt_irrefl _ hlt12
          cases hf1 : l1.falsifiedBy ω with
          | false =>
              cases hf2 : l2.falsifiedBy ω with
              | false =>
                  refine hunchanged fun m hm => ?_
                  rcases List.mem_cons.mp hm with rfl | h2
                  · exact hf1
                  · obtain rfl := List.mem_singleton.mp h2; exact hf2
              | true =>
                  have hl1_D' : l1 ∈ D' := by
                    rw [← hD'_eq]
                    exact List.mem_filter.mpr ⟨List.mem_cons_self, by rw [hf1]; rfl⟩
                  rcases phpSwapWitness_falsified_iff l2 hf2 with
                      ⟨_, hs⟩ | ⟨hv, _⟩ | ⟨hv, _⟩ | ⟨_, hs⟩
                  · cases hs
                  · obtain ⟨hq2, hrj⟩ := phpVar_inj hv
                    have hq1_ne_p : q₁ ≠ pLast := fun e => by
                      have hl1_eq : l1 = ⟨phpVar n pLast j, false⟩ := by
                        dsimp only [l1]; rw [e, hrj]
                      exact hno_sat l1 List.mem_cons_self (by rw [hl1_eq]; exact hω_pj)
                    obtain ⟨E, hEphp, hEmem⟩ := phpSymInjectivity_mem hq1_ne_p j
                    refine ⟨E, hBase E hEphp, fun m hm => ?_⟩
                    rcases hEmem m hm with rfl | rfl
                    · have hm1 : (⟨phpVar n q₁ j, false⟩ : Lit ((n + 1) * n)) = l1 := by
                        dsimp only [l1]; rw [hrj]
                      rw [hm1]; exact List.mem_append_right C hl1_D'
                    · exact List.mem_append_left D' (List.mem_cons_of_mem _ List.mem_cons_self)
                  · obtain ⟨hq2, hrh⟩ := phpVar_inj hv
                    have hq1_ne_i : q₁ ≠ i := fun e => by
                      have hl1_eq : l1 = ⟨phpVar n i hFin, false⟩ := by
                        dsimp only [l1]; rw [e, hrh]
                      exact hno_sat l1 List.mem_cons_self (by rw [hl1_eq]; exact hω_ih)
                    obtain ⟨E, hEphp, hEmem⟩ := phpSymInjectivity_mem hq1_ne_i hFin
                    refine ⟨E, hBase E hEphp, fun m hm => ?_⟩
                    rcases hEmem m hm with rfl | rfl
                    · have hm1 : (⟨phpVar n q₁ hFin, false⟩ : Lit ((n + 1) * n)) = l1 := by
                        dsimp only [l1]; rw [hrh]
                      rw [hm1]; exact List.mem_append_right C hl1_D'
                    · exact List.mem_append_left D' List.mem_cons_self
                  · cases hs
          | true =>
              have hf2 : l2.falsifiedBy ω = false := by
                cases hfx : l2.falsifiedBy ω with
                | false => rfl
                | true =>
                    rcases phpSwapWitness_falsified_iff l1 hf1 with
                        ⟨_, s1⟩ | ⟨v1, _⟩ | ⟨v1, _⟩ | ⟨_, s1⟩
                    · cases s1
                    · rcases phpSwapWitness_falsified_iff l2 hfx with
                          ⟨_, s2⟩ | ⟨v2, _⟩ | ⟨v2, _⟩ | ⟨_, s2⟩
                      · cases s2
                      · exact False.elim (hne12 ((phpVar_inj v1).1.trans (phpVar_inj v2).1.symm))
                      · exact False.elim (hjh ((phpVar_inj v1).2.symm.trans (phpVar_inj v2).2))
                      · cases s2
                    · rcases phpSwapWitness_falsified_iff l2 hfx with
                          ⟨_, s2⟩ | ⟨v2, _⟩ | ⟨v2, _⟩ | ⟨_, s2⟩
                      · cases s2
                      · exact False.elim (hjh ((phpVar_inj v2).2.symm.trans (phpVar_inj v1).2))
                      · exact False.elim (hne12 ((phpVar_inj v1).1.trans (phpVar_inj v2).1.symm))
                      · cases s2
                    · cases s1
              have hl2_D' : l2 ∈ D' := by
                rw [← hD'_eq]
                exact List.mem_filter.mpr
                  ⟨List.mem_cons_of_mem _ List.mem_cons_self, by rw [hf2]; rfl⟩
              rcases phpSwapWitness_falsified_iff l1 hf1 with
                  ⟨_, hs⟩ | ⟨hv, _⟩ | ⟨hv, _⟩ | ⟨_, hs⟩
              · cases hs
              · obtain ⟨_, hrj⟩ := phpVar_inj hv
                have hq2_ne_p : q₂ ≠ pLast := fun e => by
                  have hl2_eq : l2 = ⟨phpVar n pLast j, false⟩ := by
                    dsimp only [l2]; rw [e, hrj]
                  exact hno_sat l2 (List.mem_cons_of_mem _ List.mem_cons_self)
                    (by rw [hl2_eq]; exact hω_pj)
                obtain ⟨E, hEphp, hEmem⟩ := phpSymInjectivity_mem hq2_ne_p j
                refine ⟨E, hBase E hEphp, fun m hm => ?_⟩
                rcases hEmem m hm with rfl | rfl
                · have hm2 : (⟨phpVar n q₂ j, false⟩ : Lit ((n + 1) * n)) = l2 := by
                    dsimp only [l2]; rw [hrj]
                  rw [hm2]; exact List.mem_append_right C hl2_D'
                · exact List.mem_append_left D' (List.mem_cons_of_mem _ List.mem_cons_self)
              · obtain ⟨_, hrh⟩ := phpVar_inj hv
                have hq2_ne_i : q₂ ≠ i := fun e => by
                  have hl2_eq : l2 = ⟨phpVar n i hFin, false⟩ := by
                    dsimp only [l2]; rw [e, hrh]
                  exact hno_sat l2 (List.mem_cons_of_mem _ List.mem_cons_self)
                    (by rw [hl2_eq]; exact hω_ih)
                obtain ⟨E, hEphp, hEmem⟩ := phpSymInjectivity_mem hq2_ne_i hFin
                refine ⟨E, hBase E hEphp, fun m hm => ?_⟩
                rcases hEmem m hm with rfl | rfl
                · have hm2 : (⟨phpVar n q₂ hFin, false⟩ : Lit ((n + 1) * n)) = l2 := by
                    dsimp only [l2]; rw [hrh]
                  rw [hm2]; exact List.mem_append_right C hl2_D'
                · exact List.mem_append_left D' List.mem_cons_self
              · cases hs
      · refine hunchanged fun l hl => ?_
        obtain ⟨r, _, rfl⟩ := mem_phpPrefTot.mp hl
        let lr : Lit ((n + 1) * n) := ⟨phpVar n q r, true⟩
        cases hlf : lr.falsifiedBy ω with
        | false => rfl
        | true =>
            rcases phpSwapWitness_falsified_iff lr hlf with
                ⟨hv, _⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨hv, _⟩
            · have hqi : q = i := (phpVar_inj hv).1
              subst hqi
              exact False.elim (hno_sat ⟨phpVar n q j, true⟩
                (mem_phpPrefTot.mpr ⟨j, by omega, rfl⟩) hω_ij)
            · cases hs
            · cases hs
            · have hqp : q = pLast := (phpVar_inj hv).1
              subst hqp
              exact False.elim (hno_sat ⟨phpVar n pLast hFin, true⟩
                (mem_phpPrefTot.mpr ⟨hFin, by dsimp only [hFin]; omega, rfl⟩) hω_ph)
      · refine hunchanged fun l hl => ?_
        cases hlf : l.falsifiedBy ω with
        | false => rfl
        | true =>
            rcases List.mem_cons.mp hl with rfl | hrest
            · rcases phpSwapWitness_falsified_iff _ hlf with
                  ⟨_, hs⟩ | ⟨hv, _⟩ | ⟨hv, _⟩ | ⟨_, hs⟩
              · cases hs
              · have hj_eq : m = j.val := congrArg Fin.val (phpVar_inj hv).2
                omega
              · have hp_eq : q.val = h + 1 := congrArg Fin.val (phpVar_inj hv).1
                have hm_eq : m = h := congrArg Fin.val (phpVar_inj hv).2
                omega
              · cases hs
            · obtain rfl := List.mem_singleton.mp hrest
              rcases phpSwapWitness_falsified_iff _ hlf with
                  ⟨_, hs⟩ | ⟨hv, _⟩ | ⟨hv, _⟩ | ⟨_, hs⟩
              · cases hs
              · have hp_eq : m + 1 = i.val := congrArg Fin.val (phpVar_inj hv).1
                omega
              · have hp_eq : m + 1 = h + 1 := congrArg Fin.val (phpVar_inj hv).1
                have hr_eq : r.val = h := congrArg Fin.val (phpVar_inj hv).2
                omega
              · cases hs
  · dsimp only [line, mkPhpDiagPRLine, PRLine.size]
    have hsum : ∀ (xs : List (Clause ((n + 1) * n) × RUPCert ((n + 1) * n))),
        (∀ p ∈ xs, p.2.size ≤ 2) → certsSize xs ≤ 2 * xs.length := by
      intro xs
      induction xs with
      | nil => intro _; exact Nat.zero_le _
      | cons x xs ih =>
          intro hall
          rw [certsSize_cons, List.length_cons, Nat.mul_succ]
          have hx := hall x List.mem_cons_self
          have hxs := ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
          omega
    have hall2 : ∀ p ∈ (reduceCNF ω F).map (fun D' => (D', mkZeroStepCert F (C ++ D'))),
        p.2.size ≤ 2 := by
      intro p hp
      obtain ⟨D', _, rfl⟩ := List.mem_map.mp hp
      exact mkZeroStepCert_size_le F (C ++ D')
    have h1 := hsum _ hall2
    rw [List.length_map] at h1
    have h2 : (reduceCNF ω F).length ≤ F.length := List.length_filterMap_le _ _
    have h3 := Nat.le_trans h1 (Nat.mul_le_mul_left 2 h2)
    exact Nat.add_le_add_right h3 1

/-- Construct the `RUP` line deriving `phpPrefTot n h i` (`i.val ≤ h`) from `phpPrefTot n (h + 1) i`,
`phpPrefTot n (h + 1) pLast`, `phpInjectivityClause n i pLast hFin`, and the stage-`h` diagonal
clauses `phpDiagClause n pLast hFin i j` (`j.val < h`). -/
def mkPhpPrefTotRUPLine (n h : Nat) (pLast : Fin (n + 1)) (hFin : Fin n) (i : Fin (n + 1)) :
    PRLine ((n + 1) * n) :=
  let js : List (Fin n) := (List.finRange n).filter (fun j => decide (j.val < h))
  let step0 := (phpPrefTot n (h + 1) i, (⟨phpVar n i hFin, true⟩ : Lit ((n + 1) * n)))
  let diagSteps := js.map (fun j =>
    (phpDiagClause n pLast hFin i j, (⟨phpVar n pLast j, false⟩ : Lit ((n + 1) * n))))
  let stepLast := (phpInjectivityClause n i pLast hFin,
    (⟨phpVar n pLast hFin, false⟩ : Lit ((n + 1) * n)))
  .rup (phpPrefTot n h i)
    (.chain (step0 :: (diagSteps ++ [stepLast])) (phpPrefTot n (h + 1) pLast))

private def PhpPropInv (n : Nat) (pLast : Fin (n + 1)) (hFin : Fin n) (i : Fin (n + 1))
    (ρ : PartialAssign ((n + 1) * n)) : Prop :=
  ρ (phpVar n i hFin) = some true ∧
  ∀ (v : Fin ((n + 1) * n)) (b : Bool), ρ v = some b →
    (v = phpVar n i hFin ∧ b = true) ∨
    (∃ r : Fin n, v = phpVar n i r ∧ b = false) ∨
    (∃ r : Fin n, v = phpVar n pLast r ∧ b = false)

private theorem unitPropChain_phpDiagSteps {n : Nat} {pLast : Fin (n + 1)} {hFin : Fin n}
    {i : Fin (n + 1)} (hip : i ≠ pLast) {F : CNF ((n + 1) * n)}
    (tailSteps : List (Clause ((n + 1) * n) × Lit ((n + 1) * n))) :
    ∀ (js : List (Fin n)) (ρ : PartialAssign ((n + 1) * n)),
      PhpPropInv n pLast hFin i ρ →
      (∀ j ∈ js, phpDiagClause n pLast hFin i j ∈ F) →
      ∃ ρ1 : PartialAssign ((n + 1) * n),
        PhpPropInv n pLast hFin i ρ1 ∧
        (∀ v b, ρ v = some b → ρ1 v = some b) ∧
        (∀ j ∈ js, ρ1 (phpVar n pLast j) = some false) ∧
        unitPropChain F ρ
          ((js.map fun j => (phpDiagClause n pLast hFin i j, ⟨phpVar n pLast j, false⟩)) ++
            tailSteps) =
          unitPropChain F ρ1 tailSteps
  | [], ρ, hInv, _ => ⟨ρ, hInv, (fun _ _ h => h), (fun _ hj => by cases hj), rfl⟩
  | j :: rest, ρ, hInv, hMem => by
      let E := phpDiagClause n pLast hFin i j
      let u : Lit ((n + 1) * n) := ⟨phpVar n pLast j, false⟩
      have hEF : memBool E F = true := memBool_iff.mpr (hMem j List.mem_cons_self)
      have hunit : isUnitClauseUnder ρ E u = true := by
        dsimp only [isUnitClauseUnder, E, phpDiagClause]
        refine Bool.and_eq_true_iff.mpr
          ⟨memBool_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self),
           List.all_eq_true.mpr fun l hl => ?_⟩
        rcases List.mem_cons.mp hl with rfl | h2
        · exact Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr hInv.1))
        · obtain rfl := List.mem_singleton.mp h2
          exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true rfl))
      rw [List.map_cons, List.cons_append]
      dsimp only [unitPropChain]
      rw [hEF, hunit, Bool.and_self, ite_pos_eq rfl]
      have hMemRest : ∀ j' ∈ rest, phpDiagClause n pLast hFin i j' ∈ F :=
        fun j' hj' => hMem j' (List.mem_cons_of_mem _ hj')
      cases hru : ρ (phpVar n pLast j) with
      | some bu =>
          have hbf : bu = false := by
            rcases hInv.2 (phpVar n pLast j) bu hru with ⟨he, _⟩ | ⟨r, he, _⟩ | ⟨_, _, hb⟩
            · exact False.elim (hip (phpVar_inj he).1.symm)
            · exact False.elim (hip (phpVar_inj he).1.symm)
            · exact hb
          subst hbf
          dsimp only
          obtain ⟨ρ1, hI1, hExt1, hJs1, hEq1⟩ :=
            unitPropChain_phpDiagSteps hip tailSteps rest ρ hInv hMemRest
          refine ⟨ρ1, hI1, hExt1, fun j' hj' => ?_, hEq1⟩
          rcases List.mem_cons.mp hj' with rfl | hr
          · exact hExt1 _ _ hru
          · exact hJs1 j' hr
      | none =>
          have hne_ih : phpVar n i hFin ≠ phpVar n pLast j :=
            fun e => hip (phpVar_inj e).1
          have hInv' : PhpPropInv n pLast hFin i (assignSet ρ (phpVar n pLast j) false) := by
            refine ⟨by rw [assignSet_ne _ hne_ih]; exact hInv.1, ?_⟩
            intro v b hv
            refine if hvj : v = phpVar n pLast j then ?_ else ?_
            · subst hvj; rw [assignSet_self] at hv; injection hv with hb; subst hb
              exact Or.inr (Or.inr ⟨j, rfl, rfl⟩)
            · rw [assignSet_ne _ hvj] at hv
              exact hInv.2 v b hv
          obtain ⟨ρ1, hI1, hExt1, hJs1, hEq1⟩ :=
            unitPropChain_phpDiagSteps hip tailSteps rest
              (assignSet ρ (phpVar n pLast j) false) hInv' hMemRest
          have hExt0 : ∀ v b, ρ v = some b → ρ1 v = some b := by
            intro v b hv
            apply hExt1
            have hvj : v ≠ phpVar n pLast j := fun e => by subst e; rw [hru] at hv; cases hv
            rw [assignSet_ne _ hvj]; exact hv
          refine ⟨ρ1, hI1, hExt0, fun j' hj' => ?_, hEq1⟩
          rcases List.mem_cons.mp hj' with rfl | hr
          · exact hExt1 _ _ (assignSet_self _ _ _)
          · exact hJs1 j' hr

private theorem mkPhpPrefTotRUPLine_spec {n h : Nat} (hh_lt : h < n)
    {i : Fin (n + 1)} (hi : i.val ≤ h) {F : CNF ((n + 1) * n)}
    (hBase : ∀ E ∈ phpCNF n, E ∈ F)
    (hPrefI : phpPrefTot n (h + 1) i ∈ F)
    (hPrefLast : phpPrefTot n (h + 1) ⟨h + 1, Nat.succ_lt_succ hh_lt⟩ ∈ F)
    (hDiags : ∀ j : Fin n, j.val < h →
      phpDiagClause n ⟨h + 1, Nat.succ_lt_succ hh_lt⟩ ⟨h, hh_lt⟩ i j ∈ F) :
    let pLast : Fin (n + 1) := ⟨h + 1, Nat.succ_lt_succ hh_lt⟩
    let hFin : Fin n := ⟨h, hh_lt⟩
    let line := mkPhpPrefTotRUPLine n h pLast hFin i
    line.clause = phpPrefTot n h i ∧
    line.isValid F = true ∧
    line.size ≤ n + 3 := by
  intro pLast hFin line
  have hipLt : i.val < pLast.val := by dsimp only [pLast]; omega
  have hip : i ≠ pLast := fun e => by rw [e] at hipLt; exact Nat.lt_irrefl _ hipLt
  refine ⟨rfl, ?_, ?_⟩
  · dsimp only [line, mkPhpPrefTotRUPLine, PRLine.isValid, RUPCert.isValid]
    let js : List (Fin n) := (List.finRange n).filter (fun j => decide (j.val < h))
    let ρ0 := assignNegClause (phpPrefTot n h i)
    have hnt0 : isTautClause (phpPrefTot n h i) = false := isTautClause_phpPrefTot n h i
    have hfal0 := assignNegClause_falsifies_of_not_taut hnt0
    have hStep0Mem : memBool (phpPrefTot n (h + 1) i) F = true := memBool_iff.mpr hPrefI
    have hStep0Unit : isUnitClauseUnder ρ0 (phpPrefTot n (h + 1) i) ⟨phpVar n i hFin, true⟩ = true := by
      dsimp only [isUnitClauseUnder]
      refine Bool.and_eq_true_iff.mpr
        ⟨memBool_iff.mpr (mem_phpPrefTot.mpr ⟨hFin, by dsimp only [hFin]; omega, rfl⟩),
         List.all_eq_true.mpr fun l hl => ?_⟩
      obtain ⟨r, hr_lt, rfl⟩ := mem_phpPrefTot.mp hl
      refine if hrh : r.val = h then ?_ else ?_
      · have hrEq : r = hFin := Fin.ext hrh
        subst hrEq
        exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true rfl))
      · have hr_lt_h : r.val < h := by omega
        exact Bool.or_eq_true_iff.mpr
          (Or.inr (beq_iff_eq.mpr (hfal0 _ (mem_phpPrefTot.mpr ⟨r, hr_lt_h, rfl⟩))))
    have hρ0_ih : assignNegClause (phpPrefTot n h i) (phpVar n i hFin) = none := by
      cases hx : assignNegClause (phpPrefTot n h i) (phpVar n i hFin) with
      | none => rfl
      | some b =>
          have hm := assignNegClause_some_mem hx
          obtain ⟨r, hr_lt, hlit⟩ := mem_phpPrefTot.mp hm
          injection hlit with hv _
          have hrh : r = hFin := (phpVar_inj hv).2.symm
          rw [hrh] at hr_lt; dsimp only [hFin] at hr_lt; omega
    dsimp only [unitPropChain]
    rw [hStep0Mem, hStep0Unit, Bool.and_self, ite_pos_eq rfl, hρ0_ih]
    dsimp only
    let ρ1 := assignSet ρ0 (phpVar n i hFin) true
    have hInv1 : PhpPropInv n pLast hFin i ρ1 := by
      refine ⟨assignSet_self _ _ _, fun v b hv => ?_⟩
      change assignSet ρ0 (phpVar n i hFin) true v = some b at hv
      refine if hv_ih : v = phpVar n i hFin then ?_ else ?_
      · subst hv_ih; rw [assignSet_self] at hv; injection hv with hb; exact Or.inl ⟨rfl, hb.symm⟩
      · rw [assignSet_ne _ hv_ih] at hv
        have hm := assignNegClause_some_mem hv
        obtain ⟨r, _, hlit⟩ := mem_phpPrefTot.mp hm
        injection hlit with hveq hseq
        have hbf : b = false := by cases b <;> first | rfl | cases hseq
        exact Or.inr (Or.inl ⟨r, hveq, hbf⟩)
    let stepLast := (phpInjectivityClause n i pLast hFin,
      (⟨phpVar n pLast hFin, false⟩ : Lit ((n + 1) * n)))
    have hJsMem : ∀ j ∈ js, phpDiagClause n pLast hFin i j ∈ F := by
      intro j hj
      exact hDiags j (of_decide_eq_true (List.mem_filter.mp hj).2)
    obtain ⟨ρ2, hInv2, _, hJsSet, hChainEq⟩ :=
      unitPropChain_phpDiagSteps hip [stepLast] js ρ1 hInv1 hJsMem
    dsimp only [ρ1, ρ0, js, stepLast] at hChainEq
    rw [hChainEq]
    dsimp only [stepLast, unitPropChain]
    have hInjMem : memBool (phpInjectivityClause n i pLast hFin) F = true :=
      memBool_iff.mpr (hBase _ (phpInjectivityClause_mem_phpCNF hipLt hFin))
    have hInjUnit : isUnitClauseUnder ρ2 (phpInjectivityClause n i pLast hFin)
        ⟨phpVar n pLast hFin, false⟩ = true := by
      dsimp only [isUnitClauseUnder, phpInjectivityClause]
      refine Bool.and_eq_true_iff.mpr
        ⟨memBool_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self),
         List.all_eq_true.mpr fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with rfl | h2
      · exact Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr hInv2.1))
      · obtain rfl := List.mem_singleton.mp h2
        exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true rfl))
    rw [hInjMem, hInjUnit, Bool.and_self, ite_pos_eq rfl]
    have hConfFalse : ∀ (ρf : PartialAssign ((n + 1) * n)),
        ρf (phpVar n pLast hFin) = some false →
        (∀ j ∈ js, ρf (phpVar n pLast j) = some false) →
        (memBool (phpPrefTot n (h + 1) pLast) F &&
          (phpPrefTot n (h + 1) pLast).falsifiedBy ρf) = true := by
      intro ρf hph hjf
      refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr hPrefLast, ?_⟩
      refine (Clause.falsifiedBy_iff _ _).mpr fun l hl => ?_
      obtain ⟨r, hr_lt, rfl⟩ := mem_phpPrefTot.mp hl
      refine if hrh : r.val = h then ?_ else ?_
      · have hrEq : r = hFin := Fin.ext hrh
        subst hrEq; exact hph
      · have hrJs : r ∈ js :=
          List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true (by omega)⟩
        exact hjf r hrJs
    cases hr2 : ρ2 (phpVar n pLast hFin) with
    | some bu =>
        have hbf : bu = false := by
          rcases hInv2.2 _ bu hr2 with ⟨he, _⟩ | ⟨r, he, _⟩ | ⟨_, _, hb⟩
          · exact False.elim (hip (phpVar_inj he).1.symm)
          · exact False.elim (hip (phpVar_inj he).1.symm)
          · exact hb
        subst hbf
        dsimp only
        exact hConfFalse ρ2 hr2 hJsSet
    | none =>
        refine hConfFalse _ (assignSet_self _ _ _) (fun j hj => ?_)
        have hnej : phpVar n pLast j ≠ phpVar n pLast hFin := fun e => by
          have hjlt : j.val < h := of_decide_eq_true (List.mem_filter.mp hj).2
          have hjeq : j.val = h := congrArg Fin.val (phpVar_inj e).2
          omega
        rw [assignSet_ne _ hnej]
        exact hJsSet j hj
  · dsimp only [line, mkPhpPrefTotRUPLine, PRLine.size, RUPCert.size]
    rw [List.length_cons, List.length_append, List.length_map, List.length_singleton]
    have hlen : ((List.finRange n).filter (fun j : Fin n => decide (j.val < h))).length ≤ n := by
      calc ((List.finRange n).filter (fun j : Fin n => decide (j.val < h))).length
          ≤ (List.finRange n).length := List.length_filter_le _ _
        _ = n := @List.length_finRange n
    omega

private theorem prLinesValid_append {N : Nat} :
    ∀ (ls1 ls2 : List (PRLine N)) (F : CNF N),
      prLinesValid F ls1 = true →
      prLinesValid (F ++ ls1.map PRLine.clause) ls2 = true →
      prLinesValid F (ls1 ++ ls2) = true
  | [], _, F, _, h2 => by rwa [List.map_nil, List.append_nil] at h2
  | l :: ls1, ls2, F, h1, h2 => by
      simp only [prLinesValid, Bool.and_eq_true] at h1
      simp only [List.cons_append, prLinesValid, Bool.and_eq_true]
      refine ⟨h1.1, prLinesValid_append ls1 ls2 (F ++ [l.clause]) h1.2 ?_⟩
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using h2

private theorem prLines_foldl_shift {N : Nat} :
    ∀ (ls : List (PRLine N)) (init : Nat),
      ls.foldl (fun acc l => acc + l.size) init =
        init + ls.foldl (fun acc l => acc + l.size) 0
  | [], init => (Nat.add_zero init).symm
  | l :: ls, init => by
      simp only [List.foldl_cons, Nat.zero_add]
      rw [prLines_foldl_shift ls (init + l.size), prLines_foldl_shift ls l.size, Nat.add_assoc]

private theorem prLines_foldl_append {N : Nat} (ls1 ls2 : List (PRLine N)) :
    (ls1 ++ ls2).foldl (fun acc l => acc + l.size) 0 =
      ls1.foldl (fun acc l => acc + l.size) 0 + ls2.foldl (fun acc l => acc + l.size) 0 := by
  induction ls1 with
  | nil => dsimp only [List.nil_append, List.foldl_nil]; omega
  | cons l ls1 ih =>
      simp only [List.cons_append, List.foldl_cons, Nat.zero_add]
      rw [prLines_foldl_shift (ls1 ++ ls2) l.size, prLines_foldl_shift ls1 l.size, ih, Nat.add_assoc]

private def addPhpDiagList (n : Nat) (pLast : Fin (n + 1)) (hFin : Fin n) :
    List (Fin (n + 1) × Fin n) → CNF ((n + 1) * n) → List (PRLine ((n + 1) * n)) × CNF ((n + 1) * n)
  | [], F => ([], F)
  | (i, j) :: rest, F =>
      let l := mkPhpDiagPRLine n pLast hFin i j F
      let r := addPhpDiagList n pLast hFin rest (F ++ [l.clause])
      (l :: r.1, r.2)

private theorem addPhpDiagList_spec {n h : Nat} (hh_lt : h < n) :
    ∀ (pairs : List (Fin (n + 1) × Fin n)) (F : CNF ((n + 1) * n)),
      (∀ p ∈ pairs, p.1.val ≤ h ∧ p.2.val < h) →
      (∀ E ∈ phpCNF n, E ∈ F) →
      (∀ D ∈ F, PhpStageClauseShape n h D) →
      let pLast : Fin (n + 1) := ⟨h + 1, Nat.succ_lt_succ hh_lt⟩
      let hFin : Fin n := ⟨h, hh_lt⟩
      let res := addPhpDiagList n pLast hFin pairs F
      res.2 = F ++ res.1.map PRLine.clause ∧
      prLinesValid F res.1 = true ∧
      res.1.length = pairs.length ∧
      (∀ p ∈ pairs, phpDiagClause n pLast hFin p.1 p.2 ∈ res.2) ∧
      (∀ D ∈ res.2, PhpStageClauseShape n h D) ∧
      res.1.foldl (fun acc l => acc + l.size) 0 ≤
        pairs.length * (2 * (F.length + pairs.length) + 1)
  | [], F, _, _, hShape => ⟨(List.append_nil F).symm, rfl, rfl, (fun _ hp => by cases hp), hShape,
      Nat.zero_le _⟩
  | (i, j) :: rest, F, hPairs, hBase, hShape => by
      intro pLast hFin res
      obtain ⟨hi, hj⟩ := hPairs (i, j) List.mem_cons_self
      obtain ⟨hcl, hval1, hsz1⟩ := mkPhpDiagPRLine_spec hh_lt hi hj hBase hShape
      let l := mkPhpDiagPRLine n pLast hFin i j F
      have hBase' : ∀ E ∈ phpCNF n, E ∈ F ++ [l.clause] :=
        fun E hE => List.mem_append_left _ (hBase E hE)
      have hShape' : ∀ D ∈ F ++ [l.clause], PhpStageClauseShape n h D := by
        intro D hD
        rcases List.mem_append.mp hD with hDF | hDl
        · exact hShape D hDF
        · obtain rfl := List.mem_singleton.mp hDl
          rw [hcl]
          exact Or.inr (Or.inr ⟨h, hh_lt, Nat.succ_lt_succ hh_lt, i, j, Nat.le_refl h, hi, hj, rfl⟩)
      have hPairs' : ∀ p ∈ rest, p.1.val ≤ h ∧ p.2.val < h :=
        fun p hp => hPairs p (List.mem_cons_of_mem _ hp)
      obtain ⟨heqR, hvalR, hlenR, hmemR, hshR, hszR⟩ :=
        addPhpDiagList_spec hh_lt rest (F ++ [l.clause]) hPairs' hBase' hShape'
      refine ⟨?_, ?_, ?_, ?_, hshR, ?_⟩
      · dsimp only [res, addPhpDiagList]
        rw [heqR, List.map_cons, List.append_assoc, List.singleton_append]
      · dsimp only [res, addPhpDiagList, prLinesValid]
        exact Bool.and_eq_true_iff.mpr ⟨hval1, hvalR⟩
      · dsimp only [res, addPhpDiagList, List.length_cons]
        rw [hlenR]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hprest
        · dsimp only [res, addPhpDiagList]
          rw [heqR, ← hcl]
          exact List.mem_append_left _ (List.mem_append_right F List.mem_cons_self)
        · exact hmemR p hprest
      · dsimp only [res, addPhpDiagList, List.foldl_cons, List.length_cons]
        rw [Nat.zero_add, prLines_foldl_shift _ l.size]
        rw [List.length_append, List.length_singleton] at hszR
        let B := 2 * (F.length + (rest.length + 1)) + 1
        have hB1 : l.size ≤ B := Nat.le_trans hsz1 (by dsimp only [B]; omega)
        have hEq2 : F.length + 1 + rest.length = F.length + (rest.length + 1) := by omega
        rw [hEq2] at hszR
        have hadd : l.size + (addPhpDiagList n pLast hFin rest (F ++ [l.clause])).1.foldl
            (fun acc l => acc + l.size) 0 ≤ B + rest.length * B :=
          Nat.add_le_add hB1 hszR
        have hmul : (rest.length + 1) * B = B + rest.length * B := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        rw [hmul]
        exact hadd

private def addPhpPrefTotList (n h : Nat) (pLast : Fin (n + 1)) (hFin : Fin n) :
    List (Fin (n + 1)) → CNF ((n + 1) * n) → List (PRLine ((n + 1) * n)) × CNF ((n + 1) * n)
  | [], F => ([], F)
  | i :: rest, F =>
      let l := mkPhpPrefTotRUPLine n h pLast hFin i
      let r := addPhpPrefTotList n h pLast hFin rest (F ++ [l.clause])
      (l :: r.1, r.2)

private theorem addPhpPrefTotList_spec {n h : Nat} (hh_pos : 1 ≤ h) (hh_lt : h < n) :
    ∀ (pigeons : List (Fin (n + 1))) (F : CNF ((n + 1) * n)),
      (∀ i ∈ pigeons, i.val ≤ h) →
      (∀ E ∈ phpCNF n, E ∈ F) →
      (∀ q : Fin (n + 1), q.val ≤ h + 1 → phpPrefTot n (h + 1) q ∈ F) →
      (∀ i ∈ pigeons, ∀ j : Fin n, j.val < h →
        phpDiagClause n ⟨h + 1, Nat.succ_lt_succ hh_lt⟩ ⟨h, hh_lt⟩ i j ∈ F) →
      (∀ D ∈ F, PhpStageClauseShape n (h - 1) D) →
      let pLast : Fin (n + 1) := ⟨h + 1, Nat.succ_lt_succ hh_lt⟩
      let hFin : Fin n := ⟨h, hh_lt⟩
      let res := addPhpPrefTotList n h pLast hFin pigeons F
      res.2 = F ++ res.1.map PRLine.clause ∧
      prLinesValid F res.1 = true ∧
      res.1.length = pigeons.length ∧
      (∀ i ∈ pigeons, phpPrefTot n h i ∈ res.2) ∧
      (∀ D ∈ res.2, PhpStageClauseShape n (h - 1) D) ∧
      res.1.foldl (fun acc l => acc + l.size) 0 ≤ pigeons.length * (n + 3)
  | [], F, _, _, _, _, hShape => ⟨(List.append_nil F).symm, rfl, rfl, (fun _ hi => by cases hi),
      hShape, Nat.zero_le _⟩
  | i :: rest, F, hPigs, hBase, hPref, hDiags, hShape => by
      intro pLast hFin res
      have hi : i.val ≤ h := hPigs i List.mem_cons_self
      obtain ⟨hcl, hval1, hsz1⟩ :=
        mkPhpPrefTotRUPLine_spec hh_lt hi hBase
          (hPref i (by omega)) (hPref pLast (Nat.le_refl _))
          (hDiags i List.mem_cons_self)
      let l := mkPhpPrefTotRUPLine n h pLast hFin i
      have hBase' : ∀ E ∈ phpCNF n, E ∈ F ++ [l.clause] :=
        fun E hE => List.mem_append_left _ (hBase E hE)
      have hPref' : ∀ q : Fin (n + 1), q.val ≤ h + 1 → phpPrefTot n (h + 1) q ∈ F ++ [l.clause] :=
        fun q hq => List.mem_append_left _ (hPref q hq)
      have hDiags' : ∀ i' ∈ rest, ∀ j : Fin n, j.val < h →
          phpDiagClause n pLast hFin i' j ∈ F ++ [l.clause] :=
        fun i' hi' j hj => List.mem_append_left _ (hDiags i' (List.mem_cons_of_mem _ hi') j hj)
      have hShape' : ∀ D ∈ F ++ [l.clause], PhpStageClauseShape n (h - 1) D := by
        intro D hD
        rcases List.mem_append.mp hD with hDF | hDl
        · exact hShape D hDF
        · obtain rfl := List.mem_singleton.mp hDl
          rw [hcl]
          exact Or.inr (Or.inl ⟨h, i, by omega, Nat.le_of_lt hh_lt, hi, rfl⟩)
      obtain ⟨heqR, hvalR, hlenR, hmemR, hshR, hszR⟩ :=
        addPhpPrefTotList_spec hh_pos hh_lt rest (F ++ [l.clause])
          (fun i' hi' => hPigs i' (List.mem_cons_of_mem _ hi'))
          hBase' hPref' hDiags' hShape'
      refine ⟨?_, ?_, ?_, ?_, hshR, ?_⟩
      · dsimp only [res, addPhpPrefTotList]
        rw [heqR, List.map_cons, List.append_assoc, List.singleton_append]
      · dsimp only [res, addPhpPrefTotList, prLinesValid]
        exact Bool.and_eq_true_iff.mpr ⟨hval1, hvalR⟩
      · dsimp only [res, addPhpPrefTotList, List.length_cons]
        rw [hlenR]
      · intro i' hi'
        rcases List.mem_cons.mp hi' with rfl | hirest
        · dsimp only [res, addPhpPrefTotList]
          rw [heqR, ← hcl]
          exact List.mem_append_left _ (List.mem_append_right F List.mem_cons_self)
        · exact hmemR i' hirest
      · dsimp only [res, addPhpPrefTotList, List.foldl_cons, List.length_cons]
        rw [Nat.zero_add, prLines_foldl_shift _ l.size, Nat.add_mul rest.length 1 (n + 3),
            Nat.one_mul, Nat.add_comm (rest.length * (n + 3))]
        exact Nat.add_le_add hsz1 hszR

private theorem stageShape_weaken {n h1 h2 : Nat} (hle : h1 ≤ h2)
    {D : Clause ((n + 1) * n)} (hS : PhpStageClauseShape n h2 D) :
    PhpStageClauseShape n h1 D := by
  rcases hS with h1' | ⟨m, q, hm1, hm2, hq, rfl⟩ | ⟨m, hm, hm1, q, r, hmh, hq, hr, rfl⟩
  · exact Or.inl h1'
  · exact Or.inr (Or.inl ⟨m, q, by omega, hm2, hq, rfl⟩)
  · exact Or.inr (Or.inr ⟨m, hm, hm1, q, r, by omega, hq, hr, rfl⟩)

/-- Execute one complete symmetry-breaking stage `h` (`1 ≤ h < n`) reducing `h + 2` pigeons in
`h + 1` holes to `h + 1` pigeons in `h` holes. -/
def runPhpOneStage (n h : Nat) (hh_lt : h < n) (F : CNF ((n + 1) * n)) :
    List (PRLine ((n + 1) * n)) × CNF ((n + 1) * n) :=
  let pLast : Fin (n + 1) := ⟨h + 1, Nat.succ_lt_succ hh_lt⟩
  let hFin : Fin n := ⟨h, hh_lt⟩
  let pigeons := (List.finRange (n + 1)).filter (fun i => decide (i.val ≤ h))
  let holes := (List.finRange n).filter (fun j => decide (j.val < h))
  let pairs := pigeons.flatMap (fun i => holes.map (fun j => (i, j)))
  let r1 := addPhpDiagList n pLast hFin pairs F
  let r2 := addPhpPrefTotList n h pLast hFin pigeons r1.2
  (r1.1 ++ r2.1, r2.2)

private theorem pairs_length_le (n h : Nat) :
    let pigeons := (List.finRange (n + 1)).filter (fun i : Fin (n + 1) => decide (i.val ≤ h))
    let holes := (List.finRange n).filter (fun j : Fin n => decide (j.val < h))
    (pigeons.flatMap (fun i => holes.map (fun j => (i, j)))).length ≤ (n + 1) * n := by
  intro pigeons holes
  have hp : pigeons.length ≤ n + 1 :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (@List.length_finRange (n + 1)))
  have hh : holes.length ≤ n :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (@List.length_finRange n))
  have hfm : ∀ (xs : List (Fin (n + 1))),
      (xs.flatMap (fun i => holes.map (fun j => (i, j)))).length = xs.length * holes.length := by
    intro xs
    induction xs with
    | nil => rw [List.flatMap_nil]; exact (Nat.zero_mul holes.length).symm
    | cons x xs ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
            Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [hfm]
  exact Nat.mul_le_mul hp hh

private theorem runPhpOneStage_spec {n h : Nat} (hh_pos : 1 ≤ h) (hh_lt : h < n)
    (F : CNF ((n + 1) * n))
    (hBase : ∀ E ∈ phpCNF n, E ∈ F)
    (hPref : ∀ q : Fin (n + 1), q.val ≤ h + 1 → phpPrefTot n (h + 1) q ∈ F)
    (hShape : ∀ D ∈ F, PhpStageClauseShape n h D) :
    let res := runPhpOneStage n h hh_lt F
    res.2 = F ++ res.1.map PRLine.clause ∧
    prLinesValid F res.1 = true ∧
    res.1.length ≤ (n + 1) * (n + 1) ∧
    (∀ E ∈ phpCNF n, E ∈ res.2) ∧
    (∀ q : Fin (n + 1), q.val ≤ h → phpPrefTot n h q ∈ res.2) ∧
    (∀ D ∈ res.2, PhpStageClauseShape n (h - 1) D) ∧
    res.1.foldl (fun acc l => acc + l.size) 0 ≤
      (n + 1) * (n + 1) * (2 * (F.length + (n + 1) * (n + 1)) + n + 4) := by
  intro res
  let pLast : Fin (n + 1) := ⟨h + 1, Nat.succ_lt_succ hh_lt⟩
  let hFin : Fin n := ⟨h, hh_lt⟩
  let pigeons := (List.finRange (n + 1)).filter (fun i => decide (i.val ≤ h))
  let holes := (List.finRange n).filter (fun j => decide (j.val < h))
  let pairs := pigeons.flatMap (fun i => holes.map (fun j => (i, j)))
  have hPairsProp : ∀ p ∈ pairs, p.1.val ≤ h ∧ p.2.val < h := by
    intro p hp
    obtain ⟨i, hi, hp2⟩ := List.mem_flatMap.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp2
    exact ⟨of_decide_eq_true (List.mem_filter.mp hi).2,
           of_decide_eq_true (List.mem_filter.mp hj).2⟩
  obtain ⟨heq1, hval1, hlen1, hmem1, hsh1, hsz1⟩ :=
    addPhpDiagList_spec hh_lt pairs F hPairsProp hBase hShape
  let r1 := addPhpDiagList n pLast hFin pairs F
  have hBase1 : ∀ E ∈ phpCNF n, E ∈ r1.2 := fun E hE => by
    rw [heq1]; exact List.mem_append_left _ (hBase E hE)
  have hPref1 : ∀ q : Fin (n + 1), q.val ≤ h + 1 → phpPrefTot n (h + 1) q ∈ r1.2 := fun q hq => by
    rw [heq1]; exact List.mem_append_left _ (hPref q hq)
  have hPigsProp : ∀ i ∈ pigeons, i.val ≤ h :=
    fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2
  have hDiags1 : ∀ i ∈ pigeons, ∀ j : Fin n, j.val < h →
      phpDiagClause n pLast hFin i j ∈ r1.2 := by
    intro i hi j hj
    refine hmem1 (i, j) (List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨j, ?_, rfl⟩⟩)
    exact List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hj⟩
  have hsh1' : ∀ D ∈ r1.2, PhpStageClauseShape n (h - 1) D :=
    fun D hD => stageShape_weaken (Nat.sub_le h 1) (hsh1 D hD)
  obtain ⟨heq2, hval2, hlen2, hmem2, hsh2, hsz2⟩ :=
    addPhpPrefTotList_spec hh_pos hh_lt pigeons r1.2 hPigsProp hBase1 hPref1 hDiags1 hsh1'
  have hpLen : pigeons.length ≤ n + 1 :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (@List.length_finRange (n + 1)))
  have hprLen : pairs.length ≤ (n + 1) * n := pairs_length_le n h
  have hsumLen : pairs.length + pigeons.length ≤ (n + 1) * (n + 1) := by
    have hmul1 : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := Nat.mul_succ (n + 1) n
    rw [hmul1]
    exact Nat.add_le_add hprLen hpLen
  have hTotLen : r1.1.length + (addPhpPrefTotList n h pLast hFin pigeons r1.2).1.length ≤
      (n + 1) * (n + 1) := by
    rw [hlen1, hlen2]; exact hsumLen
  refine ⟨?_, ?_, ?_, ?_, ?_, hsh2, ?_⟩
  · dsimp only [res, runPhpOneStage]
    rw [heq2, heq1, List.map_append, List.append_assoc]
  · dsimp only [res, runPhpOneStage]
    exact prLinesValid_append r1.1 _ F hval1 (by rw [← heq1]; exact hval2)
  · dsimp only [res, runPhpOneStage]
    rw [List.length_append]; exact hTotLen
  · intro E hE
    dsimp only [res, runPhpOneStage]
    rw [heq2]; exact List.mem_append_left _ (hBase1 E hE)
  · intro q hq
    exact hmem2 q (List.mem_filter.mpr ⟨List.mem_finRange q, decide_eq_true hq⟩)
  · dsimp only [res, runPhpOneStage]
    rw [prLines_foldl_append]
    let B := 2 * (F.length + (n + 1) * (n + 1)) + n + 4
    have hpr_le_nn : pairs.length ≤ (n + 1) * (n + 1) :=
      Nat.le_trans hprLen (Nat.mul_le_mul_left (n + 1) (Nat.le_succ n))
    have h1 : pairs.length * (2 * (F.length + pairs.length) + 1) ≤ pairs.length * B :=
      Nat.mul_le_mul_left _ (by dsimp only [B]; omega)
    have h2 : pigeons.length * (n + 3) ≤ pigeons.length * B :=
      Nat.mul_le_mul_left _ (by dsimp only [B]; omega)
    have hsum := Nat.add_le_add (Nat.le_trans hsz1 h1) (Nat.le_trans hsz2 h2)
    rw [← Nat.add_mul] at hsum
    exact Nat.le_trans hsum (Nat.mul_le_mul_right B hsumLen)

/-- Run stages `k, k - 1, ..., 1` sequentially (`k < n`). -/
def runPhpStagesDown (n : Nat) :
    (k : Nat) → k < n → CNF ((n + 1) * n) →
    List (PRLine ((n + 1) * n)) × CNF ((n + 1) * n)
  | 0, _, F => ([], F)
  | h + 1, hlt, F =>
      let r1 := runPhpOneStage n (h + 1) hlt F
      let r2 := runPhpStagesDown n h (Nat.lt_of_succ_lt hlt) r1.2
      (r1.1 ++ r2.1, r2.2)

private theorem runPhpStagesDown_spec (n : Nat) :
    ∀ (k : Nat) (hk : k < n) (F : CNF ((n + 1) * n)),
      (∀ E ∈ phpCNF n, E ∈ F) →
      (∀ q : Fin (n + 1), q.val ≤ k + 1 → phpPrefTot n (k + 1) q ∈ F) →
      (∀ D ∈ F, PhpStageClauseShape n k D) →
      let res := runPhpStagesDown n k hk F
      res.2 = F ++ res.1.map PRLine.clause ∧
      prLinesValid F res.1 = true ∧
      res.1.length ≤ k * ((n + 1) * (n + 1)) ∧
      (∀ E ∈ phpCNF n, E ∈ res.2) ∧
      (∀ q : Fin (n + 1), q.val ≤ 1 → phpPrefTot n 1 q ∈ res.2) ∧
      res.1.foldl (fun acc l => acc + l.size) 0 ≤
        k * ((n + 1) * (n + 1) *
          (2 * (F.length + (k + 1) * ((n + 1) * (n + 1))) + n + 4))
  | 0, _, F, hBase, hPref, _ => ⟨(List.append_nil F).symm, rfl, Nat.zero_le _, hBase, hPref,
      Nat.zero_le _⟩
  | h + 1, hlt, F, hBase, hPref, hShape => by
      intro res
      obtain ⟨heq1, hval1, hlen1, hBase1, hPref1, hsh1, hsz1⟩ :=
        runPhpOneStage_spec (Nat.succ_pos h) hlt F hBase hPref hShape
      let r1 := runPhpOneStage n (h + 1) hlt F
      have hsh1' : ∀ D ∈ r1.2, PhpStageClauseShape n h D := hsh1
      obtain ⟨heq2, hval2, hlen2, hBase2, hPref2, hsz2⟩ :=
        runPhpStagesDown_spec n h (Nat.lt_of_succ_lt hlt) r1.2 hBase1 hPref1 hsh1'
      refine ⟨?_, ?_, ?_, hBase2, hPref2, ?_⟩
      · dsimp only [res, runPhpStagesDown]
        rw [heq2, heq1, List.map_append, List.append_assoc]
      · dsimp only [res, runPhpStagesDown]
        exact prLinesValid_append r1.1 _ F hval1 (by rw [← heq1]; exact hval2)
      · dsimp only [res, runPhpStagesDown]
        rw [List.length_append, Nat.add_mul h 1 ((n + 1) * (n + 1)),
            Nat.one_mul ((n + 1) * (n + 1)), Nat.add_comm (h * _)]
        exact Nat.add_le_add hlen1 hlen2
      · dsimp only [res, runPhpStagesDown]
        rw [prLines_foldl_append]
        let NN := (n + 1) * (n + 1)
        let B := NN * (2 * (F.length + (h + 2) * NN) + n + 4)
        have hr1Len : r1.2.length ≤ F.length + NN := by
          rw [heq1, List.length_append, List.length_map]
          exact Nat.add_le_add_left hlen1 F.length
        have hF2 : r1.2.length + (h + 1) * NN ≤ F.length + (h + 2) * NN := by
          have hm2 : (h + 2) * NN = (h + 1) * NN + NN := by
            rw [show h + 2 = (h + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
          rw [hm2]; omega
        have h1 : r1.1.foldl (fun acc l => acc + l.size) 0 ≤ B := by
          refine Nat.le_trans hsz1 (Nat.mul_le_mul_left NN ?_)
          have hle : NN ≤ (h + 2) * NN := by
            calc NN = 1 * NN := (Nat.one_mul NN).symm
              _ ≤ (h + 2) * NN := Nat.mul_le_mul_right NN (by omega)
          dsimp only [NN] at hle ⊢
          omega
        have h2 : (runPhpStagesDown n h (Nat.lt_of_succ_lt hlt) r1.2).1.foldl
            (fun acc l => acc + l.size) 0 ≤ h * B := by
          refine Nat.le_trans hsz2 (Nat.mul_le_mul_left h (Nat.mul_le_mul_left NN ?_))
          dsimp only [NN] at hF2 ⊢
          omega
        have hadd : r1.1.foldl (fun acc l => acc + l.size) 0 +
            (runPhpStagesDown n h (Nat.lt_of_succ_lt hlt) r1.2).1.foldl
              (fun acc l => acc + l.size) 0 ≤ B + h * B :=
          Nat.add_le_add h1 h2
        have hmulB : (h + 1) * B = B + h * B := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        rw [hmulB]
        exact hadd

private theorem filter_finRange_lt_one (m : Nat) :
    (List.finRange (m + 1)).filter (fun j : Fin (m + 1) => decide (j.val < 1)) =
      [⟨0, Nat.succ_pos m⟩] := by
  rw [List.finRange_succ, List.filter_cons]
  have h0 : decide ((0 : Fin (m + 1)).val < 1) = true := rfl
  rw [h0, ite_pos_eq rfl]
  have htail : ∀ xs : List (Fin m),
      (xs.map Fin.succ).filter (fun j : Fin (m + 1) => decide (j.val < 1)) = [] := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        rw [List.map_cons, List.filter_cons]
        have hf : decide ((Fin.succ x).val < 1) = false :=
          decide_eq_false (by rw [Fin.val_succ]; omega)
        rw [hf, ite_neg_eq Bool.false_ne_true]
        exact ih
  rw [htail]
  rfl

private theorem phpPrefTot_one_succ (m : Nat) (i : Fin (m + 2)) :
    phpPrefTot (m + 1) 1 i = [⟨phpVar (m + 1) i ⟨0, Nat.succ_pos m⟩, true⟩] := by
  dsimp only [phpPrefTot]
  rw [filter_finRange_lt_one m, List.map_singleton]

private theorem phpCNF_length_le (n : Nat) :
    (phpCNF n).length ≤ (n + 1) ^ 3 := by
  have hcs : (phpCNF n).length ≤ cnfSize (phpCNF n) := cnf_length_le_cnfSize (phpCNF n)
  dsimp only [phpCNF]
  rw [List.length_append, List.length_map, @List.length_finRange (n + 1)]
  have hB : ((List.finRange (n + 1)).flatMap (fun i₁ =>
      ((List.finRange (n + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).flatMap (fun i₂ =>
        (List.finRange n).map (fun j => phpInjectivityClause n i₁ i₂ j)))).length ≤
      (n + 1) * ((n + 1) * n) := by
    have h := length_flatMap_le (fun i₁ : Fin (n + 1) =>
      ((List.finRange (n + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).flatMap (fun i₂ =>
        (List.finRange n).map (fun j => phpInjectivityClause n i₁ i₂ j))) ((n + 1) * n)
      (List.finRange (n + 1)) (fun i₁ _ => by
        have h' := length_flatMap_le (fun i₂ : Fin (n + 1) =>
          (List.finRange n).map (fun j => phpInjectivityClause n i₁ i₂ j)) n
          ((List.finRange (n + 1)).filter (fun i₂ => decide (i₁.val < i₂.val)))
          (fun i₂ _ => Nat.le_of_eq (by rw [List.length_map, @List.length_finRange n]))
        have hf : ((List.finRange (n + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).length ≤
            n + 1 :=
          Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (@List.length_finRange (n + 1)))
        exact Nat.le_trans h' (Nat.mul_le_mul_right n hf))
    rwa [@List.length_finRange (n + 1)] at h
  have h1 : (n + 1) + (n + 1) * ((n + 1) * n) ≤ (n + 1) ^ 3 := by
    have hp : (n + 1) ^ 3 = (n + 1) * ((n + 1) * (n + 1)) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hp]
    have h2 : 1 + (n + 1) * n ≤ (n + 1) * (n + 1) := by
      rw [Nat.mul_succ (n + 1) n]; omega
    have h3 := Nat.mul_le_mul_left (n + 1) h2
    rw [Nat.mul_add, Nat.mul_one] at h3
    exact h3
  exact Nat.le_trans (Nat.add_le_add_left hB (n + 1)) h1

private def phpFinRUPLine (m : Nat) : PRLine ((m + 1 + 1) * (m + 1)) :=
  let i0 : Fin (m + 2) := ⟨0, Nat.succ_pos (m + 1)⟩
  let i1 : Fin (m + 2) := ⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩
  let j0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
  let u0 : Lit ((m + 1 + 1) * (m + 1)) := ⟨phpVar (m + 1) i0 j0, true⟩
  let u1 : Lit ((m + 1 + 1) * (m + 1)) := ⟨phpVar (m + 1) i1 j0, true⟩
  .rup [] (.chain [([u0], u0), ([u1], u1)] (phpInjectivityClause (m + 1) i0 i1 j0))

/-- **Explicit Variable-Free `PRProof (phpCNF n)` (Heule–Biere–Wetzler 2017):**
constructs an `O(n^3)`-line Propagation Redundancy refutation of `phpCNF n` strictly over the
`(n + 1) * n` pigeonhole variables with zero extension variables. -/
def phpPRProof (n : Nat) : PRProof (phpCNF n) :=
  match n with
  | 0 =>
      have hNilMem : ([] : Clause ((0 + 1) * 0)) ∈ phpCNF 0 := by
        have hm := phpTotalityClause_mem_phpCNF 0 ⟨0, Nat.zero_lt_one⟩
        simpa only [phpTotalityClause, List.finRange_zero, List.map_nil] using hm
      { lines := [.rup [] (.chain [] [])]
        valid := by
          dsimp only [prLinesValid, PRLine.isValid, RUPCert.isValid, unitPropChain]
          rw [memBool_iff.mpr hNilMem]
          rfl
        nonempty := List.cons_ne_nil _ _
        last_nil := rfl }
  | m + 1 =>
      let stages := runPhpStagesDown (m + 1) m (Nat.lt_succ_self m) (phpCNF (m + 1))
      let i0 : Fin (m + 2) := ⟨0, Nat.succ_pos (m + 1)⟩
      let i1 : Fin (m + 2) := ⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩
      let j0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
      let u0 : Lit ((m + 1 + 1) * (m + 1)) := ⟨phpVar (m + 1) i0 j0, true⟩
      let u1 : Lit ((m + 1 + 1) * (m + 1)) := ⟨phpVar (m + 1) i1 j0, true⟩
      let finLine := phpFinRUPLine m
      have hBase0 : ∀ E ∈ phpCNF (m + 1), E ∈ phpCNF (m + 1) := fun _ h => h
      have hPref0 : ∀ q : Fin (m + 2), q.val ≤ m + 1 →
          phpPrefTot (m + 1) (m + 1) q ∈ phpCNF (m + 1) := by
        intro q _
        rw [phpPrefTot_full]
        exact phpTotalityClause_mem_phpCNF (m + 1) q
      have hShape0 : ∀ D ∈ phpCNF (m + 1), PhpStageClauseShape (m + 1) m D :=
        phpCNF_sub_stageShape (m + 1) m
      have hSpec := runPhpStagesDown_spec (m + 1) m (Nat.lt_succ_self m)
        (phpCNF (m + 1)) hBase0 hPref0 hShape0
      have hFinValid : finLine.isValid stages.2 = true := by
        obtain ⟨_, _, _, hBaseF, hPrefF, _⟩ := hSpec
        have hu0Mem : memBool [u0] stages.2 = true := by
          have hp := hPrefF i0 (Nat.zero_le 1)
          rw [phpPrefTot_one_succ m i0] at hp
          exact memBool_iff.mpr hp
        have hu1Mem : memBool [u1] stages.2 = true := by
          have hp := hPrefF i1 (Nat.le_refl 1)
          rw [phpPrefTot_one_succ m i1] at hp
          exact memBool_iff.mpr hp
        have hInjMem : memBool (phpInjectivityClause (m + 1) i0 i1 j0) stages.2 = true :=
          memBool_iff.mpr (hBaseF _ (phpInjectivityClause_mem_phpCNF (Nat.zero_lt_one) j0))
        have hne01 : u1.var ≠ u0.var := fun e => by
          have hi_eq : (1 : Nat) = 0 := congrArg Fin.val (phpVar_inj e).1
          omega
        have hunit_step : ∀ {N : Nat} {G : CNF N} {ρ : PartialAssign N} {u : Lit N}
            {rest : List (Clause N × Lit N)},
            memBool [u] G = true → ρ u.var = none →
            unitPropChain G ρ (([u], u) :: rest) =
              unitPropChain G (assignSet ρ u.var u.sign) rest := by
          intro N G ρ u rest hmem hnone
          dsimp only [unitPropChain]
          have hu : isUnitClauseUnder ρ [u] u = true := by
            dsimp only [isUnitClauseUnder]
            refine Bool.and_eq_true_iff.mpr
              ⟨memBool_iff.mpr List.mem_cons_self, List.all_eq_true.mpr fun l hl => ?_⟩
            obtain rfl := List.mem_singleton.mp hl
            exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true rfl))
          rw [hmem, hu, Bool.and_self, ite_pos_eq rfl, hnone]
        dsimp only [finLine, phpFinRUPLine, PRLine.isValid, RUPCert.isValid, assignNegClause]
        let ρa := assignSet (emptyAssign ((m + 1 + 1) * (m + 1))) u0.var true
        have hnone1 : ρa u1.var = none := by
          change assignSet (emptyAssign ((m + 1 + 1) * (m + 1))) u0.var true u1.var = none
          rw [assignSet_ne _ hne01]; rfl
        have hch : unitPropChain stages.2 (emptyAssign _) [([u0], u0), ([u1], u1)] =
            some (assignSet ρa u1.var true) := by
          rw [hunit_step hu0Mem rfl]
          exact hunit_step hu1Mem hnone1
        rw [hch]
        dsimp only
        rw [hInjMem, Bool.true_and]
        refine (Clause.falsifiedBy_iff _ _).mpr fun l hl => ?_
        rcases List.mem_cons.mp hl with rfl | h2
        · rw [assignSet_ne _ hne01.symm]
          exact assignSet_self _ _ _
        · obtain rfl := List.mem_singleton.mp h2
          exact assignSet_self _ _ _
      { lines := stages.1 ++ [finLine]
        valid := prLinesValid_append stages.1 [finLine] (phpCNF (m + 1)) hSpec.2.1 (by
          dsimp only [prLinesValid]
          rw [← hSpec.1, hFinValid]; rfl)
        nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        last_nil := by
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
          rfl }

/-- `O(n^3)` line-count bound for `phpPRProof n`: at most `(n + 1)^3` `PR`/`RUP` steps! -/
theorem phpPRProof_lines_le (n : Nat) :
    (phpPRProof n).lines.length ≤ (n + 1) ^ 3 := by
  cases n with
  | zero => decide
  | succ m =>
      dsimp only [phpPRProof]
      rw [List.length_append, List.length_singleton]
      have hSpec := runPhpStagesDown_spec (m + 1) m (Nat.lt_succ_self m)
        (phpCNF (m + 1)) (fun _ h => h)
        (fun q _ => by rw [phpPrefTot_full]; exact phpTotalityClause_mem_phpCNF (m + 1) q)
        (phpCNF_sub_stageShape (m + 1) m)
      have hlen : (runPhpStagesDown (m + 1) m (Nat.lt_succ_self m) (phpCNF (m + 1))).1.length ≤
          m * ((m + 2) * (m + 2)) := hSpec.2.2.1
      have hcube2 : (m + 2) ^ 3 = m * ((m + 2) * (m + 2)) + 2 * ((m + 2) * (m + 2)) := by
        have hp : (m + 2) ^ 3 = (m + 2) * ((m + 2) * (m + 2)) := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
        rw [hp, Nat.add_mul]
      change _ ≤ (m + 2) ^ 3
      rw [hcube2]
      have hpos : 1 ≤ 2 * ((m + 2) * (m + 2)) := by
        have : 1 ≤ (m + 2) * (m + 2) := Nat.mul_pos (by omega) (by omega)
        omega
      exact Nat.add_le_add hlen hpos

/-- Polynomial certificate-size bound `(phpPRProof n).size ≤ 16 * (n + 1)^6`. -/
theorem phpPRProof_size_le (n : Nat) :
    (phpPRProof n).size ≤ 16 * (n + 1) ^ 6 := by
  cases n with
  | zero => decide
  | succ m =>
      let N1 := m + 2
      have hN1_pos : 1 ≤ N1 := by dsimp only [N1]; omega
      have hSpec := runPhpStagesDown_spec (m + 1) m (Nat.lt_succ_self m)
        (phpCNF (m + 1)) (fun _ h => h)
        (fun q _ => by rw [phpPrefTot_full]; exact phpTotalityClause_mem_phpCNF (m + 1) q)
        (phpCNF_sub_stageShape (m + 1) m)
      have hsz := hSpec.2.2.2.2.2
      have hFlen : (phpCNF (m + 1)).length ≤ N1 ^ 3 := phpCNF_length_le (m + 1)
      have hN3_pos : 1 ≤ N1 ^ 3 := Nat.one_le_pow 3 N1 hN1_pos
      have hStepN3 : (m + 1) * (N1 * N1) ≤ N1 ^ 3 := by
        have hp : N1 ^ 3 = N1 * (N1 * N1) := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
        rw [hp]
        exact Nat.mul_le_mul_right (N1 * N1) (by dsimp only [N1]; omega)
      have hInner : 2 * ((phpCNF (m + 1)).length + (m + 1) * (N1 * N1)) + (m + 1) + 4 ≤
          10 * N1 ^ 3 := by
        have hmN3 : m + 1 ≤ N1 ^ 3 := by
          calc m + 1 ≤ N1 := by dsimp only [N1]; omega
            _ = N1 ^ 1 := (Nat.pow_one N1).symm
            _ ≤ N1 ^ 3 := Nat.pow_le_pow_right hN1_pos (by decide)
        have h4N3 : 4 ≤ 4 * N1 ^ 3 := Nat.le_mul_of_pos_right 4 hN3_pos
        omega
      have hMul1 : m * (N1 * N1 * (10 * N1 ^ 3)) ≤ 10 * N1 ^ 6 := by
        have hm_le : m ≤ N1 := by dsimp only [N1]; omega
        have hp6 : N1 * (N1 * N1 * N1 ^ 3) = N1 ^ 6 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
        calc m * (N1 * N1 * (10 * N1 ^ 3))
            ≤ N1 * (N1 * N1 * (10 * N1 ^ 3)) := Nat.mul_le_mul_right _ hm_le
          _ = 10 * (N1 * (N1 * N1 * N1 ^ 3)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
          _ = 10 * N1 ^ 6 := by rw [hp6]
      have hStagesLe : (runPhpStagesDown (m + 1) m (Nat.lt_succ_self m) (phpCNF (m + 1))).1.foldl
          (fun acc l => acc + l.size) 0 ≤ 10 * N1 ^ 6 :=
        Nat.le_trans hsz
          (Nat.le_trans (Nat.mul_le_mul_left m (Nat.mul_le_mul_left (N1 * N1) hInner)) hMul1)
      dsimp only [phpPRProof, PRProof.size]
      rw [prLines_foldl_append]
      have hFinSz : ([phpFinRUPLine m]).foldl (fun acc l => acc + l.size) 0 = 3 := rfl
      rw [hFinSz]
      have hN6_pos : 1 ≤ N1 ^ 6 := Nat.one_le_pow 6 N1 hN1_pos
      change _ ≤ 16 * N1 ^ 6
      omega

/-- **Theorem 2a (Heule–Biere–Wetzler 2017 — Polynomial-Size `PR` Refutation of `PHP_n` Without New
Variables, `100%` `[propext, Quot.sound]`):**
for every `n : Nat`, `phpPRProof n` is a valid `PRProof (phpCNF n)` strictly over the `(n + 1) * n`
original pigeonhole variables (`prProofUsesOnlyCNFVars = true`) using at most `(n + 1)^3` `PR`/`RUP`
steps and total certificate size at most `16 * (n + 1)^6`. -/
theorem pr_proves_php_without_new_vars_poly_size (n : Nat) :
    ∃ π : PRProof (phpCNF n),
      prProofUsesOnlyCNFVars π = true ∧
      π.lines.length ≤ (n + 1) ^ 3 ∧
      π.size ≤ 16 * (n + 1) ^ 6 :=
  ⟨phpPRProof n, prProofUsesOnlyCNFVars_phpCNF n (phpPRProof n),
   phpPRProof_lines_le n, phpPRProof_size_le n⟩

/-- Generic separation helper: any proof system `S` experiencing superpolynomial lower bounds on
`phpCNF n` cannot `p`-simulate `prSystem`. -/
theorem cannot_p_simulate_pr_of_php_lower_bound (S : CNFProofSystem)
    (hLB : ∀ K C : Nat, ∃ n : Nat, ∀ π : S.Proof (phpCNF n), C * (n + 2) ^ K < S.size π) :
    ¬ PSimulates S prSystem := by
  rintro ⟨c, k, hsim⟩
  let C_sim := (c + 1) * 28 ^ k
  obtain ⟨n, hn⟩ := hLB (6 * k) C_sim
  obtain ⟨πS, hπS⟩ := hsim (phpPRProof n)
  have hlt := hn πS
  have hn2_pos : 1 ≤ n + 2 := by omega
  have hn1_le : n + 1 ≤ n + 2 := by omega
  have hPrSz : (phpPRProof n).size ≤ 16 * (n + 2) ^ 6 :=
    Nat.le_trans (phpPRProof_size_le n) (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hn1_le 6))
  have hCnfSz : cnfSize (phpCNF n) ≤ 4 * (n + 2) ^ 6 := by
    calc cnfSize (phpCNF n)
        ≤ 4 * (n + 2) ^ 3 := cnfSize_phpCNF_le n
      _ ≤ 4 * (n + 2) ^ 6 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hn2_pos (by decide))
  have hVarLe : (n + 1) * n + 2 ≤ 8 * (n + 2) ^ 6 := by
    have h1 : (n + 1) * n + 2 ≤ (n + 2) * (n + 2) := by
      have : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (n + 2) * (n + 2) = (n + 2) ^ 2 := (Nat.pow_two (n + 2)).symm
    have h3 : (n + 2) ^ 2 ≤ (n + 2) ^ 6 := Nat.pow_le_pow_right hn2_pos (by decide)
    omega
  have hBaseLe : prSystem.size (phpPRProof n) + cnfSize (phpCNF n) + ((n + 1) * n) + 2 ≤
      28 * (n + 2) ^ 6 := by
    change (phpPRProof n).size + cnfSize (phpCNF n) + ((n + 1) * n) + 2 ≤ _
    omega
  have hPowLe : (prSystem.size (phpPRProof n) + cnfSize (phpCNF n) + ((n + 1) * n) + 2) ^ k ≤
      28 ^ k * (n + 2) ^ (6 * k) := by
    calc (prSystem.size (phpPRProof n) + cnfSize (phpCNF n) + ((n + 1) * n) + 2) ^ k
        ≤ (28 * (n + 2) ^ 6) ^ k := Nat.pow_le_pow_left hBaseLe k
      _ = 28 ^ k * ((n + 2) ^ 6) ^ k := Nat.mul_pow 28 ((n + 2) ^ 6) k
      _ = 28 ^ k * (n + 2) ^ (6 * k) := by rw [← Nat.pow_mul]
  have hUp : S.size πS ≤ C_sim * (n + 2) ^ (6 * k) := by
    calc S.size πS
        ≤ c * (prSystem.size (phpPRProof n) + cnfSize (phpCNF n) + ((n + 1) * n) + 2) ^ k := hπS
      _ ≤ (c + 1) * (28 ^ k * (n + 2) ^ (6 * k)) :=
          Nat.mul_le_mul (Nat.le_succ c) hPowLe
      _ = C_sim * (n + 2) ^ (6 * k) := (Nat.mul_assoc (c + 1) (28 ^ k) _).symm
  omega

/-- `PR` without new variables `p`-simulates tree-like resolution (`treeResSystem`). -/
theorem pr_p_simulates_treeRes : PSimulates prSystem treeResSystem := by
  have hTreeDag : PSimulates dagResSystem treeResSystem :=
    ⟨1, 1, fun {n cnf} (t : TreeResProof cnf) => by
      obtain ⟨π, hsz, _⟩ := treeRes_embeds_in_dagRes t
      refine ⟨π, ?_⟩
      dsimp only [dagResSystem, treeResSystem]
      rw [Nat.pow_one, Nat.one_mul]; omega⟩
  have hDagRup := dagRes_p_equiv_rup.1
  obtain ⟨hRupRat, hRatSpr, hSprPr⟩ := interference_hierarchy_p_simulations
  exact pSimulates_trans hSprPr
    (pSimulates_trans hRatSpr (pSimulates_trans hRupRat (pSimulates_trans hDagRup hTreeDag)))

/-- **Theorem 2b (Unconditional Exponential Separation of `PR` Without New Variables over `TreeRes`,
`100%` `[propext, Quot.sound]`):**
1. `PR` without new variables `p`-simulates `TreeRes`, while `TreeRes` does **not** `p`-simulate `PR`;
2. On `phpCNF n`, `PR` has `(n + 1)^3`-line (`≤ 16 * (n + 1)^6`-size) refutations without new
   variables, whereas every `TreeResProof (phpCNF n)` has size at least `2 ^ n`. -/
theorem pr_noNewVars_exponentially_separates_from_treeRes :
    (PSimulates prSystem treeResSystem ∧ ¬ PSimulates treeResSystem prSystem) ∧
    (∀ n : Nat,
      (∃ π : PRProof (phpCNF n),
        prProofUsesOnlyCNFVars π = true ∧
        π.lines.length ≤ (n + 1) ^ 3 ∧
        π.size ≤ 16 * (n + 1) ^ 6) ∧
      (∀ t : TreeResProof (phpCNF n), 2 ^ n ≤ t.tree.size)) := by
  refine ⟨⟨pr_p_simulates_treeRes, ?_⟩, fun n =>
    ⟨pr_proves_php_without_new_vars_poly_size n,
     fun t => (php_tree_resolution_exp_lower_bound n t.tree t.valid t.root_nil).2.2⟩⟩
  refine cannot_p_simulate_pr_of_php_lower_bound treeResSystem (fun K C => ?_)
  obtain ⟨n, _, hn⟩ := exp_dominates_poly K C
  exact ⟨n, fun t => Nat.lt_of_lt_of_le hn
    (php_tree_resolution_exp_lower_bound n t.tree t.valid t.root_nil).2.2⟩

/-- **Strict Separation of `PR` Without New Variables over `DAGRes` on `PHP_n`** given Haken's
superpolynomial `DAGRes` lower bound on `phpCNF` (matching `BussFregePHPPolyProof`'s hypothesis;
see Section 3 for the **unconditional** separation `¬ PSimulates dagResSystem prSystem` via
`gridTseitinCNF`!). -/
theorem pr_noNewVars_strictly_stronger_than_dagRes_of_php_lower_bound
    (hLB : ∀ k C : Nat, ∃ n : Nat, 2 ≤ n ∧
      ∀ π : DAGResProof (phpCNF n), C * (n + 2) ^ k < π.size) :
    PSimulates prSystem dagResSystem ∧ ¬ PSimulates dagResSystem prSystem := by
  obtain ⟨hRupRat, hRatSpr, hSprPr⟩ := interference_hierarchy_p_simulations
  refine ⟨pSimulates_trans hSprPr
            (pSimulates_trans hRatSpr (pSimulates_trans hRupRat dagRes_p_equiv_rup.1)),
          cannot_p_simulate_pr_of_php_lower_bound dagResSystem (fun K C => ?_)⟩
  obtain ⟨n, _, hn⟩ := hLB K C
  exact ⟨n, hn⟩


/-- Zero-step `RUPCert` constructor: uses `mkTautOrChain` if `CD` is tautological, else locates a
clause `E ∈ F` falsified by `assignNegClause CD`. -/
private def mkZeroStepCert3 {N : Nat} (F : CNF N) (CD : Clause N) : RUPCert N :=
  if isTautClause CD = true then
    mkTautOrChain CD (.chain [] [])
  else
    match F.find? (fun E => E.falsifiedBy (assignNegClause CD)) with
    | some E => .chain [] E
    | none => .chain [] []

private theorem mkZeroStepCert3_size_le {N : Nat} (F : CNF N) (CD : Clause N) :
    (mkZeroStepCert3 F CD).size ≤ 2 := by
  dsimp only [mkZeroStepCert3]
  refine if ht : isTautClause CD = true then ?_ else ?_
  · rw [ite_pos_eq ht]
    exact (taut_find_valid (F := F) (.chain [] []) ht).1
  · rw [ite_neg_eq ht]
    cases F.find? (fun E => E.falsifiedBy (assignNegClause CD)) <;>
      dsimp only [RUPCert.size, List.length_nil] <;> omega

private theorem mkZeroStepCert3_valid_of_sub {N : Nat} {F : CNF N} {CD E : Clause N}
    (hEF : E ∈ F) (hsub : ∀ m ∈ E, m ∈ CD) :
    (mkZeroStepCert3 F CD).isValid F CD = true := by
  dsimp only [mkZeroStepCert3]
  refine if ht : isTautClause CD = true then ?_ else ?_
  · rw [ite_pos_eq ht]
    exact (taut_find_valid (F := F) (.chain [] []) ht).2
  · rw [ite_neg_eq ht]
    have hnt : isTautClause CD = false := Bool.eq_false_iff.mpr ht
    have hfalCD := assignNegClause_falsifies_of_not_taut hnt
    have hfalE : E.falsifiedBy (assignNegClause CD) = true :=
      (Clause.falsifiedBy_iff _ E).mpr fun m hm => hfalCD m (hsub m hm)
    cases hf : F.find? (fun X => X.falsifiedBy (assignNegClause CD)) with
    | none => exact False.elim (absurd hfalE (List.find?_eq_none.mp hf E hEF))
    | some X =>
        dsimp only [RUPCert.isValid, unitPropChain]
        exact Bool.and_eq_true_iff.mpr
          ⟨memBool_iff.mpr (List.mem_of_find?_eq_some hf),
           List.find?_some (p := fun Y : Clause N => Y.falsifiedBy (assignNegClause CD)) hf⟩

/-! ## Section 3: Theorem 3b — Kiesl–Rebola-Pardo–Heule (2018) `PR` Without New Variables
`p`-Simulating `ER` -/

/-- Guard variable `y = ⟨n, _⟩` in `guardedExtPadCNF cnf k : CNF (n + (1 + k))`. -/
def guardVar (n k : Nat) : Fin (n + (1 + k)) :=
  ⟨n, by omega⟩

/-- Recycled extension-slot variable `x_j = ⟨n + 1 + j, _⟩` (`j : Fin k`) in
`guardedExtPadCNF cnf k : CNF (n + (1 + k))`. -/
def extSlotVar (n k : Nat) (j : Fin k) : Fin (n + (1 + k)) :=
  ⟨n + 1 + j.val, by have := j.isLt; omega⟩

/-- Forced unit guard clause `[y]` ensuring `y = true` in every satisfying assignment. -/
def guardUnitClause (n k : Nat) : Clause (n + (1 + k)) :=
  [⟨guardVar n k, true⟩]

/-- Guarded extension-occurrence clause `y ∨ x_0 ∨ ⋯ ∨ x_{k-1}` ensuring every extension-slot
variable `x_j` syntactically occurs in `guardedExtPadCNF cnf k` while remaining blocked under
`[y]`. -/
def guardExtClause (n k : Nat) : Clause (n + (1 + k)) :=
  ⟨guardVar n k, true⟩ :: (List.finRange k).map (fun j => ⟨extSlotVar n k j, true⟩)

/-- **Kiesl–Rebola-Pardo–Heule (2018) Guarded Extension-Space CNF (`guardedExtPadCNF cnf k`):**
augments `liftCNF (1 + k) cnf` with `[y]` and `y ∨ x_0 ∨ ⋯ ∨ x_{k-1}` so that:
1. `guardedExtPadCNF cnf k` is equisatisfiable with `cnf`;
2. every variable in `Fin (n + (1 + k))` syntactically occurs in `guardedExtPadCNF cnf k`
   whenever every variable of `cnf` occurs in `cnf`;
3. `k` conditional extension variables `x_0, …, x_{k-1}` can be recycled by `RAT` / `SPR` / `PR`
   derivations adding **zero** new variables outside `guardedExtPadCNF cnf k`. -/
def guardedExtPadCNF {n : Nat} (cnf : CNF n) (k : Nat) : CNF (n + (1 + k)) :=
  liftCNF (1 + k) cnf ++ [guardUnitClause n k, guardExtClause n k]

/-- Exact equisatisfiability between `guardedExtPadCNF cnf k` and `cnf` (`[propext, Quot.sound]`). -/
theorem guardedExtPadCNF_equisatisfiable {n : Nat} (cnf : CNF n) (k : Nat) :
    (∃ α : Assignment (n + (1 + k)), (guardedExtPadCNF cnf k).eval α = true) ↔
      (∃ α₀ : Assignment n, cnf.eval α₀ = true) := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨fun u => α (Fin.castAdd (1 + k) u), ?_⟩
    rw [← liftCNF_eval (k := 1 + k) cnf α, CNF.eval_eq_true_iff]
    intro c hc
    exact (CNF.eval_eq_true_iff _ α).mp hα c (List.mem_append_left _ hc)
  · rintro ⟨α₀, hα₀⟩
    let α : Assignment (n + (1 + k)) :=
      fun v => if h : v.val < n then α₀ ⟨v.val, h⟩ else decide (v.val = n)
    refine ⟨α, (CNF.eval_eq_true_iff _ α).mpr fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hlift | hpad
    · have hEq : (fun u : Fin n => α (Fin.castAdd (1 + k) u)) = α₀ := by
        funext u
        dsimp only [α, Fin.val_castAdd]
        rw [dite_pos_eq u.isLt]
      have hev : (liftCNF (1 + k) cnf).eval α = true := by
        rw [liftCNF_eval, hEq]; exact hα₀
      exact (CNF.eval_eq_true_iff _ α).mp hev c hlift
    · have hy : α (guardVar n k) = true := by
        dsimp only [α, guardVar]
        rw [dite_neg_eq (Nat.lt_irrefl n)]
        exact decide_eq_true rfl
      rcases List.mem_cons.mp hpad with rfl | h2
      · exact (Clause.eval_eq_true_iff _ α).mpr ⟨⟨guardVar n k, true⟩, List.mem_cons_self,
          by dsimp only [Lit.eval]; rw [hy]; rfl⟩
      · obtain rfl := List.mem_singleton.mp h2
        exact (Clause.eval_eq_true_iff _ α).mpr ⟨⟨guardVar n k, true⟩, List.mem_cons_self,
          by dsimp only [Lit.eval]; rw [hy]; rfl⟩

/-- Unsatisfiability equivalence `cnf.Unsatisfiable ↔ (guardedExtPadCNF cnf k).Unsatisfiable`. -/
theorem guardedExtPadCNF_unsat_iff {n : Nat} (cnf : CNF n) (k : Nat) :
    cnf.Unsatisfiable ↔ (guardedExtPadCNF cnf k).Unsatisfiable := by
  constructor
  · intro hunsat α
    cases hev : (guardedExtPadCNF cnf k).eval α with
    | false => rfl
    | true =>
        obtain ⟨α₀, hα₀⟩ := (guardedExtPadCNF_equisatisfiable cnf k).mp ⟨α, hev⟩
        rw [hunsat α₀] at hα₀; cases hα₀
  · intro hunsat α₀
    cases hev : cnf.eval α₀ with
    | false => rfl
    | true =>
        obtain ⟨α, hα⟩ := (guardedExtPadCNF_equisatisfiable cnf k).mpr ⟨α₀, hev⟩
        rw [hunsat α] at hα; cases hα

/-- Every variable in `Fin (n + (1 + k))` syntactically occurs in `guardedExtPadCNF cnf k`
whenever every variable of `Fin n` occurs in `cnf`. -/
theorem occursInCNF_guardedExtPadCNF {n : Nat} {cnf : CNF n} (k : Nat)
    (hOrig : ∀ u : Fin n, occursInCNF u cnf = true) (v : Fin (n + (1 + k))) :
    occursInCNF v (guardedExtPadCNF cnf k) = true := by
  dsimp only [occursInCNF]
  refine if hlt : v.val < n then ?_ else ?_
  · obtain ⟨c, hc, hocc⟩ := List.any_eq_true.mp (hOrig ⟨v.val, hlt⟩)
    obtain ⟨l, hl, hlv⟩ := List.any_eq_true.mp hocc
    have hlEq : l.var = ⟨v.val, hlt⟩ := of_decide_eq_true hlv
    refine List.any_eq_true.mpr ⟨liftClause (1 + k) c,
      List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩), ?_⟩
    refine List.any_eq_true.mpr ⟨liftLit (1 + k) l, List.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
    refine decide_eq_true (Fin.ext ?_)
    dsimp only [liftLit, Fin.val_castAdd]
    rw [hlEq]
  · refine if heq : v.val = n then ?_ else ?_
    · refine List.any_eq_true.mpr ⟨guardUnitClause n k,
        List.mem_append_right _ List.mem_cons_self, ?_⟩
      refine List.any_eq_true.mpr ⟨⟨guardVar n k, true⟩, List.mem_cons_self, ?_⟩
      exact decide_eq_true (Fin.ext (by dsimp only [guardVar]; exact heq.symm))
    · have hj_lt : v.val - (n + 1) < k := by have := v.isLt; omega
      let j : Fin k := ⟨v.val - (n + 1), hj_lt⟩
      refine List.any_eq_true.mpr ⟨guardExtClause n k,
        List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
      refine List.any_eq_true.mpr ⟨⟨extSlotVar n k j, true⟩,
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩), ?_⟩
      refine decide_eq_true (Fin.ext ?_)
      dsimp only [extSlotVar, j]
      omega

private theorem cnfSize_append_eq {N : Nat} :
    ∀ (F₁ F₂ : CNF N), cnfSize (F₁ ++ F₂) = cnfSize F₁ + cnfSize F₂
  | [], _ => by dsimp only [List.nil_append, cnfSize]; omega
  | c :: cs, F₂ => by
      dsimp only [List.cons_append, cnfSize]
      rw [cnfSize_append_eq cs F₂]; omega

private theorem cnfSize_liftCNF_eq {n m : Nat} :
    ∀ (cnf : CNF n), cnfSize (liftCNF m cnf) = cnfSize cnf
  | [] => rfl
  | c :: cs => by
      change (liftClause m c).length + 1 + cnfSize (liftCNF m cs) = c.length + 1 + cnfSize cs
      dsimp only [liftClause]
      rw [List.length_map, cnfSize_liftCNF_eq cs]

/-- Exact size of `guardedExtPadCNF cnf k`: `cnfSize cnf + k + 4`. -/
theorem cnfSize_guardedExtPadCNF {n : Nat} (cnf : CNF n) (k : Nat) :
    cnfSize (guardedExtPadCNF cnf k) = cnfSize cnf + k + 4 := by
  dsimp only [guardedExtPadCNF]
  rw [cnfSize_append_eq, cnfSize_liftCNF_eq]
  change cnfSize cnf + ((guardUnitClause n k).length + 1 +
    ((guardExtClause n k).length + 1 + 0)) = cnfSize cnf + k + 4
  dsimp only [guardUnitClause, guardExtClause]
  rw [List.length_cons, List.length_nil, List.length_cons, List.length_map, @List.length_finRange k]
  omega

/-- Variable embedding `Fin (n + m) → Fin (n + (1 + K))` (`m ≤ K`) skipping `guardVar n K`. -/
def shiftAfterGuard (n m K : Nat) (hmK : m ≤ K) (v : Fin (n + m)) : Fin (n + (1 + K)) :=
  if h : v.val < n then
    ⟨v.val, by omega⟩
  else
    ⟨v.val + 1, by have := v.isLt; omega⟩

private theorem shiftAfterGuard_inj {n m K : Nat} (hmK : m ≤ K) {u v : Fin (n + m)}
    (h : shiftAfterGuard n m K hmK u = shiftAfterGuard n m K hmK v) : u = v := by
  have hv := congrArg Fin.val h
  dsimp only [shiftAfterGuard] at hv
  refine if hu : u.val < n then ?_ else ?_
  · rw [dite_pos_eq hu] at hv
    refine if hvv : v.val < n then ?_ else ?_
    · rw [dite_pos_eq hvv] at hv; exact Fin.ext hv
    · rw [dite_neg_eq hvv] at hv; dsimp only at hv; omega
  · rw [dite_neg_eq hu] at hv
    refine if hvv : v.val < n then ?_ else ?_
    · rw [dite_pos_eq hvv] at hv; dsimp only at hv; omega
    · rw [dite_neg_eq hvv] at hv; dsimp only at hv; exact Fin.ext (by omega)

/-- Shift a literal across `shiftAfterGuard`. -/
def shiftLitAfterGuard {n m K : Nat} (hmK : m ≤ K) (l : Lit (n + m)) : Lit (n + (1 + K)) :=
  ⟨shiftAfterGuard n m K hmK l.var, l.sign⟩

private theorem shiftLitAfterGuard_inj {n m K : Nat} (hmK : m ≤ K) {l₁ l₂ : Lit (n + m)}
    (h : shiftLitAfterGuard hmK l₁ = shiftLitAfterGuard hmK l₂) : l₁ = l₂ := by
  rcases l₁ with ⟨v1, s1⟩; rcases l₂ with ⟨v2, s2⟩
  dsimp only [shiftLitAfterGuard] at h
  injection h with hv hs
  rw [shiftAfterGuard_inj hmK hv, hs]

private theorem shiftLitAfterGuard_neg {n m K : Nat} (hmK : m ≤ K) (l : Lit (n + m)) :
    shiftLitAfterGuard hmK l.neg = (shiftLitAfterGuard hmK l).neg := rfl

/-- Shift a clause across `shiftAfterGuard`. -/
def shiftClauseAfterGuard {n m K : Nat} (hmK : m ≤ K) (c : Clause (n + m)) :
    Clause (n + (1 + K)) :=
  c.map (shiftLitAfterGuard hmK)

private theorem shiftClauseAfterGuard_liftClause {n m K : Nat} (hmK : m ≤ K) (c : Clause n) :
    shiftClauseAfterGuard hmK (liftClause m c) = liftClause (1 + K) c := by
  dsimp only [shiftClauseAfterGuard, liftClause]
  rw [List.map_map]
  refine List.map_congr_left fun l _ => ?_
  rcases l with ⟨u, s⟩
  dsimp only [Function.comp, liftLit, shiftLitAfterGuard, shiftAfterGuard, Fin.val_castAdd]
  rw [dite_pos_eq u.isLt]
  rfl

private def GuardedTseitinInv (n K idx : Nat) (F : CNF (n + (1 + K))) : Prop :=
  guardUnitClause n K ∈ F ∧
  ∀ D ∈ F, ∀ m ∈ D, m.var.val ≤ n + idx ∨ (D = guardExtClause n K ∧ m.sign = true)

private theorem guardedTseitinInv_init {n : Nat} (cnf : CNF n) (K : Nat) :
    GuardedTseitinInv n K 0 (guardedExtPadCNF cnf K) := by
  refine ⟨List.mem_append_right _ List.mem_cons_self, fun D hD m hm => ?_⟩
  rcases List.mem_append.mp hD with hlift | hpad
  · obtain ⟨c0, _, rfl⟩ := List.mem_map.mp hlift
    obtain ⟨l0, _, rfl⟩ := List.mem_map.mp hm
    left
    dsimp only [liftLit, Fin.val_castAdd]
    have := l0.var.isLt; omega
  · rcases List.mem_cons.mp hpad with rfl | h2
    · obtain rfl := List.mem_singleton.mp hm
      left; dsimp only [guardVar]; omega
    · obtain rfl := List.mem_singleton.mp h2
      right
      refine ⟨rfl, ?_⟩
      rcases List.mem_cons.mp hm with rfl | hmap
      · rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmap; rfl

/-- Add the 3 Tseitin clauses for a single extension gate `x ↔ (l1 ∧ l2)` (`x = n + 1 + idx`) as
`RATLine.rat` steps without new variables over `F`. -/
def mkGuardedTseitinRATLines {n K : Nat} (idx : Nat) (hIdx : idx < K)
    (l1 l2 : Lit (n + (1 + K))) (F : CNF (n + (1 + K))) : List (RATLine (n + (1 + K))) :=
  let x : Fin (n + (1 + K)) := ⟨n + 1 + idx, by omega⟩
  let C1 : Clause (n + (1 + K)) := [⟨x, true⟩, l1.neg, l2.neg]
  let F1 := F ++ [C1]
  let C2 : Clause (n + (1 + K)) := [⟨x, false⟩, l1]
  let G := guardExtClause n K
  let certG2 := mkZeroStepCert3 F1 (C2 ++ G.filter (fun m => decide (m ≠ ⟨x, true⟩)))
  let certC12 := mkZeroStepCert3 F1 (C2 ++ C1.filter (fun m => decide (m ≠ ⟨x, true⟩)))
  let F2 := F1 ++ [C2]
  let C3 : Clause (n + (1 + K)) := [⟨x, false⟩, l2]
  let certG3 := mkZeroStepCert3 F2 (C3 ++ G.filter (fun m => decide (m ≠ ⟨x, true⟩)))
  let certC13 := mkZeroStepCert3 F2 (C3 ++ C1.filter (fun m => decide (m ≠ ⟨x, true⟩)))
  [.rat C1 ⟨x, true⟩ [],
   .rat C2 ⟨x, false⟩ [(G, certG2), (C1, certC12)],
   .rat C3 ⟨x, false⟩ [(G, certG3), (C1, certC13)]]

private theorem mkGuardedTseitinRATLines_spec {n K : Nat} (idx : Nat) (hIdx : idx < K)
    (l1 l2 : Lit (n + (1 + K))) (hl1 : l1.var.val ≤ n + idx) (hl2 : l2.var.val ≤ n + idx)
    (F : CNF (n + (1 + K))) (hInv : GuardedTseitinInv n K idx F) :
    let ls := mkGuardedTseitinRATLines idx hIdx l1 l2 F
    let x : Fin (n + (1 + K)) := ⟨n + 1 + idx, by omega⟩
    ratLinesValid F ls = true ∧
    ls.foldl (fun acc l => acc + l.size) 0 ≤ 11 ∧
    (∀ c ∈ tseitinAndClauses x ⟨l1, l2⟩, c ∈ F ++ ls.map RATLine.clause) ∧
    GuardedTseitinInv n K (idx + 1) (F ++ ls.map RATLine.clause) := by
  intro ls x
  let C1 : Clause (n + (1 + K)) := [⟨x, true⟩, l1.neg, l2.neg]
  let F1 := F ++ [C1]
  let C2 : Clause (n + (1 + K)) := [⟨x, false⟩, l1]
  let G := guardExtClause n K
  let F2 := F1 ++ [C2]
  let C3 : Clause (n + (1 + K)) := [⟨x, false⟩, l2]
  have hx_val : x.val = n + 1 + idx := rfl
  have hl1_ne_x : l1.neg ≠ ⟨x, true⟩ := fun e => by
    have := congrArg (fun q => q.var.val) e; dsimp only [Lit.neg] at this; omega
  have hl2_ne_x : l2.neg ≠ ⟨x, true⟩ := fun e => by
    have := congrArg (fun q => q.var.val) e; dsimp only [Lit.neg] at this; omega
  have hy_ne_x : (⟨guardVar n K, true⟩ : Lit (n + (1 + K))) ≠ ⟨x, true⟩ := fun e => by
    have := congrArg (fun q => q.var.val) e; dsimp only [guardVar] at this; omega
  have hy_in_Gfilt : ⟨guardVar n K, true⟩ ∈ G.filter (fun m => decide (m ≠ ⟨x, true⟩)) :=
    List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true hy_ne_x⟩
  have hv1 : (RATLine.rat C1 ⟨x, true⟩ []).isValid F = true := by
    dsimp only [RATLine.isValid]
    refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr List.mem_cons_self,
      List.all_eq_true.mpr fun D hDf => ?_⟩
    have hmem : ⟨x, false⟩ ∈ D := memBool_iff.mp (List.mem_filter.mp hDf).2
    rcases hInv.2 D (List.mem_filter.mp hDf).1 ⟨x, false⟩ hmem with hle | ⟨_, hs⟩
    · dsimp only at hle; omega
    · cases hs
  have hv2 : (RATLine.rat C2 ⟨x, false⟩
      [(G, mkZeroStepCert3 F1 (C2 ++ G.filter (fun m => decide (m ≠ ⟨x, true⟩)))),
       (C1, mkZeroStepCert3 F1 (C2 ++ C1.filter (fun m => decide (m ≠ ⟨x, true⟩))))]).isValid F1 =
        true := by
    dsimp only [RATLine.isValid]
    refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr List.mem_cons_self,
      List.all_eq_true.mpr fun D hDf => ?_⟩
    obtain ⟨hDF1, hxD_b⟩ := List.mem_filter.mp hDf
    have hxD : ⟨x, true⟩ ∈ D := memBool_iff.mp hxD_b
    have hD_cases : D = G ∨ D = C1 := by
      rcases List.mem_append.mp hDF1 with hDF | hDC1
      · rcases hInv.2 D hDF ⟨x, true⟩ hxD with hle | ⟨hDG, _⟩
        · dsimp only at hle; omega
        · exact Or.inl hDG
      · exact Or.inr (List.mem_singleton.mp hDC1)
    rcases hD_cases with rfl | rfl
    · refine List.any_eq_true.mpr ⟨(G, _), List.mem_cons_self,
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, ?_⟩⟩
      refine mkZeroStepCert3_valid_of_sub (List.mem_append_left _ hInv.1) fun m hm => ?_
      obtain rfl := List.mem_singleton.mp hm
      exact List.mem_append_right C2 hy_in_Gfilt
    · refine List.any_eq_true.mpr ⟨(C1, _), List.mem_cons_of_mem _ List.mem_cons_self,
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, ?_⟩⟩
      have ht : isTautClause (C2 ++ C1.filter (fun m => decide (m ≠ ⟨x, true⟩))) = true := by
        refine List.any_eq_true.mpr ⟨l1,
          List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),
          memBool_iff.mpr (List.mem_append_right C2 (List.mem_filter.mpr
            ⟨List.mem_cons_of_mem _ List.mem_cons_self, decide_eq_true hl1_ne_x⟩))⟩
      dsimp only [mkZeroStepCert3]
      rw [ite_pos_eq ht]
      exact (taut_find_valid (F := F1) (.chain [] []) ht).2
  have hv3 : (RATLine.rat C3 ⟨x, false⟩
      [(G, mkZeroStepCert3 F2 (C3 ++ G.filter (fun m => decide (m ≠ ⟨x, true⟩)))),
       (C1, mkZeroStepCert3 F2 (C3 ++ C1.filter (fun m => decide (m ≠ ⟨x, true⟩))))]).isValid F2 =
        true := by
    dsimp only [RATLine.isValid]
    refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr List.mem_cons_self,
      List.all_eq_true.mpr fun D hDf => ?_⟩
    obtain ⟨hDF2, hxD_b⟩ := List.mem_filter.mp hDf
    have hxD : ⟨x, true⟩ ∈ D := memBool_iff.mp hxD_b
    have hD_cases : D = G ∨ D = C1 := by
      rcases List.mem_append.mp hDF2 with hDF1 | hDC2
      · rcases List.mem_append.mp hDF1 with hDF | hDC1
        · rcases hInv.2 D hDF ⟨x, true⟩ hxD with hle | ⟨hDG, _⟩
          · dsimp only at hle; omega
          · exact Or.inl hDG
        · exact Or.inr (List.mem_singleton.mp hDC1)
      · obtain rfl := List.mem_singleton.mp hDC2
        rcases List.mem_cons.mp hxD with h1 | h2
        · cases h1
        · have hm1 := List.mem_singleton.mp h2
          have := congrArg (fun q => q.var.val) hm1
          dsimp only [x] at this; omega
    rcases hD_cases with rfl | rfl
    · refine List.any_eq_true.mpr ⟨(G, _), List.mem_cons_self,
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, ?_⟩⟩
      refine mkZeroStepCert3_valid_of_sub
        (List.mem_append_left _ (List.mem_append_left _ hInv.1)) fun m hm => ?_
      obtain rfl := List.mem_singleton.mp hm
      exact List.mem_append_right C3 hy_in_Gfilt
    · refine List.any_eq_true.mpr ⟨(C1, _), List.mem_cons_of_mem _ List.mem_cons_self,
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, ?_⟩⟩
      have ht : isTautClause (C3 ++ C1.filter (fun m => decide (m ≠ ⟨x, true⟩))) = true := by
        refine List.any_eq_true.mpr ⟨l2,
          List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),
          memBool_iff.mpr (List.mem_append_right C3 (List.mem_filter.mpr
            ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
             decide_eq_true hl2_ne_x⟩))⟩
      dsimp only [mkZeroStepCert3]
      rw [ite_pos_eq ht]
      exact (taut_find_valid (F := F2) (.chain [] []) ht).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [ls, mkGuardedTseitinRATLines, ratLinesValid, RATLine.clause]
    exact Bool.and_eq_true_iff.mpr ⟨hv1, Bool.and_eq_true_iff.mpr ⟨hv2,
      Bool.and_eq_true_iff.mpr ⟨hv3, rfl⟩⟩⟩
  · dsimp only [ls, mkGuardedTseitinRATLines, List.foldl_cons, List.foldl_nil, RATLine.size]
    rw [certsSize_cons, certsSize_cons, certsSize_cons, certsSize_cons]
    have hnil : certsSize ([] : List (Clause (n + (1 + K)) × RUPCert (n + (1 + K)))) = 0 := rfl
    rw [hnil]
    have s1 := mkZeroStepCert3_size_le F1 (C2 ++ G.filter (fun m => decide (m ≠ ⟨x, true⟩)))
    have s2 := mkZeroStepCert3_size_le F1 (C2 ++ C1.filter (fun m => decide (m ≠ ⟨x, true⟩)))
    have s3 := mkZeroStepCert3_size_le F2 (C3 ++ G.filter (fun m => decide (m ≠ ⟨x, true⟩)))
    have s4 := mkZeroStepCert3_size_le F2 (C3 ++ C1.filter (fun m => decide (m ≠ ⟨x, true⟩)))
    dsimp only [F2, F1, C1, C2, C3, G, x] at s1 s2 s3 s4 ⊢
    omega
  · intro c hc
    dsimp only [tseitinAndClauses] at hc
    dsimp only [ls, mkGuardedTseitinRATLines, List.map_cons, List.map_nil, RATLine.clause]
    rcases List.mem_cons.mp hc with rfl | hc1
    · exact List.mem_append_right F (List.mem_cons_of_mem _ List.mem_cons_self)
    · rcases List.mem_cons.mp hc1 with rfl | hc2
      · exact List.mem_append_right F
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · obtain rfl := List.mem_singleton.mp hc2
        exact List.mem_append_right F List.mem_cons_self
  · refine ⟨List.mem_append_left _ hInv.1, fun D hD m hm => ?_⟩
    rcases List.mem_append.mp hD with hDF | hDnew
    · rcases hInv.2 D hDF m hm with hle | hG
      · exact Or.inl (by omega)
      · exact Or.inr hG
    · dsimp only [ls, mkGuardedTseitinRATLines, List.map_cons, List.map_nil, RATLine.clause] at hDnew
      left
      rcases List.mem_cons.mp hDnew with rfl | hrest1
      · rcases List.mem_cons.mp hm with rfl | hm1
        · dsimp only [x]; omega
        · rcases List.mem_cons.mp hm1 with rfl | hm2
          · dsimp only [Lit.neg]; omega
          · obtain rfl := List.mem_singleton.mp hm2; dsimp only [Lit.neg]; omega
      · rcases List.mem_cons.mp hrest1 with rfl | hrest2
        · rcases List.mem_cons.mp hm with rfl | hm1
          · dsimp only [x]; omega
          · obtain rfl := List.mem_singleton.mp hm1; omega
        · obtain rfl := List.mem_singleton.mp hrest2
          rcases List.mem_cons.mp hm with rfl | hm1
          · dsimp only [x]; omega
          · obtain rfl := List.mem_singleton.mp hm1; omega

private theorem ratLinesValid_append {N : Nat} :
    ∀ (ls1 ls2 : List (RATLine N)) (F : CNF N),
      ratLinesValid F ls1 = true →
      ratLinesValid (F ++ ls1.map RATLine.clause) ls2 = true →
      ratLinesValid F (ls1 ++ ls2) = true
  | [], _, F, _, h2 => by rwa [List.map_nil, List.append_nil] at h2
  | l :: ls1, ls2, F, h1, h2 => by
      simp only [ratLinesValid, Bool.and_eq_true] at h1
      simp only [List.cons_append, ratLinesValid, Bool.and_eq_true]
      refine ⟨h1.1, ratLinesValid_append ls1 ls2 (F ++ [l.clause]) h1.2 ?_⟩
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using h2

private theorem ratLines_foldl_shift {N : Nat} :
    ∀ (ls : List (RATLine N)) (init : Nat),
      ls.foldl (fun acc l => acc + l.size) init =
        init + ls.foldl (fun acc l => acc + l.size) 0
  | [], init => (Nat.add_zero init).symm
  | l :: ls, init => by
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ratLines_foldl_shift ls (init + l.size), ratLines_foldl_shift ls l.size, Nat.add_assoc]

private theorem ratLines_foldl_append {N : Nat} (ls1 ls2 : List (RATLine N)) :
    (ls1 ++ ls2).foldl (fun acc l => acc + l.size) 0 =
      ls1.foldl (fun acc l => acc + l.size) 0 + ls2.foldl (fun acc l => acc + l.size) 0 := by
  induction ls1 with
  | nil => dsimp only [List.nil_append, List.foldl_nil]; omega
  | cons l ls1 ih =>
      simp only [List.cons_append, List.foldl_cons, Nat.zero_add]
      rw [ratLines_foldl_shift (ls1 ++ ls2) l.size, ratLines_foldl_shift ls1 l.size, ih,
          Nat.add_assoc]

private def compileGuardedExtDefs {n m K : Nat} (hmK : m ≤ K) :
    (idx : Nat) → (defs : List (ERExtDef (n + m))) → idx + defs.length ≤ m →
    CNF (n + (1 + K)) → List (RATLine (n + (1 + K))) × CNF (n + (1 + K))
  | _, [], _, F => ([], F)
  | idx, d :: ds, hlen, F =>
      have hIdxK : idx < K := by rw [List.length_cons] at hlen; omega
      let l1 := shiftLitAfterGuard hmK d.lit1
      let l2 := shiftLitAfterGuard hmK d.lit2
      let ls1 := mkGuardedTseitinRATLines idx hIdxK l1 l2 F
      let F1 := F ++ ls1.map RATLine.clause
      let r2 := compileGuardedExtDefs hmK (idx + 1) ds (by rw [List.length_cons] at hlen; omega) F1
      (ls1 ++ r2.1, r2.2)

private theorem shiftAfterGuard_le_of_lt {n m K : Nat} (hmK : m ≤ K) {v : Fin (n + m)}
    {idx : Nat} (hlt : v.val < n + idx) :
    (shiftAfterGuard n m K hmK v).val ≤ n + idx := by
  dsimp only [shiftAfterGuard]
  refine if hv : v.val < n then ?_ else ?_
  · rw [dite_pos_eq hv]; dsimp only; omega
  · rw [dite_neg_eq hv]; dsimp only; omega

private theorem compileGuardedExtDefs_spec {n m K : Nat} (hmK : m ≤ K) :
    ∀ (idx : Nat) (defs : List (ERExtDef (n + m))) (hlen : idx + defs.length ≤ m)
      (F : CNF (n + (1 + K))),
      erExtDefsValid n m idx defs = true →
      GuardedTseitinInv n K idx F →
      let res := compileGuardedExtDefs hmK idx defs hlen F
      res.2 = F ++ res.1.map RATLine.clause ∧
      ratLinesValid F res.1 = true ∧
      res.1.foldl (fun acc l => acc + l.size) 0 ≤ 11 * defs.length ∧
      (∀ c ∈ erAllExtClauses n m idx defs, shiftClauseAfterGuard hmK c ∈ res.2)
  | _, [], _, F, _, _ => by
      refine ⟨(List.append_nil F).symm, rfl, Nat.zero_le _, fun c hc => ?_⟩
      dsimp only [erAllExtClauses] at hc; cases hc
  | idx, d :: ds, hlen, F, hVal, hInv => by
      intro res
      simp only [erExtDefsValid, Bool.and_eq_true, decide_eq_true_eq] at hVal
      have hIdxM : n + idx < n + m := by rw [List.length_cons] at hlen; omega
      have hIdxK : idx < K := by rw [List.length_cons] at hlen; omega
      let l1 := shiftLitAfterGuard hmK d.lit1
      let l2 := shiftLitAfterGuard hmK d.lit2
      have hl1 : l1.var.val ≤ n + idx := shiftAfterGuard_le_of_lt hmK hVal.1.1
      have hl2 : l2.var.val ≤ n + idx := shiftAfterGuard_le_of_lt hmK hVal.1.2
      obtain ⟨hv1, hsz1, hmem1, hInv1⟩ :=
        mkGuardedTseitinRATLines_spec idx hIdxK l1 l2 hl1 hl2 F hInv
      let ls1 := mkGuardedTseitinRATLines idx hIdxK l1 l2 F
      let F1 := F ++ ls1.map RATLine.clause
      obtain ⟨heq2, hv2, hsz2, hmem2⟩ :=
        compileGuardedExtDefs_spec hmK (idx + 1) ds
          (by rw [List.length_cons] at hlen; omega) F1 hVal.2 hInv1
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [res, compileGuardedExtDefs]
        rw [heq2, List.map_append, List.append_assoc]
      · dsimp only [res, compileGuardedExtDefs]
        exact ratLinesValid_append ls1 _ F hv1 hv2
      · dsimp only [res, compileGuardedExtDefs, List.length_cons]
        rw [ratLines_foldl_append, Nat.mul_succ, Nat.add_comm (11 * ds.length)]
        exact Nat.add_le_add hsz1 hsz2
      · intro c hc
        dsimp only [erAllExtClauses] at hc
        rw [dite_pos_eq hIdxM] at hc
        rcases List.mem_append.mp hc with hhead | htail
        · dsimp only [res, compileGuardedExtDefs]
          rw [heq2]
          refine List.mem_append_left _ (hmem1 (shiftClauseAfterGuard hmK c) ?_)
          have hxEq : shiftAfterGuard n m K hmK ⟨n + idx, hIdxM⟩ = ⟨n + 1 + idx, by omega⟩ := by
            dsimp only [shiftAfterGuard]
            rw [dite_neg_eq (by omega)]
            exact Fin.ext (by dsimp only; omega)
          dsimp only [tseitinAndClauses] at hhead ⊢
          rcases List.mem_cons.mp hhead with rfl | hr1
          · change [⟨shiftAfterGuard n m K hmK ⟨n + idx, hIdxM⟩, false⟩, l1] ∈ _
            rw [hxEq]; exact List.mem_cons_self
          · rcases List.mem_cons.mp hr1 with rfl | hr2
            · change [⟨shiftAfterGuard n m K hmK ⟨n + idx, hIdxM⟩, false⟩, l2] ∈ _
              rw [hxEq]; exact List.mem_cons_of_mem _ List.mem_cons_self
            · obtain rfl := List.mem_singleton.mp hr2
              change [⟨shiftAfterGuard n m K hmK ⟨n + idx, hIdxM⟩, true⟩, l1.neg, l2.neg] ∈ _
              rw [hxEq]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact hmem2 c htail

/-- Map a `DAGResStep` across an injective variable renaming `f : Fin M → Fin N`. -/
def mapDAGResStep {M N : Nat} (f : Fin M → Fin N) : DAGResStep M → DAGResStep N
  | .axiomClause c => .axiomClause (c.map fun l => ⟨f l.var, l.sign⟩)
  | .weaken idx c => .weaken idx (c.map fun l => ⟨f l.var, l.sign⟩)
  | .resolve v iL iR c => .resolve (f v) iL iR (c.map fun l => ⟨f l.var, l.sign⟩)

private theorem mapDAGResStep_clause {M N : Nat} (f : Fin M → Fin N) (s : DAGResStep M) :
    (mapDAGResStep f s).clause = s.clause.map (fun l => ⟨f l.var, l.sign⟩) := by
  cases s <;> rfl

private theorem mapDAGResProof_valid {M N : Nat} {f : Fin M → Fin N}
    (hf : ∀ u v, f u = f v → u = v) {F₁ : CNF M} {F₂ : CNF N}
    (hF : ∀ c ∈ F₁, c.map (fun l => ⟨f l.var, l.sign⟩) ∈ F₂) :
    ∀ (ss : List (DAGResStep M)) (prev : List (Clause M)),
      dagStepsValid F₁ prev ss = true →
      dagStepsValid F₂ (prev.map fun c => c.map fun l => ⟨f l.var, l.sign⟩)
        (ss.map (mapDAGResStep f)) = true
  | [], _, _ => rfl
  | s :: ss, prev, hv => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, dagStepsValid, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · cases s with
        | axiomClause c =>
            exact decide_eq_true (hF c (of_decide_eq_true hv.1))
        | weaken idx c =>
            dsimp only [DAGResStep.isValid, mapDAGResStep] at hv ⊢
            rw [List.getElem?_map]
            cases hget : prev[idx]? with
            | none => rw [hget] at hv; cases hv.1
            | some c0 =>
                rw [hget] at hv
                refine List.all_eq_true.mpr fun l' hl' => ?_
                obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
                have hlc : l ∈ c := of_decide_eq_true (List.all_eq_true.mp hv.1 l hl)
                exact decide_eq_true (List.mem_map.mpr ⟨l, hlc, rfl⟩)
        | resolve v iL iR c =>
            dsimp only [DAGResStep.isValid, mapDAGResStep] at hv ⊢
            rw [List.getElem?_map, List.getElem?_map]
            cases hL : prev[iL]? with
            | none => rw [hL] at hv; cases hv.1
            | some cL =>
                cases hR : prev[iR]? with
                | none => rw [hL, hR] at hv; cases hv.1
                | some cR =>
                    rw [hL, hR] at hv
                    dsimp only [Option.map]
                    simp only [Bool.and_eq_true, decide_eq_true_eq,
                      List.all_eq_true, Bool.or_eq_true] at hv ⊢
                    obtain ⟨⟨⟨hmL, hmR⟩, hsL⟩, hsR⟩ := hv.1
                    refine ⟨⟨⟨List.mem_map.mpr ⟨⟨v, true⟩, hmL, rfl⟩,
                              List.mem_map.mpr ⟨⟨v, false⟩, hmR, rfl⟩⟩, ?_⟩, ?_⟩
                    · intro l' hl'
                      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
                      rcases hsL l hl with rfl | hinc
                      · exact Or.inl rfl
                      · exact Or.inr (List.mem_map.mpr ⟨l, hinc, rfl⟩)
                    · intro l' hl'
                      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
                      rcases hsR l hl with rfl | hinc
                      · exact Or.inl rfl
                      · exact Or.inr (List.mem_map.mpr ⟨l, hinc, rfl⟩)
      · have hprev : prev.map (fun c => c.map fun l => ⟨f l.var, l.sign⟩) ++
            [(mapDAGResStep f s).clause] =
            (prev ++ [s.clause]).map (fun c => c.map fun l => ⟨f l.var, l.sign⟩) := by
          rw [List.map_append, List.map_singleton, mapDAGResStep_clause]
        rw [hprev]
        exact mapDAGResProof_valid hf hF ss (prev ++ [s.clause]) hv.2

/-- Map a `DAGResProof F₁` across an injective variable renaming `f` into `DAGResProof F₂`
preserving exact step count. -/
def mapDAGResProof {M N : Nat} {f : Fin M → Fin N} (hf : ∀ u v, f u = f v → u = v)
    {F₁ : CNF M} {F₂ : CNF N}
    (hF : ∀ c ∈ F₁, c.map (fun l => ⟨f l.var, l.sign⟩) ∈ F₂)
    (π : DAGResProof F₁) : DAGResProof F₂ where
  steps := π.steps.map (mapDAGResStep f)
  valid := mapDAGResProof_valid hf hF π.steps [] π.valid
  nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  last_nil := by
    rw [List.getLast_map, mapDAGResStep_clause, π.last_nil, List.map_nil]

/-- **Kiesl–Rebola-Pardo–Heule (2018) `ER → RAT` Without New Variables (`erToRAT_guardedExtPad`):**
for any `ERProof cnf` and any extension-slot budget `K ≥ π.extCount`, compiles `π` into a valid
`RATProof (guardedExtPadCNF cnf K)` of size `≤ 11 * π.size` adding zero new variables. -/
def erToRAT_guardedExtPad {n : Nat} {cnf : CNF n} (π : ERProof cnf)
    (K : Nat) (hK : π.extCount ≤ K) : RATProof (guardedExtPadCNF cnf K) :=
  let tseitinRes := compileGuardedExtDefs hK 0 π.extDefs
    (by rw [Nat.zero_add, π.extLen]) (guardedExtPadCNF cnf K)
  have htSpec := compileGuardedExtDefs_spec hK 0 π.extDefs
    (by rw [Nat.zero_add, π.extLen]) (guardedExtPadCNF cnf K)
    π.extValid (guardedTseitinInv_init cnf K)
  have hSubExt : ∀ c ∈ erExtendedCNF cnf π.extDefs,
      shiftClauseAfterGuard hK c ∈ tseitinRes.2 := by
    intro c hc
    rcases List.mem_append.mp hc with horig | hext
    · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp horig
      rw [shiftClauseAfterGuard_liftClause, htSpec.1]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨c0, hc0, rfl⟩))
    · exact htSpec.2.2.2 c hext
  let dagMapped : DAGResProof tseitinRes.2 :=
    mapDAGResProof (fun u v h => shiftAfterGuard_inj hK h) hSubExt π.resProof
  let rupTail : RUPProof tseitinRes.2 := dagResToRUP dagMapped
  let ratTail : RATProof tseitinRes.2 := rupProof_to_ratProof rupTail
  { lines := tseitinRes.1 ++ ratTail.lines
    valid := ratLinesValid_append tseitinRes.1 ratTail.lines _ htSpec.2.1
      (by rw [← htSpec.1]; exact ratTail.valid)
    nonempty := List.append_ne_nil_of_right_ne_nil _ ratTail.nonempty
    last_nil := by
      rw [List.getLast_append_of_ne_nil _ ratTail.nonempty]
      exact ratTail.last_nil }

/-- Linear size bound `(erToRAT_guardedExtPad π K hK).size ≤ 11 * π.size`. -/
theorem erToRAT_guardedExtPad_size {n : Nat} {cnf : CNF n} (π : ERProof cnf)
    (K : Nat) (hK : π.extCount ≤ K) :
    (erToRAT_guardedExtPad π K hK).size ≤ 11 * π.size := by
  dsimp only [erToRAT_guardedExtPad, RATProof.size]
  rw [ratLines_foldl_append]
  have htSpec := compileGuardedExtDefs_spec hK 0 π.extDefs
    (by rw [Nat.zero_add, π.extLen]) (guardedExtPadCNF cnf K)
    π.extValid (guardedTseitinInv_init cnf K)
  have h1 : (compileGuardedExtDefs hK 0 π.extDefs
      (by rw [Nat.zero_add, π.extLen]) (guardedExtPadCNF cnf K)).1.foldl
      (fun acc l => acc + l.size) 0 ≤ 11 * π.extCount := by
    exact Nat.le_trans htSpec.2.2.1 (Nat.le_of_eq (congrArg (11 * ·) π.extLen))
  have hSubExt : ∀ c ∈ erExtendedCNF cnf π.extDefs,
      shiftClauseAfterGuard hK c ∈ (compileGuardedExtDefs hK 0 π.extDefs
        (by rw [Nat.zero_add, π.extLen]) (guardedExtPadCNF cnf K)).2 := by
    intro c hc
    rcases List.mem_append.mp hc with horig | hext
    · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp horig
      rw [shiftClauseAfterGuard_liftClause, htSpec.1]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨c0, hc0, rfl⟩))
    · exact htSpec.2.2.2 c hext
  let dagMapped : DAGResProof _ :=
    mapDAGResProof (fun u v h => shiftAfterGuard_inj hK h) hSubExt π.resProof
  have h2 : (rupProof_to_ratProof (dagResToRUP dagMapped)).size ≤ 2 * π.resProof.size := by
    rw [rupProof_to_ratProof_size]
    have hd := dagResToRUP_size dagMapped
    have hlen : dagMapped.size = π.resProof.size := by
      dsimp only [dagMapped, mapDAGResProof, DAGResProof.size]
      exact List.length_map _
    rwa [hlen] at hd
  change _ + (rupProof_to_ratProof (dagResToRUP dagMapped)).size ≤ 11 * (π.extCount + π.resProof.size)
  rw [Nat.mul_add]
  omega

/-- **Kiesl–Rebola-Pardo–Heule (2018) `ER → PR` Without New Variables (`erToPR_guardedExtPad`):**
compiles any `ERProof cnf` into a valid `PRProof (guardedExtPadCNF cnf K)` (`K ≥ π.extCount`)
adding **zero** variables outside `guardedExtPadCNF cnf K` in quadratic size. -/
def erToPR_guardedExtPad {n : Nat} {cnf : CNF n} (π : ERProof cnf)
    (K : Nat) (hK : π.extCount ≤ K) : PRProof (guardedExtPadCNF cnf K) :=
  sprProof_to_prProof (ratProof_to_sprProof (erToRAT_guardedExtPad π K hK))

/-- Polynomial size bound for `erToPR_guardedExtPad`. -/
theorem erToPR_guardedExtPad_size {n : Nat} {cnf : CNF n} (π : ERProof cnf)
    (K : Nat) (hK : π.extCount ≤ K) :
    (erToPR_guardedExtPad π K hK).size ≤
      (cnf.length + 11 * π.size + 3) * (22 * π.size) := by
  dsimp only [erToPR_guardedExtPad]
  rw [sprProof_to_prProof_size]
  have h1 := ratProof_to_sprProof_size (erToRAT_guardedExtPad π K hK)
  have hratSz := erToRAT_guardedExtPad_size π K hK
  have hratLen := Nat.le_trans (ratLines_len_le_size _) hratSz
  have hpadLen : (guardedExtPadCNF cnf K).length = cnf.length + 2 := by
    dsimp only [guardedExtPadCNF, liftCNF]
    rw [List.length_append, List.length_map, List.length_cons, List.length_cons, List.length_nil]
  rw [hpadLen] at h1
  have hA : cnf.length + 2 + (erToRAT_guardedExtPad π K hK).lines.length + 1 ≤
      cnf.length + 11 * π.size + 3 := by omega
  have hB : (erToRAT_guardedExtPad π K hK).size +
      (erToRAT_guardedExtPad π K hK).lines.length ≤ 22 * π.size := by omega
  exact Nat.le_trans h1 (Nat.mul_le_mul hA hB)

/-- **Theorem 3b (Kiesl–Rebola-Pardo–Heule 2018 — `PR` Without New Variables `p`-Simulates `ER`,
`100%` `[propext, Quot.sound]`):**
for every `cnf : CNF n` and every Extended Resolution refutation `π : ERProof cnf` using
`k = π.extCount` extension variables, the equisatisfiable guarded CNF
`F' := guardedExtPadCNF cnf k` (`cnfSize F' = cnfSize cnf + k + 5`, with every variable occurring
syntactically in `F'` whenever every variable of `cnf` occurs in `cnf`) admits:
1. a `RATProof F'` of size `≤ 11 * π.size`;
2. a `PRProof F'` without new variables (`prProofUsesOnlyCNFVars = true` whenever every variable of
   `cnf` occurs in `cnf`) of size `≤ (cnf.length + 11 * π.size + 3) * (22 * π.size)`. -/
theorem pr_noNewVars_p_simulates_er {n : Nat} {cnf : CNF n} (π : ERProof cnf) :
    let F' := guardedExtPadCNF cnf π.extCount
    (cnf.Unsatisfiable ↔ F'.Unsatisfiable) ∧
    cnfSize F' = cnfSize cnf + π.extCount + 4 ∧
    (∃ π_rat : RATProof F', π_rat.size ≤ 11 * π.size) ∧
    (∃ π_pr : PRProof F',
      π_pr.size ≤ (cnf.length + 11 * π.size + 3) * (22 * π.size) ∧
      ((∀ u : Fin n, occursInCNF u cnf = true) → prProofUsesOnlyCNFVars π_pr = true)) := by
  refine ⟨guardedExtPadCNF_unsat_iff cnf π.extCount,
          cnfSize_guardedExtPadCNF cnf π.extCount,
          ⟨erToRAT_guardedExtPad π π.extCount (Nat.le_refl _),
           erToRAT_guardedExtPad_size π π.extCount (Nat.le_refl _)⟩,
          ⟨erToPR_guardedExtPad π π.extCount (Nat.le_refl _),
           erToPR_guardedExtPad_size π π.extCount (Nat.le_refl _),
           fun hOrig => ?_⟩⟩
  let π_pr := erToPR_guardedExtPad π π.extCount (Nat.le_refl _)
  refine List.all_eq_true.mpr fun l _ => ?_
  have hOccAll := occursInCNF_guardedExtPadCNF π.extCount hOrig
  cases l with
  | rup C _ => exact List.all_eq_true.mpr fun x _ => hOccAll x.var
  | pr C ω _ =>
      exact Bool.and_eq_true_iff.mpr
        ⟨List.all_eq_true.mpr fun x _ => hOccAll x.var,
         List.all_eq_true.mpr fun v _ => Bool.or_eq_true_iff.mpr (Or.inr (hOccAll v))⟩


/-! ## Section 3b: Effective `p`-Simulation of `ER` and `EF` by `RAT` and `PR` Without New Variables -/

/-- **Effective `p`-Simulation (`EffPSimulates`, Krajíček 1995 / Kiesl–Rebola-Pardo–Heule 2018):**
proof system `S1` effectively `p`-simulates `S2` if there exist polynomial constants `c, k` such
that every `S2`-refutation `π : S2.Proof cnf` translates `cnf` into an equisatisfiable formula
`cnf' : CNF m` of polynomial size `m + cnfSize cnf' ≤ c * Z^k` admitting an `S1`-refutation
`π' : S1.Proof cnf'` of size `S1.size π' ≤ c * Z^k` (`Z = S2.size π + cnfSize cnf + n + 2`). -/
def EffPSimulates (S1 S2 : CNFProofSystem) : Prop :=
  ∃ c k : Nat, ∀ {n : Nat} {cnf : CNF n} (π : S2.Proof cnf),
    ∃ (m : Nat) (cnf' : CNF m) (π' : S1.Proof cnf'),
      (cnf.Unsatisfiable ↔ cnf'.Unsatisfiable) ∧
      m + cnfSize cnf' ≤ c * (S2.size π + cnfSize cnf + n + 2) ^ k ∧
      S1.size π' ≤ c * (S2.size π + cnfSize cnf + n + 2) ^ k

/-- Every ordinary `p`-simulation (`PSimulates S1 S2`) is an effective `p`-simulation via the
identity formula translation. -/
theorem pSimulates_imp_effPSimulates {S1 S2 : CNFProofSystem}
    (h : PSimulates S1 S2) : EffPSimulates S1 S2 := by
  obtain ⟨c, k, hs⟩ := h
  refine ⟨c + 1, k + 1, fun {n cnf} π => ?_⟩
  obtain ⟨π', hsz⟩ := hs π
  let Z := S2.size π + cnfSize cnf + n + 2
  have hZ_pos : 1 ≤ Z := by dsimp only [Z]; omega
  have hZ_le_pow : Z ≤ Z ^ (k + 1) := by
    calc Z = Z ^ 1 := (Nat.pow_one Z).symm
      _ ≤ Z ^ (k + 1) := Nat.pow_le_pow_right hZ_pos (Nat.succ_pos k)
  have hZk_le : Z ^ k ≤ Z ^ (k + 1) :=
    Nat.pow_le_pow_right hZ_pos (Nat.le_succ k)
  refine ⟨n, cnf, π', Iff.rfl, ?_, ?_⟩
  · calc n + cnfSize cnf ≤ Z := by dsimp only [Z]; omega
      _ ≤ Z ^ (k + 1) := hZ_le_pow
      _ = 1 * Z ^ (k + 1) := (Nat.one_mul _).symm
      _ ≤ (c + 1) * Z ^ (k + 1) := Nat.mul_le_mul_right _ (Nat.succ_pos c)
  · calc S1.size π' ≤ c * Z ^ k := hsz
      _ ≤ (c + 1) * Z ^ (k + 1) := Nat.mul_le_mul (Nat.le_succ c) hZk_le

/-- Precomposing an effective `p`-simulation `EffPSimulates S1 S2` with an ordinary `p`-simulation
`PSimulates S2 S3` yields `EffPSimulates S1 S3`. -/
theorem effPSimulates_of_effPSimulates_of_pSimulates {S1 S2 S3 : CNFProofSystem}
    (h12 : EffPSimulates S1 S2) (h23 : PSimulates S2 S3) : EffPSimulates S1 S3 := by
  obtain ⟨c1, k1, he1⟩ := h12
  obtain ⟨c2, k2, hs2⟩ := h23
  refine ⟨(c1 + 1) * (c2 + 2) ^ k1, (k2 + 1) * k1, fun {n cnf} p3 => ?_⟩
  obtain ⟨p2, hsz2⟩ := hs2 p3
  obtain ⟨m, cnf', p1, heq, hform1, hprf1⟩ := he1 p2
  let Z := S3.size p3 + cnfSize cnf + n + 2
  have hZ_pos : 1 ≤ Z := by dsimp only [Z]; omega
  have hZ_le_pow : Z ≤ Z ^ (k2 + 1) := by
    calc Z = Z ^ 1 := (Nat.pow_one Z).symm
      _ ≤ Z ^ (k2 + 1) := Nat.pow_le_pow_right hZ_pos (Nat.succ_pos k2)
  have hZk2_le : Z ^ k2 ≤ Z ^ (k2 + 1) :=
    Nat.pow_le_pow_right hZ_pos (Nat.le_succ k2)
  have hMid : S2.size p2 + cnfSize cnf + n + 2 ≤ (c2 + 2) * Z ^ (k2 + 1) := by
    have h1 : S2.size p2 ≤ c2 * Z ^ (k2 + 1) :=
      Nat.le_trans hsz2 (Nat.mul_le_mul_left c2 hZk2_le)
    have h2 : cnfSize cnf + n + 2 ≤ Z := by dsimp only [Z]; omega
    have h3 : cnfSize cnf + n + 2 ≤ 2 * Z ^ (k2 + 1) := by
      calc cnfSize cnf + n + 2 ≤ Z := h2
        _ ≤ Z ^ (k2 + 1) := hZ_le_pow
        _ ≤ 2 * Z ^ (k2 + 1) := by omega
    rw [Nat.add_mul]
    omega
  have hPow : (S2.size p2 + cnfSize cnf + n + 2) ^ k1 ≤
      (c2 + 2) ^ k1 * Z ^ ((k2 + 1) * k1) := by
    calc (S2.size p2 + cnfSize cnf + n + 2) ^ k1
        ≤ ((c2 + 2) * Z ^ (k2 + 1)) ^ k1 := Nat.pow_le_pow_left hMid k1
      _ = (c2 + 2) ^ k1 * (Z ^ (k2 + 1)) ^ k1 := Nat.mul_pow (c2 + 2) _ k1
      _ = (c2 + 2) ^ k1 * Z ^ ((k2 + 1) * k1) := by rw [← Nat.pow_mul]
  refine ⟨m, cnf', p1, heq, ?_, ?_⟩
  · calc m + cnfSize cnf'
        ≤ c1 * (S2.size p2 + cnfSize cnf + n + 2) ^ k1 := hform1
      _ ≤ (c1 + 1) * ((c2 + 2) ^ k1 * Z ^ ((k2 + 1) * k1)) :=
          Nat.mul_le_mul (Nat.le_succ c1) hPow
      _ = (c1 + 1) * (c2 + 2) ^ k1 * Z ^ ((k2 + 1) * k1) :=
          (Nat.mul_assoc (c1 + 1) ((c2 + 2) ^ k1) _).symm
  · calc S1.size p1
        ≤ c1 * (S2.size p2 + cnfSize cnf + n + 2) ^ k1 := hprf1
      _ ≤ (c1 + 1) * ((c2 + 2) ^ k1 * Z ^ ((k2 + 1) * k1)) :=
          Nat.mul_le_mul (Nat.le_succ c1) hPow
      _ = (c1 + 1) * (c2 + 2) ^ k1 * Z ^ ((k2 + 1) * k1) :=
          (Nat.mul_assoc (c1 + 1) ((c2 + 2) ^ k1) _).symm

/-- **`RAT` Without New Variables Effectively `p`-Simulates `ER` (`rat_eff_p_simulates_er`):**
via `guardedExtPadCNF` and `erToRAT_guardedExtPad` with linear constant `11`. -/
theorem rat_eff_p_simulates_er : EffPSimulates ratSystem erSystem := by
  refine ⟨11, 1, fun {n cnf} (π : ERProof cnf) => ?_⟩
  refine ⟨n + (1 + π.extCount), guardedExtPadCNF cnf π.extCount,
    erToRAT_guardedExtPad π π.extCount (Nat.le_refl _),
    guardedExtPadCNF_unsat_iff cnf π.extCount, ?_, ?_⟩
  · rw [cnfSize_guardedExtPadCNF, Nat.pow_one]
    dsimp only [erSystem, ERProof.size]
    omega
  · rw [Nat.pow_one]
    have hsz := erToRAT_guardedExtPad_size π π.extCount (Nat.le_refl _)
    dsimp only [ratSystem, erSystem] at hsz ⊢
    omega

/-- **`PR` Without New Variables Effectively `p`-Simulates `ER` (`pr_eff_p_simulates_er`):**
via `guardedExtPadCNF` and `erToPR_guardedExtPad` in quadratic size (`≤ 264 * Z^2`). -/
theorem pr_eff_p_simulates_er : EffPSimulates prSystem erSystem := by
  refine ⟨264, 2, fun {n cnf} (π : ERProof cnf) => ?_⟩
  let Z := erSystem.size π + cnfSize cnf + n + 2
  have hZ_pos : 1 ≤ Z := by dsimp only [Z]; omega
  have hExtLe : π.extCount ≤ π.size := by dsimp only [ERProof.size]; omega
  have hClLe : cnf.length ≤ cnfSize cnf := cnf_length_le_cnfSize cnf
  refine ⟨n + (1 + π.extCount), guardedExtPadCNF cnf π.extCount,
    erToPR_guardedExtPad π π.extCount (Nat.le_refl _),
    guardedExtPadCNF_unsat_iff cnf π.extCount, ?_, ?_⟩
  · rw [cnfSize_guardedExtPadCNF, Nat.pow_two]
    have h1 : n + (1 + π.extCount) + (cnfSize cnf + π.extCount + 4) ≤ 4 * Z := by
      dsimp only [Z, erSystem]; omega
    have h2 : 4 * Z ≤ 264 * (Z * Z) := by
      calc 4 * Z = 4 * (Z * 1) := by rw [Nat.mul_one]
        _ ≤ 4 * (Z * Z) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left Z hZ_pos)
        _ ≤ 264 * (Z * Z) := Nat.mul_le_mul_right _ (by decide)
    exact Nat.le_trans h1 h2
  · rw [Nat.pow_two]
    have hsz := erToPR_guardedExtPad_size π π.extCount (Nat.le_refl _)
    have hA : cnf.length + 11 * π.size + 3 ≤ 12 * Z := by
      dsimp only [Z, erSystem]; omega
    have hB : 22 * π.size ≤ 22 * Z := by
      dsimp only [Z, erSystem]; omega
    calc prSystem.size (erToPR_guardedExtPad π π.extCount (Nat.le_refl _))
        ≤ (cnf.length + 11 * π.size + 3) * (22 * π.size) := hsz
      _ ≤ (12 * Z) * (22 * Z) := Nat.mul_le_mul hA hB
      _ = 264 * (Z * Z) := by
          calc (12 * Z) * (22 * Z)
              = 12 * (Z * (22 * Z)) := Nat.mul_assoc 12 Z (22 * Z)
            _ = 12 * (22 * (Z * Z)) := by rw [Nat.mul_left_comm Z 22 Z]
            _ = (12 * 22) * (Z * Z) := (Nat.mul_assoc 12 22 (Z * Z)).symm
            _ = 264 * (Z * Z) := rfl

/-- **`RAT` Without New Variables Effectively `p`-Simulates Extended Frege (`efSymbolSystem`).** -/
theorem rat_eff_p_simulates_ef : EffPSimulates ratSystem efSymbolSystem :=
  effPSimulates_of_effPSimulates_of_pSimulates rat_eff_p_simulates_er er_p_simulates_ef

/-- **`PR` Without New Variables Effectively `p`-Simulates Extended Frege (`efSymbolSystem`).** -/
theorem pr_eff_p_simulates_ef : EffPSimulates prSystem efSymbolSystem :=
  effPSimulates_of_effPSimulates_of_pSimulates pr_eff_p_simulates_er er_p_simulates_ef

/-! ## Section 4: Interference Proof Complexity Grand Synthesis -/

/-- Soundness of Propagation Redundancy wired directly to `OptimalProofSystems.unSatWord`. -/
theorem prProof_sound_unSatWord {n : Nat} {cnf : CNF n} (π : PRProof cnf) :
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula cnf.toFormula) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (prProof_sound π)

/-- Constructively compile any `PRProof cnf` into a `PEFDeriv` Extended Frege refutation via
`prToER` followed by `erProofToPEFDeriv`. -/
def prProofToPEFDeriv {n : Nat} {cnf : CNF n} (π : PRProof cnf) :
    PEFDeriv ((cnf.map clauseToFrege).map fregeFormulaToPForm) PForm.bot :=
  erProofToPEFDeriv (prToER π)

/-- Every `PRProof cnf` compiles constructively into an Extended Frege binary proof certificate
accepted by `ExtendedFregeTFNPWitnessing.efRefutationVerifier`. -/
theorem prProof_accepted_by_efRefutationVerifier {n : Nat} {cnf : CNF n} (π : PRProof cnf) :
    ∃ w : PNP.ParallelKtAndWeakProofBarrier.TTWord,
      efRefutationVerifier.accepts (SATCertificate.encodeFormula cnf.toFormula) w = true :=
  erProof_accepted_by_efRefutationVerifier (prToER π)

/-- **Interference Proof Complexity Grand Synthesis (`interference_proof_complexity_grand_synthesis`):**
unifies all five pillars of Extended Resolution and interference-based clausal proof systems
without extension variables:
1. Unconditional refutation soundness of `PR` without new variables (`CNF.Unsatisfiable` and
   `OptimalProofSystems.unSatWord`);
2. Constructive polynomial-simulation chain across the interference and Frege hierarchies:
   `DAGRes ≡_p RUP ≤_p RAT ≤_p SPR ≤_p PR ≤_p ER ≡_p EF`;
3. Explicit `(n + 1)^3`-line (`≤ 16 * (n + 1)^6`-size) `PRProof (phpCNF n)` without extension
   variables and unconditional exponential separation of `PR` without new variables over `TreeRes`;
4. Kiesl–Rebola-Pardo–Heule (2018) effective `p`-simulation of `ER` and `EF` by `RAT` and `PR`
   without new variables (`EffPSimulates` + explicit `guardedExtPadCNF` bounds);
5. Constructive compilation of every `PRProof cnf` into a physical binary certificate accepted by
   `ExtendedFregeTFNPWitnessing.efRefutationVerifier`. -/
theorem interference_proof_complexity_grand_synthesis :
    (∀ {n : Nat} {cnf : CNF n} (_ : PRProof cnf),
      cnf.Unsatisfiable ∧
      OptimalProofSystems.unSatWord (SATCertificate.encodeFormula cnf.toFormula) = true) ∧
    (PSimulates rupSystem dagResSystem ∧
      PSimulates dagResSystem rupSystem ∧
      PSimulates ratSystem rupSystem ∧
      PSimulates sprSystem ratSystem ∧
      PSimulates prSystem sprSystem ∧
      PSimulates erSystem prSystem ∧
      PSimulates efSymbolSystem erSystem ∧
      PSimulates erSystem efSymbolSystem) ∧
    ((PSimulates prSystem treeResSystem ∧ ¬ PSimulates treeResSystem prSystem) ∧
      ∀ n : Nat,
        (∃ π : PRProof (phpCNF n),
          prProofUsesOnlyCNFVars π = true ∧
          π.lines.length ≤ (n + 1) ^ 3 ∧
          π.size ≤ 16 * (n + 1) ^ 6) ∧
        (∀ t : TreeResProof (phpCNF n), 2 ^ n ≤ t.tree.size)) ∧
    (EffPSimulates ratSystem erSystem ∧
      EffPSimulates prSystem erSystem ∧
      EffPSimulates ratSystem efSymbolSystem ∧
      EffPSimulates prSystem efSymbolSystem ∧
      ∀ {n : Nat} {cnf : CNF n} (π : ERProof cnf),
        let F' := guardedExtPadCNF cnf π.extCount
        (cnf.Unsatisfiable ↔ F'.Unsatisfiable) ∧
        cnfSize F' = cnfSize cnf + π.extCount + 4 ∧
        (∃ π_rat : RATProof F', π_rat.size ≤ 11 * π.size) ∧
        (∃ π_pr : PRProof F',
          π_pr.size ≤ (cnf.length + 11 * π.size + 3) * (22 * π.size) ∧
          ((∀ u : Fin n, occursInCNF u cnf = true) → prProofUsesOnlyCNFVars π_pr = true))) ∧
    (∀ {n : Nat} {cnf : CNF n} (_ : PRProof cnf),
      ∃ w : PNP.ParallelKtAndWeakProofBarrier.TTWord,
        efRefutationVerifier.accepts (SATCertificate.encodeFormula cnf.toFormula) w = true) := by
  obtain ⟨hDagRup, hRupDag⟩ := dagRes_p_equiv_rup
  obtain ⟨hRupRat, hRatSpr, hSprPr⟩ := interference_hierarchy_p_simulations
  obtain ⟨hErEf, hEfEr⟩ := er_p_equiv_ef
  exact ⟨fun π => ⟨prProof_sound π, prProof_sound_unSatWord π⟩,
         ⟨hDagRup, hRupDag, hRupRat, hRatSpr, hSprPr, er_p_simulates_pr, hErEf, hEfEr⟩,
         pr_noNewVars_exponentially_separates_from_treeRes,
         ⟨rat_eff_p_simulates_er, pr_eff_p_simulates_er, rat_eff_p_simulates_ef,
          pr_eff_p_simulates_ef, fun π => pr_noNewVars_p_simulates_er π⟩,
         fun π => prProof_accepted_by_efRefutationVerifier π⟩

end PNP.ExtendedResAndPR
