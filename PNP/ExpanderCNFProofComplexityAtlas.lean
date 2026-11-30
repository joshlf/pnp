/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BSWWidthSizeAndExpanderRes
import PNP.AlekhnovichRazborovExpanderPC
import PNP.ExpanderSoSLowerBounds

/-!
# Grand Atlas of Boundary-Expander `k`-CNF Proof Complexity (`DAGRes`, `SA`, `SoS`, & `PCR_F`)

Unites the combinatorial, semidefinite, and algebraic proof complexity of boundary-expander
`k`-CNF formulas into a single theorem suite:

1. **Pillar I — Ben-Sasson–Wigderson (*JACM* 2001) Resolution Size–Width & Expander `DAGRes` LBs:**
   - General size–width tradeoff `bsw_general_width_size_tradeoff` for `TreeResProof`
     (`2 ^ (w - w(F)) ≤ S`) and `DAGResProof` (`2 ^ ((w - w(F)) ^ 2 / (8 * N)) ≤ S`),
   - Unconditional `Ω(n)` width and `2^{Ω(n)}` `DAGRes` size lower bounds on `expanderMod2CNF`,
     `expanderMod3CNF`, and `universalExpanderKCNF`.

2. **Pillar II — Impagliazzo–Pudlák–Sgall (*CC* 1999) Algebraic Size–Degree & `BGIP` / `AR01` LBs:**
   - General `PCR_F` size–degree transfer `pcr_degree_to_monomial_size_lb`
     (`2 ^ ((d - (cnfMaxLen + 1)) ^ 2 / (8 * N)) ≤ π.size`),
   - Characteristic-sensitive `Ω(n)` degree and `2^{Ω(n)}` `PCR_F` monomial-size lower bounds
     (`(2 : F) ≠ 0` on `expanderMod2CNF n`, `(3 : F) ≠ 0` on `expanderMod3CNF n`) paired with
     polynomial-size `AlgNS`, `PC`, and `PCR` upper bounds over `ZMod 2` and `ZMod 3`.

3. **Pillar III — Prime-Characteristic Algebraic Incomparability (`pcr_prime_field_incomparability`):**
   - `PCR_{𝔽₂} ⋈_p PCR_{𝔽₃}`, `PC_{𝔽₂} ⋈_p PC_{𝔽₃}`, and `AlgNS_{𝔽₂} ⋈_p AlgNS_{𝔽₃}`.

4. **Pillar IV — Universal Constant-Width `O(n)`-Size `17`-CNF Simultaneous `2^{Ω(n)}` Hardness:**
   - Pushes the Grigoriev–Schoenebeck `SoSPseudoExpectation` forward from `expanderMod2CNF n` to
     `universalExpanderKCNF n` (`universalExpander_sos_pseudoExpectation`), establishing `Ω(n)`
     degree and `2^{Ω(n)}` proof-size lower bounds for both `SoSProof` and `SAProof` on
     `universalExpanderKCNF n`,
   - Crowns `expander_cnf_proof_complexity_grand_atlas`: a single explicit constant-width (`≤ 17`),
     linear-size (`O(n)` clauses on `3 * n + 1` variables) unsatisfiable CNF family
     `universalExpanderKCNF n` simultaneously requiring `Ω(n)` width/degree and `2^{Ω(n)}` proof
     size in `DAGRes`, `SA`, `SoS`, and `PCR_F` / `PC_F` / `AlgNS_F` over **every** `[Field F]`.

## Prior Art & Attribution

- Vašek Chvátal and Endre Szemerédi (1988), *Many hard examples for resolution*, J. ACM
  35(4):759–766.
- Eli Ben-Sasson and Avi Wigderson (2001), *Short proofs are narrow — resolution made simple*,
  J. ACM 48(2):149–169 (*STOC* 1999).
- Russell Impagliazzo, Pavel Pudlák, and Jiří Sgall (1999), *Lower bounds for using the polynomial
  calculus to prove the pigeonhole principle*, Comput. Complex. 8(2):127–144.
- Sam Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001), *Linear gaps between
  degrees for the polynomial calculus modulo distinct primes*, J. Comput. Syst. Sci. 62(2):267–289.
- Michael Alekhnovich and Alexander A. Razborov (2001), *Lower bounds for polynomial calculus:
  non-binomial case*, *FOCS* 2001, 190–199.
- Dima Grigoriev (2001), *Linear lower bound on degrees of Positivstellensatz calculus proofs for
  the parity*, Theor. Comput. Sci. 259(1–2):613–622; Grant Schoenebeck (2008), *FOCS* 2008;
  Albert Atserias and Tuomas Hakoniemi (2021), SIAM J. Comput. 50(2):708–739.
- Constructively complements `cslib-community/cslib-frontier`
  (`Logics/Propositional/Resolution/SpaceWidth.lean`,
  `Logics/Propositional/Resolution/TseitinExpander.lean`, and
  `Logics/Propositional/Algebraic/PolynomialCalculus/Resolution.lean`) by uniting Resolution,
  Sherali–Adams, Sum-of-Squares, and arbitrary-field `PCR_F` / `PC_F` / `AlgNS_F` lower bounds on
  explicit `(r, c)`-boundary-expander `k`-CNF families.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ExpanderCNFProofComplexityAtlas

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize)
open PNP.AC02FregeWRPBarrier (f2LinearSystemCNF)
open PNP.ABSRWGenerator (explicitExpanderMat)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_congr)
open PNP.SheraliAdamsCore hiding litPoly clausePoly
open PNP.SumOfSquaresCoreAndDuality
open PNP.AtseriasHakoniemiSizeDegree
open PNP.ExpanderSoSLowerBounds
open PNP.AlgebraicProofCore (PCProof PCRProof AlgNSRefutation pcrCNFSystem pcCNFSystem
  algNSCNFSystem)
open PNP.BoundaryExpanderKCNFCore
open PNP.BSWWidthSizeAndExpanderRes
open PNP.PCRMultilinearizationCore (cnfMaxLen)
open PNP.AlekhnovichRazborovExpanderPC

/-! ## Section 1: Pushing `SoS` & `SA` Pseudo-Expectations to `universalExpanderKCNF n` -/

private theorem isMonoSorted_cons_iff_atlas {N : Nat} {u : Fin N} {vs : List (Fin N)} :
    IsMonoSorted (u :: vs) = true ↔ IsMonoSorted vs = true ∧ (∀ v ∈ vs, u.val < v.val) := by
  induction vs generalizing u with
  | nil => exact ⟨fun _ => ⟨rfl, fun _ h => nomatch h⟩, fun _ => rfl⟩
  | cons v rest ih =>
      dsimp only [IsMonoSorted]
      rw [Bool.and_eq_true, decide_eq_true_eq, ih (u := v)]
      constructor
      · rintro ⟨huv, hrest, hall⟩
        refine ⟨⟨hrest, hall⟩, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact huv
        · exact Nat.lt_trans huv (hall w hmem)
      · rintro ⟨⟨hrest, hall'⟩, hall⟩
        exact ⟨hall v List.mem_cons_self, hrest, hall'⟩

/-- Project a sorted variable list over `Fin (3 * n + 1)` under the partial assignment
`z := true`, `x := x`, `y := false`: drops `univSelVar n`, shifts `univMod2Var j ↦ j`, and
annihilates any monomial containing a `Mod_3` variable (`1 + n ≤ w.val`). -/
def projUnivVarList (n : Nat) : List (Fin (3 * n + 1)) → Option (List (Fin n))
  | [] => some []
  | w :: ws =>
      if _hw0 : w.val = 0 then projUnivVarList n ws
      else if hw1 : w.val < 1 + n then
        (projUnivVarList n ws).map (fun js => ⟨w.val - 1, by omega⟩ :: js)
      else none

private theorem projUnivVarList_mem_imp {n : Nat} :
    ∀ (vs : List (Fin (3 * n + 1))) (js : List (Fin n)),
      projUnivVarList n vs = some js →
      ∀ j ∈ js, ∃ w ∈ vs, w.val ≠ 0 ∧ w.val < 1 + n ∧ j.val + 1 = w.val
  | [], js, h, j, hj => by
      simp [projUnivVarList] at h
      subst h; cases hj
  | w :: ws, js, h, j, hj => by
      dsimp only [projUnivVarList] at h
      by_cases hw0 : w.val = 0
      · simp only [hw0, ↓reduceDIte] at h
        obtain ⟨w', hw', hne, hlt, heq⟩ := projUnivVarList_mem_imp ws js h j hj
        exact ⟨w', List.mem_cons_of_mem w hw', hne, hlt, heq⟩
      · simp only [hw0, ↓reduceDIte] at h
        by_cases hw1 : w.val < 1 + n
        · simp only [hw1, ↓reduceDIte, Option.map_eq_some_iff] at h
          obtain ⟨js', hrec, rfl⟩ := h
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact ⟨w, List.mem_cons_self, hw0, hw1, by dsimp; omega⟩
          · obtain ⟨w', hw', hne, hlt, heq⟩ := projUnivVarList_mem_imp ws js' hrec j hj'
            exact ⟨w', List.mem_cons_of_mem w hw', hne, hlt, heq⟩
        · simp only [hw1, ↓reduceDIte] at h
          cases h

private theorem projUnivVarList_sorted {n : Nat} :
    ∀ {vs : List (Fin (3 * n + 1))} {js : List (Fin n)},
      IsMonoSorted vs = true → projUnivVarList n vs = some js →
      IsMonoSorted js = true ∧ js.length ≤ vs.length
  | [], js, _, h => by
      simp [projUnivVarList] at h
      subst h; exact ⟨rfl, Nat.le_refl 0⟩
  | w :: ws, js, hs, h => by
      obtain ⟨hws_s, hw_lt⟩ := isMonoSorted_cons_iff_atlas.mp hs
      dsimp only [projUnivVarList] at h
      by_cases hw0 : w.val = 0
      · simp only [hw0, ↓reduceDIte] at h
        obtain ⟨hs', hlen'⟩ := projUnivVarList_sorted hws_s h
        exact ⟨hs', Nat.le_trans hlen' (Nat.le_succ _)⟩
      · simp only [hw0, ↓reduceDIte] at h
        by_cases hw1 : w.val < 1 + n
        · simp only [hw1, ↓reduceDIte, Option.map_eq_some_iff] at h
          obtain ⟨js', hrec, rfl⟩ := h
          obtain ⟨hs', hlen'⟩ := projUnivVarList_sorted hws_s hrec
          refine ⟨isMonoSorted_cons_iff_atlas.mpr ⟨hs', fun j' hj' => ?_⟩,
            Nat.succ_le_succ hlen'⟩
          obtain ⟨w', hw', _, _, heq⟩ := projUnivVarList_mem_imp ws js' hrec j' hj'
          have hlt := hw_lt w' hw'
          dsimp
          omega
        · simp only [hw1, ↓reduceDIte] at h
          cases h

/-- Project a multilinear `Monomial (3 * n + 1)` onto `Option (Monomial n)` along `(z := true,
x := x, y := false)`. -/
def projUnivMono {n : Nat} (m : Monomial (3 * n + 1)) : Option (Monomial n) :=
  match h : projUnivVarList n m.vars with
  | none => none
  | some js => some ⟨js, (projUnivVarList_sorted m.sorted h).1⟩

private theorem projUnivMono_deg_le {n : Nat} {m : Monomial (3 * n + 1)} {m' : Monomial n}
    (h : projUnivMono m = some m') : m'.deg ≤ m.deg := by
  dsimp only [projUnivMono] at h
  split at h
  · cases h
  · rename_i js hrec
    injection h with hm'
    subst hm'
    exact (projUnivVarList_sorted m.sorted hrec).2

/-- Lift an `Assignment n` to `Assignment (3 * n + 1)` via `z := true`, `x := a`, `y := false`. -/
def liftMod2Assign {n : Nat} (a : Assignment n) : Assignment (3 * n + 1) :=
  packUnivAssign true a (fun _ => false)

private theorem projUnivVarList_eval {n : Nat} :
    ∀ (vs : List (Fin (3 * n + 1))) (a : Assignment n),
      (match projUnivVarList n vs with
        | none => (0 : ℚ)
        | some js => if js.all (fun j => a j) then 1 else 0) =
      if vs.all (fun w => liftMod2Assign a w) then 1 else 0
  | [], _ => by simp [projUnivVarList]
  | w :: ws, a => by
      have ih := projUnivVarList_eval ws a
      dsimp only [projUnivVarList]
      by_cases hw0 : w.val = 0
      · have hw_eq : w = univSelVar n := Fin.ext hw0
        have hev : liftMod2Assign a w = true := by rw [hw_eq]; rfl
        simp only [hw0, ↓reduceDIte, List.all_cons, hev, Bool.true_and]
        exact ih
      · simp only [hw0, ↓reduceDIte]
        by_cases hw1 : w.val < 1 + n
        · let j : Fin n := ⟨w.val - 1, by omega⟩
          have hw_eq : w = univMod2Var j := Fin.ext (by dsimp [univMod2Var, j]; omega)
          have hev : liftMod2Assign a w = a j := by
            rw [hw_eq]
            exact packUnivAssign_mod2 true a (fun _ => false) j
          simp only [hw1, ↓reduceDIte, List.all_cons, hev]
          cases hrec : projUnivVarList n ws with
          | none =>
              rw [hrec] at ih
              dsimp only [Option.map] at ih ⊢
              cases hws : ws.all (fun u => liftMod2Assign a u)
              · simp
              · simp [hws] at ih
          | some js =>
              rw [hrec] at ih
              dsimp only [Option.map] at ih ⊢
              have hbool_eq : js.all (fun u => a u) = ws.all (fun u => liftMod2Assign a u) := by
                cases h1 : js.all (fun u => a u) <;>
                  cases h2 : ws.all (fun u => liftMod2Assign a u)
                · rfl
                · simp [h1, h2] at ih
                · simp [h1, h2] at ih
                · rfl
              simp only [List.all_cons, hbool_eq]
              rfl
        · let k : Fin (2 * n) := ⟨w.val - (1 + n), by omega⟩
          have hw_eq : w = univMod3Var k := Fin.ext (by dsimp [univMod3Var, k]; omega)
          have hev : liftMod2Assign a w = false := by
            rw [hw_eq]
            exact packUnivAssign_mod3 true a (fun _ => false) k
          simp only [hw1, ↓reduceDIte, List.all_cons, hev, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte]

/-- Push a moment table `μ : Monomial n → ℚ` forward to `Monomial (3 * n + 1) → ℚ` along
`projUnivMono`. -/
def univLiftMono {n : Nat} (μ : Monomial n → ℚ) (m : Monomial (3 * n + 1)) : ℚ :=
  match projUnivMono m with
  | none => 0
  | some m' => μ m'

/-- Project a rational multilinear polynomial `p : QMLPoly (3 * n + 1)` onto `QMLPoly n` along
`projUnivMono`. -/
def projUnivQMLPoly {n : Nat} (p : QMLPoly (3 * n + 1)) : QMLPoly n :=
  ⟨p.terms.filterMap fun mc => (projUnivMono mc.1).map (fun m' => (m', mc.2))⟩

private theorem evalLinearQ_univLiftMono {n : Nat} (μ : Monomial n → ℚ)
    (p : QMLPoly (3 * n + 1)) :
    evalLinearQ (univLiftMono μ) p = evalLinearQ μ (projUnivQMLPoly p) := by
  suffices hgen : ∀ ts : List (Monomial (3 * n + 1) × ℚ),
      ratSum ts (fun mc => mc.2 * univLiftMono μ mc.1) =
        ratSum (ts.filterMap fun mc => (projUnivMono mc.1).map (fun m' => (m', mc.2)))
          (fun mc => mc.2 * μ mc.1) from hgen p.terms
  intro ts
  induction ts with
  | nil => rfl
  | cons mc rest ih =>
      rcases mc with ⟨m, c⟩
      rw [ratSum_cons, List.filterMap_cons, ih]
      cases hp : projUnivMono m with
      | none => simp [univLiftMono, hp]
      | some m' => simp [univLiftMono, hp]

private theorem projUnivMono_eq_iff {n : Nat} (m : Monomial (3 * n + 1)) :
    (projUnivMono m = none → projUnivVarList n m.vars = none) ∧
    (∀ m' : Monomial n, projUnivMono m = some m' → projUnivVarList n m.vars = some m'.vars) := by
  constructor
  · intro h; dsimp only [projUnivMono] at h; split at h
    · assumption
    · cases h
  · intro m' h; dsimp only [projUnivMono] at h; split at h
    · cases h
    · rename_i js hrec; injection h with hm'; subst hm'; exact hrec

private theorem monoEvalQ_liftMod2Assign {n : Nat} (m : Monomial (3 * n + 1)) (a : Assignment n) :
    monoEvalQ m (liftMod2Assign a) = univLiftMono (fun m' => monoEvalQ m' a) m := by
  dsimp only [monoEvalQ, Monomial.eval, univLiftMono]
  have hev := projUnivVarList_eval m.vars a
  cases hp : projUnivMono m with
  | none =>
      rw [(projUnivMono_eq_iff m).1 hp] at hev
      exact hev.symm
  | some m' =>
      rw [(projUnivMono_eq_iff m).2 m' hp] at hev
      exact hev.symm

private theorem evalQ_projUnivQMLPoly {n : Nat} (p : QMLPoly (3 * n + 1)) (a : Assignment n) :
    (projUnivQMLPoly p).evalQ a = p.evalQ (liftMod2Assign a) := by
  rw [QMLPoly.evalQ_eq_evalLinearQ, ← evalLinearQ_univLiftMono, QMLPoly.evalQ_eq_evalLinearQ]
  dsimp only [evalLinearQ]
  refine ratSum_congr fun mc _ => ?_
  rw [monoEvalQ_liftMod2Assign]

private theorem projUnivQMLPoly_mul_equiv {n : Nat} (p q : QMLPoly (3 * n + 1)) :
    (projUnivQMLPoly (p.mul q)).Equiv ((projUnivQMLPoly p).mul (projUnivQMLPoly q)) := by
  apply qmlPoly_equiv_of_evalQ_eq
  intro a
  simp only [QMLPoly.evalQ_mul, evalQ_projUnivQMLPoly]

private theorem maxDeg_projUnivQMLPoly_le {n : Nat} (p : QMLPoly (3 * n + 1)) :
    (projUnivQMLPoly p).maxDeg ≤ p.maxDeg := by
  rw [QMLPoly.maxDeg_le_iff]
  intro mc' hmem' hnz'
  dsimp only [projUnivQMLPoly] at hmem'
  obtain ⟨⟨m, c⟩, hmem, hopt⟩ := List.mem_filterMap.mp hmem'
  rw [Option.map_eq_some_iff] at hopt
  obtain ⟨m', hm', heq⟩ := hopt
  cases heq
  exact Nat.le_trans (projUnivMono_deg_le hm') (QMLPoly.deg_le_maxDeg_of_mem hmem hnz')

private theorem projUnivQMLPoly_ofClause_guardMod2_equiv {n : Nat} (c : Clause n) :
    (projUnivQMLPoly (QMLPoly.ofClause (guardMod2Clause c))).Equiv (QMLPoly.ofClause c) := by
  apply qmlPoly_equiv_of_evalQ_eq
  intro a
  rw [evalQ_projUnivQMLPoly]
  dsimp only [QMLPoly.ofClause]
  rw [QMLPoly.evalQ_ofMLPoly, QMLPoly.evalQ_ofMLPoly]
  congr 1
  rw [PNP.SheraliAdamsCore.clausePoly_eval_eq, PNP.SheraliAdamsCore.clausePoly_eval_eq]
  dsimp only [guardMod2Clause]
  rw [intSum_cons]
  have hsel_f : (⟨univSelVar n, false⟩ : Lit (3 * n + 1)).eval (liftMod2Assign a) = false := by
    simp [Lit.eval, liftMod2Assign]
  rw [hsel_f]
  simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]
  have hmap_sum : ∀ xs : Clause n,
      intSum (xs.map fun l : Lit n => (⟨univMod2Var l.var, l.sign⟩ : Lit (3 * n + 1)))
        (fun x => if x.eval (liftMod2Assign a) then (1 : Int) else 0) =
      intSum xs (fun l => if l.eval a then (1 : Int) else 0) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons l ls ih =>
        rw [List.map_cons, intSum_cons, intSum_cons, ih]
        have hl : (⟨univMod2Var l.var, l.sign⟩ : Lit (3 * n + 1)).eval (liftMod2Assign a) =
            l.eval a := by
          simp [Lit.eval, liftMod2Assign]
        rw [hl]
  rw [hmap_sum c]

private theorem projUnivQMLPoly_ofClause_guardMod3_const {n : Nat} (d : Clause (2 * n)) :
    ∃ c₀ : ℚ, 0 ≤ c₀ ∧
      (projUnivQMLPoly (QMLPoly.ofClause (guardMod3Clause d))).Equiv (QMLPoly.const n c₀) := by
  let a₀ : Assignment n := fun _ => false
  let c₀ : ℚ := (QMLPoly.ofClause (guardMod3Clause d)).evalQ (liftMod2Assign a₀)
  have hc₀_nn : 0 ≤ c₀ := by
    refine (QMLPoly.evalQ_ofClause_nonneg (guardMod3Clause d) (liftMod2Assign a₀)).mpr ?_
    rw [guardMod3Clause_eval]
    simp [liftMod2Assign]
  refine ⟨c₀, hc₀_nn, ?_⟩
  apply qmlPoly_equiv_of_evalQ_eq
  intro a
  rw [evalQ_projUnivQMLPoly, QMLPoly.evalQ_const]
  dsimp only [c₀, QMLPoly.ofClause]
  rw [QMLPoly.evalQ_ofMLPoly, QMLPoly.evalQ_ofMLPoly]
  congr 1
  rw [PNP.SheraliAdamsCore.clausePoly_eval_eq, PNP.SheraliAdamsCore.clausePoly_eval_eq]
  dsimp only [guardMod3Clause]
  rw [intSum_cons, intSum_cons]
  have hs1 : (⟨univSelVar n, true⟩ : Lit (3 * n + 1)).eval (liftMod2Assign a) = true := by
    simp [Lit.eval, liftMod2Assign]
  have hs0 : (⟨univSelVar n, true⟩ : Lit (3 * n + 1)).eval (liftMod2Assign a₀) = true := by
    simp [Lit.eval, liftMod2Assign]
  rw [hs1, hs0]
  have hmap_eq : intSum (d.map fun l : Lit (2 * n) =>
        (⟨univMod3Var l.var, l.sign⟩ : Lit (3 * n + 1)))
        (fun x => if x.eval (liftMod2Assign a) then (1 : Int) else 0) =
      intSum (d.map fun l : Lit (2 * n) =>
        (⟨univMod3Var l.var, l.sign⟩ : Lit (3 * n + 1)))
        (fun x => if x.eval (liftMod2Assign a₀) then (1 : Int) else 0) := by
    refine intSum_congr fun x hx => ?_
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
    have hev_a : (⟨univMod3Var l.var, l.sign⟩ : Lit (3 * n + 1)).eval (liftMod2Assign a) =
        !l.sign := by
      simp [Lit.eval, liftMod2Assign]
    have hev_0 : (⟨univMod3Var l.var, l.sign⟩ : Lit (3 * n + 1)).eval (liftMod2Assign a₀) =
        !l.sign := by
      simp [Lit.eval, liftMod2Assign]
    rw [hev_a, hev_0]
  rw [hmap_eq]

/-- **Universal Boundary-Expander `SoSPseudoExpectation` (`universalExpander_sos_pseudoExpectation`):**
for every `12080 ≤ n`, pushing `explicitExpander_sos_pseudoExpectation n hn (expanderMod2RHS n)`
forward along `(z := true, x := x, y := false)` produces a valid degree-`(2 * ((n / 604 - 1) / 2) - 16)`
`SoSPseudoExpectation` for `universalExpanderKCNF n`. -/
noncomputable def universalExpander_sos_pseudoExpectation (n : Nat) (hn : 12080 ≤ n) :
    SoSPseudoExpectation (2 * ((n / 604 - 1) / 2) - 16) (universalExpanderKCNF n) :=
  let D := 2 * ((n / 604 - 1) / 2) - 16
  let E₂ := explicitExpander_sos_pseudoExpectation n hn (expanderMod2RHS n)
  { mono := univLiftMono E₂.mono
    norm_one := by
      rw [evalLinearQ_one]
      have h1 : projUnivMono (Monomial.one (3 * n + 1)) = some (Monomial.one n) := rfl
      dsimp only [univLiftMono]
      rw [h1]
      exact E₂.mono_one
    sq_nonneg := fun q hq => by
      rw [evalLinearQ_univLiftMono,
        evalLinearQ_eq_of_equiv E₂.mono (projUnivQMLPoly_mul_equiv q q)]
      have hdeg : 2 * (projUnivQMLPoly q).maxDeg ≤ D := by
        have hm := maxDeg_projUnivQMLPoly_le q
        omega
      exact E₂.sq_nonneg (projUnivQMLPoly q) hdeg
    axiom_nonneg := fun C hC r hr => by
      rw [evalLinearQ_univLiftMono]
      have hmul1 := projUnivQMLPoly_mul_equiv (r.mul r) (QMLPoly.ofClause C)
      have hmul2 := QMLPoly.equiv_mul (projUnivQMLPoly_mul_equiv r r)
        (QMLPoly.Equiv.refl (projUnivQMLPoly (QMLPoly.ofClause C)))
      rw [evalLinearQ_eq_of_equiv E₂.mono (hmul1.trans hmul2)]
      have hrm : (projUnivQMLPoly r).maxDeg ≤ r.maxDeg := maxDeg_projUnivQMLPoly_le r
      dsimp only [universalExpanderKCNF] at hC
      rcases List.mem_append.mp hC with hm2 | hm3
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm2
        have hn0 : n ≠ 0 := by omega
        have hc_f2 : c ∈ f2LinearSystemCNF (explicitExpanderMat n) (expanderMod2RHS n) := by
          simpa [expanderMod2CNF, hn0] using hc
        have hcl_eq := projUnivQMLPoly_ofClause_guardMod2_equiv c
        rw [evalLinearQ_eq_of_equiv E₂.mono
          (QMLPoly.equiv_mul (QMLPoly.Equiv.refl _) hcl_eq)]
        have hax_g : clauseAxDeg (guardMod2Clause c) = 1 := rfl
        have hax_c : clauseAxDeg c ≤ 1 := by
          dsimp only [clauseAxDeg]; split_ifs <;> decide
        exact E₂.axiom_nonneg c hc_f2 (projUnivQMLPoly r) (by omega)
      · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hm3
        obtain ⟨c₀, hc₀_nn, hcl_c0⟩ := projUnivQMLPoly_ofClause_guardMod3_const d
        have hscale_eq :
            (((projUnivQMLPoly r).mul (projUnivQMLPoly r)).mul (QMLPoly.const n c₀)).Equiv
              (((projUnivQMLPoly r).mul (projUnivQMLPoly r)).scale c₀) := by
          apply qmlPoly_equiv_of_evalQ_eq
          intro a
          simp only [QMLPoly.evalQ_mul, QMLPoly.evalQ_const, QMLPoly.evalQ_scale]
          ring
        rw [evalLinearQ_eq_of_equiv E₂.mono
          ((QMLPoly.equiv_mul (QMLPoly.Equiv.refl _) hcl_c0).trans hscale_eq),
          evalLinearQ_scale]
        have hax_g : clauseAxDeg (guardMod3Clause d) = 1 := rfl
        exact mul_nonneg hc₀_nn (E₂.sq_nonneg (projUnivQMLPoly r) (by omega)) }

/-- **Linear `SoS` & `SA` Degree Lower Bounds on `universalExpanderKCNF n`
(`universalExpanderKCNF_sos_sa_degree_lb`):**
for every `12080 ≤ n`:
1. Every `π : SoSProof (universalExpanderKCNF n)` has `n / 604 - 18 < π.degree`.
2. Every `π : SAProof (universalExpanderKCNF n)` has `(n / 604 - 1) / 2 - 8 < π.degree`. -/
theorem universalExpanderKCNF_sos_sa_degree_lb {n : Nat} (hn : 12080 ≤ n) :
    (∀ π : SoSProof (universalExpanderKCNF n), n / 604 - 18 < π.degree) ∧
    (∀ π : SAProof (universalExpanderKCNF n), (n / 604 - 1) / 2 - 8 < π.degree) := by
  let D := 2 * ((n / 604 - 1) / 2) - 16
  let E_sos := universalExpander_sos_pseudoExpectation n hn
  refine ⟨fun π => ?_, fun π => ?_⟩
  · by_contra hle
    have hd_le : π.degree ≤ D := by dsimp only [D]; omega
    exact sos_sound_via_pseudoExpectation E_sos π hd_le
  · let d := D / 2
    have hd2 : 2 * d ≤ D := by dsimp only [d]; omega
    let E_sa := sosPseudo_to_saPseudo E_sos hd2
    by_contra hle
    have hd_le : π.degree ≤ d := by dsimp only [d, D]; omega
    exact sa_pseudoExpectation_blocks_sa_refutation E_sa π hd_le

/-- **`2^{Ω(n)}` Sum-of-Squares & Sherali–Adams Lower Bounds on `universalExpanderKCNF n`
(`universalExpanderKCNF_sos_sa_exp_lb`):**
for every `50000000 ≤ n`:
1. Every `π : SoSProof (universalExpanderKCNF n)` satisfies `n / 604 - 18 < π.degree`,
   `2 ^ (n / 50000000) ≤ π.monomialSize`, and `2 ^ (n / 50000000) ≤ π.size`.
2. Every `π : SAProof (universalExpanderKCNF n)` satisfies `(n / 604 - 1) / 2 - 8 < π.degree`,
   `2 ^ (n / 50000000) ≤ π.termCount`, and `2 ^ (n / 50000000) ≤ π.size`. -/
theorem universalExpanderKCNF_sos_sa_exp_lb {n : Nat} (hn : 50000000 ≤ n) :
    (∀ π : SoSProof (universalExpanderKCNF n),
      n / 604 - 18 < π.degree ∧
      2 ^ (n / 50000000) ≤ π.monomialSize ∧
      2 ^ (n / 50000000) ≤ π.size) ∧
    (∀ π : SAProof (universalExpanderKCNF n),
      (n / 604 - 1) / 2 - 8 < π.degree ∧
      2 ^ (n / 50000000) ≤ π.termCount ∧
      2 ^ (n / 50000000) ≤ π.size) := by
  obtain ⟨hdeg_sos, hdeg_sa⟩ := universalExpanderKCNF_sos_sa_degree_lb (n := n) (by omega)
  let D := 2 * ((n / 604 - 1) / 2) - 16
  let E_sos := universalExpander_sos_pseudoExpectation n (by omega)
  let q := n / 2500
  have hq_lb : 20000 ≤ q := by dsimp only [q]; omega
  have hn_7q : 7 * n ≤ 20000 * q := by
    have hdm := Nat.div_add_mod n 2500
    have hmod := Nat.mod_lt n (by decide : 0 < 2500)
    dsimp only [q] at hdm ⊢
    omega
  have hdiv_eq : n / 50000000 = q / 20000 := by
    dsimp only [q]
    rw [Nat.div_div_eq_div_mul]
  have hbase_div : n / 50000000 ≤ (q * q) / (7 * n) := by
    have hmul : (n / 50000000) * (7 * n) ≤ q * q := by
      calc (n / 50000000) * (7 * n)
          ≤ (q / 20000) * (20000 * q) := by
            rw [hdiv_eq]; exact Nat.mul_le_mul_left _ hn_7q
        _ = ((q / 20000) * 20000) * q := by ring
        _ ≤ q * q := Nat.mul_le_mul_right q (Nat.div_mul_le_self q 20000)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  refine ⟨fun π => ?_, fun π => ?_⟩
  · have hquad := sos_degree_to_monomial_size_lb_quad (n := 3 * n + 1) (D := D)
      (by omega) (by dsimp only [D]; omega) E_sos π
    have hpow_le : n / 50000000 ≤ ((D - 2) / 4) ^ 2 / (2 * ((3 * n + 1) + D)) := by
      have hq_D : q ≤ (D - 2) / 4 := by dsimp only [q, D]; omega
      have hsq : q * q ≤ ((D - 2) / 4) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul hq_D hq_D
      have hden : 2 * ((3 * n + 1) + D) ≤ 7 * n := by dsimp only [D]; omega
      exact Nat.le_trans hbase_div
        (Nat.le_trans (Nat.div_le_div_left hden (by omega)) (Nat.div_le_div_right hsq))
    have hmono : 2 ^ (n / 50000000) ≤ π.monomialSize :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) hpow_le) hquad
    exact ⟨hdeg_sos π, hmono, Nat.le_trans hmono (SoSProof.monomialSize_le_size π)⟩
  · let d := D / 2
    have hd2 : 2 * d ≤ D := by dsimp only [d]; omega
    let E_sa := sosPseudo_to_saPseudo E_sos hd2
    let k := (d - 1) / 2
    have hk : k + 1 ≤ d := by dsimp only [k, d, D]; omega
    have htc := sa_degree_to_size_lb (n := 3 * n + 1) (by omega) E_sa hk π
    have hsz := sa_degree_to_saSize_lb (n := 3 * n + 1) (by omega) E_sa hk π
    have hpow_le : n / 50000000 ≤ (d - k - 1) / ((2 * (3 * n + 1) + k) / (k + 1)) := by
      have hq_k : q ≤ k := by dsimp only [q, k, d, D]; omega
      have hd_lb : k ≤ d - k - 1 := by dsimp only [k, d, D]; omega
      have hden_num : 2 * (3 * n + 1) + k ≤ 7 * n := by dsimp only [k, d, D]; omega
      have hr_ub : (2 * (3 * n + 1) + k) / (k + 1) ≤ (7 * n) / k := by
        calc (2 * (3 * n + 1) + k) / (k + 1)
            ≤ (2 * (3 * n + 1) + k) / k := Nat.div_le_div_left (Nat.le_succ k) (by omega)
          _ ≤ (7 * n) / k := Nat.div_le_div_right hden_num
      have hq_pos : 0 < (2 * (3 * n + 1) + k) / (k + 1) :=
        Nat.div_pos (by omega) (Nat.succ_pos k)
      have h1 : k / ((7 * n) / k) ≤ (d - k - 1) / ((2 * (3 * n + 1) + k) / (k + 1)) :=
        Nat.le_trans (Nat.div_le_div_left hr_ub hq_pos) (Nat.div_le_div_right hd_lb)
      have hq_pos2 : 0 < (7 * n) / k := Nat.div_pos (by omega) (by omega)
      have h2 : (k * k) / (7 * n) ≤ k / ((7 * n) / k) := by
        have hkm : ((7 * n) / k) * k ≤ 7 * n := Nat.div_mul_le_self _ _
        calc (k * k) / (7 * n) ≤ (k * k) / (((7 * n) / k) * k) :=
              Nat.div_le_div_left hkm (Nat.mul_pos hq_pos2 (by omega))
          _ = k / ((7 * n) / k) := by
              rw [Nat.mul_comm ((7 * n) / k) k, Nat.mul_div_mul_left _ _ (by omega)]
      have h3 : (q * q) / (7 * n) ≤ (k * k) / (7 * n) :=
        Nat.div_le_div_right (Nat.mul_le_mul hq_k hq_k)
      exact Nat.le_trans hbase_div (Nat.le_trans h3 (Nat.le_trans h2 h1))
    exact ⟨hdeg_sa π,
      Nat.le_trans (Nat.pow_le_pow_right (by decide) hpow_le) htc,
      Nat.le_trans (Nat.pow_le_pow_right (by decide) hpow_le) hsz⟩

/-! ## Section 2: Master Synthesis — `expander_cnf_proof_complexity_grand_atlas` -/

/-- **Single-Constant Universal Lower Bound Across `DAGRes`, `SA`, `SoS`, & Arbitrary-Field `PCR_F`
(`universalExpanderKCNF_all_systems_exp_lb`):**
there exists a single explicit constant `C ≥ 1` (`C = 240500000`) such that for every `n ≥ C`,
`universalExpanderKCNF n : CNF (3 * n + 1)` is unsatisfiable of semantic width `≤ 17` and linear
formula size `≤ 245500 * (n + 2)`, while simultaneously:
1. Every `π : DAGResProof (universalExpanderKCNF n)` has `n / C < π.width` and `2 ^ (n / C) ≤ π.size`;
2. Every `π : SAProof (universalExpanderKCNF n)` has `n / C < π.degree`, `2 ^ (n / C) ≤ π.termCount`,
   and `2 ^ (n / C) ≤ π.size`;
3. Every `π : SoSProof (universalExpanderKCNF n)` has `n / C < π.degree`,
   `2 ^ (n / C) ≤ π.monomialSize`, and `2 ^ (n / C) ≤ π.size`;
4. For **every `[Field F]`**, every `π : PCRProof F (universalExpanderKCNF n)` has `n / C < π.deg`
   and `2 ^ (n / C) ≤ π.size`;
5. For **every `[Field F]`**, there exists `C_F ≥ 1` such that for all `n ≥ C_F`, every
   `PCProof F` and every `AlgNSRefutation F` of `universalExpanderKCNF n` requires monomial size
   `≥ 2 ^ (n / C_F)`. -/
theorem universalExpanderKCNF_all_systems_exp_lb :
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat), C ≤ n →
      (universalExpanderKCNF n).Unsatisfiable ∧
      cnfWidth (universalExpanderKCNF n) ≤ 17 ∧
      (universalExpanderKCNF n).length ≤ 13635 * n + 2 ∧
      cnfSize (universalExpanderKCNF n) ≤ 245500 * (n + 2) ∧
      (∀ π : DAGResProof (universalExpanderKCNF n),
        n / C < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : SAProof (universalExpanderKCNF n),
        n / C < π.degree ∧ 2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : SoSProof (universalExpanderKCNF n),
        n / C < π.degree ∧ 2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ (F : Type) [Field F] (π : PCRProof F (universalExpanderKCNF n)),
        n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size)) ∧
    (∀ (F : Type) [Field F], ∃ C_F : Nat, 1 ≤ C_F ∧ ∀ (n : Nat), C_F ≤ n →
      (∀ π : PCProof F ((universalExpanderKCNF n).map (PNP.AlgebraicProofCore.clausePoly F)),
        2 ^ (n / C_F) ≤ π.size) ∧
      (∀ π : AlgNSRefutation F
          ((universalExpanderKCNF n).map (PNP.AlgebraicProofCore.clausePoly F)),
        2 ^ (n / C_F) ≤ π.size)) := by
  obtain ⟨C_pcr, hC_pcr, hpcr_all⟩ := universalExpanderKCNF_pcr_exp_lb_all_fields.1
  let C := max C_pcr 240500000
  have hC_pos : 1 ≤ C := le_trans hC_pcr (le_max_left _ _)
  have hC_ge_pcr : C_pcr ≤ C := le_max_left _ _
  have hC_ge_num : 240500000 ≤ C := le_max_right _ _
  refine ⟨⟨C, hC_pos, fun n hn => ?_⟩, universalExpanderKCNF_pcr_exp_lb_all_fields.2⟩
  have hn_num : 240500000 ≤ n := le_trans hC_ge_num hn
  have hn_pcr : C_pcr ≤ n := le_trans hC_ge_pcr hn
  obtain ⟨_, _, hcw, hlen⟩ := universalExpanderKCNF_props n
  obtain ⟨hw_res, hs_res, _⟩ := universalExpanderKCNF_dagRes_lower_bound (n := n) (by omega)
  obtain ⟨hsos_all, hsa_all⟩ := universalExpanderKCNF_sos_sa_exp_lb (n := n) (by omega)
  have hpow_30 : 2 ^ (n / C) ≤ 2 ^ ((2 * ((n / 604) / 2 + 1) - 8) ^ 2 / (8 * n)) := by
    have hexp_le : n / C ≤ (2 * ((n / 604) / 2 + 1) - 8) ^ 2 / (8 * n) := by
      have h1 : n / C ≤ n / 240500000 := Nat.div_le_div_left hC_ge_num (by decide)
      obtain ⟨_, hb2⟩ := (by
        let q := n / 1900
        have hq_lb : 126578 ≤ q := by dsimp only [q]; omega
        have hw_sub : q ≤ 2 * ((n / 604) / 2 + 1) - 8 := by dsimp only [q]; omega
        have hn_ub : 8 * n ≤ 126578 * q := by
          have hdm := Nat.div_add_mod n 1900
          have hmod := Nat.mod_lt n (by decide : 0 < 1900)
          dsimp only [q] at hdm ⊢
          omega
        have hdiv : n / 240500000 ≤ q / 126578 := by
          dsimp only [q]
          rw [Nat.div_div_eq_div_mul]
          exact Nat.div_le_div_left (by decide : 1900 * 126578 ≤ 240500000) (by decide)
        have hmul : (n / 240500000) * (8 * n) ≤ (2 * ((n / 604) / 2 + 1) - 8) ^ 2 := by
          calc (n / 240500000) * (8 * n)
              ≤ (q / 126578) * (126578 * q) := Nat.mul_le_mul hdiv hn_ub
            _ = ((q / 126578) * 126578) * q := by ring
            _ ≤ q * q := Nat.mul_le_mul_right q (Nat.div_mul_le_self q 126578)
            _ ≤ (2 * ((n / 604) / 2 + 1) - 8) ^ 2 := by
                rw [Nat.pow_two]; exact Nat.mul_le_mul hw_sub hw_sub
        exact ⟨trivial, (Nat.le_div_iff_mul_le (by omega)).mpr hmul⟩ :
        True ∧ n / 240500000 ≤ (2 * ((n / 604) / 2 + 1) - 8) ^ 2 / (8 * n))
      exact le_trans h1 hb2
    exact Nat.pow_le_pow_right (by decide) hexp_le
  have hpow_50 : 2 ^ (n / C) ≤ 2 ^ (n / 50000000) := by
    have hle : 50000000 ≤ C := le_trans (by decide : 50000000 ≤ 240500000) hC_ge_num
    exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left hle (by decide))
  have hpow_pcr : 2 ^ (n / C) ≤ 2 ^ (n / C_pcr) :=
    Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left hC_ge_pcr hC_pcr)
  refine ⟨universalExpanderKCNF_unsat n, hcw (by omega), hlen,
    cnfSize_universalExpanderKCNF_le n, ?_, ?_, ?_, ?_⟩
  · intro π
    have hw_gt : n / C < 2 * ((n / 604) / 2 + 1) := by
      have h1 : n / C ≤ n / 240500000 := Nat.div_le_div_left hC_ge_num (by decide)
      omega
    exact ⟨lt_of_lt_of_le hw_gt (hw_res π), le_trans hpow_30 (hs_res π)⟩
  · intro π
    obtain ⟨hd, htc, hsz⟩ := hsa_all π
    have hd_gt : n / C ≤ (n / 604 - 1) / 2 - 8 := by
      have h1 : n / C ≤ n / 240500000 := Nat.div_le_div_left hC_ge_num (by decide)
      omega
    exact ⟨lt_of_le_of_lt hd_gt hd, le_trans hpow_50 htc, le_trans hpow_50 hsz⟩
  · intro π
    obtain ⟨hd, hms, hsz⟩ := hsos_all π
    have hd_gt : n / C ≤ n / 604 - 18 := by
      have h1 : n / C ≤ n / 240500000 := Nat.div_le_div_left hC_ge_num (by decide)
      omega
    exact ⟨lt_of_le_of_lt hd_gt hd, le_trans hpow_50 hms, le_trans hpow_50 hsz⟩
  · intro F _ π
    obtain ⟨hd, hs⟩ := hpcr_all F n hn_pcr π
    have hd_le : n / C ≤ n / C_pcr := Nat.div_le_div_left hC_ge_pcr hC_pcr
    exact ⟨lt_of_le_of_lt hd_le hd, le_trans hpow_pcr hs⟩

/-- **Grand Atlas of Boundary-Expander `k`-CNF Proof Complexity
(`expander_cnf_proof_complexity_grand_atlas`):**
master theorem uniting all four pillars of Resolution, lift-and-project / semidefinite, and
algebraic proof complexity on explicit `(r, c)`-boundary-expander `k`-CNF families:
1. **General `BSW` Resolution Size–Width Theorem & `2^{Ω(n)}` Expander `DAGRes` Lower Bounds**
   (`TreeRes` `2 ^ (w - w(F))` and `DAGRes` `2 ^ ((w - w(F)) ^ 2 / (8 * N))`, plus uniform
   `2^{Ω(n)}` `DAGRes` bounds on `expanderMod2CNF`, `expanderMod3CNF`, and `universalExpanderKCNF`);
2. **`IPS99` Algebraic `PCR_F` Size–Degree Transfer & `BGIP` / `AR01` Characteristic Dichotomies**
   (general `2 ^ ((d - (cnfMaxLen + 1)) ^ 2 / (8 * N)) ≤ π.size`, `(2 : F) ≠ 0` vs `ZMod 2` on
   `expanderMod2CNF n`, and `(3 : F) ≠ 0` vs `ZMod 3` on `expanderMod3CNF n`);
3. **Prime-Characteristic Algebraic Proof-System Incomparability**
   (`PCR_{𝔽₂} ⋈_p PCR_{𝔽₃}`, `PC_{𝔽₂} ⋈_p PC_{𝔽₃}`, and `AlgNS_{𝔽₂} ⋈_p AlgNS_{𝔽₃}`);
4. **Universal Constant-Width `O(n)`-Size `17`-CNF Simultaneous `2^{Ω(n)}` Hardness**
   across `DAGRes`, `SA`, `SoS`, and `PCR_F` / `PC_F` / `AlgNS_F` over **every** `[Field F]`. -/
theorem expander_cnf_proof_complexity_grand_atlas :
    -- Pillar I: General BSW size–width tradeoff & `2^{Ω(n)}` expander `DAGRes` lower bounds
    ((∀ {N : Nat} (cnf : CNF N),
        (∀ w : Nat, (∀ t' : TreeResProof cnf, w ≤ treeResWidth t'.tree) →
          ∀ t : TreeResProof cnf, 2 ^ (w - cnfWidth cnf) ≤ t.tree.size) ∧
        (∀ w : Nat, (∀ π' : DAGResProof cnf, w ≤ π'.width) →
          ∀ π : DAGResProof cnf, 2 ^ ((w - cnfWidth cnf) ^ 2 / (8 * N)) ≤ π.size)) ∧
      (∃ C_res : Nat, 1 ≤ C_res ∧ ∀ (n : Nat), C_res ≤ n →
        (∀ π : DAGResProof (expanderMod2CNF n),
          n / 604 < π.width ∧ 2 ^ (n / C_res) ≤ π.size) ∧
        (∀ π : DAGResProof (expanderMod3CNF n),
          n / 604 < π.width ∧ 2 ^ (n / C_res) ≤ π.size) ∧
        (∀ π : DAGResProof (universalExpanderKCNF n),
          n / 604 < π.width ∧ 2 ^ (n / C_res) ≤ π.size))) ∧
    -- Pillar II: IPS99 `PCR` size–degree transfer & `BGIP` / `AR01` `Mod_2` / `Mod_3` dichotomies
    ((∀ (F : Type) [Field F] {N : Nat} (cnf : CNF N) (w : Nat),
        (∀ π' : PCRProof F cnf, w ≤ π'.deg) →
        ∀ π : PCRProof F cnf, 2 ^ ((w - (cnfMaxLen cnf + 1)) ^ 2 / (8 * N)) ≤ π.size) ∧
      (∀ {n : Nat}, 240500000 ≤ n →
        (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
          ∀ π : PCRProof F (expanderMod2CNF n),
            (n / 604) / 3 - 1 ≤ π.deg ∧ 2 ^ (n / 240500000) ≤ π.size) ∧
        (∀ (F : Type) [Field F], (3 : F) ≠ 0 →
          ∀ π : PCRProof F (expanderMod3CNF n),
            (n / 604) / 3 - 1 ≤ π.deg ∧ 2 ^ (n / 240500000) ≤ π.size)) ∧
      (∃ C d : Nat, 1 ≤ d ∧ ∀ n,
        ∃ π : PCRProof (ZMod 2) (expanderMod2CNF n), π.size ≤ C * (n + 2) ^ d) ∧
      (∃ C d : Nat, 1 ≤ d ∧ ∀ n,
        ∃ π : PCRProof (ZMod 3) (expanderMod3CNF n), π.size ≤ C * (n + 2) ^ d)) ∧
    -- Pillar III: Prime-characteristic algebraic proof-system incomparability
    (PIncomparable (pcrCNFSystem (ZMod 2)) (pcrCNFSystem (ZMod 3)) ∧
      PIncomparable (pcCNFSystem (ZMod 2)) (pcCNFSystem (ZMod 3)) ∧
      PIncomparable (algNSCNFSystem (ZMod 2)) (algNSCNFSystem (ZMod 3))) ∧
    -- Pillar IV: Universal constant-width `O(n)`-size CNF simultaneously `2^{Ω(n)}`-hard for
    -- `DAGRes`, `SA`, `SoS`, and `PCR_F` / `PC_F` / `AlgNS_F` over EVERY `[Field F]`
    ((∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat), C ≤ n →
        (universalExpanderKCNF n).Unsatisfiable ∧
        cnfWidth (universalExpanderKCNF n) ≤ 17 ∧
        (universalExpanderKCNF n).length ≤ 13635 * n + 2 ∧
        cnfSize (universalExpanderKCNF n) ≤ 245500 * (n + 2) ∧
        (∀ π : DAGResProof (universalExpanderKCNF n),
          n / C < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ π : SAProof (universalExpanderKCNF n),
          n / C < π.degree ∧ 2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ π : SoSProof (universalExpanderKCNF n),
          n / C < π.degree ∧ 2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ (F : Type) [Field F] (π : PCRProof F (universalExpanderKCNF n)),
          n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size)) ∧
      (∀ (F : Type) [Field F], ∃ C_F : Nat, 1 ≤ C_F ∧ ∀ (n : Nat), C_F ≤ n →
        (∀ π : PCProof F ((universalExpanderKCNF n).map (PNP.AlgebraicProofCore.clausePoly F)),
          2 ^ (n / C_F) ≤ π.size) ∧
        (∀ π : AlgNSRefutation F
            ((universalExpanderKCNF n).map (PNP.AlgebraicProofCore.clausePoly F)),
          2 ^ (n / C_F) ≤ π.size))) := by
  obtain ⟨hpcr2_ub, _, hpcr3_ub, _⟩ := expanderMod2_Mod3_pcr_pc_poly_upper_bounds
  refine ⟨⟨fun cnf => ⟨(bsw_general_width_size_tradeoff cnf).2.2.1,
      (bsw_general_width_size_tradeoff cnf).2.2.2⟩,
    expanderKCNF_families_exp_dagRes_lb⟩,
    ⟨fun F _ _ _ _ hmin π => pcr_degree_to_monomial_size_lb hmin π,
      fun hn =>
        ⟨fun F _ h2 π =>
          ⟨(expanderMod2CNF_pcr_lower_bound h2 (by omega)).2.1 π,
            (expanderMod2_and_Mod3_uniform_pcr_exp_lb hn).1 F h2 π⟩,
         fun F _ h3 π =>
          ⟨(expanderMod3CNF_pcr_lower_bound h3 (by omega)).2.1 π,
            (expanderMod2_and_Mod3_uniform_pcr_exp_lb hn).2 F h3 π⟩⟩,
      hpcr2_ub, hpcr3_ub⟩,
    pcr_prime_field_incomparability,
    universalExpanderKCNF_all_systems_exp_lb⟩

end PNP.ExpanderCNFProofComplexityAtlas
