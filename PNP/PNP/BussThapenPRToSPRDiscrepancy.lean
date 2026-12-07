/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DeletionAndSubstitutionRedundancyCore

/-!
# Simulating Low-Discrepancy `PR` Refutations by `SPR` Refutations

This module mechanizes Buss–Thapen, *"DRAT and Propagation Redundancy Proofs Without New
Variables"* (*Logical Methods in Computer Science* 17(2):12, 2021), Theorem 3.10: a deletion-free
`PR` refutation without new variables in which every `PR` inference has *discrepancy* at most `δ`
(Definition 3.9: the number of variables assigned by the witness `ω` but absent from the inferred
clause `C`) can be converted into a deletion-free `SPR` refutation over the same variables whose
size grows by a factor `2 ^ O(δ)` times a polynomial.

## Construction

Each `PR` inference `C` with witness `ω` is replaced as follows (the paper's proof):

1. **Normalized witness (Lemma 1.21):** `τ v := ω v` where `ω` is defined, and otherwise the value
   falsifying the literal of `C` on `v` (`normWitness`). Then `dom τ = vars(C) ∪ dom ω`.
2. **Splitting on the extra variables:** with `p₁, …, p_s` the variables of `dom ω \ vars(C)`
   (`extraVars`, `s ≤ δ`), every clause `D ++ C`, where `D` assigns a sign to each `p_i`, is added by
   an `SPR` inference with witness `τ` (whose domain is exactly `vars(D ++ C)`).
3. **Resolution:** `2 ^ s - 1` resolution steps (as `RUP` lines) recombine these clauses into `C`.

`RUP` lines are copied unchanged. Because there is no deletion, the extra clauses stay in the
formula forever. The invariant that makes later inferences go through (Lemma 1.20(a)) is that every
clause of the original derivation is present in the new one and every clause of the new derivation
is subsumed by a clause of the original one. The `RUP` certificates of the original inference are
transported to the new inferences by `weakenCert`, which replays a unit-propagation chain from a
larger starting assignment and stops at the first clause that is already falsified.

## Main Results

- `prLineDiscrepancy`: the discrepancy of a `PRLine` (`0` for `RUP` lines).
- `prProofToSPRProof`: a computable compiler `PRProof cnf → SPRProof cnf` (valid for every input;
  the discrepancy only affects the size).
- `prProofToSPRProof_size_le`: the explicit size bound
  `L · 2^(δ+1) · ((|cnf| + L · 2^(δ+1)) · S + 2)`, where `S = π.size` and `L = π.lines.length ≤ S`.
- `prProof_to_sprProof_discrepancy`: the packaged bound
  `(2 ^ δ) ^ 2 * (π.size + cnfSize cnf + n + 2) ^ 5`.

The paper's bound `O(2^δ S)` counts clauses. Here `size` counts `RUP` certificate steps, and every
`SPR` line must carry a certificate for every clause of the current (growing, deletion-free)
formula, so a polynomial factor in the formula length and the original certificate sizes appears.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.BussThapen.Discrepancy

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.BussFregePHP
open PNP.OptimalProofSystems
open PNP.ExtendedResAndPR

/-! ## Section 1: Arithmetic on Sums of Sizes -/

/-- Reduce an `if` whose condition holds (for any `Decidable` instance). -/
private theorem ite_pos_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)

/-- Reduce an `if` whose condition fails (for any `Decidable` instance). -/
private theorem ite_neg_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : ¬p) :
    (if p then a else b) = b := by
  cases inst with
  | isTrue hp' => exact False.elim (hp hp')
  | isFalse _ => rfl

/-- A left fold accumulating `f` equals the initial value plus the sum of `f` over the list. -/
theorem foldl_add_eq {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat), xs.foldl (fun acc x => acc + f x) init = init + (xs.map f).sum
  | [], init => by simp
  | x :: xs, init => by
      rw [List.foldl_cons, foldl_add_eq f xs, List.map_cons, List.sum_cons]
      omega

/-- If every element has `f`-value at most `B`, the sum is at most `length * B`. -/
theorem sum_le_length_mul {α : Type} (f : α → Nat) (B : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ B) → (xs.map f).sum ≤ xs.length * B
  | [], _ => by simp
  | x :: xs, h => by
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := sum_le_length_mul f B xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have h2 := h x List.mem_cons_self
      omega

/-- Each summand is at most the sum. -/
theorem le_sum_of_mem {α : Type} (f : α → Nat) :
    ∀ {xs : List α} {x : α}, x ∈ xs → f x ≤ (xs.map f).sum
  | [], _, h => by cases h
  | y :: ys, x, h => by
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · omega
      · have := le_sum_of_mem f h'
        omega

/-- If every summand is at least `1`, the length is at most the sum. -/
theorem length_le_sum {α : Type} (f : α → Nat) (hf : ∀ x, 1 ≤ f x) :
    ∀ (xs : List α), xs.length ≤ (xs.map f).sum
  | [] => by simp
  | x :: xs => by
      rw [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := length_le_sum f hf xs
      have h2 := hf x
      omega

/-- `certsSize` is the sum of the certificate sizes. -/
theorem certsSize_eq_sum {n : Nat} (xs : List (Clause n × RUPCert n)) :
    certsSize xs = (xs.map (fun p => p.2.size)).sum :=
  (foldl_add_eq _ xs 0).trans (Nat.zero_add _)

/-- Every certificate of a list is at most the total `certsSize`. -/
theorem size_le_certsSize {n : Nat} {xs : List (Clause n × RUPCert n)} {p : Clause n × RUPCert n}
    (hp : p ∈ xs) : p.2.size ≤ certsSize xs := by
  rw [certsSize_eq_sum]
  exact le_sum_of_mem (fun q : Clause n × RUPCert n => q.2.size) hp

/-- Every `RUP` certificate has size at least `1`. -/
theorem rupCert_size_pos {n : Nat} (c : RUPCert n) : 1 ≤ c.size := by
  cases c <;> simp only [RUPCert.size] <;> omega

/-- Every `PR` line has size at least `1`. -/
theorem prLine_size_pos {n : Nat} (l : PRLine n) : 1 ≤ l.size := by
  cases l with
  | rup _ c => exact rupCert_size_pos c
  | pr _ _ _ => simp only [PRLine.size]; omega

/-- The size of a `PRProof` is the sum of its line sizes. -/
theorem prProof_size_eq_sum {n : Nat} {cnf : CNF n} (π : PRProof cnf) :
    π.size = (π.lines.map PRLine.size).sum :=
  (foldl_add_eq _ π.lines 0).trans (Nat.zero_add _)

/-- The size of an `SPRProof` is the sum of its line sizes. -/
theorem sprProof_size_eq_sum {n : Nat} {cnf : CNF n} (π : SPRProof cnf) :
    π.size = (π.lines.map SPRLine.size).sum :=
  (foldl_add_eq _ π.lines 0).trans (Nat.zero_add _)

/-! ## Section 2: Weakening `RUP` Certificates -/

/-- A partial assignment `ρ'` extends `ρ` if it agrees with `ρ` wherever `ρ` is defined. -/
def Extends {n : Nat} (ρ ρ' : PartialAssign n) : Prop :=
  ∀ v b, ρ v = some b → ρ' v = some b

/-- Literal falsification is monotone under extension of the partial assignment. -/
theorem litFalsified_mono {n : Nat} {ρ ρ' : PartialAssign n} (hext : Extends ρ ρ') {l : Lit n}
    (h : l.falsifiedBy ρ = true) : l.falsifiedBy ρ' = true :=
  beq_iff_eq.mpr (hext _ _ (beq_iff_eq.mp h))

/-- Clause falsification is monotone under extension of the partial assignment. -/
theorem clauseFalsified_mono {n : Nat} {ρ ρ' : PartialAssign n} (hext : Extends ρ ρ')
    {c : Clause n} (h : c.falsifiedBy ρ = true) : c.falsifiedBy ρ' = true :=
  (Clause.falsifiedBy_iff _ _).mpr fun l hl => hext _ _ ((Clause.falsifiedBy_iff _ _).mp h l hl)

/-- Being a unit clause for `u` is preserved when the partial assignment is extended. -/
theorem isUnitClauseUnder_mono {n : Nat} {ρ ρ' : PartialAssign n} (hext : Extends ρ ρ')
    {E : Clause n} {u : Lit n} (h : isUnitClauseUnder ρ E u = true) :
    isUnitClauseUnder ρ' E u = true := by
  simp only [isUnitClauseUnder, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h ⊢
  exact ⟨h.1, fun l hl => (h.2 l hl).imp id (litFalsified_mono hext)⟩

/-- Setting the same variable to the same value preserves extension. -/
theorem assignSet_extends {n : Nat} {ρ ρ' : PartialAssign n} (hext : Extends ρ ρ') (v0 : Fin n)
    (b0 : Bool) : Extends (assignSet ρ v0 b0) (assignSet ρ' v0 b0) := by
  intro v b h
  by_cases hv : v = v0
  · subst hv
    rw [assignSet_self] at h ⊢
    exact h
  · rw [assignSet_ne _ hv] at h ⊢
    exact hext v b h

/-- Replay a unit-propagation chain from the partial assignment `ρ`, dropping steps whose literal is
already true and stopping (with that step's clause as the conflict) at the first step whose literal
is already false. Returns the shortened chain and the conflict clause. -/
def truncChain {n : Nat} (ρ : PartialAssign n) (conf : Clause n) :
    List (Clause n × Lit n) → List (Clause n × Lit n) × Clause n
  | [] => ([], conf)
  | (E, u) :: rest =>
      match ρ u.var with
      | some b => if b == u.sign then truncChain ρ conf rest else ([], E)
      | none =>
          let r := truncChain (assignSet ρ u.var u.sign) conf rest
          ((E, u) :: r.1, r.2)

/-- `truncChain` never lengthens the chain. -/
theorem truncChain_length {n : Nat} (conf : Clause n) :
    ∀ (steps : List (Clause n × Lit n)) (ρ : PartialAssign n),
      (truncChain ρ conf steps).1.length ≤ steps.length
  | [], _ => Nat.le_refl _
  | (E, u) :: rest, ρ => by
      have ih1 := truncChain_length conf rest ρ
      have ih2 := truncChain_length conf rest (assignSet ρ u.var u.sign)
      simp only [truncChain]
      cases hρ : ρ u.var with
      | some b =>
          cases hb : (b == u.sign)
          · simp only [hb, Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_cons]
            omega
          · simp only [hb, ↓reduceIte, List.length_cons]
            omega
      | none =>
          simp only [List.length_cons]
          omega

/-- **Soundness of `truncChain`:** if a chain run from `ρ` over `F` reaches an assignment falsifying
`conf ∈ F`, then the truncated chain run from any extension `ρ'` of `ρ` over any `G ⊇ F` reaches an
assignment falsifying the returned conflict clause, which lies in `G`. -/
theorem truncChain_spec {n : Nat} {F G : CNF n} (hFG : ∀ E ∈ F, E ∈ G) (conf : Clause n)
    (hconf : conf ∈ F) :
    ∀ (steps : List (Clause n × Lit n)) (ρ ρ' ρ1 : PartialAssign n),
      unitPropChain F ρ steps = some ρ1 → conf.falsifiedBy ρ1 = true → Extends ρ ρ' →
      ∃ ρ2, unitPropChain G ρ' (truncChain ρ' conf steps).1 = some ρ2 ∧
        (truncChain ρ' conf steps).2 ∈ G ∧ (truncChain ρ' conf steps).2.falsifiedBy ρ2 = true
  | [], ρ, ρ', ρ1, h, hf, hext => by
      injection h with h
      subst h
      exact ⟨ρ', rfl, hFG _ hconf, clauseFalsified_mono hext hf⟩
  | (E, u) :: rest, ρ, ρ', ρ1, h, hf, hext => by
      dsimp only [unitPropChain] at h
      cases hok : (memBool E F && isUnitClauseUnder ρ E u) with
      | false =>
          rw [hok] at h
          simp at h
      | true =>
          rw [hok, ite_pos_eq rfl] at h
          obtain ⟨hEF, hunit⟩ := Bool.and_eq_true_iff.mp hok
          have hall : ∀ x ∈ E, x = u ∨ x.falsifiedBy ρ = true := by
            have h' := hunit
            simp only [isUnitClauseUnder, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
              decide_eq_true_eq] at h'
            exact h'.2
          cases hρ' : ρ' u.var with
          | some b =>
              cases hb : (b == u.sign) with
              | true =>
                  have htr : truncChain ρ' conf ((E, u) :: rest) = truncChain ρ' conf rest := by
                    simp only [truncChain, hρ', hb, ↓reduceIte]
                  rw [htr]
                  cases hρ : ρ u.var with
                  | some c =>
                      rw [hρ] at h
                      dsimp only at h
                      cases hc : (c == u.sign) with
                      | false =>
                          rw [hc] at h
                          simp at h
                      | true =>
                          rw [hc, ite_pos_eq rfl] at h
                          exact truncChain_spec hFG conf hconf rest ρ ρ' ρ1 h hf hext
                  | none =>
                      rw [hρ] at h
                      dsimp only at h
                      refine truncChain_spec hFG conf hconf rest _ ρ' ρ1 h hf ?_
                      intro v b' hv
                      by_cases hvu : v = u.var
                      · subst hvu
                        rw [assignSet_self] at hv
                        injection hv with hv
                        rw [hρ', ← hv, beq_iff_eq.mp hb]
                      · rw [assignSet_ne _ hvu] at hv
                        exact hext v b' hv
              | false =>
                  have htr : truncChain ρ' conf ((E, u) :: rest) = ([], E) := by
                    simp only [truncChain, hρ', hb, Bool.false_eq_true, ↓reduceIte]
                  rw [htr]
                  refine ⟨ρ', rfl, hFG _ (memBool_iff.mp hEF), ?_⟩
                  refine (Clause.falsifiedBy_iff _ _).mpr fun x hx => ?_
                  rcases hall x hx with rfl | hxf
                  · rw [hρ']
                    have hbn : b = !x.sign := by
                      cases b <;> cases hs : x.sign <;> rw [hs] at hb <;> first | rfl | cases hb
                    rw [hbn]
                  · exact hext _ _ (beq_iff_eq.mp hxf)
          | none =>
              have hρ : ρ u.var = none := by
                cases h' : ρ u.var with
                | none => rfl
                | some c =>
                    have := hext _ _ h'
                    rw [hρ'] at this
                    cases this
              rw [hρ] at h
              dsimp only at h
              obtain ⟨ρ2, h2, hm, hfa⟩ := truncChain_spec hFG conf hconf rest _ _ ρ1 h hf
                (assignSet_extends hext u.var u.sign)
              have htr : truncChain ρ' conf ((E, u) :: rest) =
                  ((E, u) :: (truncChain (assignSet ρ' u.var u.sign) conf rest).1,
                    (truncChain (assignSet ρ' u.var u.sign) conf rest).2) := by
                simp only [truncChain, hρ']
              rw [htr]
              refine ⟨ρ2, ?_, hm, hfa⟩
              have hok2 : (memBool E G && isUnitClauseUnder ρ' E u) = true :=
                Bool.and_eq_true_iff.mpr
                  ⟨memBool_iff.mpr (hFG E (memBool_iff.mp hEF)), isUnitClauseUnder_mono hext hunit⟩
              dsimp only [unitPropChain]
              rw [hok2, ite_pos_eq rfl, hρ']
              exact h2

/-- Weaken a `RUP` certificate for `X` to one for any `Y ⊇ X` (literal-wise): tautology
certificates are kept; chains are replayed from `¬Y` via `truncChain` (or replaced by a tautology
certificate when `Y` is tautological). -/
def weakenCert {n : Nat} (Y : Clause n) : RUPCert n → RUPCert n
  | .taut l => .taut l
  | .chain steps conf =>
      let r := truncChain (assignNegClause Y) conf steps
      mkTautOrChain Y (.chain r.1 r.2)

/-- `mkTautOrChain` adds at most `1` to the size of its fallback. -/
theorem mkTautOrChain_size_le {n : Nat} (c : Clause n) (fb : RUPCert n) :
    (mkTautOrChain c fb).size ≤ fb.size + 1 := by
  dsimp only [mkTautOrChain]
  cases firstTautLit c <;> dsimp only [RUPCert.size] <;> omega

/-- `weakenCert` adds at most `1` to the certificate size. -/
theorem weakenCert_size_le {n : Nat} (Y : Clause n) (c : RUPCert n) :
    (weakenCert Y c).size ≤ c.size + 1 := by
  cases c with
  | taut l => simp only [weakenCert, RUPCert.size]; omega
  | chain steps conf =>
      dsimp only [weakenCert]
      have h1 := mkTautOrChain_size_le Y
        (.chain (truncChain (assignNegClause Y) conf steps).1
          (truncChain (assignNegClause Y) conf steps).2)
      have h2 := truncChain_length conf steps (assignNegClause Y)
      simp only [RUPCert.size] at h1 ⊢
      omega

/-- If `X ⊆ Y` literal-wise and `X` is tautological, so is `Y`. -/
theorem isTautClause_mono {n : Nat} {X Y : Clause n} (hXY : ∀ l ∈ X, l ∈ Y)
    (hX : isTautClause X = true) : isTautClause Y = true := by
  obtain ⟨l, hl, hnl⟩ := List.any_eq_true.mp hX
  exact List.any_eq_true.mpr ⟨l, hXY l hl, memBool_iff.mpr (hXY _ (memBool_iff.mp hnl))⟩

/-- For a non-tautological `Y ⊇ X`, the assignment `¬Y` extends `¬X`. -/
theorem assignNegClause_extends {n : Nat} {X Y : Clause n} (hXY : ∀ l ∈ X, l ∈ Y)
    (hY : isTautClause Y = false) : Extends (assignNegClause X) (assignNegClause Y) := by
  intro v b h
  have hm := hXY _ (assignNegClause_some_mem h)
  have hf := assignNegClause_falsifies_of_not_taut hY _ hm
  rw [Bool.not_not] at hf
  exact hf

/-- **`RUP` clause weakening and formula monotonicity:** a certificate valid for `X` over `F`
yields, through `weakenCert`, a certificate valid for every `Y ⊇ X` over every `G ⊇ F`. -/
theorem weakenCert_valid {n : Nat} {F G : CNF n} (hFG : ∀ E ∈ F, E ∈ G) {X Y : Clause n}
    (hXY : ∀ l ∈ X, l ∈ Y) {cert : RUPCert n} (hv : cert.isValid F X = true) :
    (weakenCert Y cert).isValid G Y = true := by
  cases cert with
  | taut l =>
      simp only [RUPCert.isValid, Bool.and_eq_true] at hv
      simp only [weakenCert, RUPCert.isValid, Bool.and_eq_true]
      exact ⟨memBool_iff.mpr (hXY _ (memBool_iff.mp hv.1)),
        memBool_iff.mpr (hXY _ (memBool_iff.mp hv.2))⟩
  | chain steps conf =>
      dsimp only [weakenCert]
      cases hY : isTautClause Y with
      | true => exact (taut_find_valid _ hY).2
      | false =>
          dsimp only [mkTautOrChain]
          rw [firstTautLit_eq_none hY]
          dsimp only [RUPCert.isValid] at hv
          cases hch : unitPropChain F (assignNegClause X) steps with
          | none =>
              rw [hch] at hv
              cases hv
          | some ρ1 =>
              rw [hch, Bool.and_eq_true] at hv
              obtain ⟨ρ2, h2, hmem, hfal⟩ := truncChain_spec hFG conf (memBool_iff.mp hv.1) steps
                _ _ ρ1 hch hv.2 (assignNegClause_extends hXY hY)
              dsimp only [RUPCert.isValid]
              rw [h2]
              exact Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr hmem, hfal⟩

/-! ## Section 3: Discrepancy and the Normalized Witness -/

/-- Variable `v` is *extra* for the `PR` inference `(C, ω)` if `ω` assigns it but it does not occur
in `C`. -/
def extraVar {n : Nat} (C : Clause n) (ω : PartialAssign n) (v : Fin n) : Bool :=
  (ω v).isSome && !occursInClause v C

/-- The extra variables `dom ω \ vars(C)` of a `PR` inference, in increasing order. -/
def extraVars {n : Nat} (C : Clause n) (ω : PartialAssign n) : List (Fin n) :=
  (List.finRange n).filter (extraVar C ω)

/-- **Discrepancy of a `PR` line (Buss–Thapen Definition 3.9):** `0` for a `RUP` line, and for a `PR`
line with clause `C` and witness `ω` the number of variables `v : Fin n` with `(ω v).isSome` and
`occursInClause v C = false`. -/
def prLineDiscrepancy {n : Nat} : PRLine n → Nat
  | .rup _ _ => 0
  | .pr C ω _ => (extraVars C ω).length

/-- Membership in `extraVars`. -/
theorem mem_extraVars {n : Nat} {C : Clause n} {ω : PartialAssign n} {v : Fin n} :
    v ∈ extraVars C ω ↔ extraVar C ω v = true := by
  simp only [extraVars, List.mem_filter, List.mem_finRange, true_and]

/-- `extraVars` has no duplicates. -/
theorem extraVars_nodup {n : Nat} (C : Clause n) (ω : PartialAssign n) : (extraVars C ω).Nodup :=
  (List.nodup_finRange n).filter _

/-- **Normalized witness (Buss–Thapen Lemma 1.21):** `ω` where defined, otherwise the value that
falsifies the literal of `C` on that variable. -/
def normWitness {n : Nat} (C : Clause n) (ω : PartialAssign n) : PartialAssign n :=
  fun v =>
    match ω v with
    | some b => some b
    | none => assignNegClause C v

/-- The normalized witness agrees with `ω` on `dom ω`. -/
theorem normWitness_of_some {n : Nat} {C : Clause n} {ω : PartialAssign n} {v : Fin n} {b : Bool}
    (h : ω v = some b) : normWitness C ω v = some b := by
  simp only [normWitness, h]

/-- Outside `dom ω` the normalized witness is `¬C`. -/
theorem normWitness_of_none {n : Nat} {C : Clause n} {ω : PartialAssign n} {v : Fin n}
    (h : ω v = none) : normWitness C ω v = assignNegClause C v := by
  simp only [normWitness, h]

/-- `¬C` assigns exactly the variables of `C`. -/
theorem assignNegClause_isSome_eq {n : Nat} :
    ∀ (C : Clause n) (v : Fin n), (assignNegClause C v).isSome = occursInClause v C
  | [], _ => rfl
  | l :: ls, v => by
      dsimp only [assignNegClause, occursInClause, List.any_cons]
      by_cases hvl : v = l.var
      · subst hvl
        rw [assignSet_self, decide_eq_true rfl, Bool.true_or]
        rfl
      · rw [assignSet_ne _ hvl, decide_eq_false (Ne.symm hvl), Bool.false_or]
        exact assignNegClause_isSome_eq ls v

/-- The domain of the normalized witness is `dom ω ∪ vars(C)`. -/
theorem normWitness_isSome {n : Nat} (C : Clause n) (ω : PartialAssign n) (v : Fin n) :
    (normWitness C ω v).isSome = ((ω v).isSome || occursInClause v C) := by
  cases h : ω v with
  | some b => rw [normWitness_of_some h]; rfl
  | none => rw [normWitness_of_none h, assignNegClause_isSome_eq]; rfl

/-! ## Section 4: Transporting the Original Certificates -/

/-- The literals of `E` not falsified by `ω` (the reduct `E|_ω` when `ω` does not satisfy `E`). -/
def reduceLits {n : Nat} (ω : PartialAssign n) (E : Clause n) : Clause n :=
  E.filter (fun l => !(l.falsifiedBy ω))

/-- `reduceClause` returning `some D'` means `ω` does not satisfy `E` and `D' = E|_ω`. -/
theorem reduceClause_eq_some {n : Nat} {ω : PartialAssign n} {E D' : Clause n}
    (h : reduceClause ω E = some D') :
    D' = reduceLits ω E ∧ evalClausePartial ω E ≠ some true := by
  dsimp only [reduceClause] at h
  by_cases hs : (evalClausePartial ω E == some true) = true
  · rw [ite_pos_eq hs] at h
    cases h
  · rw [ite_neg_eq hs] at h
    injection h with h
    exact ⟨h.symm, fun he => hs (beq_iff_eq.mpr he)⟩

/-- Find a clause of `F` subsuming `E`. -/
def findSubsumer {n : Nat} (F : CNF n) (E : Clause n) : Option (Clause n) :=
  F.find? (fun E0 => E0.all (fun l => memBool l E))

/-- Find a certificate in `certs` for the reduct `D` that is valid for `C ++ D` over `F`. -/
def findCert {n : Nat} (F : CNF n) (C : Clause n) (certs : List (Clause n × RUPCert n))
    (D : Clause n) : Option (Clause n × RUPCert n) :=
  certs.find? (fun p => decide (p.1 = D) && p.2.isValid F (C ++ D))

/-- Certificate for the new inference's obligation on target clause `E`: locate a source clause
`E0 ⊆ E`, look up the original certificate for `C ++ E0|_ω`, and weaken it to `Y`. -/
def transportCert {n : Nat} (F : CNF n) (C : Clause n) (ω : PartialAssign n)
    (certs : List (Clause n × RUPCert n)) (E Y : Clause n) : RUPCert n :=
  match findSubsumer F E with
  | none => .chain [] []
  | some E0 =>
      match findCert F C certs (reduceLits ω E0) with
      | none => .chain [] []
      | some p => weakenCert Y p.2

/-- A transported certificate is at most one step larger than the original certificate list. -/
theorem transportCert_size_le {n : Nat} (F : CNF n) (C : Clause n) (ω : PartialAssign n)
    (certs : List (Clause n × RUPCert n)) (E Y : Clause n) :
    (transportCert F C ω certs E Y).size ≤ certsSize certs + 1 := by
  dsimp only [transportCert]
  cases findSubsumer F E with
  | none => simp only [RUPCert.size, List.length_nil]; omega
  | some E0 =>
      dsimp only
      cases hp : findCert F C certs (reduceLits ω E0) with
      | none => simp only [RUPCert.size, List.length_nil]; omega
      | some p =>
          dsimp only
          have h1 := weakenCert_size_le Y p.2
          have h2 := size_le_certsSize (List.mem_of_find?_eq_some hp)
          omega

/-- **Validity of transported certificates (Lemmas 1.20(a), 1.21, and 3.11 combined):** if the `PR`
certificates are valid over `F`, `G ⊇ F`, the target clause `E` is subsumed by some clause of `F`
and not satisfied by the normalized witness `τ`, and `Y` contains `C` and `E|_τ`, then the
transported certificate is valid for `Y` over `G`. -/
theorem transportCert_valid {n : Nat} {F G : CNF n} {C : Clause n} {ω : PartialAssign n}
    {certs : List (Clause n × RUPCert n)}
    (hcerts : (reduceCNF ω F).all (fun D' =>
      certs.any (fun p => decide (p.1 = D') && p.2.isValid F (C ++ D'))) = true)
    (hFG : ∀ E ∈ F, E ∈ G) {E Y : Clause n}
    (hsub : ∃ E0 ∈ F, ∀ l ∈ E0, l ∈ E)
    (hnsat : ∀ l ∈ E, normWitness C ω l.var ≠ some l.sign)
    (hCY : ∀ l ∈ C, l ∈ Y)
    (hEY : ∀ l ∈ E, l.falsifiedBy (normWitness C ω) = false → l ∈ Y) :
    (transportCert F C ω certs E Y).isValid G Y = true := by
  dsimp only [transportCert]
  cases hf : findSubsumer F E with
  | none =>
      exfalso
      obtain ⟨E0, hE0, hsub0⟩ := hsub
      exact absurd (List.all_eq_true.mpr fun l hl => memBool_iff.mpr (hsub0 l hl))
        (List.find?_eq_none.mp hf E0 hE0)
  | some E0 =>
      dsimp only
      have hE0F : E0 ∈ F := List.mem_of_find?_eq_some hf
      have hf' : F.find? (fun E1 : Clause n => E1.all (fun l => memBool l E)) = some E0 := hf
      have hall : E0.all (fun l => memBool l E) = true :=
        List.find?_some (p := fun E1 : Clause n => E1.all (fun l => memBool l E)) hf'
      have hE0E : ∀ l ∈ E0, l ∈ E := fun l hl => memBool_iff.mp (List.all_eq_true.mp hall l hl)
      have hωns : ∀ l ∈ E0, ω l.var ≠ some l.sign := fun l hl h =>
        hnsat l (hE0E l hl) (normWitness_of_some h)
      have hred : reduceClause ω E0 = some (reduceLits ω E0) := by
        dsimp only [reduceClause, reduceLits]
        refine ite_neg_eq fun hb => ?_
        obtain ⟨l, hl, hle⟩ := (evalClausePartial_eq_some_true_iff ω E0).mp (beq_iff_eq.mp hb)
        exact hωns l hl hle
      have hmem : reduceLits ω E0 ∈ reduceCNF ω F := List.mem_filterMap.mpr ⟨E0, hE0F, hred⟩
      have hex := List.all_eq_true.mp hcerts _ hmem
      cases hp : findCert F C certs (reduceLits ω E0) with
      | none =>
          exfalso
          obtain ⟨p, hpm, hpv⟩ := List.any_eq_true.mp hex
          exact absurd hpv (List.find?_eq_none.mp hp p hpm)
      | some p =>
          dsimp only
          have hpv := List.find?_some hp
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpv
          refine weakenCert_valid hFG ?_ hpv.2
          intro l hl
          rcases List.mem_append.mp hl with hlC | hlE
          · exact hCY l hlC
          · obtain ⟨hlE0, hnf⟩ := List.mem_filter.mp hlE
            cases hτ : l.falsifiedBy (normWitness C ω) with
            | false => exact hEY l (hE0E l hlE0) hτ
            | true =>
                have hτv : normWitness C ω l.var = some (!l.sign) := beq_iff_eq.mp hτ
                cases hωv : ω l.var with
                | some b =>
                    rw [normWitness_of_some hωv] at hτv
                    have hfω : l.falsifiedBy ω = true := beq_iff_eq.mpr (hωv.trans hτv)
                    rw [hfω] at hnf
                    cases hnf
                | none =>
                    rw [normWitness_of_none hωv] at hτv
                    have hm := assignNegClause_some_mem hτv
                    rw [Bool.not_not] at hm
                    exact hCY l hm

/-- The certificate list of a new `SPR` line for clause `X` over the target formula `G`: one
transported certificate per clause of `G` not satisfied by the normalized witness. -/
def sprCerts {n : Nat} (F : CNF n) (C : Clause n) (ω : PartialAssign n)
    (certs : List (Clause n × RUPCert n)) (G : CNF n) (X : Clause n) :
    List (Clause n × RUPCert n) :=
  G.filterMap (fun E =>
    (reduceClause (normWitness C ω) E).map (fun D' => (D', transportCert F C ω certs E (X ++ D'))))

/-- Size of the certificate list of a new `SPR` line. -/
theorem sprCerts_size_le {n : Nat} (F : CNF n) (C : Clause n) (ω : PartialAssign n)
    (certs : List (Clause n × RUPCert n)) (G : CNF n) (X : Clause n) :
    certsSize (sprCerts F C ω certs G X) ≤ G.length * (certsSize certs + 1) := by
  rw [certsSize_eq_sum]
  refine Nat.le_trans (sum_le_length_mul _ (certsSize certs + 1) _ fun p hp => ?_)
    (Nat.mul_le_mul_right _ (List.length_filterMap_le _ _))
  obtain ⟨E, _, hE⟩ := List.mem_filterMap.mp hp
  cases h : reduceClause (normWitness C ω) E with
  | none =>
      rw [h] at hE
      cases hE
  | some D' =>
      rw [h] at hE
      injection hE with hE
      subst hE
      exact transportCert_size_le F C ω certs E (X ++ D')

/-- **Validity of one new `SPR` line:** for a valid `PR` inference `(C, ω, certs)` over `F` and a target
`G` containing `F` whose clauses are each subsumed by a clause of `F` or contain `C`, the clause `X`
with `vars(X) = dom τ` and `C ⊆ X` is `SPR` over `G` with witness `τ = normWitness C ω`. -/
theorem leaf_valid {n : Nat} {F G : CNF n} {C : Clause n} {ω : PartialAssign n}
    {certs : List (Clause n × RUPCert n)}
    (hsat : evalClausePartial ω C = some true)
    (hcerts : (reduceCNF ω F).all (fun D' =>
      certs.any (fun p => decide (p.1 = D') && p.2.isValid F (C ++ D'))) = true)
    (hFG : ∀ E ∈ F, E ∈ G)
    (hGF : ∀ E ∈ G, (∃ E0 ∈ F, ∀ l ∈ E0, l ∈ E) ∨ ∀ l ∈ C, l ∈ E)
    {X : Clause n} (hXdom : ∀ v, (normWitness C ω v).isSome = occursInClause v X)
    (hCX : ∀ l ∈ C, l ∈ X) :
    (SPRLine.spr X (normWitness C ω) (sprCerts F C ω certs G X)).isValid G = true := by
  obtain ⟨l0, hl0C, hl0⟩ := (evalClausePartial_eq_some_true_iff ω C).mp hsat
  have hsatC : ∀ E : Clause n, (∀ l ∈ C, l ∈ E) →
      evalClausePartial (normWitness C ω) E = some true := fun E hE =>
    (evalClausePartial_eq_some_true_iff _ E).mpr ⟨l0, hE l0 hl0C, normWitness_of_some hl0⟩
  simp only [SPRLine.isValid, Bool.and_eq_true]
  refine ⟨⟨List.all_eq_true.mpr fun v _ => decide_eq_true (hXdom v),
    beq_iff_eq.mpr (hsatC X hCX)⟩, ?_⟩
  refine List.all_eq_true.mpr fun D' hD' => List.any_eq_true.mpr ?_
  obtain ⟨E, hEG, hred⟩ := List.mem_filterMap.mp hD'
  obtain ⟨hD'eq, hns⟩ := reduceClause_eq_some hred
  refine ⟨(D', transportCert F C ω certs E (X ++ D')),
    List.mem_filterMap.mpr ⟨E, hEG, by simp only [hred, Option.map_some]⟩, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, true_and]
  refine transportCert_valid hcerts hFG ?_ ?_ ?_ ?_
  · rcases hGF E hEG with h | h
    · exact h
    · exact absurd (hsatC E h) hns
  · intro l hl heq
    exact hns ((evalClausePartial_eq_some_true_iff _ E).mpr ⟨l, hl, heq⟩)
  · intro l hl
    exact List.mem_append_left _ (hCX l hl)
  · intro l hl hnf
    rw [hD'eq]
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨hl, by rw [hnf]; rfl⟩)

/-! ## Section 5: The Splitting Tree for One `PR` Inference -/

/-- Sequential validity of a concatenation of `SPR` line lists. -/
theorem sprLinesValid_append {n : Nat} :
    ∀ (A B : List (SPRLine n)) (G : CNF n),
      sprLinesValid G (A ++ B) =
        (sprLinesValid G A && sprLinesValid (G ++ A.map SPRLine.clause) B)
  | [], B, G => by simp [sprLinesValid]
  | x :: A, B, G => by
      simp only [List.cons_append, sprLinesValid, sprLinesValid_append A B, List.map_cons,
        Bool.and_assoc, List.append_assoc, List.singleton_append, List.nil_append]

/-- The resolution step of the splitting tree: from `p ∨ R` and `¬p ∨ R` derive `R = Q ++ C`. -/
def resLine {n : Nat} (C Q : Clause n) (p : Fin n) : SPRLine n :=
  .rup (Q ++ C) (resolveCert (Q ++ C) (⟨p, true⟩ :: (Q ++ C)) (⟨p, false⟩ :: (Q ++ C)) ⟨p, true⟩)

/-- **Splitting tree:** derive `Q ++ C` from the target `G` by splitting on the remaining extra
variables `P`: at a leaf, add `Q ++ C` by `SPR`; otherwise derive `p ∨ Q ∨ C` and `¬p ∨ Q ∨ C`
recursively and resolve on `p`. -/
def buildTree {n : Nat} (F : CNF n) (C : Clause n) (ω : PartialAssign n)
    (certs : List (Clause n × RUPCert n)) : CNF n → Clause n → List (Fin n) → List (SPRLine n)
  | G, Q, [] => [.spr (Q ++ C) (normWitness C ω) (sprCerts F C ω certs G (Q ++ C))]
  | G, Q, p :: P =>
      let L1 := buildTree F C ω certs G (⟨p, true⟩ :: Q) P
      let L2 := buildTree F C ω certs (G ++ L1.map SPRLine.clause) (⟨p, false⟩ :: Q) P
      L1 ++ L2 ++ [resLine C Q p]

/-- Unfolding of a splitting-tree node. -/
theorem buildTree_cons {n : Nat} (F : CNF n) (C : Clause n) (ω : PartialAssign n)
    (certs : List (Clause n × RUPCert n)) (G : CNF n) (Q : Clause n) (p : Fin n)
    (P : List (Fin n)) :
    buildTree F C ω certs G Q (p :: P) =
      buildTree F C ω certs G (⟨p, true⟩ :: Q) P ++
        (buildTree F C ω certs (G ++ (buildTree F C ω certs G (⟨p, true⟩ :: Q) P).map
          SPRLine.clause) (⟨p, false⟩ :: Q) P ++ [resLine C Q p]) := by
  rw [buildTree, List.append_assoc]

/-- The splitting tree ends with `Q ++ C`, and every clause it adds contains `C`. -/
theorem buildTree_clauses {n : Nat} (F : CNF n) (C : Clause n) (ω : PartialAssign n)
    (certs : List (Clause n × RUPCert n)) :
    ∀ (P : List (Fin n)) (G : CNF n) (Q : Clause n),
      (∃ pre, (buildTree F C ω certs G Q P).map SPRLine.clause = pre ++ [Q ++ C]) ∧
        ∀ x ∈ buildTree F C ω certs G Q P, ∀ l ∈ C, l ∈ x.clause
  | [], G, Q => by
      refine ⟨⟨[], rfl⟩, fun x hx l hl => ?_⟩
      simp only [buildTree, List.mem_singleton] at hx
      subst hx
      exact List.mem_append_right _ hl
  | p :: P, G, Q => by
      have ih1 := buildTree_clauses F C ω certs P G (⟨p, true⟩ :: Q)
      have ih2 := buildTree_clauses F C ω certs P
        (G ++ (buildTree F C ω certs G (⟨p, true⟩ :: Q) P).map SPRLine.clause) (⟨p, false⟩ :: Q)
      rw [buildTree_cons]
      refine ⟨⟨_ ++ _, by simp only [List.map_append, List.map_cons, List.map_nil,
        List.append_assoc]; rfl⟩, fun x hx l hl => ?_⟩
      rcases List.mem_append.mp hx with h1 | h2
      · exact ih1.2 x h1 l hl
      rcases List.mem_append.mp h2 with h2 | h3
      · exact ih2.2 x h2 l hl
      · rw [List.mem_singleton] at h3
        subst h3
        exact List.mem_append_right _ hl

/-- The splitting tree over `s` remaining variables has fewer than `2 ^ (s + 1)` lines. -/
theorem buildTree_length {n : Nat} (F : CNF n) (C : Clause n) (ω : PartialAssign n)
    (certs : List (Clause n × RUPCert n)) :
    ∀ (P : List (Fin n)) (G : CNF n) (Q : Clause n),
      (buildTree F C ω certs G Q P).length + 1 ≤ 2 ^ (P.length + 1)
  | [], G, Q => by simp [buildTree]
  | p :: P, G, Q => by
      have ih1 := buildTree_length F C ω certs P G (⟨p, true⟩ :: Q)
      have ih2 := buildTree_length F C ω certs P
        (G ++ (buildTree F C ω certs G (⟨p, true⟩ :: Q) P).map SPRLine.clause) (⟨p, false⟩ :: Q)
      rw [buildTree_cons]
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.pow_succ] at ih1 ih2 ⊢
      omega

/-- Every line of the splitting tree has size at most `(|G| + #lines) · (|certs| + 1) + 2`. -/
theorem buildTree_size {n : Nat} (F : CNF n) (C : Clause n) (ω : PartialAssign n)
    (certs : List (Clause n × RUPCert n)) :
    ∀ (P : List (Fin n)) (G : CNF n) (Q : Clause n),
      ∀ x ∈ buildTree F C ω certs G Q P,
        x.size ≤ (G.length + (buildTree F C ω certs G Q P).length) * (certsSize certs + 1) + 2
  | [], G, Q, x, hx => by
      simp only [buildTree, List.mem_singleton] at hx
      subst hx
      have h := sprCerts_size_le F C ω certs G (Q ++ C)
      simp only [SPRLine.size, buildTree, List.length_singleton, Nat.add_mul, Nat.one_mul]
      omega
  | p :: P, G, Q, x, hx => by
      have ih1 := buildTree_size F C ω certs P G (⟨p, true⟩ :: Q)
      have ih2 := buildTree_size F C ω certs P
        (G ++ (buildTree F C ω certs G (⟨p, true⟩ :: Q) P).map SPRLine.clause) (⟨p, false⟩ :: Q)
      rw [buildTree_cons] at hx ⊢
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at ih2 ⊢
      rcases List.mem_append.mp hx with h1 | h2
      · refine Nat.le_trans (ih1 x h1) (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) _)
        omega
      rcases List.mem_append.mp h2 with h2 | h3
      · refine Nat.le_trans (ih2 x h2) (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) _)
        omega
      · rw [List.mem_singleton] at h3
        subst h3
        have := resolveCert_size_le (Q ++ C) (⟨p, true⟩ :: (Q ++ C)) (⟨p, false⟩ :: (Q ++ C))
          ⟨p, true⟩
        simp only [resLine, SPRLine.size]
        omega

/-- **Validity of the splitting tree.** The hypotheses on `Q` and `P` say that the variables of `Q`
together with `P` are exactly the extra variables, `P` has no duplicates, and `P` is disjoint from
the variables of `Q`. -/
theorem buildTree_valid {n : Nat} {F : CNF n} {C : Clause n} {ω : PartialAssign n}
    {certs : List (Clause n × RUPCert n)}
    (hsat : evalClausePartial ω C = some true)
    (hcerts : (reduceCNF ω F).all (fun D' =>
      certs.any (fun p => decide (p.1 = D') && p.2.isValid F (C ++ D'))) = true) :
    ∀ (P : List (Fin n)) (G : CNF n) (Q : Clause n),
      (∀ E ∈ F, E ∈ G) →
      (∀ E ∈ G, (∃ E0 ∈ F, ∀ l ∈ E0, l ∈ E) ∨ ∀ l ∈ C, l ∈ E) →
      (∀ v, (occursInClause v Q = true ∨ v ∈ P) ↔ extraVar C ω v = true) →
      P.Nodup → (∀ v ∈ P, occursInClause v Q = false) →
      sprLinesValid G (buildTree F C ω certs G Q P) = true
  | [], G, Q, hFG, hGF, hQP, _, _ => by
      simp only [buildTree, sprLinesValid, Bool.and_true]
      refine leaf_valid hsat hcerts hFG hGF (fun v => ?_) (fun l hl => List.mem_append_right _ hl)
      have hq : occursInClause v Q = extraVar C ω v := by
        have := hQP v
        simp only [List.not_mem_nil, or_false] at this
        exact Bool.eq_iff_iff.mpr this
      rw [normWitness_isSome]
      simp only [occursInClause, List.any_append] at hq ⊢
      rw [hq]
      simp only [extraVar, occursInClause]
      cases (ω v).isSome <;> cases C.any (fun l => decide (l.var = v)) <;> rfl
  | p :: P, G, Q, hFG, hGF, hQP, hnd, hdisj => by
      obtain ⟨hpP, hndP⟩ := List.nodup_cons.mp hnd
      have hextra : extraVar C ω p = true := (hQP p).mp (Or.inr List.mem_cons_self)
      have hpQ : occursInClause p Q = false := hdisj p List.mem_cons_self
      have hocc : ∀ (b : Bool) (v : Fin n),
          occursInClause v (⟨p, b⟩ :: Q) = (decide (p = v) || occursInClause v Q) := fun _ _ => rfl
      have hQP' : ∀ b : Bool, ∀ v, (occursInClause v (⟨p, b⟩ :: Q) = true ∨ v ∈ P) ↔
          extraVar C ω v = true := by
        intro b v
        rw [← hQP v, hocc, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
        constructor
        · rintro ((rfl | h) | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h
      have hdisj' : ∀ b : Bool, ∀ v ∈ P, occursInClause v (⟨p, b⟩ :: Q) = false := by
        intro b v hv
        rw [hocc, hdisj v (List.mem_cons_of_mem _ hv), Bool.or_false]
        exact decide_eq_false fun h => hpP (h ▸ hv)
      have hcl1 := buildTree_clauses F C ω certs P G (⟨p, true⟩ :: Q)
      have hv1 := buildTree_valid hsat hcerts P G (⟨p, true⟩ :: Q) hFG hGF (hQP' true) hndP
        (hdisj' true)
      let G1 := G ++ (buildTree F C ω certs G (⟨p, true⟩ :: Q) P).map SPRLine.clause
      have hFG1 : ∀ E ∈ F, E ∈ G1 := fun E hE => List.mem_append_left _ (hFG E hE)
      have hGF1 : ∀ E ∈ G1, (∃ E0 ∈ F, ∀ l ∈ E0, l ∈ E) ∨ ∀ l ∈ C, l ∈ E := by
        intro E hE
        rcases List.mem_append.mp hE with h | h
        · exact hGF E h
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
          exact Or.inr (hcl1.2 x hx)
      have hcl2 := buildTree_clauses F C ω certs P G1 (⟨p, false⟩ :: Q)
      have hv2 := buildTree_valid hsat hcerts P G1 (⟨p, false⟩ :: Q) hFG1 hGF1 (hQP' false) hndP
        (hdisj' false)
      rw [buildTree_cons, sprLinesValid_append, sprLinesValid_append]
      simp only [Bool.and_eq_true]
      refine ⟨hv1, hv2, ?_⟩
      simp only [sprLinesValid, resLine, SPRLine.isValid, SPRLine.clause, Bool.and_true]
      obtain ⟨pre1, hpre1⟩ := hcl1.1
      obtain ⟨pre2, hpre2⟩ := hcl2.1
      have hA : (⟨p, true⟩ :: (Q ++ C)) ∈ G1 ++
          (buildTree F C ω certs G1 (⟨p, false⟩ :: Q) P).map SPRLine.clause := by
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        rw [hpre1]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      have hB : (⟨p, false⟩ :: (Q ++ C)) ∈ G1 ++
          (buildTree F C ω certs G1 (⟨p, false⟩ :: Q) P).map SPRLine.clause := by
        refine List.mem_append_right _ ?_
        rw [hpre2]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      refine resolveCert_valid hA hB List.mem_cons_self (fun l hl => List.mem_cons.mp hl)
        (fun l hl => List.mem_cons.mp hl) (fun l hl hlp => ?_)
      rcases List.mem_append.mp hl with hlQ | hlC
      · have : occursInClause p Q = true := List.any_eq_true.mpr ⟨l, hlQ, decide_eq_true hlp⟩
        rw [hpQ] at this
        cases this
      · have : occursInClause p C = true := List.any_eq_true.mpr ⟨l, hlC, decide_eq_true hlp⟩
        simp only [extraVar, this, Bool.not_true, Bool.and_false] at hextra
        cases hextra

/-! ## Section 6: Compiling Lines and Proofs -/

/-- Compile one `PR` line over source formula `F` and target formula `G`: `RUP` lines are copied,
and `PR` lines are replaced by their splitting tree. -/
def compileLine {n : Nat} (F G : CNF n) : PRLine n → List (SPRLine n)
  | .rup C cert => [.rup C cert]
  | .pr C ω certs => buildTree F C ω certs G [] (extraVars C ω)

/-- Compile a list of `PR` lines, threading the source and target formulas. -/
def compileLines {n : Nat} : CNF n → CNF n → List (PRLine n) → List (SPRLine n)
  | _, _, [] => []
  | F, G, l :: ls =>
      compileLine F G l ++
        compileLines (F ++ [l.clause]) (G ++ (compileLine F G l).map SPRLine.clause) ls

/-- A compiled line ends with the original clause. -/
theorem compileLine_last {n : Nat} (F G : CNF n) (l : PRLine n) :
    ∃ pre, (compileLine F G l).map SPRLine.clause = pre ++ [l.clause] := by
  cases l with
  | rup C cert => exact ⟨[], rfl⟩
  | pr C ω certs => exact (buildTree_clauses F C ω certs (extraVars C ω) G []).1

/-- Every clause added by a compiled line contains the original clause. -/
theorem compileLine_contains {n : Nat} (F G : CNF n) (l : PRLine n) :
    ∀ x ∈ compileLine F G l, ∀ m ∈ l.clause, m ∈ x.clause := by
  cases l with
  | rup C cert =>
      intro x hx m hm
      simp only [compileLine, List.mem_singleton] at hx
      subst hx
      exact hm
  | pr C ω certs => exact (buildTree_clauses F C ω certs (extraVars C ω) G []).2

/-- A compiled line has fewer than `2 ^ (discrepancy + 1)` lines. -/
theorem compileLine_length {n : Nat} (F G : CNF n) (l : PRLine n) :
    (compileLine F G l).length + 1 ≤ 2 ^ (prLineDiscrepancy l + 1) := by
  cases l with
  | rup C cert => simp [compileLine, prLineDiscrepancy]
  | pr C ω certs => exact buildTree_length F C ω certs (extraVars C ω) G []

/-- Every line of a compiled line has size at most `(|G| + #lines) · size + 2`. -/
theorem compileLine_size {n : Nat} (F G : CNF n) (l : PRLine n) :
    ∀ x ∈ compileLine F G l, x.size ≤ (G.length + (compileLine F G l).length) * l.size + 2 := by
  cases l with
  | rup C cert =>
      intro x hx
      simp only [compileLine, List.mem_singleton] at hx
      subst hx
      simp only [SPRLine.size, PRLine.size, compileLine, List.length_singleton, Nat.add_mul,
        Nat.one_mul]
      omega
  | pr C ω certs => exact buildTree_size F C ω certs (extraVars C ω) G []

/-- **Validity of a compiled line:** if `l` is valid over `F`, `G ⊇ F`, and every clause of `G` is
subsumed by a clause of `F`, the compiled lines are valid over `G`. -/
theorem compileLine_valid {n : Nat} {F G : CNF n} {l : PRLine n} (hv : l.isValid F = true)
    (hFG : ∀ E ∈ F, E ∈ G) (hGF : ∀ E ∈ G, ∃ E0 ∈ F, ∀ m ∈ E0, m ∈ E) :
    sprLinesValid G (compileLine F G l) = true := by
  cases l with
  | rup C cert =>
      simp only [compileLine, sprLinesValid, SPRLine.isValid, Bool.and_true]
      exact rupCert_mono_cnf hFG hv
  | pr C ω certs =>
      simp only [PRLine.isValid, Bool.and_eq_true] at hv
      refine buildTree_valid (beq_iff_eq.mp hv.1) hv.2 (extraVars C ω) G [] hFG
        (fun E hE => Or.inl (hGF E hE)) (fun v => ?_) (extraVars_nodup C ω) (fun _ _ => rfl)
      rw [mem_extraVars]
      exact ⟨fun h => h.resolve_left (by simp [occursInClause]), Or.inr⟩

/-- **Validity of compiled lines:** compiling a valid `PR` derivation from `F` with a target `G`
satisfying the subsumption invariant gives a valid `SPR` derivation from `G`. -/
theorem compileLines_valid {n : Nat} :
    ∀ (ls : List (PRLine n)) (F G : CNF n), prLinesValid F ls = true →
      (∀ E ∈ F, E ∈ G) → (∀ E ∈ G, ∃ E0 ∈ F, ∀ m ∈ E0, m ∈ E) →
      sprLinesValid G (compileLines F G ls) = true
  | [], _, _, _, _, _ => rfl
  | l :: ls, F, G, hv, hFG, hGF => by
      simp only [prLinesValid, Bool.and_eq_true] at hv
      simp only [compileLines]
      rw [sprLinesValid_append, compileLine_valid hv.1 hFG hGF, Bool.true_and]
      refine compileLines_valid ls _ _ hv.2 (fun E hE => ?_) (fun E hE => ?_)
      · rcases List.mem_append.mp hE with h | h
        · exact List.mem_append_left _ (hFG E h)
        · rw [List.mem_singleton] at h
          subst h
          obtain ⟨pre, hpre⟩ := compileLine_last F G l
          refine List.mem_append_right _ ?_
          rw [hpre]
          exact List.mem_append_right _ (List.mem_singleton_self _)
      · rcases List.mem_append.mp hE with h | h
        · obtain ⟨E0, hE0, hsub⟩ := hGF E h
          exact ⟨E0, List.mem_append_left _ hE0, hsub⟩
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
          exact ⟨l.clause, List.mem_append_right _ (List.mem_singleton_self _),
            compileLine_contains F G l x hx⟩

/-- Compiled lines end with the clause the original lines end with. -/
theorem compileLines_last {n : Nat} :
    ∀ (ls : List (PRLine n)) (F G : CNF n) (c : Clause n),
      (ls.map PRLine.clause).getLast? = some c →
      ((compileLines F G ls).map SPRLine.clause).getLast? = some c
  | [], _, _, _, h => by simp at h
  | [l], F, G, c, h => by
      simp only [List.map_cons, List.map_nil, List.getLast?_singleton, Option.some.injEq] at h
      subst h
      obtain ⟨pre, hpre⟩ := compileLine_last F G l
      simp only [compileLines, List.append_nil, hpre, List.getLast?_append, List.getLast?_singleton,
        Option.some_or]
  | l :: l2 :: ls, F, G, c, h => by
      have ih := compileLines_last (l2 :: ls) (F ++ [l.clause])
        (G ++ (compileLine F G l).map SPRLine.clause) c
        (by simpa only [List.map_cons, List.getLast?_cons_cons] using h)
      rw [compileLines, List.map_append, List.getLast?_append, ih, Option.some_or]

/-- Number of compiled lines when every discrepancy is at most `δ`. -/
theorem compileLines_length {n : Nat} (δ : Nat) :
    ∀ (ls : List (PRLine n)) (F G : CNF n), (∀ l ∈ ls, prLineDiscrepancy l ≤ δ) →
      (compileLines F G ls).length ≤ ls.length * 2 ^ (δ + 1)
  | [], _, _, _ => by simp [compileLines]
  | l :: ls, F, G, h => by
      have ih := compileLines_length δ ls (F ++ [l.clause])
        (G ++ (compileLine F G l).map SPRLine.clause) (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))
      have h1 := compileLine_length F G l
      have h2 : 2 ^ (prLineDiscrepancy l + 1) ≤ 2 ^ (δ + 1) :=
        Nat.pow_le_pow_right (by omega) (by have := h l List.mem_cons_self; omega)
      simp only [compileLines, List.length_append, List.length_cons, Nat.succ_mul]
      omega

/-- Size of each compiled line, given a bound `T` on the final target length and a bound `Lmax` on
the original line sizes. -/
theorem compileLines_size {n : Nat} (δ Lmax T : Nat) :
    ∀ (ls : List (PRLine n)) (F G : CNF n),
      (∀ l ∈ ls, prLineDiscrepancy l ≤ δ ∧ l.size ≤ Lmax) →
      G.length + ls.length * 2 ^ (δ + 1) ≤ T →
      ∀ x ∈ compileLines F G ls, x.size ≤ T * Lmax + 2
  | [], _, _, _, _, x, hx => by simp [compileLines] at hx
  | l :: ls, F, G, h, hT, x, hx => by
      have hl := h l List.mem_cons_self
      have h1 := compileLine_length F G l
      have h2 : 2 ^ (prLineDiscrepancy l + 1) ≤ 2 ^ (δ + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      simp only [List.length_cons, Nat.succ_mul] at hT
      simp only [compileLines] at hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · refine Nat.le_trans (compileLine_size F G l x hx1) (Nat.add_le_add_right ?_ _)
        exact Nat.mul_le_mul (by omega) hl.2
      · refine compileLines_size δ Lmax T ls _ _ (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))
          ?_ x hx2
        simp only [List.length_append, List.length_map]
        omega

/-! ## Section 7: The Simulation Theorem -/

/-- **Compiler from `PR` to `SPR` refutations (Buss–Thapen Theorem 3.10):** replaces each `PR`
inference by its splitting tree of `SPR` inferences and resolution steps. The result is a valid
`SPRProof` of the same formula for every input; its size depends exponentially only on the
discrepancy (`prProofToSPRProof_size_le`). -/
def prProofToSPRProof {n : Nat} {cnf : CNF n} (π : PRProof cnf) : SPRProof cnf :=
  have hlast : ((compileLines cnf cnf π.lines).map SPRLine.clause).getLast? = some [] := by
    refine compileLines_last π.lines cnf cnf [] ?_
    rw [List.getLast?_map, List.getLast?_eq_some_getLast π.nonempty]
    exact congrArg some π.last_nil
  have hne : compileLines cnf cnf π.lines ≠ [] := fun h => by
    rw [h] at hlast
    simp at hlast
  { lines := compileLines cnf cnf π.lines
    valid := compileLines_valid π.lines cnf cnf π.valid (fun _ h => h)
      (fun E h => ⟨E, h, fun _ hm => hm⟩)
    nonempty := hne
    last_nil := by
      rw [List.getLast?_map, List.getLast?_eq_some_getLast hne] at hlast
      exact Option.some.inj hlast }

/-- **Explicit size bound for `prProofToSPRProof`:** if every `PR` line has discrepancy at most `δ`,
then with `L = π.lines.length` and `S = π.size`, the `SPR` refutation has size at most
`L · 2^(δ+1) · ((|cnf| + L · 2^(δ+1)) · S + 2)`: at most `2^(δ+1)` new lines per original line,
each with at most one certificate (of size at most `S`) per clause of the current formula. -/
theorem prProofToSPRProof_size_le {n : Nat} {cnf : CNF n} (π : PRProof cnf) (δ : Nat)
    (h : ∀ l ∈ π.lines, prLineDiscrepancy l ≤ δ) :
    (prProofToSPRProof π).size ≤ π.lines.length * 2 ^ (δ + 1) *
      ((cnf.length + π.lines.length * 2 ^ (δ + 1)) * π.size + 2) := by
  have hmem : ∀ l ∈ π.lines, l.size ≤ π.size := fun l hl => by
    rw [prProof_size_eq_sum]
    exact le_sum_of_mem PRLine.size hl
  have hsz := compileLines_size δ π.size (cnf.length + π.lines.length * 2 ^ (δ + 1)) π.lines cnf cnf
    (fun l hl => ⟨h l hl, hmem l hl⟩) (Nat.le_refl _)
  have hlen := compileLines_length δ π.lines cnf cnf h
  rw [sprProof_size_eq_sum]
  exact Nat.le_trans (sum_le_length_mul _ _ _ hsz) (Nat.mul_le_mul_right _ hlen)

/-- **Buss–Thapen Theorem 3.10 (deletion-free, without new variables):** a `PR` refutation of `cnf`
in which every `PR` inference has discrepancy at most `δ` yields an `SPR` refutation of `cnf` over
the same variables of size at most `(2 ^ δ) ^ 2 * (π.size + cnfSize cnf + n + 2) ^ 5`. The paper's
`O(2^δ S)` counts clauses only; this `size` counts `RUP` certificate steps, and each `SPR` line
certifies every clause of the growing formula, which accounts for the polynomial factor. -/
theorem prProof_to_sprProof_discrepancy {n : Nat} {cnf : CNF n} (π : PRProof cnf) (δ : Nat)
    (h : ∀ l ∈ π.lines, prLineDiscrepancy l ≤ δ) :
    ∃ π' : SPRProof cnf, π'.size ≤ (2 ^ δ) ^ 2 * (π.size + cnfSize cnf + n + 2) ^ 5 := by
  refine ⟨prProofToSPRProof π, Nat.le_trans (prProofToSPRProof_size_le π δ h) ?_⟩
  have hL : π.lines.length ≤ π.size := by
    rw [prProof_size_eq_sum]
    exact length_le_sum PRLine.size prLine_size_pos π.lines
  have hS : 1 ≤ π.size := by
    have : 1 ≤ π.lines.length := List.length_pos_iff.mpr π.nonempty
    omega
  have hN : cnf.length ≤ cnfSize cnf := cnf_length_le_cnfSize cnf
  have hD : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
  have hK : 2 ^ (δ + 1) = 2 * 2 ^ δ := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hK]
  generalize 2 ^ δ = D at hD ⊢
  generalize π.size = S at hL hS ⊢
  generalize π.lines.length = L at hL ⊢
  generalize cnfSize cnf = N' at hN ⊢
  generalize cnf.length = N at hN ⊢
  set X := S + N' + n + 2 with hX
  have hX3 : 3 ≤ X := by omega
  have hLX : L ≤ X := by omega
  have hSX : S ≤ X := by omega
  have h1 : N + L * (2 * D) ≤ 2 * D * X := by nlinarith
  have h2a : (N + L * (2 * D)) * S ≤ 2 * D * X * X := Nat.mul_le_mul h1 hSX
  have h2b : 2 ≤ 2 * D * X * X := by
    have hX1 : 1 ≤ X := by omega
    have h3' : 1 * 1 ≤ D * X := Nat.mul_le_mul hD hX1
    have h3'' : 1 * 1 * 1 ≤ D * X * X := Nat.mul_le_mul h3' hX1
    have h3 : 1 ≤ D * X * X := h3''
    have h4 : 2 * D * X * X = 2 * (D * X * X) := by ring
    omega
  have h2 : (N + L * (2 * D)) * S + 2 ≤ 4 * D * X ^ 2 := by
    have : 4 * D * X ^ 2 = 2 * D * X * X + 2 * D * X * X := by ring
    rw [this]
    exact Nat.add_le_add h2a h2b
  calc L * (2 * D) * ((N + L * (2 * D)) * S + 2)
      ≤ X * (2 * D) * (4 * D * X ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hLX) h2
    _ = 8 * D ^ 2 * X ^ 3 := by ring
    _ ≤ X ^ 2 * D ^ 2 * X ^ 3 := by
        have : 8 ≤ X ^ 2 := by nlinarith
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
    _ = D ^ 2 * X ^ 5 := by ring

end PNP.BussThapen.Discrepancy
