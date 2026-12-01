/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE for details.
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import PNP.ParisWilkieWoodsHalvingCompiler

/-!
# Quasi-Polynomial `Res(polylog n)` Upper Bound Compiler Core (`WPHP_{2n, n}`)

Internal proof engine backing the `Res(polylog n)` upper bound in
`PNP.QuasiPolyAC0FregeAndResPolylogWPHP`:

## External Prior-Art Attribution

- External open-source formalizations such as `cslib-community/cslib-frontier`
  (`CslibFrontier/Logics/Propositional/Pigeonhole/Variants.lean`,
  `CslibFrontier/Logics/Propositional/Algebraic/FunctionalPigeonhole.lean`) and
  `open-goat/pequalnp-proofs` (`ProofComplexity/Helpers/WeakPhpBase.lean`,
  `ProofComplexity/Helpers/SmallPhpLin.lean`) formalize PHP variants, basic weak-PHP base clauses,
  and small linear/semantic PHP bounds in Lean 4 / Mathlib.
- All proof-complexity compilers in this module—specifically the generalized base conflict-witness
  cut engine (`resK_cut_t1_loopGen`, `resK_cut_m1_loopGen`), the iterative `iterDoubleSqRel`
  `Res(polylog n)` totality builder (`buildIterDoubleSqTotAll`), the generalized recursive
  halving compiler (`solveHalvingGen`), and the resulting quasi-polynomial
  `Res((ceilLog2 n + 2) ^ 2)` refutation `wphp2n_resPolylog_refutation` of
  `wphpSurplusCNF (2 * n) n`—are new formalizations built on
  `PNP.ParisWilkieWoodsHalvingCompiler`, `PNP.ParisWilkieWoodsHalvingCore`, and
  `PNP.WeakPigeonholeCompositionCore`.

## Main Components

1. **Conflict Witness & Generalized Resolution Elimination (`findConflictPairGen`,
   `resK_cut_m1_loopGen`):** generalizes `WPHP` base conflict detection and resolution elimination to
   arbitrary pigeon domain `M`.
2. **`iterDoubleSqRel` Totality & Generalized Halving (`composeBaseTot`, `solveHalvingGen`):**
   compiles `iterDoubleSqRel` into `Res((ceilLog2 n + 2) ^ 2)` and runs generalized PWW halving
   with additive width `W₀ = ceilLog2 n + 1` per recursion level.
3. **`wphp2n_resPolylog_refutation`:** for every `n ≥ 2`, constructs a sound
   `ResKProof ((ceilLog2 n + 2) ^ 2) (wphpSurplusCNF (2 * n) n)` of symbol size
   `≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3)`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.QuasiPolyAC0FregeAndResPolylogWPHPCore

open PNP.PigeonholeTreeResolution
open PNP.FiniteSearch
open PNP.AC02FregeWRPBarrier
open PNP.ResKCoreAndHierarchy
open PNP.WeakPigeonholeComposition
open PNP.ParisWilkieWoodsHalvingCore
open PNP.ParisWilkieWoodsHalvingCompiler
open PNP.BussPudlakLiarGame

/-! ## Section 1: Quasi-Polynomial `Res((ceilLog2 n + 2)^2)` Refutation of `WPHP_{2n, n}` -/

private theorem qpw_two_pow_mul_eq {a b : Nat} (h : a + 1 = b) : 2 ^ b = 2 * 2 ^ a := by
  subst h; rw [Nat.pow_succ, Nat.mul_comm]

private theorem qpw_two_pow_add_self_eq {a b : Nat} (h : a + 1 = b) :
    2 ^ a + 2 ^ a = 2 ^ b := by
  rw [← Nat.two_mul, qpw_two_pow_mul_eq h]

private theorem qpw_termSubBool_self {N : Nat} (t : ResKTerm N) :
    termSubBool t t = true :=
  (termSubBool_eq_true_iff (s := t) (t := t)).mpr fun _ h => h

private theorem qpw_isKDNF_append {N k : Nat} {F G : ResKDNF N}
    (hF : isKDNF k F = true) (hG : isKDNF k G = true) :
    isKDNF k (F ++ G) = true := by
  refine isKDNF_eq_true_iff.mpr fun t ht => ?_
  rcases List.mem_append.mp ht with h | h
  · exact isKDNF_eq_true_iff.mp hF t h
  · exact isKDNF_eq_true_iff.mp hG t h

private theorem qpw_posDNFRelTotResK_eq {N A B : Nat} (R : PosDNFRel N A B) (u : Fin A) :
    posDNFRelTotResK R u = posDNFToResK ((List.finRange B).flatMap (R u)) := by
  dsimp only [posDNFRelTotResK, posDNFToResK]
  induction (List.finRange B) with
  | nil => rfl
  | cons v vs ih => rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih]

private theorem qpw_div_lt_of_lt_mul {v M n : Nat} (hv : v < M * n) : v / n < M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hv
  · exact (Nat.div_lt_iff_lt_mul hn).mpr hv

/-- Decode variable `v : Fin (M * n)` into pigeon index `Fin M`. -/
def decodePigeonGen {M n : Nat} (v : Fin (M * n)) : Fin M :=
  ⟨v.val / n, qpw_div_lt_of_lt_mul v.isLt⟩

/-- Decode variable `v : Fin (M * n)` into hole index `Fin n`. -/
def decodeHoleGen {M n : Nat} (hn : 0 < n) (v : Fin (M * n)) : Fin n :=
  ⟨v.val % n, Nat.mod_lt _ hn⟩

/-- Round-trip identity `wphpVar M n (decodePigeonGen v) (decodeHoleGen hn v) = v`. -/
theorem wphpVar_decodeGen {M n : Nat} (hn : 0 < n) (v : Fin (M * n)) :
    wphpVar M n (decodePigeonGen v) (decodeHoleGen hn v) = v := by
  apply Fin.ext
  dsimp only [wphpVar, PNP.ParallelKtAndWeakProofBarrier.weakPhpVar,
    decodePigeonGen, decodeHoleGen]
  rw [Nat.mul_comm _ n]
  exact Nat.div_add_mod v.val n

/-- Decode pigeon coordinate of `wphpVar M n p q`. -/
theorem decodePigeonGen_wphpVar {M n : Nat} (hn : 0 < n) (p : Fin M) (q : Fin n) :
    decodePigeonGen (wphpVar M n p q) = p := by
  apply Fin.ext
  dsimp only [decodePigeonGen, wphpVar, PNP.ParallelKtAndWeakProofBarrier.weakPhpVar]
  have h : (p.val * n + q.val) / n = p.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt q.isLt,
      Nat.zero_add]
  exact h

/-- Decode hole coordinate of `wphpVar M n p q`. -/
theorem decodeHoleGen_wphpVar {M n : Nat} (hn : 0 < n) (p : Fin M) (q : Fin n) :
    decodeHoleGen hn (wphpVar M n p q) = q := by
  apply Fin.ext
  dsimp only [decodeHoleGen, wphpVar, PNP.ParallelKtAndWeakProofBarrier.weakPhpVar]
  have h : (p.val * n + q.val) % n = q.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.isLt]
  exact h

private def findConflictElemGen {M n : Nat} (hn : 0 < n) (v u : Fin (M * n)) :
    Option (Fin M × Fin M × Fin n) :=
  let p := decodePigeonGen v
  let q := decodeHoleGen hn v
  let p' := decodePigeonGen u
  let q' := decodeHoleGen hn u
  if q = q' ∧ p ≠ p' then some (p, p', q) else none

private def findConflictAuxGen {M n : Nat} (hn : 0 < n) (t₁ t₂ : PosConj (M * n)) :
    List (Fin M × Fin M × Fin n) :=
  t₁.filterMap fun v => t₂.findSome? (findConflictElemGen hn v)

/-- Decidable search for a conflicting base-variable triple `(p₁, p₂, q)` (`p₁ ≠ p₂ : Fin M`)
appearing in `t₁` and `t₂` respectively. -/
def findConflictPairGen {M n : Nat} (hn : 0 < n) (t₁ t₂ : PosConj (M * n)) :
    Option (Fin M × Fin M × Fin n) :=
  (findConflictAuxGen hn t₁ t₂).head?

private theorem qpw_findSome?_ne_none {α β : Type _} (f : α → Option β) :
    ∀ (xs : List α) {x : α}, x ∈ xs → (f x).isSome = true → xs.findSome? f ≠ none
  | [], _, hx, _ => nomatch hx
  | y :: ys, x, hx, hfx => by
      dsimp only [List.findSome?]
      cases hfy : f y with
      | some b => intro hc; cases hc
      | none =>
          rcases List.mem_cons.mp hx with rfl | hx'
          · rw [hfy] at hfx; cases hfx
          · exact qpw_findSome?_ne_none f ys hx' hfx

private theorem qpw_mem_of_findSome? {α β : Type _} (f : α → Option β) :
    ∀ (xs : List α) {b : β}, xs.findSome? f = some b → ∃ x ∈ xs, f x = some b
  | [], _, h => by cases h
  | y :: ys, b, h => by
      dsimp only [List.findSome?] at h
      cases hfy : f y with
      | some b' => rw [hfy] at h; cases h; exact ⟨y, List.mem_cons_self, hfy⟩
      | none =>
          rw [hfy] at h
          obtain ⟨x, hx, hfx⟩ := qpw_mem_of_findSome? f ys h
          exact ⟨x, List.mem_cons_of_mem y hx, hfx⟩

/-- Soundness of `findConflictPairGen`: returns `some` whenever a conflicting base pair exists. -/
theorem findConflictPairGen_some {M n : Nat} (hn : 0 < n) (t₁ t₂ : PosConj (M * n))
    (hex : ∃ (p₁ p₂ : Fin M) (q : Fin n),
      p₁ ≠ p₂ ∧ wphpVar M n p₁ q ∈ t₁ ∧ wphpVar M n p₂ q ∈ t₂) :
    ∃ res, findConflictPairGen hn t₁ t₂ = some res := by
  dsimp only [findConflictPairGen]
  have hne : findConflictAuxGen hn t₁ t₂ ≠ [] := by
    intro hnil
    obtain ⟨p₁, p₂, q, hpne, hp1, hp2⟩ := hex
    have hfx : (findConflictElemGen hn (wphpVar M n p₁ q) (wphpVar M n p₂ q)).isSome = true := by
      dsimp only [findConflictElemGen]
      rw [decodeHoleGen_wphpVar hn p₁ q, decodeHoleGen_wphpVar hn p₂ q,
        decodePigeonGen_wphpVar hn p₁ q, decodePigeonGen_wphpVar hn p₂ q]
      split
      · rfl
      · rename_i hneg; exact absurd ⟨rfl, hpne⟩ hneg
    have h2 : t₂.findSome? (findConflictElemGen hn (wphpVar M n p₁ q)) ≠ none :=
      qpw_findSome?_ne_none (findConflictElemGen hn (wphpVar M n p₁ q)) t₂ hp2 hfx
    cases hfs : t₂.findSome? (findConflictElemGen hn (wphpVar M n p₁ q)) with
    | none => exact absurd hfs h2
    | some r =>
        have hr : r ∈ findConflictAuxGen hn t₁ t₂ :=
          List.mem_filterMap.mpr ⟨wphpVar M n p₁ q, hp1, hfs⟩
        rw [hnil] at hr; cases hr
  cases hxs : findConflictAuxGen hn t₁ t₂ with
  | nil => exact absurd hxs hne
  | cons res _ => exact ⟨res, rfl⟩

/-- Specification of `findConflictPairGen` when returning `some (p₁, p₂, q)`. -/
theorem findConflictPairGen_spec {M n : Nat} (hn : 0 < n) (t₁ t₂ : PosConj (M * n))
    (p₁ p₂ : Fin M) (q : Fin n)
    (heq : findConflictPairGen hn t₁ t₂ = some (p₁, p₂, q)) :
    p₁ ≠ p₂ ∧ wphpVar M n p₁ q ∈ t₁ ∧ wphpVar M n p₂ q ∈ t₂ := by
  dsimp only [findConflictPairGen] at heq
  cases hxs : findConflictAuxGen hn t₁ t₂ with
  | nil => rw [hxs] at heq; cases heq
  | cons res _ =>
      rw [hxs] at heq
      injection heq with hres
      have hrm : (p₁, p₂, q) ∈ findConflictAuxGen hn t₁ t₂ := by
        rw [hxs, ← hres]; exact List.mem_cons_self
      obtain ⟨v, hv1, hfs⟩ := List.mem_filterMap.mp hrm
      obtain ⟨u, hu2, hu_eq⟩ := qpw_mem_of_findSome? (findConflictElemGen hn v) t₂ hfs
      dsimp only [findConflictElemGen] at hu_eq
      split at hu_eq
      · rename_i hcond
        injection hu_eq with htuple
        have hp1e : decodePigeonGen v = p₁ := congrArg Prod.fst htuple
        have hp2e : decodePigeonGen u = p₂ := congrArg (fun x => x.2.1) htuple
        have hqe : decodeHoleGen hn v = q := congrArg (fun x => x.2.2) htuple
        refine ⟨hp1e ▸ hp2e ▸ hcond.2, ?_, ?_⟩
        · rw [← hp1e, ← hqe, wphpVar_decodeGen hn v]; exact hv1
        · rw [← hp2e, ← hqe, hcond.1, wphpVar_decodeGen hn u]; exact hu2
      · cases hu_eq

/-- Generalized conflict-witness invariant over base `wphpSurplusCNF M n` variables. -/
def HasConflictWitnessGen {M n m : Nat} (h : Fin n → Fin m → PosDNF (M * n)) : Prop :=
  ∀ {u₁ u₂ : Fin n}, u₁ ≠ u₂ → ∀ (j : Fin m),
    ∀ t₁ ∈ h u₁ j, ∀ t₂ ∈ h u₂ j,
      ∃ (p₁ p₂ : Fin M) (q : Fin n),
        p₁ ≠ p₂ ∧ wphpVar M n p₁ q ∈ t₁ ∧ wphpVar M n p₂ q ∈ t₂

/-- Generalized indexed extension builder over an arbitrary `CNF N`. -/
structure ResKIndexedExt {k N : Nat} {cnf : CNF N} {I : Type}
    (b : ResKBuilder k cnf) (P : ResKBuilder k cnf → (I → Nat) → Prop)
    (maxLen maxSym : Nat) where
  -- Extended builder after pushing `ext`.
  builder : ResKBuilder k cnf
  -- Newly appended `Res(k)` inference steps.
  ext : List (ResKStep N)
  -- Index map naming each derived hypothesis line in `builder`.
  idxOut : I → Nat
  -- Trace extension invariant `builder.steps = b.steps ++ ext`.
  steps_eq : builder.steps = b.steps ++ ext
  -- Step count upper bound on `ext`.
  ext_len : ext.length ≤ maxLen
  -- Symbol size upper bound on `ext`.
  ext_sym : resKStepsSymbolSize ext ≤ maxSym
  -- Target property satisfied by `builder` and `idxOut`.
  prop : P builder idxOut

/-- Lift any previously derived line `b.derived[i]? = some G` across a `ResKIndexedExt`. -/
theorem ResKIndexedExt.liftIdx {k N : Nat} {cnf : CNF N} {I : Type}
    {b : ResKBuilder k cnf} {P : ResKBuilder k cnf → (I → Nat) → Prop}
    {maxLen maxSym i : Nat} {G : ResKDNF N}
    (r : ResKIndexedExt b P maxLen maxSym) (h : b.derived[i]? = some G) :
    r.builder.derived[i]? = some G := by
  have hi : i < b.derived.length := by
    by_contra hge
    have := List.getElem?_eq_none (Nat.le_of_not_lt hge)
    rw [this] at h; cases h
  dsimp only [ResKBuilder.derived] at h ⊢
  rw [r.steps_eq, List.map_append, List.getElem?_append_left (by simpa [ResKBuilder.derived] using hi)]
  exact h

/-- Derive `[[⟨wphpVar M n p₁ q, false⟩], [⟨wphpVar M n p₂ q, false⟩]]` in `wphpSurplusCNF M n`
in `≤ 2` steps (`≤ 10` symbols) for any `p₁ ≠ p₂ : Fin M`. -/
def resK_baseInjLitPairGen {M n k : Nat} (hk : 1 ≤ k)
    (b : ResKBuilder k (wphpSurplusCNF M n))
    {p₁ p₂ : Fin M} (hne : p₁ ≠ p₂) (q : Fin n) :
    ResKExt b [[⟨wphpVar M n p₁ q, false⟩], [⟨wphpVar M n p₂ q, false⟩]] 2 10 := by
  let target : ResKDNF (M * n) :=
    [[⟨wphpVar M n p₁ q, false⟩], [⟨wphpVar M n p₂ q, false⟩]]
  have htk : isKDNF k target = true := by
    apply isKDNF_eq_true_iff.mpr
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht2
    · exact hk
    · obtain rfl := List.mem_singleton.mp ht2; exact hk
  have hsym : dnfSize target ≤ 5 := by
    simp only [target, dnfSize, termSize, List.length_cons, List.length_nil]; omega
  by_cases hlt : p₁.val < p₂.val
  · let st : ResKStep (M * n) := .axiomClause (wphpInjectivityClause M n p₁ p₂ q)
    have hsv : st.isValid k (wphpSurplusCNF M n) b.derived = true := by
      simp only [st, ResKStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hk, wphpInjectivityClause_mem hlt q⟩
    let r0 := ResKExt.ofPush b st hsv
    have hder : r0.builder.derived[r0.idx]? = some target := r0.derived_eq
    have hsz0 : resKStepsSymbolSize r0.ext ≤ 10 := by
      have h1 : dnfSize st.dnf ≤ 5 := by change dnfSize target ≤ 5; exact hsym
      exact Nat.le_trans r0.ext_sym (by omega)
    exact
      { builder := r0.builder
        idx := r0.idx
        ext := r0.ext
        steps_eq := r0.steps_eq
        derived_eq := hder
        ext_len := Nat.le_trans r0.ext_len (by decide)
        ext_sym := hsz0 }
  · have hgt : p₂.val < p₁.val := by
      have hne_val : p₁.val ≠ p₂.val := fun h => hne (Fin.ext h)
      omega
    let st1 : ResKStep (M * n) := .axiomClause (wphpInjectivityClause M n p₂ p₁ q)
    have hsv1 : st1.isValid k (wphpSurplusCNF M n) b.derived = true := by
      simp only [st1, ResKStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hk, wphpInjectivityClause_mem hgt q⟩
    let r1 := ResKExt.ofPush b st1 hsv1
    have hst1 : st1.dnf =
        [[⟨wphpVar M n p₂ q, false⟩], [⟨wphpVar M n p₁ q, false⟩]] := rfl
    let st2 : ResKStep (M * n) := .weaken r1.idx target
    have hsv2 : st2.isValid k (wphpSurplusCNF M n) r1.builder.derived = true := by
      dsimp only [st2, ResKStep.isValid]
      rw [r1.derived_eq, hst1]
      simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
      refine ⟨htk, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht2
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, qpw_termSubBool_self _⟩
      · obtain rfl := List.mem_singleton.mp ht2
        exact ⟨_, List.mem_cons_self, qpw_termSubBool_self _⟩
    have hsz2 : resKStepsSymbolSize (r1.ext ++ [st2]) ≤ 10 := by
      rw [WeakPigeonholeComposition.resKStepsSymbolSize_append, resKStepsSymbolSize_singleton]
      have h1 : dnfSize st1.dnf ≤ 5 := by
        rw [hst1]
        simp only [dnfSize, termSize, List.length_cons, List.length_nil]
        omega
      have h2 : dnfSize st2.dnf ≤ 5 := hsym
      have := r1.ext_sym
      omega
    exact (r1.chain (ResKExt.ofPush r1.builder st2 hsv2)).relax (by omega) hsz2

/-- Cut `rest₂` against `t₁` over `wphpSurplusCNF M n`, yielding `(t₁.map neg) ++ side`. -/
def resK_cut_t1_loopGen {M n k W S : Nat}
    (hk : 1 ≤ k) (hn : 0 < n) (hW : W ≤ k)
    (t₁ : PosConj (M * n)) (ht1w : t₁.length ≤ W) (side : ResKDNF (M * n))
    (hside : isKDNF k side = true) (hS : dnfSize side ≤ S) :
    ∀ (rest₂ : PosDNF (M * n)),
      (∀ t₂ ∈ rest₂, t₂.length ≤ W) →
      (∀ t₂ ∈ rest₂, ∃ p₁ p₂ q, p₁ ≠ p₂ ∧ wphpVar M n p₁ q ∈ t₁ ∧ wphpVar M n p₂ q ∈ t₂) →
      ∀ (b : ResKBuilder k (wphpSurplusCNF M n)) (curIdx : Nat),
        b.derived[curIdx]? = some (posDNFToResK rest₂ ++ ((t₁.map fun v => [⟨v, false⟩]) ++ side)) →
        ResKExt b ((t₁.map fun v => [⟨v, false⟩]) ++ side) (3 * rest₂.length)
          (rest₂.length * (rest₂.length * (W + 1) + 2 * W + S + 18))
  | [], _, _, b, curIdx, hcur =>
      have hcur' : b.derived[curIdx]? = some ((t₁.map fun v => [⟨v, false⟩]) ++ side) := by
        simpa [posDNFToResK] using hcur
      { builder := b
        idx := curIdx
        ext := []
        steps_eq := (List.append_nil _).symm
        derived_eq := hcur'
        ext_len := by simp
        ext_sym := Nat.zero_le _ }
  | t₂ :: rest₂, hw2, hcw2, b, curIdx, hcur =>
      match hfc : findConflictPairGen hn t₁ t₂ with
      | none =>
          False.elim (by
            obtain ⟨res, hsome⟩ := findConflictPairGen_some hn t₁ t₂ (hcw2 t₂ List.mem_cons_self)
            rw [hfc] at hsome; cases hsome)
      | some (p₁, p₂, q) =>
          have hspec := findConflictPairGen_spec hn t₁ t₂ p₁ p₂ q hfc
          let r_inj := resK_baseInjLitPairGen hk b hspec.1 q
          let nextTarget := posDNFToResK rest₂ ++ ((t₁.map fun v => [⟨v, false⟩]) ++ side)
          let st : ResKStep (M * n) :=
            .cut curIdx r_inj.idx (posConjToTerm t₂) nextTarget
          have hrest_k : isKDNF k (posDNFToResK rest₂) = true :=
            isKDNF_posDNFToResK rest₂ fun x hx =>
              Nat.le_trans (hw2 x (List.mem_cons_of_mem t₂ hx)) hW
          have hneg_k : isKDNF k (t₁.map fun v => [⟨v, false⟩]) = true := isKDNF_negLitMap hk t₁
          have hnext_k : isKDNF k nextTarget = true :=
            qpw_isKDNF_append hrest_k (qpw_isKDNF_append hneg_k hside)
          have ht2w : (posConjToTerm t₂).length ≤ k := by
            rw [posConjToTerm_length]
            exact Nat.le_trans (hw2 t₂ List.mem_cons_self) hW
          have hsv : st.isValid k (wphpSurplusCNF M n) r_inj.builder.derived = true := by
            dsimp only [st, ResKStep.isValid]
            rw [r_inj.liftIdx hcur, r_inj.derived_eq]
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
              List.any_eq_true]
            refine ⟨⟨⟨hnext_k, ht2w⟩, fun s₁ hs₁ => ?_⟩, fun s₂ hs₂ => ?_⟩
            · dsimp only [posDNFToResK, List.map_cons, List.cons_append] at hs₁
              rcases List.mem_cons.mp hs₁ with rfl | hrest
              · exact Or.inl rfl
              · exact Or.inr hrest
            · rcases List.mem_cons.mp hs₂ with rfl | hs2'
              · exact Or.inr (List.mem_append_right _ (List.mem_append_left _
                  (List.mem_map.mpr ⟨wphpVar M n p₁ q, hspec.2.1, rfl⟩)))
              · obtain rfl := List.mem_singleton.mp hs2'
                exact Or.inl ⟨⟨wphpVar M n p₂ q, true⟩,
                  List.mem_map_of_mem hspec.2.2, rfl⟩
          have hsym_st : dnfSize st.dnf ≤ rest₂.length * (W + 1) + 2 * W + S + 8 := by
            dsimp only [st, ResKStep.dnf, nextTarget]
            have h1 := pww_dnfSize_append_le (posDNFToResK rest₂)
              ((t₁.map fun v => [⟨v, false⟩]) ++ side)
            have h2 := dnfSize_posDNFToResK_le rest₂ fun x hx =>
              hw2 x (List.mem_cons_of_mem t₂ hx)
            have h3 := pww_dnfSize_append_le (t₁.map fun v => [⟨v, false⟩]) side
            have h4 := dnfSize_negLitMap_le t₁
            omega
          let r_cut : ResKExt r_inj.builder nextTarget 1 (rest₂.length * (W + 1) + 2 * W + S + 8) :=
            (ResKExt.ofPush r_inj.builder st hsv).relax (Nat.le_refl 1) hsym_st
          let r_step := r_inj.chain r_cut
          let r_rest := resK_cut_t1_loopGen hk hn hW t₁ ht1w side hside hS rest₂
            (fun x hx => hw2 x (List.mem_cons_of_mem t₂ hx))
            (fun x hx => hcw2 x (List.mem_cons_of_mem t₂ hx))
            r_step.builder r_step.idx r_step.derived_eq
          have h10 : 10 + (rest₂.length * (W + 1) + 2 * W + S + 8) ≤
              (rest₂.length + 1) * (W + 1) + 2 * W + S + 18 := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have h11 : rest₂.length * (rest₂.length * (W + 1) + 2 * W + S + 18) ≤
              rest₂.length * ((rest₂.length + 1) * (W + 1) + 2 * W + S + 18) :=
            Nat.mul_le_mul_left rest₂.length (by rw [Nat.add_mul, Nat.one_mul]; omega)
          (r_step.chain r_rest).relax (by dsimp only [List.length_cons]; omega) (by
            dsimp only [List.length_cons]
            rw [Nat.add_mul (rest₂.length) 1 ((rest₂.length + 1) * (W + 1) + 2 * W + S + 18),
              Nat.one_mul]
            exact Nat.le_trans (Nat.add_le_add h10 h11) (Nat.le_of_eq (Nat.add_comm _ _)))

/-- Base `m = 1` resolution elimination over `wphpSurplusCNF M n`. -/
def resK_cut_m1_loopGen {M n k W L₂ S : Nat}
    (hk : 1 ≤ k) (hn : 0 < n) (hW : W ≤ k)
    (ts₂ : PosDNF (M * n)) (hw2 : ∀ t₂ ∈ ts₂, t₂.length ≤ W) (hL2 : ts₂.length ≤ L₂)
    (side : ResKDNF (M * n)) (hside : isKDNF k side = true) (hS : dnfSize side ≤ S) :
    ∀ (rest₁ : PosDNF (M * n)),
      (∀ t₁ ∈ rest₁, t₁.length ≤ W) →
      (∀ t₁ ∈ rest₁, ∀ t₂ ∈ ts₂,
        ∃ p₁ p₂ q, p₁ ≠ p₂ ∧ wphpVar M n p₁ q ∈ t₁ ∧ wphpVar M n p₂ q ∈ t₂) →
      ∀ (b : ResKBuilder k (wphpSurplusCNF M n)) (curIdx idx1 : Nat),
        b.derived[curIdx]? = some (posDNFToResK rest₁ ++ side) →
        b.derived[idx1]? = some (posDNFToResK ts₂ ++ side) →
        ResKExt b side (rest₁.length * (3 * L₂ + 2))
          (rest₁.length * ((L₂ + 2) * ((rest₁.length + L₂) * (W + 1) + 2 * W + S + 20)))
  | [], _, _, b, curIdx, _, hcur, _ =>
      have hcur' : b.derived[curIdx]? = some side := by simpa [posDNFToResK] using hcur
      { builder := b
        idx := curIdx
        ext := []
        steps_eq := (List.append_nil _).symm
        derived_eq := hcur'
        ext_len := by simp
        ext_sym := Nat.zero_le _ }
  | t₁ :: rest₁, hw1, hcw1, b, curIdx, idx1, hcur, hidx1 =>
      have ht1w : t₁.length ≤ W := hw1 t₁ List.mem_cons_self
      let negT := t₁.map fun v => [⟨v, false⟩]
      let prepTarget := posDNFToResK ts₂ ++ (negT ++ side)
      let stPrep : ResKStep (M * n) := .weaken idx1 prepTarget
      have hts2_k : isKDNF k (posDNFToResK ts₂) = true :=
        isKDNF_posDNFToResK ts₂ fun x hx => Nat.le_trans (hw2 x hx) hW
      have hneg_k : isKDNF k negT = true := isKDNF_negLitMap hk t₁
      have hprep_k : isKDNF k prepTarget = true :=
        qpw_isKDNF_append hts2_k (qpw_isKDNF_append hneg_k hside)
      have hsvPrep : stPrep.isValid k (wphpSurplusCNF M n) b.derived = true := by
        dsimp only [stPrep, ResKStep.isValid]
        rw [hidx1]
        simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
        refine ⟨hprep_k, fun s hs => ⟨s, ?_, qpw_termSubBool_self s⟩⟩
        rcases List.mem_append.mp hs with hs2 | hsd
        · exact List.mem_append_left _ hs2
        · exact List.mem_append_right _ (List.mem_append_right _ hsd)
      let rowM : Nat := (rest₁.length + 1 + L₂) * (W + 1) + 2 * W + S + 20
      have hsymPrep : dnfSize stPrep.dnf ≤ rowM := by
        dsimp only [stPrep, ResKStep.dnf, prepTarget, rowM]
        have h1 := pww_dnfSize_append_le (posDNFToResK ts₂) (negT ++ side)
        have h2 := dnfSize_posDNFToResK_le ts₂ hw2
        have h3 := pww_dnfSize_append_le negT side
        have h4 := dnfSize_negLitMap_le t₁
        change dnfSize negT ≤ 2 * t₁.length + 1 at h4
        have hm := Nat.mul_le_mul_right (W + 1) (by omega : ts₂.length ≤ rest₁.length + 1 + L₂)
        omega
      let rPrep : ResKExt b prepTarget 1 rowM :=
        (ResKExt.ofPush b stPrep hsvPrep).relax (Nat.le_refl 1) hsymPrep
      let rNeg := resK_cut_t1_loopGen hk hn hW t₁ ht1w side hside hS ts₂ hw2
        (hcw1 t₁ List.mem_cons_self) rPrep.builder rPrep.idx rPrep.derived_eq
      let rAllNeg := rPrep.chain rNeg
      let nextTarget := posDNFToResK rest₁ ++ side
      let stCut : ResKStep (M * n) :=
        .cut curIdx rAllNeg.idx (posConjToTerm t₁) nextTarget
      have hrest1_k : isKDNF k (posDNFToResK rest₁) = true :=
        isKDNF_posDNFToResK rest₁ fun x hx =>
          Nat.le_trans (hw1 x (List.mem_cons_of_mem t₁ hx)) hW
      have hnext_k : isKDNF k nextTarget = true := qpw_isKDNF_append hrest1_k hside
      have ht1_k : (posConjToTerm t₁).length ≤ k := by
        rw [posConjToTerm_length]; exact Nat.le_trans ht1w hW
      have hsvCut : stCut.isValid k (wphpSurplusCNF M n) rAllNeg.builder.derived = true := by
        dsimp only [stCut, ResKStep.isValid]
        rw [rAllNeg.liftIdx hcur, rAllNeg.derived_eq]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
          List.any_eq_true]
        refine ⟨⟨⟨hnext_k, ht1_k⟩, fun s₁ hs₁ => ?_⟩, fun s₂ hs₂ => ?_⟩
        · dsimp only [posDNFToResK, List.map_cons, List.cons_append] at hs₁
          rcases List.mem_cons.mp hs₁ with rfl | hr
          · exact Or.inl rfl
          · exact Or.inr hr
        · rcases List.mem_append.mp hs₂ with hn2 | hsd
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn2
            exact Or.inl ⟨⟨v, true⟩, List.mem_map_of_mem hv, rfl⟩
          · exact Or.inr (List.mem_append_right _ hsd)
      have hsymCut : dnfSize stCut.dnf ≤ rowM := by
        dsimp only [stCut, ResKStep.dnf, nextTarget, rowM]
        have h1 := pww_dnfSize_append_le (posDNFToResK rest₁) side
        have h2 := dnfSize_posDNFToResK_le rest₁ fun x hx =>
          hw1 x (List.mem_cons_of_mem t₁ hx)
        have hm := Nat.mul_le_mul_right (W + 1) (by omega : rest₁.length ≤ rest₁.length + 1 + L₂)
        omega
      let rCut : ResKExt rAllNeg.builder nextTarget 1 rowM :=
        (ResKExt.ofPush rAllNeg.builder stCut hsvCut).relax (Nat.le_refl 1) hsymCut
      let rPair := rAllNeg.chain rCut
      let rTail := resK_cut_m1_loopGen hk hn hW ts₂ hw2 hL2 side hside hS rest₁
        (fun x hx => hw1 x (List.mem_cons_of_mem t₁ hx))
        (fun x hx => hcw1 x (List.mem_cons_of_mem t₁ hx))
        rPair.builder rPair.idx idx1 rPair.derived_eq (rPair.liftIdx hidx1)
      have hlen_bound : 1 + 3 * ts₂.length + 1 + rest₁.length * (3 * L₂ + 2) ≤
          (rest₁.length + 1) * (3 * L₂ + 2) := by
        have hm := Nat.mul_le_mul_left 3 hL2
        rw [Nat.add_mul, Nat.one_mul]
        omega
      (rPair.chain rTail).relax hlen_bound (by
        dsimp only [List.length_cons]
        have hm1 : ts₂.length * (ts₂.length * (W + 1) + 2 * W + S + 18) ≤ L₂ * rowM := by
          have := Nat.mul_le_mul_right (W + 1) (by omega : ts₂.length ≤ rest₁.length + 1 + L₂)
          exact Nat.mul_le_mul hL2 (by dsimp only [rowM]; omega)
        have h1' : rowM + ts₂.length * (ts₂.length * (W + 1) + 2 * W + S + 18) + rowM ≤
            (L₂ + 2) * rowM := by
          rw [Nat.add_mul L₂ 2 rowM]; omega
        have hm2 : rest₁.length * ((L₂ + 2) * ((rest₁.length + L₂) * (W + 1) + 2 * W + S + 20)) ≤
            rest₁.length * ((L₂ + 2) * rowM) := by
          refine Nat.mul_le_mul_left rest₁.length (Nat.mul_le_mul_left (L₂ + 2) ?_)
          have := Nat.mul_le_mul_right (W + 1) (by omega : rest₁.length + L₂ ≤ rest₁.length + 1 + L₂)
          dsimp only [rowM]; omega
        exact Nat.le_trans (Nat.add_le_add h1' hm2) (by
          rw [Nat.add_mul rest₁.length 1 ((L₂ + 2) * rowM), Nat.one_mul, Nat.add_comm]))

private theorem iterDoubleRel_hcw_aux (n : Nat) :
    ∀ (r : Nat) {u₁ u₂ : Fin (iterDoubleDomain n r)}, u₁ ≠ u₂ → ∀ (j : Fin n),
      ∀ t₁ ∈ iterDoubleRel n r u₁ j, ∀ t₂ ∈ iterDoubleRel n r u₂ j,
        ∃ (p₁ p₂ : Fin (2 * n)) (q : Fin n),
          p₁ ≠ p₂ ∧ wphpVar (2 * n) n p₁ q ∈ t₁ ∧ wphpVar (2 * n) n p₂ q ∈ t₂
  | 0, u₁, u₂, hne, j, t₁, ht₁, t₂, ht₂ => by
      dsimp only [iterDoubleRel, basePosDNFRel] at ht₁ ht₂
      obtain rfl := List.mem_singleton.mp ht₁
      obtain rfl := List.mem_singleton.mp ht₂
      exact ⟨u₁, u₂, j, hne, List.mem_cons_self, List.mem_cons_self⟩
  | r + 1, u₁, u₂, hne, j, t₁, ht₁, t₂, ht₂ => by
      dsimp only [iterDoubleRel, stepDoublePosDNFRel, composePosDNFRel] at ht₁ ht₂
      obtain ⟨z₁, _, hz₁⟩ := List.mem_flatMap.mp ht₁
      obtain ⟨s₁, hs₁, hq₁⟩ := List.mem_flatMap.mp hz₁
      obtain ⟨b₁, hb₁, rfl⟩ := List.mem_map.mp hq₁
      obtain ⟨z₂, _, hz₂⟩ := List.mem_flatMap.mp ht₂
      obtain ⟨s₂, hs₂, hq₂⟩ := List.mem_flatMap.mp hz₂
      obtain ⟨b₂, hb₂, rfl⟩ := List.mem_map.mp hq₂
      dsimp only [basePosDNFRel] at hb₁ hb₂
      obtain rfl := List.mem_singleton.mp hb₁
      obtain rfl := List.mem_singleton.mp hb₂
      let sp₁ := splitDouble (iterDoubleDomain n r) u₁
      let sp₂ := splitDouble (iterDoubleDomain n r) u₂
      have hsp : sp₁.1 ≠ sp₂.1 ∨ sp₁.2 ≠ sp₂.2 := by
        by_contra hboth
        push Not at hboth
        exact hne (splitDouble_inj (Prod.ext hboth.1 hboth.2))
      by_cases hbz : pairTwoN n sp₁.1 z₁ = pairTwoN n sp₂.1 z₂
      · obtain ⟨hb_eq, hz_eq⟩ := pairTwoN_inj hbz
        have hy_ne : sp₁.2 ≠ sp₂.2 := by
          rcases hsp with hb_ne | hy_ne
          · exact absurd hb_eq hb_ne
          · exact hy_ne
        have hs₂' : s₂ ∈ iterDoubleRel n r sp₂.2 z₁ := by rw [hz_eq]; exact hs₂
        obtain ⟨p₁, p₂, q, hpne, hp1, hp2⟩ := iterDoubleRel_hcw_aux n r hy_ne z₁ s₁ hs₁ s₂ hs₂'
        exact ⟨p₁, p₂, q, hpne, List.mem_append_left _ hp1, List.mem_append_left _ hp2⟩
      · exact ⟨pairTwoN n sp₁.1 z₁, pairTwoN n sp₂.1 z₂, j, hbz,
          List.mem_append_right _ List.mem_cons_self,
          List.mem_append_right _ List.mem_cons_self⟩

/-- Conflict-witness invariant for `iterDoubleSqRel n hn`. -/
theorem iterDoubleSqRel_hcw {n : Nat} (hn : 1 ≤ n) :
    ∀ {u₁ u₂ : Fin (n * n)}, u₁ ≠ u₂ → ∀ (j : Fin n),
      ∀ t₁ ∈ iterDoubleSqRel n hn u₁ j, ∀ t₂ ∈ iterDoubleSqRel n hn u₂ j,
        ∃ (p₁ p₂ : Fin (2 * n)) (q : Fin n),
          p₁ ≠ p₂ ∧ wphpVar (2 * n) n p₁ q ∈ t₁ ∧ wphpVar (2 * n) n p₂ q ∈ t₂ := by
  intro u₁ u₂ hne j t₁ ht₁ t₂ ht₂
  exact iterDoubleRel_hcw_aux n (ceilLog2 n) (fun h => hne (sqEmbedFin_inj hn h)) j t₁ ht₁ t₂ ht₂

private theorem resK_basePosDNFRel_tot_eq {m n : Nat} (u : Fin m) :
    ((List.finRange n).flatMap fun j => posDNFToResK (basePosDNFRel m n u j)) =
      posDNFRelTotResK (basePosDNFRel m n) u := by
  rw [qpw_posDNFRelTotResK_eq]
  dsimp only [posDNFToResK]
  induction (List.finRange n) with
  | nil => rfl
  | cons j js ih => rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih]

private def resK_baseTotSingle {m n k : Nat} (hk : 1 ≤ k)
    (b : ResKBuilder k (wphpSurplusCNF m n)) (u : Fin m) :
    ResKExt b (posDNFRelTotResK (basePosDNFRel m n) u) 1 (2 * n + 1) :=
  let r0 := resK_basePosDNFRel_totality hk b u
  { builder := r0.builder
    idx := r0.idx
    ext := r0.ext
    steps_eq := r0.steps_eq
    derived_eq := by rw [← resK_basePosDNFRel_tot_eq u]; exact r0.derived_eq
    ext_len := r0.ext_len
    ext_sym := r0.ext_sym }

private def buildBaseTotLoop {n k : Nat} (hk : 1 ≤ k) :
    ∀ (xs : List (Fin (2 * n))) (b : ResKBuilder k (wphpSurplusCNF (2 * n) n))
      (idxMap : Fin (2 * n) → Nat),
      (∀ u, u ∉ xs → b.derived[idxMap u]? =
        some (posDNFRelTotResK (basePosDNFRel (2 * n) n) u)) →
      ResKIndexedExt b
        (fun b' idxOut => ∀ u, b'.derived[idxOut u]? =
          some (posDNFRelTotResK (basePosDNFRel (2 * n) n) u))
        xs.length (xs.length * (2 * n + 1))
  | [], b, idxMap, hmap =>
      { builder := b
        ext := []
        idxOut := idxMap
        steps_eq := (List.append_nil _).symm
        ext_len := Nat.le_refl 0
        ext_sym := Nat.zero_le _
        prop := fun u => hmap u (fun hm => nomatch hm) }
  | u :: rest, b, idxMap, hmap =>
      let r0 := resK_baseTotSingle hk b u
      let idxMap' : Fin (2 * n) → Nat := fun z => if z = u then r0.idx else idxMap z
      have hmap' : ∀ z, z ∉ rest → r0.builder.derived[idxMap' z]? =
          some (posDNFRelTotResK (basePosDNFRel (2 * n) n) z) := by
        intro z hz
        dsimp only [idxMap']
        by_cases hzu : z = u
        · subst hzu; simp only [ite_true]; exact r0.derived_eq
        · simp only [hzu, ite_false]
          exact r0.liftIdx (hmap z fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hzu rfl
            · exact hz hr)
      let recRes := buildBaseTotLoop hk rest r0.builder idxMap' hmap'
      { builder := recRes.builder
        ext := r0.ext ++ recRes.ext
        idxOut := recRes.idxOut
        steps_eq := by rw [recRes.steps_eq, r0.steps_eq, List.append_assoc]
        ext_len := by
          change (r0.ext ++ recRes.ext).length ≤ rest.length + 1
          calc (r0.ext ++ recRes.ext).length
              = r0.ext.length + recRes.ext.length := List.length_append
            _ ≤ 1 + rest.length := Nat.add_le_add r0.ext_len recRes.ext_len
            _ = rest.length + 1 := Nat.add_comm 1 rest.length
        ext_sym := by
          change resKStepsSymbolSize (r0.ext ++ recRes.ext) ≤ (rest.length + 1) * (2 * n + 1)
          rw [WeakPigeonholeComposition.resKStepsSymbolSize_append]
          calc resKStepsSymbolSize r0.ext + resKStepsSymbolSize recRes.ext
              ≤ (2 * n + 1) + rest.length * (2 * n + 1) := Nat.add_le_add r0.ext_sym recRes.ext_sym
            _ = (rest.length + 1) * (2 * n + 1) := by ring
        prop := recRes.prop }

private def doubleTotLayerCap (n r : Nat) : Nat :=
  (n * n ^ r * (n + 2) + 1) *
    (2 * ((n + 1) * (n * n ^ r + 1) * (n + 1)) * (r + 3) + 4)

private def buildDoubleTotLoop {n k : Nat} (r : Nat)
    (hrk : r + 2 ≤ k) (idxBase : Fin (2 * n) → Nat) :
    ∀ (xs : List (Fin (iterDoubleDomain n (r + 1))))
      (b : ResKBuilder k (wphpSurplusCNF (2 * n) n))
      (idxPrev : Fin (iterDoubleDomain n r) → Nat)
      (idxMap : Fin (iterDoubleDomain n (r + 1)) → Nat),
      (∀ w, b.derived[idxBase w]? = some (posDNFRelTotResK (basePosDNFRel (2 * n) n) w)) →
      (∀ y, b.derived[idxPrev y]? = some (posDNFRelTotResK (iterDoubleRel n r) y)) →
      (∀ u, u ∉ xs → b.derived[idxMap u]? =
        some (posDNFRelTotResK (iterDoubleRel n (r + 1)) u)) →
      ResKIndexedExt b
        (fun b' idxOut => ∀ u, b'.derived[idxOut u]? =
          some (posDNFRelTotResK (iterDoubleRel n (r + 1)) u))
        (xs.length * (n * n ^ r * (n + 2) + 1))
        (xs.length * doubleTotLayerCap n r)
  | [], b, _, idxMap, _, _, hmap =>
      { builder := b
        ext := []
        idxOut := idxMap
        steps_eq := (List.append_nil _).symm
        ext_len := by simp
        ext_sym := Nat.zero_le _
        prop := fun u => hmap u (fun hm => nomatch hm) }
  | u :: rest, b, idxPrev, idxMap, hbase, hprev, hmap =>
      let y := (splitDouble (iterDoubleDomain n r) u).2
      let bit := (splitDouble (iterDoubleDomain n r) u).1
      let r0 := stepDoublePosDNFRel_totality_resK (Wr := r + 1) (Wb := 1) (Lr := n ^ r) (Lb := 1)
        b (basePosDNFRel (2 * n) n)
        (iterDoubleRel n r) u (idxPrev y) (fun z => idxBase (pairTwoN n bit z))
        hrk
        (fun z _t ht => iterDoubleRel_width_le n r y z _ ht)
        (fun z => iterDoubleRel_length_le n r y z)
        (fun w j _s hs => basePosDNFRel_width_le w j hs)
        (fun w j => (@basePosDNFRel_length_eq (2 * n) n w j).le)
        (hprev y)
        (fun z => hbase (pairTwoN n bit z))
      let r0' := r0.relax (by simp only [Nat.mul_one]; exact Nat.le_refl _) (by
        have hmul : (n * n ^ r * (n * 1 + 2) + 1) *
            (2 * ((n + 1) * (n * n ^ r + 1) * (n * 1 + 1)) * (r + 1 + 1 + 1) + 4) ≤
            (n * n ^ r * (n + 2) + 1) *
              (2 * ((n + 1) * (n * n ^ r + 1) * (n + 1)) * (r + 3) + 4) := by
          rw [Nat.mul_one, show r + 1 + 1 + 1 = r + 3 by omega]
        exact hmul)
      let idxMap' : Fin (iterDoubleDomain n (r + 1)) → Nat :=
        fun z => if z = u then r0'.idx else idxMap z
      have hmap' : ∀ z, z ∉ rest → r0'.builder.derived[idxMap' z]? =
          some (posDNFRelTotResK (iterDoubleRel n (r + 1)) z) := by
        intro z hz
        dsimp only [idxMap']
        by_cases hzu : z = u
        · subst hzu; simp only [ite_true]; exact r0'.derived_eq
        · simp only [hzu, ite_false]
          exact r0'.liftIdx (hmap z fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hzu rfl
            · exact hz hr)
      let recRes := buildDoubleTotLoop r hrk idxBase rest r0'.builder idxPrev idxMap'
        (fun w => r0'.liftIdx (hbase w)) (fun y' => r0'.liftIdx (hprev y')) hmap'
      { builder := recRes.builder
        ext := r0'.ext ++ recRes.ext
        idxOut := recRes.idxOut
        steps_eq := by rw [recRes.steps_eq, r0'.steps_eq, List.append_assoc]
        ext_len := by
          change (r0'.ext ++ recRes.ext).length ≤ (rest.length + 1) * (n * n ^ r * (n + 2) + 1)
          rw [List.length_append]
          calc r0'.ext.length + recRes.ext.length
              ≤ (n * n ^ r * (n + 2) + 1) + rest.length * (n * n ^ r * (n + 2) + 1) :=
                Nat.add_le_add r0'.ext_len recRes.ext_len
            _ = (rest.length + 1) * (n * n ^ r * (n + 2) + 1) := by ring
        ext_sym := by
          change resKStepsSymbolSize (r0'.ext ++ recRes.ext) ≤
            (rest.length + 1) * doubleTotLayerCap n r
          rw [WeakPigeonholeComposition.resKStepsSymbolSize_append]
          calc resKStepsSymbolSize r0'.ext + resKStepsSymbolSize recRes.ext
              ≤ doubleTotLayerCap n r + rest.length * doubleTotLayerCap n r :=
                Nat.add_le_add r0'.ext_sym recRes.ext_sym
            _ = (rest.length + 1) * doubleTotLayerCap n r := by ring
        prop := recRes.prop }

private def buildIterDoubleChain {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∀ (r : Nat), r + 1 ≤ k →
      (b : ResKBuilder k (wphpSurplusCNF (2 * n) n)) →
      (idxBase : Fin (2 * n) → Nat) →
      (∀ w, b.derived[idxBase w]? = some (posDNFRelTotResK (basePosDNFRel (2 * n) n) w)) →
      ResKIndexedExt b
        (fun b' idxOut => ∀ u : Fin (iterDoubleDomain n r),
          b'.derived[idxOut u]? = some (posDNFRelTotResK (iterDoubleRel n r) u))
        ((r + 1) * (2 ^ r * (2 * n)) * (n * n ^ r * (n + 2) + 1))
        ((r + 1) * (2 ^ r * (2 * n)) * doubleTotLayerCap n r)
  | 0, _hrk, b, idxBase, hbase =>
      { builder := b
        ext := []
        idxOut := idxBase
        steps_eq := (List.append_nil _).symm
        ext_len := by simp
        ext_sym := Nat.zero_le _
        prop := hbase }
  | r + 1, hrk, b, idxBase, hbase =>
      let rPrev := buildIterDoubleChain hn hk r (by omega) b idxBase hbase
      let rLayer := buildDoubleTotLoop r hrk idxBase
        (List.finRange (iterDoubleDomain n (r + 1))) rPrev.builder rPrev.idxOut
        (fun _ => 0) (fun w => rPrev.liftIdx (hbase w)) rPrev.prop
        (fun u hu => absurd (List.mem_finRange u) hu)
      { builder := rLayer.builder
        ext := rPrev.ext ++ rLayer.ext
        idxOut := rLayer.idxOut
        steps_eq := by rw [rLayer.steps_eq, rPrev.steps_eq, List.append_assoc]
        ext_len := by
          rw [List.length_append]
          have h1 : rPrev.ext.length ≤ (r + 1) * (2 ^ r * (2 * n)) * (n * n ^ r * (n + 2) + 1) :=
            rPrev.ext_len
          have h2raw : rLayer.ext.length ≤
              iterDoubleDomain n (r + 1) * (n * n ^ r * (n + 2) + 1) := by
            simpa [List.length_finRange] using rLayer.ext_len
          have h2 : rLayer.ext.length ≤ (2 ^ (r + 1) * (2 * n)) * (n * n ^ r * (n + 2) + 1) :=
            Nat.le_trans h2raw (Nat.mul_le_mul_right _ (Nat.le_of_eq (iterDoubleDomain_eq n (r + 1))))
          have hp1 : 2 ^ r * (2 * n) ≤ 2 ^ (r + 1) * (2 * n) := by
            refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
          have hp2 : n ^ r ≤ n ^ (r + 1) := Nat.pow_le_pow_right hn (by omega)
          have hstep1 : (n * n ^ r * (n + 2) + 1) ≤ (n * n ^ (r + 1) * (n + 2) + 1) := by
            have := Nat.mul_le_mul_left n hp2
            have := Nat.mul_le_mul_right (n + 2) this
            omega
          have hstep2 : (r + 1) * (2 ^ r * (2 * n)) * (n * n ^ r * (n + 2) + 1) ≤
              (r + 1) * (2 ^ (r + 1) * (2 * n)) * (n * n ^ (r + 1) * (n + 2) + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left (r + 1) hp1) hstep1
          have hstep3 : 2 ^ (r + 1) * (2 * n) * (n * n ^ r * (n + 2) + 1) ≤
              2 ^ (r + 1) * (2 * n) * (n * n ^ (r + 1) * (n + 2) + 1) :=
            Nat.mul_le_mul_left _ hstep1
          have hadd : (r + 1) * (2 ^ (r + 1) * (2 * n)) * (n * n ^ (r + 1) * (n + 2) + 1) +
              2 ^ (r + 1) * (2 * n) * (n * n ^ (r + 1) * (n + 2) + 1) =
              (r + 1 + 1) * (2 ^ (r + 1) * (2 * n)) * (n * n ^ (r + 1) * (n + 2) + 1) := by
            ring
          omega
        ext_sym := by
          rw [WeakPigeonholeComposition.resKStepsSymbolSize_append]
          have h1 := rPrev.ext_sym
          have h2raw : resKStepsSymbolSize rLayer.ext ≤
              iterDoubleDomain n (r + 1) * doubleTotLayerCap n r := by
            simpa [List.length_finRange] using rLayer.ext_sym
          have h2 : resKStepsSymbolSize rLayer.ext ≤
              (2 ^ (r + 1) * (2 * n)) * doubleTotLayerCap n r :=
            Nat.le_trans h2raw (Nat.mul_le_mul_right _ (Nat.le_of_eq (iterDoubleDomain_eq n (r + 1))))
          have hp1 : 2 ^ r * (2 * n) ≤ 2 ^ (r + 1) * (2 * n) := by
            refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
          have hp2 : n ^ r ≤ n ^ (r + 1) := Nat.pow_le_pow_right hn (by omega)
          have hcap_mono : doubleTotLayerCap n r ≤ doubleTotLayerCap n (r + 1) := by
            dsimp only [doubleTotLayerCap]
            have hA : n * n ^ r * (n + 2) + 1 ≤ n * n ^ (r + 1) * (n + 2) + 1 := by
              have := Nat.mul_le_mul_right (n + 2) (Nat.mul_le_mul_left n hp2); omega
            have hB : 2 * ((n + 1) * (n * n ^ r + 1) * (n + 1)) * (r + 3) + 4 ≤
                2 * ((n + 1) * (n * n ^ (r + 1) + 1) * (n + 1)) * (r + 1 + 3) + 4 := by
              have h1' : (n + 1) * (n * n ^ r + 1) * (n + 1) ≤
                  (n + 1) * (n * n ^ (r + 1) + 1) * (n + 1) := by
                have := Nat.mul_le_mul_left n hp2
                exact Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul_left (n + 1) (by omega))
              have h2' := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1') (by omega : r + 3 ≤ r + 1 + 3)
              omega
            exact Nat.mul_le_mul hA hB
          have hprev_le : (r + 1) * (2 ^ r * (2 * n)) * doubleTotLayerCap n r ≤
              (r + 1) * (2 ^ (r + 1) * (2 * n)) * doubleTotLayerCap n (r + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left (r + 1) hp1) hcap_mono
          have hlayer_le : 2 ^ (r + 1) * (2 * n) * doubleTotLayerCap n r ≤
              2 ^ (r + 1) * (2 * n) * doubleTotLayerCap n (r + 1) :=
            Nat.mul_le_mul_left _ hcap_mono
          have hadd : (r + 1) * (2 ^ (r + 1) * (2 * n)) * doubleTotLayerCap n (r + 1) +
              2 ^ (r + 1) * (2 * n) * doubleTotLayerCap n (r + 1) =
              (r + 1 + 1) * (2 ^ (r + 1) * (2 * n)) * doubleTotLayerCap n (r + 1) := by
            ring
          omega
        prop := rLayer.prop }

private def buildIterDoubleSqTotAll {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hRk : ceilLog2 n + 1 ≤ k) (b : ResKBuilder k (wphpSurplusCNF (2 * n) n)) :
    ResKIndexedExt b
      (fun b' idxOut => ∀ u : Fin (n * n),
        b'.derived[idxOut u]? = some (posDNFRelTotResK (iterDoubleSqRel n hn) u))
      (2 * n + (ceilLog2 n + 1) * (2 ^ ceilLog2 n * (2 * n)) * (n * n ^ ceilLog2 n * (n + 2) + 1))
      (2 * n * (2 * n + 1) +
        (ceilLog2 n + 1) * (2 ^ ceilLog2 n * (2 * n)) * doubleTotLayerCap n (ceilLog2 n)) :=
  let rBase := buildBaseTotLoop hk (List.finRange (2 * n)) b (fun _ => 0)
    (fun u hu => absurd (List.mem_finRange u) hu)
  let rChain := buildIterDoubleChain hn hk (ceilLog2 n) hRk rBase.builder rBase.idxOut rBase.prop
  { builder := rChain.builder
    ext := rBase.ext ++ rChain.ext
    idxOut := fun u => rChain.idxOut (sqEmbedFin n hn u)
    steps_eq := by rw [rChain.steps_eq, rBase.steps_eq, List.append_assoc]
    ext_len := by
      rw [List.length_append]
      have h1 : rBase.ext.length ≤ 2 * n := by simpa [List.length_finRange] using rBase.ext_len
      exact Nat.add_le_add h1 rChain.ext_len
    ext_sym := by
      rw [WeakPigeonholeComposition.resKStepsSymbolSize_append]
      have h1 : resKStepsSymbolSize rBase.ext ≤ 2 * n * (2 * n + 1) := by
        simpa [List.length_finRange] using rBase.ext_sym
      exact Nat.add_le_add h1 rChain.ext_sym
    prop := fun u => rChain.prop (sqEmbedFin n hn u) }

private theorem qpw_composeBase_row_bound
    (n m L₀ W₀ W L S bLen gSz sSz stWSz : Nat)
    (hn : 1 ≤ n) (hL₀_pos : 1 ≤ L₀) (hb : bLen ≤ m * L)
    (hg : gSz ≤ n * L₀ * (m * L + 1) * (W + W₀ + 1) + S + 4)
    (hs : sSz ≤ S)
    (hstW : stWSz ≤ (n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 16) :
    (1 + bLen) * (bLen * (W + W₀ + 1) + gSz + sSz) + stWSz ≤
      4 * ((n * L₀ + 1) * (m * L + 2) *
        ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20)) := by
  have hb_le1 : 1 + bLen ≤ (n * L₀ + 1) * (m * L + 2) := by
    calc 1 + bLen ≤ m * L + 2 := by omega
      _ = 1 * (m * L + 2) := (Nat.one_mul _).symm
      _ ≤ (n * L₀ + 1) * (m * L + 2) := Nat.mul_le_mul_right _ (Nat.succ_pos _)
  have hn1 : 1 ≤ n * L₀ := Nat.mul_pos hn hL₀_pos
  have hB_mL : bLen ≤ n * L₀ * (m * L + 1) + 1 := by
    calc bLen ≤ m * L := hb
      _ = 1 * (m * L) := (Nat.one_mul _).symm
      _ ≤ n * L₀ * (m * L) := Nat.mul_le_mul_right _ hn1
      _ ≤ n * L₀ * (m * L + 1) + 1 :=
          Nat.le_trans (Nat.mul_le_mul_left (n * L₀) (Nat.le_succ _)) (Nat.le_succ _)
  have hB_le : bLen * (W + W₀ + 1) ≤ (n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) :=
    Nat.mul_le_mul hB_mL (Nat.le_succ _)
  have hΓ_le2 : gSz ≤ (n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 4 := by
    have hmul := Nat.mul_le_mul (by omega : n * L₀ * (m * L + 1) ≤ n * L₀ * (m * L + 1) + 1)
      (by omega : W + W₀ + 1 ≤ W + W₀ + 2)
    omega
  have hsum_w : bLen * (W + W₀ + 1) + gSz + sSz ≤
      2 * ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20) := by
    omega
  let B : Nat := (n * L₀ + 1) * (m * L + 2) *
    ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20)
  have hpart1 : (1 + bLen) * (bLen * (W + W₀ + 1) + gSz + sSz) ≤ 2 * B :=
    Nat.le_trans (Nat.mul_le_mul hb_le1 hsum_w) (Nat.le_of_eq (Nat.mul_left_comm _ 2 _))
  have hpart2 : stWSz ≤ B :=
    Nat.le_trans hstW (Nat.le_trans (by omega)
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))))
  calc (1 + bLen) * (bLen * (W + W₀ + 1) + gSz + sSz) + stWSz
      ≤ 2 * B + B := Nat.add_le_add hpart1 hpart2
    _ = 2 * B + 1 * B := by rw [Nat.one_mul]
    _ = (2 + 1) * B := (Nat.add_mul 2 1 B).symm
    _ ≤ 4 * B := Nat.mul_le_mul_right B (by decide)

private theorem qpw_composeBase_st0_bound
    (n m L₀ W₀ W L S st0Sz : Nat)
    (hst0 : st0Sz ≤ n * L₀ * (W + W₀ + 1) + S + 4) :
    st0Sz ≤ 1 * (4 * ((n * L₀ + 1) * (m * L + 2) *
      ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20))) := by
  have hm1 : n * L₀ * (W + W₀ + 1) ≤ (n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) := by
    have hmul : 1 ≤ m * L + 1 := Nat.succ_pos _
    have ha : n * L₀ ≤ n * L₀ * (m * L + 1) + 1 :=
      Nat.le_trans (by simpa using Nat.mul_le_mul_left (n * L₀) hmul) (Nat.le_succ _)
    exact Nat.mul_le_mul ha (Nat.le_succ _)
  have hm2 : 1 ≤ (n * L₀ + 1) * (m * L + 2) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  let B : Nat := (n * L₀ + 1) * (m * L + 2) *
    ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20)
  have h1 : st0Sz ≤ B := by
    have hs1 : st0Sz ≤ (n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20 := by omega
    exact Nat.le_trans hs1 (Nat.le_mul_of_pos_left _ hm2)
  rw [Nat.one_mul]
  exact Nat.le_trans h1 (Nat.le_mul_of_pos_left B (by decide))

private def composeBaseTotSym (n m W₀ L₀ W L S : Nat) : Nat :=
  (n * L₀ + 2) * (4 * ((n * L₀ + 1) * (m * L + 2) *
    ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20)))

private def composeBaseTotAux {n m k W₀ L₀ W L S : Nat}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hW₀ : W + W₀ ≤ k)
    (hL₀_pos : 1 ≤ L₀) (hL₀ : ∀ u v, (iterDoubleSqRel n hn u v).length ≤ L₀)
    (hW₀_w : ∀ u v, ∀ a ∈ iterDoubleSqRel n hn u v, a.length ≤ W₀)
    (hrel : Fin n → Fin m → PosDNF (2 * n * n))
    (hw_h : ∀ v j, ∀ s ∈ hrel v j, s.length ≤ W)
    (hL_h : ∀ v j, (hrel v j).length ≤ L)
    (side : ResKDNF (2 * n * n)) (hside : isKDNF k side = true) (hS : dnfSize side ≤ S)
    (u : Fin (n * n)) :
    ∀ (todo : List (Fin n × PosConj (2 * n * n))) (done : PosDNF (2 * n * n)),
      (∀ va ∈ todo, va.2 ∈ iterDoubleSqRel n hn u va.1) →
      (∀ s ∈ done, s ∈ (List.finRange m).flatMap fun j =>
        (List.finRange n).flatMap fun v =>
          (iterDoubleSqRel n hn u v).flatMap fun a => (hrel v j).map (a ++ ·)) →
      (∀ s ∈ done, s.length ≤ W + W₀) →
      todo.length ≤ n * L₀ →
      done.length + todo.length * (m * L) ≤ n * L₀ * (m * L) →
      ∀ (b : ResKBuilder k (wphpSurplusCNF (2 * n) n)) (curIdx : Nat) (idx_h : Fin n → Nat),
        (∀ v, b.derived[idx_h v]? =
          some (posDNFToResK ((List.finRange m).flatMap (hrel v)) ++ side)) →
        b.derived[curIdx]? =
          some (posDNFToResK (todo.map Prod.snd) ++ posDNFToResK done ++ side) →
        ResKExt b
          (posDNFToResK ((List.finRange m).flatMap fun j =>
            (List.finRange n).flatMap fun v =>
              (iterDoubleSqRel n hn u v).flatMap fun a => (hrel v j).map (a ++ ·)) ++ side)
          (todo.length * (m * L + 2) + 1)
          ((todo.length + 1) * (4 * ((n * L₀ + 1) * (m * L + 2) *
            ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20))))
  | [], done, _, hsub, hdw, _, _, b, curIdx, _, _, hcur =>
      let target := posDNFToResK ((List.finRange m).flatMap fun j =>
        (List.finRange n).flatMap fun v =>
          (iterDoubleSqRel n hn u v).flatMap fun a => (hrel v j).map (a ++ ·)) ++ side
      let st : ResKStep (2 * n * n) := .weaken curIdx target
      have htgt_k : isKDNF k target = true := by
        refine qpw_isKDNF_append (isKDNF_posDNFToResK _ fun s hs => ?_) hside
        obtain ⟨j, _, hs1⟩ := List.mem_flatMap.mp hs
        obtain ⟨v, _, hs2⟩ := List.mem_flatMap.mp hs1
        obtain ⟨a, ha, hs3⟩ := List.mem_flatMap.mp hs2
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs3
        rw [List.length_append]
        have := hW₀_w u v a ha; have := hw_h v j t ht; omega
      have hsv : st.isValid k (wphpSurplusCNF (2 * n) n) b.derived = true := by
        dsimp only [st, ResKStep.isValid]
        rw [hcur]
        simp only [List.map_nil, posDNFToResK, List.nil_append, Bool.and_eq_true,
          List.all_eq_true, List.any_eq_true]
        refine ⟨htgt_k, fun s hs => ⟨s, ?_, qpw_termSubBool_self s⟩⟩
        rcases List.mem_append.mp hs with hd | hsd
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hd
          exact List.mem_append_left _ (List.mem_map_of_mem (hsub t ht))
        · exact List.mem_append_right _ hsd
      have hsym : dnfSize st.dnf ≤
          (0 + 1) * (4 * ((n * L₀ + 1) * (m * L + 2) *
            ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20))) := by
        dsimp only [st, ResKStep.dnf, target]
        have h1 := pww_dnfSize_append_le (posDNFToResK ((List.finRange m).flatMap fun j =>
          (List.finRange n).flatMap fun v =>
            (iterDoubleSqRel n hn u v).flatMap fun a => (hrel v j).map (a ++ ·))) side
        have h2 := dnfSize_posDNFToResK_le (W := W + W₀)
          ((List.finRange m).flatMap fun j =>
            (List.finRange n).flatMap fun v =>
              (iterDoubleSqRel n hn u v).flatMap fun a => (hrel v j).map (a ++ ·))
          fun s hs => by
            obtain ⟨j, _, hs1⟩ := List.mem_flatMap.mp hs
            obtain ⟨v, _, hs2⟩ := List.mem_flatMap.mp hs1
            obtain ⟨a, ha, hs3⟩ := List.mem_flatMap.mp hs2
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs3
            rw [List.length_append]
            have := hW₀_w u v a ha; have := hw_h v j t ht; omega
        have hlen : ((List.finRange m).flatMap fun j =>
            (List.finRange n).flatMap fun v =>
              (iterDoubleSqRel n hn u v).flatMap fun a => (hrel v j).map (a ++ ·)).length ≤
            n * L₀ * (m * L) := by
          have hm_len : ((List.finRange m).flatMap fun j =>
              (List.finRange n).flatMap fun v =>
                (iterDoubleSqRel n hn u v).flatMap fun a => (hrel v j).map (a ++ ·)).length ≤
              m * (n * (L₀ * L)) := by
            refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange m) _ (n * (L₀ * L))
              fun j _ => ?_) (by rw [List.length_finRange])
            refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange n) _ (L₀ * L)
              fun v _ => ?_) (by rw [List.length_finRange])
            refine Nat.le_trans (wphp_flatMap_length_le_of (iterDoubleSqRel n hn u v) _ L
              fun a _ => by rw [List.length_map]; exact hL_h v j) ?_
            exact Nat.mul_le_mul_right L (hL₀ u v)
          have hassoc : m * (n * (L₀ * L)) = n * L₀ * (m * L) := by ring
          omega
        have hmul0 := Nat.mul_le_mul_right (W + W₀ + 1) hlen
        have hmul1 : n * L₀ * (m * L) * (W + W₀ + 1) ≤
            (n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) :=
          Nat.mul_le_mul (by
            have : n * L₀ * (m * L) ≤ n * L₀ * (m * L + 1) :=
              Nat.mul_le_mul_left _ (by omega)
            omega) (by omega)
        have hpos_m : 1 ≤ (n * L₀ + 1) * (m * L + 2) :=
          Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        have hmul2 : (n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20 ≤
            4 * ((n * L₀ + 1) * (m * L + 2) *
              ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20)) := by
          have := Nat.le_mul_of_pos_left
            ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20) hpos_m
          omega
        omega
      (ResKExt.ofPush b st hsv).relax (by simp) hsym
  | (v, a) :: rest, done, htodo_w, hsub, hdw, htodo_le, hcap, b, curIdx, idx_h, hih, hcur =>
      let B2 := (List.finRange m).flatMap (hrel v)
      let Γ := posDNFToResK (rest.map Prod.snd) ++ posDNFToResK done ++ side
      have ha_mem : a ∈ iterDoubleSqRel n hn u v := htodo_w (v, a) List.mem_cons_self
      have ha_w : a.length ≤ W₀ := hW₀_w u v a ha_mem
      have hB2_len : B2.length ≤ m * L := by
        dsimp only [B2]
        refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange m) _ L fun j _ => hL_h v j) ?_
        rw [List.length_finRange]
      have hB2_w : ∀ s ∈ B2, a.length + s.length ≤ W + W₀ := fun s hs => by
        obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
        have := hw_h v j s hsj; omega
      have hrest_k : isKDNF k (posDNFToResK (rest.map Prod.snd)) = true :=
        isKDNF_posDNFToResK _ fun s hs => by
          obtain ⟨va, hva, rfl⟩ := List.mem_map.mp hs
          exact Nat.le_trans (Nat.le_trans (hW₀_w u va.1 va.2
            (htodo_w va (List.mem_cons_of_mem _ hva))) (by omega : W₀ ≤ W + W₀)) hW₀
      have hdone_k : isKDNF k (posDNFToResK done) = true :=
        isKDNF_posDNFToResK _ fun s hs => Nat.le_trans (hdw s hs) hW₀
      have hΓ_k : isKDNF k Γ = true :=
        qpw_isKDNF_append (qpw_isKDNF_append hrest_k hdone_k) hside
      have hcur' : b.derived[curIdx]? = some (posConjToTerm a :: Γ) := by
        simpa [Γ, posDNFToResK, List.map_cons, List.cons_append, List.append_assoc] using hcur
      have hih' : b.derived[idx_h v]? = some (posDNFToResK B2 ++ side) := by
        simpa [B2] using hih v
      let rPair := resK_pair_term_dnf b curIdx (idx_h v) a Γ B2 side (W + W₀)
        hΓ_k hside hB2_w hW₀ hcur' hih'
      let done' := done ++ B2.map (fun t => a ++ t)
      let nextLine := posDNFToResK (rest.map Prod.snd) ++ posDNFToResK done' ++ side
      have hdone'_w : ∀ s ∈ done', s.length ≤ W + W₀ := fun s hs => by
        rcases List.mem_append.mp hs with hs1 | hs2
        · exact hdw s hs1
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs2
          rw [List.length_append]; exact hB2_w t ht
      have hnext_k : isKDNF k nextLine = true :=
        qpw_isKDNF_append (qpw_isKDNF_append hrest_k
          (isKDNF_posDNFToResK _ fun s hs => Nat.le_trans (hdone'_w s hs) hW₀)) hside
      let stW : ResKStep (2 * n * n) := .weaken rPair.idx nextLine
      have hsvW : stW.isValid k (wphpSurplusCNF (2 * n) n) rPair.builder.derived = true := by
        dsimp only [stW, ResKStep.isValid]
        rw [rPair.derived_eq]
        simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
        refine ⟨hnext_k, fun s hs => ⟨s, ?_, qpw_termSubBool_self s⟩⟩
        rcases List.mem_append.mp hs with hs_bg | hs_side
        · rcases List.mem_append.mp hs_bg with hb2 | hgamma
          · refine List.mem_append_left _ (List.mem_append_right _ ?_)
            dsimp only [done', posDNFToResK]
            rw [List.map_append]
            exact List.mem_append_right _ hb2
          · rcases List.mem_append.mp hgamma with hrd | hside2
            · rcases List.mem_append.mp hrd with hr | hd
              · exact List.mem_append_left _ (List.mem_append_left _ hr)
              · refine List.mem_append_left _ (List.mem_append_right _ ?_)
                dsimp only [done', posDNFToResK]
                rw [List.map_append]
                exact List.mem_append_left _ hd
            · exact List.mem_append_right _ hside2
        · exact List.mem_append_right _ hs_side
      let r1 := rPair.chain (ResKExt.ofPush rPair.builder stW hsvW)
      have hdone'_sub : ∀ s ∈ done', s ∈ (List.finRange m).flatMap fun j =>
          (List.finRange n).flatMap fun v' =>
            (iterDoubleSqRel n hn u v').flatMap fun a' => (hrel v' j).map (a' ++ ·) := by
        intro s hs
        rcases List.mem_append.mp hs with hs1 | hs2
        · exact hsub s hs1
        · obtain ⟨t, htB, rfl⟩ := List.mem_map.mp hs2
          obtain ⟨j, hj, htj⟩ := List.mem_flatMap.mp htB
          refine List.mem_flatMap.mpr ⟨j, hj, List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩⟩
          exact List.mem_flatMap.mpr ⟨a, ha_mem, List.mem_map.mpr ⟨t, htj, rfl⟩⟩
      have hdone'_len : done'.length + rest.length * (m * L) ≤ n * L₀ * (m * L) := by
        dsimp only [done']
        rw [List.length_append, List.length_map]
        rw [List.length_cons, Nat.add_mul, Nat.one_mul] at hcap
        omega
      have hrest_le : rest.length ≤ n * L₀ := by
        rw [List.length_cons] at htodo_le; omega
      have hΓ_sz : dnfSize Γ ≤ (n * L₀ * (m * L + 1)) * (W + W₀ + 1) + S + 4 := by
        dsimp only [Γ]
        have h1 := pww_dnfSize_append_le
          (posDNFToResK (rest.map Prod.snd) ++ posDNFToResK done) side
        have h2 := pww_dnfSize_append_le (posDNFToResK (rest.map Prod.snd)) (posDNFToResK done)
        have h3 := dnfSize_posDNFToResK_le (W := W + W₀) (rest.map Prod.snd) fun s hs => by
          obtain ⟨va, hva, rfl⟩ := List.mem_map.mp hs
          have := hW₀_w u va.1 va.2 (htodo_w va (List.mem_cons_of_mem _ hva)); omega
        have h4 := dnfSize_posDNFToResK_le (W := W + W₀) done hdw
        rw [List.length_map] at h3
        have hd_cap : done.length ≤ n * L₀ * (m * L) := by omega
        have hlen_sum : rest.length + done.length ≤ n * L₀ * (m * L + 1) := by
          calc rest.length + done.length
              ≤ n * L₀ + n * L₀ * (m * L) := Nat.add_le_add hrest_le hd_cap
            _ = n * L₀ * (m * L + 1) := by ring
        have hmul : rest.length * (W + W₀ + 1) + done.length * (W + W₀ + 1) ≤
            n * L₀ * (m * L + 1) * (W + W₀ + 1) := by
          calc rest.length * (W + W₀ + 1) + done.length * (W + W₀ + 1)
              = (rest.length + done.length) * (W + W₀ + 1) := (Nat.add_mul _ _ _).symm
            _ ≤ n * L₀ * (m * L + 1) * (W + W₀ + 1) :=
                Nat.mul_le_mul_right (W + W₀ + 1) hlen_sum
        omega
      have hstW_sz : dnfSize stW.dnf ≤ (n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 16 := by
        dsimp only [stW, ResKStep.dnf, nextLine]
        have h1 := pww_dnfSize_append_le
          (posDNFToResK (rest.map Prod.snd) ++ posDNFToResK done') side
        have h2 := pww_dnfSize_append_le (posDNFToResK (rest.map Prod.snd)) (posDNFToResK done')
        have h3 := dnfSize_posDNFToResK_le (W := W + W₀) (rest.map Prod.snd) fun s hs => by
          obtain ⟨va, hva, rfl⟩ := List.mem_map.mp hs
          have := hW₀_w u va.1 va.2 (htodo_w va (List.mem_cons_of_mem _ hva)); omega
        have h4 := dnfSize_posDNFToResK_le (W := W + W₀) done' hdone'_w
        rw [List.length_map] at h3
        have hd_cap : done'.length ≤ n * L₀ * (m * L) := by omega
        have hlen_sum : rest.length + done'.length ≤ n * L₀ * (m * L + 1) := by
          calc rest.length + done'.length
              ≤ n * L₀ + n * L₀ * (m * L) := Nat.add_le_add hrest_le hd_cap
            _ = n * L₀ * (m * L + 1) := by ring
        have hmul : rest.length * (W + W₀ + 1) + done'.length * (W + W₀ + 1) ≤
            (n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) := by
          calc rest.length * (W + W₀ + 1) + done'.length * (W + W₀ + 1)
              = (rest.length + done'.length) * (W + W₀ + 1) := (Nat.add_mul _ _ _).symm
            _ ≤ n * L₀ * (m * L + 1) * (W + W₀ + 1) :=
                Nat.mul_le_mul_right (W + W₀ + 1) hlen_sum
            _ ≤ (n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) :=
                Nat.mul_le_mul (by omega) (by omega)
        omega
      have hcost_row : (1 + B2.length) * (B2.length * (W + W₀ + 1) + dnfSize Γ + dnfSize side) +
          dnfSize stW.dnf ≤
          4 * ((n * L₀ + 1) * (m * L + 2) *
            ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20)) :=
        qpw_composeBase_row_bound n m L₀ W₀ W L S B2.length (dnfSize Γ) (dnfSize side)
          (dnfSize stW.dnf) hn hL₀_pos hB2_len hΓ_sz hS hstW_sz
      let recRes := composeBaseTotAux hn hk hW₀ hL₀_pos hL₀ hW₀_w hrel hw_h hL_h side hside hS u
        rest done' (fun va hva => htodo_w va (List.mem_cons_of_mem _ hva))
        hdone'_sub hdone'_w hrest_le hdone'_len
        r1.builder r1.idx idx_h (fun v' => r1.liftIdx (hih v')) r1.derived_eq
      (r1.chain recRes).relax (by
        have hr1_len : 1 + B2.length + 1 ≤ m * L + 2 := by omega
        calc (1 + B2.length + 1) + (rest.length * (m * L + 2) + 1)
            ≤ (m * L + 2) + (rest.length * (m * L + 2) + 1) := Nat.add_le_add_right hr1_len _
          _ = (rest.length + 1) * (m * L + 2) + 1 := by ring) (by
        calc (1 + B2.length) * (B2.length * (W + W₀ + 1) + dnfSize Γ + dnfSize side) +
              dnfSize stW.dnf +
              (rest.length + 1) * (4 * ((n * L₀ + 1) * (m * L + 2) *
                ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20)))
            ≤ 1 * (4 * ((n * L₀ + 1) * (m * L + 2) *
                ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20))) +
              (rest.length + 1) * (4 * ((n * L₀ + 1) * (m * L + 2) *
                ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20))) := by
              rw [Nat.one_mul]; exact Nat.add_le_add_right hcost_row _
          _ = (1 + (rest.length + 1)) * (4 * ((n * L₀ + 1) * (m * L + 2) *
                ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20))) :=
              (Nat.add_mul 1 (rest.length + 1) _).symm
          _ = (rest.length + 1 + 1) * (4 * ((n * L₀ + 1) * (m * L + 2) *
                ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20))) :=
              congrArg (· * _) (by omega))

private def composeBaseTot {n m k W₀ L₀ W L S : Nat}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hW₀ : W + W₀ ≤ k)
    (hL₀_pos : 1 ≤ L₀) (hL₀ : ∀ u v, (iterDoubleSqRel n hn u v).length ≤ L₀)
    (hW₀_w : ∀ u v, ∀ a ∈ iterDoubleSqRel n hn u v, a.length ≤ W₀)
    (hrel : Fin n → Fin m → PosDNF (2 * n * n))
    (hw_h : ∀ v j, ∀ s ∈ hrel v j, s.length ≤ W)
    (hL_h : ∀ v j, (hrel v j).length ≤ L)
    (side : ResKDNF (2 * n * n)) (hside : isKDNF k side = true) (hS : dnfSize side ≤ S)
    (b : ResKBuilder k (wphpSurplusCNF (2 * n) n))
    (idx_base : Fin (n * n) → Nat) (idx_h : Fin n → Nat) (u : Fin (n * n))
    (hbase : b.derived[idx_base u]? = some (posDNFRelTotResK (iterDoubleSqRel n hn) u))
    (hih : ∀ v, b.derived[idx_h v]? =
      some (posDNFToResK ((List.finRange m).flatMap (hrel v)) ++ side)) :
    ResKExt b
      (posDNFToResK ((List.finRange m).flatMap fun j =>
        (List.finRange n).flatMap fun v =>
          (iterDoubleSqRel n hn u v).flatMap fun a => (hrel v j).map (a ++ ·)) ++ side)
      (n * L₀ * (m * L + 2) + 2) (composeBaseTotSym n m W₀ L₀ W L S) :=
  let todo : List (Fin n × PosConj (2 * n * n)) :=
    (List.finRange n).flatMap fun v => (iterDoubleSqRel n hn u v).map fun a => (v, a)
  let wLine := posDNFToResK (todo.map Prod.snd) ++ posDNFToResK [] ++ side
  have htodo_w : ∀ va ∈ todo, va.2 ∈ iterDoubleSqRel n hn u va.1 := by
    intro va hva
    obtain ⟨v, _, hvm⟩ := List.mem_flatMap.mp hva
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hvm
    exact ha
  have htodo_len : todo.length ≤ n * L₀ := by
    dsimp only [todo]
    refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange n) _ L₀ fun v _ => by
      rw [List.length_map]; exact hL₀ u v) ?_
    rw [List.length_finRange]
  have hwLine_k : isKDNF k wLine = true := by
    refine qpw_isKDNF_append (qpw_isKDNF_append (isKDNF_posDNFToResK _ fun s hs => ?_) rfl) hside
    obtain ⟨va, hva, rfl⟩ := List.mem_map.mp hs
    exact Nat.le_trans (Nat.le_trans (hW₀_w u va.1 va.2 (htodo_w va hva))
      (by omega : W₀ ≤ W + W₀)) hW₀
  let st0 : ResKStep (2 * n * n) := .weaken (idx_base u) wLine
  have hsv0 : st0.isValid k (wphpSurplusCNF (2 * n) n) b.derived = true := by
    dsimp only [st0, ResKStep.isValid]
    rw [hbase, qpw_posDNFRelTotResK_eq]
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
    refine ⟨hwLine_k, fun s hs => ⟨s, ?_, qpw_termSubBool_self s⟩⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
    obtain ⟨v, hv, hav⟩ := List.mem_flatMap.mp ha
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨a, List.mem_map.mpr ⟨(v, a), List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr ⟨a, hav, rfl⟩⟩, rfl⟩, rfl⟩))
  let r0 := ResKExt.ofPush b st0 hsv0
  have hcap : ([] : PosDNF (2 * n * n)).length + todo.length * (m * L) ≤ n * L₀ * (m * L) := by
    rw [List.length_nil, Nat.zero_add]
    exact Nat.mul_le_mul_right (m * L) htodo_len
  let r1 := composeBaseTotAux hn hk hW₀ hL₀_pos hL₀ hW₀_w hrel hw_h hL_h side hside hS u
    todo [] htodo_w (fun _ h => nomatch h) (fun _ h => nomatch h) htodo_len hcap
    r0.builder r0.idx idx_h (fun v => r0.liftIdx (hih v)) r0.derived_eq
  (r0.chain r1).relax (by
    have hmul : todo.length * (m * L + 2) ≤ n * L₀ * (m * L + 2) :=
      Nat.mul_le_mul_right _ htodo_len
    omega) (by
    have hst0_sz : dnfSize st0.dnf ≤ n * L₀ * (W + W₀ + 1) + S + 4 := by
      dsimp only [st0, ResKStep.dnf, wLine]
      have h1 := pww_dnfSize_append_le (posDNFToResK (todo.map Prod.snd) ++ posDNFToResK []) side
      have h2 := pww_dnfSize_append_le (posDNFToResK (todo.map Prod.snd)) (posDNFToResK [])
      have h3 := dnfSize_posDNFToResK_le (W := W + W₀) (todo.map Prod.snd) fun s hs => by
        obtain ⟨va, hva, rfl⟩ := List.mem_map.mp hs
        have := hW₀_w u va.1 va.2 (htodo_w va hva); omega
      rw [List.length_map] at h3
      have hnil : dnfSize (posDNFToResK ([] : PosDNF (2 * n * n))) = 1 := rfl
      have h4 := Nat.mul_le_mul_right (W + W₀ + 1) htodo_len
      omega
    have hst0_bound : dnfSize st0.dnf ≤ 1 * (4 * ((n * L₀ + 1) * (m * L + 2) *
        ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20))) :=
      qpw_composeBase_st0_bound n m L₀ W₀ W L S (dnfSize st0.dnf) hst0_sz
    dsimp only [composeBaseTotSym]
    calc dnfSize st0.dnf + (todo.length + 1) * (4 * ((n * L₀ + 1) * (m * L + 2) *
            ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20)))
        ≤ 1 * (4 * ((n * L₀ + 1) * (m * L + 2) *
            ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20))) +
          (todo.length + 1) * (4 * ((n * L₀ + 1) * (m * L + 2) *
            ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20))) :=
          Nat.add_le_add_right hst0_bound _
      _ = (1 + (todo.length + 1)) * (4 * ((n * L₀ + 1) * (m * L + 2) *
            ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20))) :=
          (Nat.add_mul 1 (todo.length + 1) _).symm
      _ ≤ (n * L₀ + 2) * (4 * ((n * L₀ + 1) * (m * L + 2) *
            ((n * L₀ * (m * L + 1) + 1) * (W + W₀ + 2) + S + 20))) :=
          Nat.mul_le_mul_right _ (by omega))

private def halvingSplitLeftGen {N n m : Nat} (h : Fin n → Fin m → PosDNF N) (mid : Nat)
    (hmid : mid ≤ m) : Fin n → Fin mid → PosDNF N :=
  fun y j => h y ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmid⟩

private def halvingLiftHGen {n m : Nat} (hn : 1 ≤ n) (x : Fin n)
    (h : Fin n → Fin m → PosDNF (2 * n * n)) : Fin n → Fin m → PosDNF (2 * n * n) :=
  fun y j => (List.finRange n).flatMap fun v =>
    (iterDoubleSqRel n hn (pairSq n x y) v).flatMap fun a => (h v j).map (a ++ ·)

private def halvingRightCollapseGen {n m : Nat} (hn : 1 ≤ n)
    (h : Fin n → Fin m → PosDNF (2 * n * n))
    (mid m₂ : Nat) (hm : ∀ j : Fin m₂, mid + j.val < m) :
    Fin n → Fin m₂ → PosDNF (2 * n * n) :=
  fun x j => (List.finRange n).flatMap fun y => halvingLiftHGen hn x h y ⟨mid + j.val, hm j⟩

private theorem halvingLiftHGen_width_le {n m W₀ W : Nat} (hn : 1 ≤ n) (x : Fin n)
    (hW₀_w : ∀ u v, ∀ a ∈ iterDoubleSqRel n hn u v, a.length ≤ W₀)
    {h : Fin n → Fin m → PosDNF (2 * n * n)} (hw : ∀ v j, ∀ s ∈ h v j, s.length ≤ W)
    (y : Fin n) (j : Fin m) : ∀ s ∈ halvingLiftHGen hn x h y j, s.length ≤ W + W₀ := by
  intro s hs
  obtain ⟨v, _, hs1⟩ := List.mem_flatMap.mp hs
  obtain ⟨a, ha, hs2⟩ := List.mem_flatMap.mp hs1
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs2
  rw [List.length_append]
  have := hw v j t ht; have := hW₀_w (pairSq n x y) v a ha; omega

private theorem halvingLiftHGen_length_le {n m L₀ L : Nat} (hn : 1 ≤ n) (x : Fin n)
    (hL₀ : ∀ u v, (iterDoubleSqRel n hn u v).length ≤ L₀)
    {h : Fin n → Fin m → PosDNF (2 * n * n)} (hL : ∀ v j, (h v j).length ≤ L)
    (y : Fin n) (j : Fin m) : (halvingLiftHGen hn x h y j).length ≤ n * L₀ * L := by
  dsimp only [halvingLiftHGen]
  refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange n) _ (L₀ * L) fun v _ => ?_) ?_
  · refine Nat.le_trans (wphp_flatMap_length_le_of _ _ L fun a _ => by
      rw [List.length_map]; exact hL v j) ?_
    exact Nat.mul_le_mul_right L (hL₀ (pairSq n x y) v)
  · rw [List.length_finRange, Nat.mul_assoc]

private theorem halvingLiftHGen_hcw {n m : Nat} (hn : 1 ≤ n) (x : Fin n)
    {h : Fin n → Fin m → PosDNF (2 * n * n)} (hhcw : HasConflictWitnessGen h) :
    HasConflictWitnessGen (halvingLiftHGen hn x h) := by
  intro y₁ y₂ hy j t₁ ht₁ t₂ ht₂
  dsimp only [halvingLiftHGen] at ht₁ ht₂
  obtain ⟨v₁, _, hs1⟩ := List.mem_flatMap.mp ht₁
  obtain ⟨a₁, ha₁, hm1⟩ := List.mem_flatMap.mp hs1
  obtain ⟨s₁, hsm1, rfl⟩ := List.mem_map.mp hm1
  obtain ⟨v₂, _, hs2⟩ := List.mem_flatMap.mp ht₂
  obtain ⟨a₂, ha₂, hm2⟩ := List.mem_flatMap.mp hs2
  obtain ⟨s₂, hsm2, rfl⟩ := List.mem_map.mp hm2
  by_cases hv : v₁ = v₂
  · subst hv
    have hpne : pairSq n x y₁ ≠ pairSq n x y₂ := fun heq => hy (pairSq_inj heq).2
    obtain ⟨p₁, p₂, q, hp, hp1, hp2⟩ := iterDoubleSqRel_hcw hn hpne v₁ a₁ ha₁ a₂ ha₂
    exact ⟨p₁, p₂, q, hp, List.mem_append_left _ hp1, List.mem_append_left _ hp2⟩
  · obtain ⟨p₁, p₂, q, hp, hp1, hp2⟩ := hhcw hv j s₁ hsm1 s₂ hsm2
    exact ⟨p₁, p₂, q, hp, List.mem_append_right _ hp1, List.mem_append_right _ hp2⟩

private theorem halvingRightCollapseGen_width_le {n m W₀ W : Nat} (hn : 1 ≤ n)
    (hW₀_w : ∀ u v, ∀ a ∈ iterDoubleSqRel n hn u v, a.length ≤ W₀)
    {h : Fin n → Fin m → PosDNF (2 * n * n)} (hw : ∀ v j, ∀ s ∈ h v j, s.length ≤ W)
    (mid m₂ : Nat) (hm : ∀ j : Fin m₂, mid + j.val < m) (x : Fin n) (j : Fin m₂) :
    ∀ s ∈ halvingRightCollapseGen hn h mid m₂ hm x j, s.length ≤ W + W₀ := by
  intro s hs
  obtain ⟨y, _, hsy⟩ := List.mem_flatMap.mp hs
  exact halvingLiftHGen_width_le hn x hW₀_w hw y ⟨mid + j.val, hm j⟩ s hsy

private theorem halvingRightCollapseGen_length_le {n m L₀ L : Nat} (hn : 1 ≤ n)
    (hL₀ : ∀ u v, (iterDoubleSqRel n hn u v).length ≤ L₀)
    {h : Fin n → Fin m → PosDNF (2 * n * n)} (hL : ∀ v j, (h v j).length ≤ L)
    (mid m₂ : Nat) (hm : ∀ j : Fin m₂, mid + j.val < m) (x : Fin n) (j : Fin m₂) :
    (halvingRightCollapseGen hn h mid m₂ hm x j).length ≤ n * (n * L₀ * L) := by
  dsimp only [halvingRightCollapseGen]
  refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange n) _ (n * L₀ * L) fun y _ =>
    halvingLiftHGen_length_le hn x hL₀ hL y ⟨mid + j.val, hm j⟩) ?_
  rw [List.length_finRange]

private theorem halvingRightCollapseGen_hcw {n m : Nat} (hn : 1 ≤ n)
    {h : Fin n → Fin m → PosDNF (2 * n * n)} (hhcw : HasConflictWitnessGen h)
    (mid m₂ : Nat) (hm : ∀ j : Fin m₂, mid + j.val < m) :
    HasConflictWitnessGen (halvingRightCollapseGen hn h mid m₂ hm) := by
  intro x₁ x₂ hx j t₁ ht₁ t₂ ht₂
  dsimp only [halvingRightCollapseGen, halvingLiftHGen] at ht₁ ht₂
  obtain ⟨y₁, _, hty1⟩ := List.mem_flatMap.mp ht₁
  obtain ⟨v₁, _, hs1⟩ := List.mem_flatMap.mp hty1
  obtain ⟨a₁, ha₁, hm1⟩ := List.mem_flatMap.mp hs1
  obtain ⟨s₁, hsm1, rfl⟩ := List.mem_map.mp hm1
  obtain ⟨y₂, _, hty2⟩ := List.mem_flatMap.mp ht₂
  obtain ⟨v₂, _, hs2⟩ := List.mem_flatMap.mp hty2
  obtain ⟨a₂, ha₂, hm2⟩ := List.mem_flatMap.mp hs2
  obtain ⟨s₂, hsm2, rfl⟩ := List.mem_map.mp hm2
  by_cases hv : v₁ = v₂
  · subst hv
    have hpne : pairSq n x₁ y₁ ≠ pairSq n x₂ y₂ := fun heq => hx (pairSq_inj heq).1
    obtain ⟨p₁, p₂, q, hp, hp1, hp2⟩ := iterDoubleSqRel_hcw hn hpne v₁ a₁ ha₁ a₂ ha₂
    exact ⟨p₁, p₂, q, hp, List.mem_append_left _ hp1, List.mem_append_left _ hp2⟩
  · obtain ⟨p₁, p₂, q, hp, hp1, hp2⟩ := hhcw hv ⟨mid + j.val, hm j⟩ s₁ hsm1 s₂ hsm2
    exact ⟨p₁, p₂, q, hp, List.mem_append_right _ hp1, List.mem_append_right _ hp2⟩

private def halvingGenSideCap (n W₀ L₀ W L S : Nat) : Nat :=
  n * n * (n * L₀ * L) * (W + W₀ + 2) + S + 8

private def halvingGenM1Sym (W L S : Nat) : Nat :=
  L * ((L + 2) * ((L + L) * (W + 1) + 2 * W + S + 20)) + 16

private def halvingGenBuildXSym (n W₀ L₀ W L S : Nat) : Nat :=
  n * composeBaseTotSym n n W₀ L₀ W L S +
    n * (halvingGenSideCap n W₀ L₀ W L S + n * (n * L₀ * L) * (W + W₀ + 2) + S + 16) + 16

private def halvingGenStepCap (n L₀ : Nat) : Nat → Nat → Nat
  | 0, L => L * (3 * L + 2) + 2
  | t + 1, L =>
      L * (3 * L + 2) +
      n * (n * (n * L₀ * (n * L + 2) + 3) + halvingGenStepCap n L₀ t (n * (n * L₀ * L))) +
      halvingGenStepCap n L₀ t (n * (n * L₀ * L)) + n + 4

private def halvingGenSymBound (n W₀ L₀ : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, W, L, S => halvingGenM1Sym W L S + 4
  | t + 1, W, L, S =>
      let W' := W + W₀
      let L' := n * (n * L₀ * L)
      let S' := halvingGenSideCap n W₀ L₀ W L S
      halvingGenM1Sym W L S +
      n * (halvingGenBuildXSym n W₀ L₀ W L S + halvingGenSymBound n W₀ L₀ t W' L' S') +
      halvingGenSymBound n W₀ L₀ t W' L' S + 8

private theorem halvingGenStepCap_mono {n L₀ t L₁ L₂ : Nat} (hL : L₁ ≤ L₂) :
    halvingGenStepCap n L₀ t L₁ ≤ halvingGenStepCap n L₀ t L₂ := by
  induction t generalizing L₁ L₂ with
  | zero =>
      dsimp only [halvingGenStepCap]
      have h1 := Nat.mul_le_mul hL (by omega : 3 * L₁ + 2 ≤ 3 * L₂ + 2)
      omega
  | succ t ih =>
      dsimp only [halvingGenStepCap]
      have hbase := Nat.mul_le_mul hL (by omega : 3 * L₁ + 2 ≤ 3 * L₂ + 2)
      have hL' : n * (n * L₀ * L₁) ≤ n * (n * L₀ * L₂) :=
        Nat.mul_le_mul_left n (Nat.mul_le_mul_left (n * L₀) hL)
      have hrec := ih hL'
      have hx : n * L₀ * (n * L₁ + 2) + 3 ≤ n * L₀ * (n * L₂ + 2) + 3 := by
        have hm1 : n * L₁ + 2 ≤ n * L₂ + 2 := by
          have := Nat.mul_le_mul_left n hL; omega
        have hm2 := Nat.mul_le_mul_left (n * L₀) hm1
        omega
      have hx2 := Nat.mul_le_mul_left n (Nat.add_le_add (Nat.mul_le_mul_left n hx) hrec)
      omega

private theorem halvingGenSymBound_mono {n W₀ L₀ t W L S₁ S₂ : Nat} (hS : S₁ ≤ S₂) :
    halvingGenSymBound n W₀ L₀ t W L S₁ ≤ halvingGenSymBound n W₀ L₀ t W L S₂ := by
  induction t generalizing W L S₁ S₂ with
  | zero =>
      dsimp only [halvingGenSymBound, halvingGenM1Sym]
      have h1 := Nat.mul_le_mul_left L (Nat.mul_le_mul_left (L + 2)
        (by omega : (L + L) * (W + 1) + 2 * W + S₁ + 20 ≤
          (L + L) * (W + 1) + 2 * W + S₂ + 20))
      omega
  | succ t ih =>
      dsimp only [halvingGenSymBound]
      have hm1 : halvingGenM1Sym W L S₁ ≤ halvingGenM1Sym W L S₂ := by
        dsimp only [halvingGenM1Sym]
        have := Nat.mul_le_mul_left L (Nat.mul_le_mul_left (L + 2)
          (by omega : (L + L) * (W + 1) + 2 * W + S₁ + 20 ≤
            (L + L) * (W + 1) + 2 * W + S₂ + 20))
        omega
      have hsc : halvingGenSideCap n W₀ L₀ W L S₁ ≤ halvingGenSideCap n W₀ L₀ W L S₂ := by
        dsimp only [halvingGenSideCap]; omega
      have hbx : halvingGenBuildXSym n W₀ L₀ W L S₁ ≤ halvingGenBuildXSym n W₀ L₀ W L S₂ := by
        dsimp only [halvingGenBuildXSym, composeBaseTotSym]
        have hc : (n * L₀ + 2) * (4 * ((n * L₀ + 1) * (n * L + 2) *
            ((n * L₀ * (n * L + 1) + 1) * (W + W₀ + 2) + S₁ + 20))) ≤
            (n * L₀ + 2) * (4 * ((n * L₀ + 1) * (n * L + 2) *
            ((n * L₀ * (n * L + 1) + 1) * (W + W₀ + 2) + S₂ + 20))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ (by omega)))
        have h1 := Nat.mul_le_mul_left n hc
        have h2 := Nat.mul_le_mul_left n (by omega :
          halvingGenSideCap n W₀ L₀ W L S₁ + n * (n * L₀ * L) * (W + W₀ + 2) + S₁ + 16 ≤
          halvingGenSideCap n W₀ L₀ W L S₂ + n * (n * L₀ * L) * (W + W₀ + 2) + S₂ + 16)
        omega
      have hr1 := @ih (W + W₀) (n * (n * L₀ * L)) _ _ hsc
      have hr2 := @ih (W + W₀) (n * (n * L₀ * L)) _ _ hS
      have hadd := Nat.mul_le_mul_left n (Nat.add_le_add hbx hr1)
      omega

private def solveHalvingGenM0 {n m k : Nat} (hn : 2 ≤ n) (hm0 : m = 0)
    (b : ResKBuilder k (wphpSurplusCNF (2 * n) n))
    (h : Fin n → Fin m → PosDNF (2 * n * n))
    (side : ResKDNF (2 * n * n)) (idx_h : Fin n → Nat)
    (hih : ∀ v, b.derived[idx_h v]? = some (posDNFToResK ((List.finRange m).flatMap (h v)) ++ side)) :
    ResKExt b side 0 0 :=
  { builder := b
    idx := idx_h ⟨0, by omega⟩
    ext := []
    steps_eq := (List.append_nil _).symm
    derived_eq := by
      have h0 := hih ⟨0, by omega⟩
      subst hm0
      simpa [posDNFToResK] using h0
    ext_len := Nat.zero_le _
    ext_sym := Nat.zero_le _ }

private def solveHalvingGenM1 {n k m W L S : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hm1 : m = 1) (hWk : W ≤ k)
    (h : Fin n → Fin m → PosDNF (2 * n * n))
    (hw : ∀ v j, ∀ s ∈ h v j, s.length ≤ W)
    (hL : ∀ v j, (h v j).length ≤ L)
    (hhcw : HasConflictWitnessGen h)
    (side : ResKDNF (2 * n * n)) (hside : isKDNF k side = true) (hS : dnfSize side ≤ S)
    (b : ResKBuilder k (wphpSurplusCNF (2 * n) n)) (idx_h : Fin n → Nat)
    (hih : ∀ v, b.derived[idx_h v]? = some (posDNFToResK ((List.finRange m).flatMap (h v)) ++ side)) :
    ResKExt b side (L * (3 * L + 2)) (halvingGenM1Sym W L S) :=
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let j0 : Fin m := ⟨0, by rw [hm1]; exact Nat.one_pos⟩
  have hvne : v0 ≠ v1 := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [v0, v1] at hval
    omega
  have hfr : List.finRange m = [j0] := by
    subst hm1
    apply List.ext_getElem
    · simp
    · intro i hi _; simp [Fin.ext_iff]
  have h0eq : b.derived[idx_h v0]? = some (posDNFToResK (h v0 j0) ++ side) := by
    have := hih v0; rw [hfr, List.flatMap_singleton] at this; exact this
  have h1eq : b.derived[idx_h v1]? = some (posDNFToResK (h v1 j0) ++ side) := by
    have := hih v1; rw [hfr, List.flatMap_singleton] at this; exact this
  let rCut := resK_cut_m1_loopGen hk (by omega) hWk (h v1 j0)
    (fun s hs => hw v1 j0 s hs) (hL v1 j0) side hside hS
    (h v0 j0) (fun s hs => hw v0 j0 s hs)
    (fun t₁ ht₁ t₂ ht₂ => hhcw hvne j0 t₁ ht₁ t₂ ht₂)
    b (idx_h v0) (idx_h v1) h0eq h1eq
  rCut.relax (Nat.mul_le_mul (hL v0 j0) (Nat.le_refl _)) (by
    dsimp only [halvingGenM1Sym]
    have hlen := hL v0 j0
    have h0 : ((h v0 j0).length + L) * (W + 1) ≤ (L + L) * (W + 1) :=
      Nat.mul_le_mul_right (W + 1) (by omega)
    have hmul1 : ((h v0 j0).length + L) * (W + 1) + 2 * W + S + 20 ≤
        (L + L) * (W + 1) + 2 * W + S + 20 := by omega
    have hmul2 := Nat.mul_le_mul hlen (Nat.mul_le_mul_left (L + 2) hmul1)
    exact Nat.le_trans hmul2 (Nat.le_add_right _ 16))

private theorem qpw_one_le_of_two_le {n : Nat} (hn : 2 ≤ n) : 1 ≤ n :=
  Nat.le_trans (by decide : 1 ≤ 2) hn

private theorem qpw_weakenLeft_sym_bound
    (n L₀ W₀ W L S lenL lenR dL dR dS dTot dS' : Nat)
    (hlenL : lenL ≤ n * (n * L₀ * L)) (hlenR : lenR ≤ n * n * (n * L₀ * L))
    (hdL : dL ≤ lenL * (W + W₀ + 1) + 1) (hdR : dR ≤ lenR * (W + W₀ + 1) + 1)
    (hdS : dS ≤ S) (h1 : dTot ≤ dL + dS') (h2 : dS' ≤ dR + dS) :
    dTot ≤ halvingGenSideCap n W₀ L₀ W L S + n * (n * L₀ * L) * (W + W₀ + 2) + S + 16 := by
  have hmL := Nat.mul_le_mul_right (W + W₀ + 1) hlenL
  have hmR := Nat.mul_le_mul_right (W + W₀ + 1) hlenR
  have hwL : n * (n * L₀ * L) * (W + W₀ + 1) ≤ n * (n * L₀ * L) * (W + W₀ + 2) :=
    Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hwR : n * n * (n * L₀ * L) * (W + W₀ + 1) ≤ n * n * (n * L₀ * L) * (W + W₀ + 2) :=
    Nat.mul_le_mul_left _ (Nat.le_succ _)
  dsimp only [halvingGenSideCap]
  omega

private theorem qpw_sideX_sz_bound
    (n L₀ W₀ W L S lenR dR dS dTot : Nat)
    (hlenR : lenR ≤ n * n * (n * L₀ * L))
    (hdR : dR ≤ lenR * (W + W₀ + 1) + 1) (hdS : dS ≤ S)
    (h1 : dTot ≤ dR + dS) :
    dTot ≤ halvingGenSideCap n W₀ L₀ W L S := by
  have hm := Nat.mul_le_mul_right (W + W₀ + 1) hlenR
  have hw' : n * n * (n * L₀ * L) * (W + W₀ + 1) ≤ n * n * (n * L₀ * L) * (W + W₀ + 2) :=
    Nat.mul_le_mul_left _ (Nat.le_succ _)
  dsimp only [halvingGenSideCap]
  omega

private theorem qpw_buildRoot_sym_bound
    (n L₀ W₀ lenV dTot : Nat)
    (hlen : lenV ≤ n * L₀) (hdTot : dTot ≤ lenV * (W₀ + 1) + 1) :
    dTot ≤ n * L₀ * (W₀ + 1) + 4 := by
  have hm := Nat.mul_le_mul_right (W₀ + 1) hlen
  omega

private theorem qpw_len_add_one {a b c : Nat} (ha : a ≤ 1) (hb : b ≤ c) : a + b ≤ c + 1 := by
  omega

private theorem qpw_sym_add_mul {a b c k : Nat} (ha : a ≤ c) (hb : b ≤ k * c) :
    a + b ≤ (k + 1) * c := by
  rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (k * c) c]
  exact Nat.add_le_add ha hb

private theorem qpw_two_pow_mul_add_self {a b U : Nat} (h : a + 1 = b) :
    2 ^ b * U = 2 ^ a * U + 2 ^ a * U := by
  rw [← h, Nat.pow_succ, Nat.mul_comm _ 2, Nat.two_mul, Nat.add_mul]

private theorem qpw_m0_step_cap_pos (n L₀ t L : Nat) :
    0 ≤ halvingGenStepCap n L₀ t L := Nat.zero_le _

private theorem qpw_m0_sym_pos (n W₀ L₀ t W L S : Nat) :
    0 ≤ halvingGenSymBound n W₀ L₀ t W L S := Nat.zero_le _

private theorem qpw_m1_step_cap_le (n L₀ t L : Nat) :
    L * (3 * L + 2) ≤ halvingGenStepCap n L₀ t L := by
  cases t with
  | zero => dsimp only [halvingGenStepCap]; exact Nat.le_add_right _ _
  | succ t => dsimp only [halvingGenStepCap]; omega

private theorem qpw_m1_sym_bound_le (n W₀ L₀ t W L S : Nat) :
    halvingGenM1Sym W L S ≤ halvingGenSymBound n W₀ L₀ t W L S := by
  cases t <;> (dsimp only [halvingGenSymBound]; omega)

private theorem qpw_solve_succ_ext_len (n L₀ t L xLen rLen : Nat) :
    xLen ≤ n * (n * (n * L₀ * (n * L + 2) + 3) + halvingGenStepCap n L₀ t (n * (n * L₀ * L))) →
    rLen ≤ halvingGenStepCap n L₀ t (n * (n * L₀ * L)) →
    xLen + rLen ≤ halvingGenStepCap n L₀ (t + 1) L := by
  intro hx hr
  dsimp only [halvingGenStepCap]
  omega

private theorem qpw_solve_succ_ext_sym (n W₀ L₀ t W L S xSym rSym : Nat) :
    xSym ≤ n * (halvingGenBuildXSym n W₀ L₀ W L S +
      halvingGenSymBound n W₀ L₀ t (W + W₀) (n * (n * L₀ * L))
        (halvingGenSideCap n W₀ L₀ W L S)) →
    rSym ≤ halvingGenSymBound n W₀ L₀ t (W + W₀) (n * (n * L₀ * L)) S →
    xSym + rSym ≤ halvingGenSymBound n W₀ L₀ (t + 1) W L S := by
  intro hx hr
  dsimp only [halvingGenSymBound]
  omega

private def buildHalvingXLoopGen {n m k W₀ L₀ W L S : Nat}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hW₀ : W + W₀ ≤ k)
    (hm_n : m ≤ n) (hL₀_pos : 1 ≤ L₀)
    (hL₀ : ∀ u v, (iterDoubleSqRel n (qpw_one_le_of_two_le hn) u v).length ≤ L₀)
    (hW₀_w : ∀ u v, ∀ a ∈ iterDoubleSqRel n (qpw_one_le_of_two_le hn) u v, a.length ≤ W₀)
    (h : Fin n → Fin m → PosDNF (2 * n * n))
    (hw : ∀ v j, ∀ s ∈ h v j, s.length ≤ W)
    (hL : ∀ v j, (h v j).length ≤ L)
    (side : ResKDNF (2 * n * n)) (hside : isKDNF k side = true) (hS : dnfSize side ≤ S)
    (idx_base : Fin (n * n) → Nat) (idx_h : Fin n → Nat) (x : Fin n) :
    ∀ (ys : List (Fin n)) (b : ResKBuilder k (wphpSurplusCNF (2 * n) n)) (idxOut : Fin n → Nat),
      (∀ u, b.derived[idx_base u]? = some (posDNFRelTotResK (iterDoubleSqRel n (qpw_one_le_of_two_le hn)) u)) →
      (∀ v, b.derived[idx_h v]? = some (posDNFToResK ((List.finRange m).flatMap (h v)) ++ side)) →
      (∀ y, y ∉ ys → b.derived[idxOut y]? =
        some (posDNFToResK ((List.finRange m).flatMap (halvingLiftHGen (qpw_one_le_of_two_le hn) x h y)) ++ side)) →
      ResKIndexedExt b
        (fun b' out => ∀ y, b'.derived[out y]? =
          some (posDNFToResK ((List.finRange m).flatMap (halvingLiftHGen (qpw_one_le_of_two_le hn) x h y)) ++ side))
        (ys.length * (n * L₀ * (m * L + 2) + 2))
        (ys.length * composeBaseTotSym n m W₀ L₀ W L S)
  | [], b, idxOut, _, _, hout =>
      { builder := b
        ext := []
        idxOut := idxOut
        steps_eq := (List.append_nil _).symm
        ext_len := by simp
        ext_sym := Nat.zero_le _
        prop := fun y => hout y (fun hy => nomatch hy) }
  | y :: rest, b, idxOut, hbase, hih, hout =>
      let hn1 := qpw_one_le_of_two_le hn
      let r0 := composeBaseTot hn1 hk hW₀ hL₀_pos hL₀ hW₀_w h hw hL
        side hside hS b idx_base idx_h (pairSq n x y) (hbase _) hih
      let idxOut' : Fin n → Nat := fun z => if z = y then r0.idx else idxOut z
      have hout' : ∀ z, z ∉ rest → r0.builder.derived[idxOut' z]? =
          some (posDNFToResK ((List.finRange m).flatMap (halvingLiftHGen hn1 x h z)) ++ side) := by
        intro z hz
        dsimp only [idxOut']
        by_cases hzy : z = y
        · subst hzy; simp only [ite_true]
          exact r0.derived_eq
        · simp only [hzy, ite_false]
          exact r0.liftIdx (hout z fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hzy rfl
            · exact hz hr)
      let recRes := buildHalvingXLoopGen hn hk hW₀ hm_n hL₀_pos hL₀ hW₀_w h hw hL side hside hS
        idx_base idx_h x rest r0.builder idxOut'
        (fun u => r0.liftIdx (hbase u)) (fun v => r0.liftIdx (hih v)) hout'
      { builder := recRes.builder
        ext := r0.ext ++ recRes.ext
        idxOut := recRes.idxOut
        steps_eq := by rw [recRes.steps_eq, r0.steps_eq, List.append_assoc]
        ext_len := by
          change (r0.ext ++ recRes.ext).length ≤ (rest.length + 1) * (n * L₀ * (m * L + 2) + 2)
          rw [List.length_append]
          calc r0.ext.length + recRes.ext.length
              ≤ (n * L₀ * (m * L + 2) + 2) + rest.length * (n * L₀ * (m * L + 2) + 2) :=
                Nat.add_le_add r0.ext_len recRes.ext_len
            _ = (rest.length + 1) * (n * L₀ * (m * L + 2) + 2) := by ring
        ext_sym := by
          change resKStepsSymbolSize (r0.ext ++ recRes.ext) ≤
            (rest.length + 1) * composeBaseTotSym n m W₀ L₀ W L S
          rw [WeakPigeonholeComposition.resKStepsSymbolSize_append]
          calc resKStepsSymbolSize r0.ext + resKStepsSymbolSize recRes.ext
              ≤ composeBaseTotSym n m W₀ L₀ W L S +
                  rest.length * composeBaseTotSym n m W₀ L₀ W L S :=
                Nat.add_le_add r0.ext_sym recRes.ext_sym
            _ = (rest.length + 1) * composeBaseTotSym n m W₀ L₀ W L S := by ring
        prop := recRes.prop }

private def weakenLeftXStepGen {n m mid m₂ k W₀ L₀ W L S : Nat}
    (hn : 2 ≤ n) (_hk : 1 ≤ k) (hW₀ : W + W₀ ≤ k)
    (hm_n : m ≤ n) (hmid : mid ≤ m) (hm2 : ∀ j : Fin m₂, mid + j.val < m)
    (hsplit : ∀ j : Fin m, j.val < mid ∨ ∃ j₂ : Fin m₂, mid + j₂.val = j.val)
    (hL₀ : ∀ u v, (iterDoubleSqRel n (qpw_one_le_of_two_le hn) u v).length ≤ L₀)
    (hW₀_w : ∀ u v, ∀ a ∈ iterDoubleSqRel n (qpw_one_le_of_two_le hn) u v, a.length ≤ W₀)
    (h : Fin n → Fin m → PosDNF (2 * n * n))
    (hw : ∀ v j, ∀ s ∈ h v j, s.length ≤ W)
    (hL : ∀ v j, (h v j).length ≤ L)
    (side : ResKDNF (2 * n * n)) (hside : isKDNF k side = true) (hS : dnfSize side ≤ S)
    (x y : Fin n) (hm2_n : m₂ ≤ n)
    (b : ResKBuilder k (wphpSurplusCNF (2 * n) n)) (idxLift_y : Nat)
    (hlift : b.derived[idxLift_y]? =
      some (posDNFToResK ((List.finRange m).flatMap (halvingLiftHGen (qpw_one_le_of_two_le hn) x h y)) ++ side)) :
    ResKExt b
      (posDNFToResK ((List.finRange mid).flatMap
        (halvingSplitLeftGen (halvingLiftHGen (qpw_one_le_of_two_le hn) x h) mid hmid y)) ++
        (posDNFToResK ((List.finRange m₂).flatMap
          (halvingRightCollapseGen (qpw_one_le_of_two_le hn) h mid m₂ hm2 x)) ++ side))
      1 (halvingGenSideCap n W₀ L₀ W L S + n * (n * L₀ * L) * (W + W₀ + 2) + S + 16) :=
  let hn1 := qpw_one_le_of_two_le hn
  let sideX := posDNFToResK ((List.finRange m₂).flatMap
    (halvingRightCollapseGen hn1 h mid m₂ hm2 x)) ++ side
  let target := posDNFToResK ((List.finRange mid).flatMap
    (halvingSplitLeftGen (halvingLiftHGen hn1 x h) mid hmid y)) ++ sideX
  have hrc_w : ∀ s ∈ (List.finRange m₂).flatMap
      (halvingRightCollapseGen hn1 h mid m₂ hm2 x), s.length ≤ W + W₀ := by
    intro s hs
    obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
    exact halvingRightCollapseGen_width_le hn1 hW₀_w hw mid m₂ hm2 x j s hsj
  have hleft_w : ∀ s ∈ (List.finRange mid).flatMap
      (halvingSplitLeftGen (halvingLiftHGen hn1 x h) mid hmid y), s.length ≤ W + W₀ := by
    intro s hs
    obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
    exact halvingLiftHGen_width_le hn1 x hW₀_w hw y _ s hsj
  have htarget_k : isKDNF k target = true :=
    qpw_isKDNF_append (isKDNF_posDNFToResK _ fun s hs => Nat.le_trans (hleft_w s hs) hW₀)
      (qpw_isKDNF_append (isKDNF_posDNFToResK _ fun s hs => Nat.le_trans (hrc_w s hs) hW₀) hside)
  let st : ResKStep (2 * n * n) := .weaken idxLift_y target
  have hsv : st.isValid k (wphpSurplusCNF (2 * n) n) b.derived = true := by
    dsimp only [st, ResKStep.isValid]
    rw [hlift]
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
    refine ⟨htarget_k, fun s hs => ⟨s, ?_, qpw_termSubBool_self s⟩⟩
    rcases List.mem_append.mp hs with h1 | h2
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h1
      obtain ⟨j, _, htj⟩ := List.mem_flatMap.mp ht
      rcases hsplit j with hlt | ⟨j₂, hj₂⟩
      · refine List.mem_append_left _ (List.mem_map_of_mem (List.mem_flatMap.mpr
          ⟨⟨j.val, hlt⟩, List.mem_finRange _, htj⟩))
      · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem ?_))
        refine List.mem_flatMap.mpr ⟨j₂, List.mem_finRange j₂, ?_⟩
        refine List.mem_flatMap.mpr ⟨y, List.mem_finRange y, ?_⟩
        have hj_eq : (⟨mid + j₂.val, hm2 j₂⟩ : Fin m) = j := Fin.ext hj₂
        rw [hj_eq]; exact htj
    · exact List.mem_append_right _ (List.mem_append_right _ h2)
  have hsym_st : dnfSize st.dnf ≤
      halvingGenSideCap n W₀ L₀ W L S + n * (n * L₀ * L) * (W + W₀ + 2) + S + 16 := by
    dsimp only [st, ResKStep.dnf, target, sideX]
    have hlenL : ((List.finRange mid).flatMap
        (halvingSplitLeftGen (halvingLiftHGen hn1 x h) mid hmid y)).length ≤
        n * (n * L₀ * L) := by
      refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange mid) _ (n * L₀ * L) fun j _ =>
        halvingLiftHGen_length_le hn1 x hL₀ hL y _) ?_
      rw [List.length_finRange]
      exact Nat.mul_le_mul_right _ (Nat.le_trans hmid hm_n)
    have hlenR : ((List.finRange m₂).flatMap
        (halvingRightCollapseGen hn1 h mid m₂ hm2 x)).length ≤
        n * n * (n * L₀ * L) := by
      refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange m₂) _ (n * (n * L₀ * L))
        fun j _ => halvingRightCollapseGen_length_le hn1 hL₀ hL mid m₂ hm2 x j) ?_
      rw [List.length_finRange]
      calc m₂ * (n * (n * L₀ * L))
          ≤ n * (n * (n * L₀ * L)) := Nat.mul_le_mul_right _ hm2_n
        _ = n * n * (n * L₀ * L) := by ring
    exact qpw_weakenLeft_sym_bound n L₀ W₀ W L S _ _ _ _ _ _ _ hlenL hlenR
      (dnfSize_posDNFToResK_le _ hleft_w) (dnfSize_posDNFToResK_le _ hrc_w) hS
      (pww_dnfSize_append_le _ _) (pww_dnfSize_append_le _ _)
  (ResKExt.ofPush b st hsv).relax (Nat.le_refl 1) hsym_st

private def weakenLeftXLoopGen {n m mid m₂ k W₀ L₀ W L S : Nat}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hW₀ : W + W₀ ≤ k)
    (hm_n : m ≤ n) (hmid : mid ≤ m) (hm2 : ∀ j : Fin m₂, mid + j.val < m)
    (hsplit : ∀ j : Fin m, j.val < mid ∨ ∃ j₂ : Fin m₂, mid + j₂.val = j.val)
    (hL₀ : ∀ u v, (iterDoubleSqRel n (qpw_one_le_of_two_le hn) u v).length ≤ L₀)
    (hW₀_w : ∀ u v, ∀ a ∈ iterDoubleSqRel n (qpw_one_le_of_two_le hn) u v, a.length ≤ W₀)
    (h : Fin n → Fin m → PosDNF (2 * n * n))
    (hw : ∀ v j, ∀ s ∈ h v j, s.length ≤ W)
    (hL : ∀ v j, (h v j).length ≤ L)
    (side : ResKDNF (2 * n * n)) (hside : isKDNF k side = true) (hS : dnfSize side ≤ S)
    (x : Fin n) (hm2_n : m₂ ≤ n) :
    ∀ (ys : List (Fin n)) (b : ResKBuilder k (wphpSurplusCNF (2 * n) n))
      (idxLift idxMap : Fin n → Nat),
      (∀ y, b.derived[idxLift y]? =
        some (posDNFToResK ((List.finRange m).flatMap (halvingLiftHGen (qpw_one_le_of_two_le hn) x h y)) ++ side)) →
      (∀ y, y ∉ ys → b.derived[idxMap y]? =
        some (posDNFToResK ((List.finRange mid).flatMap
          (halvingSplitLeftGen (halvingLiftHGen (qpw_one_le_of_two_le hn) x h) mid hmid y)) ++
          (posDNFToResK ((List.finRange m₂).flatMap
            (halvingRightCollapseGen (qpw_one_le_of_two_le hn) h mid m₂ hm2 x)) ++ side))) →
      ResKIndexedExt b
        (fun b' out => ∀ y, b'.derived[out y]? =
          some (posDNFToResK ((List.finRange mid).flatMap
            (halvingSplitLeftGen (halvingLiftHGen (qpw_one_le_of_two_le hn) x h) mid hmid y)) ++
            (posDNFToResK ((List.finRange m₂).flatMap
              (halvingRightCollapseGen (qpw_one_le_of_two_le hn) h mid m₂ hm2 x)) ++ side)))
        ys.length
        (ys.length * (halvingGenSideCap n W₀ L₀ W L S + n * (n * L₀ * L) * (W + W₀ + 2) + S + 16))
  | [], b, _, idxMap, _, hout =>
      { builder := b
        ext := []
        idxOut := idxMap
        steps_eq := (List.append_nil _).symm
        ext_len := by simp
        ext_sym := Nat.zero_le _
        prop := fun y => hout y (fun hy => nomatch hy) }
  | y :: rest, b, idxLift, idxMap, hlift, hout =>
      let r0 := weakenLeftXStepGen hn hk hW₀ hm_n hmid hm2 hsplit hL₀ hW₀_w h hw hL
        side hside hS x y hm2_n b (idxLift y) (hlift y)
      let idxMap' : Fin n → Nat := fun z => if z = y then r0.idx else idxMap z
      have hout' : ∀ z, z ∉ rest → r0.builder.derived[idxMap' z]? =
          some (posDNFToResK ((List.finRange mid).flatMap
            (halvingSplitLeftGen (halvingLiftHGen (qpw_one_le_of_two_le hn) x h) mid hmid z)) ++
            (posDNFToResK ((List.finRange m₂).flatMap
              (halvingRightCollapseGen (qpw_one_le_of_two_le hn) h mid m₂ hm2 x)) ++ side)) := by
        intro z hz
        dsimp only [idxMap']
        by_cases hzy : z = y
        · subst hzy; simp only [ite_true]; exact r0.derived_eq
        · simp only [hzy, ite_false]
          exact r0.liftIdx (hout z fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hzy rfl
            · exact hz hr)
      let recRes := weakenLeftXLoopGen hn hk hW₀ hm_n hmid hm2 hsplit hL₀ hW₀_w h hw hL
        side hside hS x hm2_n rest r0.builder idxLift idxMap'
        (fun y' => r0.liftIdx (hlift y')) hout'
      { builder := recRes.builder
        ext := r0.ext ++ recRes.ext
        idxOut := recRes.idxOut
        steps_eq := by rw [recRes.steps_eq, r0.steps_eq, List.append_assoc]
        ext_len := by
          change (r0.ext ++ recRes.ext).length ≤ rest.length + 1
          rw [List.length_append]
          exact qpw_len_add_one r0.ext_len recRes.ext_len
        ext_sym := by
          change resKStepsSymbolSize (r0.ext ++ recRes.ext) ≤
            (rest.length + 1) *
              (halvingGenSideCap n W₀ L₀ W L S + n * (n * L₀ * L) * (W + W₀ + 2) + S + 16)
          rw [WeakPigeonholeComposition.resKStepsSymbolSize_append]
          exact qpw_sym_add_mul r0.ext_sym recRes.ext_sym
        prop := recRes.prop }

private def halvingGenXLoop {n m mid m₂ k W₀ L₀ W L S t : Nat}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hW₀ : W + W₀ ≤ k)
    (hm_n : m ≤ n) (hmid : mid ≤ m) (hm2 : ∀ j : Fin m₂, mid + j.val < m)
    (hsplit : ∀ j : Fin m, j.val < mid ∨ ∃ j₂ : Fin m₂, mid + j₂.val = j.val)
    (hL₀_pos : 1 ≤ L₀) (hL₀ : ∀ u v, (iterDoubleSqRel n (qpw_one_le_of_two_le hn) u v).length ≤ L₀)
    (hW₀_w : ∀ u v, ∀ a ∈ iterDoubleSqRel n (qpw_one_le_of_two_le hn) u v, a.length ≤ W₀)
    (h : Fin n → Fin m → PosDNF (2 * n * n))
    (hw : ∀ v j, ∀ s ∈ h v j, s.length ≤ W)
    (hL : ∀ v j, (h v j).length ≤ L)
    (hhcw : HasConflictWitnessGen h)
    (side : ResKDNF (2 * n * n)) (hside : isKDNF k side = true) (hS : dnfSize side ≤ S)
    (idx_base : Fin (n * n) → Nat) (idx_h : Fin n → Nat) (hm2_n : m₂ ≤ n)
    (solveSub : ∀ (h_sub : Fin n → Fin mid → PosDNF (2 * n * n)),
      (∀ v j, ∀ s ∈ h_sub v j, s.length ≤ W + W₀) →
      (∀ v j, (h_sub v j).length ≤ n * (n * L₀ * L)) →
      HasConflictWitnessGen h_sub →
      ∀ (side' : ResKDNF (2 * n * n)), isKDNF k side' = true →
        dnfSize side' ≤ halvingGenSideCap n W₀ L₀ W L S →
      ∀ (b : ResKBuilder k (wphpSurplusCNF (2 * n) n)) (idx_sub : Fin n → Nat),
        (∀ u, b.derived[idx_base u]? = some (posDNFRelTotResK (iterDoubleSqRel n (qpw_one_le_of_two_le hn)) u)) →
        (∀ v, b.derived[idx_sub v]? = some (posDNFToResK ((List.finRange mid).flatMap (h_sub v)) ++ side')) →
        ResKExt b side' (halvingGenStepCap n L₀ t (n * (n * L₀ * L)))
          (halvingGenSymBound n W₀ L₀ t (W + W₀) (n * (n * L₀ * L))
            (halvingGenSideCap n W₀ L₀ W L S))) :
    ∀ (xs : List (Fin n)) (b : ResKBuilder k (wphpSurplusCNF (2 * n) n)) (idxOut : Fin n → Nat),
      (∀ u, b.derived[idx_base u]? = some (posDNFRelTotResK (iterDoubleSqRel n (qpw_one_le_of_two_le hn)) u)) →
      (∀ v, b.derived[idx_h v]? = some (posDNFToResK ((List.finRange m).flatMap (h v)) ++ side)) →
      (∀ x, x ∉ xs → b.derived[idxOut x]? =
        some (posDNFToResK ((List.finRange m₂).flatMap
          (halvingRightCollapseGen (qpw_one_le_of_two_le hn) h mid m₂ hm2 x)) ++ side)) →
      ResKIndexedExt b
        (fun b' out => ∀ x, b'.derived[out x]? =
          some (posDNFToResK ((List.finRange m₂).flatMap
            (halvingRightCollapseGen (qpw_one_le_of_two_le hn) h mid m₂ hm2 x)) ++ side))
        (xs.length * (n * (n * L₀ * (n * L + 2) + 3) + halvingGenStepCap n L₀ t (n * (n * L₀ * L))))
        (xs.length * (halvingGenBuildXSym n W₀ L₀ W L S +
          halvingGenSymBound n W₀ L₀ t (W + W₀) (n * (n * L₀ * L))
            (halvingGenSideCap n W₀ L₀ W L S)))
  | [], b, idxOut, _, _, hout =>
      { builder := b
        ext := []
        idxOut := idxOut
        steps_eq := (List.append_nil _).symm
        ext_len := by simp
        ext_sym := Nat.zero_le _
        prop := fun x => hout x (fun hx => nomatch hx) }
  | x :: rest, b, idxOut, hbase, hih, hout =>
      let rLift := buildHalvingXLoopGen hn hk hW₀ hm_n hL₀_pos hL₀ hW₀_w h hw hL
        side hside hS idx_base idx_h x (List.finRange n) b (fun _ => 0) hbase hih
        (fun y hy => absurd (List.mem_finRange y) hy)
      let rWeak := weakenLeftXLoopGen hn hk hW₀ hm_n hmid hm2 hsplit hL₀ hW₀_w h hw hL
        side hside hS x hm2_n (List.finRange n) rLift.builder rLift.idxOut (fun _ => 0)
        rLift.prop (fun y hy => absurd (List.mem_finRange y) hy)
      let hn1 := qpw_one_le_of_two_le hn
      let sideX := posDNFToResK ((List.finRange m₂).flatMap
        (halvingRightCollapseGen hn1 h mid m₂ hm2 x)) ++ side
      have hrc_w : ∀ s ∈ (List.finRange m₂).flatMap
          (halvingRightCollapseGen hn1 h mid m₂ hm2 x), s.length ≤ W + W₀ := by
        intro s hs
        obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
        exact halvingRightCollapseGen_width_le hn1 hW₀_w hw mid m₂ hm2 x j s hsj
      have hsideX_k : isKDNF k sideX = true :=
        qpw_isKDNF_append (isKDNF_posDNFToResK _ fun s hs => Nat.le_trans (hrc_w s hs) hW₀) hside
      have hsideX_sz : dnfSize sideX ≤ halvingGenSideCap n W₀ L₀ W L S := by
        dsimp only [sideX]
        have hlenR : ((List.finRange m₂).flatMap
            (halvingRightCollapseGen hn1 h mid m₂ hm2 x)).length ≤
            n * n * (n * L₀ * L) := by
          refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange m₂) _ (n * (n * L₀ * L))
            fun j _ => halvingRightCollapseGen_length_le hn1 hL₀ hL mid m₂ hm2 x j) ?_
          rw [List.length_finRange]
          calc m₂ * (n * (n * L₀ * L)) ≤ n * (n * (n * L₀ * L)) := Nat.mul_le_mul_right _ hm2_n
            _ = n * n * (n * L₀ * L) := by ring
        exact qpw_sideX_sz_bound n L₀ W₀ W L S _ _ _ _ hlenR
          (dnfSize_posDNFToResK_le _ hrc_w) hS (pww_dnfSize_append_le _ _)
      let hSub := halvingSplitLeftGen (halvingLiftHGen hn1 x h) mid hmid
      let rSub := solveSub hSub
        (fun y j s hs => halvingLiftHGen_width_le hn1 x hW₀_w hw y _ s hs)
        (fun y j => by
          refine Nat.le_trans (halvingLiftHGen_length_le hn1 x hL₀ hL y _) ?_
          exact Nat.le_mul_of_pos_left _ (by omega))
        (fun {y₁ y₂} hy j t₁ ht₁ t₂ ht₂ => halvingLiftHGen_hcw hn1 x hhcw hy _ t₁ ht₁ t₂ ht₂)
        sideX hsideX_k hsideX_sz rWeak.builder rWeak.idxOut
        (fun u => rWeak.liftIdx (rLift.liftIdx (hbase u))) rWeak.prop
      let comb := rLift.ext ++ rWeak.ext ++ rSub.ext
      let idxOut' : Fin n → Nat := fun z => if z = x then rSub.idx else idxOut z
      have hcomb_steps : rSub.builder.steps = b.steps ++ comb := by
        rw [rSub.steps_eq, rWeak.steps_eq, rLift.steps_eq, List.append_assoc, List.append_assoc,
          ← List.append_assoc rLift.ext rWeak.ext rSub.ext]
      have liftComb : ∀ {i : Nat} {G : ResKDNF (2 * n * n)},
          b.derived[i]? = some G → rSub.builder.derived[i]? = some G := by
        intro i G hG
        exact rSub.liftIdx (rWeak.liftIdx (rLift.liftIdx hG))
      have hout' : ∀ z, z ∉ rest → rSub.builder.derived[idxOut' z]? =
          some (posDNFToResK ((List.finRange m₂).flatMap
            (halvingRightCollapseGen hn1 h mid m₂ hm2 z)) ++ side) := by
        intro z hz
        dsimp only [idxOut']
        by_cases hzx : z = x
        · subst hzx; simp only [ite_true]; exact rSub.derived_eq
        · simp only [hzx, ite_false]
          exact liftComb (hout z fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hzx rfl
            · exact hz hr)
      let recRes := halvingGenXLoop hn hk hW₀ hm_n hmid hm2 hsplit hL₀_pos hL₀ hW₀_w h hw hL
        hhcw side hside hS idx_base idx_h hm2_n solveSub rest rSub.builder idxOut'
        (fun u => liftComb (hbase u)) (fun v => liftComb (hih v)) hout'
      have hrLift_len : rLift.ext.length ≤ n * (n * L₀ * (m * L + 2) + 2) := by
        simpa [List.length_finRange] using rLift.ext_len
      have hrLift_len' : rLift.ext.length ≤ n * (n * L₀ * (n * L + 2) + 2) := by
        refine Nat.le_trans hrLift_len (Nat.mul_le_mul_left n ?_)
        have := Nat.mul_le_mul_left (n * L₀) (by have := Nat.mul_le_mul_right L hm_n; omega :
          m * L + 2 ≤ n * L + 2)
        omega
      have hrWeak_len : rWeak.ext.length ≤ n := by
        simpa [List.length_finRange] using rWeak.ext_len
      have hcomb_len : comb.length ≤ n * (n * L₀ * (n * L + 2) + 3) +
          halvingGenStepCap n L₀ t (n * (n * L₀ * L)) := by
        dsimp only [comb]
        rw [List.length_append, List.length_append]
        have := rSub.ext_len
        have hmul : n * (n * L₀ * (n * L + 2) + 2) + n = n * (n * L₀ * (n * L + 2) + 3) := by ring
        omega
      have hrLift_sym : resKStepsSymbolSize rLift.ext ≤ n * composeBaseTotSym n n W₀ L₀ W L S := by
        have h1 : resKStepsSymbolSize rLift.ext ≤ n * composeBaseTotSym n m W₀ L₀ W L S := by
          simpa [List.length_finRange] using rLift.ext_sym
        refine Nat.le_trans h1 (Nat.mul_le_mul_left n ?_)
        dsimp only [composeBaseTotSym]
        have hm1 := Nat.mul_le_mul_right L hm_n
        have ha : n * L₀ * (m * L + 1) + 1 ≤ n * L₀ * (n * L + 1) + 1 := by
          have := Nat.mul_le_mul_left (n * L₀) (by omega : m * L + 1 ≤ n * L + 1); omega
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by
            have := Nat.mul_le_mul_right (W + W₀ + 2) ha; omega)))
      have hrWeak_sym : resKStepsSymbolSize rWeak.ext ≤
          n * (halvingGenSideCap n W₀ L₀ W L S + n * (n * L₀ * L) * (W + W₀ + 2) + S + 16) := by
        simpa [List.length_finRange] using rWeak.ext_sym
      have hcomb_sym : resKStepsSymbolSize comb ≤ halvingGenBuildXSym n W₀ L₀ W L S +
          halvingGenSymBound n W₀ L₀ t (W + W₀) (n * (n * L₀ * L))
            (halvingGenSideCap n W₀ L₀ W L S) := by
        dsimp only [comb, halvingGenBuildXSym]
        rw [WeakPigeonholeComposition.resKStepsSymbolSize_append,
          WeakPigeonholeComposition.resKStepsSymbolSize_append]
        have := rSub.ext_sym
        omega
      { builder := recRes.builder
        ext := comb ++ recRes.ext
        idxOut := recRes.idxOut
        steps_eq := by rw [recRes.steps_eq, hcomb_steps, List.append_assoc]
        ext_len := by
          change (comb ++ recRes.ext).length ≤
            (rest.length + 1) *
              (n * (n * L₀ * (n * L + 2) + 3) + halvingGenStepCap n L₀ t (n * (n * L₀ * L)))
          rw [List.length_append]
          calc comb.length + recRes.ext.length
              ≤ (n * (n * L₀ * (n * L + 2) + 3) + halvingGenStepCap n L₀ t (n * (n * L₀ * L))) +
                  rest.length *
                    (n * (n * L₀ * (n * L + 2) + 3) + halvingGenStepCap n L₀ t (n * (n * L₀ * L))) :=
                Nat.add_le_add hcomb_len recRes.ext_len
            _ = (rest.length + 1) *
                  (n * (n * L₀ * (n * L + 2) + 3) + halvingGenStepCap n L₀ t (n * (n * L₀ * L))) := by
                ring
        ext_sym := by
          change resKStepsSymbolSize (comb ++ recRes.ext) ≤
            (rest.length + 1) *
              (halvingGenBuildXSym n W₀ L₀ W L S +
                halvingGenSymBound n W₀ L₀ t (W + W₀) (n * (n * L₀ * L))
                  (halvingGenSideCap n W₀ L₀ W L S))
          rw [WeakPigeonholeComposition.resKStepsSymbolSize_append]
          calc resKStepsSymbolSize comb + resKStepsSymbolSize recRes.ext
              ≤ (halvingGenBuildXSym n W₀ L₀ W L S +
                  halvingGenSymBound n W₀ L₀ t (W + W₀) (n * (n * L₀ * L))
                    (halvingGenSideCap n W₀ L₀ W L S)) +
                  rest.length *
                    (halvingGenBuildXSym n W₀ L₀ W L S +
                      halvingGenSymBound n W₀ L₀ t (W + W₀) (n * (n * L₀ * L))
                        (halvingGenSideCap n W₀ L₀ W L S)) :=
                Nat.add_le_add hcomb_sym recRes.ext_sym
            _ = (rest.length + 1) *
                  (halvingGenBuildXSym n W₀ L₀ W L S +
                    halvingGenSymBound n W₀ L₀ t (W + W₀) (n * (n * L₀ * L))
                      (halvingGenSideCap n W₀ L₀ W L S)) := by
                ring
        prop := recRes.prop }

private def solveHalvingGen {n k W₀ L₀ : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hL₀_pos : 1 ≤ L₀)
    (hL₀ : ∀ u v, (iterDoubleSqRel n (qpw_one_le_of_two_le hn) u v).length ≤ L₀)
    (hW₀_w : ∀ u v, ∀ a ∈ iterDoubleSqRel n (qpw_one_le_of_two_le hn) u v, a.length ≤ W₀)
    (idx_base : Fin (n * n) → Nat) :
    ∀ (t m W L S : Nat) (h : Fin n → Fin m → PosDNF (2 * n * n)),
      m ≤ 2 ^ t → m ≤ n → W + (t + 1) * W₀ ≤ k →
      (∀ v j, ∀ s ∈ h v j, s.length ≤ W) →
      (∀ v j, (h v j).length ≤ L) →
      HasConflictWitnessGen h →
      ∀ (side : ResKDNF (2 * n * n)), isKDNF k side = true → dnfSize side ≤ S →
      ∀ (b : ResKBuilder k (wphpSurplusCNF (2 * n) n)) (idx_h : Fin n → Nat),
        (∀ u, b.derived[idx_base u]? = some (posDNFRelTotResK (iterDoubleSqRel n (qpw_one_le_of_two_le hn)) u)) →
        (∀ v, b.derived[idx_h v]? = some (posDNFToResK ((List.finRange m).flatMap (h v)) ++ side)) →
        ResKExt b side (halvingGenStepCap n L₀ t L) (halvingGenSymBound n W₀ L₀ t W L S)
  | 0, m, W, L, S, h, hm, _hm_n, hWk, hw, hL, hhcw, side, hside, hS, b, idx_h, _, hih =>
      if hm0 : m = 0 then
        (solveHalvingGenM0 hn hm0 b h side idx_h hih).relax
          (qpw_m0_step_cap_pos n L₀ 0 L) (qpw_m0_sym_pos n W₀ L₀ 0 W L S)
      else
        have hm1 : m = 1 := by
          have : m ≤ 1 := Nat.le_trans hm (by decide)
          omega
        (solveHalvingGenM1 hn hk hm1 (by
          have : W ≤ W + 1 * W₀ := by omega
          exact Nat.le_trans this hWk) h hw hL hhcw side hside hS b idx_h hih).relax
          (qpw_m1_step_cap_le n L₀ 0 L)
          (qpw_m1_sym_bound_le n W₀ L₀ 0 W L S)
  | t + 1, m, W, L, S, h, hm, hm_n, hWk, hw, hL, hhcw, side, hside, hS, b, idx_h, hbase, hih =>
      if hm0 : m = 0 then
        (solveHalvingGenM0 hn hm0 b h side idx_h hih).relax
          (qpw_m0_step_cap_pos n L₀ (t + 1) L) (qpw_m0_sym_pos n W₀ L₀ (t + 1) W L S)
      else if hm1 : m = 1 then
        (solveHalvingGenM1 hn hk hm1 (by
          have : W ≤ W + (t + 2) * W₀ := by omega
          exact Nat.le_trans this hWk) h hw hL hhcw side hside hS b idx_h hih).relax
          (qpw_m1_step_cap_le n L₀ (t + 1) L)
          (qpw_m1_sym_bound_le n W₀ L₀ (t + 1) W L S)
      else
        let hn1 := qpw_one_le_of_two_le hn
        let mid := m / 2
        let m₂ := m - mid
        have hmid_le : mid ≤ m := Nat.div_le_self m 2
        have hmid_pow : mid ≤ 2 ^ t := by
          have : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        have hm2_pow : m₂ ≤ 2 ^ t := by
          have : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        have hm2_lt : ∀ j : Fin m₂, mid + j.val < m := fun j => by have := j.isLt; omega
        have hm2_le : m₂ ≤ m := Nat.sub_le m mid
        have hsplit : ∀ j : Fin m, j.val < mid ∨ ∃ j₂ : Fin m₂, mid + j₂.val = j.val := fun j => by
          by_cases hlt : j.val < mid
          · exact Or.inl hlt
          · exact Or.inr ⟨⟨j.val - mid, by have := j.isLt; omega⟩, by dsimp only; omega⟩
        have hW_sub : W + W₀ + (t + 1) * W₀ ≤ k := by
          have heq : W + W₀ + (t + 1) * W₀ = W + (t + 1 + 1) * W₀ := by ring
          rw [heq]; exact hWk
        let xRes := halvingGenXLoop (t := t) hn hk (by
          have hmul_ge : W₀ ≤ (t + 1 + 1) * W₀ := Nat.le_mul_of_pos_left W₀ (Nat.succ_pos _)
          omega)
          hm_n hmid_le hm2_lt hsplit hL₀_pos hL₀ hW₀_w h hw hL hhcw side hside hS idx_base idx_h
          (Nat.le_trans hm2_le hm_n)
          (fun h_sub hw_sub hL_sub hhcw_sub side' hside' hS' b' idx_sub hbase' hih' =>
            solveHalvingGen hn hk hL₀_pos hL₀ hW₀_w idx_base t mid (W + W₀) (n * (n * L₀ * L))
              (halvingGenSideCap n W₀ L₀ W L S) h_sub hmid_pow (Nat.le_trans hmid_le hm_n)
              hW_sub hw_sub hL_sub hhcw_sub side' hside' hS' b' idx_sub hbase' hih')
          (List.finRange n) b idx_h hbase hih (fun x hx => absurd (List.mem_finRange x) hx)
        let hRight := halvingRightCollapseGen hn1 h mid m₂ hm2_lt
        let rRight := solveHalvingGen hn hk hL₀_pos hL₀ hW₀_w idx_base t m₂ (W + W₀)
          (n * (n * L₀ * L)) S hRight hm2_pow (Nat.le_trans hm2_le hm_n) hW_sub
          (fun x j s hs => halvingRightCollapseGen_width_le hn1 hW₀_w hw mid m₂ hm2_lt x j s hs)
          (fun x j => halvingRightCollapseGen_length_le hn1 hL₀ hL mid m₂ hm2_lt x j)
          (halvingRightCollapseGen_hcw hn1 hhcw mid m₂ hm2_lt)
          side hside hS xRes.builder xRes.idxOut (fun u => xRes.liftIdx (hbase u)) xRes.prop
        { builder := rRight.builder
          idx := rRight.idx
          ext := xRes.ext ++ rRight.ext
          steps_eq := by rw [rRight.steps_eq, xRes.steps_eq, List.append_assoc]
          derived_eq := rRight.derived_eq
          ext_len := by
            rw [List.length_append]
            exact qpw_solve_succ_ext_len n L₀ t L _ _
              (by simpa [List.length_finRange] using xRes.ext_len) rRight.ext_len
          ext_sym := by
            rw [WeakPigeonholeComposition.resKStepsSymbolSize_append]
            exact qpw_solve_succ_ext_sym n W₀ L₀ t W L S _ _
              (by simpa [List.length_finRange] using xRes.ext_sym) rRight.ext_sym }

private theorem qpw_17_add_1_le_18 (R : Nat) :
    17 * (R + 2) ^ 2 + 1 ≤ 18 * (R + 2) ^ 2 := by
  have h : 4 ≤ (R + 2) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ R + 2) 2
  omega

private theorem qpw_R1_add_18_le_19 (R : Nat) :
    R + 1 + 18 * (R + 2) ^ 2 ≤ 19 * (R + 2) ^ 2 := by
  have h : R + 4 ≤ (R + 2) ^ 2 := by
    have hmul : R + 4 ≤ (R + 2) * (R + 2) := by
      have : 2 * (R + 2) ≤ (R + 2) * (R + 2) := Nat.mul_le_mul_right (R + 2) (by omega)
      omega
    simpa [Nat.pow_two] using hmul
  omega

private theorem qpw_R_add_10_le_19 (R : Nat) :
    R + 10 * (R + 2) ^ 2 ≤ 19 * (R + 2) ^ 2 := by
  have hmul : 2 * (R + 2) ≤ (R + 2) * (R + 2) := Nat.mul_le_mul_right (R + 2) (by omega)
  have hp : R + 4 ≤ (R + 2) ^ 2 := by rw [Nat.pow_two]; omega
  omega

private theorem qpw_18_le_19_add_1 (R : Nat) :
    18 * (R + 2) ^ 2 ≤ 19 * (R + 2) ^ 2 + 1 := by
  omega

private theorem qpw_20_pow_step (R : Nat) :
    19 * (R + 2) ^ 2 + 1 + 1 ≤ 20 * (R + 2) ^ 2 := by
  have h : 4 ≤ (R + 2) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ R + 2) 2
  omega

private theorem qpw_w_pow_le {R t W W₀ : Nat} (hW : W + (t + 1) * W₀ ≤ (R + 2) ^ 2) :
    W + W₀ + 2 ≤ 2 ^ (2 * R + 4) := by
  have h1 : W + W₀ ≤ (R + 2) ^ 2 := by
    have : W₀ ≤ (t + 1) * W₀ := Nat.le_mul_of_pos_left W₀ (Nat.succ_pos t)
    omega
  have hR2 : ∀ r : Nat, (r + 2) ^ 2 + 2 ≤ 2 ^ (2 * r + 4) := by
    intro r
    induction r with
    | zero => decide
    | succ r ih =>
        have h1' : 2 * (r + 1) + 4 = (2 * r + 4) + 2 := by omega
        rw [h1', Nat.pow_succ, Nat.pow_succ]
        have hsq : (r + 1 + 2) ^ 2 + 2 ≤ 4 * ((r + 2) ^ 2 + 2) := by
          calc (r + 1 + 2) ^ 2 + 2 = (r + 2) ^ 2 + 2 * (r + 2) + 3 := by ring
            _ ≤ 4 * ((r + 2) ^ 2 + 2) := by nlinarith
        have hmul : 4 * ((r + 2) ^ 2 + 2) ≤ 2 ^ (2 * r + 4) * 2 * 2 := by
          have h4 : 2 ^ (2 * r + 4) * 2 * 2 = 4 * 2 ^ (2 * r + 4) := by ring
          rw [h4]; exact Nat.mul_le_mul_left 4 ih
        exact Nat.le_trans hsq hmul
  exact Nat.le_trans (by omega) (hR2 R)

private theorem halvingGenSymBound_le {n R W₀ L₀ t W L S : Nat}
    (hn : 2 ≤ n) (hR : 1 ≤ R) (hnR : n ≤ 2 ^ R)
    (hL₀ : L₀ ≤ 2 ^ (R * R)) (hW : W + (t + 1) * W₀ ≤ (R + 2) ^ 2) :
    halvingGenSymBound n W₀ L₀ t W L S ≤
      (2 ^ (20 * (R + 2) ^ 2)) ^ (t + 1) * (L + S + 32) ^ 3 := by
  have hnL0 : n * L₀ ≤ 2 ^ (R * R + R) := by
    calc n * L₀ ≤ 2 ^ R * 2 ^ (R * R) := Nat.mul_le_mul hnR hL₀
      _ = 2 ^ (R * R + R) := by rw [← Nat.pow_add]; congr 1; omega
  have hm1_le : ∀ W' L' S', W' + 2 ≤ 2 ^ (2 * R + 4) →
      halvingGenM1Sym W' L' S' ≤ 2 ^ (2 * R + 8) * (L' + S' + 32) ^ 3 := by
    intro W' L' S' hWp
    dsimp only [halvingGenM1Sym]
    let U := L' + S' + 32
    have hU : 32 ≤ U := by dsimp only [U]; omega
    have h1 : (L' + L') * (W' + 1) + 2 * W' + S' + 20 ≤ 2 ^ (2 * R + 6) * U := by
      have ha : (L' + L') * (W' + 1) ≤ 2 ^ (2 * R + 5) * U := by
        have hL2 : L' + L' ≤ 2 * U := by dsimp only [U]; omega
        have hW2 : 2 * (W' + 1) ≤ 2 ^ (2 * R + 5) := by
          have : 2 ^ (2 * R + 5) = 2 * 2 ^ (2 * R + 4) := qpw_two_pow_mul_eq (by omega)
          omega
        calc (L' + L') * (W' + 1) ≤ (2 * U) * (W' + 1) := Nat.mul_le_mul_right _ hL2
          _ = U * (2 * (W' + 1)) := by ring
          _ ≤ U * 2 ^ (2 * R + 5) := Nat.mul_le_mul_left _ hW2
          _ = 2 ^ (2 * R + 5) * U := Nat.mul_comm _ _
      have hb : 2 * W' + S' + 20 ≤ 2 ^ (2 * R + 5) * U := by
        have h2w : 2 * W' + 4 ≤ 2 ^ (2 * R + 5) := by
          have : 2 ^ (2 * R + 5) = 2 * 2 ^ (2 * R + 4) := qpw_two_pow_mul_eq (by omega)
          omega
        have hc1 : 2 ^ (2 * R + 5) ≤ 2 ^ (2 * R + 4) * U := by
          have h2U : 2 ≤ U := by omega
          calc 2 ^ (2 * R + 5) = 2 ^ (2 * R + 4) * 2 := by
                rw [qpw_two_pow_mul_eq (by omega : 2 * R + 4 + 1 = 2 * R + 5), Nat.mul_comm]
            _ ≤ 2 ^ (2 * R + 4) * U := Nat.mul_le_mul_left _ h2U
        have hc2 : S' + 16 ≤ 2 ^ (2 * R + 4) * U :=
          Nat.le_trans (by dsimp only [U]; omega) (Nat.le_mul_of_pos_left U Nat.one_le_two_pow)
        have hstep : 2 ^ (2 * R + 5) * U = 2 ^ (2 * R + 4) * U + 2 ^ (2 * R + 4) * U := by
          rw [← Nat.add_mul, qpw_two_pow_add_self_eq (by omega : 2 * R + 4 + 1 = 2 * R + 5)]
        have hsum := Nat.add_le_add (Nat.le_trans h2w hc1) hc2
        omega
      have hpow : 2 ^ (2 * R + 6) * U = 2 ^ (2 * R + 5) * U + 2 ^ (2 * R + 5) * U := by
        rw [← Nat.add_mul, qpw_two_pow_add_self_eq (by omega : 2 * R + 5 + 1 = 2 * R + 6)]
      have hsum := Nat.add_le_add ha hb
      omega
    have h2 : L' * ((L' + 2) * ((L' + L') * (W' + 1) + 2 * W' + S' + 20)) ≤
        2 ^ (2 * R + 6) * U ^ 3 := by
      have hL_U : L' ≤ U := by dsimp only [U]; omega
      have hL2_U : L' + 2 ≤ U := by dsimp only [U]; omega
      calc L' * ((L' + 2) * ((L' + L') * (W' + 1) + 2 * W' + S' + 20))
          ≤ U * (U * (2 ^ (2 * R + 6) * U)) :=
            Nat.mul_le_mul hL_U (Nat.mul_le_mul hL2_U h1)
        _ = 2 ^ (2 * R + 6) * U ^ 3 := by ring
    have h16 : 20 ≤ 2 ^ (2 * R + 6) * U ^ 3 := by
      have h1' : 1 ≤ 2 ^ (2 * R + 6) := Nat.one_le_two_pow
      have h2' : 20 ≤ U ^ 3 := by
        have hU1 : 1 ≤ U := by omega
        calc 20 ≤ U := by omega
          _ = U * 1 := (Nat.mul_one U).symm
          _ ≤ U * (U * U) := Nat.mul_le_mul_left U (Nat.mul_pos hU1 hU1)
          _ = U ^ 3 := by ring
      exact Nat.le_trans h2' (Nat.le_mul_of_pos_left (U ^ 3) h1')
    have hpow7 : 2 ^ (2 * R + 7) = 2 * 2 ^ (2 * R + 6) := qpw_two_pow_mul_eq (by omega)
    have hpow8 : 2 ^ (2 * R + 8) = 2 * 2 ^ (2 * R + 7) := qpw_two_pow_mul_eq (by omega)
    calc halvingGenM1Sym W' L' S'
        ≤ 2 ^ (2 * R + 6) * U ^ 3 + 2 ^ (2 * R + 6) * U ^ 3 := Nat.add_le_add h2 (by omega)
      _ = 2 ^ (2 * R + 7) * U ^ 3 := by rw [hpow7]; ring
      _ ≤ 2 ^ (2 * R + 8) * U ^ 3 := Nat.mul_le_mul_right _ (by omega)
  induction t generalizing W L S with
  | zero =>
      dsimp only [halvingGenSymBound]
      rw [Nat.pow_one]
      have hW_pow : W + W₀ + 2 ≤ 2 ^ (2 * R + 4) := qpw_w_pow_le hW
      have h1 := hm1_le W L S (by omega)
      have h4 : 4 ≤ 2 ^ (2 * R + 8) * (L + S + 32) ^ 3 := by
        have hp1 : 4 ≤ 2 ^ (2 * R + 8) := Nat.le_trans (by decide : 4 ≤ 2 ^ 2)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        have hp2 : 1 ≤ (L + S + 32) ^ 3 := Nat.one_le_pow 3 _ (by omega)
        exact Nat.le_trans hp1 (Nat.le_mul_of_pos_right _ hp2)
      have hexp : 2 * R + 9 ≤ 20 * (R + 2) ^ 2 := by nlinarith
      have hpow9 : 2 ^ (2 * R + 9) = 2 * 2 ^ (2 * R + 8) := qpw_two_pow_mul_eq (by omega)
      have h29 : 2 ^ (2 * R + 9) ≤ 2 ^ (20 * (R + 2) ^ 2) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hexp
      calc halvingGenM1Sym W L S + 4
          ≤ 2 ^ (2 * R + 8) * (L + S + 32) ^ 3 + 2 ^ (2 * R + 8) * (L + S + 32) ^ 3 :=
            Nat.add_le_add h1 h4
        _ = 2 ^ (2 * R + 9) * (L + S + 32) ^ 3 := by rw [hpow9]; ring
        _ ≤ 2 ^ (20 * (R + 2) ^ 2) * (L + S + 32) ^ 3 := Nat.mul_le_mul_right _ h29
  | succ t ih =>
      dsimp only [halvingGenSymBound]
      have hW_pow : W + W₀ + 2 ≤ 2 ^ (2 * R + 4) := qpw_w_pow_le hW
      let U := L + S + 32
      have hU : 32 ≤ U := by dsimp only [U]; omega
      let W' := W + W₀
      let L' := n * (n * L₀ * L)
      let S' := halvingGenSideCap n W₀ L₀ W L S
      have hW'_sub : W' + (t + 1) * W₀ ≤ (R + 2) ^ 2 := by
        have : W' + (t + 1) * W₀ = W + (t + 1 + 1) * W₀ := by dsimp only [W']; ring
        omega
      have ihS' := ih hW'_sub (W := W') (L := L') (S := S')
      have ihS := ih hW'_sub (W := W') (L := L') (S := S)
      have hU' : L' + S' + 32 ≤ 2 ^ (6 * (R + 2) ^ 2) * U := by
        have hnn : n * n * (n * L₀) ≤ 2 ^ (R * R + 3 * R) := by
          calc n * n * (n * L₀) ≤ (2 ^ R * 2 ^ R) * 2 ^ (R * R + R) :=
                Nat.mul_le_mul (Nat.mul_le_mul hnR hnR) hnL0
            _ = 2 ^ (R * R + 3 * R) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        have hL'_le : L' ≤ 2 ^ (R * R + 3 * R) * U := by
          have : L' = (n * n * L₀) * L := by dsimp only [L']; ring
          have hnnL0 : n * n * L₀ ≤ 2 ^ (R * R + 3 * R) := by
            have : n * n * L₀ ≤ n * n * (n * L₀) :=
              Nat.mul_le_mul_left (n * n) (Nat.le_mul_of_pos_left L₀ (by omega))
            exact Nat.le_trans this hnn
          rw [this]
          exact Nat.mul_le_mul hnnL0 (by dsimp only [U]; omega)
        have hS'_le : S' ≤ 2 ^ (R * R + 5 * R + 5) * U := by
          dsimp only [S', halvingGenSideCap]
          have hterm1 : n * n * (n * L₀ * L) * (W + W₀ + 2) ≤ 2 ^ (R * R + 5 * R + 4) * U := by
            have ha : n * n * (n * L₀ * L) = (n * n * (n * L₀)) * L := by ring
            rw [ha]
            have hLU : L ≤ U := by dsimp only [U]; omega
            calc (n * n * (n * L₀)) * L * (W + W₀ + 2)
                ≤ 2 ^ (R * R + 3 * R) * U * 2 ^ (2 * R + 4) :=
                  Nat.mul_le_mul (Nat.mul_le_mul hnn hLU) hW_pow
              _ = 2 ^ (R * R + 5 * R + 4) * U := by
                  rw [Nat.mul_right_comm, ← Nat.pow_add]; congr 1; congr 1; omega
          have hS8 : S + 8 ≤ 2 ^ (R * R + 5 * R + 4) * U := by
            have h1 : S + 8 ≤ U := by dsimp only [U]; omega
            exact Nat.le_trans h1 (Nat.le_mul_of_pos_left U Nat.one_le_two_pow)
          have hpow : 2 ^ (R * R + 5 * R + 5) * U =
              2 ^ (R * R + 5 * R + 4) * U + 2 ^ (R * R + 5 * R + 4) * U :=
            qpw_two_pow_mul_add_self (by omega)
          have hsum := Nat.add_le_add hterm1 hS8
          omega
        have h32 : 32 ≤ 2 ^ (R * R + 5 * R + 5) * U :=
          Nat.le_trans hU (Nat.le_mul_of_pos_left U Nat.one_le_two_pow)
        have hL'_le2 : L' ≤ 2 ^ (R * R + 5 * R + 5) * U :=
          Nat.le_trans hL'_le (Nat.mul_le_mul_right U
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        have hexp : R * R + 5 * R + 7 ≤ 6 * (R + 2) ^ 2 := by nlinarith
        have hp_le : 2 ^ (R * R + 5 * R + 7) ≤ 2 ^ (6 * (R + 2) ^ 2) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) hexp
        have hmul4 : L' + S' + 32 ≤ 4 * (2 ^ (R * R + 5 * R + 5) * U) := by omega
        have hpow4 : 4 * (2 ^ (R * R + 5 * R + 5) * U) = 2 ^ (R * R + 5 * R + 7) * U := by
          calc 4 * (2 ^ (R * R + 5 * R + 5) * U) = (2 ^ 2 * 2 ^ (R * R + 5 * R + 5)) * U := by ring
            _ = 2 ^ (R * R + 5 * R + 7) * U := by
                rw [← Nat.pow_add]; congr 1; congr 1; omega
        exact Nat.le_trans hmul4 (by rw [hpow4]; exact Nat.mul_le_mul_right U hp_le)
      have hU_mono : L' + S + 32 ≤ 2 ^ (6 * (R + 2) ^ 2) * U := by
        have hS_le : S ≤ S' := by dsimp only [S', halvingGenSideCap]; omega
        exact Nat.le_trans (by omega : L' + S + 32 ≤ L' + S' + 32) hU'
      have hU'3 : (L' + S' + 32) ^ 3 ≤ 2 ^ (18 * (R + 2) ^ 2) * U ^ 3 := by
        calc (L' + S' + 32) ^ 3 ≤ (2 ^ (6 * (R + 2) ^ 2) * U) ^ 3 := Nat.pow_le_pow_left hU' 3
          _ = (2 ^ (6 * (R + 2) ^ 2)) ^ 3 * U ^ 3 := Nat.mul_pow _ _ 3
          _ = 2 ^ (18 * (R + 2) ^ 2) * U ^ 3 := by rw [← Nat.pow_mul]; congr 2; ring
      have hUS3 : (L' + S + 32) ^ 3 ≤ 2 ^ (18 * (R + 2) ^ 2) * U ^ 3 := by
        calc (L' + S + 32) ^ 3 ≤ (2 ^ (6 * (R + 2) ^ 2) * U) ^ 3 := Nat.pow_le_pow_left hU_mono 3
          _ = (2 ^ (6 * (R + 2) ^ 2)) ^ 3 * U ^ 3 := Nat.mul_pow _ _ 3
          _ = 2 ^ (18 * (R + 2) ^ 2) * U ^ 3 := by rw [← Nat.pow_mul]; congr 2; ring
      let B := 2 ^ (20 * (R + 2) ^ 2)
      have hbx_le : halvingGenBuildXSym n W₀ L₀ W L S ≤ 2 ^ (10 * (R + 2) ^ 2) * U ^ 2 := by
        dsimp only [halvingGenBuildXSym, composeBaseTotSym]
        have hLU : L ≤ U := by dsimp only [U]; omega
        have hSU : S + 20 ≤ U := by dsimp only [U]; omega
        have hnL2 : n * L₀ + 2 ≤ 2 ^ (R * R + R + 2) := by
          have : 1 ≤ 2 ^ (R * R + R) := Nat.one_le_two_pow
          have p1 : 2 ^ (R * R + R + 1) = 2 * 2 ^ (R * R + R) := qpw_two_pow_mul_eq (by omega)
          have p2 : 2 ^ (R * R + R + 2) = 2 * 2 ^ (R * R + R + 1) := qpw_two_pow_mul_eq (by omega)
          omega
        have hnL1 : n * L₀ + 1 ≤ 2 ^ (R * R + R + 2) := by omega
        have hnL_sum : n * L + 2 ≤ 2 ^ (R + 1) * U := by
          have h2U : 2 ≤ 2 ^ R * U := Nat.le_trans (by omega) (Nat.mul_le_mul_left (2 ^ R) hU)
          have hnU : n * L ≤ 2 ^ R * U := Nat.mul_le_mul hnR hLU
          have hp : 2 ^ (R + 1) * U = 2 ^ R * U + 2 ^ R * U := by
            rw [← Nat.add_mul, qpw_two_pow_add_self_eq rfl]
          omega
        have hinner : (n * L₀ * (n * L + 1) + 1) * (W + W₀ + 2) + S + 20 ≤
            2 ^ (R * R + 4 * R + 6) * U := by
          have ha : n * L₀ * (n * L + 1) + 1 ≤ 2 ^ (R * R + 2 * R + 1) * U := by
            have hnl1 : n * L + 1 ≤ 2 ^ (R + 1) * U := by omega
            have hprod : n * L₀ * (n * L + 1) ≤ 2 ^ (R * R + 2 * R + 1) * U := by
              calc n * L₀ * (n * L + 1)
                  ≤ 2 ^ (R * R + R) * (2 ^ (R + 1) * U) := Nat.mul_le_mul hnL0 hnl1
                _ = 2 ^ (R * R + 2 * R + 1) * U := by
                    rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 1; congr 1; omega
            have : 1 ≤ 2 ^ (R * R + 2 * R + 1) * U :=
              Nat.mul_pos Nat.one_le_two_pow (by omega)
            have hhalf : n * L₀ ≤ 2 ^ (R * R + R) := hnL0
            have hnl01 : n * L + 1 ≤ 2 ^ R * U + 2 ^ R * U := by
              rw [← Nat.add_mul, qpw_two_pow_add_self_eq rfl]; exact hnl1
            have hp_suc : 2 ^ (R * R + 2 * R + 1) = 2 * 2 ^ (R * R + 2 * R) :=
              qpw_two_pow_mul_eq (by omega)
            have h1_half : 1 ≤ 2 ^ (R * R + 2 * R) * U :=
              Nat.mul_pos Nat.one_le_two_pow (by omega)
            have hprod_half : n * L₀ * (n * L) ≤ 2 ^ (R * R + 2 * R) * U := by
              calc n * L₀ * (n * L) ≤ 2 ^ (R * R + R) * (2 ^ R * U) :=
                    Nat.mul_le_mul hhalf (Nat.mul_le_mul hnR hLU)
                _ = 2 ^ (R * R + 2 * R) * U := by
                    rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 1; congr 1; omega
            have hnl0_u : n * L₀ + 1 ≤ 2 ^ (R * R + 2 * R) * U := by
              have hnl0_le : n * L₀ ≤ 2 ^ (R * R + 2 * R) :=
                Nat.le_trans hnL0 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
              have h_le2 : 1 ≤ 2 ^ (R * R + 2 * R) := Nat.one_le_two_pow
              calc n * L₀ + 1 ≤ 2 ^ (R * R + 2 * R) + 2 ^ (R * R + 2 * R) :=
                    Nat.add_le_add hnl0_le h_le2
                _ = 2 ^ (R * R + 2 * R) * 2 := (Nat.mul_two _).symm
                _ ≤ 2 ^ (R * R + 2 * R) * U := Nat.mul_le_mul_left _ (by omega)
            calc n * L₀ * (n * L + 1) + 1 = n * L₀ * (n * L) + (n * L₀ + 1) := by ring
              _ ≤ 2 ^ (R * R + 2 * R) * U + 2 ^ (R * R + 2 * R) * U :=
                  Nat.add_le_add hprod_half hnl0_u
              _ = 2 ^ (R * R + 2 * R + 1) * U := by
                  rw [← Nat.add_mul, qpw_two_pow_add_self_eq (by omega : R * R + 2 * R + 1 = R * R + 2 * R + 1)]
          have hb : (n * L₀ * (n * L + 1) + 1) * (W + W₀ + 2) ≤ 2 ^ (R * R + 4 * R + 5) * U := by
            calc _ ≤ (2 ^ (R * R + 2 * R + 1) * U) * 2 ^ (2 * R + 4) := Nat.mul_le_mul ha hW_pow
              _ = 2 ^ (R * R + 4 * R + 5) * U := by
                  rw [Nat.mul_right_comm, ← Nat.pow_add]; congr 1; congr 1; omega
          have hc : S + 20 ≤ 2 ^ (R * R + 4 * R + 5) * U :=
            Nat.le_trans hSU (Nat.le_mul_of_pos_left U Nat.one_le_two_pow)
          have hp : 2 ^ (R * R + 4 * R + 6) * U =
              2 ^ (R * R + 4 * R + 5) * U + 2 ^ (R * R + 4 * R + 5) * U :=
            qpw_two_pow_mul_add_self (by omega)
          have hsum := Nat.add_le_add hb hc
          omega
        have hcomp : n * ((n * L₀ + 2) * (4 * ((n * L₀ + 1) * (n * L + 2) *
            ((n * L₀ * (n * L + 1) + 1) * (W + W₀ + 2) + S + 20)))) ≤
            2 ^ (3 * R * R + 8 * R + 13) * U ^ 2 := by
          calc _ ≤ 2 ^ R * (2 ^ (R * R + R + 2) * (2 ^ 2 * (2 ^ (R * R + R + 2) *
                (2 ^ (R + 1) * U) * (2 ^ (R * R + 4 * R + 6) * U)))) :=
                Nat.mul_le_mul hnR (Nat.mul_le_mul hnL2 (Nat.mul_le_mul_left 4
                  (Nat.mul_le_mul (Nat.mul_le_mul hnL1 hnL_sum) hinner)))
            _ = 2 ^ (3 * R * R + 8 * R + 13) * U ^ 2 := by
                have hexp : R + (R * R + R + 2 + (2 + (R * R + R + 2 + (R + 1) + (R * R + 4 * R + 6)))) =
                    3 * R * R + 8 * R + 13 := by ring
                rw [← hexp]
                simp only [Nat.pow_add]
                ring
        have htail : n * (halvingGenSideCap n W₀ L₀ W L S + n * (n * L₀ * L) * (W + W₀ + 2) + S + 16) + 16 ≤
            2 ^ (3 * R * R + 8 * R + 13) * U ^ 2 := by
          have hS'2 : S' ≤ 2 ^ (R * R + 5 * R + 5) * U := by
            dsimp only [S', halvingGenSideCap]
            have h1 : n * n * (n * L₀ * L) * (W + W₀ + 2) ≤ 2 ^ (R * R + 5 * R + 4) * U := by
              have ha : n * n * (n * L₀ * L) ≤ 2 ^ (R * R + 3 * R) * U := by
                calc n * n * (n * L₀ * L) = (n * n) * (n * L₀) * L := by ring
                  _ ≤ (2 ^ R * 2 ^ R) * 2 ^ (R * R + R) * U :=
                    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hnR hnR) hnL0) hLU
                  _ = 2 ^ (R * R + 3 * R) * U := by
                      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; congr 1; omega
              calc _ ≤ (2 ^ (R * R + 3 * R) * U) * 2 ^ (2 * R + 4) := Nat.mul_le_mul ha hW_pow
                _ = 2 ^ (R * R + 5 * R + 4) * U := by
                    rw [Nat.mul_right_comm, ← Nat.pow_add]; congr 1; congr 1; omega
            have h2 : S + 8 ≤ 2 ^ (R * R + 5 * R + 4) * U :=
              Nat.le_trans (by dsimp only [U]; omega) (Nat.le_mul_of_pos_left U Nat.one_le_two_pow)
            have hp : 2 ^ (R * R + 5 * R + 5) * U =
                2 ^ (R * R + 5 * R + 4) * U + 2 ^ (R * R + 5 * R + 4) * U :=
              qpw_two_pow_mul_add_self (by omega)
            have hsum := Nat.add_le_add h1 h2
            omega
          have hmid2 : n * (n * L₀ * L) * (W + W₀ + 2) ≤ 2 ^ (R * R + 5 * R + 5) * U := by
            have h1 : n * (n * L₀ * L) ≤ 2 ^ (R * R + 2 * R) * U := by
              calc n * (n * L₀ * L) = n * (n * L₀) * L := by ring
                _ ≤ 2 ^ R * 2 ^ (R * R + R) * U := Nat.mul_le_mul (Nat.mul_le_mul hnR hnL0) hLU
                _ = 2 ^ (R * R + 2 * R) * U := by rw [← Nat.pow_add]; congr 1; congr 1; omega
            calc _ ≤ (2 ^ (R * R + 2 * R) * U) * 2 ^ (2 * R + 4) := Nat.mul_le_mul h1 hW_pow
              _ = 2 ^ (R * R + 4 * R + 4) * U := by
                  rw [Nat.mul_right_comm, ← Nat.pow_add]; congr 1; congr 1; omega
              _ ≤ 2 ^ (R * R + 5 * R + 5) * U :=
                  Nat.mul_le_mul_right U (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
          have hS16 : S + 16 ≤ 2 ^ (R * R + 5 * R + 5) * U :=
            Nat.le_trans (by dsimp only [U]; omega) (Nat.le_mul_of_pos_left U Nat.one_le_two_pow)
          have hsum_in : S' + n * (n * L₀ * L) * (W + W₀ + 2) + S + 16 ≤
              2 ^ (R * R + 5 * R + 7) * U := by
            have hmul4 : S' + n * (n * L₀ * L) * (W + W₀ + 2) + (S + 16) ≤
                4 * (2 ^ (R * R + 5 * R + 5) * U) := by
              have h3 := Nat.add_le_add (Nat.add_le_add hS'2 hmid2) hS16
              omega
            have hp : 4 * (2 ^ (R * R + 5 * R + 5) * U) = 2 ^ (R * R + 5 * R + 7) * U := by
              calc 4 * (2 ^ (R * R + 5 * R + 5) * U) = (2 ^ 2 * 2 ^ (R * R + 5 * R + 5)) * U := by ring
                _ = 2 ^ (R * R + 5 * R + 7) * U := by
                    rw [← Nat.pow_add]; congr 1; congr 1; omega
            omega
          have hmuln : n * (S' + n * (n * L₀ * L) * (W + W₀ + 2) + S + 16) ≤
              2 ^ (R * R + 6 * R + 7) * U := by
            calc _ ≤ 2 ^ R * (2 ^ (R * R + 5 * R + 7) * U) := Nat.mul_le_mul hnR hsum_in
              _ = 2 ^ (R * R + 6 * R + 7) * U := by
                  rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 1; congr 1; omega
          have hexp_t : R * R + 6 * R + 7 ≤ 3 * R * R + 8 * R + 12 := by nlinarith
          have hp_t : 2 ^ (R * R + 6 * R + 7) ≤ 2 ^ (3 * R * R + 8 * R + 12) :=
            Nat.pow_le_pow_right (by decide : 0 < 2) hexp_t
          have hU2 : U ≤ U ^ 2 := by
            have : 1 ≤ U := by omega
            calc U = U * 1 := (Nat.mul_one U).symm
              _ ≤ U * U := Nat.mul_le_mul_left U this
              _ = U ^ 2 := by ring
          have hadd : 2 ^ (R * R + 6 * R + 7) * U ≤ 2 ^ (3 * R * R + 8 * R + 12) * U ^ 2 :=
            Nat.mul_le_mul hp_t hU2
          have h16_2 : 16 ≤ 2 ^ (3 * R * R + 8 * R + 12) * U ^ 2 :=
            Nat.le_trans (by omega : 16 ≤ U)
              (Nat.le_trans hU2 (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow))
          have hp12 : 2 ^ (3 * R * R + 8 * R + 13) * U ^ 2 =
              2 ^ (3 * R * R + 8 * R + 12) * U ^ 2 + 2 ^ (3 * R * R + 8 * R + 12) * U ^ 2 :=
            qpw_two_pow_mul_add_self (by omega)
          have hsum_t := Nat.add_le_add (Nat.le_trans hmuln hadd) h16_2
          dsimp only [S'] at hsum_t
          omega
        have hpow14 : 2 ^ (3 * R * R + 8 * R + 14) * U ^ 2 =
            2 ^ (3 * R * R + 8 * R + 13) * U ^ 2 + 2 ^ (3 * R * R + 8 * R + 13) * U ^ 2 :=
          qpw_two_pow_mul_add_self (by omega)
        have hexp10 : 3 * R * R + 8 * R + 14 ≤ 10 * (R + 2) ^ 2 := by nlinarith
        have hp10 : 2 ^ (3 * R * R + 8 * R + 14) ≤ 2 ^ (10 * (R + 2) ^ 2) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) hexp10
        have hsum_b := Nat.add_le_add hcomp htail
        have hb2 : halvingGenBuildXSym n W₀ L₀ W L S ≤ 2 ^ (3 * R * R + 8 * R + 14) * U ^ 2 := by
          dsimp only [halvingGenBuildXSym]
          rw [hpow14, Nat.add_assoc _ _ 16]
          exact hsum_b
        have hbx_Goal : n * composeBaseTotSym n n W₀ L₀ W L S +
              n * (halvingGenSideCap n W₀ L₀ W L S + n * (n * L₀ * L) * (W + W₀ + 2) + S + 16) + 16 ≤
            2 ^ (10 * (R + 2) ^ 2) * U ^ 2 := by
          rw [Nat.add_assoc _ _ 16]
          exact Nat.le_trans hb2 (Nat.mul_le_mul_right _ hp10)
        exact hbx_Goal
      have hm1_top : halvingGenM1Sym W L S + 8 ≤ 2 ^ (18 * (R + 2) ^ 2) * U ^ 3 := by
        have h1 := hm1_le W L S (by omega)
        have hsub : 2 * R + 8 ≤ 17 * (R + 2) ^ 2 := by nlinarith
        have hp' : 2 ^ (2 * R + 8) ≤ 2 ^ (17 * (R + 2) ^ 2) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) hsub
        have h8 : 8 ≤ 2 ^ (17 * (R + 2) ^ 2) * U ^ 3 := by
          have h8U : 8 ≤ U ^ 3 := Nat.le_trans (by decide : 8 ≤ 32 ^ 3) (Nat.pow_le_pow_left hU 3)
          exact Nat.le_trans h8U (Nat.le_mul_of_pos_left (U ^ 3) Nat.one_le_two_pow)
        have hp18 : 2 ^ (17 * (R + 2) ^ 2 + 1) * U ^ 3 =
            2 ^ (17 * (R + 2) ^ 2) * U ^ 3 + 2 ^ (17 * (R + 2) ^ 2) * U ^ 3 :=
          qpw_two_pow_mul_add_self rfl
        have hp18_le : 2 ^ (17 * (R + 2) ^ 2 + 1) ≤ 2 ^ (18 * (R + 2) ^ 2) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (qpw_17_add_1_le_18 R)
        calc halvingGenM1Sym W L S + 8
            ≤ 2 ^ (17 * (R + 2) ^ 2) * U ^ 3 + 2 ^ (17 * (R + 2) ^ 2) * U ^ 3 :=
              Nat.add_le_add (Nat.le_trans h1 (Nat.mul_le_mul_right _ hp')) h8
          _ = 2 ^ (17 * (R + 2) ^ 2 + 1) * U ^ 3 := hp18.symm
          _ ≤ 2 ^ (18 * (R + 2) ^ 2) * U ^ 3 := Nat.mul_le_mul_right _ hp18_le
      have hsub_rec : n * (halvingGenBuildXSym n W₀ L₀ W L S +
            halvingGenSymBound n W₀ L₀ t W' L' S') +
          halvingGenSymBound n W₀ L₀ t W' L' S ≤
          2 ^ (19 * (R + 2) ^ 2 + 1) * (B ^ (t + 1) * U ^ 3) := by
        have hBpos : 1 ≤ B ^ (t + 1) := Nat.one_le_pow _ _ Nat.one_le_two_pow
        have hn1 : n + 1 ≤ 2 ^ (R + 1) := by
          have : 1 ≤ 2 ^ R := Nat.one_le_two_pow
          rw [Nat.pow_succ]; omega
        have hrec_comb : n * halvingGenSymBound n W₀ L₀ t W' L' S' +
            halvingGenSymBound n W₀ L₀ t W' L' S ≤
            (n + 1) * (B ^ (t + 1) * (2 ^ (18 * (R + 2) ^ 2) * U ^ 3)) := by
          have ha : halvingGenSymBound n W₀ L₀ t W' L' S' ≤
              B ^ (t + 1) * (2 ^ (18 * (R + 2) ^ 2) * U ^ 3) :=
            Nat.le_trans ihS' (Nat.mul_le_mul_left _ hU'3)
          have hb : halvingGenSymBound n W₀ L₀ t W' L' S ≤
              B ^ (t + 1) * (2 ^ (18 * (R + 2) ^ 2) * U ^ 3) :=
            Nat.le_trans ihS (Nat.mul_le_mul_left _ hUS3)
          have hna := Nat.mul_le_mul_left n ha
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add hna hb
        have hrec_bound : (n + 1) * (B ^ (t + 1) * (2 ^ (18 * (R + 2) ^ 2) * U ^ 3)) ≤
            2 ^ (19 * (R + 2) ^ 2) * (B ^ (t + 1) * U ^ 3) := by
          have hexp : R + 1 + 18 * (R + 2) ^ 2 ≤ 19 * (R + 2) ^ 2 := qpw_R1_add_18_le_19 R
          calc _ ≤ 2 ^ (R + 1) * (B ^ (t + 1) * (2 ^ (18 * (R + 2) ^ 2) * U ^ 3)) :=
                Nat.mul_le_mul_right _ hn1
            _ = (2 ^ (R + 1) * 2 ^ (18 * (R + 2) ^ 2)) * (B ^ (t + 1) * U ^ 3) := by ring
            _ = 2 ^ (R + 1 + 18 * (R + 2) ^ 2) * (B ^ (t + 1) * U ^ 3) := by rw [← Nat.pow_add]
            _ ≤ 2 ^ (19 * (R + 2) ^ 2) * (B ^ (t + 1) * U ^ 3) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)
        have hnbx : n * halvingGenBuildXSym n W₀ L₀ W L S ≤
            2 ^ (19 * (R + 2) ^ 2) * (B ^ (t + 1) * U ^ 3) := by
          have h1 : n * halvingGenBuildXSym n W₀ L₀ W L S ≤
              2 ^ R * (2 ^ (10 * (R + 2) ^ 2) * U ^ 2) := Nat.mul_le_mul hnR hbx_le
          have hU23 : U ^ 2 ≤ U ^ 3 := by
            have : 1 ≤ U := Nat.le_trans (by decide : 1 ≤ 32) hU
            calc U ^ 2 = U ^ 2 * 1 := (Nat.mul_one _).symm
              _ ≤ U ^ 2 * U := Nat.mul_le_mul_left _ this
              _ = U ^ 3 := by ring
          have hexp : R + 10 * (R + 2) ^ 2 ≤ 19 * (R + 2) ^ 2 := qpw_R_add_10_le_19 R
          calc n * halvingGenBuildXSym n W₀ L₀ W L S
              ≤ 2 ^ (R + 10 * (R + 2) ^ 2) * U ^ 2 := by
                rw [Nat.pow_add, Nat.mul_assoc]; exact h1
            _ ≤ 2 ^ (19 * (R + 2) ^ 2) * U ^ 3 :=
                Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hexp) hU23
            _ ≤ 2 ^ (19 * (R + 2) ^ 2) * (B ^ (t + 1) * U ^ 3) := by
                rw [← Nat.mul_assoc]
                exact Nat.mul_le_mul_right (U ^ 3)
                  (Nat.le_mul_of_pos_right _ hBpos)
        have hp : 2 ^ (19 * (R + 2) ^ 2 + 1) * (B ^ (t + 1) * U ^ 3) =
            2 ^ (19 * (R + 2) ^ 2) * (B ^ (t + 1) * U ^ 3) +
              2 ^ (19 * (R + 2) ^ 2) * (B ^ (t + 1) * U ^ 3) :=
          qpw_two_pow_mul_add_self rfl
        have hsum_sr := Nat.add_le_add hnbx (Nat.le_trans hrec_comb hrec_bound)
        calc n * (halvingGenBuildXSym n W₀ L₀ W L S + halvingGenSymBound n W₀ L₀ t W' L' S') +
              halvingGenSymBound n W₀ L₀ t W' L' S
            = n * halvingGenBuildXSym n W₀ L₀ W L S +
                (n * halvingGenSymBound n W₀ L₀ t W' L' S' + halvingGenSymBound n W₀ L₀ t W' L' S) := by
              rw [Nat.mul_add, Nat.add_assoc]
          _ ≤ 2 ^ (19 * (R + 2) ^ 2) * (B ^ (t + 1) * U ^ 3) +
                2 ^ (19 * (R + 2) ^ 2) * (B ^ (t + 1) * U ^ 3) := hsum_sr
          _ = 2 ^ (19 * (R + 2) ^ 2 + 1) * (B ^ (t + 1) * U ^ 3) := hp.symm
      have htop_scale : halvingGenM1Sym W L S + 8 ≤
          2 ^ (19 * (R + 2) ^ 2 + 1) * (B ^ (t + 1) * U ^ 3) := by
        have hBpos : 1 ≤ B ^ (t + 1) := Nat.one_le_pow _ _ Nat.one_le_two_pow
        have hexp : 18 * (R + 2) ^ 2 ≤ 19 * (R + 2) ^ 2 + 1 := qpw_18_le_19_add_1 R
        have h1 : 2 ^ (18 * (R + 2) ^ 2) * U ^ 3 ≤
            2 ^ (19 * (R + 2) ^ 2 + 1) * (B ^ (t + 1) * U ^ 3) := by
          have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
          calc 2 ^ (18 * (R + 2) ^ 2) * U ^ 3
              ≤ 2 ^ (19 * (R + 2) ^ 2 + 1) * U ^ 3 := Nat.mul_le_mul_right _ hp
            _ ≤ 2 ^ (19 * (R + 2) ^ 2 + 1) * (B ^ (t + 1) * U ^ 3) := by
                rw [← Nat.mul_assoc]
                exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hBpos)
        exact Nat.le_trans hm1_top h1
      have hpow_step : 2 * 2 ^ (19 * (R + 2) ^ 2 + 1) ≤ B := by
        dsimp only [B]
        rw [← qpw_two_pow_mul_eq rfl]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (qpw_20_pow_step R)
      have hpow_next : B ^ (t + 1 + 1) = B * B ^ (t + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow_next]
      calc halvingGenM1Sym W L S +
            n * (halvingGenBuildXSym n W₀ L₀ W L S +
              halvingGenSymBound n W₀ L₀ t W' L' S') +
            halvingGenSymBound n W₀ L₀ t W' L' S + 8
          = (n * (halvingGenBuildXSym n W₀ L₀ W L S +
                halvingGenSymBound n W₀ L₀ t W' L' S') +
              halvingGenSymBound n W₀ L₀ t W' L' S) + (halvingGenM1Sym W L S + 8) := by
            ac_rfl
        _ ≤ 2 ^ (19 * (R + 2) ^ 2 + 1) * (B ^ (t + 1) * U ^ 3) +
              2 ^ (19 * (R + 2) ^ 2 + 1) * (B ^ (t + 1) * U ^ 3) :=
            Nat.add_le_add hsub_rec htop_scale
        _ = (2 * 2 ^ (19 * (R + 2) ^ 2 + 1)) * (B ^ (t + 1) * U ^ 3) := by
            rw [← Nat.two_mul, Nat.mul_assoc]
        _ ≤ B * (B ^ (t + 1) * U ^ 3) := Nat.mul_le_mul_right _ hpow_step
        _ = B * B ^ (t + 1) * U ^ 3 := by rw [Nat.mul_assoc]

private def buildRootWeakenStep {n k W₀ L₀ : Nat}
    (hRk : W₀ ≤ k)
    (hRoot : Fin n → Fin n → PosDNF (2 * n * n))
    (hRoot_w : ∀ v j, ∀ s ∈ hRoot v j, s.length ≤ W₀)
    (hRoot_L : ∀ v j, (hRoot v j).length ≤ L₀)
    (embedN : Fin n → Fin (n * n))
    (idxTot : Fin (n * n) → Nat)
    (hn : 1 ≤ n)
    (v : Fin n) (b : ResKBuilder k (wphpSurplusCNF (2 * n) n))
    (hbase : ∀ u, b.derived[idxTot u]? = some (posDNFRelTotResK (iterDoubleSqRel n hn) u))
    (hreq : ∀ v j, hRoot v j = iterDoubleSqRel n hn (embedN v) j) :
    ResKExt b (posDNFToResK ((List.finRange n).flatMap (hRoot v)) ++ []) 1
      (n * L₀ * (W₀ + 1) + 4) :=
  let target := posDNFToResK ((List.finRange n).flatMap (hRoot v)) ++ []
  let st : ResKStep (2 * n * n) := .weaken (idxTot (embedN v)) target
  have ht_k : isKDNF k target = true := by
    dsimp only [target]
    rw [List.append_nil]
    exact isKDNF_posDNFToResK _ fun s hs => by
      obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
      exact Nat.le_trans (hRoot_w v j s hsj) hRk
  have hsv : st.isValid k (wphpSurplusCNF (2 * n) n) b.derived = true := by
    dsimp only [st, ResKStep.isValid]
    rw [hbase (embedN v), qpw_posDNFRelTotResK_eq]
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
    refine ⟨ht_k, fun s hs => ⟨s, ?_, qpw_termSubBool_self s⟩⟩
    dsimp only [target]
    rw [List.append_nil]
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    obtain ⟨j, hj, htj⟩ := List.mem_flatMap.mp ht
    refine List.mem_map.mpr ⟨t, List.mem_flatMap.mpr ⟨j, hj, ?_⟩, rfl⟩
    rw [hreq v j]; exact htj
  have hsym_st : dnfSize st.dnf ≤ n * L₀ * (W₀ + 1) + 4 := by
    dsimp only [st, ResKStep.dnf, target]
    rw [List.append_nil]
    have hlen : ((List.finRange n).flatMap (hRoot v)).length ≤ n * L₀ := by
      refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange n) _ L₀ fun j _ =>
        hRoot_L v j) ?_
      rw [List.length_finRange]
    exact qpw_buildRoot_sym_bound n L₀ W₀ _ _ hlen
      (dnfSize_posDNFToResK_le (W := W₀) ((List.finRange n).flatMap (hRoot v))
        fun s hs => by obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs; exact hRoot_w v j s hsj)
  (ResKExt.ofPush b st hsv).relax (Nat.le_refl 1) hsym_st

private def buildRootWeakenLoop {n k W₀ L₀ : Nat}
    (hRk : W₀ ≤ k)
    (hRoot : Fin n → Fin n → PosDNF (2 * n * n))
    (hRoot_w : ∀ v j, ∀ s ∈ hRoot v j, s.length ≤ W₀)
    (hRoot_L : ∀ v j, (hRoot v j).length ≤ L₀)
    (embedN : Fin n → Fin (n * n))
    (idxTot : Fin (n * n) → Nat)
    (hn : 1 ≤ n) :
    ∀ (vs : List (Fin n)) (b : ResKBuilder k (wphpSurplusCNF (2 * n) n))
      (idxMap : Fin n → Nat),
      (∀ v, v ∉ vs → b.derived[idxMap v]? =
        some (posDNFToResK ((List.finRange n).flatMap (hRoot v)) ++ [])) →
      (∀ u, b.derived[idxTot u]? = some (posDNFRelTotResK (iterDoubleSqRel n hn) u)) →
      (∀ v j, hRoot v j = iterDoubleSqRel n hn (embedN v) j) →
      ResKIndexedExt b
        (fun b' idxOut => ∀ v : Fin n, b'.derived[idxOut v]? =
          some (posDNFToResK ((List.finRange n).flatMap (hRoot v)) ++ []))
        vs.length (vs.length * (n * L₀ * (W₀ + 1) + 4))
  | [], b, idxMap, hmap, _, _ =>
      { builder := b
        ext := []
        idxOut := idxMap
        steps_eq := (List.append_nil _).symm
        ext_len := by simp
        ext_sym := Nat.zero_le _
        prop := fun v => hmap v (fun hv => nomatch hv) }
  | v :: rest, b, idxMap, hmap, hbase, hreq =>
      let r0 := buildRootWeakenStep hRk hRoot hRoot_w hRoot_L embedN idxTot hn v b hbase hreq
      let idxMap' : Fin n → Nat := fun z => if z = v then r0.idx else idxMap z
      have hmap' : ∀ z, z ∉ rest → r0.builder.derived[idxMap' z]? =
          some (posDNFToResK ((List.finRange n).flatMap (hRoot z)) ++ []) := by
        intro z hz
        dsimp only [idxMap']
        by_cases hzv : z = v
        · subst hzv; simp only [ite_true]; exact r0.derived_eq
        · simp only [hzv, ite_false]
          exact r0.liftIdx (hmap z fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hzv rfl
            · exact hz hr)
      let recRes := buildRootWeakenLoop hRk hRoot hRoot_w hRoot_L embedN idxTot hn
        rest r0.builder idxMap' hmap' (fun u => r0.liftIdx (hbase u)) hreq
      { builder := recRes.builder
        ext := r0.ext ++ recRes.ext
        idxOut := recRes.idxOut
        steps_eq := by rw [recRes.steps_eq, r0.steps_eq, List.append_assoc]
        ext_len := by
          change (r0.ext ++ recRes.ext).length ≤ rest.length + 1
          rw [List.length_append]
          exact qpw_len_add_one r0.ext_len recRes.ext_len
        ext_sym := by
          change resKStepsSymbolSize (r0.ext ++ recRes.ext) ≤
            (rest.length + 1) * (n * L₀ * (W₀ + 1) + 4)
          rw [WeakPigeonholeComposition.resKStepsSymbolSize_append]
          exact qpw_sym_add_mul r0.ext_sym recRes.ext_sym
        prop := recRes.prop }

/-- **Quasi-Polynomial `Res(polylog n)` Refutation of `WPHP_{2n, n}` (`Section 1` Main Theorem):**
for every `n ≥ 2`, `wphpSurplusCNF (2 * n) n` has a sound `Res((ceilLog2 n + 2) ^ 2)` refutation
of quasi-polynomial symbol size `≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3)`. -/
theorem wphp2n_resPolylog_refutation (n : Nat) (hn : 2 ≤ n) :
    ∃ π : ResKProof ((ceilLog2 n + 2) ^ 2) (wphpSurplusCNF (2 * n) n),
      π.symbolSize ≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3) := by
  let R := ceilLog2 n
  let k := (R + 2) ^ 2
  have hR : 1 ≤ R := by
    by_contra h0
    have hR0 : R = 0 := by omega
    have hle := le_two_pow_ceilLog2 n (by omega)
    dsimp only [R] at hR0; rw [hR0, Nat.pow_zero] at hle; omega
  have hnR : n ≤ 2 ^ R := le_two_pow_ceilLog2 n (by omega)
  have hk : 1 ≤ k := Nat.one_le_pow 2 _ (by omega)
  have hRk : R + 1 ≤ k := by dsimp only [k]; nlinarith
  let W₀ := R + 1
  let L₀ := n ^ R
  have hL₀_pos : 1 ≤ L₀ := Nat.one_le_pow R n (by omega)
  have hL₀ : ∀ u v, (iterDoubleSqRel n (by omega) u v).length ≤ L₀ := fun u v =>
    iterDoubleRel_length_le n R (sqEmbedFin n (by omega) u) v
  have hW₀_w : ∀ u v, ∀ a ∈ iterDoubleSqRel n (by omega) u v, a.length ≤ W₀ := fun u v a ha =>
    iterDoubleRel_width_le n R (sqEmbedFin n (by omega) u) v a ha
  let b0 := ResKBuilder.empty k (wphpSurplusCNF (2 * n) n)
  let rTot := buildIterDoubleSqTotAll (by omega) hk hRk b0
  let embedN : Fin n → Fin (n * n) := fun v =>
    ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_mul_self n)⟩
  have hembed_inj : ∀ {v₁ v₂ : Fin n}, v₁ ≠ v₂ → embedN v₁ ≠ embedN v₂ := fun hne heq =>
    hne (Fin.ext (congrArg (Fin.val : Fin (n * n) → Nat) heq))
  let hRoot : Fin n → Fin n → PosDNF (2 * n * n) := fun v j =>
    iterDoubleSqRel n (by omega) (embedN v) j
  have hRoot_w : ∀ v j, ∀ s ∈ hRoot v j, s.length ≤ W₀ := fun v j s hs => hW₀_w _ j s hs
  have hRoot_L : ∀ v j, (hRoot v j).length ≤ L₀ := fun v j => hL₀ _ j
  have hRoot_hcw : HasConflictWitnessGen hRoot := by
    intro v₁ v₂ hv j t₁ ht₁ t₂ ht₂
    exact iterDoubleSqRel_hcw (by omega) (hembed_inj hv) j t₁ ht₁ t₂ ht₂
  let rWeakenRoot := buildRootWeakenLoop (k := k) (W₀ := W₀) (L₀ := L₀)
    hRk hRoot hRoot_w hRoot_L embedN rTot.idxOut (by omega) (List.finRange n)
    rTot.builder (fun _ => 0) (fun v hv => absurd (List.mem_finRange v) hv)
    rTot.prop (fun _ _ => rfl)
  have hWk_root : W₀ + (R + 1) * W₀ ≤ k := by
    dsimp only [W₀, k]
    calc (R + 1) + (R + 1) * (R + 1) = (R + 1) * (R + 2) := by ring
      _ ≤ (R + 2) * (R + 2) := Nat.mul_le_mul_right (R + 2) (by omega)
      _ = (R + 2) ^ 2 := by ring
  let rSolve := solveHalvingGen hn hk hL₀_pos hL₀ hW₀_w rTot.idxOut R n W₀ L₀ 1
    hRoot hnR (Nat.le_refl n) hWk_root hRoot_w hRoot_L hRoot_hcw [] (by rfl)
    (Nat.le_refl 1) rWeakenRoot.builder rWeakenRoot.idxOut
    (fun u => rWeakenRoot.liftIdx (rTot.prop u)) rWeakenRoot.prop
  let stEnd : ResKStep (2 * n * n) := .weaken rSolve.idx []
  have hsvEnd : stEnd.isValid k (wphpSurplusCNF (2 * n) n) rSolve.builder.derived = true := by
    dsimp only [stEnd, ResKStep.isValid]
    rw [rSolve.derived_eq]; rfl
  let finP := rSolve.builder.push stEnd hsvEnd
  have hne : finP.1.1.steps ≠ [] := by
    rw [finP.2.1]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlast : (finP.1.1.steps.getLast hne).dnf = [] := by
    dsimp only [finP, ResKBuilder.push]
    rw [List.getLast_concat]
    rfl
  refine ⟨finP.1.1.toProof hne hlast, ?_⟩
  dsimp only [ResKProof.symbolSize, ResKBuilder.toProof]
  rw [finP.2.1, WeakPigeonholeComposition.resKStepsSymbolSize_append,
    rSolve.steps_eq, rWeakenRoot.steps_eq, rTot.steps_eq]
  have hb0_nil : b0.steps = [] := rfl
  rw [hb0_nil, List.nil_append, WeakPigeonholeComposition.resKStepsSymbolSize_append,
    WeakPigeonholeComposition.resKStepsSymbolSize_append, resKStepsSymbolSize_singleton]
  have hdnf_nil : dnfSize stEnd.dnf = 1 := rfl
  have hL0_bound : L₀ ≤ 2 ^ (R * R) := by
    dsimp only [L₀]
    calc n ^ R ≤ (2 ^ R) ^ R := Nat.pow_le_pow_left hnR R
      _ = 2 ^ (R * R) := by rw [← Nat.pow_mul]
  have hrTot_sym : resKStepsSymbolSize rTot.ext ≤ 2 ^ (24 * (R + 2) ^ 2) := by
    have h1 := rTot.ext_sym
    have hbase : 2 * n * (2 * n + 1) ≤ 2 ^ (2 * R + 4) := by
      have hn2 : 2 * n + 1 ≤ 2 ^ (R + 2) := by
        have : 1 ≤ 2 ^ R := Nat.one_le_two_pow; rw [Nat.pow_succ, Nat.pow_succ]; omega
      have hn1 : 2 * n ≤ 2 ^ (R + 1) := by rw [Nat.pow_succ]; omega
      calc 2 * n * (2 * n + 1) ≤ 2 ^ (R + 1) * 2 ^ (R + 2) := Nat.mul_le_mul hn1 hn2
        _ = 2 ^ (2 * R + 3) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ 2 ^ (2 * R + 4) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hcap : doubleTotLayerCap n R ≤ 2 ^ (4 * R * R + 10 * R + 20) := by
      dsimp only [doubleTotLayerCap]
      have hA : n * L₀ * (n + 2) + 1 ≤ 2 ^ (R * R + 2 * R + 3) := by
        have hn2 : n + 2 ≤ 2 ^ (R + 1) := by
          have : 2 ≤ 2 ^ R := Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
            (Nat.pow_le_pow_right (by decide : 0 < 2) hR)
          rw [Nat.pow_succ]; omega
        have hp : n * L₀ * (n + 2) ≤ 2 ^ (R * R + 2 * R + 1) := by
          calc n * L₀ * (n + 2) ≤ 2 ^ R * 2 ^ (R * R) * 2 ^ (R + 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul hnR hL0_bound) hn2
            _ = 2 ^ (R * R + 2 * R + 1) := by
                rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        have : 1 ≤ 2 ^ (R * R + 2 * R + 1) := Nat.one_le_two_pow
        have hp2 : 2 ^ (R * R + 2 * R + 2) = 2 * 2 ^ (R * R + 2 * R + 1) :=
          qpw_two_pow_mul_eq (by omega)
        have hp3 : 2 ^ (R * R + 2 * R + 2) ≤ 2 ^ (R * R + 2 * R + 3) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      have hB : 2 * ((n + 1) * (n * L₀ + 1) * (n + 1)) * (R + 3) + 4 ≤
          2 ^ (R * R + 5 * R + 12) := by
        have hn1 : n + 1 ≤ 2 ^ (R + 1) := by
          have : 1 ≤ 2 ^ R := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
        have hnl : n * L₀ + 1 ≤ 2 ^ (R * R + R + 1) := by
          have : 1 ≤ 2 ^ (R * R + R) := Nat.one_le_two_pow
          have hp : n * L₀ ≤ 2 ^ (R * R + R) := by
            calc n * L₀ ≤ 2 ^ R * 2 ^ (R * R) := Nat.mul_le_mul hnR hL0_bound
              _ = 2 ^ (R * R + R) := by rw [← Nat.pow_add]; congr 1; omega
          rw [Nat.pow_succ]; omega
        have hr3 : R + 3 ≤ 2 ^ (R + 2) := by
          have haux : ∀ r : Nat, r + 3 ≤ 2 ^ (r + 2) := fun r => by
            induction r with
            | zero => decide
            | succ r ih => rw [Nat.add_right_comm, Nat.pow_succ]; omega
          exact haux R
        have hprod : 2 * ((n + 1) * (n * L₀ + 1) * (n + 1)) * (R + 3) ≤
            2 ^ (R * R + 4 * R + 6) := by
          calc _ ≤ 2 ^ 1 * (2 ^ (R + 1) * 2 ^ (R * R + R + 1) * 2 ^ (R + 1)) * 2 ^ (R + 2) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 2
                  (Nat.mul_le_mul (Nat.mul_le_mul hn1 hnl) hn1)) hr3
            _ = 2 ^ (R * R + 4 * R + 6) := by
                have hexp : 1 + (R + 1 + (R * R + R + 1) + (R + 1)) + (R + 2) =
                    R * R + 4 * R + 6 := by ring
                rw [← hexp]
                simp only [Nat.pow_add]
        have : 4 ≤ 2 ^ (R * R + 4 * R + 6) := Nat.le_trans (by decide : 4 ≤ 2 ^ 2)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        have hp7 : 2 ^ (R * R + 4 * R + 7) = 2 * 2 ^ (R * R + 4 * R + 6) :=
          qpw_two_pow_mul_eq (by omega)
        have hp_le : 2 ^ (R * R + 4 * R + 7) ≤ 2 ^ (R * R + 5 * R + 12) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      calc (n * n ^ R * (n + 2) + 1) *
            (2 * ((n + 1) * (n * n ^ R + 1) * (n + 1)) * (R + 3) + 4)
          ≤ 2 ^ (R * R + 2 * R + 3) * 2 ^ (R * R + 5 * R + 12) := Nat.mul_le_mul hA hB
        _ = 2 ^ (2 * R * R + 7 * R + 15) := by rw [← Nat.pow_add]; congr 1; ring
        _ ≤ 2 ^ (4 * R * R + 10 * R + 20) := Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith)
    have hchain : (R + 1) * (2 ^ R * (2 * n)) * doubleTotLayerCap n R ≤ 2 ^ (22 * (R + 2) ^ 2) := by
      have hR1 : R + 1 ≤ 2 ^ R := by
        have haux : ∀ r : Nat, r + 1 ≤ 2 ^ r := fun r => by
          induction r with
          | zero => decide
          | succ r ih => rw [Nat.pow_succ]; omega
        exact haux R
      have h2n : 2 ^ R * (2 * n) ≤ 2 ^ (2 * R + 1) := by
        calc 2 ^ R * (2 * n) ≤ 2 ^ R * (2 * 2 ^ R) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hnR)
          _ = 2 * (2 ^ R * 2 ^ R) := by ring
          _ = 2 ^ (2 * R + 1) := by
              rw [← Nat.pow_add, show R + R = 2 * R by omega, Nat.pow_succ, Nat.mul_comm]
      have hexp : R + (2 * R + 1) + (4 * R * R + 10 * R + 20) ≤ 22 * (R + 2) ^ 2 := by nlinarith
      calc (R + 1) * (2 ^ R * (2 * n)) * doubleTotLayerCap n R
          ≤ 2 ^ R * 2 ^ (2 * R + 1) * 2 ^ (4 * R * R + 10 * R + 20) :=
            Nat.mul_le_mul (Nat.mul_le_mul hR1 h2n) hcap
        _ = 2 ^ (R + (2 * R + 1) + (4 * R * R + 10 * R + 20)) := by rw [← Nat.pow_add, ← Nat.pow_add]
        _ ≤ 2 ^ (22 * (R + 2) ^ 2) := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
    have hp1 : 2 ^ (2 * R + 4) ≤ 2 ^ (22 * (R + 2) ^ 2) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith)
    have hp2 : 2 ^ (22 * (R + 2) ^ 2 + 1) = 2 * 2 ^ (22 * (R + 2) ^ 2) :=
      qpw_two_pow_mul_eq rfl
    have hp3 : 2 ^ (22 * (R + 2) ^ 2 + 1) ≤ 2 ^ (24 * (R + 2) ^ 2) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith)
    have hsum : 2 * n * (2 * n + 1) + (R + 1) * (2 ^ R * (2 * n)) * doubleTotLayerCap n R ≤
        2 ^ (24 * (R + 2) ^ 2) := by
      calc 2 * n * (2 * n + 1) + (R + 1) * (2 ^ R * (2 * n)) * doubleTotLayerCap n R
          ≤ 2 ^ (2 * R + 4) + 2 ^ (22 * (R + 2) ^ 2) := Nat.add_le_add hbase hchain
        _ ≤ 2 ^ (22 * (R + 2) ^ 2) + 2 ^ (22 * (R + 2) ^ 2) := Nat.add_le_add_right hp1 _
        _ = 2 ^ (22 * (R + 2) ^ 2 + 1) := by rw [hp2, Nat.two_mul]
        _ ≤ 2 ^ (24 * (R + 2) ^ 2) := hp3
    dsimp only [R] at hsum
    exact Nat.le_trans h1 hsum
  have hrW_sym : resKStepsSymbolSize rWeakenRoot.ext ≤ 2 ^ (24 * (R + 2) ^ 2) := by
    have h1 := rWeakenRoot.ext_sym
    have hlen_fr : (List.finRange n).length = n := List.length_finRange
    have h2 : (List.finRange n).length * (n * L₀ * (W₀ + 1) + 4) ≤ 2 ^ (24 * (R + 2) ^ 2) := by
      rw [hlen_fr]
      have hw1 : W₀ + 1 ≤ 2 ^ (R + 2) := by
        have haux : ∀ r : Nat, r + 2 ≤ 2 ^ (r + 2) := fun r => by
          induction r with
          | zero => decide
          | succ r ih => rw [Nat.add_right_comm, Nat.pow_succ]; omega
        exact haux R
      have hnl : n * L₀ ≤ 2 ^ (R * R + R) := by
        calc n * L₀ ≤ 2 ^ R * 2 ^ (R * R) := Nat.mul_le_mul hnR hL0_bound
          _ = 2 ^ (R * R + R) := by rw [← Nat.pow_add]; congr 1; omega
      have hp : n * L₀ * (W₀ + 1) ≤ 2 ^ (R * R + 2 * R + 2) := by
        calc _ ≤ 2 ^ (R * R + R) * 2 ^ (R + 2) := Nat.mul_le_mul hnl hw1
          _ = 2 ^ (R * R + 2 * R + 2) := by rw [← Nat.pow_add]; congr 1; omega
      have h4 : 4 ≤ 2 ^ (R * R + 2 * R + 2) := Nat.le_trans (by decide : 4 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      have hp3 : 2 ^ (R * R + 2 * R + 3) = 2 * 2 ^ (R * R + 2 * R + 2) :=
        qpw_two_pow_mul_eq (by omega)
      have hfin : n * (n * L₀ * (W₀ + 1) + 4) ≤ 2 ^ (R * R + 3 * R + 3) := by
        calc _ ≤ 2 ^ R * 2 ^ (R * R + 2 * R + 3) := Nat.mul_le_mul hnR (by omega)
          _ = 2 ^ (R * R + 3 * R + 3) := by rw [← Nat.pow_add]; congr 1; omega
      have hexp : R * R + 3 * R + 3 ≤ 24 * (R + 2) ^ 2 := by nlinarith
      exact Nat.le_trans hfin (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)
    exact Nat.le_trans h1 h2
  have hrS_sym : resKStepsSymbolSize rSolve.ext ≤ 2 ^ (30 * (R + 2) ^ 3) := by
    have h1 := Nat.le_trans rSolve.ext_sym
      (halvingGenSymBound_le hn hR hnR hL0_bound hWk_root)
    have hL32 : L₀ + 1 + 32 ≤ 2 ^ (2 * (R + 2) ^ 2) := by
      have hrr : 1 ≤ R * R := Nat.mul_pos hR hR
      have h33 : 33 ≤ 2 ^ (R * R + 5) := Nat.le_trans (by decide : 33 ≤ 2 ^ 6)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      have hL' : L₀ ≤ 2 ^ (R * R + 5) := Nat.le_trans hL0_bound
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      have hp : 2 ^ (R * R + 6) = 2 * 2 ^ (R * R + 5) := qpw_two_pow_mul_eq (by omega)
      have hexp : R * R + 6 ≤ 2 * (R + 2) ^ 2 := by nlinarith
      have hle : 2 ^ (R * R + 6) ≤ 2 ^ (2 * (R + 2) ^ 2) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hexp
      omega
    have hL3 : (L₀ + 1 + 32) ^ 3 ≤ 2 ^ (6 * (R + 2) ^ 2) := by
      calc (L₀ + 1 + 32) ^ 3 ≤ (2 ^ (2 * (R + 2) ^ 2)) ^ 3 := Nat.pow_le_pow_left hL32 3
        _ = 2 ^ (6 * (R + 2) ^ 2) := by rw [← Nat.pow_mul]; congr 1; ring
    have hpow : (2 ^ (20 * (R + 2) ^ 2)) ^ (R + 1) * (L₀ + 1 + 32) ^ 3 ≤
        2 ^ (20 * (R + 2) ^ 2 * (R + 1) + 6 * (R + 2) ^ 2) := by
      calc _ ≤ 2 ^ (20 * (R + 2) ^ 2 * (R + 1)) * 2 ^ (6 * (R + 2) ^ 2) := by
            rw [← Nat.pow_mul]; exact Nat.mul_le_mul_left _ hL3
        _ = 2 ^ (20 * (R + 2) ^ 2 * (R + 1) + 6 * (R + 2) ^ 2) := by rw [← Nat.pow_add]
    have hexp : 20 * (R + 2) ^ 2 * (R + 1) + 6 * (R + 2) ^ 2 ≤ 30 * (R + 2) ^ 3 := by
      calc 20 * (R + 2) ^ 2 * (R + 1) + 6 * (R + 2) ^ 2
          = (20 * (R + 1) + 6) * (R + 2) ^ 2 := by ring
        _ ≤ 30 * (R + 2) * (R + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = 30 * (R + 2) ^ 3 := by ring
    exact Nat.le_trans h1 (Nat.le_trans hpow (Nat.pow_le_pow_right (by decide : 0 < 2) hexp))
  have h24_30 : 2 ^ (24 * (R + 2) ^ 2) ≤ 2 ^ (30 * (R + 2) ^ 3) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by
      have : 1 ≤ (R + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      nlinarith)
  have hrTot_30 : resKStepsSymbolSize rTot.ext ≤ 2 ^ (30 * (R + 2) ^ 3) :=
    Nat.le_trans hrTot_sym h24_30
  have hrW_30 : resKStepsSymbolSize rWeakenRoot.ext ≤ 2 ^ (30 * (R + 2) ^ 3) :=
    Nat.le_trans hrW_sym h24_30
  have h1_30 : 1 ≤ 2 ^ (30 * (R + 2) ^ 3) := Nat.one_le_two_pow
  have hsum4 : resKStepsSymbolSize rTot.ext + resKStepsSymbolSize rWeakenRoot.ext +
      resKStepsSymbolSize rSolve.ext + 1 + 1 ≤
      2 ^ (30 * (R + 2) ^ 3 + 3) := by
    have h4 : 2 ^ (30 * (R + 2) ^ 3 + 3) = 8 * 2 ^ (30 * (R + 2) ^ 3) := by
      rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add]; congr 1; omega
    omega
  have hexp_fin : 30 * (ceilLog2 n + 2) ^ 3 + 3 ≤ 32 * (ceilLog2 n + 2) ^ 3 := by
    have hbase2 : 2 ≤ ceilLog2 n + 2 := by omega
    have hcube : 8 ≤ (ceilLog2 n + 2) ^ 3 := Nat.le_trans (by decide : 8 ≤ 2 ^ 3)
      (Nat.pow_le_pow_left hbase2 3)
    omega
  have hfin : 2 ^ (30 * (R + 2) ^ 3 + 3) ≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3) := by
    dsimp only [R]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hexp_fin
  rw [hdnf_nil]
  exact Nat.le_trans hsum4 hfin

end PNP.QuasiPolyAC0FregeAndResPolylogWPHPCore







