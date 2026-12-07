/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import PNP.Krentel88QueryBoundedFPNPAndCompCore

/-!
# Krentel (1988) Query-Hierarchy Collapse, Logarithmic Collapse, and Sharpness Witnesses

This module formalizes Flagship Theorems 3 and 4 of Mark W. Krentel, *"The complexity of
optimization problems"*, *Journal of Computer and System Sciences* **36**(3):490–509 (June 1988),
`doi:10.1016/0022-0000(88)90039-6`, directly over the concrete `OptPMachine`, `FPNPMachine`,
`CorePolyTimeFn`, and `bmTableauCNF` infrastructure of `PNP.Krentel88QueryBoundedFPNPAndCompCore`.

## Main Contents

1. **Concrete `CNFSAT`, `InBM_NP`-Completeness, and Prefix-Restricted CNF (`Section 1`):**
   - `cnfSatWord` with `cnfSatWord_in_NP` and `inBM_P_of_cnfSatWord_inP` (via `bmTableauCNF` and
     `core_encode_bmTableauCNF`), plus `prefixUnitClauses` and `cnfWithPrefixWord` supporting
     polynomial-time prefix clamping on arbitrary encoded CNF formulas.
2. **Flagship Theorem 3A — Krentel's Constant-Query Hierarchy Collapse (`Section 2`):**
   - Concrete `maxSatIdx k` over `(2 ^ k + 1)`-tuples of CNF formulas (`maxSatIdx_in_optPConst`,
     `maxSatIdx_in_fpNPConst`), polynomial-time pigeonhole leaf enumeration (`elimIdx`,
     `core_elimIdx`, `elimIdx_preserves_sat`), and fixed-width prefix-list tree pruning proving
     `krentel88_query_collapse_implies_P_eq_NP`:
     `(∀ f, InFPNPConst (k + 1) f → InFPNPConst k f) → SATCertificate.InP SATCertificate.satWord ∧
     ∀ L, UniversalMachineNKt.InBM_NP L → SecondOrderBoundedArith.InBM_P L`.
3. **Flagship Theorems 3B & 3C — Logarithmic Collapse & Exact `FP = OptP ↔ P = NP` (`Section 3`):**
   - `krentel88_optPLog_eq_optP_implies_P_eq_NP`: if `maxWeightSatWord ∈ FP^{NP[O(log n)]}` (in
     particular if `OptP ⊆ OptP[O(log n)]` or `FP^{NP} ⊆ FP^{NP[O(log n)]}`), enumerating the
     polynomially many oracle traces decides `CNFSAT` in deterministic polynomial time, implying
     `P = NP` in the physical `BinaryMachine` model.
   - `krentel88_fp_eq_optP_iff_P_eq_NP`: exact bidirectional equivalence
     `(∀ f, OptP f → InFP f) ↔ (∀ L, UniversalMachineNKt.InBM_NP L → SecondOrderBoundedArith.InBM_P L)`.
4. **Flagship Theorem 4 — Leaf-Bound Sharpness & Kernel-Checked `rfl`/`decide` Witnesses (`Section 4`):**
   - Unconditional `2^k < 2^{k+1}` leaf-cardinality sharpness (`adaptiveTree_cannot_cover_range_two_pow_succ`)
     with a `decide`-verified `k = 2` vs `k = 3` witness (`4 < 8`).
   - Three concrete kernel-checked `rfl`/`decide` witnesses: (1) 4-variable CNF binary-search
     recovery of `maxWeightSatCNF` in exact `4` threshold queries, (2) 3-query adaptive oracle
     tree whose exact trace is uniquely recovered by lexicographic answer-vector maximization, and
     (3) 3-variable unsatisfiable 4-clause CNF with `maxWeightSatCNF = 0` and `maxClauseSatCNF = 3`.
-/

set_option autoImplicit false

namespace PNP.Krentel88

open PNP.SATCertificate (Word)
open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord unpairWord_pairWord pairWord_inj
  fstWord_length_le sndWord_length_le isPairWord_iff isPairWord_pairWord)
open PNP.HeytingFPBinaryBridge
open PNP.PolyTimeTransducerBridge hiding Word

/-! ## Section 1: Concrete `CNFSAT`, `InBM_NP`-Completeness, and Prefix-Restricted CNF -/

/-- Concrete CNF satisfiability language on encoded `CNFFormula` words. -/
def cnfSatWord (u : Word) : Bool :=
  match decodeCNF u with
  | none => false
  | some (n, cs) => decide (∃ a ∈ wordsOfLen n, evalCNF a cs = true)

private theorem decodeCNF_unpair_spec' {u : Word} {n : ℕ} {cs : List CNFClause}
    (hdec : decodeCNF u = some (n, cs)) :
    isPairWord u = true ∧ (fstWord u).all id = true ∧ (fstWord u).length = n ∧
    decodeCNFClausesAux (sndWord u).length (sndWord u) = some cs := by
  unfold decodeCNF at hdec
  cases hu : unpairWord u with
  | none => simp [hu] at hdec
  | some pr =>
    rcases pr with ⟨nW, csW⟩; simp only [hu] at hdec; split_ifs at hdec with hall
    cases hcs : decodeCNFClausesAux csW.length csW with
    | none => simp [hcs] at hdec
    | some cs' =>
      simp only [hcs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdec
      rcases hdec with ⟨rfl, rfl⟩
      exact ⟨isPairWord_iff.mpr ⟨nW, csW, hu⟩,
        by simpa [fstWord, hu] using hall, by simp [fstWord, hu], by simpa [sndWord, hu] using hcs⟩

private theorem decodeCNF_of_parts' {u : Word} (hisp : isPairWord u = true)
    (hall : (fstWord u).all id = true) {cs : List CNFClause}
    (hcs : decodeCNFClausesAux (sndWord u).length (sndWord u) = some cs) :
    decodeCNF u = some ((fstWord u).length, cs) := by
  obtain ⟨nW, csW, hu⟩ := isPairWord_iff.mp hisp
  have hfst : fstWord u = nW := by simp [fstWord, hu]
  have hsnd : sndWord u = csW := by simp [sndWord, hu]
  rw [hfst] at hall ⊢; rw [hsnd] at hcs; simp [decodeCNF, hu, hall, hcs]

/-- Helper `CorePolyTimeFn` checking whether `(u, a)` decodes to a CNF satisfied by `a.take n`. -/
private theorem core_checkCNFSatAssign :
    CorePolyTimeFn (fun p =>
      let u := fstWord p
      let a := (sndWord p).take (fstWord u).length
      let res := evalCNFWordTriple (sndWord u).length (sndWord u) a
      [isPairWord u && (fstWord u).all id && res.1 && res.2.1]) := by
  have hisp : CorePolyTimeFn (fun p => [isPairWord (fstWord p)]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord) core_fst
  have hall : CorePolyTimeFn (fun p => [(fstWord (fstWord p)).all id]) :=
    core_comp core_allTrue (core_fst_of core_fst)
  have ha : CorePolyTimeFn (fun p => (sndWord p).take (fstWord (fstWord p)).length) :=
    core_take_by_len core_snd (core_fst_of core_fst)
  have htri : CorePolyTimeFn (fun p =>
      let res := evalCNFWordTriple (sndWord (fstWord p)).length (sndWord (fstWord p))
        ((sndWord p).take (fstWord (fstWord p)).length)
      pairWord [res.1] (pairWord [res.2.1] (natToBin res.2.2))) :=
    (core_comp core_evalCNFWordTriple (core_pair (core_snd_of core_fst) ha)).of_eq fun _ => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  exact (core_iteBool hisp (core_iteBool hall
    (core_ite (core_headBit_of (core_fst_of htri))
      (core_ite (core_headBit_of (core_fst_of (core_snd_of htri)))
        (core_const [true]) (core_const [false]))
      (core_const [false])) (core_const [false])) (core_const [false])).of_eq fun p => by
    simp only [fstWord_pairWord, sndWord_pairWord]
    cases isPairWord (fstWord p) <;> cases (fstWord (fstWord p)).all id <;>
      cases (evalCNFWordTriple (sndWord (fstWord p)).length (sndWord (fstWord p))
        ((sndWord p).take (fstWord (fstWord p)).length)).1 <;>
      cases (evalCNFWordTriple (sndWord (fstWord p)).length (sndWord (fstWord p))
        ((sndWord p).take (fstWord (fstWord p)).length)).2.1 <;> rfl

/-- Soundness/completeness of the single-assignment CNF checker. -/
private theorem checkCNFSatAssign_true_iff (u w : Word) (hw : u.length ≤ w.length) :
    (let a := w.take (fstWord u).length
     let res := evalCNFWordTriple (sndWord u).length (sndWord u) a
     isPairWord u && (fstWord u).all id && res.1 && res.2.1) = true ↔
    ∃ n cs, decodeCNF u = some (n, cs) ∧ (w.take n).length = n ∧ evalCNF (w.take n) cs = true := by
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨hisp, hall⟩, hok⟩, hsat⟩
    obtain ⟨ht1, ht2⟩ := evalCNFWordTriple_spec (sndWord u).length (sndWord u) (w.take (fstWord u).length)
    have hisSome : (decodeCNFClausesAux (sndWord u).length (sndWord u)).isSome = true := ht1.symm.trans hok
    cases hcs : decodeCNFClausesAux (sndWord u).length (sndWord u) with
    | none => simp [hcs] at hisSome
    | some cs =>
      have hfl := fstWord_length_le u
      exact ⟨(fstWord u).length, cs, decodeCNF_of_parts' hisp hall hcs,
        by rw [List.length_take]; exact Nat.min_eq_left (by omega), (ht2 cs hcs).1.symm.trans hsat⟩
  · rintro ⟨n, cs, hdec, _, hsat⟩
    obtain ⟨hisp, hall, hfl, hcs⟩ := decodeCNF_unpair_spec' hdec
    obtain ⟨ht1, ht2⟩ := evalCNFWordTriple_spec (sndWord u).length (sndWord u) (w.take n)
    rw [hfl]
    exact ⟨⟨⟨hisp, hall⟩, by simp [ht1, hcs]⟩, (ht2 cs hcs).1.trans hsat⟩

/-- Concrete `cnfSatWord` belongs to physical `BinaryMachine` `NP`. -/
theorem cnfSatWord_in_NP : UniversalMachineNKt.InBM_NP cnfSatWord := by
  let ver : Word → Word → Bool := fun u w =>
    let a := w.take (fstWord u).length
    let res := evalCNFWordTriple (sndWord u).length (sndWord u) a
    isPairWord u && (fstWord u).all id && res.1 && res.2.1
  refine inBM_NP_of_core_verifier 1 1 ver core_checkCNFSatAssign fun u => ?_
  constructor
  · intro hsat
    unfold cnfSatWord at hsat
    cases hdec : decodeCNF u with
    | none => simp [hdec] at hsat
    | some φ =>
      rcases φ with ⟨n, cs⟩
      simp only [hdec, decide_eq_true_eq] at hsat
      obtain ⟨a, ha_mem, ha_sat⟩ := hsat
      have ha_len : a.length = n := mem_wordsOfLen.mp ha_mem
      have hn_le : n ≤ u.length := (decodeCNF_bounds hdec).1
      let w := a ++ List.replicate (u.length + 1 - n) false
      have hw_len : w.length = 1 * (u.length + 1) ^ 1 := by
        simp only [w, List.length_append, ha_len, List.length_replicate, Nat.one_mul, pow_one]; omega
      have htk : w.take n = a := by
        simp only [w]; rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      refine ⟨w, hw_len, (checkCNFSatAssign_true_iff u w (by simp only [Nat.one_mul, pow_one] at hw_len; omega)).mpr
        ⟨n, cs, hdec, by rw [htk]; exact ha_len, by rwa [htk]⟩⟩
  · rintro ⟨w, hw_len, hok⟩
    have hw_ge : u.length ≤ w.length := by simp only [Nat.one_mul, pow_one] at hw_len; omega
    obtain ⟨n, cs, hdec, ha_len, ha_sat⟩ := (checkCNFSatAssign_true_iff u w hw_ge).mp hok
    simp only [cnfSatWord, hdec, decide_eq_true_eq]
    exact ⟨w.take n, mem_wordsOfLen.mpr ha_len, ha_sat⟩

private theorem bm_evaluate_mono_clock' (V : BinaryMachine.Program) (u : Word) {t₁ t₂ : ℕ} {b : Bool}
    (hle : t₁ ≤ t₂) (hb : BinaryMachine.evaluate V u t₁ = some b) :
    BinaryMachine.evaluate V u t₂ = some b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simpa using hb
  | succ d ih =>
    have hprev := ih (Nat.le_add_right t₁ d)
    have hnone := BinaryMachine.haltOutput_halts V _ hprev
    have hrun : (BinaryMachine.boundedRun V (t₁ + d + 1) (BinaryMachine.initial u)).1 =
        (BinaryMachine.boundedRun V (t₁ + d) (BinaryMachine.initial u)).1 := by
      change (BinaryMachine.tick V (BinaryMachine.boundedRun V (t₁ + d) (BinaryMachine.initial u))).1 = _
      simp [BinaryMachine.tick, hnone]
    show BinaryMachine.haltOutput V _ = some b
    rw [← Nat.add_assoc, hrun]; exact hprev

/-- **`CNFSAT` Completeness (`inBM_P_of_cnfSatWord_inP`):**
if concrete `cnfSatWord` is in `InBM_P`, then every language in `InBM_NP` is in `InBM_P`
(and in particular `SATCertificate.InP SATCertificate.satWord`), via direct Cook–Levin
compilation `bmTableauCNF`. -/
theorem inBM_P_of_cnfSatWord_inP (hSAT : SecondOrderBoundedArith.InBM_P cnfSatWord) :
    ∀ L : Word → Bool, UniversalMachineNKt.InBM_NP L → SecondOrderBoundedArith.InBM_P L := by
  have hSAT_core : CorePolyTimeFn (fun u => [cnfSatWord u]) :=
    (inBM_P_iff_corePolyTimeFn_singleton cnfSatWord).mp hSAT
  intro L hL
  obtain ⟨cm, dm, ver, hver, hspec⟩ := core_verifier_of_inBM_NP hL
  let dec : Word → Bool := fun u => let p := splitConcatWitness cm dm u; ver (fstWord p) (sndWord p)
  have hdec_inP : SATCertificate.InP dec :=
    (inBM_P_iff_satInP dec).mp ((inBM_P_iff_corePolyTimeFn_singleton dec).mpr
      (core_comp hver (core_splitConcatWitness cm dm)))
  obtain ⟨V, ct, kt, hV⟩ := hdec_inP
  let ct' := ct * (cm + 1) ^ kt + 1; let kt' := kt * (dm + 1)
  let m : Word → ℕ := fun x => cm * (x.length + 1) ^ dm
  let T : Word → ℕ := fun x => ct' * (x.length + 1) ^ kt'
  have hV_spec : ∀ (x u : Word), u.length = m x →
      (BinaryMachine.evaluate V (x ++ u) (T x) = some true ↔ ver x u = true) := by
    intro x u hu
    have hclk : ct * ((x ++ u).length + 1) ^ kt ≤ T x := by
      have hlen : (x ++ u).length + 1 ≤ (cm + 1) * (x.length + 1) ^ (dm + 1) := by
        rw [List.length_append, hu]
        have h1 : x.length + 1 ≤ (x.length + 1) ^ (dm + 1) :=
          le_trans (by simp) (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_pos _))
        have h2 : cm * (x.length + 1) ^ dm ≤ cm * (x.length + 1) ^ (dm + 1) :=
          Nat.mul_le_mul_left cm (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ dm))
        simp only [m, Nat.add_mul, Nat.one_mul]; omega
      calc ct * ((x ++ u).length + 1) ^ kt
          ≤ ct * ((cm + 1) * (x.length + 1) ^ (dm + 1)) ^ kt :=
            Nat.mul_le_mul_left ct (Nat.pow_le_pow_left hlen kt)
        _ = ct * (cm + 1) ^ kt * (x.length + 1) ^ ((dm + 1) * kt) := by
            rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
        _ ≤ T x := by
            simp only [T, ct', kt', Nat.mul_comm kt (dm + 1), Nat.add_mul, Nat.one_mul]
            exact Nat.le_add_right _ _
    rw [bm_evaluate_mono_clock' V (x ++ u) hclk (hV (x ++ u)), Option.some.injEq]
    simp only [dec, splitConcatWitness_spec cm dm x u hu, fstWord_pairWord, sndWord_pairWord]
  have hcomp : CorePolyTimeFn (fun x => encodeCNF (bmTableauCNF V x (m x) (T x))) :=
    core_encode_bmTableauCNF V m T (core_unary_poly cm dm) (core_unary_poly ct' kt')
      cm ct' dm kt' (fun _ => le_rfl) (fun _ => le_rfl)
  refine (inBM_P_iff_corePolyTimeFn_singleton L).mpr ((core_comp hSAT_core hcomp).of_eq fun x => ?_)
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [cnfSatWord, decodeCNF_encodeCNF, decide_eq_true_eq, hspec x]
  constructor
  · rintro ⟨a, ha_mem, ha_sat⟩
    obtain ⟨hu_len, hev⟩ := bmTableauCNF_sound V x a (m x) (T x) (mem_wordsOfLen.mp ha_mem) ha_sat
    exact ⟨a.take (m x), hu_len, (hV_spec x (a.take (m x)) hu_len).mp hev⟩
  · rintro ⟨u, hu_len, hu_ver⟩
    have hev := (hV_spec x u hu_len).mpr hu_ver
    exact ⟨cnfTabAssign V x u (m x) (T x),
      mem_wordsOfLen.mpr (cnfTabAssign_length V x u (m x) (T x) hu_len),
      bmTableauCNF_complete V x u (m x) (T x) hu_len hev⟩

/-- Corollary: `InBM_P cnfSatWord` implies `SATCertificate.InP SATCertificate.satWord`. -/
theorem satWord_inP_of_cnfSatWord_inP (hSAT : SecondOrderBoundedArith.InBM_P cnfSatWord) :
    SATCertificate.InP SATCertificate.satWord :=
  (inBM_P_iff_satInP _).mp (inBM_P_of_cnfSatWord_inP hSAT _ UniversalMachineNKt.inBM_NP_satWord)

/-- Monotonicity of `decodeCNFClausesAux` in its fuel argument. -/
theorem decodeCNFClausesAux_mono {f₁ f₂ : ℕ} {w : Word} {cs : List CNFClause}
    (hle : f₁ ≤ f₂) (h : decodeCNFClausesAux f₁ w = some cs) :
    decodeCNFClausesAux f₂ w = some cs := by
  induction f₁ generalizing f₂ w cs with
  | zero =>
    cases w with
    | nil => cases f₂ <;> simpa [decodeCNFClausesAux] using h
    | cons _ _ => simp [decodeCNFClausesAux] at h
  | succ f₁ ih =>
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      cases w with
      | nil => simpa [decodeCNFClausesAux] using h
      | cons b p =>
        cases b with
        | false => simp [decodeCNFClausesAux] at h
        | true =>
          simp only [decodeCNFClausesAux] at h ⊢
          cases hu : unpairWord p with
          | none => simp [hu] at h
          | some pr =>
            rcases pr with ⟨cW, rest⟩; simp only [hu] at h ⊢
            cases hc : decodeCNFClauseAux cW.length cW with
            | none => simp [hc] at h
            | some c =>
              simp only [hc] at h ⊢
              cases hr : decodeCNFClausesAux f₁ rest with
              | none => simp [hr] at h
              | some cs' =>
                simp only [hr, Option.map_some, Option.some.injEq] at h
                subst h; rw [ih (by omega) hr]; rfl

/-- Decoding `encodeCNFClausesOnto cs1 acc` returns `cs1 ++ cs2` whenever `acc` decodes to `cs2`. -/
theorem decodeCNFClausesAux_encodeOnto (cs1 : List CNFClause) (acc : Word) (cs2 : List CNFClause)
    (hacc : decodeCNFClausesAux acc.length acc = some cs2) :
    ∀ fuel, (encodeCNFClausesOnto cs1 acc).length ≤ fuel →
      decodeCNFClausesAux fuel (encodeCNFClausesOnto cs1 acc) = some (cs1 ++ cs2) := by
  induction cs1 with
  | nil =>
    intro fuel hfuel
    exact decodeCNFClausesAux_mono hfuel hacc
  | cons c cs1 ih =>
    intro fuel hfuel
    cases fuel with
    | zero => simp [encodeCNFClausesOnto] at hfuel
    | succ fuel' =>
      have hlen_rest : (encodeCNFClausesOnto cs1 acc).length ≤ fuel' := by
        simp only [encodeCNFClausesOnto, List.length_cons, pairWord_length] at hfuel; omega
      simp only [encodeCNFClausesOnto, decodeCNFClausesAux, unpairWord_pairWord,
        decodeCNFClauseAux_encode c _ le_rfl, ih fuel' hlen_rest, Option.map_some, List.cons_append]

/-- Unit clauses clamping the first `|p|` variables of a CNF formula to the bit prefix `p`. -/
def prefixUnitClauses (p : Word) : List CNFClause :=
  (List.range p.length).foldl (fun acc j => [(j, p.getD j false)] :: acc) []

/-- Exact semantics of `prefixUnitClauses p`: an assignment `a` of length `≥ |p|` satisfies
`prefixUnitClauses p` iff `a.take p.length = p`. -/
theorem evalCNF_prefixUnitClauses (a p : Word) (hp : p.length ≤ a.length) :
    evalCNF a (prefixUnitClauses p) = true ↔ a.take p.length = p := by
  have hgen : ∀ k ≤ p.length,
      evalCNF a ((List.range k).foldl (fun acc j => [(j, p.getD j false)] :: acc) []) = true ↔
        ∀ j < k, a.getD j false = p.getD j false := by
    intro k hk
    induction k with
    | zero => simp [evalCNF]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hcons : evalCNF a ([(k, p.getD k false)] ::
          (List.range k).foldl (fun acc j => [(j, p.getD j false)] :: acc) []) =
          (evalCNFClause a [(k, p.getD k false)] &&
            evalCNF a ((List.range k).foldl (fun acc j => [(j, p.getD j false)] :: acc) [])) := rfl
      rw [hcons, Bool.and_eq_true]
      have hlit : evalCNFClause a [(k, p.getD k false)] = true ↔ a.getD k false = p.getD k false := by
        simp only [evalCNFClause, evalCNFLit, List.any_cons, List.any_nil, Bool.or_false]
        cases a.getD k false <;> cases p.getD k false <;> decide
      rw [hlit, ih (by omega)]
      constructor
      · rintro ⟨hk_eq, hlt⟩ j hj
        by_cases hjk : j < k
        · exact hlt j hjk
        · have heq : j = k := by omega
          subst heq; exact hk_eq
      · intro hall; exact ⟨hall k (Nat.lt_succ_self k), fun j hj => hall j (Nat.lt_succ_of_lt hj)⟩
  rw [prefixUnitClauses, hgen p.length le_rfl]
  constructor
  · intro hall
    apply List.ext_getElem
    · rw [List.length_take, Nat.min_eq_left hp]
    · intro j h1 h2
      have hlt : j < p.length := h2
      have hlt_a : j < a.length := by omega
      have hj := hall j hlt
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
        List.getElem?_eq_getElem hlt_a, List.getElem_take] using hj
  · intro htk j hj
    have h1 := congrArg (fun l => l.getD j false) htk
    simpa [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj] using h1

/-- Encoded CNF formula obtained by clamping the first `|p|` variables of `u` to prefix `p`. -/
def cnfWithPrefixWord (u p : Word) : Word :=
  pairWord (fstWord u) (encodeCNFClausesOnto (prefixUnitClauses p) (sndWord u))

/-- Exact satisfiability semantics of `cnfWithPrefixWord u p`. -/
theorem cnfSatWord_cnfWithPrefixWord {u p : Word} {n : ℕ} {cs : List CNFClause}
    (hdec : decodeCNF u = some (n, cs)) (hp : p.length ≤ n) :
    cnfSatWord (cnfWithPrefixWord u p) = true ↔
      ∃ a ∈ wordsOfLen n, a.take p.length = p ∧ evalCNF a cs = true := by
  obtain ⟨_, hall, hfl, hcs⟩ := decodeCNF_unpair_spec' hdec
  have hdec' : decodeCNF (cnfWithPrefixWord u p) = some (n, prefixUnitClauses p ++ cs) := by
    simp only [cnfWithPrefixWord, decodeCNF, unpairWord_pairWord, hall, ↓reduceIte, hfl,
      decodeCNFClausesAux_encodeOnto (prefixUnitClauses p) (sndWord u) cs hcs _ le_rfl,
      Option.map_some]
  simp only [cnfSatWord, hdec', decide_eq_true_eq]
  apply exists_congr; intro a
  apply and_congr_right; intro ha
  have ha_len : a.length = n := mem_wordsOfLen.mp ha
  rw [show evalCNF a (prefixUnitClauses p ++ cs) = (evalCNF a (prefixUnitClauses p) && evalCNF a cs) by
    simp [evalCNF, List.all_append], Bool.and_eq_true, evalCNF_prefixUnitClauses a p (by omega)]

/-- Polynomial-time construction of `cnfWithPrefixWord u p` in `CorePolyTimeFn`. -/
theorem core_cnfWithPrefixWord :
    CorePolyTimeFn (fun z => cnfWithPrefixWord (fstWord z) (sndWord z)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc
    else
      let jb := sndWord acc
      let jW := fstWord jb
      let csAcc := sndWord jb
      pairWord rem.tail (pairWord (true :: jW) (encodeCNFClausesOnto [[(jW.length, rem.headD false)]] csAcc))
  have hacc : CorePolyTimeFn (fun z : Word => fstWord (sndWord z)) := core_fst_of core_snd
  have hrem := core_fst_of hacc; have hjb := core_snd_of hacc
  have hjW := core_fst_of hjb; have hcsAcc := core_snd_of hjb
  have hb : CorePolyTimeFn (fun z => [(fstWord (fstWord (sndWord z))).headD false]) :=
    (core_ite (core_headBit_of hrem) (core_const [true]) (core_const [false])).of_eq fun z => by
      cases fstWord (fstWord (sndWord z)) with | nil => rfl | cons b _ => cases b <;> rfl
  have hnextCs : CorePolyTimeFn (fun z =>
      encodeCNFClausesOnto [[((fstWord (sndWord (fstWord (sndWord z)))).length,
        (fstWord (fstWord (sndWord z))).headD false)]] (sndWord (sndWord (fstWord (sndWord z))))) :=
    (core_encCl1 (core_replicate_by_len true hjW) hb hcsAcc).of_eq fun _ => by simp
  have hstep : CorePolyTimeFn (fun z => step ((fstWord z).headD false) (fstWord (sndWord z)) (sndWord (sndWord z))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem) (core_pair (core_consBit_of hjW true) hnextCs))).of_eq fun z => by
      dsimp only [step]; cases fstWord (fstWord (sndWord z)) <;> simp
  have hloop := core_loopBits_bounded core_snd
    (core_pair core_snd (core_pair (core_const []) (core_snd_of core_fst))) hstep
    (fun z st => ∃ rem j csAcc, st = pairWord rem (pairWord (List.replicate j true) csAcc) ∧
      rem.length + j = (sndWord z).length ∧
      csAcc.length ≤ (sndWord (fstWord z)).length + j * (8 * (sndWord z).length + 21))
    80 2
    (fun z => ⟨sndWord z, 0, sndWord (fstWord z), rfl, by simp, by simp⟩)
    (fun z _ st ⟨rem, j, csAcc, hst, hlen, hcsL⟩ => by
      subst hst
      have hpL : (sndWord z).length ≤ z.length := sndWord_length_le z
      have hcs0L : (sndWord (fstWord z)).length ≤ z.length :=
        (sndWord_length_le _).trans (fstWord_length_le z)
      have hjL : j ≤ z.length := by omega
      have hsq : z.length * z.length ≤ (z.length + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have h1sq : z.length + 1 ≤ (z.length + 1) ^ 2 := Nat.le_self_pow (by decide) _
      have hjmul : j * (8 * (sndWord z).length + 21) ≤ 8 * (z.length + 1) ^ 2 + 21 * (z.length + 1) ^ 2 := by
        have h1 : j * (8 * (sndWord z).length + 21) = 8 * (j * (sndWord z).length) + 21 * j := by ring
        have h2 : j * (sndWord z).length ≤ z.length * z.length := Nat.mul_le_mul hjL hpL
        omega
      refine ⟨by rw [pairWord_length, pairWord_length, List.length_replicate]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], j, csAcc, by simp [step], hlen, hcsL⟩
      | cons b rtl =>
        refine ⟨rtl, j + 1, encodeCNFClausesOnto [[(j, b)]] csAcc, by simp [step, List.replicate_succ],
          by simp at hlen ⊢; omega, ?_⟩
        have hinc : (encodeCNFClausesOnto [[(j, b)]] csAcc).length ≤ csAcc.length + 8 * j + 21 := by
          simp [encodeCNFClausesOnto, encodeCNFClause, encodeCNFLit, pairWord_length]; omega
        have hlt : j ≤ (sndWord z).length := by simp at hlen; omega
        rw [Nat.add_mul, Nat.one_mul]; omega)
  have hfold : ∀ (xs rem : Word) (j : ℕ) (csAcc z : Word) (p : Word),
      xs.length = rem.length → j + rem.length = p.length →
      (∀ t < rem.length, rem.getD t false = p.getD (j + t) false) →
      sndWord (sndWord (xs.foldl (fun a c => step c a z)
        (pairWord rem (pairWord (List.replicate j true) csAcc)))) =
      encodeCNFClausesOnto ((List.range rem.length).foldl
        (fun acc t => [(j + t, p.getD (j + t) false)] :: acc) []) csAcc := by
    intro xs; induction xs with
    | nil =>
      intro rem j csAcc z p hlen _ _
      cases rem with | nil => simp [encodeCNFClausesOnto] | cons _ _ => simp at hlen
    | cons c xs ih =>
      intro rem j csAcc z p hlen hjr hrem
      cases rem with
      | nil => simp at hlen
      | cons b rtl =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hb_eq : b = p.getD j false := by simpa using hrem 0 (Nat.zero_lt_succ _)
        have hst : step c (pairWord (b :: rtl) (pairWord (List.replicate j true) csAcc)) z =
            pairWord rtl (pairWord (List.replicate (j + 1) true)
              (encodeCNFClausesOnto [[(j, p.getD j false)]] csAcc)) := by
          simp [step, List.replicate_succ, hb_eq]
        rw [List.foldl_cons, hst, ih rtl (j + 1) _ z p hlen (by simp at hjr; omega) (fun t ht => by
          have h := hrem (t + 1) (Nat.succ_lt_succ ht)
          simpa [show j + (t + 1) = j + 1 + t by omega] using h)]
        conv_rhs =>
          rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        have hshift : ∀ (l : List ℕ) (base : List CNFClause) (f : ℕ → CNFClause),
            l.foldl (fun acc t => f t :: acc) base = l.foldl (fun acc t => f t :: acc) [] ++ base := by
          intro l; induction l with
          | nil => intro base _; simp
          | cons y ys ihl =>
            intro base f; simp only [List.foldl_cons]
            rw [ihl (f y :: base) f, ihl [f y] f, List.append_assoc, List.singleton_append]
        rw [hshift _ _ (fun t => [(j + (t + 1), p.getD (j + (t + 1)) false)]),
          encodeCNFClausesOnto_append, Nat.add_zero]
        congr 1; congr 1
        funext acc t; simp only [show j + 1 + t = j + (t + 1) by omega]
  exact (core_pair (core_fst_of core_fst) (core_snd_of (core_snd_of hloop))).of_eq fun z => by
    simp only [cnfWithPrefixWord, prefixUnitClauses]
    congr 1
    simpa [Nat.zero_add] using hfold (sndWord z) (sndWord z) 0 (sndWord (fstWord z)) z (sndWord z)
      rfl (by simp) (fun _ _ => by simp)

/-! ## Section 2: Flagship Theorem 3A — Krentel's Constant-Query Hierarchy Collapse (`Theorem 4.2`) -/

/-- Canonical right-nested tuple packing of a list of words (`[] ↦ []`, `w :: ws ↦ pairWord w (packTuple ws)`). -/
def packTuple : List Word → Word
  | [] => []
  | w :: ws => pairWord w (packTuple ws)

/-- Extract component `j` from a right-nested packed tuple. -/
def getTuple : ℕ → Word → Word
  | 0, u => fstWord u
  | j + 1, u => getTuple j (sndWord u)

/-- `getTuple j (packTuple l)` recovers `l[j]` for every `j < l.length`. -/
theorem getTuple_packTuple (l : List Word) :
    ∀ j (hj : j < l.length), getTuple j (packTuple l) = l[j] := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons w ws ih =>
    intro j hj
    cases j with
    | zero => simp [getTuple, packTuple]
    | succ j' =>
      simp only [getTuple, packTuple, sndWord_pairWord, List.getElem_cons_succ]
      exact ih j' (Nat.lt_of_succ_lt_succ hj)

/-- `getTuple j` is `CorePolyTimeFn` for every fixed index `j`. -/
theorem core_getTuple (j : ℕ) : CorePolyTimeFn (getTuple j) := by
  induction j with
  | zero => exact core_fst
  | succ j ih => exact (core_comp ih core_snd).of_eq fun _ => rfl

/-- Length of `getTuple j u` is bounded by `u.length`. -/
theorem getTuple_length_le (j : ℕ) (u : Word) : (getTuple j u).length ≤ u.length := by
  induction j generalizing u with
  | zero => exact fstWord_length_le u
  | succ j ih => exact (ih (sndWord u)).trans (sndWord_length_le u)

/-- Krentel's `(2^k + 1)`-tuple optimization function: returns the maximum index `j ∈ {0, ..., 2^k}`
such that either `j = 0` or `cnfSatWord (getTuple j u) = true`. -/
def maxSatIdx (k : ℕ) (u : Word) : ℕ :=
  ((List.range (2 ^ k + 1)).filter (fun j => decide (j = 0) || cnfSatWord (getTuple j u))).foldl max 0

private theorem foldl_max_spec (l : List ℕ) (init : ℕ) :
    (∀ x ∈ l, x ≤ l.foldl max init) ∧ init ≤ l.foldl max init ∧
    (l.foldl max init = init ∨ l.foldl max init ∈ l) := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    obtain ⟨h1, h2, h3⟩ := ih (max init a)
    refine ⟨fun x hx => ?_, le_trans (le_max_left _ _) h2, ?_⟩
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | htl
      · exact le_trans (le_max_right _ _) h2
      · exact h1 x htl
    · simp only [List.foldl_cons]
      rcases h3 with heq | hmem
      · rw [heq]
        rcases le_total init a with h | h
        · rw [max_eq_right h]; exact Or.inr (by simp)
        · rw [max_eq_left h]; exact Or.inl rfl
      · exact Or.inr (by simp [hmem])

/-- Exact specification of `maxSatIdx k u`. -/
theorem maxSatIdx_spec (k : ℕ) (u : Word) :
    maxSatIdx k u ≤ 2 ^ k ∧
    (∀ j ≤ 2 ^ k, cnfSatWord (getTuple j u) = true → j ≤ maxSatIdx k u) ∧
    (maxSatIdx k u = 0 ∨ cnfSatWord (getTuple (maxSatIdx k u) u) = true) := by
  set L := (List.range (2 ^ k + 1)).filter (fun j => decide (j = 0) || cnfSatWord (getTuple j u))
  obtain ⟨h1, _, h3⟩ := foldl_max_spec L 0
  refine ⟨?_, fun j hj hsat => h1 j (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hsat]⟩), ?_⟩
  · rcases h3 with heq | hmem
    · change L.foldl max 0 ≤ 2 ^ k; rw [heq]; exact Nat.zero_le _
    · have := (List.mem_filter.mp hmem).1; rw [List.mem_range] at this; change L.foldl max 0 ≤ 2 ^ k; omega
  · rcases h3 with heq | hmem
    · exact Or.inl heq
    · have h2 := (List.mem_filter.mp hmem).2
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
      exact h2

/-- For every `k : ℕ`, `maxSatIdx k` belongs to `OptP[k + 1]`. -/
theorem maxSatIdx_in_optPConst (k : ℕ) : OptPConst (k + 1) (maxSatIdx k) := by
  have h2k_lt : 2 ^ k < 2 ^ (k + 1) := by
    rw [pow_succ']; have := Nat.two_pow_pos k; omega
  let validFn : Word → Word → Bool := fun u w =>
    let j := bitsToNatMSB (w.take (k + 1))
    if j == 0 then true
    else if j ≤ 2 ^ k then
      let uj := getTuple j u
      let a := (w.drop (k + 1)).take (fstWord uj).length
      let res := evalCNFWordTriple (sndWord uj).length (sndWord uj) a
      isPairWord uj && (fstWord uj).all id && res.1 && res.2.1
    else false
  have hvalid_poly : CorePolyTimeFn (fun p => [validFn (fstWord p) (sndWord p)]) := by
    have hidx : CorePolyTimeFn (fun p => natToBin (bitsToNatMSB ((sndWord p).take (k + 1)))) :=
      core_comp core_natToBin_bitsToNatMSB
        ((core_take_by_len core_snd (core_const (List.replicate (k + 1) true))).of_eq fun _ => by simp)
    have hdrop : CorePolyTimeFn (fun p => (sndWord p).drop (k + 1)) :=
      (core_drop_by_len core_snd (core_const (List.replicate (k + 1) true))).of_eq fun _ => by simp
    have hbranch : ∀ j : ℕ, CorePolyTimeFn (fun p =>
        let uj := getTuple j (fstWord p)
        let a := ((sndWord p).drop (k + 1)).take (fstWord uj).length
        let res := evalCNFWordTriple (sndWord uj).length (sndWord uj) a
        [isPairWord uj && (fstWord uj).all id && res.1 && res.2.1]) := fun j =>
      (core_comp core_checkCNFSatAssign (core_pair (core_comp (core_getTuple j) core_fst) hdrop)).of_eq fun _ => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hchain : ∀ m : ℕ, CorePolyTimeFn (fun p =>
        let j := bitsToNatMSB ((sndWord p).take (k + 1))
        [if j = 0 then true
         else if j < m then
           let uj := getTuple j (fstWord p)
           let a := ((sndWord p).drop (k + 1)).take (fstWord uj).length
           let res := evalCNFWordTriple (sndWord uj).length (sndWord uj) a
           isPairWord uj && (fstWord uj).all id && res.1 && res.2.1
         else false]) := by
      intro m; induction m with
      | zero =>
        exact (core_iteBool (core_eq hidx (core_const (natToBin 0)))
          (core_const [true]) (core_const [false])).of_eq fun p => by
          by_cases h0 : bitsToNatMSB ((sndWord p).take (k + 1)) = 0
          · simp [h0]
          · simp [h0]
      | succ m ih =>
        have hcase : CorePolyTimeFn (fun p =>
            [if m = 0 then true
             else
               let uj := getTuple m (fstWord p)
               let a := ((sndWord p).drop (k + 1)).take (fstWord uj).length
               let res := evalCNFWordTriple (sndWord uj).length (sndWord uj) a
               isPairWord uj && (fstWord uj).all id && res.1 && res.2.1]) := by
          cases m with
          | zero => exact core_const [true]
          | succ m' => exact hbranch (m' + 1)
        exact (core_iteBool (core_eq hidx (core_const (natToBin m))) hcase ih).of_eq fun p => by
          by_cases hm : bitsToNatMSB ((sndWord p).take (k + 1)) = m
          · rw [hm]; by_cases h0 : m = 0 <;> simp [h0]
          · have hne : natToBin (bitsToNatMSB ((sndWord p).take (k + 1))) ≠ natToBin m :=
              fun heq => hm (by simpa [binToNat_natToBin] using congrArg binToNat heq)
            simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
            by_cases h0 : bitsToNatMSB ((sndWord p).take (k + 1)) = 0
            · simp [h0]
            · simp only [h0, ↓reduceIte, Nat.lt_succ_iff]
              by_cases hlt : bitsToNatMSB ((sndWord p).take (k + 1)) < m
              · simp [hlt, Nat.le_of_lt hlt]
              · have hge : ¬ bitsToNatMSB ((sndWord p).take (k + 1)) ≤ m := by omega
                simp [hlt, hge]
    exact (hchain (2 ^ k + 1)).of_eq fun p => by
      dsimp only [validFn]
      by_cases h0 : bitsToNatMSB ((sndWord p).take (k + 1)) = 0
      · simp [h0]
      · simp [h0, beq_false_of_ne h0]
  let M : OptPMachine := {
    wCoeff := k + 2, wDeg := 1, zBound := fun _ => k + 1
    valid := validFn
    val := fun _ w => bitsToNatMSB (w.take (k + 1))
    valid_poly := hvalid_poly
    val_poly := core_comp core_natToBin_bitsToNatMSB
      ((core_take_by_len core_snd (core_const (List.replicate (k + 1) true))).of_eq fun _ => by simp)
    nonempty := fun u => ⟨List.replicate ((k + 2) * (u.length + 1) ^ 1) false, by simp, by
      dsimp only [validFn]
      have h0 : bitsToNatMSB ((List.replicate ((k + 2) * (u.length + 1) ^ 1) false).take (k + 1)) = 0 := by
        rw [List.take_replicate]; exact bitsToNatMSB_replicate_false _
      rw [h0]; rfl⟩
    val_lt := fun _ w _ _ =>
      lt_of_lt_of_le (bitsToNatMSB_lt_two_pow _) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
  }
  refine ⟨M, fun _ => le_rfl, fun u => Nat.le_antisymm ?_ ?_⟩
  · obtain ⟨hle, _, hor⟩ := maxSatIdx_spec k u
    rcases hor with h0 | hsat
    · rw [h0]; exact Nat.zero_le _
    · set j := maxSatIdx k u
      by_cases hj0 : j = 0
      · rw [hj0]; exact Nat.zero_le _
      · unfold cnfSatWord at hsat
        cases hdec : decodeCNF (getTuple j u) with
        | none => simp [hdec] at hsat
        | some φ =>
          rcases φ with ⟨n, cs⟩; simp only [hdec, decide_eq_true_eq] at hsat
          obtain ⟨a, ha_mem, ha_sat⟩ := hsat
          have ha_len : a.length = n := mem_wordsOfLen.mp ha_mem
          have hn_le : n ≤ (getTuple j u).length := (decodeCNF_bounds hdec).1
          have hj_u : (getTuple j u).length ≤ u.length := getTuple_length_le j u
          have hwit_ge : k + 1 + n ≤ M.witLen u := by
            simp only [M, OptPMachine.witLen, pow_one]
            have : (k + 2) * (u.length + 1) = k * u.length + 2 * u.length + k + 2 := by ring
            omega
          let w := natToBitsMSB (k + 1) j ++ a ++ List.replicate (M.witLen u - (k + 1 + n)) false
          have hw_len : w.length = M.witLen u := by
            simp only [w, List.length_append, natToBitsMSB_length, ha_len, List.length_replicate]; omega
          have htk_j : w.take (k + 1) = natToBitsMSB (k + 1) j := by
            simp only [w, List.append_assoc]
            rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
          have hbj : bitsToNatMSB (w.take (k + 1)) = j := by
            rw [htk_j, bitsToNatMSB_natToBitsMSB (lt_of_le_of_lt hle h2k_lt)]
          have hdrop : w.drop (k + 1) = a ++ List.replicate (M.witLen u - (k + 1 + n)) false := by
            simp only [w, List.append_assoc]
            rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append]
          have htk_a : (w.drop (k + 1)).take n = a := by
            rw [hdrop, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          have hvalid_w : M.valid u w = true := by
            dsimp only [M, validFn]; rw [hbj]; simp only [beq_false_of_ne hj0, Bool.false_eq_true, ↓reduceIte, hle]
            have hge : (getTuple j u).length ≤ (w.drop (k + 1)).length := by
              rw [hdrop, List.length_append, ha_len, List.length_replicate]
              have : (k + 2) * (u.length + 1) = k * u.length + 2 * u.length + k + 2 := by ring
              dsimp only [M, OptPMachine.witLen] at *; rw [pow_one] at *; omega
            exact (checkCNFSatAssign_true_iff (getTuple j u) (w.drop (k + 1)) hge).mpr
              ⟨n, cs, hdec, by rw [htk_a]; exact ha_len, by rwa [htk_a]⟩
          rw [show j = M.val u w from hbj.symm]
          exact M.le_optMax hw_len hvalid_w
  · obtain ⟨w, hw_len, hw_val, hw_eq⟩ := M.optMax_attained u
    rw [← hw_eq]; dsimp only [M, validFn] at hw_val ⊢
    set j := bitsToNatMSB (w.take (k + 1))
    by_cases hj0 : j = 0
    · rw [hj0]; exact Nat.zero_le _
    · simp only [beq_false_of_ne hj0, Bool.false_eq_true, ↓reduceIte] at hw_val
      split_ifs at hw_val with hjle
      have hge : (getTuple j u).length ≤ (w.drop (k + 1)).length := by
        have h1 := getTuple_length_le j u
        have h2 : w.length = (k + 2) * (u.length + 1) := by simpa [M, OptPMachine.witLen] using hw_len
        rw [List.length_drop, h2]
        have : (k + 2) * (u.length + 1) = k * u.length + 2 * u.length + k + 2 := by ring
        omega
      obtain ⟨n, cs, hdec, ha_len, ha_sat⟩ :=
        (checkCNFSatAssign_true_iff (getTuple j u) (w.drop (k + 1)) hge).mp hw_val
      have hsat : cnfSatWord (getTuple j u) = true := by
        simp only [cnfSatWord, hdec, decide_eq_true_eq]; exact ⟨_, mem_wordsOfLen.mpr ha_len, ha_sat⟩
      exact (maxSatIdx_spec k u).2.1 j hjle hsat

/-- Explicit list of all `2 ^ k` Boolean words of length `k`. -/
def wordsOfLenList : ℕ → List Word
  | 0 => [[]]
  | k + 1 => (wordsOfLenList k).map (false :: ·) ++ (wordsOfLenList k).map (true :: ·)

/-- `wordsOfLenList k` has exact length `2 ^ k` and contains every word of length `k`. -/
theorem wordsOfLenList_spec (k : ℕ) :
    (wordsOfLenList k).length = 2 ^ k ∧ ∀ w : Word, w.length = k → w ∈ wordsOfLenList k := by
  induction k with
  | zero =>
    refine ⟨rfl, fun w hw => by rw [List.eq_nil_of_length_eq_zero hw]; simp [wordsOfLenList]⟩
  | succ k ih =>
    refine ⟨by simp [wordsOfLenList, ih.1, pow_succ']; ring, fun w hw => ?_⟩
    cases w with
    | nil => simp at hw
    | cons b tl =>
      have htl := ih.2 tl (Nat.succ.inj hw)
      simp only [wordsOfLenList, List.mem_append, List.mem_map]
      cases b
      · exact Or.inl ⟨tl, htl, rfl⟩
      · exact Or.inr ⟨tl, htl, rfl⟩

/-- Check whether `j` appears among `M.finish u (h.take (M.qBound u.length))` for any `h ∈ hs`. -/
def hitsCandidate (M : FPNPMachine) (hs : List Word) (u : Word) (j : ℕ) : Bool :=
  hs.any fun h => M.finish u (h.take (M.qBound u.length)) == j

/-- First non-realizable index `j* ∈ {0, ..., 2^k}` missed by all `2^k` leaf outputs of `M` on `u`. -/
def elimIdx (M : FPNPMachine) (k : ℕ) (u : Word) : ℕ :=
  ((List.range (2 ^ k + 1)).filter (fun j => !hitsCandidate M (wordsOfLenList k) u j)).headD 0

/-- **Krentel's Pigeonhole Tuple-Elimination Lemma (`elimIdx_spec`):**
if `M` makes at most `k` queries and computes `maxSatIdx k`, then `elimIdx M k u` lies in
`{0, ..., 2^k}` and is guaranteed to differ from `maxSatIdx k u`. -/
theorem elimIdx_spec (M : FPNPMachine) (k : ℕ)
    (hq : ∀ n, M.qBound n ≤ k) (heq : ∀ u, maxSatIdx k u = M.eval u) (u : Word) :
    elimIdx M k u < 2 ^ k + 1 ∧ elimIdx M k u ≠ maxSatIdx k u := by
  set hs := wordsOfLenList k
  set f : Word → ℕ := fun h => M.finish u (h.take (M.qBound u.length))
  have hcard_img : (hs.toFinset.image f).card ≤ 2 ^ k :=
    (Finset.card_image_le).trans ((List.toFinset_card_le hs).trans (by rw [(wordsOfLenList_spec k).1]))
  have hex : ∃ j ∈ Finset.range (2 ^ k + 1), j ∉ hs.toFinset.image f := by
    by_contra hall; push Not at hall
    have hsub : Finset.range (2 ^ k + 1) ⊆ hs.toFinset.image f := fun j hj => hall j hj
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle; omega
  obtain ⟨j0, hj0_r, hj0_n⟩ := hex
  have hfilt_ne : ((List.range (2 ^ k + 1)).filter (fun j => !hitsCandidate M hs u j)) ≠ [] := by
    intro hemp
    have hmem : j0 ∈ (List.range (2 ^ k + 1)).filter (fun j => !hitsCandidate M hs u j) := by
      rw [List.mem_filter, List.mem_range]
      refine ⟨Finset.mem_range.mp hj0_r, ?_⟩
      simp only [hitsCandidate, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      intro h hh hfj
      exact hj0_n (Finset.mem_image.mpr ⟨h, List.mem_toFinset.mpr hh, hfj⟩)
    rw [hemp] at hmem; cases hmem
  have hmem_head : elimIdx M k u ∈ (List.range (2 ^ k + 1)).filter (fun j => !hitsCandidate M hs u j) := by
    unfold elimIdx
    cases hl : (List.range (2 ^ k + 1)).filter (fun j => !hitsCandidate M hs u j) with
    | nil => exact absurd hl hfilt_ne
    | cons a _ => simp
  rw [List.mem_filter, List.mem_range] at hmem_head
  refine ⟨hmem_head.1, fun hbad => ?_⟩
  have htr_pad : M.runTrace u ++ List.replicate (k - M.qBound u.length) false ∈ hs := by
    apply (wordsOfLenList_spec k).2
    have hle := hq u.length
    simp only [List.length_append, M.runTrace_length, List.length_replicate]; omega
  have htk : (M.runTrace u ++ List.replicate (k - M.qBound u.length) false).take (M.qBound u.length) =
      M.runTrace u := by
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hhit : hitsCandidate M hs u (maxSatIdx k u) = true := by
    rw [hitsCandidate, List.any_eq_true]
    exact ⟨_, htr_pad, by rw [htk, heq u, FPNPMachine.eval]; simp⟩
  rw [hbad, hhit] at hmem_head; simp at hmem_head

/-- Dropping the `j*`-th formula from a `(2^k + 1)`-element list preserves existential satisfiability
whenever `j* < 2^k + 1` and `j* ≠ maxSatIdx k (packTuple L)`. -/
theorem elimIdx_preserves_sat (k : ℕ) (L : List Word) (hL : L.length = 2 ^ k + 1)
    {jStar : ℕ} (hj_lt : jStar < 2 ^ k + 1) (hj_ne : jStar ≠ maxSatIdx k (packTuple L)) :
    (∃ w ∈ L, cnfSatWord w = true) ↔ (∃ w ∈ L.eraseIdx jStar, cnfSatWord w = true) := by
  have hmem_of_ne : ∀ (r : ℕ) (hr : r < L.length), r ≠ jStar → L[r] ∈ L.eraseIdx jStar := by
    intro r hr hne
    have hlen_er : (L.eraseIdx jStar).length = L.length - 1 := List.length_eraseIdx_of_lt (by omega)
    by_cases hlt : r < jStar
    · exact List.mem_iff_getElem.mpr ⟨r, by omega, List.getElem_eraseIdx_of_lt (by omega) hlt⟩
    · exact List.mem_iff_getElem.mpr ⟨r - 1, by omega, by
        rw [List.getElem_eraseIdx_of_ge (by omega) (by omega)]; congr 1; omega⟩
  constructor
  · rintro ⟨w, hw_mem, hw_sat⟩
    obtain ⟨r, hr_lt, rfl⟩ := List.getElem_of_mem hw_mem
    have hspec := maxSatIdx_spec k (packTuple L)
    by_cases hne : r ≠ jStar
    · exact ⟨L[r], hmem_of_ne r hr_lt hne, hw_sat⟩
    · have hrj : r = jStar := Classical.not_not.mp hne; subst hrj
      set m := maxSatIdx k (packTuple L)
      have hm_lt : m < L.length := by have := hspec.1; omega
      by_cases hj0 : r = 0
      · subst hj0
        have hsat_m : cnfSatWord (getTuple m (packTuple L)) = true := hspec.2.2.resolve_left (Ne.symm hj_ne)
        rw [getTuple_packTuple L m hm_lt] at hsat_m
        exact ⟨L[m], hmem_of_ne m hm_lt (Ne.symm hj_ne), hsat_m⟩
      · have hle_m : r ≤ m := hspec.2.1 r (by omega) (by rwa [getTuple_packTuple L r hr_lt])
        have hsat_m : cnfSatWord (getTuple m (packTuple L)) = true := hspec.2.2.resolve_left (by omega)
        rw [getTuple_packTuple L m hm_lt] at hsat_m
        exact ⟨L[m], hmem_of_ne m hm_lt (Ne.symm hj_ne), hsat_m⟩
  · rintro ⟨w, hw_mem, hw_sat⟩
    exact ⟨w, List.mem_of_mem_eraseIdx hw_mem, hw_sat⟩

/-- Computing `elimIdx M k u` (as a unary/binary number) is `CorePolyTimeFn` for every fixed `k`. -/
theorem core_elimIdx (M : FPNPMachine) (k : ℕ) :
    CorePolyTimeFn (fun u => natToBin (elimIdx M k u)) := by
  have hhit : ∀ (hs : List Word) (j : ℕ), CorePolyTimeFn (fun u => [hitsCandidate M hs u j]) := by
    intro hs j; induction hs with
    | nil => exact core_const [false]
    | cons h tl ih =>
      have htake_h : CorePolyTimeFn (fun u => h.take (M.qBound u.length)) :=
        (core_take_by_len (core_const h) M.qBound_poly).of_eq fun _ => by simp
      have hfin : CorePolyTimeFn (fun u => natToBin (M.finish u (h.take (M.qBound u.length)))) :=
        (core_comp M.finish_poly (core_pair core_id htake_h)).of_eq fun _ => by
          simp only [fstWord_pairWord, sndWord_pairWord]
      have heq_j : CorePolyTimeFn (fun u => [M.finish u (h.take (M.qBound u.length)) == j]) :=
        (core_eq hfin (core_const (natToBin j))).of_eq fun u => by
          by_cases he : M.finish u (h.take (M.qBound u.length)) = j
          · simp [he]
          · have hne : natToBin (M.finish u (h.take (M.qBound u.length))) ≠ natToBin j :=
              fun hc => he (by simpa [binToNat_natToBin] using congrArg binToNat hc)
            simp [beq_false_of_ne he, beq_false_of_ne hne]
      exact (core_iteBool heq_j (core_const [true]) ih).of_eq fun u => by
        simp only [hitsCandidate, List.any_cons]
        cases M.finish u (h.take (M.qBound u.length)) == j <;> simp
  have hfilt : ∀ (l : List ℕ),
      CorePolyTimeFn (fun u => natToBin ((l.filter (fun j => !hitsCandidate M (wordsOfLenList k) u j)).headD 0)) := by
    intro l; induction l with
    | nil => exact core_const (natToBin 0)
    | cons a tl ih =>
      exact (core_iteBool (hhit (wordsOfLenList k) a) ih (core_const (natToBin a))).of_eq fun u => by
        cases h : hitsCandidate M (wordsOfLenList k) u a <;> simp [h]
  exact hfilt (List.range (2 ^ k + 1))

/-- Fixed-depth expansion of a packed prefix list `packTuple L` (replacing each `p` with
`p ++ [false]` and `p ++ [true]`). -/
private def expandPackAux : ℕ → Word → Word → Word
  | 0, acc, _ => acc
  | n + 1, acc, L =>
    if L.isEmpty then acc
    else
      let p := fstWord L
      expandPackAux n (pairWord (p ++ [false]) (pairWord (p ++ [true]) acc)) (sndWord L)

private def expandListAux : List Word → List Word → List Word
  | acc, [] => acc
  | acc, p :: ps => expandListAux ((p ++ [false]) :: (p ++ [true]) :: acc) ps

private theorem expandPackAux_eq (N : ℕ) : ∀ (accL L : List Word), L.length ≤ N →
    expandPackAux N (packTuple accL) (packTuple L) = packTuple (expandListAux accL L) := by
  induction N with
  | zero =>
    intro accL L hL; obtain rfl : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    rfl
  | succ N ih =>
    intro accL L hL
    cases L with
    | nil => rfl
    | cons p ps =>
      have hne : (pairWord p (packTuple ps)).isEmpty = false := by
        cases h : pairWord p (packTuple ps) with
        | nil => have := pairWord_length p (packTuple ps); rw [h] at this; simp at this
        | cons _ _ => rfl
      simp only [expandPackAux, packTuple, hne, Bool.false_eq_true, ↓reduceIte,
        fstWord_pairWord, sndWord_pairWord, expandListAux]
      exact ih ((p ++ [false]) :: (p ++ [true]) :: accL) ps (by simp at hL; omega)

private theorem expandListAux_spec (accL L : List Word) :
    (expandListAux accL L).length = accL.length + 2 * L.length ∧
    ∀ q, q ∈ expandListAux accL L ↔ q ∈ accL ∨ ∃ p ∈ L, q = p ++ [false] ∨ q = p ++ [true] := by
  induction L generalizing accL with
  | nil => simp [expandListAux]
  | cons p ps ih =>
    obtain ⟨hl, hm⟩ := ih ((p ++ [false]) :: (p ++ [true]) :: accL)
    refine ⟨by simp [expandListAux, hl]; omega, fun q => ?_⟩
    simp only [expandListAux, hm, List.mem_cons]
    constructor
    · rintro ((rfl | rfl | ha) | ⟨p', hp', hq⟩)
      · exact Or.inr ⟨p, Or.inl rfl, Or.inl rfl⟩
      · exact Or.inr ⟨p, Or.inl rfl, Or.inr rfl⟩
      · exact Or.inl ha
      · exact Or.inr ⟨p', Or.inr hp', hq⟩
    · rintro (ha | ⟨p', rfl | hp', hq⟩)
      · exact Or.inl (Or.inr (Or.inr ha))
      · rcases hq with rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr ⟨p', hp', hq⟩

private theorem core_expandPackAux (N : ℕ) :
    CorePolyTimeFn (fun z => expandPackAux N (fstWord z) (sndWord z)) := by
  induction N with
  | zero => exact core_fst
  | succ N ih =>
    have hp := core_fst_of core_snd
    have hacc' := core_pair (core_append hp (core_const [false]))
      (core_pair (core_append hp (core_const [true])) core_fst)
    exact (core_ite (core_isNil_of core_snd) core_fst
      (core_comp ih (core_pair hacc' (core_snd_of core_snd)))).of_eq fun z => by
      dsimp only [expandPackAux]
      cases sndWord z with
      | nil => simp
      | cons _ _ => simp [fstWord_pairWord, sndWord_pairWord]

/-- Fixed-depth length check `hasLenPack m w`: returns `true` iff `packTuple L` has `L.length ≥ m`. -/
private def hasLenPack : ℕ → Word → Bool
  | 0, _ => true
  | m + 1, L => !L.isEmpty && hasLenPack m (sndWord L)

private theorem hasLenPack_spec (m : ℕ) : ∀ L : List Word,
    hasLenPack m (packTuple L) = decide (m ≤ L.length) := by
  induction m with
  | zero => intro _; simp [hasLenPack]
  | succ m ih =>
    intro L; cases L with
    | nil => simp [hasLenPack, packTuple]
    | cons p ps =>
      have hne : (pairWord p (packTuple ps)).isEmpty = false := by
        cases h : pairWord p (packTuple ps) with
        | nil => have := pairWord_length p (packTuple ps); rw [h] at this; simp at this
        | cons _ _ => rfl
      simp [hasLenPack, packTuple, hne, ih ps]

private theorem core_hasLenPack (m : ℕ) : CorePolyTimeFn (fun L => [hasLenPack m L]) := by
  induction m with
  | zero => exact core_const [true]
  | succ m ih =>
    exact (core_ite (core_isNil_of core_id) (core_const [false]) (core_comp ih core_snd)).of_eq fun L => by
      dsimp only [hasLenPack]; cases L <;> simp

/-- Pack the first `m` prefixes of `L` mapped through `cnfWithPrefixWord u`. -/
private def mapPrefixPack : ℕ → Word → Word → Word
  | 0, _, _ => []
  | m + 1, u, L => pairWord (cnfWithPrefixWord u (fstWord L)) (mapPrefixPack m u (sndWord L))

private theorem mapPrefixPack_eq (m : ℕ) : ∀ (u : Word) (L : List Word), m ≤ L.length →
    mapPrefixPack m u (packTuple L) = packTuple ((L.take m).map (cnfWithPrefixWord u)) := by
  induction m with
  | zero => intro _ _ _; rfl
  | succ m ih =>
    intro u L hm; cases L with
    | nil => simp at hm
    | cons p ps =>
      simp only [mapPrefixPack, packTuple, fstWord_pairWord, sndWord_pairWord, List.take_succ_cons,
        List.map_cons, ih u ps (by simp at hm; omega)]

private theorem core_mapPrefixPack (m : ℕ) :
    CorePolyTimeFn (fun z => mapPrefixPack m (fstWord z) (sndWord z)) := by
  induction m with
  | zero => exact core_const []
  | succ m ih =>
    have hhd : CorePolyTimeFn (fun z => cnfWithPrefixWord (fstWord z) (fstWord (sndWord z))) :=
      (core_comp core_cnfWithPrefixWord (core_pair core_fst (core_fst_of core_snd))).of_eq fun _ => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have htl : CorePolyTimeFn (fun z => mapPrefixPack m (fstWord z) (sndWord (sndWord z))) :=
      (core_comp ih (core_pair core_fst (core_snd_of core_snd))).of_eq fun _ => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    exact core_pair hhd htl

/-- Erase index `j` from a packed list `packTuple L`, leaving `L` untouched if `j ≥ m`. -/
private def eraseIdxPack (m j : ℕ) (L : Word) : Word :=
  if j < m then
    let rec go : ℕ → ℕ → Word → Word
      | 0, _, xs => xs
      | _ + 1, 0, xs => sndWord xs
      | n + 1, i + 1, xs => pairWord (fstWord xs) (go n i (sndWord xs))
    go m j L
  else L

private theorem eraseIdxPack_eq (m : ℕ) (j : ℕ) (L : List Word) (hj : j < m) (hm : m ≤ L.length) :
    eraseIdxPack m j (packTuple L) = packTuple (L.eraseIdx j) := by
  simp only [eraseIdxPack, hj, ↓reduceIte]
  induction m generalizing j L with
  | zero => omega
  | succ m ih =>
    cases L with
    | nil => simp at hm
    | cons p ps =>
      cases j with
      | zero => simp [eraseIdxPack.go, packTuple]
      | succ j' =>
        simp only [eraseIdxPack.go, packTuple, fstWord_pairWord, sndWord_pairWord,
          List.eraseIdx_cons_succ, ih j' ps (by omega) (by simp at hm; omega)]

private theorem core_eraseIdxPack (m : ℕ) :
    CorePolyTimeFn (fun z => eraseIdxPack m (binToNat (fstWord z)) (sndWord z)) := by
  have hgo : ∀ (n i : ℕ), CorePolyTimeFn (fun L => eraseIdxPack.go n i L) := by
    intro n; induction n with
    | zero => intro _; exact core_id
    | succ n ih =>
      intro i; cases i with
      | zero => exact core_snd
      | succ i' => exact core_pair core_fst (core_comp (ih i') core_snd)
  have hcan : CorePolyTimeFn (fun z => natToBin (binToNat (fstWord z))) :=
    (core_comp core_reverse_word
      (core_comp core_stripLeadingFalse (core_comp core_reverse_word core_fst))).of_eq fun z => by
        rw [← natToBin_bitsToNatMSB (fstWord z).reverse, ← binToNat_reverse (fstWord z).reverse,
          List.reverse_reverse]
  have hchain : ∀ bound : ℕ, CorePolyTimeFn (fun z =>
      if binToNat (fstWord z) < bound then eraseIdxPack.go m (binToNat (fstWord z)) (sndWord z)
      else sndWord z) := by
    intro bound; induction bound with
    | zero => exact core_snd
    | succ b ih =>
      exact (core_iteBool (core_eq hcan (core_const (natToBin b)))
        (core_comp (hgo m b) core_snd) ih).of_eq fun z => by
        by_cases hb : binToNat (fstWord z) = b
        · simp [hb]
        · have hne : natToBin (binToNat (fstWord z)) ≠ natToBin b :=
            fun hc => hb (by simpa [binToNat_natToBin] using congrArg binToNat hc)
          simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, Nat.lt_succ_iff]
          by_cases hlt : binToNat (fstWord z) < b
          · simp [hlt, Nat.le_of_lt hlt]
          · simp [hlt, show ¬ binToNat (fstWord z) ≤ b by omega]
  exact hchain m

/-- Single shrink step: if packed list `L` has at least `2^k + 1` prefixes, eliminate one
non-realizable prefix via `elimIdx M k`; otherwise return `L`. -/
private def shrinkOncePack (M : FPNPMachine) (k : ℕ) (u L : Word) : Word :=
  if hasLenPack (2 ^ k + 1) L then
    let jStar := elimIdx M k (mapPrefixPack (2 ^ k + 1) u L)
    eraseIdxPack (2 ^ k + 1) jStar L
  else L

private theorem core_shrinkOncePack (M : FPNPMachine) (k : ℕ) :
    CorePolyTimeFn (fun z => shrinkOncePack M k (fstWord z) (sndWord z)) := by
  have hlen : CorePolyTimeFn (fun z => [hasLenPack (2 ^ k + 1) (sndWord z)]) :=
    core_comp (core_hasLenPack (2 ^ k + 1)) core_snd
  have hj := core_comp (core_elimIdx M k) (core_mapPrefixPack (2 ^ k + 1))
  have her : CorePolyTimeFn (fun z =>
      eraseIdxPack (2 ^ k + 1) (elimIdx M k (mapPrefixPack (2 ^ k + 1) (fstWord z) (sndWord z))) (sndWord z)) :=
    (core_comp (core_eraseIdxPack (2 ^ k + 1)) (core_pair hj core_snd)).of_eq fun _ => by
      simp only [fstWord_pairWord, sndWord_pairWord, binToNat_natToBin]
  exact (core_iteBool hlen her core_snd).of_eq fun _ => rfl

/-- Fixed-depth existential CNF satisfaction check across at most `N` packed assignments. -/
private def anySatPack : ℕ → Word → Word → Bool
  | 0, _, _ => false
  | N + 1, u, L =>
    if L.isEmpty then false
    else
      let a := (fstWord L).take (fstWord u).length
      let res := evalCNFWordTriple (sndWord u).length (sndWord u) a
      (isPairWord u && (fstWord u).all id && res.1 && res.2.1) || anySatPack N u (sndWord L)

private theorem core_anySatPack (N : ℕ) :
    CorePolyTimeFn (fun z => [anySatPack N (fstWord z) (sndWord z)]) := by
  induction N with
  | zero => exact core_const [false]
  | succ N ih =>
    have hchk : CorePolyTimeFn (fun z =>
        let u := fstWord z; let a := (fstWord (sndWord z)).take (fstWord u).length
        let res := evalCNFWordTriple (sndWord u).length (sndWord u) a
        [isPairWord u && (fstWord u).all id && res.1 && res.2.1]) :=
      (core_comp core_checkCNFSatAssign (core_pair core_fst (core_fst_of core_snd))).of_eq fun _ => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hrest : CorePolyTimeFn (fun z => [anySatPack N (fstWord z) (sndWord (sndWord z))]) :=
      (core_comp ih (core_pair core_fst (core_snd_of core_snd))).of_eq fun _ => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    exact (core_ite (core_isNil_of core_snd) (core_const [false])
      (core_iteBool hchk (core_const [true]) hrest)).of_eq fun z => by
      dsimp only [anySatPack]
      cases hsz : sndWord z with
      | nil => simp
      | cons hd tl =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        cases (isPairWord (fstWord z) && (fstWord (fstWord z)).all id &&
          (evalCNFWordTriple (sndWord (fstWord z)).length (sndWord (fstWord z))
            ((fstWord (hd :: tl)).take (fstWord (fstWord z)).length)).1 &&
          (evalCNFWordTriple (sndWord (fstWord z)).length (sndWord (fstWord z))
            ((fstWord (hd :: tl)).take (fstWord (fstWord z)).length)).2.1) <;> simp

private theorem anySatPack_spec (N : ℕ) : ∀ (u : Word) (L : List Word) {n : ℕ} {cs : List CNFClause},
    decodeCNF u = some (n, cs) → L.length ≤ N → (∀ a ∈ L, a.length = n) →
    (anySatPack N u (packTuple L) = true ↔ ∃ a ∈ L, evalCNF a cs = true) := by
  induction N with
  | zero =>
    intro u L n cs _ hL _
    obtain rfl : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [anySatPack]
  | succ N ih =>
    intro u L n cs hdec hL halen
    cases L with
    | nil => simp [anySatPack, packTuple]
    | cons a tl =>
      have hne : (pairWord a (packTuple tl)).isEmpty = false := by
        cases h : pairWord a (packTuple tl) with
        | nil => have := pairWord_length a (packTuple tl); rw [h] at this; simp at this
        | cons _ _ => rfl
      obtain ⟨hisp, hall, hfl, hcs⟩ := decodeCNF_unpair_spec' hdec
      have ha_len : a.length = n := halen a (by simp)
      have htk : a.take (fstWord u).length = a := by rw [hfl, List.take_of_length_le (by omega)]
      obtain ⟨ht1, ht2⟩ := evalCNFWordTriple_spec (sndWord u).length (sndWord u) a
      have hhead : (isPairWord u && (fstWord u).all id &&
          (evalCNFWordTriple (sndWord u).length (sndWord u) a).1 &&
          (evalCNFWordTriple (sndWord u).length (sndWord u) a).2.1) = evalCNF a cs := by
        simp [hisp, hall, ht1, hcs, (ht2 cs hcs).1]
      simp only [anySatPack, packTuple, hne, Bool.false_eq_true, ↓reduceIte,
        fstWord_pairWord, sndWord_pairWord, htk, hhead, Bool.or_eq_true,
        ih u tl hdec (by simp at hL; omega) (fun x hx => halen x (by simp [hx])), List.mem_cons]
      constructor
      · rintro (ha | ⟨b, hb, hbs⟩)
        · exact ⟨a, Or.inl rfl, ha⟩
        · exact ⟨b, Or.inr hb, hbs⟩
      · rintro ⟨b, rfl | hb, hbs⟩
        · exact Or.inl hbs
        · exact Or.inr ⟨b, hb, hbs⟩

private theorem packTuple_length_le (L : List Word) (n : ℕ) (h : ∀ p ∈ L, p.length ≤ n) :
    (packTuple L).length ≤ L.length * (2 * n + 2) := by
  induction L with
  | nil => simp [packTuple]
  | cons p ps ih =>
    have hp := h p (by simp)
    have hps := ih (fun q hq => h q (by simp [hq]))
    simp only [packTuple, pairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- **Flagship Theorem 3A (`krentel88_query_collapse_implies_P_eq_NP` — Krentel 1988, Theorem 4.2):**
for every constant `k : ℕ`, if `FP^{NP[k+1]} ⊆ FP^{NP[k]}`, then concrete `CNFSAT` (`cnfSatWord`),
`SATCertificate.satWord`, and every language in physical `BinaryMachine` `NP` belong to
deterministic polynomial time (`P = NP`). -/
theorem krentel88_query_collapse_implies_P_eq_NP (k : ℕ)
    (hcoll : ∀ f : Word → ℕ, InFPNPConst (k + 1) f → InFPNPConst k f) :
    SecondOrderBoundedArith.InBM_P cnfSatWord ∧
    SATCertificate.InP SATCertificate.satWord ∧
    ∀ L : Word → Bool, UniversalMachineNKt.InBM_NP L → SecondOrderBoundedArith.InBM_P L := by
  have hSAT_P : SecondOrderBoundedArith.InBM_P cnfSatWord := by
    cases k with
    | zero =>
      -- `FP^{NP[1]} ⊆ FP^{NP[0]} = FP`: apply directly to `fun u => if cnfSatWord u then 1 else 0`!
      let f0 : Word → ℕ := fun u => if cnfSatWord u then 1 else 0
      have hf0_1 : InFPNPConst 1 f0 := by
        refine ⟨{
          oracle := cnfSatWord
          oracle_in_NP := cnfSatWord_in_NP
          qBound := fun _ => 1
          qBound_poly := core_const [true]
          nextQuery := fun x _ => x
          nextQuery_poly := core_fst
          finish := fun _ h => if h.headD false then 1 else 0
          finish_poly := (core_ite (core_headBit_of core_snd) (core_const (natToBin 1))
            (core_const (natToBin 0))).of_eq fun p => by
              cases sndWord p with | nil => rfl | cons b _ => cases b <;> rfl
        }, fun _ => le_rfl, fun u => by
          simp only [f0, FPNPMachine.eval, FPNPMachine.runTrace, FPNPMachine.runTraceStep,
            List.nil_append, List.headD_cons]; rfl⟩
      have hf0_fp : InFP f0 := (inFP_iff_inFPNPZero f0).mpr (hcoll f0 hf0_1)
      refine (inBM_P_iff_corePolyTimeFn_singleton cnfSatWord).mpr ?_
      exact (core_ite (core_isNil_of hf0_fp) (core_const [false]) (core_const [true])).of_eq fun u => by
        dsimp only [f0]; by_cases h : cnfSatWord u = true <;> simp [h]
    | succ k' =>
      set k := k' + 1
      obtain ⟨M, hMq, hMeq⟩ := hcoll (maxSatIdx k) (optPConst_subset_fpNPConst (maxSatIdx_in_optPConst k))
      -- One full variable-extension + `2^k`-step pruning map on packed prefix lists:
      let shrinkIter : ℕ → Word → Word → Word := fun r u L => (shrinkOncePack M k u)^[r] L
      let stepList : Word → Word → Word := fun u L => shrinkIter (2 ^ k) u (expandPackAux (2 ^ k) [] L)
      have hshrinkIter_poly : ∀ r : ℕ, CorePolyTimeFn (fun z => shrinkIter r (fstWord z) (sndWord z)) := by
        intro r; induction r with
        | zero => exact core_snd
        | succ r ih =>
          have h1 := core_shrinkOncePack M k
          exact (core_comp ih (core_pair core_fst h1)).of_eq fun z => by
            simp only [shrinkIter, Function.iterate_succ_apply, fstWord_pairWord, sndWord_pairWord]
      have hstepList_poly : CorePolyTimeFn (fun z => stepList (fstWord z) (sndWord z)) :=
        (core_comp (hshrinkIter_poly (2 ^ k))
          (core_pair core_fst (core_comp (core_expandPackAux (2 ^ k)) (core_pair (core_const []) core_snd)))).of_eq
          fun _ => by simp only [stepList, fstWord_pairWord, sndWord_pairWord]
      -- Single shrink preserves prefix list invariants and strictly decreases length when `> 2^k`.
      have hshrink_step : ∀ (u : Word) {n d : ℕ} {cs : List CNFClause} (L : List Word),
          decodeCNF u = some (n, cs) → d ≤ n → (∀ p ∈ L, p.length = d) →
          ∃ L' : List Word, shrinkOncePack M k u (packTuple L) = packTuple L' ∧
            (∀ p ∈ L', p.length = d) ∧
            L'.length = (if L.length ≤ 2 ^ k then L.length else L.length - 1) ∧
            ((∃ p ∈ L, ∃ a ∈ wordsOfLen n, a.take d = p ∧ evalCNF a cs = true) ↔
             (∃ p ∈ L', ∃ a ∈ wordsOfLen n, a.take d = p ∧ evalCNF a cs = true)) := by
        intro u n d cs L hdec hd hplen
        unfold shrinkOncePack
        rw [hasLenPack_spec]
        by_cases hbig : 2 ^ k + 1 ≤ L.length
        · simp only [decide_eq_true hbig, ↓reduceIte, mapPrefixPack_eq (2 ^ k + 1) u L hbig]
          set tup := (L.take (2 ^ k + 1)).map (cnfWithPrefixWord u)
          have htup_len : tup.length = 2 ^ k + 1 := by simp [tup, hbig]
          obtain ⟨hj_lt, hj_ne⟩ := elimIdx_spec M k hMq hMeq (packTuple tup)
          set jStar := elimIdx M k (packTuple tup)
          refine ⟨L.eraseIdx jStar, eraseIdxPack_eq (2 ^ k + 1) jStar L hj_lt hbig,
            fun p hp => hplen p (List.mem_of_mem_eraseIdx hp), ?_, ?_⟩
          · simp [show ¬ L.length ≤ 2 ^ k by omega, List.length_eraseIdx_of_lt (by omega : jStar < L.length)]
          · have hsplit : L = L.take (2 ^ k + 1) ++ L.drop (2 ^ k + 1) := (List.take_append_drop _ _).symm
            have her_split : L.eraseIdx jStar = (L.take (2 ^ k + 1)).eraseIdx jStar ++ L.drop (2 ^ k + 1) := by
              conv_lhs => rw [hsplit]
              rw [List.eraseIdx_append_of_lt_length (by simp; omega)]
            have hpres := elimIdx_preserves_sat k tup htup_len hj_lt hj_ne
            have hmap_er : tup.eraseIdx jStar = ((L.take (2 ^ k + 1)).eraseIdx jStar).map (cnfWithPrefixWord u) :=
              List.eraseIdx_map (f := cnfWithPrefixWord u) (l := L.take (2 ^ k + 1)) (n := jStar)
            have hiff_mem : ∀ (S : List Word), (∀ p ∈ S, p.length = d) →
                ((∃ w ∈ S.map (cnfWithPrefixWord u), cnfSatWord w = true) ↔
                 (∃ p ∈ S, ∃ a ∈ wordsOfLen n, a.take d = p ∧ evalCNF a cs = true)) := by
              intro S hS; constructor
              · rintro ⟨_, hw, hsat⟩; rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
                have hpl := hS p hp
                rw [cnfSatWord_cnfWithPrefixWord hdec (by omega), hpl] at hsat
                exact ⟨p, hp, hsat⟩
              · rintro ⟨p, hp, a, ha, htk, hsat⟩
                refine ⟨cnfWithPrefixWord u p, List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
                have hpl := hS p hp
                rw [cnfSatWord_cnfWithPrefixWord hdec (by omega), hpl]
                exact ⟨a, ha, htk, hsat⟩
            have htake_iff :
                (∃ p ∈ L.take (2 ^ k + 1), ∃ a ∈ wordsOfLen n, a.take d = p ∧ evalCNF a cs = true) ↔
                (∃ p ∈ (L.take (2 ^ k + 1)).eraseIdx jStar,
                  ∃ a ∈ wordsOfLen n, a.take d = p ∧ evalCNF a cs = true) := by
              rw [← hiff_mem (L.take (2 ^ k + 1)) (fun p hp => hplen p (List.mem_of_mem_take hp)),
                ← hiff_mem ((L.take (2 ^ k + 1)).eraseIdx jStar)
                  (fun p hp => hplen p (List.mem_of_mem_take (List.mem_of_mem_eraseIdx hp))),
                ← hmap_er]
              exact hpres
            conv_lhs => rw [hsplit]
            rw [her_split]
            simp only [List.mem_append]
            constructor
            · rintro ⟨p, hp1 | hp2, hex⟩
              · obtain ⟨q, hq, hex'⟩ := htake_iff.mp ⟨p, hp1, hex⟩; exact ⟨q, Or.inl hq, hex'⟩
              · exact ⟨p, Or.inr hp2, hex⟩
            · rintro ⟨p, hp1 | hp2, hex⟩
              · obtain ⟨q, hq, hex'⟩ := htake_iff.mpr ⟨p, hp1, hex⟩; exact ⟨q, Or.inl hq, hex'⟩
              · exact ⟨p, Or.inr hp2, hex⟩
        · refine ⟨L, by simp [hbig], hplen, by simp [show L.length ≤ 2 ^ k by omega], Iff.rfl⟩
      have hshrink_iter : ∀ (r : ℕ) (u : Word) {n d : ℕ} {cs : List CNFClause} (L : List Word),
          decodeCNF u = some (n, cs) → d ≤ n → (∀ p ∈ L, p.length = d) → L.length ≤ 2 ^ k + r →
          ∃ L' : List Word, shrinkIter r u (packTuple L) = packTuple L' ∧
            (∀ p ∈ L', p.length = d) ∧ L'.length ≤ 2 ^ k ∧
            ((∃ p ∈ L, ∃ a ∈ wordsOfLen n, a.take d = p ∧ evalCNF a cs = true) ↔
             (∃ p ∈ L', ∃ a ∈ wordsOfLen n, a.take d = p ∧ evalCNF a cs = true)) := by
        intro r; induction r with
        | zero =>
          intro u n d cs L _ _ hplen hlen
          exact ⟨L, rfl, hplen, by omega, Iff.rfl⟩
        | succ r ih =>
          intro u n d cs L hdec hd hplen hlen
          obtain ⟨L1, hL1_eq, hL1_len, hL1_card, hL1_iff⟩ := hshrink_step u L hdec hd hplen
          have hL1_le : L1.length ≤ 2 ^ k + r := by
            rw [hL1_card]
            rcases le_or_gt L.length (2 ^ k) with hle | hgt
            · simp only [hle, ↓reduceIte]; exact hle.trans (Nat.le_add_right _ _)
            · have hnot : ¬ L.length ≤ 2 ^ k := Nat.not_le.mpr hgt
              simp only [hnot, ↓reduceIte]
              exact Nat.sub_le_of_le_add (by simpa [Nat.add_assoc] using hlen)
          obtain ⟨L2, hL2_eq, hL2_len, hL2_card, hL2_iff⟩ := ih u L1 hdec hd hL1_len hL1_le
          refine ⟨L2, ?_, hL2_len, hL2_card, hL1_iff.trans hL2_iff⟩
          change (shrinkOncePack M k u)^[r] (shrinkOncePack M k u (packTuple L)) = packTuple L2
          rw [hL1_eq]; exact hL2_eq
      -- One full expand+shrink step on any `d < n`!
      have hstep_full : ∀ (u : Word) {n d : ℕ} {cs : List CNFClause} (L : List Word),
          decodeCNF u = some (n, cs) → d < n → (∀ p ∈ L, p.length = d) → L.length ≤ 2 ^ k →
          ∃ L' : List Word, stepList u (packTuple L) = packTuple L' ∧
            (∀ p ∈ L', p.length = d + 1) ∧ L'.length ≤ 2 ^ k ∧
            ((∃ p ∈ L, ∃ a ∈ wordsOfLen n, a.take d = p ∧ evalCNF a cs = true) ↔
             (∃ p ∈ L', ∃ a ∈ wordsOfLen n, a.take (d + 1) = p ∧ evalCNF a cs = true)) := by
        intro u n d cs L hdec hd hplen hLlen
        have hexp_eq : expandPackAux (2 ^ k) [] (packTuple L) = packTuple (expandListAux [] L) :=
          expandPackAux_eq (2 ^ k) [] L hLlen
        obtain ⟨hexp_len, hexp_mem⟩ := expandListAux_spec [] L
        have hexp_plen : ∀ q ∈ expandListAux [] L, q.length = d + 1 := fun q hq => by
          rcases (hexp_mem q).mp hq with hnil | ⟨p, hp, rfl | rfl⟩
          · cases hnil
          · simp [hplen p hp]
          · simp [hplen p hp]
        have hexp_card : (expandListAux [] L).length ≤ 2 ^ k + 2 ^ k := by simp at hexp_len; omega
        obtain ⟨L', hL'_eq, hL'_plen, hL'_card, hL'_iff⟩ :=
          hshrink_iter (2 ^ k) u (expandListAux [] L) hdec (by omega) hexp_plen hexp_card
        refine ⟨L', by dsimp only [stepList]; rw [hexp_eq]; exact hL'_eq, hL'_plen, hL'_card, ?_⟩
        rw [← hL'_iff]
        constructor
        · rintro ⟨p, hp, a, ha, htk, hsat⟩
          have ha_len : a.length = n := mem_wordsOfLen.mp ha
          have htk1 : a.take (d + 1) = p ++ [a[d]'(by omega)] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, htk]
          refine ⟨a.take (d + 1), (hexp_mem _).mpr (Or.inr ⟨p, hp, ?_⟩), a, ha, rfl, hsat⟩
          cases hb : a[d]'(by omega) <;> simp [htk1, hb]
        · rintro ⟨q, hq, a, ha, htk, hsat⟩
          rcases (hexp_mem q).mp hq with hnil | ⟨p, hp, rfl | rfl⟩
          · cases hnil
          · refine ⟨p, hp, a, ha, ?_, hsat⟩
            have h1 := congrArg (List.take d) htk
            rw [List.take_take, Nat.min_eq_left (Nat.le_succ d)] at h1
            conv_rhs at h1 =>
              rw [List.take_append_of_le_length (by rw [hplen p hp]),
                List.take_of_length_le (by rw [hplen p hp])]
            exact h1
          · refine ⟨p, hp, a, ha, ?_, hsat⟩
            have h1 := congrArg (List.take d) htk
            rw [List.take_take, Nat.min_eq_left (Nat.le_succ d)] at h1
            conv_rhs at h1 =>
              rw [List.take_append_of_le_length (by rw [hplen p hp]),
                List.take_of_length_le (by rw [hplen p hp])]
            exact h1
      -- Guarded `CorePolyTimeFn` loop running `stepList` `n` times when `decodeCNF u = some (n, cs)`.
      let loopBody : Bool → Word → Word → Word := fun _ acc u =>
        let ok := fstWord acc
        let L := sndWord acc
        if ok.headD false then pairWord ok (stepList u L) else acc
      have hacc : CorePolyTimeFn (fun z : Word => fstWord (sndWord z)) := core_fst_of core_snd
      have hu_z : CorePolyTimeFn (fun z : Word => sndWord (sndWord z)) := core_snd_of core_snd
      have hstep_z : CorePolyTimeFn (fun z => stepList (sndWord (sndWord z)) (sndWord (fstWord (sndWord z)))) :=
        (core_comp hstepList_poly (core_pair hu_z (core_snd_of hacc))).of_eq fun _ => by
          simp only [fstWord_pairWord, sndWord_pairWord]
      have hbody_poly : CorePolyTimeFn (fun z =>
          loopBody ((fstWord z).headD false) (fstWord (sndWord z)) (sndWord (sndWord z))) :=
        (core_ite (core_headBit_of (core_fst_of hacc)) (core_pair (core_fst_of hacc) hstep_z) hacc).of_eq fun z => by
          dsimp only [loopBody]; cases fstWord (fstWord (sndWord z)) with
          | nil => rfl
          | cons b _ => cases b <;> rfl
      have hok_u : CorePolyTimeFn (fun u =>
          [isPairWord u && (fstWord u).all id &&
            (evalCNFWordTriple (sndWord u).length (sndWord u) []).1]) := by
        have hisp : CorePolyTimeFn (fun u => [isPairWord u]) :=
          (corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord
        have hall := core_comp core_allTrue core_fst
        have htri : CorePolyTimeFn (fun u =>
            let res := evalCNFWordTriple (sndWord u).length (sndWord u) []
            pairWord [res.1] (pairWord [res.2.1] (natToBin res.2.2))) :=
          (core_comp core_evalCNFWordTriple (core_pair core_snd (core_const []))).of_eq fun _ => by
            simp only [fstWord_pairWord, sndWord_pairWord]
        exact (core_iteBool hisp (core_iteBool hall
          (core_iteBool (core_fst_of htri) (core_const [true]) (core_const [false]))
          (core_const [false])) (core_const [false])).of_eq fun u => by
            cases isPairWord u <;> cases (fstWord u).all id <;>
              cases (evalCNFWordTriple (sndWord u).length (sndWord u) []).1 <;> simp
      have hok_iff : ∀ u, (isPairWord u && (fstWord u).all id &&
          (evalCNFWordTriple (sndWord u).length (sndWord u) []).1) = true ↔ (decodeCNF u).isSome = true := by
        intro u; simp only [Bool.and_eq_true]
        constructor
        · rintro ⟨⟨hisp, hall⟩, hok⟩
          obtain ⟨ht1, _⟩ := evalCNFWordTriple_spec (sndWord u).length (sndWord u) []
          have hs := ht1.symm.trans hok
          cases hcs : decodeCNFClausesAux (sndWord u).length (sndWord u) with
          | none => simp [hcs] at hs
          | some cs => rw [decodeCNF_of_parts' hisp hall hcs]; rfl
        · intro hs
          cases hdec : decodeCNF u with
          | none => simp [hdec] at hs
          | some φ =>
            rcases φ with ⟨n, cs⟩
            obtain ⟨hisp, hall, _, hcs⟩ := decodeCNF_unpair_spec' hdec
            obtain ⟨ht1, _⟩ := evalCNFWordTriple_spec (sndWord u).length (sndWord u) []
            exact ⟨⟨hisp, hall⟩, by simp [ht1, hcs]⟩
      -- Maintain exact step-count invariant inside `core_loopBits_bounded`!
      let loopState : Bool → Word → Word → Word := fun _ st u =>
        let rem := fstWord st
        if rem.isEmpty then st
        else pairWord rem.tail (loopBody true (sndWord st) u)
      have hrem_st := core_fst_of hacc; have hinner_st := core_snd_of hacc
      have hbody_st : CorePolyTimeFn (fun z => loopBody true (sndWord (fstWord (sndWord z))) (sndWord (sndWord z))) :=
        (core_comp hbody_poly (core_pair (core_const [true]) (core_pair hinner_st hu_z))).of_eq fun _ => by
          simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons]
      have hloopState_poly : CorePolyTimeFn (fun z =>
          loopState ((fstWord z).headD false) (fstWord (sndWord z)) (sndWord (sndWord z))) :=
        (core_ite (core_isNil_of hrem_st) hacc (core_pair (core_tailW_of hrem_st) hbody_st)).of_eq fun z => by
          dsimp only [loopState]; cases fstWord (fstWord (sndWord z)) <;> simp
      have hloop := core_loopBits_bounded core_fst
        (core_pair core_fst (core_pair hok_u (core_const (packTuple [[]])))) hloopState_poly
        (fun u st =>
          match decodeCNF u with
          | none => ∃ rem, st = pairWord rem (pairWord [false] (packTuple [[]])) ∧ rem.length ≤ u.length
          | some (n, cs) =>
            ∃ rem d L, st = pairWord rem (pairWord [true] (packTuple L)) ∧
              rem.length + d = n ∧ L.length ≤ 2 ^ k ∧ (∀ p ∈ L, p.length = d) ∧
              ((∃ a ∈ wordsOfLen n, evalCNF a cs = true) ↔
               (∃ p ∈ L, ∃ a ∈ wordsOfLen n, a.take d = p ∧ evalCNF a cs = true)))
        (20 * (2 ^ k + 2)) 1
        (fun u => by
          cases hdec : decodeCNF u with
          | none =>
            have hf : (isPairWord u && (fstWord u).all id &&
                (evalCNFWordTriple (sndWord u).length (sndWord u) []).1) = false :=
              Bool.eq_false_iff.mpr fun h => by have := (hok_iff u).mp h; simp [hdec] at this
            exact ⟨fstWord u, by simp [hf], fstWord_length_le u⟩
          | some φ =>
            rcases φ with ⟨n, cs⟩
            have ht : (isPairWord u && (fstWord u).all id &&
                (evalCNFWordTriple (sndWord u).length (sndWord u) []).1) = true :=
              (hok_iff u).mpr (by simp [hdec])
            obtain ⟨_, _, hfl, _⟩ := decodeCNF_unpair_spec' hdec
            refine ⟨fstWord u, 0, [[]], by simp [ht], by simp [hfl], by simp [Nat.one_le_two_pow],
              by simp, by simp⟩)
        (fun u _ st hinv => by
          cases hdec : decodeCNF u with
          | none =>
            simp only [hdec] at hinv
            rcases hinv with ⟨rem, rfl, hremL⟩
            refine ⟨by
              rw [pairWord_length, pairWord_length, List.length_singleton, pow_one]
              have hpk : (packTuple [[]]).length ≤ 4 := by simp [packTuple, pairWord_length]
              have h2k : 20 * (2 ^ k + 2) * (u.length + 1) =
                  20 * (2 ^ k * (u.length + 1)) + 40 * (u.length + 1) := by ring
              omega, ?_⟩
            cases rem with
            | nil => exact ⟨[], by simp [loopState], by omega⟩
            | cons _ rtl => exact ⟨rtl, by simp [loopState, loopBody], by simp at hremL; omega⟩
          | some φ =>
            rcases φ with ⟨n, cs⟩
            simp only [hdec] at hinv
            rcases hinv with ⟨rem, d, L, rfl, hlen, hLcard, hLplen, hLiff⟩
            have hn_le : n ≤ u.length := (decodeCNF_bounds hdec).1
            have hpk_le : (packTuple L).length ≤ 2 ^ k * (2 * u.length + 2) :=
              (packTuple_length_le L u.length (fun p hp => by have := hLplen p hp; omega)).trans
                (Nat.mul_le_mul_right _ hLcard)
            refine ⟨by
              rw [pairWord_length, pairWord_length, List.length_singleton, pow_one]
              have : 20 * (2 ^ k + 2) * (u.length + 1) = 20 * (2 ^ k * (u.length + 1)) + 40 * (u.length + 1) := by ring
              have : 2 ^ k * (2 * u.length + 2) = 2 * (2 ^ k * (u.length + 1)) := by ring
              omega, ?_⟩
            cases rem with
            | nil => exact ⟨[], d, L, by simp [loopState], hlen, hLcard, hLplen, hLiff⟩
            | cons _ rtl =>
              have hd_lt : d < n := by simp at hlen; omega
              obtain ⟨L', hL'_eq, hL'_plen, hL'_card, hL'_iff⟩ := hstep_full u L hdec hd_lt hLplen hLcard
              refine ⟨rtl, d + 1, L', ?_, by simp at hlen ⊢; omega, hL'_card, hL'_plen, hLiff.trans hL'_iff⟩
              simp [loopState, loopBody, hL'_eq])
      -- Final check: run `anySatPack (2 ^ k)` on the resulting packed list of length-`n` candidates!
      have hres_list : CorePolyTimeFn (fun u =>
          sndWord (sndWord ((fstWord u).foldl (fun a c => loopState c a u)
            (pairWord (fstWord u) (pairWord [isPairWord u && (fstWord u).all id &&
              (evalCNFWordTriple (sndWord u).length (sndWord u) []).1] (packTuple [[]])))))) :=
        core_snd_of (core_snd_of hloop)
      have hdec_core : CorePolyTimeFn (fun u =>
          [anySatPack (2 ^ k) u
            (sndWord (sndWord ((fstWord u).foldl (fun a c => loopState c a u)
              (pairWord (fstWord u) (pairWord [isPairWord u && (fstWord u).all id &&
                (evalCNFWordTriple (sndWord u).length (sndWord u) []).1] (packTuple [[]]))))))]) :=
        (core_comp (core_anySatPack (2 ^ k)) (core_pair core_id hres_list)).of_eq fun _ => by
          simp only [fstWord_pairWord, sndWord_pairWord]
      refine (inBM_P_iff_corePolyTimeFn_singleton cnfSatWord).mpr (hdec_core.of_eq fun u => ?_)
      congr 1
      cases hdec : decodeCNF u with
      | none =>
        have hf : (isPairWord u && (fstWord u).all id &&
            (evalCNFWordTriple (sndWord u).length (sndWord u) []).1) = false :=
          Bool.eq_false_iff.mpr fun h => by have := (hok_iff u).mp h; simp [hdec] at this
        have hconst : ∀ (xs rem : Word),
            sndWord (xs.foldl (fun a c => loopState c a u) (pairWord rem (pairWord [false] (packTuple [[]])))) =
              pairWord [false] (packTuple [[]]) := by
          intro xs; induction xs with
          | nil => intro _; simp
          | cons c xs ih =>
            intro rem; cases rem with
            | nil =>
              rw [List.foldl_cons, show loopState c (pairWord [] (pairWord [false] (packTuple [[]]))) u =
                pairWord [] (pairWord [false] (packTuple [[]])) by simp [loopState]]
              exact ih []
            | cons b rtl =>
              rw [List.foldl_cons, show loopState c (pairWord (b :: rtl) (pairWord [false] (packTuple [[]]))) u =
                pairWord rtl (pairWord [false] (packTuple [[]])) by simp [loopState, loopBody]]
              exact ih rtl
        rw [hf, hconst, sndWord_pairWord]
        have hbad : anySatPack (2 ^ k) u (packTuple [[]]) = false := by
          have hpos : 2 ^ k = (2 ^ k - 1) + 1 := by have := Nat.one_le_two_pow (n := k); omega
          rw [hpos]
          simp only [anySatPack, packTuple]
          have hne : (pairWord [] []).isEmpty = false := by
            cases h : pairWord [] [] with
            | nil => have := pairWord_length [] []; rw [h] at this; simp at this
            | cons _ _ => rfl
          simp only [hne, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
            List.take_nil]
          have hchk_f : (isPairWord u && (fstWord u).all id &&
              (evalCNFWordTriple (sndWord u).length (sndWord u) []).1 &&
              (evalCNFWordTriple (sndWord u).length (sndWord u) []).2.1) = false := by
            rw [hf]; rfl
          have hnil : anySatPack (2 ^ k - 1) u [] = false := by cases (2 ^ k - 1) <;> rfl
          simp [hchk_f, hnil]
        simp [cnfSatWord, hdec, hbad]
      | some φ =>
        rcases φ with ⟨n, cs⟩
        have ht : (isPairWord u && (fstWord u).all id &&
            (evalCNFWordTriple (sndWord u).length (sndWord u) []).1) = true :=
          (hok_iff u).mpr (by simp [hdec])
        obtain ⟨_, _, hfl, _⟩ := decodeCNF_unpair_spec' hdec
        have hrun : ∀ (xs rem : Word) (d : ℕ) (L : List Word),
            xs.length = rem.length → rem.length + d = n → L.length ≤ 2 ^ k → (∀ p ∈ L, p.length = d) →
            ∃ L', sndWord (xs.foldl (fun a c => loopState c a u) (pairWord rem (pairWord [true] (packTuple L)))) =
                pairWord [true] (packTuple L') ∧
              L'.length ≤ 2 ^ k ∧ (∀ p ∈ L', p.length = n) ∧
              ((∃ p ∈ L, ∃ a ∈ wordsOfLen n, a.take d = p ∧ evalCNF a cs = true) ↔
               (∃ p ∈ L', evalCNF p cs = true)) := by
          intro xs; induction xs with
          | nil =>
            intro rem d L hxr hrd hLc hLp
            have hr : rem = [] := List.eq_nil_of_length_eq_zero hxr.symm
            subst hr; have hd : d = n := by simp at hrd; exact hrd
            subst d
            refine ⟨L, by simp, hLc, hLp, ?_⟩
            constructor
            · rintro ⟨p, hp, a, ha, htk, hsat⟩
              have ha_len : a.length = n := mem_wordsOfLen.mp ha
              rw [List.take_of_length_le (by omega)] at htk; subst htk; exact ⟨a, hp, hsat⟩
            · rintro ⟨p, hp, hsat⟩
              have hp_len : p.length = n := hLp p hp
              exact ⟨p, hp, p, mem_wordsOfLen.mpr hp_len, List.take_of_length_le (by omega), hsat⟩
          | cons c xs ih =>
            intro rem d L hxr hrd hLc hLp
            cases rem with
            | nil => simp at hxr
            | cons b rtl =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hxr
              have hd_lt : d < n := by simp at hrd; omega
              obtain ⟨L1, hL1_eq, hL1_p, hL1_c, hL1_iff⟩ := hstep_full u L hdec hd_lt hLp hLc
              obtain ⟨L', hL'_eq, hL'_c, hL'_p, hL'_iff⟩ := ih rtl (d + 1) L1 hxr (by simp at hrd; omega) hL1_c hL1_p
              refine ⟨L', ?_, hL'_c, hL'_p, hL1_iff.trans hL'_iff⟩
              rw [List.foldl_cons, show loopState c (pairWord (b :: rtl) (pairWord [true] (packTuple L))) u =
                pairWord rtl (pairWord [true] (packTuple L1)) by simp [loopState, loopBody, hL1_eq]]
              exact hL'_eq
        obtain ⟨L', hL'_eq, hL'_c, hL'_p, hL'_iff⟩ :=
          hrun (fstWord u) (fstWord u) 0 [[]] rfl (by simp [hfl]) (by simp [Nat.one_le_two_pow]) (by simp)
        rw [ht, hL'_eq, sndWord_pairWord]
        apply Bool.eq_iff_iff.mpr
        rw [anySatPack_spec (2 ^ k) u L' hdec hL'_c hL'_p, ← hL'_iff]
        simp [cnfSatWord, hdec]
  exact ⟨hSAT_P, satWord_inP_of_cnfSatWord_inP hSAT_P, inBM_P_of_cnfSatWord_inP hSAT_P⟩

/-! ## Section 3: Flagship Theorems 3B & 3C (`OptP[O(log n)] = OptP → P = NP` and `FP = OptP ↔ P = NP`) -/

/-- **Flagship Theorem 3B (`krentel88_optPLog_eq_optP_implies_P_eq_NP`):**
if `maxWeightSatWord ∈ FP^{NP[O(log n)]}` (in particular if `OptP ⊆ OptP[O(log n)]` or
`FP^{NP} ⊆ FP^{NP[O(log n)]}`), then enumerating all polynomially many (`2^{c log₂(|u|+2)+d}`)
oracle traces decides `CNFSAT` in deterministic polynomial time, implying `P = NP`. -/
theorem krentel88_optPLog_eq_optP_implies_P_eq_NP
    (hlog : InFPNPLog maxWeightSatWord) :
    SecondOrderBoundedArith.InBM_P cnfSatWord ∧
    SATCertificate.InP SATCertificate.satWord ∧
    ∀ L : Word → Bool, UniversalMachineNKt.InBM_NP L → SecondOrderBoundedArith.InBM_P L := by
  obtain ⟨c, d, M, hMq, hMeq⟩ := hlog
  -- Number of oracle traces `2^{q(|u|)} ≤ 2^{c log₂(|u|+2) + d} ≤ 2^d * (|u| + 2)^c ≤ 2^{c+d} * (|u| + 1)^c`.
  let Ctot := 2 ^ (c + d)
  have hpow_le : ∀ u : Word, 2 ^ (M.qBound u.length) ≤ Ctot * (u.length + 1) ^ c := fun u => by
    have hq := hMq u.length
    have h1 : 2 ^ (M.qBound u.length) ≤ 2 ^ (c * Nat.log 2 (u.length + 2) + d) :=
      Nat.pow_le_pow_right (by decide) hq
    have h2 : 2 ^ Nat.log 2 (u.length + 2) ≤ u.length + 2 := Nat.pow_log_le_self 2 (by omega)
    have h3 : u.length + 2 ≤ 2 * (u.length + 1) := by omega
    have h4 : (2 ^ Nat.log 2 (u.length + 2)) ^ c ≤ (2 * (u.length + 1)) ^ c :=
      Nat.pow_le_pow_left (h2.trans h3) c
    calc 2 ^ M.qBound u.length
        ≤ 2 ^ (c * Nat.log 2 (u.length + 2) + d) := h1
      _ = (2 ^ Nat.log 2 (u.length + 2)) ^ c * 2 ^ d := by rw [pow_add, Nat.mul_comm c, Nat.pow_mul]
      _ ≤ (2 * (u.length + 1)) ^ c * 2 ^ d := Nat.mul_le_mul_right _ h4
      _ = Ctot * (u.length + 1) ^ c := by rw [Nat.mul_pow]; dsimp only [Ctot]; rw [pow_add]; ring
  -- Convert a binary number `v` (as `natToBin v`) to fixed-width `n`-bit MSB word:
  -- `((natToBin v ++ 0^n).take n).reverse = natToBitsMSB n v`.
  have htoMSB : CorePolyTimeFn (fun p =>
      natToBitsMSB (fstWord p).length (binToNat (sndWord p))) := by
    have hpad := core_comp core_reverse_word
      (core_take_by_len (core_append core_snd (core_replicate_by_len false core_fst)) core_fst)
    refine hpad.of_eq fun p => ?_
    set k := (fstWord p).length; set y := sndWord p
    set w := ((y ++ List.replicate k false).take k).reverse
    have hw_len : w.length = k := by simp [w]
    have hw_val : bitsToNatMSB w = binToNat y % 2 ^ k := by
      rw [← binToNat_reverse]; simp only [w, List.reverse_reverse]
      have hbin_take : ∀ (m : ℕ) (xs : Word),
          binToNat ((xs ++ List.replicate m false).take m) = binToNat xs % 2 ^ m := by
        intro m; induction m with
        | zero => intro _; simp [binToNat, Nat.mod_one]
        | succ m ihm =>
          intro xs; cases xs with
          | nil =>
            have hz : ∀ t, binToNat (List.replicate t false) = 0 := fun t => by
              induction t with | zero => rfl | succ t iht => simp [List.replicate_succ, binToNat, iht]
            rw [List.nil_append, List.take_replicate, Nat.min_self, hz (m + 1)]; simp [binToNat]
          | cons b bs =>
            simp only [List.cons_append, List.take_succ_cons, binToNat, pow_succ']
            have hrep : (bs ++ List.replicate (m + 1) false).take m = (bs ++ List.replicate m false).take m := by
              rw [List.take_append, List.take_append, List.take_replicate, List.take_replicate]; congr 2; omega
            rw [hrep, ihm bs]
            have hdiv : ((if b then 1 else 0) + 2 * binToNat bs) / 2 = binToNat bs := by cases b <;> (simp; try omega)
            have hrem : ((if b then 1 else 0) + 2 * binToNat bs) % 2 = if b then 1 else 0 := by cases b <;> simp
            exact (by rw [Nat.mod_mul, hdiv, hrem] : ((if b then 1 else 0) + 2 * binToNat bs) % (2 * 2 ^ m) = _).symm
      exact hbin_take k y
    have hmsb_eq := natToBitsMSB_bitsToNatMSB w; rw [hw_len, hw_val] at hmsb_eq
    exact hmsb_eq.symm.trans (bitsToNatMSB_inj_of_length_eq (by simp)
      (by rw [bitsToNatMSB_natToBitsMSB_mod, bitsToNatMSB_natToBitsMSB_mod, Nat.mod_mod]))
  -- Check if trace number `cnt` (represented by `cntBin = natToBin cnt`) yields a satisfying assignment of `u`.
  let checkTrace : Word → Word → Bool := fun u cntBin =>
    let qn := M.qBound u.length
    let h := natToBitsMSB qn (binToNat cntBin)
    let v := M.finish u h
    let a := natToBitsMSB (fstWord u).length v
    let res := evalCNFWordTriple (sndWord u).length (sndWord u) a
    isPairWord u && (fstWord u).all id && res.1 && res.2.1
  have hcheckTrace_poly : CorePolyTimeFn (fun p => [checkTrace (fstWord p) (sndWord p)]) := by
    have hh : CorePolyTimeFn (fun p => natToBitsMSB (M.qBound (fstWord p).length) (binToNat (sndWord p))) :=
      (core_comp htoMSB (core_pair (core_comp M.qBound_poly core_fst) core_snd)).of_eq fun _ => by
        simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]
    have hv : CorePolyTimeFn (fun p =>
        natToBin (M.finish (fstWord p)
          (natToBitsMSB (M.qBound (fstWord p).length) (binToNat (sndWord p))))) :=
      (core_comp M.finish_poly (core_pair core_fst hh)).of_eq fun _ => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have ha : CorePolyTimeFn (fun p => natToBitsMSB (fstWord (fstWord p)).length
        (M.finish (fstWord p) (natToBitsMSB (M.qBound (fstWord p).length) (binToNat (sndWord p))))) :=
      (core_comp htoMSB (core_pair (core_fst_of core_fst) hv)).of_eq fun _ => by
        simp only [fstWord_pairWord, sndWord_pairWord, binToNat_natToBin]
    exact (core_comp core_checkCNFSatAssign (core_pair core_fst ha)).of_eq fun p => by
      dsimp only [checkTrace]
      simp only [fstWord_pairWord, sndWord_pairWord]
      rw [List.take_of_length_le (by simp)]
  -- Also check all-`false` assignment `0^n` (covers `maxWeightSatCNF = 0` when `0^n` is the unique model).
  have hcheckZero_poly : CorePolyTimeFn (fun u =>
      let a := List.replicate (fstWord u).length false
      let res := evalCNFWordTriple (sndWord u).length (sndWord u) a
      [isPairWord u && (fstWord u).all id && res.1 && res.2.1]) :=
    (core_comp core_checkCNFSatAssign (core_pair core_id (core_replicate_by_len false core_fst))).of_eq fun u => by
      simp only [fstWord_pairWord, sndWord_pairWord, List.take_replicate, Nat.min_self]
  -- Enumerate `cnt = 0 .. Ctot * (|u| + 1)^c - 1` via unary fuel `rem` + binary counter `cntBin`!
  let step : Bool → Word → Word → Word := fun _ st u =>
    let rem := fstWord st
    if rem.isEmpty then st
    else
      let oc := sndWord st
      let ok := fstWord oc; let cntBin := sndWord oc
      pairWord rem.tail (pairWord [ok.headD false || checkTrace u cntBin] (incBin cntBin))
  have hst : CorePolyTimeFn (fun z : Word => fstWord (sndWord z)) := core_fst_of core_snd
  have hu_z : CorePolyTimeFn (fun z : Word => sndWord (sndWord z)) := core_snd_of core_snd
  have hrem_z := core_fst_of hst; have hoc_z := core_snd_of hst
  have hok_z := core_fst_of hoc_z; have hcnt_z := core_snd_of hoc_z
  have hchk_z : CorePolyTimeFn (fun z =>
      [checkTrace (sndWord (sndWord z)) (sndWord (sndWord (fstWord (sndWord z))))]) :=
    (core_comp hcheckTrace_poly (core_pair hu_z hcnt_z)).of_eq fun _ => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hstep_poly : CorePolyTimeFn (fun z =>
      step ((fstWord z).headD false) (fstWord (sndWord z)) (sndWord (sndWord z))) :=
    (core_ite (core_isNil_of hrem_z) hst
      (core_pair (core_tailW_of hrem_z)
        (core_pair (core_ite (core_headBit_of hok_z) (core_const [true]) hchk_z)
          (core_comp core_incBin hcnt_z)))).of_eq fun z => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord z)) with
      | nil => simp
      | cons _ _ =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        cases fstWord (sndWord (fstWord (sndWord z))) with
        | nil => simp
        | cons b _ => cases b <;> simp
  have hfuel : CorePolyTimeFn (fun u => List.replicate (Ctot * (u.length + 1) ^ c) true) :=
    core_unary_poly Ctot c
  have hloop := core_loopBits_bounded hfuel
    (core_pair hfuel (core_pair hcheckZero_poly (core_const []))) hstep_poly
    (fun u st => ∃ rem ok t, st = pairWord rem (pairWord [ok] (natToBin t)) ∧
      rem.length + t = Ctot * (u.length + 1) ^ c)
    (4 * Ctot + 12) c
    (fun u => ⟨List.replicate (Ctot * (u.length + 1) ^ c) true,
      (let a := List.replicate (fstWord u).length false
       let res := evalCNFWordTriple (sndWord u).length (sndWord u) a
       isPairWord u && (fstWord u).all id && res.1 && res.2.1),
      0, by simp, by simp⟩)
    (fun u _ st ⟨rem, ok, t, hst_eq, hlen⟩ => by
      subst hst_eq
      have hbl : (natToBin t).length ≤ t := natToBin_length_le (Nat.lt_two_pow_self)
      have h1 : 1 ≤ (u.length + 1) ^ c := Nat.one_le_pow _ _ (Nat.succ_pos _)
      refine ⟨by
        rw [pairWord_length, pairWord_length, List.length_singleton]
        have : (4 * Ctot + 12) * (u.length + 1) ^ c =
            4 * (Ctot * (u.length + 1) ^ c) + 12 * (u.length + 1) ^ c := by ring
        omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], ok, t, by simp [step], hlen⟩
      | cons _ rtl =>
        refine ⟨rtl, ok || checkTrace u (natToBin t), t + 1, ?_, by simp at hlen ⊢; omega⟩
        simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons, incBin_natToBin])
  have hfold : ∀ (xs rem : Word) (ok : Bool) (t : ℕ) (u : Word), xs.length = rem.length →
      fstWord (sndWord (xs.foldl (fun a c => step c a u)
        (pairWord rem (pairWord [ok] (natToBin t))))) =
      [ok || (List.range rem.length).any (fun j => checkTrace u (natToBin (t + j)))] := by
    intro xs; induction xs with
    | nil =>
      intro rem ok t u hl; cases rem with | nil => simp | cons _ _ => simp at hl
    | cons c xs ih =>
      intro rem ok t u hl; cases rem with
      | nil => simp at hl
      | cons b rtl =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        have hst : step c (pairWord (b :: rtl) (pairWord [ok] (natToBin t))) u =
            pairWord rtl (pairWord [ok || checkTrace u (natToBin t)] (natToBin (t + 1))) := by
          simp [step, incBin_natToBin]
        rw [List.foldl_cons, hst, ih rtl (ok || checkTrace u (natToBin t)) (t + 1) u hl]
        congr 1
        rw [List.length_cons, List.range_succ_eq_map, List.any_cons, List.any_map]
        simp only [Nat.add_zero, Bool.or_assoc, Function.comp_def]
        congr 2; congr 1; funext j; simp only [show t + 1 + j = t + j.succ by omega]
  have hSAT_P : SecondOrderBoundedArith.InBM_P cnfSatWord := by
    refine (inBM_P_iff_corePolyTimeFn_singleton cnfSatWord).mpr
      ((core_fst_of (core_snd_of hloop)).of_eq fun u => ?_)
    let ok0 :=
      let a := List.replicate (fstWord u).length false
      let res := evalCNFWordTriple (sndWord u).length (sndWord u) a
      isPairWord u && (fstWord u).all id && res.1 && res.2.1
    have hf := hfold (List.replicate (Ctot * (u.length + 1) ^ c) true)
      (List.replicate (Ctot * (u.length + 1) ^ c) true) ok0 0 u rfl
    simp only [natToBin_zero] at hf
    change fstWord (sndWord ((List.replicate (Ctot * (u.length + 1) ^ c) true).foldl
      (fun a c => step c a u) (pairWord (List.replicate (Ctot * (u.length + 1) ^ c) true)
        (pairWord [ok0] [])))) = _
    rw [hf]; congr 1; apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, List.length_replicate, Nat.zero_add]
    constructor
    · rintro (h0 | ⟨j, _, hj⟩)
      · have hlen0 : (List.replicate (fstWord u).length false).length = (fstWord u).length := by simp
        dsimp only [ok0] at h0
        simp only [Bool.and_eq_true] at h0
        obtain ⟨⟨⟨hisp, hall⟩, hok⟩, hsat⟩ := h0
        obtain ⟨ht1, ht2⟩ := evalCNFWordTriple_spec (sndWord u).length (sndWord u)
          (List.replicate (fstWord u).length false)
        have hs := ht1.symm.trans hok
        cases hcs : decodeCNFClausesAux (sndWord u).length (sndWord u) with
        | none => simp [hcs] at hs
        | some cs =>
          rw [cnfSatWord, decodeCNF_of_parts' hisp hall hcs, decide_eq_true_eq]
          exact ⟨List.replicate (fstWord u).length false, mem_wordsOfLen.mpr hlen0, (ht2 cs hcs).1.symm.trans hsat⟩
      · dsimp only [checkTrace] at hj
        simp only [Bool.and_eq_true] at hj
        obtain ⟨⟨⟨hisp, hall⟩, hok⟩, hsat⟩ := hj
        set a := natToBitsMSB (fstWord u).length
          (M.finish u (natToBitsMSB (M.qBound u.length) (binToNat (natToBin j))))
        obtain ⟨ht1, ht2⟩ := evalCNFWordTriple_spec (sndWord u).length (sndWord u) a
        have hs := ht1.symm.trans hok
        cases hcs : decodeCNFClausesAux (sndWord u).length (sndWord u) with
        | none => simp [hcs] at hs
        | some cs =>
          rw [cnfSatWord, decodeCNF_of_parts' hisp hall hcs, decide_eq_true_eq]
          exact ⟨a, mem_wordsOfLen.mpr (natToBitsMSB_length _ _), (ht2 cs hcs).1.symm.trans hsat⟩
    · intro hsat
      unfold cnfSatWord at hsat
      cases hdec : decodeCNF u with
      | none => simp [hdec] at hsat
      | some φ =>
        rcases φ with ⟨n, cs⟩
        simp only [hdec, decide_eq_true_eq] at hsat
        have hne : ((wordsOfLen n).filter (fun a => evalCNF a cs = true)).Nonempty := by
          obtain ⟨a, ha, hs⟩ := hsat; exact ⟨a, Finset.mem_filter.mpr ⟨ha, hs⟩⟩
        obtain ⟨aStar, haStar, hsup⟩ := Finset.exists_mem_eq_sup _ hne bitsToNatMSB
        obtain ⟨haStar_mem, haStar_sat⟩ := Finset.mem_filter.mp haStar
        have haStar_len : aStar.length = n := mem_wordsOfLen.mp haStar_mem
        obtain ⟨hisp, hall, hfl, hcs⟩ := decodeCNF_unpair_spec' hdec
        have hmax_eq : M.eval u = bitsToNatMSB aStar := by
          rw [← hMeq u, maxWeightSatWord, hdec]; dsimp only [maxWeightSatCNF]; exact hsup
        set tr := M.runTrace u
        have htr_len : tr.length = M.qBound u.length := M.runTrace_length u
        have htr_lt : bitsToNatMSB tr < 2 ^ M.qBound u.length := by
          rw [← htr_len]; exact bitsToNatMSB_lt_two_pow tr
        have htr_bound : bitsToNatMSB tr < Ctot * (u.length + 1) ^ c := lt_of_lt_of_le htr_lt (hpow_le u)
        right
        refine ⟨bitsToNatMSB tr, htr_bound, ?_⟩
        dsimp only [checkTrace]
        have htr_rec : natToBitsMSB (M.qBound u.length) (binToNat (natToBin (bitsToNatMSB tr))) = tr := by
          rw [binToNat_natToBin, ← htr_len]; exact natToBitsMSB_bitsToNatMSB tr
        have ha_rec : natToBitsMSB (fstWord u).length (M.finish u tr) = aStar := by
          change natToBitsMSB (fstWord u).length (M.eval u) = aStar
          rw [hmax_eq, hfl, ← haStar_len]; exact natToBitsMSB_bitsToNatMSB aStar
        rw [htr_rec, ha_rec]
        obtain ⟨ht1, ht2⟩ := evalCNFWordTriple_spec (sndWord u).length (sndWord u) aStar
        simp [hisp, hall, ht1, hcs, (ht2 cs hcs).1, haStar_sat]
  exact ⟨hSAT_P, satWord_inP_of_cnfSatWord_inP hSAT_P, inBM_P_of_cnfSatWord_inP hSAT_P⟩

/-- Corollary: `OptP ⊆ OptP[O(log n)]` implies `P = NP`. -/
theorem krentel88_optP_subset_optPLog_implies_P_eq_NP
    (hcoll : ∀ f : Word → ℕ, OptP f → OptPLog f) :
    ∀ L : Word → Bool, UniversalMachineNKt.InBM_NP L → SecondOrderBoundedArith.InBM_P L :=
  (krentel88_optPLog_eq_optP_implies_P_eq_NP (optPLog_subset_fpNPLog (hcoll _ maxWeightSat_in_optP))).2.2

/-- Corollary: `FP^{NP} ⊆ FP^{NP[O(log n)]}` implies `P = NP`. -/
theorem krentel88_fpNP_subset_fpNPLog_implies_P_eq_NP
    (hcoll : ∀ f : Word → ℕ, InFPNP f → InFPNPLog f) :
    ∀ L : Word → Bool, UniversalMachineNKt.InBM_NP L → SecondOrderBoundedArith.InBM_P L :=
  (krentel88_optPLog_eq_optP_implies_P_eq_NP (hcoll _ (optP_subset_fpNP maxWeightSat_in_optP))).2.2

/-- **Flagship Theorem 3C (`krentel88_fp_eq_optP_iff_P_eq_NP`):**
exact bidirectional characterization `FP = OptP ↔ P = NP` in the physical `BinaryMachine` model. -/
theorem krentel88_fp_eq_optP_iff_P_eq_NP :
    (∀ f : Word → ℕ, OptP f → InFP f) ↔
    (∀ L : Word → Bool, UniversalMachineNKt.InBM_NP L → SecondOrderBoundedArith.InBM_P L) := by
  constructor
  · intro hfp
    have hlog : InFPNPLog maxWeightSatWord :=
      ⟨0, 0, inFPNPBound_mono (fun _ => Nat.zero_le _) ((inFP_iff_inFPNPZero _).mp (hfp _ maxWeightSat_in_optP))⟩
    exact (krentel88_optPLog_eq_optP_implies_P_eq_NP hlog).2.2
  · intro hp_eq_np f hf
    obtain ⟨c, d, M, hz_le, hMeq⟩ := hf
    let M' : OptPMachine := {
      wCoeff := M.wCoeff, wDeg := M.wDeg, zBound := fun n => c * (n + 1) ^ d
      valid := M.valid, val := M.val, valid_poly := M.valid_poly, val_poly := M.val_poly
      nonempty := M.nonempty
      val_lt := fun x w hl hv => lt_of_lt_of_le (M.val_lt x w hl hv) (Nat.pow_le_pow_right (by decide) (hz_le x.length))
    }
    have hO_P : SecondOrderBoundedArith.InBM_P (optPThreshOracle M') :=
      hp_eq_np _ (optPThreshOracle_in_NP M')
    have hO_core : CorePolyTimeFn (fun u => [optPThreshOracle M' u]) :=
      (inBM_P_iff_corePolyTimeFn_singleton _).mp hO_P
    have hz_poly : CorePolyTimeFn (fun x => List.replicate (M'.zBound x.length) true) :=
      core_unary_poly c d
    have hshift : CorePolyTimeFn (fun p =>
        List.replicate (M'.zBound (fstWord p).length - (sndWord p).length - 1) false) :=
      (core_replicate_by_len false
        (core_drop_by_len (core_comp hz_poly core_fst) (core_consBit_of core_snd true))).of_eq
        fun _ => by simp only [List.length_drop, List.length_replicate, List.length_cons]; rfl
    have hmid_poly : CorePolyTimeFn (fun p =>
        natToBin (binarySearchMid (M'.zBound (fstWord p).length) (sndWord p))) :=
      (core_append hshift (core_consBit_of
        (core_comp core_reverse_word (core_comp core_stripLeadingFalse core_snd)) true)).of_eq fun p =>
        (natToBin_binarySearchMid (M'.zBound (fstWord p).length) (sndWord p)).symm
    let step : Bool → Word → Word → Word := fun _ st x =>
      let rem := fstWord st
      if rem.isEmpty then st
      else
        let h := sndWord st
        pairWord rem.tail
          (h ++ [optPThreshOracle M' (pairWord x (natToBin (binarySearchMid (M'.zBound x.length) h)))])
    have hst : CorePolyTimeFn (fun z : Word => fstWord (sndWord z)) := core_fst_of core_snd
    have hx_z : CorePolyTimeFn (fun z : Word => sndWord (sndWord z)) := core_snd_of core_snd
    have hrem_z := core_fst_of hst; have hh_z := core_snd_of hst
    have hbit_z : CorePolyTimeFn (fun z =>
        [optPThreshOracle M' (pairWord (sndWord (sndWord z))
          (natToBin (binarySearchMid (M'.zBound (sndWord (sndWord z)).length)
            (sndWord (fstWord (sndWord z))))))]) :=
      (core_comp hO_core (core_pair hx_z
        ((core_comp hmid_poly (core_pair hx_z hh_z)).of_eq fun _ => by
          simp only [fstWord_pairWord, sndWord_pairWord]))).of_eq fun _ => rfl
    have hstep_poly : CorePolyTimeFn (fun z =>
        step ((fstWord z).headD false) (fstWord (sndWord z)) (sndWord (sndWord z))) :=
      (core_ite (core_isNil_of hrem_z) hst
        (core_pair (core_tailW_of hrem_z) (core_append hh_z hbit_z))).of_eq fun z => by
        dsimp only [step]; cases fstWord (fstWord (sndWord z)) <;> simp
    have hloop := core_loopBits_bounded hz_poly (core_pair hz_poly (core_const [])) hstep_poly
      (fun x st => ∃ rem t,
        st = pairWord rem (binarySearchTrace (fun k => decide (k ≤ M'.optMax x)) (M'.zBound x.length) t) ∧
        rem.length + t = M'.zBound x.length)
      (4 * c + 6) d
      (fun x => ⟨List.replicate (M'.zBound x.length) true, 0, rfl, by simp⟩)
      (fun x _ st ⟨rem, t, hst_eq, hlen⟩ => by
        subst hst_eq
        have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have htrL : (binarySearchTrace (fun k => decide (k ≤ M'.optMax x)) (M'.zBound x.length) t).length = t :=
          binarySearchTrace_length _ _ _
        refine ⟨by
          rw [pairWord_length, htrL]
          have : (4 * c + 6) * (x.length + 1) ^ d = 4 * (c * (x.length + 1) ^ d) + 6 * (x.length + 1) ^ d := by ring
          dsimp only [M'] at hlen; omega, ?_⟩
        cases rem with
        | nil => exact ⟨[], t, by simp [step], hlen⟩
        | cons _ rtl =>
          refine ⟨rtl, t + 1, ?_, by simp at hlen ⊢; omega⟩
          simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, binarySearchTrace]
          congr 2; congr 1
          simp [optPThreshOracle, isPairWord_pairWord])
    have hfold : ∀ (xs rem : Word) (t : ℕ) (x : Word), xs.length = rem.length →
        sndWord (xs.foldl (fun a c => step c a x)
          (pairWord rem (binarySearchTrace (fun k => decide (k ≤ M'.optMax x)) (M'.zBound x.length) t))) =
        binarySearchTrace (fun k => decide (k ≤ M'.optMax x)) (M'.zBound x.length) (t + rem.length) := by
      intro xs; induction xs with
      | nil => intro rem t x hl; cases rem with | nil => simp | cons _ _ => simp at hl
      | cons c xs ih =>
        intro rem t x hl; cases rem with
        | nil => simp at hl
        | cons b rtl =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
          have hst : step c (pairWord (b :: rtl)
              (binarySearchTrace (fun k => decide (k ≤ M'.optMax x)) (M'.zBound x.length) t)) x =
              pairWord rtl (binarySearchTrace (fun k => decide (k ≤ M'.optMax x)) (M'.zBound x.length) (t + 1)) := by
            simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, binarySearchTrace]
            congr 2; congr 1; simp [optPThreshOracle, isPairWord_pairWord]
          rw [List.foldl_cons, hst, ih rtl (t + 1) x hl, List.length_cons,
            show t + 1 + rtl.length = t + (rtl.length + 1) by omega]
    refine (core_comp core_natToBin_bitsToNatMSB (core_snd_of hloop)).of_eq fun x => ?_
    have hf := hfold (List.replicate (M'.zBound x.length) true) (List.replicate (M'.zBound x.length) true) 0 x rfl
    simp only [binarySearchTrace, Nat.zero_add, List.length_replicate] at hf
    rw [hf]
    change natToBin (binarySearchRun (fun k => decide (k ≤ M'.optMax x)) (M'.zBound x.length)) = natToBin (f x)
    rw [optP_binarySearch_exact (M'.optMax_lt x), hMeq x]; rfl

/-! ## Section 4: Flagship Theorem 4 — Unconditional Sharpness & Kernel-Checked `rfl`/`decide` Witnesses -/

/-- **Flagship Theorem 4A (Unconditional `2^k < 2^{k+1}` Leaf-Cardinality Sharpness):**
no `AdaptiveQueryTree Q` of depth `≤ k` can have `Finset.range (2 ^ k + 1) ⊆ T.leafValues`
(and in particular cannot produce all `2 ^ (k + 1)` distinct `(k + 1)`-bit Boolean tuples). -/
theorem adaptiveTree_cannot_cover_range_two_pow_succ {Q : Type*} (T : AdaptiveQueryTree Q)
    (k : ℕ) (hk : T.depth ≤ k) :
    ¬ (Finset.range (2 ^ k + 1) ⊆ T.leafValues) := by
  intro hsub
  have h1 := Finset.card_le_card hsub
  have h2 := T.card_leafValues_le_two_pow hk
  rw [Finset.card_range] at h1
  omega

/-- Corollary: no `k`-query `AdaptiveQueryTree` can cover `{0, ..., 2^(k+1) - 1}` (all `(k + 1)`-bit
tuples of independent Boolean queries). -/
theorem adaptiveTree_cannot_compute_k_plus_one_independent_bits {Q : Type*}
    (T : AdaptiveQueryTree Q) (k : ℕ) (hk : T.depth ≤ k) :
    ¬ (Finset.range (2 ^ (k + 1)) ⊆ T.leafValues) := by
  intro hsub
  have h1 := Finset.card_le_card hsub
  have h2 := T.card_leafValues_le_two_pow hk
  rw [Finset.card_range, pow_succ'] at h1
  have hpos := Nat.two_pow_pos k
  omega

/-- Concrete `decide`-verified `k = 2` vs `k = 3` leaf-bound separation (`2^2 = 4 < 8 = 2^3`),
exhibiting an explicit depth-2 adaptive query tree whose leaf set has cardinality `4 < 8`. -/
def witnessDepth2Tree : AdaptiveQueryTree ℕ :=
  .query 0
    (.query 1 (.leaf 0) (.leaf 1))
    (.query 2 (.leaf 2) (.leaf 3))

/-- Kernel-checked (`rfl`/`decide`) depth-2 leaf-bound separation witness:
`witnessDepth2Tree` has depth `2`, exactly `4 = 2^2` leaf values `{0, 1, 2, 3}`, and strictly
fewer than `2^3 = 8` distinct outputs (`4 < 8`). -/
theorem witness_k2_vs_k3_leaf_separation :
    witnessDepth2Tree.depth = 2 ∧
    witnessDepth2Tree.leafValues.card = 4 ∧
    witnessDepth2Tree.leafValues.card < 2 ^ 3 ∧
    (4 : ℕ) ∉ witnessDepth2Tree.leafValues := by
  decide

/-- Concrete 4-variable CNF witness for exact 4-query binary-search recovery of `MAX-WEIGHT-SAT`:
`(x₀ ∨ x₁) ∧ (¬x₀ ∨ ¬x₂) ∧ (x₁ ∨ ¬x₃) ∧ (¬x₂ ∨ ¬x₃)` (maximum satisfying assignment `1101₂ = 13`). -/
def witnessCNF4 : List CNFClause :=
  [[(0, true), (1, true)],
   [(0, false), (2, false)],
   [(1, true), (3, false)],
   [(2, false), (3, false)]]

/-- **Kernel-Checked Witness 1 (`rfl`/`decide`):**
exact 4-query binary-search recovery of `maxWeightSatCNF 4 witnessCNF4 = 13`, with exact MSB-first
oracle trace `[true, true, false, true]` and `evalCNF [true, true, false, true] witnessCNF4 = true`. -/
theorem witness_binarySearch_maxWeightSat4 :
    maxWeightSatCNF 4 witnessCNF4 = 13 ∧
    evalCNF [true, true, false, true] witnessCNF4 = true ∧
    binarySearchTrace (fun k => decide (k ≤ maxWeightSatCNF 4 witnessCNF4)) 4 4 =
      [true, true, false, true] ∧
    binarySearchRun (fun k => decide (k ≤ maxWeightSatCNF 4 witnessCNF4)) 4 = 13 := by
  decide

/-- Concrete 3-query adaptive oracle tree for Krentel's lexicographic answer-vector maximization
witness (adaptive queries depend on earlier oracle answers). -/
def witnessTree3 : AdaptiveQueryTree ℕ :=
  .query 10
    (.query 20 (.query 30 (.leaf 10) (.leaf 11)) (.query 31 (.leaf 12) (.leaf 13)))
    (.query 21 (.query 32 (.leaf 41) (.leaf 42)) (.query 33 (.leaf 43) (.leaf 44)))

/-- Concrete oracle for `witnessTree3`: accepts queries `10`, `32`, and `33`, rejecting `21`. -/
def witnessOracle3 (q : ℕ) : Bool :=
  q == 10 || q == 32 || q == 33

/-- Check whether a 3-bit answer vector `[b0, b1, b2]` has all its `1`-bits certified by
`witnessOracle3` along the adaptive queries of `witnessTree3`. -/
def isCertifiedTrace3 : AdaptiveQueryTree ℕ → (ℕ → Bool) → Word → Bool
  | .leaf _, _, _ => true
  | .query _ _ _, _, [] => true
  | .query q lo hi, O, b :: bs =>
    (!b || O q) && isCertifiedTrace3 (if b then hi else lo) O bs

/-- **Kernel-Checked Witness 2 (`rfl`/`decide`):**
for `witnessTree3` under `witnessOracle3`, the true adaptive trace is `[true, false, true]`
(integer value `5`, tree output `42`), and among all `8` 3-bit answer vectors `ans ∈ wordsOfLen 3`,
the maximum integer value of a certified trace is uniquely attained at `[true, false, true]`. -/
theorem witness_lexMax_adaptiveTrace3 :
    witnessTree3.trace witnessOracle3 = [true, false, true] ∧
    witnessTree3.eval witnessOracle3 = 42 ∧
    bitsToNatMSB (witnessTree3.trace witnessOracle3) = 5 ∧
    isCertifiedTrace3 witnessTree3 witnessOracle3 [true, false, true] = true ∧
    ((wordsOfLen 3).filter (fun ans => isCertifiedTrace3 witnessTree3 witnessOracle3 ans = true)).sup
      bitsToNatMSB = 5 ∧
    witnessTree3.evalAlong (natToBitsMSB 3 5) = 42 := by
  decide

/-- Concrete 3-variable unsatisfiable 4-clause CNF witness separating `MAX-WEIGHT-SAT` (`= 0`) from
`MAX-CLAUSE-SAT` (`= 3`): `x₀ ∧ x₁ ∧ (¬x₀ ∨ ¬x₁) ∧ x₂`. -/
def witnessUnsatCNF3 : List CNFClause :=
  [[(0, true)], [(1, true)], [(0, false), (1, false)], [(2, true)]]

/-- **Kernel-Checked Witness 3 (`rfl`/`decide`):**
`witnessUnsatCNF3` is unsatisfiable (`maxWeightSatCNF 3 witnessUnsatCNF3 = 0`), while `3` of its
`4` clauses are simultaneously satisfied by `[true, false, true]` (`maxClauseSatCNF 3 witnessUnsatCNF3 = 3`). -/
theorem witness_maxClauseSat_vs_maxWeightSat3 :
    maxWeightSatCNF 3 witnessUnsatCNF3 = 0 ∧
    maxClauseSatCNF 3 witnessUnsatCNF3 = 3 ∧
    satClauseCount [true, false, true] witnessUnsatCNF3 = 3 ∧
    evalCNF [true, false, true] witnessUnsatCNF3 = false := by
  decide

end PNP.Krentel88


