/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BFTNonrelativizingMAExpCore
import PNP.FK96InstanceAndKolmogorovModelCore

/-!
# Unconditional `EXP`-Hard Instance Complexity and Logarithmic-`ic` Circuit Collapse

This module formalizes the two core structural complexity theorems of Orponen–Ko–Schöning–Watanabe
(1994) and Lance Fortnow & Martin Kummer, *"On resource-bounded instance complexity"*,
*Theoretical Computer Science* **161**(1–2):123–140 (1996, `doi:10.1016/0304-3975(95)00097-6`;
*12th STACS '95*, LNCS 900, pp. 597–608, `doi:10.1007/3-540-59042-0_108`):

## Main Contents

1. **Logarithmic Instance Complexity Implies `P/poly` (`fk96_log_ic_implies_inPPoly`,
   `fk96_sat_log_ic_implies_inPPoly`):**
   - Proves a general advice-to-circuit compilation theorem (`inPPoly_of_corePolyTime_advice`)
     turning any `CorePolyTimeFn` advice interpreter with polynomial-length advice `adv : Nat → Word`
     into pure `OracleCircuit.Circuit` families via `SATCertificate.tableauDAG` and
     `ConstructiveKarpLipton.dagToCircuit`, establishing literal `ConstructiveKarpLipton.InPPoly`.
   - Applies this compiler to the slice-wise finite list `P_good(n)` of all globally `A`-consistent
     programs of length `≤ k · log₂(n + 1) + c` (size `< 2^(c + 1) · (n + 1)^k`), proving that
     `O(log n)` polynomial-time instance complexity places `A ∈ InPPoly`, and in particular
     places `SATCertificate.satWord ∈ InPPoly`.
2. **Translational Padding Bridge to `InBM_EXP` (`inBM_EXP_of_padLang_inP`):**
   - Compiles any `SATCertificate.InP` decider for the padded language `padLang c d L` into a
     physical 3-symbol `BinaryMachine.Program` witness for `BFTNonrelativizingMAExpCore.InBM_EXP L`
     using the `RProg 6` exponential-padding and universal simulation routines of
     `PNP.BFTNonrelativizingMAExpCore`.
3. **Bijective & Fixed-Width Word Enumerators (`incFixed`, `incBijective`, `bijectiveToNat`):**
   - Exact constructive bijections enumerating `wordsOfLen k` (`2^k` strings) and
     `wordsUpTo (k - 2)` (`2^(k - 1) - 1` candidate programs) inside `CorePolyTimeFn` with fixed
     bitset state (`killed : Word`) for greedy program elimination.
4. **Unconditional Instance Complexity Conjecture for `EXP`-Hard Sets
   (`fk96_exp_hard_1tt_infinitely_often_max_ic`, `fk96_exp_hard_infinitely_often_max_ic`):**
   - Constructs the explicit diagonal language `fk96ExpDiagLang tb ∈ InBM_EXP` for any polynomial
     clock `tb : PolyBound`, simultaneously defeating constant truth tables, query collisions, and
     all `2^(k - 1) - 1` candidate `< (k - 1)`-bit programs across `2^k` stage strings (at least
     `2^(k - 1) + 1` of which have query length `≥ k - 1` by injectivity and counting).
   - Proves unconditionally that every `≤_{1-tt}^p`-hard (and hence every `≤_m^p`-hard) language `H`
     for `BFTNonrelativizingMAExpCore.InBM_EXP` satisfies the full Instance Complexity Conjecture
     with arbitrarily long witnesses:
     `∀ tb, ∃ tb' c, ∀ N, ∃ y, N ≤ y.length ∧ N ≤ icBounded (tb.eval y.length) H y ∧
       kolmBounded (tb'.eval y.length) y ≤ icBounded (tb.eval y.length) H y + c`.

**Scope boundary.** All `EXP`-hardness lower bounds are unconditional over physical clocked
`BinaryMachine` languages (`InBM_EXP`) and `CorePolyTimeFn` `1-tt` / many-one reductions;
whether `SAT` itself satisfies the Instance Complexity Conjecture remains conditional on open
complexity separations.
-/

set_option autoImplicit false

namespace PNP.FK96ExpHardnessAndPigeonholeICCore

open PNP.BFTNonrelativizingMAExpCore hiding Word pairWord unpairWord InPPoly pairWord_length unpairWord_pairWord
open PNP.BinaryMachine
open PNP.ClockedSearch
open PNP.ConstructiveKarpLipton
open PNP.FK96InstanceAndKolmogorovModelCore hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice hiding Word
open PNP.LeivantMarionTieredPSpace
open PNP.OgiwaraWatanabeLeftSetCore hiding Word
open PNP.PolyTimeTransducerBridge hiding Word
open PNP.SATCertificate hiding Word

/-- Binary word (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: Advice-to-Circuit Compilation and `O(log n)` `ic` → `P/poly` -/

private theorem length_flatMap_le_local {α β : Type} (f : α → List β) (K : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length ≤ K) → (xs.flatMap f).length ≤ xs.length * K
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
        Nat.add_comm (xs.length * K) K]
      exact Nat.add_le_add (h x (List.mem_cons_self ..))
        (length_flatMap_le_local f K xs fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem encodeGates_pure_length_le_local (C : OracleCircuit.Circuit)
    (hwf : C.WellFormed) {n : Nat} (hvc : C.varCount = n)
    (hpure : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) :
    (OracleCircuit.encode C).length ≤ 8 * (n + C.gates.length + 1) ^ 2 := by
  set N := n + C.gates.length
  have hgate_bound : ∀ g ∈ C.gates, (OracleCircuit.encodeGate g).length ≤ 5 * (N + 1) := by
    intro g hg_mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg_mem
    have hval := hwf.2 ⟨i, hi⟩
    have hno := hpure C.gates[i] hg_mem
    cases hg : C.gates[i] with
    | falsum | verum =>
        simp only [OracleCircuit.encodeGate, List.length_cons, List.length_nil]; omega
    | input u | neg u | conj u v =>
        rw [hg] at hval; try rw [hvc] at hval
        simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hval
        simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons,
          List.length_nil, OracleCircuit.unary_length]
        clear * - hval hi; omega
    | oracle us => exact absurd hg (hno us)
  have henc_gs : (OracleCircuit.encodeGates C.gates).length ≤ C.gates.length * (5 * (N + 1)) :=
    length_flatMap_le_local OracleCircuit.encodeGate (5 * (N + 1)) C.gates hgate_bound
  have hgs_sq : C.gates.length * (5 * (N + 1)) ≤ 5 * (N + 1) ^ 2 := by
    simpa only [Nat.pow_two, Nat.mul_left_comm] using
      Nat.mul_le_mul_right (5 * (N + 1)) (Nat.le_succ_of_le (Nat.le_add_left C.gates.length n))
  have h1_sq : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by omega : 2 ≠ 0) (N + 1)
  have hout := hwf.1
  simp only [OracleCircuit.encode, List.length_append, OracleCircuit.unary_length, hvc]
  clear * - henc_gs hgs_sq h1_sq hout; omega

/-- **Advice-to-Circuit Compiler (`inPPoly_of_corePolyTime_advice`):**
Any language `A : Word → Bool` decided by a single `CorePolyTimeFn` advice interpreter
`evalBool (adv |x|) x = A x` with polynomially bounded advice `|adv n| ≤ ca * (n + 1)^ka`
belongs to `ConstructiveKarpLipton.InPPoly A`. -/
theorem inPPoly_of_corePolyTime_advice {A : Word → Bool}
    {evalBool : Word → Word → Bool} {adv : Nat → Word} {ca ka : Nat}
    (heval : CorePolyTimeFn (fun z : Word => [evalBool (fstWord z) (sndWord z)]))
    (hadv_len : ∀ n : Nat, (adv n).length ≤ ca * (n + 1) ^ ka)
    (hadv_spec : ∀ x : Word, evalBool (adv x.length) x = A x) :
    ConstructiveKarpLipton.InPPoly A := by
  have hP : SATCertificate.InP (fun z : Word => evalBool (fstWord z) (sndWord z)) :=
    (inBM_P_iff_satInP _).mp ((inBM_P_iff_corePolyTimeFn_singleton _).mpr heval)
  rcases hP with ⟨p, cp, kp, hp⟩
  let c_pref := 2 * ca + 1
  let K_len := max ka 1
  let B_len := c_pref + 2
  let K := max K_len (kp * K_len)
  let B := p.length + B_len + cp * B_len ^ kp + 2
  refine ⟨8 * (1323 * B ^ 3) ^ 2, 6 * K, fun n => ?_⟩
  let pref : Word := SATCertificate.unary (adv n).length ++ adv n
  let T : Nat := cp * (pref.length + n + 1) ^ kp
  let dag := SATCertificate.tableauDAG p pref n T
  let C := dagToCircuit n dag.1 dag.2
  obtain ⟨hwf_dag, hout_dag, hlen_dag, hev_dag⟩ := SATCertificate.tableauDAG_spec p pref n T
  have hwfC : C.WellFormed := dagToCircuit_wellFormed hwf_dag hout_dag
  have hpureC : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us := by
    intro g hg us h
    simp only [C, dagToCircuit, List.mem_append, List.mem_map, List.mem_range,
      List.mem_reverse] at hg
    rcases hg with ⟨_, _, rfl⟩ | ⟨⟨op, _, _⟩, _, rfl⟩
    · cases h
    · rcases op with _ | _ | _ | _ <;> cases h
  have henc_le : (OracleCircuit.encode C).length ≤ 8 * (n + (n + dag.1.length) + 1) ^ 2 := by
    simpa only [C, dagToCircuit, List.length_append, List.length_map, List.length_range,
      List.length_reverse] using encodeGates_pure_length_le_local C hwfC rfl hpureC
  set M := n + 1
  have hM1 : 1 ≤ M := Nat.succ_pos n
  have h1_KL : 1 ≤ M ^ K_len := Nat.one_le_pow K_len M hM1
  have hM_KL : M ≤ M ^ K_len := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hM1 (le_max_right ka 1)
  have hpref_len : pref.length ≤ c_pref * M ^ K_len := by
    have ha := hadv_len n
    have ha' : (adv n).length ≤ ca * M ^ K_len :=
      le_trans ha (Nat.mul_le_mul_left ca (Nat.pow_le_pow_right hM1 (le_max_left ka 1)))
    have hcp : c_pref * M ^ K_len = 2 * (ca * M ^ K_len) + M ^ K_len := by
      dsimp only [c_pref]; ring
    simp only [pref, List.length_append, SATCertificate.unary_length]
    omega
  have hlen_tot : pref.length + n + 1 ≤ B_len * M ^ K_len := by
    have hbe : B_len * M ^ K_len = c_pref * M ^ K_len + 2 * M ^ K_len := by
      dsimp only [B_len]; ring
    omega
  have h1_K : 1 ≤ M ^ K := Nat.one_le_pow K M hM1
  have hBL_K : B_len * M ^ K_len ≤ B_len * M ^ K :=
    Nat.mul_le_mul_left B_len (Nat.pow_le_pow_right hM1 (le_max_left _ _))
  have hT_le : T ≤ cp * B_len ^ kp * M ^ K := by
    have hpow := Nat.pow_le_pow_left hlen_tot kp
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hMK : M ^ (K_len * kp) ≤ M ^ K :=
      Nat.pow_le_pow_right hM1 (by rw [Nat.mul_comm]; exact le_max_right _ _)
    calc
      T ≤ cp * (B_len ^ kp * M ^ (K_len * kp)) := Nat.mul_le_mul_left cp hpow
      _ = cp * B_len ^ kp * M ^ (K_len * kp) := by rw [← Nat.mul_assoc]
      _ ≤ cp * B_len ^ kp * M ^ K := Nat.mul_le_mul_left _ hMK
  have hp_le : p.length ≤ p.length * M ^ K := Nat.le_mul_of_pos_right p.length h1_K
  have hS : p.length + pref.length + n + T + 1 ≤ B * M ^ K := by
    have hBexp : B * M ^ K = p.length * M ^ K + B_len * M ^ K + cp * B_len ^ kp * M ^ K + 2 * M ^ K := by
      dsimp only [B]; ring
    omega
  have hdag_le : dag.1.length ≤ 1320 * (B * M ^ K) ^ 3 :=
    Nat.le_trans hlen_dag (Nat.mul_le_mul_left 1320 (Nat.pow_le_pow_left hS 3))
  have hN_le : n + (n + dag.1.length) + 1 ≤ 1323 * (B * M ^ K) ^ 3 := by
    have hS3 : B * M ^ K ≤ (B * M ^ K) ^ 3 := Nat.le_self_pow (by omega : 3 ≠ 0) _
    have hn_le : n + 1 ≤ (B * M ^ K) ^ 3 := le_trans (by omega) hS3
    omega
  have hsq : 8 * (n + (n + dag.1.length) + 1) ^ 2 ≤ 8 * (1323 * B ^ 3) ^ 2 * M ^ (6 * K) := by
    calc
      8 * (n + (n + dag.1.length) + 1) ^ 2 ≤ 8 * (1323 * (B * M ^ K) ^ 3) ^ 2 :=
        Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hN_le 2)
      _ = 8 * (1323 * B ^ 3) ^ 2 * M ^ (6 * K) := by
        rw [Nat.mul_pow B (M ^ K) 3, ← Nat.pow_mul M K 3, ← Nat.mul_assoc 1323 (B ^ 3),
          Nat.mul_pow (1323 * B ^ 3) _ 2, ← Nat.pow_mul M (K * 3) 2, ← Nat.mul_assoc 8,
          show K * 3 * 2 = 6 * K by omega]
  refine ⟨C, Nat.le_trans henc_le hsq, hwfC, rfl, fun z hz => ?_⟩
  rw [Bool.eq_iff_iff, evalPure_dagToCircuit n dag.1 dag.2 z hz, hev_dag z hz]
  have hpw : pref ++ z = pairWord (adv n) z := by
    simp [pref, pairWord, List.append_assoc]
  have hlen_pw : (pairWord (adv n) z).length = pref.length + n := by
    rw [← hpw, List.length_append, hz]
  rw [hpw]
  have hT_eq : T = cp * ((pairWord (adv n) z).length + 1) ^ kp := by
    dsimp only [T]; rw [hlen_pw]
  rw [hT_eq, hp (pairWord (adv n) z)]
  simp only [fstWord_pairWord, sndWord_pairWord, Option.some.injEq]
  rw [← hz, hadv_spec z]

/-- Upper bound on the encoded bit-length of a list of words of length `≤ B`. -/
theorem encodeWordList_length_le (B : Nat) :
    ∀ ws : List Word, (∀ w ∈ ws, w.length ≤ B) →
      (encodeWordList ws).length ≤ ws.length * (2 * B + 1)
  | [], _ => Nat.zero_le _
  | w :: ws, h => by
      rw [encodeWordList, pairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hw := h w (List.mem_cons_self ..)
      have htl := encodeWordList_length_le B ws fun u hu => h u (List.mem_cons_of_mem _ hu)
      omega

/-- **Theorem 1 — Logarithmic Instance Complexity Implies `P/poly` (`fk96_log_ic_implies_inPPoly`):**
If `A : Word → Bool` has polynomial-time instance complexity bounded by `k * log₂(|x| + 1) + c`,
then at every input length `n` the union `P_good(n)` of all globally `A`-consistent programs of
length `≤ k * log₂(n + 1) + c` has polynomial size `< 2^(c + 1) * (n + 1)^k`, placing
`A ∈ ConstructiveKarpLipton.InPPoly`. -/
theorem fk96_log_ic_implies_inPPoly {A : Word → Bool}
    (h : ∃ (tb : PolyBound) (k c : Nat),
      ∀ x : Word, icBounded (tb.eval x.length) A x ≤ k * Nat.log2 (x.length + 1) + c) :
    ConstructiveKarpLipton.InPPoly A := by
  classical
  rcases h with ⟨tb, k, c, hbound⟩
  let B (n : Nat) : Nat := k * Nat.log2 (n + 1) + c
  let pGood (n : Nat) : List SpecProg :=
    (wordsUpTo (B n)).filter (fun p => decide (IsConsistentWith p A))
  let adv (n : Nat) : Word := encodeWordList (pGood n)
  have hbud : CorePolyTimeFn (fun z : Word => List.replicate (tb.eval (sndWord z).length) true) := by
    have h1 := core_polyBudget_of (core_const (List.replicate tb.coeff true)) core_snd (tb.deg + 1)
    exact h1.of_eq fun z => by simp [PolyBound.eval, List.length_replicate]
  have heval : CorePolyTimeFn (fun z : Word =>
      [evalEncodedProgList (tb.eval (sndWord z).length) (fstWord z) (sndWord z)]) := by
    have h1 := core_evalEncodedProgList_of_budget core_fst core_snd hbud
    exact h1.of_eq fun z => by simp [List.length_replicate]
  have hadv_len : ∀ n : Nat,
      (adv n).length ≤ (2 ^ (c + 1) * (2 * (k + c) + 1)) * (n + 1) ^ (k + 1) := by
    intro n
    have hcnt : (pGood n).length ≤ 2 ^ (c + 1) * (n + 1) ^ k := by
      have hfilt : (pGood n).length ≤ (wordsUpTo (B n)).length := List.length_filter_le _ _
      have hup : (wordsUpTo (B n)).length ≤ 2 ^ (B n + 1) := Nat.le_of_lt (wordsUpTo_length_lt (B n))
      have hpow : 2 ^ (B n + 1) = 2 ^ (c + 1) * (2 ^ Nat.log2 (n + 1)) ^ k := by
        dsimp only [B]
        rw [Nat.add_assoc, Nat.pow_add, Nat.mul_comm (2 ^ (k * Nat.log2 (n + 1))),
          Nat.mul_comm k, Nat.pow_mul]
      have hlog : 2 ^ Nat.log2 (n + 1) ≤ n + 1 := two_pow_log2_le (Nat.succ_pos n)
      calc
        (pGood n).length ≤ 2 ^ (B n + 1) := le_trans hfilt hup
        _ = 2 ^ (c + 1) * (2 ^ Nat.log2 (n + 1)) ^ k := hpow
        _ ≤ 2 ^ (c + 1) * (n + 1) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog k)
    have hB_le : B n ≤ (k + c) * (n + 1) := by
      have hl : Nat.log2 (n + 1) ≤ n + 1 := log2_le_self (n + 1)
      have h1 : k * Nat.log2 (n + 1) ≤ k * (n + 1) := Nat.mul_le_mul_left k hl
      have h2 : c ≤ c * (n + 1) := Nat.le_mul_of_pos_right c (Nat.succ_pos n)
      have h3 : (k + c) * (n + 1) = k * (n + 1) + c * (n + 1) := Nat.add_mul k c (n + 1)
      dsimp only [B]; omega
    have hmem_le : ∀ p ∈ pGood n, p.length ≤ B n := fun p hp =>
      (mem_wordsUpTo_iff (B n) p).mp (List.mem_filter.mp hp).1
    have henc := encodeWordList_length_le (B n) (pGood n) hmem_le
    have hfac : 2 * B n + 1 ≤ (2 * (k + c) + 1) * (n + 1) := by
      have h2B : 2 * B n ≤ 2 * ((k + c) * (n + 1)) := Nat.mul_le_mul_left 2 hB_le
      have hmul : (2 * (k + c) + 1) * (n + 1) = 2 * ((k + c) * (n + 1)) + (n + 1) := by ring
      omega
    calc
      (adv n).length ≤ (pGood n).length * (2 * B n + 1) := henc
      _ ≤ (2 ^ (c + 1) * (n + 1) ^ k) * ((2 * (k + c) + 1) * (n + 1)) :=
        Nat.mul_le_mul hcnt hfac
      _ = (2 ^ (c + 1) * (2 * (k + c) + 1)) * (n + 1) ^ (k + 1) := by
        rw [Nat.pow_succ]; ring
  have hadv_spec : ∀ x : Word,
      evalEncodedProgList (tb.eval x.length) (adv x.length) x = A x := by
    intro x
    rw [evalEncodedProgList_encodeWordList]
    have hcon : ∀ p ∈ pGood x.length, IsConsistentWith p A := fun p hp =>
      of_decide_eq_true (List.mem_filter.mp hp).2
    obtain ⟨p, hp_len, hp_con, b, hp_out⟩ :=
      (icBounded_poly_le_iff tb A x (B x.length)).mp (hbound x)
    have hp_mem : p ∈ pGood x.length :=
      List.mem_filter.mpr ⟨(mem_wordsUpTo_iff (B x.length) p).mpr hp_len, decide_eq_true hp_con⟩
    exact evalProgList_eq_of_consistent hcon ⟨p, hp_mem, b, hp_out⟩
  exact inPPoly_of_corePolyTime_advice
    (evalBool := fun a x => evalEncodedProgList (tb.eval x.length) a x)
    heval hadv_len hadv_spec

/-- Specialization of `fk96_log_ic_implies_inPPoly` to `SATCertificate.satWord`: logarithmic
polynomial-time instance complexity for `SAT` implies `SAT ∈ P/poly`. -/
theorem fk96_sat_log_ic_implies_inPPoly
    (h : ∃ (tb : PolyBound) (k c : Nat),
      ∀ x : Word, icBounded (tb.eval x.length) SATCertificate.satWord x ≤
        k * Nat.log2 (x.length + 1) + c) :
    ConstructiveKarpLipton.InPPoly SATCertificate.satWord :=
  fk96_log_ic_implies_inPPoly h

/-! ## Section 2: Translational Padding Bridge (`SATCertificate.InP (padLang c d L) → InBM_EXP L`) -/

private def ir0 : Fin 6 := 0
private def ir5 : Fin 6 := 5

private theorem setR6_0_l (a b c d e f : Word) : setR6 a b c d e f ir0 = a := rfl
private theorem setR6_1_l (a b c d e f : Word) : setR6 a b c d e f ir1 = b := rfl
private theorem setR6_4_l (a b c d e f : Word) : setR6 a b c d e f ir4 = e := rfl
private theorem setR6_5_l (a b c d e f : Word) : setR6 a b c d e f ir5 = f := rfl

private theorem supd_setR6_0_l (a b c d e f x : Word) :
    supd (setR6 a b c d e f) ir0 x = setR6 x b c d e f := by
  funext i; fin_cases i <;> rfl

private theorem supd_setR6_4_l (a b c d e f x : Word) :
    supd (setR6 a b c d e f) ir4 x = setR6 a b c d x f := by
  funext i; fin_cases i <;> rfl

private theorem supd_setR6_5_l (a b c d e f x : Word) :
    supd (setR6 a b c d e f) ir5 x = setR6 a b c d e x := by
  funext i; fin_cases i <;> rfl

private def buildExpPadR (c d : Nat) : RProg 6 :=
  .seq initLenRevExpProg <|
  .seq (.pushBit ir2 false) <|
  .seq (repeatSeqR d mulUnaryExpStepProg) <|
  .seq (.clear ir3) <|
  .seq (repeatSeqR c (.appendTo ir2 ir4)) <|
  .seq (.clear ir2) <|
  .seq (.pushBit ir2 false) <|
  .seq (.whilePop ir4 doubleR2ExpProg doubleR2ExpProg) <|
  .seq (.revMove ir1 ir0) <|
  .seq (.copyTo ir2 ir1) <|
  .seq (.clear ir2) <|
  makePairR

private theorem initLenRevExpProg_run (x : Word) :
    RRun initLenRevExpProg (setR6 x [] [] [] [] [])
      (setR6 [] x.reverse [] (List.replicate (x.length + 1) false) [] [])
      (3 * x.length + 2) (2 * x.length + 1) := by
  have h1 := whilePop_revLenExp_run x [] []
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at h1
  have h2 := RRun.pushBit ir3 false (setR6 [] x.reverse [] (List.replicate x.length false) [] [])
  rw [setR6_3, supd_setR6_3, rtotalLen_setR6] at h2
  simp only [List.length_nil, List.length_reverse, List.length_replicate, Nat.zero_add, Nat.add_zero] at h2
  have hrep : false :: List.replicate x.length false = List.replicate (x.length + 1) false := rfl
  rw [hrep] at h2
  exact (h1.seq h2).mono (by omega) (max_le (by omega) (by omega))

private theorem buildExpPadR_run (c d : Nat) (x : Word) :
    let P := (x.length + 1) ^ d
    let E := c * P
    let Lpad := 2 ^ E
    RRun (buildExpPadR c d) (setR6 x [] [] [] [] [])
      (setR6 (padWord c d x) [] [] [] [] [])
      (6 * x.length + 2 * d * P + 2 * d + c + 4 * E + 20)
      (4 * x.length + 2 * P + (c + 1) * P + E + 3 * Lpad + 10) := by
  intro P E Lpad
  have h1 := initLenRevExpProg_run x
  have h2 := RRun.pushBit ir2 false
    (setR6 [] x.reverse [] (List.replicate (x.length + 1) false) [] [])
  rw [setR6_2, supd_setR6_2, rtotalLen_setR6] at h2
  simp only [List.length_nil, List.length_reverse, List.length_replicate] at h2
  have h3 := repeatMulUnaryExp_run d 1 (x.length + 1) (Nat.succ_pos _) x.reverse
  simp only [Nat.one_mul, List.length_reverse] at h3
  have h4 := RRun.clear ir3 (setR6 [] x.reverse (List.replicate P false)
    (List.replicate (x.length + 1) false) [] [])
  rw [supd_setR6_3, rtotalLen_setR6] at h4
  simp only [List.length_nil, List.length_reverse, List.length_replicate] at h4
  have h5 := repeatAppend24Exp_run c P 0 x.reverse
  simp only [Nat.add_zero, List.replicate_zero, List.length_reverse] at h5
  have h6 := RRun.clear ir2 (setR6 [] x.reverse (List.replicate P false) [] (List.replicate E false) [])
  rw [supd_setR6_2, rtotalLen_setR6] at h6
  simp only [List.length_nil, List.length_reverse, List.length_replicate] at h6
  have h7 := RRun.pushBit ir2 false (setR6 [] x.reverse [] [] (List.replicate E false) [])
  rw [setR6_2, supd_setR6_2, rtotalLen_setR6] at h7
  simp only [List.length_nil, List.length_reverse, List.length_replicate] at h7
  have h8 := whilePop_doubleR2Exp_run E 1 x.reverse
  simp only [Nat.one_mul, List.length_reverse] at h8
  have h9 := RRun.revMove (by decide : ir1 ≠ ir0) (setR6 [] x.reverse (List.replicate Lpad false) [] [] [])
  rw [setR6_1_l, setR6_0_l, supd_setR6_0_l, supd_setR6_1, List.reverse_reverse, List.append_nil,
    rtotalLen_setR6] at h9
  simp only [List.length_nil, List.length_reverse, List.length_replicate] at h9
  have h10 := RRun.copyTo (by decide : ir2 ≠ ir1) (setR6 x [] (List.replicate Lpad false) [] [] [])
  rw [setR6_2, supd_setR6_1, rtotalLen_setR6] at h10
  simp only [List.length_nil, List.length_replicate] at h10
  have h11 := RRun.clear ir2 (setR6 x (List.replicate Lpad false) (List.replicate Lpad false) [] [] [])
  rw [supd_setR6_2, rtotalLen_setR6] at h11
  simp only [List.length_nil, List.length_replicate] at h11
  have h12 := makePairR_run x (List.replicate Lpad false) [] []
  simp only [List.length_nil, List.length_replicate, Nat.add_zero] at h12
  have hpad : BFTNonrelativizingMAExpCore.pairWord x (List.replicate Lpad false) = padWord c d x := by
    rw [BFTNonrelativizingMAExpCore.pairWord_eq_heytingPair]; rfl
  rw [hpad] at h12
  have hE_le : E ≤ (c + 1) * P := by
    have : (c + 1) * P = c * P + P := Nat.succ_mul c P
    dsimp only [E]; omega
  have hLpad_pos : 1 ≤ Lpad := Nat.one_le_pow E 2 (by omega)
  have hseq := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq (h9.seq (h10.seq (h11.seq h12))))))))))
  refine hseq.mono ?_ ?_
  · dsimp only [P, E]; linarith
  · simp only [max_le_iff]; dsimp only [P, E, Lpad] at *; refine ⟨by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem whilePop_flip45_run :
    ∀ (u r1 r4 r5 : Word),
      RRun (.whilePop ir4 (.pushBit ir5 true) (.pushBit ir5 true))
        (setR6 u r1 [] [] r4 r5)
        (setR6 u r1 [] [] [] (List.replicate r4.length true ++ r5))
        (2 * r4.length + 1)
        (u.length + r1.length + r4.length + r5.length + 1)
  | u, r1, [], r5 => by
      simpa [rtotalLen_setR6] using
        (RRun.whileNil (setR6_4_l u r1 [] [] [] r5)).mono le_rfl (by simp [rtotalLen_setR6])
  | u, r1, hd :: tl, r5 => by
      have hb := RRun.pushBit ir5 true (setR6 u r1 [] [] tl r5)
      rw [setR6_5_l, supd_setR6_5_l, rtotalLen_setR6] at hb
      simp only [List.length_nil] at hb
      have hbody : RRun (if hd then .pushBit ir5 true else .pushBit ir5 true)
          (supd (setR6 u r1 [] [] (hd :: tl) r5) ir4 tl)
          (setR6 u r1 [] [] tl (true :: r5))
          1 (u.length + r1.length + tl.length + r5.length + 1) := by
        rw [supd_setR6_4_l]
        cases hd <;> exact hb.mono le_rfl (by omega)
      have hrest := whilePop_flip45_run u r1 tl (true :: r5)
      have hw := RRun.whileCons (setR6_4_l u r1 [] [] (hd :: tl) r5) hbody hrest
      have hrep : List.replicate tl.length true ++ (true :: r5) =
          List.replicate (hd :: tl).length true ++ r5 := by
        simp only [List.length_cons, List.replicate_succ', List.append_assoc]; rfl
      rw [hrep, rtotalLen_setR6] at hw
      simp only [List.length_nil, List.length_cons] at hw ⊢
      exact hw.mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))

private def buildPolyFuelR (cp kp : Nat) : RProg 6 :=
  .seq initLenRevExpProg <|
  .seq (.pushBit ir2 false) <|
  .seq (repeatSeqR kp mulUnaryExpStepProg) <|
  .seq (.clear ir3) <|
  .seq (repeatSeqR cp (.appendTo ir2 ir4)) <|
  .seq (.clear ir2) <|
  .seq (.whilePop ir4 (.pushBit ir5 true) (.pushBit ir5 true)) <|
  .seq (.revMove ir5 ir4) <|
  (.revMove ir1 ir0)

private theorem buildPolyFuelR_run (cp kp : Nat) (u : Word) :
    let P := (u.length + 1) ^ kp
    let F := cp * P
    RRun (buildPolyFuelR cp kp) (setR6 u [] [] [] [] [])
      (setR6 u [] [] [] (List.replicate F true) [])
      (3 * u.length + 2 * kp * P + 2 * kp + cp + 2 * F + 10)
      (2 * u.length + 2 * P + (cp + 1) * P + 2 * F + 10) := by
  intro P F
  have h1 := initLenRevExpProg_run u
  have h2 := RRun.pushBit ir2 false
    (setR6 [] u.reverse [] (List.replicate (u.length + 1) false) [] [])
  rw [setR6_2, supd_setR6_2, rtotalLen_setR6] at h2
  simp only [List.length_nil, List.length_reverse, List.length_replicate] at h2
  have h3 := repeatMulUnaryExp_run kp 1 (u.length + 1) (Nat.succ_pos _) u.reverse
  simp only [Nat.one_mul, List.length_reverse] at h3
  have h4 := RRun.clear ir3 (setR6 [] u.reverse (List.replicate P false)
    (List.replicate (u.length + 1) false) [] [])
  rw [supd_setR6_3, rtotalLen_setR6] at h4
  simp only [List.length_nil, List.length_reverse, List.length_replicate] at h4
  have h5 := repeatAppend24Exp_run cp P 0 u.reverse
  simp only [Nat.add_zero, List.replicate_zero, List.length_reverse] at h5
  have h6 := RRun.clear ir2 (setR6 [] u.reverse (List.replicate P false) [] (List.replicate F false) [])
  rw [supd_setR6_2, rtotalLen_setR6] at h6
  simp only [List.length_nil, List.length_reverse, List.length_replicate] at h6
  have h7 := whilePop_flip45_run [] u.reverse (List.replicate F false) []
  simp only [List.length_nil, List.length_reverse, List.length_replicate, List.append_nil, Nat.zero_add,
    Nat.add_zero] at h7
  have h8 := RRun.revMove (by decide : ir5 ≠ ir4) (setR6 [] u.reverse [] [] [] (List.replicate F true))
  rw [setR6_5_l, setR6_4_l, supd_setR6_4_l, supd_setR6_5_l, List.reverse_replicate, List.append_nil,
    rtotalLen_setR6] at h8
  simp only [List.length_nil, List.length_reverse, List.length_replicate] at h8
  have h9 := RRun.revMove (by decide : ir1 ≠ ir0) (setR6 [] u.reverse [] [] (List.replicate F true) [])
  rw [setR6_1_l, setR6_0_l, supd_setR6_0_l, supd_setR6_1, List.reverse_reverse, List.append_nil,
    rtotalLen_setR6] at h9
  simp only [List.length_nil, List.length_reverse, List.length_replicate] at h9
  have hF_le : F ≤ (cp + 1) * P := by
    have : (cp + 1) * P = cp * P + P := Nat.succ_mul cp P
    dsimp only [F]; omega
  have hseq := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq h9)))))))
  refine hseq.mono ?_ ?_
  · dsimp only [P, F]; linarith
  · simp only [max_le_iff]; dsimp only [P, F] at *; refine ⟨by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega⟩

private theorem bm_evaluate_mono_step (p : BinaryMachine.Program) (x : Word) {t₁ t₂ : Nat} {b : Bool}
    (h : BinaryMachine.evaluate p x t₁ = some b) (hle : t₁ ≤ t₂) :
    BinaryMachine.evaluate p x t₂ = some b := by
  rw [← evalBMCodeDecision_encBMProg] at h ⊢
  exact evalBMCodeDecision_mono h hle

/-- **Translational Padding Bridge to `InBM_EXP` (`inBM_EXP_of_padLang_inP`):**
If the exponentially padded language `padLang c d L` belongs to `SATCertificate.InP`, then `L`
belongs to `BFTNonrelativizingMAExpCore.InBM_EXP`. -/
theorem inBM_EXP_of_padLang_inP {c d : Nat} {L : Word → Bool}
    (hpad : SATCertificate.InP (padLang c d L)) :
    BFTNonrelativizingMAExpCore.InBM_EXP L := by
  rcases hpad with ⟨M, cp, kp, hM⟩
  let P_all : RProg 6 :=
    .seq (buildExpPadR c d) (.seq (buildPolyFuelR cp kp) (bmSimProgR M false))
  let C_coeff : Nat :=
    1024 * ((6 + 2 * d + 2 * d + c + 4 + 20 + 3 + 2 * kp + 2 * kp + cp + 2 * cp + 10 +
        (2 * M.length + 10) * (cp + 2) + 3 + M.length + 19 + 1) *
      (4 + 2 + (c + 1) + 1 + 3 + 10 + 2 + 2 + (cp + 1) + 2 * cp + 10 +
        2 * (cp + 2) + M.length + cp + 20 + 1) *
      (4 + 2 + (c + 1) + 1 + 3 + 10 + 2 + 2 + (cp + 1) + 2 * cp + 10 +
        2 * (cp + 2) + M.length + cp + 20 + 15))
  let K_exp : Nat := 3 * (kp + 2) * (c + 4) + 12
  let D_exp : Nat := max d 1
  refine ⟨compileRProgToBM P_all, C_coeff, K_exp, D_exp, fun x => ?_⟩
  let u := padWord c d x
  have h1 := buildExpPadR_run c d x
  have h2 := buildPolyFuelR_run cp kp u
  have h3 := bmSimProgR_clocked_run M (cp * (u.length + 1) ^ kp) u
  have hev_u : BinaryMachine.evaluate M u (cp * (u.length + 1) ^ kp) = some (L x) := by
    have := hM u
    rwa [padLang_padWord] at this
  have hbool : (BinaryMachine.evaluate M u (cp * (u.length + 1) ^ kp) == some true) = L x := by
    rw [hev_u]; cases L x <;> rfl
  rw [hbool] at h3
  have htot := h1.seq (h2.seq h3)
  rw [← initRState5_eq x] at htot
  rcases htot with ⟨t_run, m_run, ht_run, hm_run, hrr⟩
  have hbm := bmEvaluate_of_rprog P_all x hrr (setR6_0_l [L x] [] [] [] [] [])
  refine bm_evaluate_mono_step (compileRProgToBM P_all) x hbm ?_
  -- Bound the explicit RRun time/space polynomial in terms of `2 ^ ((c + 4) * (|x| + 1) ^ D_exp)`.
  set N := x.length + 1
  have hN1 : 1 ≤ N := Nat.succ_pos x.length
  set P := N ^ d
  set E := c * P
  set Lpad := 2 ^ E
  set Base := 2 ^ ((c + 4) * N ^ D_exp)
  have hND : N ^ d ≤ N ^ D_exp := Nat.pow_le_pow_right hN1 (le_max_left d 1)
  have hN_le_ND : N ≤ N ^ D_exp := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN1 (le_max_right d 1)
  have hN_le_Base : N ≤ Base :=
    le_trans (le_trans hN_le_ND (Nat.le_mul_of_pos_left _ (by omega : 0 < c + 4)))
      (nat_le_two_pow_local _)
  have hP_le_Base : P ≤ Base :=
    le_trans (le_trans hND (Nat.le_mul_of_pos_left _ (by omega : 0 < c + 4)))
      (nat_le_two_pow_local _)
  have hE_le : E ≤ c * N ^ D_exp := Nat.mul_le_mul_left c hND
  have hLpad_le : Lpad ≤ 2 ^ (c * N ^ D_exp) := Nat.pow_le_pow_right (by omega) hE_le
  have hBase_ge_1 : 1 ≤ Base := Nat.one_le_pow _ 2 (by omega)
  have hu_le : u.length + 1 ≤ Base := by
    have hulen : u.length = 2 * x.length + 1 + Lpad := padWord_length c d x
    have h2N : 2 * x.length + 2 ≤ 2 ^ (2 * N ^ D_exp) := by
      have h1 : 2 * x.length + 2 ≤ 2 * N := by omega
      have h2 : 2 * N ≤ 2 * N ^ D_exp := Nat.mul_le_mul_left 2 hN_le_ND
      exact le_trans (le_trans h1 h2) (nat_le_two_pow_local _)
    have hsum : 2 ^ (2 * N ^ D_exp) + 2 ^ (c * N ^ D_exp) ≤ 2 ^ ((c + 4) * N ^ D_exp) := by
      have ha : 2 * N ^ D_exp ≤ (c + 3) * N ^ D_exp :=
        Nat.mul_le_mul_right _ (by omega)
      have hb : c * N ^ D_exp ≤ (c + 3) * N ^ D_exp :=
        Nat.mul_le_mul_right _ (by omega)
      have h1 := Nat.pow_le_pow_right (by omega : 0 < 2) ha
      have h2 := Nat.pow_le_pow_right (by omega : 0 < 2) hb
      have h3 : (c + 3) * N ^ D_exp + 1 ≤ (c + 4) * N ^ D_exp := by
        have hpos : 1 ≤ N ^ D_exp := Nat.one_le_pow _ _ hN1
        have hmul : (c + 4) * N ^ D_exp = (c + 3) * N ^ D_exp + N ^ D_exp := by ring
        omega
      have h4 : 2 * 2 ^ ((c + 3) * N ^ D_exp) ≤ 2 ^ ((c + 4) * N ^ D_exp) := by
        rw [← Nat.pow_succ']
        exact Nat.pow_le_pow_right (by omega : 0 < 2) h3
      omega
    omega
  set Q := Base ^ (kp + 1)
  have hQ_ge_Base : Base ≤ Q := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hBase_ge_1 (Nat.succ_pos kp)
  have hQ_ge_1 : 1 ≤ Q := le_trans hBase_ge_1 hQ_ge_Base
  have hu_pow : (u.length + 1) ^ kp ≤ Q :=
    le_trans (Nat.pow_le_pow_left hu_le kp) (Nat.pow_le_pow_right hBase_ge_1 (Nat.le_succ kp))
  have hE_le_Q : E ≤ Q := le_trans (le_trans (nat_le_two_pow_local E) (le_trans hLpad_le
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega : c ≤ c + 4))))) hQ_ge_Base
  have hLpad_le_Q : Lpad ≤ Q :=
    le_trans (le_trans hLpad_le
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega : c ≤ c + 4)))) hQ_ge_Base
  have hN_le_Q : N ≤ Q := le_trans hN_le_Base hQ_ge_Base
  have hP_le_Q : P ≤ Q := le_trans hP_le_Base hQ_ge_Base
  have hu_le_Q : u.length ≤ Q := by omega
  set t1 := 6 * x.length + 2 * d * P + 2 * d + c + 4 * E + 20
  set t2 := 3 * u.length + 2 * kp * (u.length + 1) ^ kp + 2 * kp + cp + 2 * (cp * (u.length + 1) ^ kp) + 10
  set t3 := (2 * M.length + 10) * (cp * (u.length + 1) ^ kp + 1) + 3 * u.length + M.length + 19
  set m1 := 4 * x.length + 2 * P + (c + 1) * P + E + 3 * Lpad + 10
  set m2 := 2 * u.length + 2 * (u.length + 1) ^ kp + (cp + 1) * (u.length + 1) ^ kp +
      2 * (cp * (u.length + 1) ^ kp) + 10
  set m3 := 2 * (u.length + 1 + cp * (u.length + 1) ^ kp) + M.length + cp * (u.length + 1) ^ kp + 10
  have ht_le : t1 + (t2 + t3) + 1 ≤
      (6 + 2 * d + 2 * d + c + 4 + 20 + 3 + 2 * kp + 2 * kp + cp + 2 * cp + 10 +
        (2 * M.length + 10) * (cp + 2) + 3 + M.length + 19 + 1) * Q := by
    have ht1 : t1 ≤ (6 + 2 * d + 2 * d + c + 4 + 20) * Q := by
      have h1 : 2 * d * P ≤ (2 * d) * Q := Nat.mul_le_mul_left _ hP_le_Q
      have h2 : 4 * E ≤ 4 * Q := Nat.mul_le_mul_left _ hE_le_Q
      have h3 : 6 * x.length ≤ 6 * Q := Nat.mul_le_mul_left _ (by omega)
      have h4 : 2 * d ≤ (2 * d) * Q := Nat.le_mul_of_pos_right _ hQ_ge_1
      have h5 : c ≤ c * Q := Nat.le_mul_of_pos_right _ hQ_ge_1
      have h6 : 20 ≤ 20 * Q := Nat.le_mul_of_pos_right _ hQ_ge_1
      dsimp only [t1]; simp only [Nat.add_mul]; omega
    have ht2 : t2 ≤ (3 + 2 * kp + 2 * kp + cp + 2 * cp + 10) * Q := by
      have h1 : 3 * u.length ≤ 3 * Q := Nat.mul_le_mul_left _ hu_le_Q
      have h2 : 2 * kp * (u.length + 1) ^ kp ≤ (2 * kp) * Q := Nat.mul_le_mul_left _ hu_pow
      have h3 : 2 * kp ≤ (2 * kp) * Q := Nat.le_mul_of_pos_right _ hQ_ge_1
      have h4 : cp ≤ cp * Q := Nat.le_mul_of_pos_right _ hQ_ge_1
      have h5 : 2 * (cp * (u.length + 1) ^ kp) ≤ (2 * cp) * Q := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hu_pow
      have h6 : 10 ≤ 10 * Q := Nat.le_mul_of_pos_right _ hQ_ge_1
      dsimp only [t2]; simp only [Nat.add_mul]; omega
    have ht3 : t3 ≤ ((2 * M.length + 10) * (cp + 2) + 3 + M.length + 19) * Q := by
      have h1 : cp * (u.length + 1) ^ kp + 1 ≤ (cp + 2) * Q := by
        have hcp : cp * (u.length + 1) ^ kp ≤ cp * Q := Nat.mul_le_mul_left _ hu_pow
        have hmul : (cp + 2) * Q = cp * Q + 2 * Q := by ring
        omega
      have h2 : (2 * M.length + 10) * (cp * (u.length + 1) ^ kp + 1) ≤
          (2 * M.length + 10) * (cp + 2) * Q := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h1
      have h3 : 3 * u.length ≤ 3 * Q := Nat.mul_le_mul_left _ hu_le_Q
      have h4 : M.length ≤ M.length * Q := Nat.le_mul_of_pos_right _ hQ_ge_1
      have h5 : 19 ≤ 19 * Q := Nat.le_mul_of_pos_right _ hQ_ge_1
      dsimp only [t3]; linarith
    have h1Q : 1 ≤ 1 * Q := by simpa using hQ_ge_1
    linarith
  have hQ_pow3 : Q ^ 3 ≤ 2 ^ (K_exp * N ^ D_exp) := by
    dsimp only [Q, Base]
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    refine Nat.pow_le_pow_right (by omega) ?_
    have : (c + 4) * N ^ D_exp * ((kp + 1) * 3) = 3 * (kp + 1) * (c + 4) * N ^ D_exp := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ (by dsimp only [K_exp]; nlinarith)
  have hm_le : max m1 (max m2 m3) + 1 ≤
      (4 + 2 + (c + 1) + 1 + 3 + 10 + 2 + 2 + (cp + 1) + 2 * cp + 10 +
        2 * (cp + 2) + M.length + cp + 20 + 1) * Q := by
    have hm1 : m1 ≤ (4 + 2 + (c + 1) + 1 + 3 + 10) * Q := by
      have : (c + 1) * P ≤ (c + 1) * Q := Nat.mul_le_mul_left _ hP_le_Q
      have : 4 * x.length ≤ 4 * Q := Nat.mul_le_mul_left _ (by omega)
      have : 2 * P ≤ 2 * Q := Nat.mul_le_mul_left _ hP_le_Q
      have : 3 * Lpad ≤ 3 * Q := Nat.mul_le_mul_left _ hLpad_le_Q
      have : 10 ≤ 10 * Q := Nat.le_mul_of_pos_right _ hQ_ge_1
      dsimp only [m1]; linarith
    have hm2 : m2 ≤ (2 + 2 + (cp + 1) + 2 * cp + 10) * Q := by
      have : (cp + 1) * (u.length + 1) ^ kp ≤ (cp + 1) * Q := Nat.mul_le_mul_left _ hu_pow
      have : 2 * (cp * (u.length + 1) ^ kp) ≤ (2 * cp) * Q := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hu_pow
      have : 2 * u.length ≤ 2 * Q := Nat.mul_le_mul_left _ hu_le_Q
      have : 2 * (u.length + 1) ^ kp ≤ 2 * Q := Nat.mul_le_mul_left _ hu_pow
      have : 10 ≤ 10 * Q := Nat.le_mul_of_pos_right _ hQ_ge_1
      dsimp only [m2]; linarith
    have hm3 : m3 ≤ (2 * (cp + 2) + M.length + cp + 20) * Q := by
      have : cp * (u.length + 1) ^ kp ≤ cp * Q := Nat.mul_le_mul_left _ hu_pow
      have : u.length + 1 + cp * (u.length + 1) ^ kp ≤ (cp + 2) * Q := by
        have h1 : (cp + 2) * Q = cp * Q + 2 * Q := by ring
        omega
      have : 2 * (u.length + 1 + cp * (u.length + 1) ^ kp) ≤ 2 * (cp + 2) * Q := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 this
      have : M.length ≤ M.length * Q := Nat.le_mul_of_pos_right _ hQ_ge_1
      have : 10 ≤ 20 * Q := le_trans (by omega) (Nat.le_mul_of_pos_right 20 hQ_ge_1)
      dsimp only [m3]; linarith
    have hmax : max m1 (max m2 m3) ≤
        (4 + 2 + (c + 1) + 1 + 3 + 10 + 2 + 2 + (cp + 1) + 2 * cp + 10 +
          2 * (cp + 2) + M.length + cp + 20) * Q := by
      simp only [Nat.add_mul] at hm1 hm2 hm3 ⊢
      omega
    have h1Q : 1 ≤ 1 * Q := by simpa using hQ_ge_1
    rw [Nat.add_mul]
    omega
  have hm_le2 : max m1 (max m2 m3) + 5 + 8 ≤
      (4 + 2 + (c + 1) + 1 + 3 + 10 + 2 + 2 + (cp + 1) + 2 * cp + 10 +
        2 * (cp + 2) + M.length + cp + 20 + 15) * Q := by
    have h14 : 14 ≤ 14 * Q := Nat.le_mul_of_pos_right 14 hQ_ge_1
    have hadd : (4 + 2 + (c + 1) + 1 + 3 + 10 + 2 + 2 + (cp + 1) + 2 * cp + 10 +
        2 * (cp + 2) + M.length + cp + 20 + 15) * Q =
        (4 + 2 + (c + 1) + 1 + 3 + 10 + 2 + 2 + (cp + 1) + 2 * cp + 10 +
        2 * (cp + 2) + M.length + cp + 20 + 1) * Q + 14 * Q := by ring
    omega
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul ht_le hm_le) hm_le2
  have hrun_le :
      1024 * (t_run + 1) * (m_run + 1) * (m_run + 5 + 8) ≤
        1024 * (t1 + (t2 + t3) + 1) * (max m1 (max m2 m3) + 1) * (max m1 (max m2 m3) + 5 + 8) :=
    Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left 1024 (Nat.add_le_add_right ht_run 1))
        (Nat.add_le_add_right hm_run 1))
      (Nat.add_le_add_right (Nat.add_le_add_right hm_run 5) 8)
  have hmul_eq :
      1024 * ((t1 + (t2 + t3) + 1) * (max m1 (max m2 m3) + 1) * (max m1 (max m2 m3) + 5 + 8)) ≤
        C_coeff * Q ^ 3 := by
    have h1 := Nat.mul_le_mul_left 1024 hprod
    refine le_trans h1 (le_of_eq ?_)
    dsimp only [C_coeff]
    ring
  calc
    1024 * (t_run + 1) * (m_run + 1) * (m_run + 5 + 8)
        ≤ 1024 * (t1 + (t2 + t3) + 1) * (max m1 (max m2 m3) + 1) * (max m1 (max m2 m3) + 5 + 8) := hrun_le
    _ = 1024 * ((t1 + (t2 + t3) + 1) * (max m1 (max m2 m3) + 1) *
          (max m1 (max m2 m3) + 5 + 8)) := by ring
    _ ≤ C_coeff * Q ^ 3 := hmul_eq
    _ ≤ C_coeff * 2 ^ (K_exp * N ^ D_exp) := Nat.mul_le_mul_left C_coeff hQ_pow3


/-! ## Section 3: Fixed-Width and Bijective Word Enumerators (`incFixed`, `incBijective`) -/

/-- Fixed-width LSB-first increment modulo `2 ^ w.length` preserving word length. -/
def incFixed : Word → Word
  | [] => []
  | false :: tl => true :: tl
  | true :: tl => false :: incFixed tl

/-- `incFixed` preserves word length. -/
@[simp] theorem incFixed_length : ∀ w : Word, (incFixed w).length = w.length
  | [] => rfl
  | false :: _ => rfl
  | true :: tl => by simp [incFixed, incFixed_length tl]

/-- `wordToNat w < 2 ^ w.length` for every word `w`. -/
theorem wordToNat_lt_two_pow_local : ∀ w : Word, wordToNat w < 2 ^ w.length
  | [] => Nat.zero_lt_one
  | b :: tl => by
      have ih := wordToNat_lt_two_pow_local tl
      cases b <;> simp [wordToNat, List.length_cons, Nat.pow_succ] <;> omega

/-- `wordToNat` is injective on equal-length words. -/
theorem wordToNat_inj_of_length_eq :
    ∀ {a b : Word}, a.length = b.length → wordToNat a = wordToNat b → a = b
  | [], [], _, _ => rfl
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | a₀ :: as, b₀ :: bs, hl, hv => by
      have hb : a₀ = b₀ := by cases a₀ <;> cases b₀ <;> simp [wordToNat] at hv ⊢ <;> omega
      subst hb
      have htl : wordToNat as = wordToNat bs := by cases a₀ <;> simp [wordToNat] at hv <;> omega
      rw [wordToNat_inj_of_length_eq (Nat.succ.inj hl) htl]

/-- Exact value of `wordToNat (incFixed w)` when `wordToNat w + 1 < 2 ^ w.length`. -/
theorem wordToNat_incFixed_of_lt :
    ∀ {w : Word}, wordToNat w + 1 < 2 ^ w.length → wordToNat (incFixed w) = wordToNat w + 1
  | [], h => by simp [wordToNat] at h
  | false :: tl, _ => by simp [incFixed, wordToNat]; omega
  | true :: tl, h => by
      simp [wordToNat, List.length_cons, Nat.pow_succ] at h
      have htl : wordToNat tl + 1 < 2 ^ tl.length := by omega
      simp [incFixed, wordToNat, wordToNat_incFixed_of_lt htl]
      omega

/-- Iterate `incFixed` `i` times starting from `List.replicate k false`. -/
def iterFixed (k : Nat) : Nat → Word
  | 0 => List.replicate k false
  | i + 1 => incFixed (iterFixed k i)

/-- Length of `iterFixed k i` is always `k`. -/
@[simp] theorem iterFixed_length (k : Nat) : ∀ i : Nat, (iterFixed k i).length = k
  | 0 => List.length_replicate
  | i + 1 => by simp [iterFixed, iterFixed_length k i]

private theorem wordToNat_replicate_false : ∀ k : Nat, wordToNat (List.replicate k false) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, wordToNat, wordToNat_replicate_false k]

/-- For every `i < 2 ^ k`, `wordToNat (iterFixed k i) = i`. -/
theorem wordToNat_iterFixed (k : Nat) :
    ∀ i : Nat, i < 2 ^ k → wordToNat (iterFixed k i) = i
  | 0, _ => wordToNat_replicate_false k
  | i + 1, h => by
      have hi : i < 2 ^ k := by omega
      have ih := wordToNat_iterFixed k i hi
      have hlt : wordToNat (iterFixed k i) + 1 < 2 ^ (iterFixed k i).length := by
        rw [iterFixed_length, ih]; exact h
      rw [iterFixed, wordToNat_incFixed_of_lt hlt, ih]

/-- Injectivity of `iterFixed k` on `{0, ..., 2^k - 1}`. -/
theorem iterFixed_inj {k i j : Nat} (hi : i < 2 ^ k) (hj : j < 2 ^ k)
    (heq : iterFixed k i = iterFixed k j) : i = j := by
  have := congrArg wordToNat heq
  rwa [wordToNat_iterFixed k i hi, wordToNat_iterFixed k j hj] at this

/-- Surjectivity of `iterFixed k` onto words of length `k`. -/
theorem iterFixed_surj {k : Nat} {w : Word} (hw : w.length = k) :
    ∃ i < 2 ^ k, iterFixed k i = w := by
  refine ⟨wordToNat w, hw ▸ wordToNat_lt_two_pow_local w, ?_⟩
  refine wordToNat_inj_of_length_eq (by rw [iterFixed_length, hw]) ?_
  exact wordToNat_iterFixed k (wordToNat w) (hw ▸ wordToNat_lt_two_pow_local w)

/-- Bijective base-2 increment enumerating every word in `{0, 1}^*` in length-increasing order:
`[] ↦ [false] ↦ [true] ↦ [false, false] ↦ ...`. -/
def incBijective : Word → Word
  | [] => [false]
  | false :: tl => true :: tl
  | true :: tl => false :: incBijective tl

/-- Bijective base-2 index of a word `w : Word`: `wordToNat w + 2 ^ w.length - 1`. -/
def bijectiveToNat (w : Word) : Nat :=
  wordToNat w + 2 ^ w.length - 1

/-- Lower and upper bounds locating `bijectiveToNat w` inside `[2^|w| - 1, 2^(|w|+1) - 2]`. -/
theorem bijectiveToNat_bounds (w : Word) :
    2 ^ w.length - 1 ≤ bijectiveToNat w ∧ bijectiveToNat w + 1 < 2 ^ (w.length + 1) := by
  have h1 : 1 ≤ 2 ^ w.length := Nat.one_le_pow w.length 2 (by omega)
  have h2 : wordToNat w < 2 ^ w.length := wordToNat_lt_two_pow_local w
  unfold bijectiveToNat
  rw [Nat.pow_succ]
  omega

/-- `incBijective` increases `bijectiveToNat` by exactly `1`. -/
@[simp] theorem bijectiveToNat_incBijective :
    ∀ w : Word, bijectiveToNat (incBijective w) = bijectiveToNat w + 1
  | [] => rfl
  | false :: tl => by
      have h1 : 1 ≤ 2 ^ (tl.length + 1) := Nat.one_le_pow _ 2 (by omega)
      simp [incBijective, bijectiveToNat, wordToNat, List.length_cons]
      omega
  | true :: tl => by
      have ih := bijectiveToNat_incBijective tl
      have h1 : 1 ≤ 2 ^ tl.length := Nat.one_le_pow _ 2 (by omega)
      have h2 : 1 ≤ 2 ^ (incBijective tl).length := Nat.one_le_pow _ 2 (by omega)
      simp [bijectiveToNat] at ih
      simp [incBijective, bijectiveToNat, wordToNat, List.length_cons, Nat.pow_succ]
      omega

/-- `bijectiveToNat` is injective on all words. -/
theorem bijectiveToNat_inj {a b : Word} (h : bijectiveToNat a = bijectiveToNat b) : a = b := by
  have ha := bijectiveToNat_bounds a
  have hb := bijectiveToNat_bounds b
  have hlen : a.length = b.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (a.length + 1) ≤ 2 ^ b.length := Nat.pow_le_pow_right (by omega) hlt
      omega
    · have hpow : 2 ^ (b.length + 1) ≤ 2 ^ a.length := Nat.pow_le_pow_right (by omega) hgt
      omega
  have hval : wordToNat a = wordToNat b := by
    have h1 : 1 ≤ 2 ^ a.length := Nat.one_le_pow _ 2 (by omega)
    unfold bijectiveToNat at h
    rw [hlen] at h h1
    omega
  exact wordToNat_inj_of_length_eq hlen hval

/-- `bijectiveToNat w < 2 ^ m - 1 ↔ w.length < m`. -/
theorem bijectiveToNat_lt_iff (w : Word) (m : Nat) :
    bijectiveToNat w < 2 ^ m - 1 ↔ w.length < m := by
  have hb := bijectiveToNat_bounds w
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  constructor
  · intro hlt
    by_contra hge
    have hle : m ≤ w.length := Nat.le_of_not_lt hge
    have hpow : 2 ^ m ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) hle
    omega
  · intro hlt
    have hpow : 2 ^ (w.length + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hlt
    omega

/-- Length of `incBijective w` grows by at most `1`. -/
theorem incBijective_length_le : ∀ w : Word, (incBijective w).length ≤ w.length + 1
  | [] => Nat.le_refl 1
  | false :: _ => by simp [incBijective]
  | true :: tl => by
      simp only [incBijective, List.length_cons]
      have := incBijective_length_le tl
      omega

/-- Iterate `incBijective` `j` times starting from `[]`. -/
def iterBij : Nat → Word
  | 0 => []
  | j + 1 => incBijective (iterBij j)

/-- `bijectiveToNat (iterBij j) = j`. -/
@[simp] theorem bijectiveToNat_iterBij : ∀ j : Nat, bijectiveToNat (iterBij j) = j
  | 0 => rfl
  | j + 1 => by simp [iterBij, bijectiveToNat_iterBij j]

/-- Exact characterization of `iterBij`: `iterBij (bijectiveToNat w) = w`. -/
@[simp] theorem iterBij_bijectiveToNat (w : Word) : iterBij (bijectiveToNat w) = w :=
  bijectiveToNat_inj (bijectiveToNat_iterBij (bijectiveToNat w))

/-- If `j < 2 ^ m - 1`, then `(iterBij j).length < m`. -/
theorem iterBij_length_lt {j m : Nat} (hj : j < 2 ^ m - 1) : (iterBij j).length < m :=
  (bijectiveToNat_lt_iff (iterBij j) m).mp (by rwa [bijectiveToNat_iterBij])

private def incFixedFoldStep (b : Bool) (acc : Word) : Word :=
  let carry := fstWord acc
  let revOut := sndWord acc
  if carry.isEmpty then pairWord [] (b :: revOut)
  else if b then pairWord [true] (false :: revOut)
  else pairWord [] (true :: revOut)

private theorem incFixedFold_noCarry :
    ∀ (w revOut : Word),
      w.foldl (fun a b => incFixedFoldStep b a) (pairWord [] revOut) =
        pairWord [] (w.reverse ++ revOut)
  | [], revOut => rfl
  | b :: bs, revOut => by
      rw [List.foldl_cons]
      have hst : incFixedFoldStep b (pairWord [] revOut) = pairWord [] (b :: revOut) := by
        simp [incFixedFoldStep]
      rw [hst, incFixedFold_noCarry bs (b :: revOut)]
      simp [List.reverse_cons, List.append_assoc]

private theorem incFixedFold_carry :
    ∀ (w revOut : Word),
      sndWord (w.foldl (fun a b => incFixedFoldStep b a) (pairWord [true] revOut)) =
        (incFixed w).reverse ++ revOut
  | [], revOut => by simp [incFixed]
  | false :: bs, revOut => by
      rw [List.foldl_cons]
      have hst : incFixedFoldStep false (pairWord [true] revOut) = pairWord [] (true :: revOut) := by
        simp [incFixedFoldStep]
      rw [hst, incFixedFold_noCarry bs (true :: revOut)]
      simp [incFixed, List.reverse_cons, List.append_assoc]
  | true :: bs, revOut => by
      rw [List.foldl_cons]
      have hst : incFixedFoldStep true (pairWord [true] revOut) = pairWord [true] (false :: revOut) := by
        simp [incFixedFoldStep]
      rw [hst]
      have ih := incFixedFold_carry bs (false :: revOut)
      simpa [incFixed, List.reverse_cons, List.append_assoc] using ih

private theorem incBijectiveFold_carry :
    ∀ (w revOut : Word),
      let r := w.foldl (fun a b => incFixedFoldStep b a) (pairWord [true] revOut)
      (if (fstWord r).isEmpty then sndWord r else false :: sndWord r) =
        (incBijective w).reverse ++ revOut
  | [], revOut => by simp [incBijective]
  | false :: bs, revOut => by
      dsimp only
      rw [List.foldl_cons]
      have hst : incFixedFoldStep false (pairWord [true] revOut) = pairWord [] (true :: revOut) := by
        simp [incFixedFoldStep]
      rw [hst, incFixedFold_noCarry bs (true :: revOut)]
      simp [incBijective, List.reverse_cons, List.append_assoc]
  | true :: bs, revOut => by
      dsimp only
      rw [List.foldl_cons]
      have hst : incFixedFoldStep true (pairWord [true] revOut) = pairWord [true] (false :: revOut) := by
        simp [incFixedFoldStep]
      rw [hst]
      have ih := incBijectiveFold_carry bs (false :: revOut)
      simpa [incBijective, List.reverse_cons, List.append_assoc] using ih

private theorem core_incFixedFold_raw :
    CorePolyTimeFn (fun w : Word =>
      w.foldl (fun a b => incFixedFoldStep b a) (pairWord [true] [])) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    let st := sndWord acc
    if rem.isEmpty then acc
    else pairWord rem.tail (incFixedFoldStep (rem.headD false) st)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hst := core_snd_of hacc
  have hcar := core_fst_of hst
  have hrev := core_snd_of hst
  have hbit := core_headBit_of hrem
  have hstStep : CorePolyTimeFn (fun p =>
      incFixedFoldStep ((fstWord (fstWord (sndWord p))).headD false) (sndWord (fstWord (sndWord p)))) :=
    (core_ite (core_isNil_of hcar)
      (core_pair (core_const [])
        (core_ite hbit (core_consBit_of hrev true) (core_consBit_of hrev false)))
      (core_ite hbit
        (core_pair (core_const [true]) (core_consBit_of hrev false))
        (core_pair (core_const []) (core_consBit_of hrev true)))).of_eq fun p => by
      unfold incFixedFoldStep
      cases fstWord (fstWord (sndWord p)) with
      | nil => cases fstWord (sndWord (fstWord (sndWord p))) <;> rfl
      | cons b _ => cases fstWord (sndWord (fstWord (sndWord p))) <;> cases b <;> rfl
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) hstStep)).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) <;> rfl
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ rem car revOut, acc = pairWord rem (pairWord car revOut) ∧
      car.length ≤ 1 ∧ rem.length + revOut.length = u.length
  have hloop := core_loopBits_bounded core_id
    (core_pair core_id (core_pair (core_const [true]) (core_const [])))
    hstep Inv 6 1
    (fun u => ⟨u, [true], [], rfl, Nat.le_refl 1, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, car, revOut, hacc, hcar_le, hlen⟩ => by
      subst hacc
      refine ⟨by rw [pairWord_length, pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], car, revOut, by simp [step], hcar_le, hlen⟩
      | cons b rs =>
          simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons, incFixedFoldStep]
          cases car with
          | nil => exact ⟨rs, [], b :: revOut, by simp, Nat.zero_le 1, by simp at hlen ⊢; omega⟩
          | cons _ _ =>
              cases b with
              | true => exact ⟨rs, [true], false :: revOut, by simp, Nat.le_refl 1, by simp at hlen ⊢; omega⟩
              | false => exact ⟨rs, [], true :: revOut, by simp, Nat.zero_le 1, by simp at hlen ⊢; omega⟩)
  have hfold : ∀ (xs rem st u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem st) =
        pairWord [] (rem.foldl (fun a b => incFixedFoldStep b a) st) := by
    intro xs
    induction xs with
    | nil =>
        intro rem st u h
        cases rem with
        | nil => rfl
        | cons _ _ => simp at h
    | cons _ xs ih =>
        intro rem st u h
        cases rem with
        | nil => simp at h
        | cons b rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            exact ih rs (incFixedFoldStep b st) u (Nat.succ.inj h)
  exact (core_snd_of hloop).of_eq fun w => by
    have hf := congrArg sndWord (hfold w w (pairWord [true] []) w rfl)
    simpa only [sndWord_pairWord] using hf

/-- Fixed-width increment `incFixed` lies in `CorePolyTimeFn`. -/
theorem core_incFixed : CorePolyTimeFn incFixed :=
  (core_comp core_reverse_word (core_snd_of core_incFixedFold_raw)).of_eq fun w => by
    rw [incFixedFold_carry w [], List.append_nil, List.reverse_reverse]

/-- Bijective base-2 increment `incBijective` lies in `CorePolyTimeFn`. -/
theorem core_incBijective : CorePolyTimeFn incBijective := by
  have hr := core_incFixedFold_raw
  have hfin := core_comp core_reverse_word
    (core_ite (core_isNil_of (core_fst_of hr)) (core_snd_of hr) (core_consBit_of (core_snd_of hr) false))
  exact hfin.of_eq fun w => by
    have hc := incBijectiveFold_carry w []
    dsimp only at hc
    cases hfst : (fstWord (w.foldl (fun a b => incFixedFoldStep b a) (pairWord [true] []))).isEmpty with
    | true =>
        simp only [hfst, ↓reduceIte] at hc
        change (if ([true].head? == some true) then
            sndWord (w.foldl (fun a b => incFixedFoldStep b a) (pairWord [true] []))
          else false :: sndWord (w.foldl (fun a b => incFixedFoldStep b a) (pairWord [true] []))).reverse =
          incBijective w
        simp only [List.head?_cons, beq_self_eq_true, ↓reduceIte, hc, List.append_nil, List.reverse_reverse]
    | false =>
        simp only [hfst, Bool.false_eq_true, ↓reduceIte] at hc
        change (if ([false].head? == some true) then
            sndWord (w.foldl (fun a b => incFixedFoldStep b a) (pairWord [true] []))
          else false :: sndWord (w.foldl (fun a b => incFixedFoldStep b a) (pairWord [true] []))).reverse =
          incBijective w
        simp only [List.head?_cons, show (some false == some true) = false by rfl,
          Bool.false_eq_true, ↓reduceIte, hc, List.append_nil, List.reverse_reverse]

/-- Computing `List.replicate x.length false` lies in `CorePolyTimeFn`. -/
theorem core_replicateFalse : CorePolyTimeFn (fun x : Word => List.replicate x.length false) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (false :: sndWord acc)
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) (core_consBit_of hout false))).of_eq
      fun p => by dsimp only [step]; cases fstWord (fstWord (sndWord p)) <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
    (fun u => ⟨u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step], hl⟩
      | cons _ rs => exact ⟨rs, false :: out, by simp [step], by simp at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) =
        pairWord [] (List.replicate xs.length false ++ out) := by
    intro xs
    induction xs with
    | nil => intro rem out u h; cases rem <;> simp at h ⊢
    | cons _ xs ih =>
        intro rem out u h
        cases rem with
        | nil => simp at h
        | cons _ rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.length_cons]
            rw [ih rs (false :: out) u (Nat.succ.inj h)]
            simp [List.replicate_succ', List.append_assoc]
  exact (core_snd_of hloop).of_eq fun x => by
    simpa only [sndWord_pairWord, List.append_nil] using congrArg sndWord (hfold x x [] x rfl)

/-! ## Section 4: Unconditional `EXP`-Hard Instance Complexity (`fk96_exp_hard_infinitely_often_max_ic`) -/

/-- `≤_{1-tt}^p`-hardness for deterministic exponential time `BFTNonrelativizingMAExpCore.InBM_EXP`. -/
def IsExpHard1TT (H : Word → Bool) : Prop :=
  ∀ L : Word → Bool, BFTNonrelativizingMAExpCore.InBM_EXP L → BTTReduces 1 L H

/-- `≤_m^p`-hardness for deterministic exponential time `BFTNonrelativizingMAExpCore.InBM_EXP`. -/
def IsExpHardManyOne (H : Word → Bool) : Prop :=
  ∀ L : Word → Bool, BFTNonrelativizingMAExpCore.InBM_EXP L → ManyOneReduces L H

/-- Every `≤_m^p`-hard set for `InBM_EXP` is in particular `≤_{1-tt}^p`-hard for `InBM_EXP`. -/
theorem isExpHardManyOne_implies_1tt {H : Word → Bool} (hH : IsExpHardManyOne H) :
    IsExpHard1TT H :=
  fun L hL => manyOne_implies_oneTT (hH L hL)

/-- Canonical bitstring packaging a `1-tt` reduction `(Mq, M0, M1)` and its common clock `(C, D)`. -/
def encode1TTReduction (Mq M0 M1 : BinaryMachine.Program) (C D : Nat) : Word :=
  pairWord (pairWord (encBMProg Mq) (pairWord (encBMProg M0) (encBMProg M1)))
    (pairWord (List.replicate C true) (List.replicate D true))

/-- Query evaluation decoded from `codeW` at stage input length `n` on `w`. -/
def diagQuery (codeW : Word) (n : Nat) (w : Word) : Word :=
  let mqCode := fstWord (fstWord codeW)
  let C := (fstWord (sndWord codeW)).length
  let D := (sndWord (sndWord codeW)).length
  (evalBMCodeOutput mqCode (pairWord codeW w) ((C + 1) * (n + 1) ^ D)).getD []

/-- `false`-branch truth-table evaluation decoded from `codeW` at stage input length `n` on `w`. -/
def diagEval0 (codeW : Word) (n : Nat) (w : Word) : Bool :=
  let m0Code := fstWord (sndWord (fstWord codeW))
  let C := (fstWord (sndWord codeW)).length
  let D := (sndWord (sndWord codeW)).length
  (evalBMCodeDecision m0Code (pairWord codeW w) ((C + 1) * (n + 1) ^ D)).getD false

/-- `true`-branch truth-table evaluation decoded from `codeW` at stage input length `n` on `w`. -/
def diagEval1 (codeW : Word) (n : Nat) (w : Word) : Bool :=
  let m1Code := sndWord (sndWord (fstWord codeW))
  let C := (fstWord (sndWord codeW)).length
  let D := (sndWord (sndWord codeW)).length
  (evalBMCodeDecision m1Code (pairWord codeW w) ((C + 1) * (n + 1) ^ D)).getD false

/-- Phase 1 scan: find the first index `i < steps` where `diagEval0 = diagEval1` on `iterFixed k i`. -/
def scanConstTT (codeW : Word) (n k : Nat) : Nat → Option (Word × Bool)
  | 0 => none
  | m + 1 =>
      match scanConstTT codeW n k m with
      | some hit => some hit
      | none =>
          let w := iterFixed k m
          let e0 := diagEval0 codeW n w
          if e0 == diagEval1 codeW n w then some (w, e0) else none

/-- Phase 2 inner scan: search `j < innerSteps` for a collision `iterFixed k j ≠ w₁` with equal query. -/
def scanCollisionInner (codeW : Word) (n k : Nat) (w₁ : Word) : Nat → Option Word
  | 0 => none
  | j + 1 =>
      match scanCollisionInner codeW n k w₁ j with
      | some w₂ => some w₂
      | none =>
          let w₂ := iterFixed k j
          if w₁ != w₂ && diagQuery codeW n w₁ == diagQuery codeW n w₂ then some w₂ else none

/-- Phase 2 outer scan: find the first colliding pair `(w₁, w₂)` among `i, j < steps`. -/
def scanCollision (codeW : Word) (n k : Nat) : Nat → Option (Word × Word)
  | 0 => none
  | i + 1 =>
      match scanCollision codeW n k i with
      | some hit => some hit
      | none =>
          let w₁ := iterFixed k i
          match scanCollisionInner codeW n k w₁ (2 ^ k) with
          | some w₂ => some (w₁, w₂)
          | none => none

/-- Phase 3 inner program scan: given the current `killed` bitset (length `M = 2^(k-1) - 1`) and
query `qw`, find the first index `j` with `killed[j] = false` whose program `iterBij j` outputs
`some b` on `qw` within `tb.eval qw.length` steps, returning `(updatedKilled, some b)` or
`(killed, none)`. -/
def killFirstAlive (tb : PolyBound) (qw : Word) : Nat → Word → Word × Option Bool
  | _, [] => ([], none)
  | j, bit :: rest =>
      if bit then
        let r := killFirstAlive tb qw (j + 1) rest
        (true :: r.1, r.2)
      else
        match univSpec (iterBij j) qw (tb.eval qw.length) with
        | some b => (true :: rest, some b)
        | none =>
            let r := killFirstAlive tb qw (j + 1) rest
            (false :: r.1, r.2)

/-- Phase 3 outer greedy elimination state after processing `m` stage strings `iterFixed k 0 .. m-1`:
returns `(killed, ansOpt)` where `ansOpt` records the decision assigned when `w = idxW`. -/
def greedyStageRun (tb : PolyBound) (codeW idxW : Word) (n k : Nat) :
    Nat → Word × Option Bool
  | 0 => (List.replicate (2 ^ (k - 1) - 1) false, none)
  | m + 1 =>
      let prev := greedyStageRun tb codeW idxW n k m
      let w := iterFixed k m
      let qw := diagQuery codeW n w
      let e0 := diagEval0 codeW n w
      if k - 1 ≤ qw.length then
        let step := killFirstAlive tb qw 0 prev.1
        let ans' :=
          if w == idxW then
            match step.2 with
            | some b => some ((!b) ^^ e0)
            | none => some false
          else prev.2
        (step.1, ans')
      else
        let ans' := if w == idxW then some false else prev.2
        (prev.1, ans')

/-- The stage decision function on `codeW`, `idxW` (with `k = idxW.length ≥ 2`, `n = |pairWord codeW idxW|`). -/
def fk96StageDecide (tb : PolyBound) (codeW idxW : Word) (n k : Nat) : Bool :=
  match scanConstTT codeW n k (2 ^ k) with
  | some (w₀, b₀) => if idxW == w₀ then !b₀ else false
  | none =>
      match scanCollision codeW n k (2 ^ k) with
      | some (w₁, w₂) =>
          if idxW == w₁ then diagEval0 codeW n w₁
          else if idxW == w₂ then !(diagEval0 codeW n w₂)
          else false
      | none => (greedyStageRun tb codeW idxW n k (2 ^ k)).2.getD false

/-- The universal exponential-time diagonal language `fk96ExpDiagLang tb` for polynomial clock `tb`. -/
def fk96ExpDiagLang (tb : PolyBound) (z : Word) : Bool :=
  if isPairWord z then
    let codeW := fstWord z
    let idxW := sndWord z
    if 2 ≤ idxW.length then fk96StageDecide tb codeW idxW z.length idxW.length else false
  else false

/-! ### Subsection 4.1: `CorePolyTimeFn` Computation of `padLang 4 2 (fk96ExpDiagLang tb)` -/

/-- Exact arithmetic bound: for all `C ≤ n` and `D ≤ n`, `(C + 1) * (n + 1) ^ D ≤ 2 ^ (4 * (n + 1) ^ 2)`. -/
theorem stage_clock_le_exp_pad {C D n : Nat} (hC : C ≤ n) (hD : D ≤ n) :
    (C + 1) * (n + 1) ^ D ≤ 2 ^ (4 * (n + 1) ^ 2) := by
  have h1 : n + 1 ≤ 2 ^ (n + 1) := nat_le_two_pow_local (n + 1)
  have h2 : (C + 1) * (n + 1) ^ D ≤ (n + 1) ^ (n + 1) := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul (Nat.add_le_add_right hC 1)
      (Nat.pow_le_pow_right (Nat.succ_pos n) hD)
  have h3 : (n + 1) ^ (n + 1) ≤ (2 ^ (n + 1)) ^ (n + 1) := Nat.pow_le_pow_left h1 (n + 1)
  have h4 : (2 ^ (n + 1)) ^ (n + 1) = 2 ^ ((n + 1) ^ 2) := by
    rw [← Nat.pow_mul, Nat.pow_two]
  have h5 : (n + 1) ^ 2 ≤ 4 * (n + 1) ^ 2 := by omega
  exact le_trans h2 (le_trans h3 (le_trans (le_of_eq h4) (Nat.pow_le_pow_right (by omega) h5)))

/-- Exact arithmetic bound: for all `k ≤ n`, `2 ^ k ≤ 2 ^ (4 * (n + 1) ^ 2)`. -/
theorem two_pow_k_le_exp_pad {k n : Nat} (hk : k ≤ n) :
    2 ^ k ≤ 2 ^ (4 * (n + 1) ^ 2) := by
  refine Nat.pow_le_pow_right (by omega) ?_
  have h1 : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by omega : 2 ≠ 0) (n + 1)
  omega

/-- Capped doubling of a unary `false`-word `len` times, stopping once length exceeds `cap`. -/
def cappedPow2False (cap : Nat) (n : Nat) : Word :=
  (List.replicate n true).foldl (fun acc _ => if acc.length ≤ cap then acc ++ acc else acc) [false]

private theorem cappedPow2False_exact (cap : Nat) :
    ∀ n : Nat, 2 ^ n ≤ cap → cappedPow2False cap n = List.replicate (2 ^ n) false
  | 0, _ => rfl
  | n + 1, h => by
      have h1 : 2 ^ n ≤ cap := le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ n)) h
      unfold cappedPow2False
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (if (cappedPow2False cap n).length ≤ cap then
        cappedPow2False cap n ++ cappedPow2False cap n else cappedPow2False cap n) = _
      rw [cappedPow2False_exact cap n h1, List.length_replicate]
      simp only [h1, ↓reduceIte, ← List.replicate_add, Nat.pow_succ, Nat.mul_two]

private theorem core_cappedPow2False {fcap fn : Word → Word}
    (hcap : CorePolyTimeFn fcap) (hn : CorePolyTimeFn fn) :
    CorePolyTimeFn (fun u => cappedPow2False (fcap u).length (fn u).length) := by
  rcases hcap with ⟨wc⟩
  have hcap' : CorePolyTimeFn fcap := ⟨wc⟩
  let step : Bool → Word → Word → Word := fun _ acc u =>
    if acc.length ≤ (fcap u).length then acc ++ acc else acc
  have hacc := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hle_ok : CorePolyTimeFn (fun p =>
      [decide ((fstWord (sndWord p)).length ≤ (fcap (sndWord (sndWord p))).length)]) := by
    have hlt := core_comp core_unaryLt (core_pair hacc (core_consBit_of (core_comp hcap' hu) true))
    exact hlt.of_eq fun p => by simp
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hle_ok (core_append hacc hacc) hacc).of_eq fun p => by
      dsimp only [step]
      by_cases h : (fstWord (sndWord p)).length ≤ (fcap (sndWord (sndWord p))).length <;> simp [h]
  have hloop := core_loopBits_bounded hn (core_const [false]) hstep
    (fun u acc => acc.length ≤ 2 * (fcap u).length + 2) (2 * wc.coeff + 2) wc.deg
    (fun u => by simp)
    (fun u _ acc hacc => by
      constructor
      · have hfc := wc.toPolyWitness.len_le u
        have h1 : 1 ≤ (u.length + 1) ^ wc.deg := Nat.one_le_pow wc.deg _ (Nat.succ_pos _)
        rw [Nat.add_mul, Nat.mul_assoc]; omega
      · dsimp only [step]
        split_ifs with h
        · rw [List.length_append]; omega
        · exact hacc)
  have hfold : ∀ (xs acc u : Word),
      xs.foldl (fun a b => step b a u) acc =
        (List.replicate xs.length true).foldl (fun a _ => if a.length ≤ (fcap u).length then a ++ a else a) acc := by
    intro xs
    induction xs with
    | nil => intro acc u; rfl
    | cons _ xs ih =>
        intro acc u
        rw [List.foldl_cons, List.length_cons, List.replicate_succ, List.foldl_cons]
        exact ih _ u
  exact hloop.of_eq fun u => hfold (fn u) [false] u

/-- Capped unary power `(C + 1) * (n + 1) ^ D` computed as a `true`-word capped at length `≤ cap * (n + 1) + 1`. -/
def cappedPolyClock (cap : Nat) (C n D : Nat) : Word :=
  (List.replicate D true).foldl
    (fun acc _ => if acc.length ≤ cap then List.replicate (acc.length * (n + 1)) true else acc)
    (List.replicate (C + 1) true)

private theorem cappedPolyClock_exact (cap C n : Nat) :
    ∀ D : Nat, (C + 1) * (n + 1) ^ D ≤ cap →
      cappedPolyClock cap C n D = List.replicate ((C + 1) * (n + 1) ^ D) true
  | 0, _ => by simp [cappedPolyClock]
  | D + 1, h => by
      have h1 : (C + 1) * (n + 1) ^ D ≤ cap :=
        le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ D))) h
      unfold cappedPolyClock
      rw [List.replicate_succ' (n := D), List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (if (cappedPolyClock cap C n D).length ≤ cap then
        List.replicate ((cappedPolyClock cap C n D).length * (n + 1)) true else cappedPolyClock cap C n D) = _
      rw [cappedPolyClock_exact cap C n D h1, List.length_replicate]
      simp only [h1, ↓reduceIte, Nat.pow_succ, Nat.mul_assoc]

private theorem core_cappedPolyClock {fcap fC fn fD : Word → Word}
    (hcap : CorePolyTimeFn fcap) (hC : CorePolyTimeFn fC) (hn : CorePolyTimeFn fn) (hD : CorePolyTimeFn fD) :
    CorePolyTimeFn (fun u => cappedPolyClock (fcap u).length (fC u).length (fn u).length (fD u).length) := by
  rcases hcap with ⟨wc⟩
  rcases hn with ⟨wn⟩
  rcases hC with ⟨wC⟩
  have hcap' : CorePolyTimeFn fcap := ⟨wc⟩
  have hn' : CorePolyTimeFn fn := ⟨wn⟩
  have hC' : CorePolyTimeFn fC := ⟨wC⟩
  let step : Bool → Word → Word → Word := fun _ acc u =>
    if acc.length ≤ (fcap u).length then List.replicate (acc.length * ((fn u).length + 1)) true else acc
  have hacc := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hle_ok : CorePolyTimeFn (fun p =>
      [decide ((fstWord (sndWord p)).length ≤ (fcap (sndWord (sndWord p))).length)]) :=
    (core_comp core_unaryLt (core_pair hacc (core_consBit_of (core_comp hcap' hu) true))).of_eq fun p => by simp
  have hmul := core_unaryLenMul hacc (core_consBit_of (core_comp hn' hu) true)
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hle_ok hmul hacc).of_eq fun p => by
      dsimp only [step]
      by_cases h : (fstWord (sndWord p)).length ≤ (fcap (sndWord (sndWord p))).length <;>
        simp [h, List.length_cons]
  have hinit : CorePolyTimeFn (fun u => List.replicate ((fC u).length + 1) true) :=
    (core_unaryLenMul (core_consBit_of hC' true) (core_const [true])).of_eq fun u => by simp
  let kB := max wC.deg (wc.deg + wn.deg)
  let cB := wc.coeff * (wn.coeff + 1) + wC.coeff + 2
  have hloop := core_loopBits_bounded hD hinit hstep
    (fun u acc => acc.length ≤ (fcap u).length * ((fn u).length + 1) + (fC u).length + 1) cB kB
    (fun u => by simp)
    (fun u _ acc hacc => by
      constructor
      · have h1 : 1 ≤ (u.length + 1) ^ kB := Nat.one_le_pow kB _ (Nat.succ_pos _)
        have hfc := wc.toPolyWitness.len_le u
        have hfn := wn.toPolyWitness.len_le u
        have hfC := wC.toPolyWitness.len_le u
        have hfn1 : (fn u).length + 1 ≤ (wn.coeff + 1) * (u.length + 1) ^ wn.deg := by
          have := Nat.one_le_pow wn.deg (u.length + 1) (Nat.succ_pos _)
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hprod : (fcap u).length * ((fn u).length + 1) ≤
            (wc.coeff * (wn.coeff + 1)) * (u.length + 1) ^ kB := by
          have hmul1 := Nat.mul_le_mul hfc hfn1
          have heq : wc.coeff * (u.length + 1) ^ wc.deg * ((wn.coeff + 1) * (u.length + 1) ^ wn.deg) =
              (wc.coeff * (wn.coeff + 1)) * (u.length + 1) ^ (wc.deg + wn.deg) := by
            rw [Nat.pow_add]; ring
          rw [heq] at hmul1
          exact le_trans hmul1 (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
        have hfC' : (fC u).length ≤ wC.coeff * (u.length + 1) ^ kB :=
          le_trans hfC (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
        dsimp only [cB]; simp only [Nat.add_mul]; omega
      · dsimp only [step]
        split_ifs with h
        · rw [List.length_replicate]
          have := Nat.mul_le_mul_right ((fn u).length + 1) h
          omega
        · exact hacc)
  have hfold : ∀ (xs acc u : Word),
      xs.foldl (fun a b => step b a u) acc =
        (List.replicate xs.length true).foldl
          (fun a _ => if a.length ≤ (fcap u).length then List.replicate (a.length * ((fn u).length + 1)) true else a)
          acc := by
    intro xs
    induction xs with
    | nil => intro acc u; rfl
    | cons _ xs ih =>
        intro acc u
        rw [List.foldl_cons, List.length_cons, List.replicate_succ, List.foldl_cons]
        exact ih _ u
  exact hloop.of_eq fun u => hfold (fD u) (List.replicate ((fC u).length + 1) true) u

/-- Bounded `diagQuery` using an explicit unary clock budget `tfBud`. -/
def diagQueryBud (codeW tfBud w : Word) : Word :=
  (evalBMCodeOutput (fstWord (fstWord codeW)) (pairWord codeW w) tfBud.length).getD []

/-- Bounded `diagEval0` using an explicit unary clock budget `tfBud`. -/
def diagEval0Bud (codeW tfBud w : Word) : Bool :=
  (evalBMCodeDecision (fstWord (sndWord (fstWord codeW))) (pairWord codeW w) tfBud.length).getD false

/-- Bounded `diagEval1` using an explicit unary clock budget `tfBud`. -/
def diagEval1Bud (codeW tfBud w : Word) : Bool :=
  (evalBMCodeDecision (sndWord (sndWord (fstWord codeW))) (pairWord codeW w) tfBud.length).getD false

private theorem core_diagQueryBud {fcode ftf fw : Word → Word}
    (hcode : CorePolyTimeFn fcode) (htf : CorePolyTimeFn ftf) (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun u => diagQueryBud (fcode u) (ftf u) (fw u)) := by
  have hev := core_evalBMCodeOutput_of_budget (core_fst_of (core_fst_of hcode)) (core_pair hcode hw) htf
  exact (core_ite (core_isNil_of hev) (core_const []) (core_tailW_of hev)).of_eq fun u => by
    unfold diagQueryBud
    cases evalBMCodeOutput (fstWord (fstWord (fcode u))) (pairWord (fcode u) (fw u)) (ftf u).length with
    | none => rfl
    | some w => rfl

private theorem core_diagEval0Bud {fcode ftf fw : Word → Word}
    (hcode : CorePolyTimeFn fcode) (htf : CorePolyTimeFn ftf) (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun u => [diagEval0Bud (fcode u) (ftf u) (fw u)]) := by
  have hev := core_evalBMCodeDecision_of_budget (core_fst_of (core_snd_of (core_fst_of hcode)))
    (core_pair hcode hw) htf
  exact (core_ite (core_isNil_of hev) (core_const [false]) (core_headBit_of hev)).of_eq fun u => by
    unfold diagEval0Bud
    cases evalBMCodeDecision (fstWord (sndWord (fstWord (fcode u)))) (pairWord (fcode u) (fw u))
        (ftf u).length with
    | none => rfl
    | some b => rfl

private theorem core_diagEval1Bud {fcode ftf fw : Word → Word}
    (hcode : CorePolyTimeFn fcode) (htf : CorePolyTimeFn ftf) (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun u => [diagEval1Bud (fcode u) (ftf u) (fw u)]) := by
  have hev := core_evalBMCodeDecision_of_budget (core_snd_of (core_snd_of (core_fst_of hcode)))
    (core_pair hcode hw) htf
  exact (core_ite (core_isNil_of hev) (core_const [false]) (core_headBit_of hev)).of_eq fun u => by
    unfold diagEval1Bud
    cases evalBMCodeDecision (sndWord (sndWord (fstWord (fcode u)))) (pairWord (fcode u) (fw u))
        (ftf u).length with
    | none => rfl
    | some b => rfl

private def encodeConstHit : Option (Word × Bool) → Word
  | none => []
  | some (w, b) => true :: b :: w

private def scanConstStep (codeW tfBud : Word) (acc : Word) : Word :=
  let w := fstWord acc
  let hit := sndWord acc
  let hit' :=
    if hit.isEmpty then
      let e0 := diagEval0Bud codeW tfBud w
      if e0 == diagEval1Bud codeW tfBud w then true :: e0 :: w else []
    else hit
  pairWord (incFixed w) hit'

private theorem scanConstStep_foldl_spec (codeW : Word) (n k : Nat) (tfBud : Word)
    (htf : tfBud.length = ((fstWord (sndWord codeW)).length + 1) * (n + 1) ^ (sndWord (sndWord codeW)).length) :
    ∀ m : Nat,
      (List.replicate m true).foldl (fun a _ => scanConstStep codeW tfBud a)
        (pairWord (List.replicate k false) []) =
      pairWord (iterFixed k m) (encodeConstHit (scanConstTT codeW n k m))
  | 0 => rfl
  | m + 1 => by
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil,
        scanConstStep_foldl_spec codeW n k tfBud htf m]
      simp only [scanConstStep, scanConstTT, fstWord_pairWord, sndWord_pairWord, iterFixed]
      cases scanConstTT codeW n k m with
      | some hit =>
          rcases hit with ⟨w₀, b₀⟩
          simp [encodeConstHit]
      | none =>
          simp only [encodeConstHit, List.isEmpty_nil, ↓reduceIte]
          have he0 : diagEval0Bud codeW tfBud (iterFixed k m) = diagEval0 codeW n (iterFixed k m) := by
            simp [diagEval0Bud, diagEval0, htf]
          have he1 : diagEval1Bud codeW tfBud (iterFixed k m) = diagEval1 codeW n (iterFixed k m) := by
            simp [diagEval1Bud, diagEval1, htf]
          rw [he0, he1]
          by_cases heq : (diagEval0 codeW n (iterFixed k m) == diagEval1 codeW n (iterFixed k m)) = true
          · simp [heq]
          · simp [heq]

private theorem core_scanConstBud {fcode ftf fidx fpow : Word → Word}
    (hcode : CorePolyTimeFn fcode) (htf : CorePolyTimeFn ftf)
    (hidx : CorePolyTimeFn fidx) (hpow : CorePolyTimeFn fpow) :
    CorePolyTimeFn (fun u =>
      sndWord ((fpow u).foldl (fun a _ => scanConstStep (fcode u) (ftf u) a)
        (pairWord (List.replicate (fidx u).length false) []))) := by
  rcases hidx with ⟨wi⟩
  have hidx' : CorePolyTimeFn fidx := ⟨wi⟩
  let step : Bool → Word → Word → Word := fun _ acc u => scanConstStep (fcode u) (ftf u) acc
  have hacc := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hw := core_fst_of hacc
  have hhit := core_snd_of hacc
  have he0 := core_diagEval0Bud (core_comp hcode hu) (core_comp htf hu) hw
  have he1 := core_diagEval1Bud (core_comp hcode hu) (core_comp htf hu) hw
  have hhit' := core_ite (core_isNil_of hhit)
    (core_iteBool (core_eq he0 he1)
      (core_consBit_of (core_ite he0 (core_consBit_of hw true) (core_consBit_of hw false)) true)
      (core_const []))
    hhit
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pair (core_comp core_incFixed hw) hhit').of_eq fun p => by
      dsimp only [step, scanConstStep]
      cases sndWord (fstWord (sndWord p)) with
      | cons _ _ => rfl
      | nil =>
          by_cases heq : (diagEval0Bud (fcode (sndWord (sndWord p))) (ftf (sndWord (sndWord p)))
              (fstWord (fstWord (sndWord p))) ==
            diagEval1Bud (fcode (sndWord (sndWord p))) (ftf (sndWord (sndWord p)))
              (fstWord (fstWord (sndWord p)))) = true
          · cases h0 : diagEval0Bud (fcode (sndWord (sndWord p))) (ftf (sndWord (sndWord p)))
                (fstWord (fstWord (sndWord p))) <;> simp [h0] at heq ⊢
          · simp [heq]
  have hinit := core_pair (core_comp core_replicateFalse hidx') (core_const [])
  have hloop := core_loopBits_bounded hpow hinit hstep
    (fun u acc => ∃ w hit, acc = pairWord w hit ∧ w.length = (fidx u).length ∧
      hit.length ≤ (fidx u).length + 2)
    (3 * wi.coeff + 4) wi.deg
    (fun u => ⟨List.replicate (fidx u).length false, [], rfl, List.length_replicate, Nat.zero_le _⟩)
    (fun u _ acc ⟨w, hit, hacc, hwl, hhl⟩ => by
      subst hacc
      constructor
      · have hwi := wi.toPolyWitness.len_le u
        have h1 : 1 ≤ (u.length + 1) ^ wi.deg := Nat.one_le_pow wi.deg _ (Nat.succ_pos _)
        rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega
      · dsimp only [step, scanConstStep]
        simp only [fstWord_pairWord, sndWord_pairWord]
        refine ⟨incFixed w, _, rfl, by rw [incFixed_length, hwl], ?_⟩
        cases hit with
        | cons b bs => simpa using hhl
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte]
            split_ifs
            · simp [hwl]
            · exact Nat.zero_le _)
  exact core_snd_of hloop

private def encodeCollInnerHit : Option Word → Word
  | none => []
  | some w => true :: w

private def encodeCollHit : Option (Word × Word) → Word
  | none => []
  | some (w₁, w₂) => true :: pairWord w₁ w₂

private def scanCollInnerStep (codeW tfBud w₁ : Word) (acc : Word) : Word :=
  let w₂ := fstWord acc
  let hit := sndWord acc
  let hit' :=
    if hit.isEmpty then
      if w₁ != w₂ && diagQueryBud codeW tfBud w₁ == diagQueryBud codeW tfBud w₂ then
        true :: w₂
      else []
    else hit
  pairWord (incFixed w₂) hit'

private theorem scanCollInnerStep_foldl_spec (codeW : Word) (n k : Nat) (tfBud w₁ : Word)
    (htf : tfBud.length = ((fstWord (sndWord codeW)).length + 1) * (n + 1) ^ (sndWord (sndWord codeW)).length) :
    ∀ j : Nat,
      (List.replicate j true).foldl (fun a _ => scanCollInnerStep codeW tfBud w₁ a)
        (pairWord (List.replicate k false) []) =
      pairWord (iterFixed k j) (encodeCollInnerHit (scanCollisionInner codeW n k w₁ j))
  | 0 => rfl
  | j + 1 => by
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil,
        scanCollInnerStep_foldl_spec codeW n k tfBud w₁ htf j]
      simp only [scanCollInnerStep, scanCollisionInner, fstWord_pairWord, sndWord_pairWord, iterFixed]
      cases scanCollisionInner codeW n k w₁ j with
      | some w₂ => simp [encodeCollInnerHit]
      | none =>
          simp only [encodeCollInnerHit, List.isEmpty_nil, ↓reduceIte]
          have hq1 : diagQueryBud codeW tfBud w₁ = diagQuery codeW n w₁ := by
            simp [diagQueryBud, diagQuery, htf]
          have hq2 : diagQueryBud codeW tfBud (iterFixed k j) = diagQuery codeW n (iterFixed k j) := by
            simp [diagQueryBud, diagQuery, htf]
          rw [hq1, hq2]
          by_cases hc : (w₁ != iterFixed k j && diagQuery codeW n w₁ == diagQuery codeW n (iterFixed k j)) = true
          · simp [hc]
          · simp [hc]

private theorem core_scanCollInnerBud {fcode ftf fw1 fidx fpow : Word → Word}
    (hcode : CorePolyTimeFn fcode) (htf : CorePolyTimeFn ftf)
    (hw1 : CorePolyTimeFn fw1) (hidx : CorePolyTimeFn fidx) (hpow : CorePolyTimeFn fpow) :
    CorePolyTimeFn (fun u =>
      sndWord ((fpow u).foldl (fun a _ => scanCollInnerStep (fcode u) (ftf u) (fw1 u) a)
        (pairWord (List.replicate (fidx u).length false) []))) := by
  rcases hidx with ⟨wi⟩
  have hidx' : CorePolyTimeFn fidx := ⟨wi⟩
  let step : Bool → Word → Word → Word := fun _ acc u =>
    scanCollInnerStep (fcode u) (ftf u) (fw1 u) acc
  have hacc := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hw2 := core_fst_of hacc
  have hhit := core_snd_of hacc
  have hw1u := core_comp hw1 hu
  have hq1 := core_diagQueryBud (core_comp hcode hu) (core_comp htf hu) hw1u
  have hq2 := core_diagQueryBud (core_comp hcode hu) (core_comp htf hu) hw2
  have hhit' := core_ite (core_isNil_of hhit)
    (core_iteBool (core_eq hw1u hw2) (core_const [])
      (core_iteBool (core_eq hq1 hq2) (core_consBit_of hw2 true) (core_const [])))
    hhit
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pair (core_comp core_incFixed hw2) hhit').of_eq fun p => by
      dsimp only [step, scanCollInnerStep]
      cases sndWord (fstWord (sndWord p)) with
      | cons _ _ => rfl
      | nil =>
          by_cases hne : (fw1 (sndWord (sndWord p)) == fstWord (fstWord (sndWord p))) = true
          · simp [hne, bne]
          · have hne' : (fw1 (sndWord (sndWord p)) != fstWord (fstWord (sndWord p))) = true := by
              simp [bne, hne]
            by_cases hq : (diagQueryBud (fcode (sndWord (sndWord p))) (ftf (sndWord (sndWord p)))
                (fw1 (sndWord (sndWord p))) ==
              diagQueryBud (fcode (sndWord (sndWord p))) (ftf (sndWord (sndWord p)))
                (fstWord (fstWord (sndWord p)))) = true
            · simp [hne, hne', hq]
            · simp [hne, hne', hq]
  have hinit := core_pair (core_comp core_replicateFalse hidx') (core_const [])
  have hloop := core_loopBits_bounded hpow hinit hstep
    (fun u acc => ∃ w₂ hit, acc = pairWord w₂ hit ∧ w₂.length = (fidx u).length ∧
      hit.length ≤ (fidx u).length + 1)
    (3 * wi.coeff + 3) wi.deg
    (fun u => ⟨List.replicate (fidx u).length false, [], rfl, List.length_replicate, Nat.zero_le _⟩)
    (fun u _ acc ⟨w₂, hit, hacc, hwl, hhl⟩ => by
      subst hacc
      constructor
      · have hwi := wi.toPolyWitness.len_le u
        have h1 : 1 ≤ (u.length + 1) ^ wi.deg := Nat.one_le_pow wi.deg _ (Nat.succ_pos _)
        rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega
      · dsimp only [step, scanCollInnerStep]
        simp only [fstWord_pairWord, sndWord_pairWord]
        refine ⟨incFixed w₂, _, rfl, by rw [incFixed_length, hwl], ?_⟩
        cases hit with
        | cons _ _ => simpa using hhl
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte]
            split_ifs
            · simp [hwl]
            · exact Nat.zero_le _)
  exact core_snd_of hloop

private def scanCollOuterStep (codeW tfBud idxW powW : Word) (acc : Word) : Word :=
  let w₁ := fstWord acc
  let hit := sndWord acc
  let hit' :=
    if hit.isEmpty then
      let inner := sndWord (powW.foldl (fun a _ => scanCollInnerStep codeW tfBud w₁ a)
        (pairWord (List.replicate idxW.length false) []))
      if inner.isEmpty then [] else true :: pairWord w₁ inner.tail
    else hit
  pairWord (incFixed w₁) hit'

private theorem scanCollOuterStep_foldl_spec (codeW idxW : Word) (n k : Nat) (tfBud powW : Word)
    (hidx : idxW.length = k) (hpow : powW.length = 2 ^ k)
    (htf : tfBud.length = ((fstWord (sndWord codeW)).length + 1) * (n + 1) ^ (sndWord (sndWord codeW)).length) :
    ∀ i : Nat,
      (List.replicate i true).foldl (fun a _ => scanCollOuterStep codeW tfBud idxW powW a)
        (pairWord (List.replicate k false) []) =
      pairWord (iterFixed k i) (encodeCollHit (scanCollision codeW n k i))
  | 0 => rfl
  | i + 1 => by
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil,
        scanCollOuterStep_foldl_spec codeW idxW n k tfBud powW hidx hpow htf i]
      simp only [scanCollOuterStep, scanCollision, fstWord_pairWord, sndWord_pairWord, iterFixed]
      cases scanCollision codeW n k i with
      | some hit =>
          rcases hit with ⟨w₁, w₂⟩
          simp [encodeCollHit]
      | none =>
          simp only [encodeCollHit, List.isEmpty_nil, ↓reduceIte, hidx]
          have hfold_eq : ∀ (xs acc : Word),
              xs.foldl (fun a _ => scanCollInnerStep codeW tfBud (iterFixed k i) a) acc =
                (List.replicate xs.length true).foldl
                  (fun a _ => scanCollInnerStep codeW tfBud (iterFixed k i) a) acc := by
            intro xs
            induction xs with
            | nil => intro acc; rfl
            | cons _ xs ih =>
                intro acc
                rw [List.foldl_cons, List.length_cons, List.replicate_succ, List.foldl_cons]
                exact ih _
          rw [hfold_eq powW, hpow, scanCollInnerStep_foldl_spec codeW n k tfBud (iterFixed k i) htf (2 ^ k),
            sndWord_pairWord]
          cases scanCollisionInner codeW n k (iterFixed k i) (2 ^ k) with
          | none => simp [encodeCollInnerHit]
          | some w₂ => simp [encodeCollInnerHit]

private theorem core_scanCollBud {fcode ftf fidx fpow : Word → Word}
    (hcode : CorePolyTimeFn fcode) (htf : CorePolyTimeFn ftf)
    (hidx : CorePolyTimeFn fidx) (hpow : CorePolyTimeFn fpow) :
    CorePolyTimeFn (fun u =>
      sndWord ((fpow u).foldl (fun a _ => scanCollOuterStep (fcode u) (ftf u) (fidx u) (fpow u) a)
        (pairWord (List.replicate (fidx u).length false) []))) := by
  rcases hidx with ⟨wi⟩
  have hidx' : CorePolyTimeFn fidx := ⟨wi⟩
  let step : Bool → Word → Word → Word := fun _ acc u =>
    scanCollOuterStep (fcode u) (ftf u) (fidx u) (fpow u) acc
  have hacc := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hw1 := core_fst_of hacc
  have hhit := core_snd_of hacc
  have hinner := core_scanCollInnerBud (core_comp hcode hu) (core_comp htf hu) hw1
    (core_comp hidx' hu) (core_comp hpow hu)
  have hhit' := core_ite (core_isNil_of hhit)
    (core_ite (core_isNil_of hinner) (core_const []) (core_consBit_of (core_pair hw1 (core_tailW_of hinner)) true))
    hhit
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pair (core_comp core_incFixed hw1) hhit').of_eq fun p => by
      dsimp only [step, scanCollOuterStep]
      cases sndWord (fstWord (sndWord p)) with
      | cons _ _ => rfl
      | nil =>
          cases sndWord ((fpow (sndWord (sndWord p))).foldl
              (fun a _ => scanCollInnerStep (fcode (sndWord (sndWord p))) (ftf (sndWord (sndWord p)))
                (fstWord (fstWord (sndWord p))) a)
              (pairWord (List.replicate (fidx (sndWord (sndWord p))).length false) [])) <;> rfl
  have hinit := core_pair (core_comp core_replicateFalse hidx') (core_const [])
  have hloop := core_loopBits_bounded hpow hinit hstep
    (fun u acc => ∃ w₁ hit, acc = pairWord w₁ hit ∧ w₁.length = (fidx u).length ∧
      hit.length ≤ 3 * (fidx u).length + 3)
    (5 * wi.coeff + 5) wi.deg
    (fun u => ⟨List.replicate (fidx u).length false, [], rfl, List.length_replicate, Nat.zero_le _⟩)
    (fun u _ acc ⟨w₁, hit, hacc, hwl, hhl⟩ => by
      subst hacc
      constructor
      · have hwi := wi.toPolyWitness.len_le u
        have h1 : 1 ≤ (u.length + 1) ^ wi.deg := Nat.one_le_pow wi.deg _ (Nat.succ_pos _)
        rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega
      · dsimp only [step, scanCollOuterStep]
        simp only [fstWord_pairWord, sndWord_pairWord]
        refine ⟨incFixed w₁, _, rfl, by rw [incFixed_length, hwl], ?_⟩
        cases hit with
        | cons _ _ => simpa using hhl
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte]
            split_ifs with hne
            · exact Nat.zero_le _
            · have hlen_in : ∀ (xs acc : Word),
                  (∃ w₂ h, acc = pairWord w₂ h ∧ w₂.length = (fidx u).length ∧ h.length ≤ (fidx u).length + 1) →
                  (sndWord (xs.foldl (fun a _ => scanCollInnerStep (fcode u) (ftf u) w₁ a) acc)).length ≤
                    (fidx u).length + 1 := by
                intro xs
                induction xs with
                | nil => intro acc ⟨w₂, h, ha, _, hl⟩; subst ha; simpa using hl
                | cons _ xs ih =>
                    intro acc ⟨w₂, h, ha, h2l, hl⟩
                    subst ha
                    refine ih _ ?_
                    dsimp only [scanCollInnerStep]; simp only [fstWord_pairWord, sndWord_pairWord]
                    refine ⟨incFixed w₂, _, rfl, by rw [incFixed_length, h2l], ?_⟩
                    cases h with
                    | cons _ _ => simpa using hl
                    | nil => split_ifs <;> simp [h2l]
              have hin := hlen_in (fpow u) (pairWord (List.replicate (fidx u).length false) [])
                ⟨List.replicate (fidx u).length false, [], rfl, List.length_replicate, Nat.zero_le _⟩
              simp only [List.length_cons, pairWord_length, hwl]
              cases htail : sndWord ((fpow u).foldl (fun a _ => scanCollInnerStep (fcode u) (ftf u) w₁ a)
                  (pairWord (List.replicate (fidx u).length false) [])) with
              | nil => simp [htail] at hne
              | cons _ tl => rw [htail] at hin; simp at hin ⊢; omega)
  exact core_snd_of hloop

/-- Inner fold step implementing `killFirstAlive` bit-by-bit in `CorePolyTimeFn`. -/
private def killScanStep (tb : PolyBound) (qw : Word) (acc : Word) : Word :=
  let rem := fstWord acc
  let st := sndWord acc
  let p := fstWord st
  let revOut := fstWord (sndWord st)
  let found := sndWord (sndWord st)
  if rem.isEmpty then acc
  else
    let bit := rem.headD false
    if !found.isEmpty || bit then
      pairWord rem.tail (pairWord (incBijective p) (pairWord (bit :: revOut) found))
    else
      let out := encodeOptBool (univSpec p qw (tb.eval qw.length))
      if out.isEmpty then
        pairWord rem.tail (pairWord (incBijective p) (pairWord (false :: revOut) []))
      else
        pairWord rem.tail (pairWord (incBijective p) (pairWord (true :: revOut) out))

private theorem killScanStep_foldl_done (tb : PolyBound) (qw : Word) :
    ∀ (xs rem p revOut found : Word), rem.length = xs.length → found.isEmpty = false →
      xs.foldl (fun a _ => killScanStep tb qw a) (pairWord rem (pairWord p (pairWord revOut found))) =
        pairWord [] (pairWord (Nat.rec p (fun _ ih => incBijective ih) xs.length)
          (pairWord (rem.reverse ++ revOut) found))
  | [], rem, p, revOut, found, hlen, _ => by
      cases rem with
      | nil => rfl
      | cons _ _ => simp at hlen
  | _ :: xs, rem, p, revOut, found, hlen, hf => by
      cases rem with
      | nil => simp at hlen
      | cons b rs =>
          rw [List.foldl_cons]
          have hst : killScanStep tb qw (pairWord (b :: rs) (pairWord p (pairWord revOut found))) =
              pairWord rs (pairWord (incBijective p) (pairWord (b :: revOut) found)) := by
            unfold killScanStep
            simp [hf]
          rw [hst, killScanStep_foldl_done tb qw xs rs (incBijective p) (b :: revOut) found (Nat.succ.inj hlen) hf]
          have hrec : ∀ (m : Nat) (q : Word),
              (Nat.rec (incBijective q) (fun _ ih => incBijective ih) m : Word) =
                incBijective (Nat.rec q (fun _ ih => incBijective ih) m) := by
            intro m
            induction m with
            | zero => intro _; rfl
            | succ m ihm => intro q; exact congrArg incBijective (ihm q)
          simp [List.length_cons, hrec, List.reverse_cons, List.append_assoc]

private theorem killScanStep_foldl_spec (tb : PolyBound) (qw : Word) :
    ∀ (xs rem revOut : Word) (j : Nat), rem.length = xs.length →
      let r := xs.foldl (fun a _ => killScanStep tb qw a)
        (pairWord rem (pairWord (iterBij j) (pairWord revOut [])))
      let kfa := killFirstAlive tb qw j rem
      fstWord (sndWord (sndWord r)) = kfa.1.reverse ++ revOut ∧
      sndWord (sndWord (sndWord r)) = encodeOptBool kfa.2
  | [], rem, revOut, j, hlen => by
      cases rem with
      | nil => simp [killFirstAlive, encodeOptBool]
      | cons _ _ => simp at hlen
  | _ :: xs, rem, revOut, j, hlen => by
      cases rem with
      | nil => simp at hlen
      | cons bit rs =>
          dsimp only
          rw [List.foldl_cons]
          cases bit with
          | true =>
              have hst : killScanStep tb qw (pairWord (true :: rs) (pairWord (iterBij j) (pairWord revOut []))) =
                  pairWord rs (pairWord (iterBij (j + 1)) (pairWord (true :: revOut) [])) := by
                unfold killScanStep; simp [iterBij]
              rw [hst]
              have ih := killScanStep_foldl_spec tb qw xs rs (true :: revOut) (j + 1) (Nat.succ.inj hlen)
              dsimp only at ih
              unfold killFirstAlive
              simp only [↓reduceIte, List.reverse_cons, List.append_assoc, List.singleton_append]
              exact ih
          | false =>
              cases hout : univSpec (iterBij j) qw (tb.eval qw.length) with
              | none =>
                  have hst : killScanStep tb qw (pairWord (false :: rs) (pairWord (iterBij j) (pairWord revOut []))) =
                      pairWord rs (pairWord (iterBij (j + 1)) (pairWord (false :: revOut) [])) := by
                    unfold killScanStep; simp [iterBij, hout, encodeOptBool]
                  rw [hst]
                  have ih := killScanStep_foldl_spec tb qw xs rs (false :: revOut) (j + 1) (Nat.succ.inj hlen)
                  dsimp only at ih
                  unfold killFirstAlive
                  simp only [Bool.false_eq_true, ↓reduceIte, hout, List.reverse_cons, List.append_assoc,
                    List.singleton_append]
                  exact ih
              | some b =>
                  have hst : killScanStep tb qw (pairWord (false :: rs) (pairWord (iterBij j) (pairWord revOut []))) =
                      pairWord rs (pairWord (iterBij (j + 1)) (pairWord (true :: revOut) [b])) := by
                    unfold killScanStep; simp [iterBij, hout, encodeOptBool]
                  rw [hst]
                  rw [killScanStep_foldl_done tb qw xs rs (iterBij (j + 1)) (true :: revOut) [b]
                    (Nat.succ.inj hlen) rfl]
                  unfold killFirstAlive
                  simp [hout, encodeOptBool, List.reverse_cons, List.append_assoc]

private theorem core_killFirstAlive (tb : PolyBound) {fqw fkil : Word → Word}
    (hqw : CorePolyTimeFn fqw) (hkil : CorePolyTimeFn fkil) :
    CorePolyTimeFn (fun u =>
      let kfa := killFirstAlive tb (fqw u) 0 (fkil u)
      pairWord kfa.1 (encodeOptBool kfa.2)) := by
  rcases hkil with ⟨wk⟩
  have hkil' : CorePolyTimeFn fkil := ⟨wk⟩
  let step : Bool → Word → Word → Word := fun _ acc u => killScanStep tb (fqw u) acc
  have hacc := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hrem := core_fst_of hacc
  have hst := core_snd_of hacc
  have hp := core_fst_of hst
  have hrev := core_fst_of (core_snd_of hst)
  have hfound := core_snd_of (core_snd_of hst)
  have hqwu := core_comp hqw hu
  have hbud : CorePolyTimeFn (fun p => List.replicate (tb.eval (fqw (sndWord (sndWord p))).length) true) :=
    (core_polyBudget_of (core_const (List.replicate tb.coeff true)) hqwu (tb.deg + 1)).of_eq fun p => by
      simp [PolyBound.eval, List.length_replicate]
  have hev : CorePolyTimeFn (fun p =>
      encodeOptBool (univSpec (fstWord (sndWord (fstWord (sndWord p))))
        (fqw (sndWord (sndWord p))) (tb.eval (fqw (sndWord (sndWord p))).length))) :=
    (core_univSpec_of_budget hp hqwu hbud).of_eq fun p => by simp [List.length_replicate]
  have hincP := core_comp core_incBijective hp
  have hbit := core_headBit_of hrem
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_ite (core_isNil_of hfound)
        (core_ite hbit
          (core_pair (core_tailW_of hrem) (core_pair hincP (core_pair (core_consBit_of hrev true) hfound)))
          (core_ite (core_isNil_of hev)
            (core_pair (core_tailW_of hrem) (core_pair hincP (core_pair (core_consBit_of hrev false) (core_const []))))
            (core_pair (core_tailW_of hrem) (core_pair hincP (core_pair (core_consBit_of hrev true) hev)))))
        (core_pair (core_tailW_of hrem)
          (core_pair hincP
            (core_pair (core_ite hbit (core_consBit_of hrev true) (core_consBit_of hrev false)) hfound))))).of_eq
      fun p => by
        dsimp only [step, killScanStep]
        cases fstWord (fstWord (sndWord p)) with
        | nil => rfl
        | cons bit _ =>
            cases sndWord (sndWord (sndWord (fstWord (sndWord p)))) with
            | cons _ _ => cases bit <;> rfl
            | nil =>
                cases bit with
                | true => rfl
                | false =>
                    cases univSpec (fstWord (sndWord (fstWord (sndWord p))))
                        (fqw (sndWord (sndWord p))) (tb.eval (fqw (sndWord (sndWord p))).length) with
                    | none => rfl
                    | some _ => rfl
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ rem p revOut found,
      acc = pairWord rem (pairWord p (pairWord revOut found)) ∧
      rem.length + revOut.length = (fkil u).length ∧
      p.length ≤ revOut.length ∧ found.length ≤ 1
  have hinit := core_pair hkil' (core_pair (core_const []) (core_pair (core_const []) (core_const [])))
  have hloop := core_loopBits_bounded hkil' hinit hstep Inv (6 * wk.coeff + 10) wk.deg
    (fun u => ⟨fkil u, [], [], [], rfl, Nat.add_zero _, Nat.le_refl 0, Nat.zero_le 1⟩)
    (fun u _ acc ⟨rem, p, revOut, found, hacc, hlen, hpl, hfl⟩ => by
      subst hacc
      constructor
      · have hwk := wk.toPolyWitness.len_le u
        have h1 : 1 ≤ (u.length + 1) ^ wk.deg := Nat.one_le_pow wk.deg _ (Nat.succ_pos _)
        simp only [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega
      · cases rem with
        | nil => exact ⟨[], p, revOut, found, by simp [step, killScanStep], hlen, hpl, hfl⟩
        | cons bit rs =>
            have hinc := incBijective_length_le p
            cases found with
            | cons f fs =>
                refine ⟨rs, incBijective p, bit :: revOut, f :: fs, ?_, by simp at hlen ⊢; omega,
                  by simp; omega, hfl⟩
                simp [step, killScanStep]
            | nil =>
                cases bit with
                | true =>
                    refine ⟨rs, incBijective p, true :: revOut, [], ?_, by simp at hlen ⊢; omega,
                      by simp; omega, Nat.zero_le 1⟩
                    simp [step, killScanStep]
                | false =>
                    cases hout : univSpec p (fqw u) (tb.eval (fqw u).length) with
                    | none =>
                        refine ⟨rs, incBijective p, false :: revOut, [], ?_, by simp at hlen ⊢; omega,
                          by simp; omega, Nat.zero_le 1⟩
                        simp [step, killScanStep, hout, encodeOptBool]
                    | some b =>
                        refine ⟨rs, incBijective p, true :: revOut, [b], ?_, by simp at hlen ⊢; omega,
                          by simp; omega, Nat.le_refl 1⟩
                        simp [step, killScanStep, hout, encodeOptBool])
  have hres := core_pair (core_comp core_reverse_word (core_fst_of (core_snd_of (core_snd_of hloop))))
    (core_snd_of (core_snd_of (core_snd_of hloop)))
  exact hres.of_eq fun u => by
    have hsp := killScanStep_foldl_spec tb (fqw u) (fkil u) (fkil u) [] 0 rfl
    dsimp only [iterBij] at hsp
    change pairWord ((fstWord (sndWord (sndWord ((fkil u).foldl (fun a _ => killScanStep tb (fqw u) a)
        (pairWord (fkil u) (pairWord [] (pairWord [] []))))))).reverse)
      (sndWord (sndWord (sndWord ((fkil u).foldl (fun a _ => killScanStep tb (fqw u) a)
        (pairWord (fkil u) (pairWord [] (pairWord [] []))))))) = _
    rw [hsp.1, hsp.2, List.append_nil, List.reverse_reverse]

private def greedyOuterStep (tb : PolyBound) (codeW idxW tfBud : Word) (acc : Word) : Word :=
  let w := fstWord acc
  let kil := fstWord (sndWord acc)
  let ans := sndWord (sndWord acc)
  let qw := diagQueryBud codeW tfBud w
  let e0 := diagEval0Bud codeW tfBud w
  if idxW.length - 1 ≤ qw.length then
    let kfa := killFirstAlive tb qw 0 kil
    let ans' :=
      if w == idxW then
        match kfa.2 with
        | some b => [(!b) ^^ e0]
        | none => [false]
      else ans
    pairWord (incFixed w) (pairWord kfa.1 ans')
  else
    let ans' := if w == idxW then [false] else ans
    pairWord (incFixed w) (pairWord kil ans')

private theorem killFirstAlive_length (tb : PolyBound) (qw : Word) :
    ∀ (j : Nat) (kil : Word), (killFirstAlive tb qw j kil).1.length = kil.length
  | _, [] => rfl
  | j, true :: rest => by
      simp [killFirstAlive, killFirstAlive_length tb qw (j + 1) rest]
  | j, false :: rest => by
      unfold killFirstAlive
      cases univSpec (iterBij j) qw (tb.eval qw.length) with
      | some _ => simp
      | none => simp [killFirstAlive_length tb qw (j + 1) rest]

private theorem greedyOuterStep_foldl_spec (tb : PolyBound) (codeW idxW tfBud : Word) (n k : Nat)
    (hidx : idxW.length = k)
    (htf : tfBud.length = ((fstWord (sndWord codeW)).length + 1) * (n + 1) ^ (sndWord (sndWord codeW)).length) :
    ∀ m : Nat,
      (List.replicate m true).foldl (fun a _ => greedyOuterStep tb codeW idxW tfBud a)
        (pairWord (List.replicate k false) (pairWord (List.replicate (2 ^ (k - 1) - 1) false) [])) =
      let g := greedyStageRun tb codeW idxW n k m
      pairWord (iterFixed k m) (pairWord g.1 (encodeOptBool g.2))
  | 0 => rfl
  | m + 1 => by
      dsimp only
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil,
        greedyOuterStep_foldl_spec tb codeW idxW tfBud n k hidx htf m]
      simp only [greedyOuterStep, greedyStageRun, fstWord_pairWord, sndWord_pairWord, iterFixed, hidx]
      have hq : diagQueryBud codeW tfBud (iterFixed k m) = diagQuery codeW n (iterFixed k m) := by
        simp [diagQueryBud, diagQuery, htf]
      have he0 : diagEval0Bud codeW tfBud (iterFixed k m) = diagEval0 codeW n (iterFixed k m) := by
        simp [diagEval0Bud, diagEval0, htf]
      rw [hq, he0]
      by_cases hlen : k - 1 ≤ (diagQuery codeW n (iterFixed k m)).length
      · simp only [hlen, ↓reduceIte]
        by_cases hw : (iterFixed k m == idxW) = true
        · simp only [hw, ↓reduceIte]
          cases (killFirstAlive tb (diagQuery codeW n (iterFixed k m)) 0
              (greedyStageRun tb codeW idxW n k m).1).2 <;> rfl
        · simp [hw]
      · simp only [hlen, ↓reduceIte]
        by_cases hw : (iterFixed k m == idxW) = true <;> simp [hw, encodeOptBool]

private theorem core_greedyOuter (tb : PolyBound) {fcode fidx ftf fpow fkil0 : Word → Word}
    (hcode : CorePolyTimeFn fcode) (hidx : CorePolyTimeFn fidx)
    (htf : CorePolyTimeFn ftf) (hpow : CorePolyTimeFn fpow) (hkil0 : CorePolyTimeFn fkil0) :
    CorePolyTimeFn (fun u =>
      let res := (fpow u).foldl (fun a _ => greedyOuterStep tb (fcode u) (fidx u) (ftf u) a)
        (pairWord (List.replicate (fidx u).length false) (pairWord (fkil0 u) []))
      [(sndWord (sndWord res)).headD false]) := by
  rcases hidx with ⟨wi⟩
  rcases hkil0 with ⟨wk⟩
  have hidx' : CorePolyTimeFn fidx := ⟨wi⟩
  have hkil0' : CorePolyTimeFn fkil0 := ⟨wk⟩
  let step : Bool → Word → Word → Word := fun _ acc u =>
    greedyOuterStep tb (fcode u) (fidx u) (ftf u) acc
  have hacc := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hw := core_fst_of hacc
  have hkil := core_fst_of (core_snd_of hacc)
  have hans := core_snd_of (core_snd_of hacc)
  have hidxu := core_comp hidx' hu
  have hqw := core_diagQueryBud (core_comp hcode hu) (core_comp htf hu) hw
  have he0 := core_diagEval0Bud (core_comp hcode hu) (core_comp htf hu) hw
  have hkfa := core_killFirstAlive tb hqw hkil
  have hkfa1 := core_fst_of hkfa
  have hkfa2 := core_snd_of hkfa
  have hlen_ok : CorePolyTimeFn (fun p =>
      [decide ((fidx (sndWord (sndWord p))).length - 1 ≤
        (diagQueryBud (fcode (sndWord (sndWord p))) (ftf (sndWord (sndWord p)))
          (fstWord (fstWord (sndWord p)))).length)]) :=
    (core_comp core_unaryLt (core_pair (core_tailW_of hidxu) (core_consBit_of hqw true))).of_eq fun p => by
      simp [List.length_tail]
  have hnot_xor :=
    core_ite hkfa2 (core_ite he0 (core_const [true]) (core_const [false]))
      (core_ite he0 (core_const [false]) (core_const [true]))
  have hans_long := core_iteBool (core_eq hw hidxu)
    (core_ite (core_isNil_of hkfa2) (core_const [false]) hnot_xor)
    hans
  have hans_short := core_iteBool (core_eq hw hidxu) (core_const [false]) hans
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hlen_ok
      (core_pair (core_comp core_incFixed hw) (core_pair hkfa1 hans_long))
      (core_pair (core_comp core_incFixed hw) (core_pair hkil hans_short))).of_eq fun p => by
        dsimp only [step, greedyOuterStep]
        by_cases hl : (fidx (sndWord (sndWord p))).length - 1 ≤
            (diagQueryBud (fcode (sndWord (sndWord p))) (ftf (sndWord (sndWord p)))
              (fstWord (fstWord (sndWord p)))).length
        · simp only [hl, decide_true, ↓reduceIte]
          by_cases hw_eq : (fstWord (fstWord (sndWord p)) == fidx (sndWord (sndWord p))) = true
          · simp only [hw_eq, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
            cases (killFirstAlive tb (diagQueryBud (fcode (sndWord (sndWord p))) (ftf (sndWord (sndWord p)))
                (fstWord (fstWord (sndWord p)))) 0 (fstWord (sndWord (fstWord (sndWord p))))).2 with
            | none => rfl
            | some b =>
                cases b <;>
                  cases diagEval0Bud (fcode (sndWord (sndWord p))) (ftf (sndWord (sndWord p)))
                    (fstWord (fstWord (sndWord p))) <;> rfl
          · simp [hw_eq]
        · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte]
  let kB := max wi.deg wk.deg
  let cB := 2 * wi.coeff + 2 * wk.coeff + 5
  have hinit := core_pair (core_comp core_replicateFalse hidx') (core_pair hkil0' (core_const []))
  have hloop := core_loopBits_bounded hpow hinit hstep
    (fun u acc => ∃ w kil ans, acc = pairWord w (pairWord kil ans) ∧
      w.length = (fidx u).length ∧ kil.length = (fkil0 u).length ∧ ans.length ≤ 1)
    cB kB
    (fun u => ⟨List.replicate (fidx u).length false, fkil0 u, [], rfl, List.length_replicate, rfl, Nat.zero_le 1⟩)
    (fun u _ acc ⟨w, kil, ans, hacc, hwl, hkl, hal⟩ => by
      subst hacc
      constructor
      · have hwi : (fidx u).length ≤ wi.coeff * (u.length + 1) ^ kB :=
          (wi.toPolyWitness.len_le u).trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
        have hwk : (fkil0 u).length ≤ wk.coeff * (u.length + 1) ^ kB :=
          (wk.toPolyWitness.len_le u).trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
        have h1 : 1 ≤ (u.length + 1) ^ kB := Nat.one_le_pow kB _ (Nat.succ_pos _)
        simp only [pairWord_length]; dsimp only [cB]; simp only [Nat.add_mul, Nat.mul_assoc]; omega
      · dsimp only [step, greedyOuterStep]
        simp only [fstWord_pairWord, sndWord_pairWord]
        by_cases hl : (fidx u).length - 1 ≤ (diagQueryBud (fcode u) (ftf u) w).length
        · simp only [hl, ↓reduceIte]
          refine ⟨incFixed w, (killFirstAlive tb (diagQueryBud (fcode u) (ftf u) w) 0 kil).1, _, rfl,
            by rw [incFixed_length, hwl], by rw [killFirstAlive_length, hkl], ?_⟩
          by_cases hw_eq : (w == fidx u) = true
          · simp only [hw_eq, ↓reduceIte]
            cases (killFirstAlive tb (diagQueryBud (fcode u) (ftf u) w) 0 kil).2 <;> simp
          · simp only [hw_eq, Bool.false_eq_true, ↓reduceIte]; exact hal
        · simp only [hl, ↓reduceIte]
          refine ⟨incFixed w, kil, _, rfl, by rw [incFixed_length, hwl], hkl, ?_⟩
          by_cases hw_eq : (w == fidx u) = true
          · simp [hw_eq]
          · simp only [hw_eq, Bool.false_eq_true, ↓reduceIte]; exact hal)
  have hans_out := core_snd_of (core_snd_of hloop)
  exact (core_ite (core_isNil_of hans_out) (core_const [false]) (core_headBit_of hans_out)).of_eq fun u => by
    change (let out := sndWord (sndWord ((fpow u).foldl (fun a _ => greedyOuterStep tb (fcode u) (fidx u) (ftf u) a)
        (pairWord (List.replicate (fidx u).length false) (pairWord (fkil0 u) []))));
      if ([out.isEmpty].head? == some true) then [false]
      else match out with | [] => [] | b :: _ => [b]) = _
    dsimp only
    cases sndWord (sndWord ((fpow u).foldl (fun a _ => greedyOuterStep tb (fcode u) (fidx u) (ftf u) a)
        (pairWord (List.replicate (fidx u).length false) (pairWord (fkil0 u) [])))) with
    | nil => rfl
    | cons _ _ => rfl

/-- The diagonal language `fk96ExpDiagLang tb` belongs to `BFTNonrelativizingMAExpCore.InBM_EXP`. -/
theorem fk96ExpDiagLang_inBM_EXP (tb : PolyBound) :
    BFTNonrelativizingMAExpCore.InBM_EXP (fk96ExpDiagLang tb) := by
  refine inBM_EXP_of_padLang_inP (c := 4) (d := 2) ?_
  rw [← inBM_P_iff_satInP, inBM_P_iff_corePolyTimeFn_singleton]
  -- On input `u`, check `isPairWord u` and `sndWord u == cappedPow2False (sndWord u).length (4 * (|z|+1)^2)`.
  have hz := core_fst
  have hpad := core_snd
  have hexp_n : CorePolyTimeFn (fun u => List.replicate (4 * ((fstWord u).length + 1) ^ 2) true) :=
    (core_polyBudget_of (core_const (List.replicate 3 true)) hz 2).of_eq fun u => by rfl
  have hpad_exp := core_cappedPow2False hpad hexp_n
  have hpad_ok := core_eq hpad hpad_exp
  have hcode := core_fst_of hz
  have hidx := core_snd_of hz
  have hge2 : CorePolyTimeFn (fun u => [decide (2 ≤ (sndWord (fstWord u)).length)]) :=
    (core_comp core_unaryLt (core_pair (core_const [true]) hidx)).of_eq fun u => by simp
  have hpow2k := core_cappedPow2False hpad hidx
  have hkil0 := core_tailW_of (core_cappedPow2False hpad (core_tailW_of hidx))
  have htf := core_cappedPolyClock hpad (core_fst_of (core_snd_of hcode)) hz (core_snd_of (core_snd_of hcode))
  have hc1 := core_scanConstBud hcode htf hidx hpow2k
  have hc2 := core_scanCollBud hcode htf hidx hpow2k
  have hc3 := core_greedyOuter tb hcode hidx htf hpow2k hkil0
  have he0_w1 := core_diagEval0Bud hcode htf (core_fst_of (core_tailW_of hc2))
  have he0_w2 := core_diagEval0Bud hcode htf (core_snd_of (core_tailW_of hc2))
  have hphase2 := core_iteBool (core_eq hidx (core_fst_of (core_tailW_of hc2))) he0_w1
    (core_iteBool (core_eq hidx (core_snd_of (core_tailW_of hc2)))
      (core_ite he0_w2 (core_const [false]) (core_const [true]))
      (core_const [false]))
  have hphase1 := core_iteBool (core_eq hidx (core_tailW_of (core_tailW_of hc1)))
    (core_ite (core_headBit_of (core_tailW_of hc1)) (core_const [false]) (core_const [true]))
    (core_const [false])
  have hstage := core_ite (core_isNil_of hc1)
    (core_ite (core_isNil_of hc2) hc3 hphase2)
    hphase1
  have hz_pair : CorePolyTimeFn (fun u => [isPairWord (fstWord u)]) :=
    core_comp core_isPairWord hz
  have hfull := core_iteBool core_isPairWord
    (core_iteBool hpad_ok
      (core_iteBool hz_pair
        (core_iteBool hge2 hstage (core_const [false]))
        (core_const [false]))
      (core_const [false]))
    (core_const [false])
  refine hfull.of_eq fun u => ?_
  unfold padLang
  cases hu : BFTNonrelativizingMAExpCore.unpairWord u with
  | none =>
      have hip : isPairWord u = false := by
        cases h' : isPairWord u with
        | false => rfl
        | true =>
            have heq : pairWord (fstWord u) (sndWord u) = u := by simpa [isPairWord] using h'
            have hbm : u = BFTNonrelativizingMAExpCore.pairWord (fstWord u) (sndWord u) := by
              rw [BFTNonrelativizingMAExpCore.pairWord_eq_heytingPair]; exact heq.symm
            rw [hbm, BFTNonrelativizingMAExpCore.unpairWord_pairWord] at hu; cases hu
      simp [hip]
  | some p =>
      rcases p with ⟨z, pad⟩
      have heq : u = pairWord z pad := by
        have h1 := (BFTNonrelativizingMAExpCore.unpairWord_eq_some_iff u z pad).mp hu
        rwa [BFTNonrelativizingMAExpCore.pairWord_eq_heytingPair] at h1
      subst heq
      simp only [isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord, List.length_replicate]
      by_cases hgood : pad.all (fun b => !b) = true ∧ pad.length = 2 ^ (4 * (z.length + 1) ^ 2)
      · rcases hgood with ⟨hall, hplen⟩
        have hpad_rep : pad = List.replicate (2 ^ (4 * (z.length + 1) ^ 2)) false := by
          rw [← hplen]
          exact List.eq_replicate_iff.mpr ⟨rfl, fun b hb => by
            have := (List.all_eq_true.mp hall) b hb; cases b <;> simp at this ⊢⟩
        have hcp2 : cappedPow2False pad.length (4 * (z.length + 1) ^ 2) = pad := by
          rw [cappedPow2False_exact pad.length (4 * (z.length + 1) ^ 2) (by omega), hpad_rep]
        have hrhs_cond : (pad.all (fun b => !b) && decide (pad.length = 2 ^ (4 * (z.length + 1) ^ 2))) = true := by
          simp [hall, hplen]
        rw [hrhs_cond, Bool.true_and, hcp2]
        simp only [beq_self_eq_true, ↓reduceIte]
        unfold fk96ExpDiagLang
        by_cases hzpair : isPairWord z = true
        · simp only [hzpair, ↓reduceIte]
          set codeW := fstWord z
          set idxW := sndWord z
          by_cases hk2 : 2 ≤ idxW.length
          · simp only [hk2, decide_true, ↓reduceIte]
            have hcode_le : codeW.length ≤ z.length := fstWord_length_le z
            have hidx_le : idxW.length ≤ z.length := sndWord_length_le z
            have hC_le : (fstWord (sndWord codeW)).length ≤ z.length :=
              le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) hcode_le)
            have hD_le : (sndWord (sndWord codeW)).length ≤ z.length :=
              le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) hcode_le)
            have h2k_le : 2 ^ idxW.length ≤ pad.length := by
              rw [hplen]; exact two_pow_k_le_exp_pad hidx_le
            have h2km1_le : 2 ^ (idxW.length - 1) ≤ pad.length :=
              le_trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)) h2k_le
            have htf_le : ((fstWord (sndWord codeW)).length + 1) *
                (z.length + 1) ^ (sndWord (sndWord codeW)).length ≤ pad.length := by
              rw [hplen]; exact stage_clock_le_exp_pad hC_le hD_le
            have hpow2k_eq : cappedPow2False pad.length idxW.length =
                List.replicate (2 ^ idxW.length) false :=
              cappedPow2False_exact pad.length idxW.length h2k_le
            have hkil0_eq : (cappedPow2False pad.length idxW.tail.length).tail =
                List.replicate (2 ^ (idxW.length - 1) - 1) false := by
              rw [List.length_tail, cappedPow2False_exact pad.length (idxW.length - 1) h2km1_le]
              cases h2p : 2 ^ (idxW.length - 1) with
              | zero => exact absurd h2p (Nat.ne_of_gt (Nat.pow_pos (by omega)))
              | succ m => simp [List.replicate_succ]
            have htf_eq : cappedPolyClock pad.length (fstWord (sndWord codeW)).length z.length
                (sndWord (sndWord codeW)).length =
                List.replicate (((fstWord (sndWord codeW)).length + 1) *
                  (z.length + 1) ^ (sndWord (sndWord codeW)).length) true :=
              cappedPolyClock_exact pad.length _ z.length _ htf_le
            have htf_len : (cappedPolyClock pad.length (fstWord (sndWord codeW)).length z.length
                (sndWord (sndWord codeW)).length).length =
                ((fstWord (sndWord codeW)).length + 1) *
                  (z.length + 1) ^ (sndWord (sndWord codeW)).length := by
              rw [htf_eq, List.length_replicate]
            have hfold_len_indep : ∀ {α : Type} (f : α → α) (xs : Word) (a₀ : α),
                xs.foldl (fun a _ => f a) a₀ = (List.replicate xs.length true).foldl (fun a _ => f a) a₀ := by
              intro α f xs
              induction xs with
              | nil => intro _; rfl
              | cons _ xs ih =>
                  intro a₀; rw [List.foldl_cons, List.length_cons, List.replicate_succ, List.foldl_cons]; exact ih _
            have hsc1 : sndWord ((cappedPow2False pad.length idxW.length).foldl
                (fun a _ => scanConstStep codeW (cappedPolyClock pad.length (fstWord (sndWord codeW)).length
                  z.length (sndWord (sndWord codeW)).length) a)
                (pairWord (List.replicate idxW.length false) [])) =
                encodeConstHit (scanConstTT codeW z.length idxW.length (2 ^ idxW.length)) := by
              rw [hfold_len_indep, hpow2k_eq, List.length_replicate,
                scanConstStep_foldl_spec codeW z.length idxW.length _ htf_len (2 ^ idxW.length),
                sndWord_pairWord]
            have hsc2 : sndWord ((cappedPow2False pad.length idxW.length).foldl
                (fun a _ => scanCollOuterStep codeW (cappedPolyClock pad.length (fstWord (sndWord codeW)).length
                  z.length (sndWord (sndWord codeW)).length) idxW (cappedPow2False pad.length idxW.length) a)
                (pairWord (List.replicate idxW.length false) [])) =
                encodeCollHit (scanCollision codeW z.length idxW.length (2 ^ idxW.length)) := by
              rw [hfold_len_indep, hpow2k_eq, List.length_replicate,
                scanCollOuterStep_foldl_spec codeW idxW z.length idxW.length _
                  (List.replicate (2 ^ idxW.length) false) rfl List.length_replicate htf_len (2 ^ idxW.length),
                sndWord_pairWord]
            have hsc3 : (sndWord (sndWord ((cappedPow2False pad.length idxW.length).foldl
                (fun a _ => greedyOuterStep tb codeW idxW
                  (cappedPolyClock pad.length (fstWord (sndWord codeW)).length z.length
                    (sndWord (sndWord codeW)).length) a)
                (pairWord (List.replicate idxW.length false)
                  (pairWord (cappedPow2False pad.length idxW.tail.length).tail []))))).headD false =
                (greedyStageRun tb codeW idxW z.length idxW.length (2 ^ idxW.length)).2.getD false := by
              rw [hfold_len_indep, hpow2k_eq, List.length_replicate, hkil0_eq,
                greedyOuterStep_foldl_spec tb codeW idxW _ z.length idxW.length rfl htf_len (2 ^ idxW.length),
                sndWord_pairWord, sndWord_pairWord]
              cases (greedyStageRun tb codeW idxW z.length idxW.length (2 ^ idxW.length)).2 <;> rfl
            unfold fk96StageDecide
            rw [hsc1, hsc2, hsc3]
            cases h1 : scanConstTT codeW z.length idxW.length (2 ^ idxW.length) with
            | some hit =>
                rcases hit with ⟨w₀, b₀⟩
                simp only [encodeConstHit, List.isEmpty_cons, List.tail_cons, List.head?_cons,
                  show (some false == some true) = false by rfl, Bool.false_eq_true, ↓reduceIte]
                by_cases hw : (idxW == w₀) = true
                · cases b₀ <;> simp [hw]
                · simp [hw]
            | none =>
                simp only [encodeConstHit, List.isEmpty_nil, List.head?_cons, beq_self_eq_true, ↓reduceIte]
                cases h2 : scanCollision codeW z.length idxW.length (2 ^ idxW.length) with
                | some hit =>
                    rcases hit with ⟨w₁, w₂⟩
                    have he01 : diagEval0Bud codeW (cappedPolyClock pad.length (fstWord (sndWord codeW)).length
                        z.length (sndWord (sndWord codeW)).length) w₁ = diagEval0 codeW z.length w₁ := by
                      simp [diagEval0Bud, diagEval0, htf_len]
                    have he02 : diagEval0Bud codeW (cappedPolyClock pad.length (fstWord (sndWord codeW)).length
                        z.length (sndWord (sndWord codeW)).length) w₂ = diagEval0 codeW z.length w₂ := by
                      simp [diagEval0Bud, diagEval0, htf_len]
                    simp only [encodeCollHit, List.isEmpty_cons, List.tail_cons, fstWord_pairWord,
                      sndWord_pairWord, show (some false == some true) = false by rfl,
                      Bool.false_eq_true, ↓reduceIte, he01, he02]
                    by_cases hw1 : (idxW == w₁) = true
                    · simp [hw1]
                    · by_cases hw2 : (idxW == w₂) = true
                      · cases diagEval0 codeW z.length w₂ <;> simp [hw1, hw2]
                      · simp [hw1, hw2]
                | none =>
                    simp [encodeCollHit]
          · simp [hk2]
        · simp [hzpair]
      · have hnot : (pad == cappedPow2False pad.length (4 * (z.length + 1) ^ 2)) = false := by
          cases hbe_b : (pad == cappedPow2False pad.length (4 * (z.length + 1) ^ 2)) with
          | false => rfl
          | true =>
              have hbe : pad = cappedPow2False pad.length (4 * (z.length + 1) ^ 2) := beq_iff_eq.mp hbe_b
              have h_all_false : ∀ (cap n : Nat), (cappedPow2False cap n).all (fun b => !b) = true := by
                intro cap n
                induction n with
                | zero => rfl
                | succ n ih =>
                    unfold cappedPow2False
                    rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
                    change (if (cappedPow2False cap n).length ≤ cap then
                      cappedPow2False cap n ++ cappedPow2False cap n else cappedPow2False cap n).all
                      (fun b => !b) = true
                    split_ifs
                    · simp [List.all_append, ih]
                    · exact ih
              have hall : pad.all (fun b => !b) = true := hbe ▸ h_all_false pad.length (4 * (z.length + 1) ^ 2)
              have hlen_ge : pad.length = 2 ^ (4 * (z.length + 1) ^ 2) := by
                by_cases hle : 2 ^ (4 * (z.length + 1) ^ 2) ≤ pad.length
                · have hcp := cappedPow2False_exact pad.length (4 * (z.length + 1) ^ 2) hle
                  rw [hcp] at hbe
                  have := congrArg List.length hbe
                  simpa using this
                · have hlt : pad.length < 2 ^ (4 * (z.length + 1) ^ 2) := Nat.lt_of_not_le hle
                  have hgrow : ∀ (cap n : Nat), cap < 2 ^ n → cap < (cappedPow2False cap n).length := by
                    intro cap n
                    induction n with
                    | zero => intro h; simp [cappedPow2False]; omega
                    | succ n ih =>
                        intro hlt'
                        unfold cappedPow2False
                        rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
                        change cap < (if (cappedPow2False cap n).length ≤ cap then
                          cappedPow2False cap n ++ cappedPow2False cap n else cappedPow2False cap n).length
                        by_cases h1 : 2 ^ n ≤ cap
                        · rw [cappedPow2False_exact cap n h1, List.length_replicate]
                          simp only [h1, ↓reduceIte, List.length_append, List.length_replicate]
                          rw [Nat.pow_succ, Nat.mul_two] at hlt'; omega
                        · have hgt := ih (Nat.lt_of_not_le h1)
                          split_ifs with h2
                          · omega
                          · exact hgt
                  have hcontra := hgrow pad.length (4 * (z.length + 1) ^ 2) hlt
                  rw [← hbe] at hcontra
                  omega
              exact absurd ⟨hall, hlen_ge⟩ hgood
        have hbad : (pad.all (fun b => !b) && decide (pad.length = 2 ^ (4 * (z.length + 1) ^ 2)) &&
            fk96ExpDiagLang tb z) = false := by
          cases ha : pad.all (fun b => !b) with
          | false => rfl
          | true =>
              by_cases hl : pad.length = 2 ^ (4 * (z.length + 1) ^ 2)
              · exact absurd ⟨ha, hl⟩ hgood
              · simp [hl]
        rw [hnot, hbad]
        rfl

/-! ### Subsection 4.2: Pigeonhole Elimination and Unconditional `EXP`-Hard Instance Complexity -/

private theorem scanConstTT_some_spec {codeW : Word} {n k m : Nat} {w₀ : Word} {b₀ : Bool}
    (h : scanConstTT codeW n k m = some (w₀, b₀)) :
    ∃ i < m, w₀ = iterFixed k i ∧ diagEval0 codeW n w₀ = b₀ ∧ diagEval1 codeW n w₀ = b₀ := by
  induction m with
  | zero => simp [scanConstTT] at h
  | succ m ih =>
      unfold scanConstTT at h
      cases hprev : scanConstTT codeW n k m with
      | some hit =>
          rw [hprev] at h
          injection h with heq
          subst heq
          obtain ⟨i, hi, hw, h0, h1⟩ := ih hprev
          exact ⟨i, Nat.lt_succ_of_lt hi, hw, h0, h1⟩
      | none =>
          rw [hprev] at h
          dsimp only at h
          split_ifs at h with heq
          injection h with hp
          have hw : iterFixed k m = w₀ := (Prod.mk.inj hp).1
          have hb : diagEval0 codeW n (iterFixed k m) = b₀ := (Prod.mk.inj hp).2
          subst hw hb
          exact ⟨m, Nat.lt_succ_self m, rfl, rfl, (beq_iff_eq.mp heq).symm⟩

private theorem scanConstTT_none_spec {codeW : Word} {n k m : Nat}
    (h : scanConstTT codeW n k m = none) :
    ∀ i < m, diagEval0 codeW n (iterFixed k i) ≠ diagEval1 codeW n (iterFixed k i) := by
  induction m with
  | zero => intro _ hi; omega
  | succ m ih =>
      unfold scanConstTT at h
      cases hprev : scanConstTT codeW n k m with
      | some hit => rw [hprev] at h; cases h
      | none =>
          rw [hprev] at h
          dsimp only at h
          have hne : diagEval0 codeW n (iterFixed k m) ≠ diagEval1 codeW n (iterFixed k m) := by
            intro heq; simp [heq] at h
          intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact ih hprev i hlt
          · exact hne

private theorem scanCollisionInner_some_spec {codeW : Word} {n k : Nat} {w₁ w₂ : Word} {j : Nat}
    (h : scanCollisionInner codeW n k w₁ j = some w₂) :
    ∃ r < j, w₂ = iterFixed k r ∧ w₁ ≠ w₂ ∧ diagQuery codeW n w₁ = diagQuery codeW n w₂ := by
  induction j with
  | zero => simp [scanCollisionInner] at h
  | succ j ih =>
      unfold scanCollisionInner at h
      cases hprev : scanCollisionInner codeW n k w₁ j with
      | some w =>
          rw [hprev] at h; injection h with heq; subst heq
          obtain ⟨r, hr, hw, hne, hq⟩ := ih hprev
          exact ⟨r, Nat.lt_succ_of_lt hr, hw, hne, hq⟩
      | none =>
          rw [hprev] at h
          dsimp only at h
          split_ifs at h with hc
          injection h with hw; subst hw
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
          exact ⟨j, Nat.lt_succ_self j, rfl, hc.1, hc.2⟩

private theorem scanCollisionInner_none_spec {codeW : Word} {n k : Nat} {w₁ : Word} {j : Nat}
    (h : scanCollisionInner codeW n k w₁ j = none) :
    ∀ r < j, w₁ ≠ iterFixed k r → diagQuery codeW n w₁ ≠ diagQuery codeW n (iterFixed k r) := by
  induction j with
  | zero => intro _ hr; omega
  | succ j ih =>
      unfold scanCollisionInner at h
      cases hprev : scanCollisionInner codeW n k w₁ j with
      | some w => rw [hprev] at h; cases h
      | none =>
          rw [hprev] at h; dsimp only at h
          intro r hr hne
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
          · exact ih hprev r hlt hne
          · intro hq
            have hc : (w₁ != iterFixed k r && diagQuery codeW n w₁ == diagQuery codeW n (iterFixed k r)) = true := by
              simp [hne, hq]
            simp [hc] at h

private theorem scanCollision_some_spec {codeW : Word} {n k i : Nat} {w₁ w₂ : Word}
    (h : scanCollision codeW n k i = some (w₁, w₂)) :
    (∃ a < i, w₁ = iterFixed k a) ∧ (∃ b < 2 ^ k, w₂ = iterFixed k b) ∧
      w₁ ≠ w₂ ∧ diagQuery codeW n w₁ = diagQuery codeW n w₂ := by
  induction i with
  | zero => simp [scanCollision] at h
  | succ i ih =>
      unfold scanCollision at h
      cases hprev : scanCollision codeW n k i with
      | some hit =>
          rw [hprev] at h; injection h with heq; subst heq
          obtain ⟨⟨a, ha, hw1⟩, hb, hne, hq⟩ := ih hprev
          exact ⟨⟨a, Nat.lt_succ_of_lt ha, hw1⟩, hb, hne, hq⟩
      | none =>
          rw [hprev] at h; dsimp only at h
          cases hin : scanCollisionInner codeW n k (iterFixed k i) (2 ^ k) with
          | none => rw [hin] at h; cases h
          | some w =>
              rw [hin] at h; injection h with hp
              have hw1 : iterFixed k i = w₁ := (Prod.mk.inj hp).1
              have hw2 : w = w₂ := (Prod.mk.inj hp).2
              subst hw1 hw2
              obtain ⟨r, hr, hw2, hne, hq⟩ := scanCollisionInner_some_spec hin
              exact ⟨⟨i, Nat.lt_succ_self i, rfl⟩, ⟨r, hr, hw2⟩, hne, hq⟩

private theorem scanCollision_none_spec {codeW : Word} {n k i : Nat}
    (h : scanCollision codeW n k i = none) :
    ∀ a < i, ∀ b < 2 ^ k, iterFixed k a ≠ iterFixed k b →
      diagQuery codeW n (iterFixed k a) ≠ diagQuery codeW n (iterFixed k b) := by
  induction i with
  | zero => intro _ ha; omega
  | succ i ih =>
      unfold scanCollision at h
      cases hprev : scanCollision codeW n k i with
      | some hit => rw [hprev] at h; cases h
      | none =>
          rw [hprev] at h; dsimp only at h
          cases hin : scanCollisionInner codeW n k (iterFixed k i) (2 ^ k) with
          | some w => rw [hin] at h; cases h
          | none =>
              intro a ha b hb hne
              rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
              · exact ih hprev a hlt b hb hne
              · exact scanCollisionInner_none_spec hin b hb hne

private theorem killFirstAlive_none_spec (tb : PolyBound) (qw : Word) :
    ∀ (j : Nat) (kil : Word),
      (killFirstAlive tb qw j kil).2 = none →
      (killFirstAlive tb qw j kil).1 = kil ∧
      ∀ (r : Nat) (hr : r < kil.length),
        kil[r] = false → univSpec (iterBij (j + r)) qw (tb.eval qw.length) = none
  | _, [], _ => ⟨rfl, fun _ hr => by simp at hr⟩
  | j, true :: rest, hnone => by
      unfold killFirstAlive at hnone ⊢
      simp only [↓reduceIte] at hnone ⊢
      obtain ⟨heq, hall⟩ := killFirstAlive_none_spec tb qw (j + 1) rest hnone
      refine ⟨by rw [heq], fun r hr hfalse => ?_⟩
      cases r with
      | zero => simp at hfalse
      | succ r' =>
          have h := hall r' (by simpa using hr) (by simpa using hfalse)
          simpa only [Nat.add_assoc, Nat.add_comm 1 r'] using h
  | j, false :: rest, hnone => by
      unfold killFirstAlive at hnone ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hnone ⊢
      cases hu : univSpec (iterBij j) qw (tb.eval qw.length) with
      | some b => simp [hu] at hnone
      | none =>
          simp only [hu] at hnone ⊢
          obtain ⟨heq, hall⟩ := killFirstAlive_none_spec tb qw (j + 1) rest hnone
          refine ⟨by rw [heq], fun r hr hfalse => ?_⟩
          cases r with
          | zero => simpa using hu
          | succ r' =>
              have h := hall r' (by simpa using hr) (by simpa using hfalse)
              simpa only [Nat.add_assoc, Nat.add_comm 1 r'] using h

private theorem killFirstAlive_some_spec (tb : PolyBound) (qw : Word) :
    ∀ (j : Nat) (kil : Word) (b : Bool),
      (killFirstAlive tb qw j kil).2 = some b →
      (killFirstAlive tb qw j kil).1.count false + 1 = kil.count false ∧
      (∀ r : Nat,
        (killFirstAlive tb qw j kil).1[r]? = some true →
        kil[r]? = some true ∨ univSpec (iterBij (j + r)) qw (tb.eval qw.length) = some b)
  | _, [], _, hsome => by simp [killFirstAlive] at hsome
  | j, true :: rest, b, hsome => by
      simp only [killFirstAlive, ↓reduceIte] at hsome ⊢
      obtain ⟨hcnt, htrue⟩ := killFirstAlive_some_spec tb qw (j + 1) rest b hsome
      refine ⟨by simp [hcnt], fun r htr => ?_⟩
      cases r with
      | zero => left; rfl
      | succ r' =>
          have h := htrue r' (by simpa using htr)
          simpa only [List.getElem?_cons_succ, Nat.add_assoc, Nat.add_comm 1 r'] using h
  | j, false :: rest, b, hsome => by
      simp only [killFirstAlive, Bool.false_eq_true, ↓reduceIte] at hsome ⊢
      cases hu : univSpec (iterBij j) qw (tb.eval qw.length) with
      | some b' =>
          simp only [hu, Option.some.injEq] at hsome ⊢
          subst hsome
          refine ⟨by simp, fun r htr => ?_⟩
          cases r with
          | zero => right; simpa using hu
          | succ r' => left; simpa using htr
      | none =>
          simp only [hu] at hsome ⊢
          obtain ⟨hcnt, htrue⟩ := killFirstAlive_some_spec tb qw (j + 1) rest b hsome
          refine ⟨by simp; omega, fun r htr => ?_⟩
          cases r with
          | zero => simp at htr
          | succ r' =>
              have h := htrue r' (by simpa using htr)
              simpa only [List.getElem?_cons_succ, Nat.add_assoc, Nat.add_comm 1 r'] using h

private theorem greedyStageRun_killed_indep (tb : PolyBound) (codeW idx₁ idx₂ : Word) (n k : Nat) :
    ∀ m : Nat, (greedyStageRun tb codeW idx₁ n k m).1 = (greedyStageRun tb codeW idx₂ n k m).1
  | 0 => rfl
  | m + 1 => by
      simp only [greedyStageRun]
      rw [greedyStageRun_killed_indep tb codeW idx₁ idx₂ n k m]
      by_cases hlen : k - 1 ≤ (diagQuery codeW n (iterFixed k m)).length <;> simp [hlen]

private theorem greedyStageRun_killed_length (tb : PolyBound) (codeW idxW : Word) (n k : Nat) :
    ∀ m : Nat, (greedyStageRun tb codeW idxW n k m).1.length = 2 ^ (k - 1) - 1
  | 0 => List.length_replicate
  | m + 1 => by
      simp only [greedyStageRun]
      by_cases hlen : k - 1 ≤ (diagQuery codeW n (iterFixed k m)).length
      · simp only [hlen, ↓reduceIte]
        rw [killFirstAlive_length, greedyStageRun_killed_length tb codeW idxW n k m]
      · simp only [hlen, ↓reduceIte]
        exact greedyStageRun_killed_length tb codeW idxW n k m

private theorem greedyStageRun_ans_at (tb : PolyBound) (codeW : Word) (n k : Nat)
    {m i : Nat} (hi : i < m) (hm : m ≤ 2 ^ k) :
    (greedyStageRun tb codeW (iterFixed k i) n k m).2 =
      let prev := greedyStageRun tb codeW (iterFixed k i) n k i
      let w := iterFixed k i
      let qw := diagQuery codeW n w
      let e0 := diagEval0 codeW n w
      if k - 1 ≤ qw.length then
        match (killFirstAlive tb qw 0 prev.1).2 with
        | some b => some ((!b) ^^ e0)
        | none => some false
      else some false := by
  induction m with
  | zero => omega
  | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · simp only [greedyStageRun]
        have hne : iterFixed k m ≠ iterFixed k i := fun heq =>
          Nat.ne_of_gt hlt (iterFixed_inj (by omega) (by omega) heq)
        have hbeq : (iterFixed k m == iterFixed k i) = false := beq_false_of_ne hne
        by_cases hlen : k - 1 ≤ (diagQuery codeW n (iterFixed k m)).length <;>
          simp [hlen, hbeq, ih hlt (by omega)]
      · simp only [greedyStageRun]
        by_cases hlen : k - 1 ≤ (diagQuery codeW n (iterFixed k i)).length <;>
          simp [hlen]

/-- Counting lemma: an injective map `f : {0, ..., 2^k - 1} → Word` sends at least `2^(k - 1) + 1`
indices to words of length `≥ k - 1` (for `k ≥ 2`). -/
theorem injective_many_long_outputs {k : Nat} (hk : 2 ≤ k) (f : Nat → Word)
    (hinj : ∀ a < 2 ^ k, ∀ b < 2 ^ k, f a = f b → a = b) :
    2 ^ (k - 1) + 1 ≤ ((List.range (2 ^ k)).filter (fun i => decide (k - 1 ≤ (f i).length))).length := by
  let short := (List.range (2 ^ k)).filter (fun i => decide ((f i).length < k - 1))
  let long := (List.range (2 ^ k)).filter (fun i => decide (k - 1 ≤ (f i).length))
  have hsum : short.length + long.length = 2 ^ k := by
    have hcomp : ∀ xs : List Nat,
        (xs.filter (fun i => decide ((f i).length < k - 1))).length +
        (xs.filter (fun i => decide (k - 1 ≤ (f i).length))).length = xs.length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
          by_cases hlt : (f x).length < k - 1
          · have hge : ¬(k - 1 ≤ (f x).length) := by omega
            simp only [List.filter_cons, hlt, hge, decide_true, decide_false, ↓reduceIte,
              Bool.false_eq_true, List.length_cons]
            omega
          · have hge : k - 1 ≤ (f x).length := by omega
            simp only [List.filter_cons, hlt, hge, decide_true, decide_false, ↓reduceIte,
              Bool.false_eq_true, List.length_cons]
            omega
    simpa [short, long] using hcomp (List.range (2 ^ k))
  have hshort_le : short.length ≤ 2 ^ (k - 1) - 1 := by
    let imgs := short.map f
    have hnodup_short : short.Nodup := (List.nodup_range).filter _
    have hnodup_imgs : imgs.Nodup := by
      rw [List.nodup_map_iff_inj_on hnodup_short]
      intro a ha b hb hfab
      have ha' := List.mem_range.mp (List.mem_filter.mp ha).1
      have hb' := List.mem_range.mp (List.mem_filter.mp hb).1
      exact hinj a ha' b hb' hfab
    have hle_up : imgs.length ≤ (wordsUpTo (k - 2)).length := by
      by_contra hlt
      have hgt : (wordsUpTo (k - 2)).length < imgs.length := Nat.lt_of_not_le hlt
      obtain ⟨w, hw_imgs, hw_not⟩ := exists_not_mem_of_nodup_length_lt hnodup_imgs hgt
      obtain ⟨i, hi_short, rfl⟩ := List.mem_map.mp hw_imgs
      have hlt_len : (f i).length < k - 1 := of_decide_eq_true (List.mem_filter.mp hi_short).2
      exact hw_not ((mem_wordsUpTo_iff (k - 2) (f i)).mpr (by omega))
    have hup_len : (wordsUpTo (k - 2)).length = 2 ^ (k - 1) - 1 := by
      have h := wordsUpTo_length_eq (k - 2)
      have hsub : k - 2 + 1 = k - 1 := by omega
      rwa [hsub] at h
    rw [List.length_map, hup_len] at hle_up
    exact hle_up
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by omega)
  dsimp only [long] at hsum
  omega

/-- **Theorem 2a — Unconditional Instance Complexity Conjecture for `≤_{1-tt}^p`-Hard Sets for `EXP`
(`fk96_exp_hard_1tt_infinitely_often_max_ic`):**
For every `≤_{1-tt}^p`-hard language `H` for `BFTNonrelativizingMAExpCore.InBM_EXP` and every
polynomial clock `tb : PolyBound`, there exist a polynomial clock `tb' : PolyBound` and a constant
`c : Nat` such that for every `N : Nat`, there exists a witness `y : Word` with `N ≤ y.length`,
`N ≤ icBounded (tb.eval y.length) H y`, and
`kolmBounded (tb'.eval y.length) y ≤ icBounded (tb.eval y.length) H y + c`. -/
theorem fk96_exp_hard_1tt_infinitely_often_max_ic {H : Word → Bool}
    (hH : IsExpHard1TT H) (tb : PolyBound) :
    ∃ (tb' : PolyBound) (c : Nat), ∀ N : Nat,
      ∃ y : Word,
        N ≤ y.length ∧
        N ≤ icBounded (tb.eval y.length) H y ∧
        kolmBounded (tb'.eval y.length) y ≤ icBounded (tb.eval y.length) H y + c := by
  have hdiag : BFTNonrelativizingMAExpCore.InBM_EXP (fk96ExpDiagLang tb) :=
    fk96ExpDiagLang_inBM_EXP tb
  obtain ⟨W⟩ := hH (fk96ExpDiagLang tb) hdiag
  -- Extract concrete `BinaryMachine.Program`s for `W.query 0`, `W.eval · false`, and `W.eval · true`.
  obtain ⟨wq⟩ := (corePolyTimeFn_iff_bmPolyTimeFn (W.query 0)).mp (W.query_poly 0)
  have hP0 : SATCertificate.InP (fun z => W.eval z (fun _ => false)) :=
    (inBM_P_iff_satInP _).mp ((inBM_P_iff_corePolyTimeFn_singleton _).mpr (W.eval_poly (fun _ => false)))
  have hP1 : SATCertificate.InP (fun z => W.eval z (fun _ => true)) :=
    (inBM_P_iff_satInP _).mp ((inBM_P_iff_corePolyTimeFn_singleton _).mpr (W.eval_poly (fun _ => true)))
  rcases hP0 with ⟨M0, c0, d0, hM0⟩
  rcases hP1 with ⟨M1, c1, d1, hM1⟩
  let C : Nat := max wq.coeff (max c0 c1)
  let D : Nat := max wq.deg (max d0 d1)
  let codeW : Word := encode1TTReduction wq.prog M0 M1 C D
  -- Build the fixed `CorePolyTimeFn` generator `w ↦ W.query 0 (pairWord codeW w)` for the Kolmogorov bound.
  have hg_core : CorePolyTimeFn (fun w : Word => W.query 0 (pairWord codeW w)) :=
    core_comp (W.query_poly 0) (core_pair (core_const codeW) core_id)
  obtain ⟨tb_g, c_g, hkg⟩ := kolmBounded_of_corePolyTimeFn hg_core
  let tb' : PolyBound := ⟨(tb_g.coeff + 1) * 2 ^ (tb_g.deg + 1), tb_g.deg⟩
  refine ⟨tb', c_g + 1, fun N => ?_⟩
  let k : Nat := N + 2
  have hk2 : 2 ≤ k := by omega
  let n : Nat := 2 * codeW.length + k + 1
  -- Verify `diagQuery`, `diagEval0`, `diagEval1` agree verbatim with `W` on all `w` of length `k`.
  have hcode_unpack :
      fstWord (fstWord codeW) = encBMProg wq.prog ∧
      fstWord (sndWord (fstWord codeW)) = encBMProg M0 ∧
      sndWord (sndWord (fstWord codeW)) = encBMProg M1 ∧
      (fstWord (sndWord codeW)).length = C ∧
      (sndWord (sndWord codeW)).length = D := by
    simp [codeW, encode1TTReduction]
  have hq_eq : ∀ w : Word, w.length = k → diagQuery codeW n w = W.query 0 (pairWord codeW w) := by
    intro w hw
    have hzlen : (pairWord codeW w).length = n := by rw [pairWord_length, hw]
    unfold diagQuery
    dsimp only
    rw [hcode_unpack.1, hcode_unpack.2.2.2.1, hcode_unpack.2.2.2.2, evalBMCodeOutput_encBMProg]
    have hsp := wq.spec (pairWord codeW w)
    rw [hzlen] at hsp
    have hle : wq.coeff * (n + 1) ^ wq.deg ≤ (C + 1) * (n + 1) ^ D :=
      Nat.mul_le_mul (le_trans (le_max_left _ _) (Nat.le_succ C))
        (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _))
    obtain ⟨t, ht, final, hex, hhalt⟩ := (evalTransducer_spec wq.prog _ _ _).mp hsp
    have hmono : evalTransducer wq.prog (pairWord codeW w) ((C + 1) * (n + 1) ^ D) =
        some (W.query 0 (pairWord codeW w)) :=
      (evalTransducer_spec wq.prog _ _ _).mpr ⟨t, le_trans ht hle, final, hex, hhalt⟩
    rw [hmono]; rfl
  have he0_eq : ∀ w : Word, w.length = k → diagEval0 codeW n w = W.eval (pairWord codeW w) (fun _ => false) := by
    intro w hw
    have hzlen : (pairWord codeW w).length = n := by rw [pairWord_length, hw]
    unfold diagEval0
    dsimp only
    rw [hcode_unpack.2.1, hcode_unpack.2.2.2.1, hcode_unpack.2.2.2.2, evalBMCodeDecision_encBMProg]
    have hsp := hM0 (pairWord codeW w)
    rw [hzlen] at hsp
    have hle : c0 * (n + 1) ^ d0 ≤ (C + 1) * (n + 1) ^ D :=
      Nat.mul_le_mul (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_succ C))
        (Nat.pow_le_pow_right (Nat.succ_pos n) (le_trans (le_max_left _ _) (le_max_right _ _)))
    rw [bm_evaluate_mono_step M0 (pairWord codeW w) hsp hle]; rfl
  have he1_eq : ∀ w : Word, w.length = k → diagEval1 codeW n w = W.eval (pairWord codeW w) (fun _ => true) := by
    intro w hw
    have hzlen : (pairWord codeW w).length = n := by rw [pairWord_length, hw]
    unfold diagEval1
    dsimp only
    rw [hcode_unpack.2.2.1, hcode_unpack.2.2.2.1, hcode_unpack.2.2.2.2, evalBMCodeDecision_encBMProg]
    have hsp := hM1 (pairWord codeW w)
    rw [hzlen] at hsp
    have hle : c1 * (n + 1) ^ d1 ≤ (C + 1) * (n + 1) ^ D :=
      Nat.mul_le_mul (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_succ C))
        (Nat.pow_le_pow_right (Nat.succ_pos n) (le_trans (le_max_right _ _) (le_max_right _ _)))
    rw [bm_evaluate_mono_step M1 (pairWord codeW w) hsp hle]; rfl
  have hdiag_on : ∀ w : Word, w.length = k →
      fk96ExpDiagLang tb (pairWord codeW w) = fk96StageDecide tb codeW w n k := by
    intro w hw
    have hzlen : (pairWord codeW w).length = n := by rw [pairWord_length, hw]
    unfold fk96ExpDiagLang
    simp [isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord, hw, hk2, hzlen]
  have hW_eq : ∀ w : Word, w.length = k →
      fk96StageDecide tb codeW w n k =
        if H (diagQuery codeW n w) then diagEval1 codeW n w else diagEval0 codeW n w := by
    intro w hw
    rw [← hdiag_on w hw, W.correct (pairWord codeW w), hq_eq w hw, he0_eq w hw, he1_eq w hw]
    have hfn : ∀ b : Bool, (fun _ : Fin 1 => b) = (fun _ : Fin 1 => b) := fun _ => rfl
    cases hHbit : H (W.query 0 (pairWord codeW w)) with
    | false =>
        have hf : (fun i : Fin 1 => H (W.query i (pairWord codeW w))) = (fun _ => false) := by
          funext i; fin_cases i; exact hHbit
        rw [hf]; simp
    | true =>
        have ht : (fun i : Fin 1 => H (W.query i (pairWord codeW w))) = (fun _ => true) := by
          funext i; fin_cases i; exact hHbit
        rw [ht]; simp
  -- Phase 1 cannot fire: no constant truth table exists.
  have hno_const : scanConstTT codeW n k (2 ^ k) = none := by
    cases hc1 : scanConstTT codeW n k (2 ^ k) with
    | none => rfl
    | some hit =>
        rcases hit with ⟨w₀, b₀⟩
        obtain ⟨i, _, hw₀, h0, h1⟩ := scanConstTT_some_spec hc1
        have hlen0 : w₀.length = k := by rw [hw₀, iterFixed_length]
        have hW0 := hW_eq w₀ hlen0
        unfold fk96StageDecide at hW0
        rw [hc1] at hW0
        simp only [beq_self_eq_true, ↓reduceIte, h0, h1] at hW0
        cases H (diagQuery codeW n w₀) <;> cases b₀ <;> simp at hW0
  -- Consequently, for every `w` of length `k`, `diagEval0 ≠ diagEval1`, so `fk96StageDecide = (H q) ^^ e0`.
  have hflip : ∀ i < 2 ^ k,
      fk96StageDecide tb codeW (iterFixed k i) n k =
        (H (diagQuery codeW n (iterFixed k i)) ^^ diagEval0 codeW n (iterFixed k i)) := by
    intro i hi
    have hne := scanConstTT_none_spec hno_const i hi
    have hW := hW_eq (iterFixed k i) (iterFixed_length k i)
    rw [hW]
    cases hHbit : H (diagQuery codeW n (iterFixed k i)) <;>
      cases h0 : diagEval0 codeW n (iterFixed k i) <;>
      cases h1 : diagEval1 codeW n (iterFixed k i) <;>
      simp [h0, h1] at hne ⊢
  -- Phase 2 cannot fire: no query collision exists.
  have hno_coll : scanCollision codeW n k (2 ^ k) = none := by
    cases hc2 : scanCollision codeW n k (2 ^ k) with
    | none => rfl
    | some hit =>
        rcases hit with ⟨w₁, w₂⟩
        obtain ⟨⟨a, ha, hw1⟩, ⟨b, hb, hw2⟩, hne, hqeq⟩ := scanCollision_some_spec hc2
        have hf1 := hflip a ha
        have hf2 := hflip b hb
        rw [← hw1] at hf1
        rw [← hw2] at hf2
        unfold fk96StageDecide at hf1 hf2
        rw [hno_const, hc2] at hf1 hf2
        simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hne.symm, Bool.false_eq_true] at hf1 hf2
        have hH1 : H (diagQuery codeW n w₁) = false := by
          cases hHbit : H (diagQuery codeW n w₁) <;>
            cases he : diagEval0 codeW n w₁ <;> simp [hHbit, he] at hf1 ⊢
        have hH2 : H (diagQuery codeW n w₂) = true := by
          cases hHbit : H (diagQuery codeW n w₂) <;>
            cases he : diagEval0 codeW n w₂ <;> simp [hHbit, he] at hf2 ⊢
        rw [hqeq, hH2] at hH1
        cases hH1
  -- Phase 3 runs on an injective query map `i ↦ diagQuery codeW n (iterFixed k i)`.
  have hinj : ∀ a < 2 ^ k, ∀ b < 2 ^ k,
      diagQuery codeW n (iterFixed k a) = diagQuery codeW n (iterFixed k b) → a = b := by
    intro a ha b hb hqeq
    by_contra hne
    have hwne : iterFixed k a ≠ iterFixed k b := fun heq => hne (iterFixed_inj ha hb heq)
    exact scanCollision_none_spec hno_coll a ha b hb hwne hqeq
  -- Every program marked `true` in `killed` after `m ≤ 2^k` steps is NOT `H`-consistent!
  have hkilled_inconsistent : ∀ m ≤ 2 ^ k, ∀ (r : Nat) (hr : r < 2 ^ (k - 1) - 1),
      (greedyStageRun tb codeW [] n k m).1[r]'(by rw [greedyStageRun_killed_length]; exact hr) = true →
      ¬ IsConsistentWith (iterBij r) H := by
    intro m hm
    induction m with
    | zero =>
        intro r hr htr
        simp [greedyStageRun] at htr
    | succ m ih =>
        intro r hr htr
        unfold greedyStageRun at htr
        dsimp only at htr
        by_cases hlen : k - 1 ≤ (diagQuery codeW n (iterFixed k m)).length
        · simp only [hlen, ↓reduceIte] at htr
          cases hkfa : (killFirstAlive tb (diagQuery codeW n (iterFixed k m)) 0
              (greedyStageRun tb codeW [] n k m).1).2 with
          | none =>
              have hsame := (killFirstAlive_none_spec tb _ 0 _ hkfa).1
              have htr' : (greedyStageRun tb codeW [] n k m).1[r]'(by
                  rw [greedyStageRun_killed_length]; exact hr) = true := by
                simpa [hsame] using htr
              exact ih (by omega) r hr htr'
          | some b =>
              have htr? : (killFirstAlive tb (diagQuery codeW n (iterFixed k m)) 0
                  (greedyStageRun tb codeW [] n k m).1).1[r]? = some true := by
                rw [List.getElem?_eq_getElem (by rw [killFirstAlive_length, greedyStageRun_killed_length]; exact hr)]
                exact congrArg some htr
              have hsp := (killFirstAlive_some_spec tb _ 0 _ b hkfa).2 r htr?
              rcases hsp with hprev | hhit
              · rw [List.getElem?_eq_getElem (by rw [greedyStageRun_killed_length]; exact hr)] at hprev
                exact ih (by omega) r hr (Option.some.inj hprev)
              · intro hcon
                have hm_lt : m < 2 ^ k := by omega
                have hfl := hflip m hm_lt
                unfold fk96StageDecide at hfl
                rw [hno_const, hno_coll] at hfl
                dsimp only at hfl
                rw [greedyStageRun_ans_at tb codeW n k hm_lt (Nat.le_refl _)] at hfl
                dsimp only at hfl
                rw [greedyStageRun_killed_indep tb codeW (iterFixed k m) [] n k m] at hfl
                simp only [hlen, ↓reduceIte, hkfa, Option.getD_some] at hfl
                have hHb : H (diagQuery codeW n (iterFixed k m)) = b :=
                  hcon (diagQuery codeW n (iterFixed k m)) (tb.eval _) b (by simpa using hhit)
                rw [hHb] at hfl
                cases b <;> cases diagEval0 codeW n (iterFixed k m) <;> simp at hfl
        · simp only [hlen, ↓reduceIte] at htr
          exact ih (by omega) r hr htr
  -- By pigeonhole (`2^(k-1) + 1` long queries vs `2^(k-1) - 1` alive bits), some long `i* < 2^k`
  -- experiences `killFirstAlive.2 = none`!
  have hexists_unanswered : ∃ i < 2 ^ k,
      k - 1 ≤ (diagQuery codeW n (iterFixed k i)).length ∧
      (killFirstAlive tb (diagQuery codeW n (iterFixed k i)) 0
        (greedyStageRun tb codeW [] n k i).1).2 = none := by
    by_contra hall_killed
    -- If every long index kills an alive bit, `count false` drops by at least `#(long indices) ≥ 2^(k-1) + 1`.
    have hdrop : ∀ m ≤ 2 ^ k,
        (greedyStageRun tb codeW [] n k m).1.count false +
          ((List.range m).filter (fun i => decide (k - 1 ≤ (diagQuery codeW n (iterFixed k i)).length))).length ≤
        2 ^ (k - 1) - 1 := by
      intro m hm
      induction m with
      | zero =>
          simp [greedyStageRun]
      | succ m ih =>
          have ih' := ih (by omega)
          rw [List.range_succ, List.filter_append, List.length_append]
          unfold greedyStageRun
          dsimp only
          by_cases hlen : k - 1 ≤ (diagQuery codeW n (iterFixed k m)).length
          · have hsome : ∃ b, (killFirstAlive tb (diagQuery codeW n (iterFixed k m)) 0
                (greedyStageRun tb codeW [] n k m).1).2 = some b := by
              cases h2 : (killFirstAlive tb (diagQuery codeW n (iterFixed k m)) 0
                  (greedyStageRun tb codeW [] n k m).1).2 with
              | some b => exact ⟨b, rfl⟩
              | none => exact absurd ⟨m, by omega, hlen, h2⟩ hall_killed
            rcases hsome with ⟨b, hb⟩
            have hcnt := (killFirstAlive_some_spec tb _ 0 _ b hb).1
            simp only [hlen, ↓reduceIte, List.filter_cons, decide_true, List.filter_nil, List.length_singleton]
            omega
          · simp only [hlen, ↓reduceIte, List.filter_cons, decide_false, List.filter_nil]
            exact ih'
    have hfinal := hdrop (2 ^ k) (Nat.le_refl _)
    have hmany := injective_many_long_outputs hk2 (fun i => diagQuery codeW n (iterFixed k i)) hinj
    have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by omega)
    omega
  obtain ⟨iStar, hiStar_lt, hlong, hunans⟩ := hexists_unanswered
  let wStar := iterFixed k iStar
  let yStar := diagQuery codeW n wStar
  -- Prove `k - 1 ≤ icBounded (tb.eval yStar.length) H yStar`.
  have hic_lb : k - 1 ≤ icBounded (tb.eval yStar.length) H yStar := by
    rw [le_icBounded_iff (tb.le_eval yStar.length)]
    intro p hp_lt hp_con
    let r := bijectiveToNat p
    have hr_lt : r < 2 ^ (k - 1) - 1 := (bijectiveToNat_lt_iff p (k - 1)).mpr hp_lt
    have hr_len : r < (greedyStageRun tb codeW [] n k iStar).1.length := by
      rw [greedyStageRun_killed_length]; exact hr_lt
    have halive : (greedyStageRun tb codeW [] n k iStar).1[r]'hr_len = false := by
      cases hbit : (greedyStageRun tb codeW [] n k iStar).1[r]'hr_len with
      | false => rfl
      | true =>
          have hnot := hkilled_inconsistent iStar (Nat.le_of_lt hiStar_lt) r hr_lt hbit
          rw [iterBij_bijectiveToNat] at hnot
          exact absurd hp_con hnot
    have hnone := (killFirstAlive_none_spec tb yStar 0 _ hunans).2 r hr_len halive
    simpa [r] using hnone
  -- Prove `kolmBounded (tb'.eval yStar.length) yStar ≤ k + c_g`.
  have hy_eq : yStar = W.query 0 (pairWord codeW wStar) := hq_eq wStar (iterFixed_length k iStar)
  have hkg_w : HasKolmBound (tb_g.eval k) yStar (k + c_g) := by
    rw [hy_eq]
    simpa [wStar, iterFixed_length] using hkg wStar
  have hclock_le : tb_g.eval k ≤ tb'.eval yStar.length := by
    have hk_le : k + 1 ≤ 2 * (yStar.length + 1) := by dsimp only [yStar, wStar]; omega
    unfold PolyBound.eval
    dsimp only [tb']
    have hpow : (k + 1) ^ (tb_g.deg + 1) ≤ 2 ^ (tb_g.deg + 1) * (yStar.length + 1) ^ (tb_g.deg + 1) := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left hk_le _
    calc
      (tb_g.coeff + 1) * (k + 1) ^ (tb_g.deg + 1)
          ≤ (tb_g.coeff + 1) * (2 ^ (tb_g.deg + 1) * (yStar.length + 1) ^ (tb_g.deg + 1)) :=
            Nat.mul_le_mul_left _ hpow
      _ = ((tb_g.coeff + 1) * 2 ^ (tb_g.deg + 1)) * (yStar.length + 1) ^ (tb_g.deg + 1) := by ring
      _ ≤ ((tb_g.coeff + 1) * 2 ^ (tb_g.deg + 1) + 1) * (yStar.length + 1) ^ (tb_g.deg + 1) :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hkolm_ub : kolmBounded (tb'.eval yStar.length) yStar ≤ k + c_g := by
    rw [kolmBounded_poly_le_iff]
    obtain ⟨q, hq_len, hq_run⟩ := hkg_w
    exact ⟨q, hq_len, univKolm_mono hq_run hclock_le⟩
  refine ⟨yStar, ?_, ?_, ?_⟩
  · dsimp only [yStar, wStar, k] at hlong ⊢; omega
  · dsimp only [k] at hic_lb ⊢; omega
  · dsimp only [k] at hic_lb hkolm_ub ⊢; omega

/-- **Theorem 2b — Unconditional Instance Complexity Conjecture for `≤_m^p`-Hard Sets for `EXP`
(`fk96_exp_hard_infinitely_often_max_ic`):**
For every `≤_m^p`-hard language `H` for `BFTNonrelativizingMAExpCore.InBM_EXP` and every
polynomial clock `tb : PolyBound`, there exist a polynomial clock `tb' : PolyBound` and a constant
`c : Nat` such that for every `N : Nat`, there exists `y : Word` with `N ≤ y.length`,
`N ≤ icBounded (tb.eval y.length) H y`, and
`kolmBounded (tb'.eval y.length) y ≤ icBounded (tb.eval y.length) H y + c`. -/
theorem fk96_exp_hard_infinitely_often_max_ic {H : Word → Bool}
    (hH : IsExpHardManyOne H) (tb : PolyBound) :
    ∃ (tb' : PolyBound) (c : Nat), ∀ N : Nat,
      ∃ y : Word,
        N ≤ y.length ∧
        N ≤ icBounded (tb.eval y.length) H y ∧
        kolmBounded (tb'.eval y.length) y ≤ icBounded (tb.eval y.length) H y + c :=
  fk96_exp_hard_1tt_infinitely_often_max_ic (isExpHardManyOne_implies_1tt hH) tb

end PNP.FK96ExpHardnessAndPigeonholeICCore
