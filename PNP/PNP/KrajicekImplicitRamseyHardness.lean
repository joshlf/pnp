/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KrajicekPullbackAndIterability
import PNP.ImplicitProofComplexityAtlas
import PNP.RamseyFregeUpperBounds
import PNP.RamseyResolutionAndFregeBounds
import PNP.PKFregeToFregeCompiler
import PNP.AtseriasDalmauWidthDuality

/-!
# Implicit Proof Compression, Strong-to-Implicit Reductions, and Weak-System Lower Bounds

This module connects Jan Krajíček's structured pigeonhole, tournament dominating-set, and
propositional Ramsey principles (`PNP.StructuredPHPCore`, `PNP.KrajicekPullbackAndIterability`)
to implicit proof systems (`PNP.ImplicitProofSystemsCore`, `PNP.ImplicitProofComplexityAtlas`)
and establishes both polynomial implicit upper bounds and unconditional exponential / linear-width
lower bounds in weak proof systems:

1. **Circuit-Compressed Dominating-Set Certificates (`domCheckCircuit`, `domCertCNF`,
   `SuccinctDomSetCert`, `kingExpTournament`):**
   - For any circuit-compressed exponential tournament `E : ExpTournament n` (on `2 ^ n` vertices,
     presented by a circuit of size `E.size`) and candidate dominating set `D : List (Fin (2 ^ n))`,
     we construct an explicit `n`-input Boolean circuit `domCheckCircuit E D` checking
     `x ∈ D ∨ ∃ u ∈ D, E.toTournament u x = true` with gate count
     `≤ D.length * (2 * E.size + 48 * n + 61)` (strictly linear in `D.length * (E.size + n)`,
     independent of `2 ^ n`).
   - We prove the general Tseitin certificate equivalence `certCNF_unsat_iff` and specialize it to
     `domCertCNF_unsat_iff_isDominatingSet`: `(domCertCNF E D).Unsatisfiable ↔ IsDominatingSet E.toTournament D`.
   - For the concrete exponential tournament `kingExpTournament n` (where vertex `0` beats every
     `v > 0` on `2 ^ n` vertices), we construct an explicit `O(n)`-size `DAGResProof` (hence
     `O(n)`-size `ERProof` and polynomial-in-`n` `ImplicitProof resFormat erSystem .tree` whose
     unfolding spans `≥ 2 ^ n` explicit resolution lines) certifying `domCertCNF (kingExpTournament n) [0]`.
2. **Implicit Proofs of Propositional Ramsey and Strong-to-Implicit Reductions:**
   - Combining `frege_proves_diagRamsey_poly`, `er_p_simulates_pkFrege`, `ef_p_simulates_pkFrege`,
     `iTreeRes_of_er`, `iTreeRes_ef_p_simulates_ef`, `iRes_ef_p_simulates_ef`, and
     `ef_p_simulates_in_iEF`, we establish unconditional polynomial-in-`|CNF|` refutations of
     `diagRamseyCNF k N` (for all `k ≥ 2` and `N ≥ 4 ^ k`) in `ER`, `[TreeRes, ER]` (with
     explicit exponential unfolding), `[TreeRes, EF]`, `[DAGRes, EF]`, and `iEF`.
   - We separate weak systems (`TreeRes`, `DAGRes`, constant-depth `AC⁰`-Frege) from implicit
     proof systems (`[TreeRes, EF]`, `[DAGRes, EF]`, `iEF`) on diagonal Ramsey formulas and state
     both unconditional (`pkFregeSystem` / `efSymbolSystem`) and reflection-parametric
     (`LocalReflection P Q shape S`) reductions from strong proof systems to implicit proof
     systems, including hardness and iterability transfer (`strong_to_implicit_hardness_transfer`,
     `strong_iterability_from_implicit_iterability`).
3. **Unconditional Weak-System Lower Bounds on `domSetCNF` and `diagRamseyCNF`:**
   - **Prover–Delayer Exponential `TreeRes` Lower Bound (`domSetCNF_treeRes_exp_lb`):**
     via an explicit Pudlák–Impagliazzo `DelayerStrategy (domSetCNF N k)`, every `TreeResProof`
     of `domSetCNF N k` has at least `2 ^ ((N - k) / max k 1)` leaves and nodes; in particular,
     for every `n ≥ 1`, `domSetCNF (2 ^ n) n` is unsatisfiable and requires `TreeRes` size at
     least `2 ^ ((2 ^ n - n) / n)` (doubly exponential in `n`).
   - **Atserias–Dalmau `DAGRes` Narrow-Width Lower Bound (`domSetCNF_dagRes_narrowWidth_lb`):**
     via an explicit `KConsistencyFamily (domSetCNF N k) m` for every `m < N`, no `DAGRes`
     refutation of `domSetCNF N k` has narrow derived width `≤ N - 2` (so every `DAGResProof` of
     `domSetCNF (2 ^ n) n` has narrow width and total width at least `2 ^ n - 1`).
   - **Ramsey Weak-System Lower Bounds (`ramsey_weak_systems_lb_bundle`):**
     bundles Pudlák's doubly-exponential-in-`K` and super-polynomial-in-`|CNF|` lower bounds on
     `diagRamseyCNF K (diagRamseyNumber K)` for `TreeRes`, `DAGRes`, and constant-depth `AC⁰`-Frege.

## References

- Jan Krajíček, *Implicit proofs*, Journal of Symbolic Logic 69(2):387–397, 2004,
  `doi:10.2178/jsl/1082418532`.
- Jan Krajíček, *Structured pigeonhole principle, search problems and hard tautologies*,
  Journal of Symbolic Logic 70(2):619–630, 2005, `doi:10.2178/jsl/1120224731`.
- Pavel Pudlák and Russell Impagliazzo, *A lower bound for DLL algorithms for k-SAT*,
  SODA 2000, pp. 128–136.
- Albert Atserias and Víctor Dalmau, *A combinatorial characterization of resolution width*,
  J. Comput. System Sci. 74(3):323–334, 2008.
- Pavel Pudlák, *A lower bound on the size of resolution proofs of the Ramsey theorem*,
  Information Processing Letters 112(14–15):610–611, 2012.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KrajicekImplicitRamseyHardness

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize hiding tseitinCNF
open PNP.BoundedDepthFregeAndInterpolation hiding Word cnf_eval_append
open PNP.ExtendedResAndPR
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.BussFregePHP (FregeRefutation pkFregeSystem cnfSize PSimulates)
open PNP.ProofComplexityGenerators (PCGen blockWidth gameCNF gameCNF_length_le gameCNF_width_le)
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.PropositionalRamseyCore
open PNP.RamseyFregeUpperBounds
open PNP.RamseyResolutionAndFregeBounds
open PNP.PKFregeToFregeCompiler
open PNP.ImplicitProofs
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.StructuredPHP
open PNP.KrajicekPullbackAndIterability

/-! ## Section 1: Circuit-Compressed Dominating-Set Certificates & Implicit Compression -/

/-- Exact converse characterization of `certCNF`: when `out` is bounded by `k + gs.length`,
`certCNF k gs out` is unsatisfiable iff the circuit outputs `true` on every `k`-bit input. -/
theorem certCNF_unsat_iff {k : Nat} {gs : List Gate} {out : Wire}
    (hout : out.Bounded (k + gs.length)) :
    (certCNF k gs out).Unsatisfiable ↔
      ∀ ws : List Bool, ws.length = k → out.eval (evalGates ws gs) = true := by
  constructor
  · exact certCNF_unsat_imp_true
  · intro hall a
    cases ha : CNF.eval (certCNF k gs out) a with
    | false => rfl
    | true =>
        exfalso
        rw [certCNF, cnf_eval_append, Bool.and_eq_true] at ha
        let fullA : List Bool := List.ofFn a
        have htoA : toAssign (k + gs.length) fullA = a := by
          funext v
          simp [toAssign, fullA, List.getD_eq_getElem?_getD, v.isLt]
        have hagree : ∀ (pos : Nat) (gs' : List Gate) (ws : List Bool)
            (hlen : pos + gs'.length = k + gs.length),
            ws.length = pos →
            (∀ i : Nat, (hi : i < pos) → ws.getD i false = a ⟨i, by omega⟩) →
            CNF.eval (tseitinCNF (k + gs.length) pos gs') a = true →
            ∀ j : Nat, (hj : j < k + gs.length) →
              (evalGates ws gs').getD j false = a ⟨j, hj⟩ := by
          intro pos gs'
          induction gs' generalizing pos with
          | nil =>
              intro ws hlen hws hpre _ j hj
              simp only [List.length_nil, Nat.add_zero] at hlen
              simpa [evalGates] using hpre j (by omega)
          | cons g rest ih =>
              intro ws hlen hws hpre hts j hj
              rw [tseitinCNF, cnf_eval_append, Bool.and_eq_true] at hts
              have hpos_lt : pos < k + gs.length := by simp at hlen; omega
              have hpre_full : ∀ i < ws.length, fullA.getD i false = ws.getD i false := by
                intro i hi
                have hi' : i < pos := by omega
                have hltN : i < k + gs.length := by omega
                rw [hpre i hi']
                simp [fullA, List.getD_eq_getElem?_getD, hltN]
              have h1 : (g.1.clamp pos).eval fullA = g.1.eval ws := by
                rw [← hws]; exact Wire.eval_clamp hpre_full g.1
              have h2 : (g.2.clamp pos).eval fullA = g.2.eval ws := by
                rw [← hws]; exact Wire.eval_clamp hpre_full g.2
              have hclamp_bd : ∀ w : Wire, (w.clamp pos).Bounded (k + gs.length) := by
                intro w
                cases w with
                | const _ => trivial
                | var i p =>
                    dsimp only [Wire.clamp]
                    split_ifs with hi
                    · exact Nat.lt_of_lt_of_le hi (Nat.le_of_lt hpos_lt)
                    · trivial
              have hgate_mem : ∀ o ∈ [
                  wiresClause (k + gs.length) [(Wire.var pos true).neg, g.1.clamp pos],
                  wiresClause (k + gs.length) [(Wire.var pos true).neg, g.2.clamp pos],
                  wiresClause (k + gs.length)
                    [Wire.var pos true, (g.1.clamp pos).neg, (g.2.clamp pos).neg]],
                  ∀ c, o = some c → c.eval a = true := by
                intro o ho c hc
                have hc_mem : c ∈ gateCNF (k + gs.length) pos g := by
                  unfold gateCNF
                  exact List.mem_filterMap.mpr ⟨o, ho, hc⟩
                exact (CNF.eval_eq_true_iff _ a).mp hts.1 c hc_mem
              have hwires_eval_of_bd : ∀ wsW : List Wire,
                  (∀ w ∈ wsW, w.Bounded (k + gs.length)) →
                  (∀ c, wiresClause (k + gs.length) wsW = some c → c.eval a = true) →
                  wsW.any (Wire.eval fullA) = true := by
                intro wsW hbd hsat
                induction wsW with
                | nil =>
                    have := hsat [] rfl
                    simp [Clause.eval] at this
                | cons w restW ihW =>
                    cases w with
                    | const b =>
                        cases b with
                        | true => simp [Wire.eval]
                        | false =>
                            simp only [List.any_cons, Wire.eval, Bool.false_or]
                            exact ihW (fun u hu => hbd u (List.mem_cons_of_mem _ hu))
                              (fun c hc => hsat c (by simpa [wiresClause] using hc))
                    | var idx p =>
                        have hidx : idx < k + gs.length := hbd _ List.mem_cons_self
                        cases hrest : wiresClause (k + gs.length) restW with
                        | none =>
                            have hrec : restW.any (Wire.eval fullA) = true :=
                              ihW (fun u hu => hbd u (List.mem_cons_of_mem _ hu))
                                (fun c hc => by rw [hrest] at hc; cases hc)
                            simp [hrec]
                        | some c' =>
                            have hsome : wiresClause (k + gs.length) (.var idx p :: restW) =
                                some (⟨⟨idx, hidx⟩, p⟩ :: c') := by
                              simp [wiresClause, hidx, hrest]
                            have hev := hsat _ hsome
                            rw [← htoA, wiresClause_eval fullA _ hsome] at hev
                            exact hev
              have hc1 : ([(Wire.var pos true).neg, g.1.clamp pos]).any (Wire.eval fullA) = true :=
                hwires_eval_of_bd _
                  (fun w hw => by
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
                    rcases hw with rfl | rfl
                    · exact hpos_lt
                    · exact hclamp_bd g.1)
                  (hgate_mem _ List.mem_cons_self)
              have hc2 : ([(Wire.var pos true).neg, g.2.clamp pos]).any (Wire.eval fullA) = true :=
                hwires_eval_of_bd _
                  (fun w hw => by
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
                    rcases hw with rfl | rfl
                    · exact hpos_lt
                    · exact hclamp_bd g.2)
                  (hgate_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              have hc3 : ([Wire.var pos true, (g.1.clamp pos).neg, (g.2.clamp pos).neg]).any
                  (Wire.eval fullA) = true :=
                hwires_eval_of_bd _
                  (fun w hw => by
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
                    rcases hw with rfl | rfl | rfl
                    · exact hpos_lt
                    · exact Wire.bounded_neg (hclamp_bd g.1)
                    · exact Wire.bounded_neg (hclamp_bd g.2))
                  (hgate_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              have hz_eval : (Wire.var pos true).eval fullA = a ⟨pos, hpos_lt⟩ := by
                simp [Wire.eval, fullA, List.getD_eq_getElem?_getD, hpos_lt]
              simp only [List.any_cons, List.any_nil, Bool.or_false, Wire.eval_neg, hz_eval, h1, h2]
                at hc1 hc2 hc3
              have hval : (g.1.eval ws && g.2.eval ws) = a ⟨pos, hpos_lt⟩ := by
                cases hv1 : g.1.eval ws <;> cases hv2 : g.2.eval ws <;>
                  cases hz : a ⟨pos, hpos_lt⟩ <;> simp_all
              have hpre' : ∀ i : Nat, (hi : i < pos + 1) →
                  (ws ++ [g.1.eval ws && g.2.eval ws]).getD i false = a ⟨i, by omega⟩ := by
                intro i hi
                by_cases hlt : i < pos
                · rw [getD_append_lt (by omega)]
                  exact hpre i hlt
                · have hieq : i = pos := by omega
                  subst hieq
                  rw [List.getD_eq_getElem?_getD,
                      List.getElem?_append_right (Nat.le_of_eq hws)]
                  simp [hws, hval]
              rw [evalGates]
              exact ih (pos := pos + 1) (ws ++ [g.1.eval ws && g.2.eval ws])
                (by simp at hlen; omega) (by simp [hws]) hpre' hts.2 j hj
        let ws0 : List Bool :=
          List.ofFn fun i : Fin k => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
        have hws0_len : ws0.length = k := by simp [ws0]
        have hws0_pre : ∀ i : Nat, (hi : i < k) → ws0.getD i false = a ⟨i, by omega⟩ := by
          intro i hi
          simp [ws0, List.getD_eq_getElem?_getD, hi]
        have heq_all := hagree k gs ws0 rfl hws0_len hws0_pre ha.1
        have hout_eq : out.eval fullA = out.eval (evalGates ws0 gs) := by
          cases out with
          | const _ => rfl
          | var i p =>
              have hi : i < k + gs.length := hout
              simp only [Wire.eval]
              rw [heq_all i hi]
              simp [fullA, List.getD_eq_getElem?_getD, hi]
        have htrue : out.eval (evalGates ws0 gs) = true := hall ws0 hws0_len
        have hfull_true : out.eval fullA = true := hout_eq.trans htrue
        cases out with
        | const b =>
            cases b with
            | false => simp [Wire.eval] at hfull_true
            | true =>
                have hcl : ([] : Clause (k + gs.length)) ∈
                    (wiresClause (k + gs.length) [(Wire.const true).neg]).toList := by
                  simp [Wire.neg, wiresClause]
                have hbot := (CNF.eval_eq_true_iff _ a).mp ha.2 [] hcl
                simp [Clause.eval] at hbot
        | var i p =>
            have hi : i < k + gs.length := hout
            have hcl : [⟨⟨i, hi⟩, !p⟩] ∈
                (wiresClause (k + gs.length) [(Wire.var i p).neg]).toList := by
              simp [Wire.neg, wiresClause, hi]
            have hbot := (CNF.eval_eq_true_iff _ a).mp ha.2 _ hcl
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval] at hbot
            simp only [Wire.eval, fullA, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi,
              ↓reduceDIte, Option.getD_some] at hfull_true
            cases hp : p <;> cases hav : a ⟨i, hi⟩ <;> simp_all

/-- Splitting the highest bit off `bitsToNat (k + 1) b`. -/
theorem bitsToNat_succ_last : ∀ (k : Nat) (b : Fin (k + 1) → Bool),
    bitsToNat (k + 1) b =
      bitsToNat k (fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      (if b ⟨k, Nat.lt_succ_self k⟩ then 2 ^ k else 0)
  | 0, b => by
      simp [bitsToNat]
  | k + 1, b => by
      have ih := bitsToNat_succ_last k (fun i => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      have hL : bitsToNat (k + 2) b =
          (if b ⟨0, Nat.zero_lt_succ (k + 1)⟩ then 1 else 0) +
          2 * bitsToNat (k + 1) (fun i => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := rfl
      have hR : bitsToNat (k + 1) (fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          (if b ⟨0, Nat.zero_lt_succ (k + 1)⟩ then 1 else 0) +
          2 * bitsToNat k (fun i => b ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩) := rfl
      rw [hL, hR, ih]
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      cases b ⟨0, Nat.zero_lt_succ (k + 1)⟩ <;> cases b ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ <;>
        simp <;> omega

/-- Prefix equality check formula `eqBitsPrefix n a k hk` testing equality on the lowest `k` bits. -/
def eqBitsPrefix (n : Nat) (a : Fin n → Bool) : (k : Nat) → k ≤ n → BForm n
  | 0, _ => .const true
  | k + 1, hk =>
      let idx : Fin n := ⟨k, hk⟩
      .and (if a idx then .leaf idx else .neg (.leaf idx))
        (eqBitsPrefix n a k (Nat.le_of_lt hk))

/-- Prefix strict-less check formula `ltBitsPrefix n a k hk` testing `bitsToNat k (a|_k) < bitsToNat k (b|_k)`. -/
def ltBitsPrefix (n : Nat) (a : Fin n → Bool) : (k : Nat) → k ≤ n → BForm n
  | 0, _ => .const false
  | k + 1, hk =>
      let idx : Fin n := ⟨k, hk⟩
      let prev := ltBitsPrefix n a k (Nat.le_of_lt hk)
      if a idx then .and (.leaf idx) prev else BForm.or (.leaf idx) prev

/-- Prefix strict-greater check formula `gtBitsPrefix n a k hk` testing `bitsToNat k (b|_k) < bitsToNat k (a|_k)`. -/
def gtBitsPrefix (n : Nat) (a : Fin n → Bool) : (k : Nat) → k ≤ n → BForm n
  | 0, _ => .const false
  | k + 1, hk =>
      let idx : Fin n := ⟨k, hk⟩
      let prev := gtBitsPrefix n a k (Nat.le_of_lt hk)
      if a idx then BForm.or (.neg (.leaf idx)) prev else .and (.neg (.leaf idx)) prev

/-- Size bound for `eqBitsPrefix`. -/
theorem eqBitsPrefix_size (n : Nat) (a : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), (eqBitsPrefix n a k hk).size ≤ 3 * k + 1
  | 0, _ => by simp [eqBitsPrefix, BForm.size]
  | k + 1, hk => by
      have ih := eqBitsPrefix_size n a k (Nat.le_of_lt hk)
      dsimp only [eqBitsPrefix, BForm.size]
      cases a ⟨k, hk⟩ <;> simp [BForm.size] <;> omega

/-- Size bound for `ltBitsPrefix`. -/
theorem ltBitsPrefix_size (n : Nat) (a : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), (ltBitsPrefix n a k hk).size ≤ 6 * k + 1
  | 0, _ => by simp [ltBitsPrefix, BForm.size]
  | k + 1, hk => by
      have ih := ltBitsPrefix_size n a k (Nat.le_of_lt hk)
      dsimp only [ltBitsPrefix]
      cases a ⟨k, hk⟩ <;> simp [BForm.or, BForm.size] <;> omega

/-- Size bound for `gtBitsPrefix`. -/
theorem gtBitsPrefix_size (n : Nat) (a : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), (gtBitsPrefix n a k hk).size ≤ 7 * k + 1
  | 0, _ => by simp [gtBitsPrefix, BForm.size]
  | k + 1, hk => by
      have ih := gtBitsPrefix_size n a k (Nat.le_of_lt hk)
      dsimp only [gtBitsPrefix]
      cases a ⟨k, hk⟩ <;> simp [BForm.or, BForm.size] <;> omega

/-- Exact semantics of `eqBitsPrefix`. -/
theorem eqBitsPrefix_eval (n : Nat) (a b : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n),
      (eqBitsPrefix n a k hk).eval b =
        decide (bitsToNat k (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) =
                bitsToNat k (fun i => b ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩))
  | 0, _ => by simp [eqBitsPrefix, BForm.eval, bitsToNat]
  | k + 1, hk => by
      have ih := eqBitsPrefix_eval n a b k (Nat.le_of_lt hk)
      have ha_lt := bitsToNat_lt k (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hk)⟩)
      have hb_lt := bitsToNat_lt k (fun i => b ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hk)⟩)
      rw [bitsToNat_succ_last k (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩),
          bitsToNat_succ_last k (fun i => b ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)]
      dsimp only [eqBitsPrefix, BForm.eval]
      rw [ih]
      cases ha : a ⟨k, hk⟩ <;> cases hb : b ⟨k, hk⟩ <;> simp [BForm.eval, ha, hb] <;> omega

/-- Exact semantics of `ltBitsPrefix`. -/
theorem ltBitsPrefix_eval (n : Nat) (a b : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n),
      (ltBitsPrefix n a k hk).eval b =
        decide (bitsToNat k (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) <
                bitsToNat k (fun i => b ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩))
  | 0, _ => by simp [ltBitsPrefix, BForm.eval, bitsToNat]
  | k + 1, hk => by
      have ih := ltBitsPrefix_eval n a b k (Nat.le_of_lt hk)
      have ha_lt := bitsToNat_lt k (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hk)⟩)
      have hb_lt := bitsToNat_lt k (fun i => b ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hk)⟩)
      rw [bitsToNat_succ_last k (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩),
          bitsToNat_succ_last k (fun i => b ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)]
      dsimp only [ltBitsPrefix]
      cases ha : a ⟨k, hk⟩ <;> cases hb : b ⟨k, hk⟩ <;>
        simp [BForm.eval, BForm.eval_or, ih, ha, hb] <;> omega

/-- Exact semantics of `gtBitsPrefix`. -/
theorem gtBitsPrefix_eval (n : Nat) (a b : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n),
      (gtBitsPrefix n a k hk).eval b =
        decide (bitsToNat k (fun i => b ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) <
                bitsToNat k (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩))
  | 0, _ => by simp [gtBitsPrefix, BForm.eval, bitsToNat]
  | k + 1, hk => by
      have ih := gtBitsPrefix_eval n a b k (Nat.le_of_lt hk)
      have ha_lt := bitsToNat_lt k (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hk)⟩)
      have hb_lt := bitsToNat_lt k (fun i => b ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hk)⟩)
      rw [bitsToNat_succ_last k (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩),
          bitsToNat_succ_last k (fun i => b ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)]
      dsimp only [gtBitsPrefix]
      cases ha : a ⟨k, hk⟩ <;> cases hb : b ⟨k, hk⟩ <;>
        simp [BForm.eval, BForm.eval_or, ih, ha, hb] <;> omega

/-- Disjunction gate `orW` with constant folding (`¬(¬a ∧ ¬b)`). -/
def orW (next : Nat) (a b : Wire) : List Gate × Wire :=
  let r := andW next a.neg b.neg
  (r.1, r.2.neg)

/-- `orW` emits at most one gate. -/
theorem orW_length (next : Nat) (a b : Wire) : (orW next a b).1.length ≤ 1 :=
  andW_length next a.neg b.neg

/-- Exact semantics and boundedness of `orW`. -/
theorem orW_spec (ws : List Bool) (a b : Wire) (ha : a.Bounded ws.length)
    (hb : b.Bounded ws.length) :
    (orW ws.length a b).2.eval (evalGates ws (orW ws.length a b).1) = (a.eval ws || b.eval ws) ∧
    (orW ws.length a b).2.Bounded (ws.length + (orW ws.length a b).1.length) := by
  obtain ⟨h1, h2⟩ := andW_spec ws a.neg b.neg (Wire.bounded_neg ha) (Wire.bounded_neg hb)
  refine ⟨?_, Wire.bounded_neg h2⟩
  dsimp only [orW]
  rw [Wire.eval_neg, h1, Wire.eval_neg, Wire.eval_neg]
  cases a.eval ws <;> cases b.eval ws <;> rfl

/-- Check formula over `n + 2` leaves (`x` bits `0..n-1`, plus edge bits `e(u, x)` at `n` and
`e(x, u)` at `n + 1`) testing whether fixed vertex `u` equals or dominates `x` in an
`ExpTournament n`. -/
def domByOneForm {n : Nat} (u : Fin (2 ^ n)) : BForm (n + 2) :=
  let lift : Fin n → Fin (n + 2) := fun i => ⟨i.val, by omega⟩
  let eqF := (eqBitsPrefix n (vertexBits n u) n (Nat.le_refl n)).mapLeaves lift
  let ltF := (ltBitsPrefix n (vertexBits n u) n (Nat.le_refl n)).mapLeaves lift
  let gtF := (gtBitsPrefix n (vertexBits n u) n (Nat.le_refl n)).mapLeaves lift
  let wUX : BForm (n + 2) := .leaf ⟨n, by omega⟩
  let wXU : BForm (n + 2) := .leaf ⟨n + 1, by omega⟩
  BForm.or eqF (BForm.or (.and ltF wUX) (.and gtF (.neg wXU)))

/-- Size bound for `domByOneForm`. -/
theorem domByOneForm_size {n : Nat} (u : Fin (2 ^ n)) :
    (domByOneForm u).size ≤ 16 * n + 20 := by
  have heq := eqBitsPrefix_size n (vertexBits n u) n (Nat.le_refl n)
  have hlt := ltBitsPrefix_size n (vertexBits n u) n (Nat.le_refl n)
  have hgt := gtBitsPrefix_size n (vertexBits n u) n (Nat.le_refl n)
  unfold domByOneForm BForm.or
  simp only [BForm.size, BForm.size_mapLeaves]
  omega

/-- Exact semantics of `domByOneForm`: evaluates to `true` iff `x = u` or `E.toTournament u x = true`. -/
theorem domByOneForm_eval {n : Nat} (E : ExpTournament n) (u x : Fin (2 ^ n)) :
    (domByOneForm u).eval
      (fun j : Fin (n + 2) =>
        if h : j.val < n then vertexBits n x ⟨j.val, h⟩
        else if j.val = n then E.circuit.evalRel u x
        else E.circuit.evalRel x u) =
    (decide (x = u) || E.toTournament u x) := by
  let σ : Fin (n + 2) → Bool := fun j =>
    if h : j.val < n then vertexBits n x ⟨j.val, h⟩
    else if j.val = n then E.circuit.evalRel u x
    else E.circuit.evalRel x u
  have hcomp : (σ ∘ fun i : Fin n => ⟨i.val, by omega⟩) = vertexBits n x := by
    funext i; simp [σ, i.isLt]
  have heq_val : ((eqBitsPrefix n (vertexBits n u) n (Nat.le_refl n)).mapLeaves
      (fun i : Fin n => ⟨i.val, by omega⟩)).eval σ = decide (x = u) := by
    rw [BForm.eval_mapLeaves, hcomp, eqBitsPrefix_eval]
    have hu : bitsToNat n (vertexBits n u) = u.val := bitsToNat_testBit n u.val u.isLt
    have hx : bitsToNat n (vertexBits n x) = x.val := bitsToNat_testBit n x.val x.isLt
    change decide (bitsToNat n (vertexBits n u) = bitsToNat n (vertexBits n x)) = decide (x = u)
    rw [hu, hx]
    by_cases h : u.val = x.val
    · have hxu : x = u := Fin.ext h.symm
      simp [h, hxu]
    · have hxu : x ≠ u := fun h' => h (congrArg Fin.val h'.symm)
      simp [h, hxu]
  have hlt_val : ((ltBitsPrefix n (vertexBits n u) n (Nat.le_refl n)).mapLeaves
      (fun i : Fin n => ⟨i.val, by omega⟩)).eval σ = decide (u.val < x.val) := by
    rw [BForm.eval_mapLeaves, hcomp, ltBitsPrefix_eval]
    have hu : bitsToNat n (vertexBits n u) = u.val := bitsToNat_testBit n u.val u.isLt
    have hx : bitsToNat n (vertexBits n x) = x.val := bitsToNat_testBit n x.val x.isLt
    change decide (bitsToNat n (vertexBits n u) < bitsToNat n (vertexBits n x)) = _
    rw [hu, hx]
  have hgt_val : ((gtBitsPrefix n (vertexBits n u) n (Nat.le_refl n)).mapLeaves
      (fun i : Fin n => ⟨i.val, by omega⟩)).eval σ = decide (x.val < u.val) := by
    rw [BForm.eval_mapLeaves, hcomp, gtBitsPrefix_eval]
    have hu : bitsToNat n (vertexBits n u) = u.val := bitsToNat_testBit n u.val u.isLt
    have hx : bitsToNat n (vertexBits n x) = x.val := bitsToNat_testBit n x.val x.isLt
    change decide (bitsToNat n (vertexBits n x) < bitsToNat n (vertexBits n u)) = _
    rw [hu, hx]
  have hσn : σ ⟨n, by omega⟩ = E.circuit.evalRel u x := by simp [σ]
  have hσn1 : σ ⟨n + 1, by omega⟩ = E.circuit.evalRel x u := by simp [σ]
  change ((domByOneForm u).eval σ) = _
  dsimp only [domByOneForm]
  rw [BForm.eval_or, BForm.eval_or, BForm.eval, BForm.eval, BForm.eval,
    heq_val, hlt_val, hgt_val, BForm.eval, BForm.eval, hσn, hσn1]
  dsimp only [ExpTournament.toTournament]
  rcases Nat.lt_trichotomy u.val x.val with hlt | heq | hgt
  · have hne : x ≠ u := fun h => by subst h; omega
    have hngt : ¬ x.val < u.val := by omega
    simp [hlt, hne, hngt]
  · have hxu : x = u := Fin.ext heq.symm
    subst hxu; simp
  · have hne : x ≠ u := fun h => by subst h; omega
    have hnlt : ¬ u.val < x.val := by omega
    simp [hgt, hne, hnlt]

/-- Single-vertex domination sub-circuit for `u : Fin (2 ^ n)` starting at gate wire index `next`,
reading input vertex `x` from wires `0 .. n - 1`. -/
def domByOneCircuit {n : Nat} (E : ExpTournament n) (u : Fin (2 ^ n)) (next : Nat) :
    List Gate × Wire :=
  let inUX : Fin (2 * n) → Wire := fun i =>
    if h : i.val < n then .const (vertexBits n u ⟨i.val, h⟩)
    else .var (i.val - n) true
  let inXU : Fin (2 * n) → Wire := fun i =>
    if h : i.val < n then .var i.val true
    else .const (vertexBits n u ⟨i.val - n, by omega⟩)
  let gs1 := instRawGates (2 * n) next inUX E.circuit.gates
  let w1 := outWire (2 * n) next E.circuit.gates.length inUX E.circuit.out
  let off2 := next + E.circuit.gates.length
  let gs2 := instRawGates (2 * n) off2 inXU E.circuit.gates
  let w2 := outWire (2 * n) off2 E.circuit.gates.length inXU E.circuit.out
  let off3 := off2 + E.circuit.gates.length
  let env : Fin (n + 2) → Wire := fun j =>
    if h : j.val < n then .var j.val true
    else if j.val = n then w1
    else w2
  let rc := compile env (domByOneForm u) off3
  (gs1 ++ gs2 ++ rc.1, rc.2)

/-- Gate count bound for `domByOneCircuit`. -/
theorem domByOneCircuit_length_le {n : Nat} (E : ExpTournament n) (u : Fin (2 ^ n)) (next : Nat) :
    (domByOneCircuit E u next).1.length ≤ 2 * E.size + 48 * n + 60 := by
  dsimp only [domByOneCircuit]
  simp only [List.length_append, instRawGates_length]
  have hc := compile_length
    (fun j : Fin (n + 2) =>
      if h : j.val < n then .var j.val true
      else if j.val = n then
        outWire (2 * n) next E.circuit.gates.length
          (fun i : Fin (2 * n) =>
            if h : i.val < n then .const (vertexBits n u ⟨i.val, h⟩) else .var (i.val - n) true)
          E.circuit.out
      else
        outWire (2 * n) (next + E.circuit.gates.length) E.circuit.gates.length
          (fun i : Fin (2 * n) =>
            if h : i.val < n then .var i.val true
            else .const (vertexBits n u ⟨i.val - n, by omega⟩))
          E.circuit.out)
    (domByOneForm u) (next + E.circuit.gates.length + E.circuit.gates.length)
  have hf := domByOneForm_size u
  unfold ExpTournament.size ExpStruct.size
  omega

/-- Exact semantics and wire boundedness of `domByOneCircuit`. -/
theorem domByOneCircuit_spec {n : Nat} (E : ExpTournament n) (u x : Fin (2 ^ n))
    (ws : List Bool) (hn : n ≤ ws.length)
    (hin : ∀ i : Fin n, ws.getD i.val false = vertexBits n x i) :
    (domByOneCircuit E u ws.length).2.eval (evalGates ws (domByOneCircuit E u ws.length).1) =
      (decide (x = u) || E.toTournament u x) ∧
    (domByOneCircuit E u ws.length).2.Bounded
      (ws.length + (domByOneCircuit E u ws.length).1.length) := by
  dsimp only [domByOneCircuit]
  let inUX : Fin (2 * n) → Wire := fun i =>
    if h : i.val < n then .const (vertexBits n u ⟨i.val, h⟩) else .var (i.val - n) true
  let inXU : Fin (2 * n) → Wire := fun i =>
    if h : i.val < n then .var i.val true else .const (vertexBits n u ⟨i.val - n, by omega⟩)
  have hbdUX : ∀ i : Fin (2 * n), (inUX i).Bounded ws.length := by
    intro i; dsimp only [inUX]; split_ifs with h
    · trivial
    · show i.val - n < ws.length; omega
  have hevUX : (List.ofFn fun i : Fin (2 * n) => (inUX i).eval ws) = pairVertexList n u x := by
    apply List.ext_getElem
    · simp [pairVertexList]; omega
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, inUX]
      dsimp only [pairVertexList] at hi2 ⊢
      by_cases h : i < n
      · simp only [h, ↓reduceDIte, Wire.eval]
        rw [List.getElem_append_left (by simp [h])]
        simp
      · simp only [h, ↓reduceDIte, Wire.eval]
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn, List.getElem_ofFn]
        rw [hin ⟨i - n, by simp at hi1; omega⟩]
        simp
  set gs1 := instRawGates (2 * n) ws.length inUX E.circuit.gates
  set ws1 := evalGates ws gs1
  have hl1 : ws1.length = ws.length + E.circuit.gates.length := by
    simp [ws1, gs1, instRawGates_length]
  have hw1 := instRawGates_outWire E.circuit.gates inUX ws hbdUX E.circuit.out
  have hw1_eval : (outWire (2 * n) ws.length E.circuit.gates.length inUX E.circuit.out).eval ws1 =
      E.circuit.evalRel u x := by
    rw [hw1.1, hevUX]; rfl
  have hw1_bd : (outWire (2 * n) ws.length E.circuit.gates.length inUX E.circuit.out).Bounded
      ws1.length := by
    rw [hl1]; exact hw1.2
  have hbdXU : ∀ i : Fin (2 * n), (inXU i).Bounded ws1.length := by
    intro i; dsimp only [inXU]; split_ifs with h
    · show i.val < ws1.length; omega
    · trivial
  have hevXU : (List.ofFn fun i : Fin (2 * n) => (inXU i).eval ws1) = pairVertexList n x u := by
    apply List.ext_getElem
    · simp [pairVertexList]; omega
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, inXU]
      dsimp only [pairVertexList] at hi2 ⊢
      by_cases h : i < n
      · simp only [h, ↓reduceDIte, Wire.eval]
        rw [List.getElem_append_left (by simp [h])]
        simp only [List.getElem_ofFn]
        have hlt : i < ws.length := by omega
        rw [evalGates_getD_lt ws gs1 hlt, hin ⟨i, h⟩]
        simp
      · simp only [h, ↓reduceDIte, Wire.eval]
        rw [List.getElem_append_right (by simp; omega)]
        simp
  set gs2 := instRawGates (2 * n) (ws.length + E.circuit.gates.length) inXU E.circuit.gates
  set ws2 := evalGates ws1 gs2
  have hl2 : ws2.length = ws.length + E.circuit.gates.length + E.circuit.gates.length := by
    simp [ws2, gs2, hl1, instRawGates_length]
  have hw2 := instRawGates_outWire E.circuit.gates inXU ws1 hbdXU E.circuit.out
  rw [hl1] at hw2
  have hw2_eval : (outWire (2 * n) (ws.length + E.circuit.gates.length) E.circuit.gates.length inXU
      E.circuit.out).eval ws2 = E.circuit.evalRel x u := by
    rw [hw2.1, hevXU]; rfl
  have hw2_bd : (outWire (2 * n) (ws.length + E.circuit.gates.length) E.circuit.gates.length inXU
      E.circuit.out).Bounded ws2.length := by
    rw [hl2]; exact hw2.2
  let env : Fin (n + 2) → Wire := fun j =>
    if h : j.val < n then .var j.val true
    else if j.val = n then
      outWire (2 * n) ws.length E.circuit.gates.length inUX E.circuit.out
    else
      outWire (2 * n) (ws.length + E.circuit.gates.length) E.circuit.gates.length inXU E.circuit.out
  have henv_bd : ∀ j : Fin (n + 2), (env j).Bounded ws2.length := by
    intro j; dsimp only [env]; split_ifs with h1 h2
    · show j.val < ws2.length; omega
    · exact hw1_bd.mono (by omega)
    · exact hw2_bd
  have hcomp := compile_spec env (domByOneForm u) ws2 henv_bd
  rw [hl2] at hcomp
  have henv_eval : (fun j : Fin (n + 2) => (env j).eval ws2) =
      (fun j : Fin (n + 2) =>
        if h : j.val < n then vertexBits n x ⟨j.val, h⟩
        else if j.val = n then E.circuit.evalRel u x
        else E.circuit.evalRel x u) := by
    funext j
    dsimp only [env]
    split_ifs with h1 h2
    · simp only [Wire.eval]
      have hlt1 : j.val < ws.length := by omega
      have hlt2 : j.val < ws1.length := by omega
      rw [evalGates_getD_lt ws1 gs2 hlt2, evalGates_getD_lt ws gs1 hlt1, hin ⟨j.val, h1⟩]
      simp
    · rw [Wire.eval_evalGates hw1_bd gs2, hw1_eval]
    · exact hw2_eval
  refine ⟨?_, ?_⟩
  · rw [evalGates_append, evalGates_append]
    change (compile env (domByOneForm u) (ws.length + E.circuit.gates.length + E.circuit.gates.length)).2.eval
      (evalGates ws2 (compile env (domByOneForm u)
        (ws.length + E.circuit.gates.length + E.circuit.gates.length)).1) = _
    rw [hcomp.1, henv_eval]
    exact domByOneForm_eval E u x
  · have hlen_eq : ws.length + (gs1 ++ gs2 ++ (compile env (domByOneForm u)
        (ws.length + E.circuit.gates.length + E.circuit.gates.length)).1).length =
        ws.length + E.circuit.gates.length + E.circuit.gates.length +
        (compile env (domByOneForm u)
          (ws.length + E.circuit.gates.length + E.circuit.gates.length)).1.length := by
      simp only [List.length_append, gs1, gs2, instRawGates_length]; omega
    exact hlen_eq ▸ hcomp.2

/-- Accumulating domination-check circuit over a list `D` of candidate dominators, starting at
wire offset `next` with running disjunction wire `acc`. -/
def domCheckCircuitAux {n : Nat} (E : ExpTournament n) :
    List (Fin (2 ^ n)) → Nat → Wire → List Gate × Wire
  | [], _, acc => ([], acc)
  | u :: rest, next, acc =>
      let r1 := domByOneCircuit E u next
      let r2 := orW (next + r1.1.length) acc r1.2
      let r3 := domCheckCircuitAux E rest (next + r1.1.length + r2.1.length) r2.2
      (r1.1 ++ r2.1 ++ r3.1, r3.2)

/-- **Circuit-Compressed Dominating-Set Check Circuit (`domCheckCircuit E D`):**
an `n`-input Boolean circuit taking the `n`-bit encoding of a vertex `x : Fin (2 ^ n)` and
outputting `true` iff `x ∈ D ∨ ∃ u ∈ D, E.toTournament u x = true`. -/
def domCheckCircuit {n : Nat} (E : ExpTournament n) (D : List (Fin (2 ^ n))) : List Gate × Wire :=
  domCheckCircuitAux E D n (.const false)

/-- Gate count upper bound for `domCheckCircuitAux`. -/
theorem domCheckCircuitAux_length_le {n : Nat} (E : ExpTournament n) :
    ∀ (D : List (Fin (2 ^ n))) (next : Nat) (acc : Wire),
      (domCheckCircuitAux E D next acc).1.length ≤ D.length * (2 * E.size + 48 * n + 61)
  | [], _, _ => by simp [domCheckCircuitAux]
  | u :: rest, next, acc => by
      dsimp only [domCheckCircuitAux]
      simp only [List.length_append, List.length_cons]
      have h1 := domByOneCircuit_length_le E u next
      have h2 := orW_length (next + (domByOneCircuit E u next).1.length) acc
        (domByOneCircuit E u next).2
      have h3 := domCheckCircuitAux_length_le E rest
        (next + (domByOneCircuit E u next).1.length +
          (orW (next + (domByOneCircuit E u next).1.length) acc (domByOneCircuit E u next).2).1.length)
        (orW (next + (domByOneCircuit E u next).1.length) acc (domByOneCircuit E u next).2).2
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Polynomial Gate-Count Bound (`domCheckCircuit_length_le`):**
`domCheckCircuit E D` has at most `D.length * (2 * E.size + 48 * n + 61)` gates, completely
independent of the exponential vertex count `2 ^ n`. -/
theorem domCheckCircuit_length_le {n : Nat} (E : ExpTournament n) (D : List (Fin (2 ^ n))) :
    (domCheckCircuit E D).1.length ≤ D.length * (2 * E.size + 48 * n + 61) :=
  domCheckCircuitAux_length_le E D n (.const false)

/-- Exact semantics and boundedness of `domCheckCircuitAux`. -/
theorem domCheckCircuitAux_spec {n : Nat} (E : ExpTournament n) (x : Fin (2 ^ n)) :
    ∀ (D : List (Fin (2 ^ n))) (ws : List Bool) (acc : Wire),
      n ≤ ws.length →
      (∀ i : Fin n, ws.getD i.val false = vertexBits n x i) →
      acc.Bounded ws.length →
      (domCheckCircuitAux E D ws.length acc).2.eval
        (evalGates ws (domCheckCircuitAux E D ws.length acc).1) =
        (acc.eval ws || D.any fun u => decide (x = u) || E.toTournament u x) ∧
      (domCheckCircuitAux E D ws.length acc).2.Bounded
        (ws.length + (domCheckCircuitAux E D ws.length acc).1.length)
  | [], ws, acc, _, _, hacc => by
      simp [domCheckCircuitAux, evalGates, hacc]
  | u :: rest, ws, acc, hn, hin, hacc => by
      dsimp only [domCheckCircuitAux]
      set r1 := domByOneCircuit E u ws.length
      set ws1 := evalGates ws r1.1
      have hl1 : ws1.length = ws.length + r1.1.length := by simp [ws1]
      obtain ⟨hr1_ev, hr1_bd⟩ := domByOneCircuit_spec E u x ws hn hin
      have hacc1 : acc.Bounded ws1.length := hacc.mono (by omega)
      have hr1_bd' : r1.2.Bounded ws1.length := by rw [hl1]; exact hr1_bd
      obtain ⟨hr2_ev, hr2_bd⟩ := orW_spec ws1 acc r1.2 hacc1 hr1_bd'
      rw [hl1] at hr2_ev hr2_bd
      set r2 := orW (ws.length + r1.1.length) acc r1.2
      set ws2 := evalGates ws1 r2.1
      have hl2 : ws2.length = ws.length + r1.1.length + r2.1.length := by simp [ws2, hl1]
      have hin2 : ∀ i : Fin n, ws2.getD i.val false = vertexBits n x i := by
        intro i
        have hlt1 : i.val < ws.length := by omega
        have hlt2 : i.val < ws1.length := by omega
        rw [evalGates_getD_lt ws1 r2.1 hlt2, evalGates_getD_lt ws r1.1 hlt1, hin i]
      have hr2_bd' : r2.2.Bounded ws2.length := by rw [hl2]; exact hr2_bd
      obtain ⟨hr3_ev, hr3_bd⟩ :=
        domCheckCircuitAux_spec E x rest ws2 r2.2 (by omega) hin2 hr2_bd'
      rw [hl2] at hr3_ev hr3_bd
      refine ⟨?_, ?_⟩
      · rw [evalGates_append, evalGates_append]
        change (domCheckCircuitAux E rest (ws.length + r1.1.length + r2.1.length) r2.2).2.eval
          (evalGates ws2 (domCheckCircuitAux E rest (ws.length + r1.1.length + r2.1.length) r2.2).1) = _
        rw [hr3_ev, hr2_ev, Wire.eval_evalGates hacc r1.1, hr1_ev]
        simp [List.any_cons, Bool.or_assoc]
      · simp only [List.length_append, ← Nat.add_assoc]
        exact hr3_bd

/-- Exact semantics and wire boundedness of `domCheckCircuit E D` on any vertex `x : Fin (2 ^ n)`. -/
theorem domCheckCircuit_spec {n : Nat} (E : ExpTournament n) (D : List (Fin (2 ^ n)))
    (x : Fin (2 ^ n)) :
    (domCheckCircuit E D).2.eval
      (evalGates (List.ofFn (vertexBits n x)) (domCheckCircuit E D).1) =
      (decide (x ∈ D) || D.any fun u => E.toTournament u x) ∧
    (domCheckCircuit E D).2.Bounded (n + (domCheckCircuit E D).1.length) := by
  have hlen : (List.ofFn (vertexBits n x)).length = n := by simp
  have hin : ∀ i : Fin n, (List.ofFn (vertexBits n x)).getD i.val false = vertexBits n x i := by
    intro i; simp [List.getD_eq_getElem?_getD, i.isLt]
  have h := domCheckCircuitAux_spec E x D (List.ofFn (vertexBits n x)) (.const false)
    (by omega) hin trivial
  rw [hlen] at h
  refine ⟨?_, h.2⟩
  dsimp only [domCheckCircuit]
  rw [h.1]
  simp only [Wire.eval_const, Bool.false_or]
  clear h hlen hin
  induction D with
  | nil => rfl
  | cons u rest ih =>
      simp only [List.any_cons, List.mem_cons]
      by_cases hxu : x = u
      · simp [hxu]
      · simp only [hxu, false_or, decide_false, Bool.false_or]
        cases hE : E.toTournament u x <;> simp [hE, ih]

/-- **Circuit-Compressed Dominating-Set Certificate CNF (`domCertCNF E D`):**
the Tseitin certificate CNF of `domCheckCircuit E D` over `n + (domCheckCircuit E D).1.length`
variables. Its unsatisfiability certifies that `D` dominates all `2 ^ n` vertices of `E`. -/
def domCertCNF {n : Nat} (E : ExpTournament n) (D : List (Fin (2 ^ n))) :
    CNF (n + (domCheckCircuit E D).1.length) :=
  certCNF n (domCheckCircuit E D).1 (domCheckCircuit E D).2

/-- **Polynomial Size of `domCertCNF E D` (`domCertCNF_size_le`):**
`cnfSize (domCertCNF E D) ≤ 12 * (D.length * (2 * E.size + 48 * n + 61)) + 2`, exponentially
smaller than the `2 ^ n` vertices of `E` when `D.length ≤ n` and `E.size = poly(n)`. -/
theorem domCertCNF_size_le {n : Nat} (E : ExpTournament n) (D : List (Fin (2 ^ n))) :
    cnfSize (domCertCNF E D) ≤ 12 * (D.length * (2 * E.size + 48 * n + 61)) + 2 :=
  Nat.le_trans (cnfSize_certCNF n (domCheckCircuit E D).1 (domCheckCircuit E D).2)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (domCheckCircuit_length_le E D)) 2)

/-- **Exact Semantic Equivalence (`domCertCNF_unsat_iff_isDominatingSet`):**
`domCertCNF E D` is unsatisfiable iff `D` is a dominating set of the `2 ^ n`-vertex tournament
`E.toTournament`. -/
theorem domCertCNF_unsat_iff_isDominatingSet {n : Nat} (E : ExpTournament n)
    (D : List (Fin (2 ^ n))) :
    (domCertCNF E D).Unsatisfiable ↔ IsDominatingSet E.toTournament D := by
  have hbd : (domCheckCircuit E D).2.Bounded (n + (domCheckCircuit E D).1.length) :=
    (domCheckCircuit_spec E D ⟨0, Nat.two_pow_pos n⟩).2
  rw [domCertCNF, certCNF_unsat_iff hbd]
  constructor
  · intro hall x
    have ht := hall (List.ofFn (vertexBits n x)) (by simp)
    rw [(domCheckCircuit_spec E D x).1] at ht
    rcases Bool.or_eq_true _ _ |>.mp ht with hmem | hdom
    · exact Or.inl (of_decide_eq_true hmem)
    · obtain ⟨u, hu, huv⟩ := List.any_eq_true.mp hdom
      exact Or.inr ⟨u, hu, huv⟩
  · intro hdom ws hlen
    let b : Fin n → Bool := fun i => ws.getD i.val false
    let x : Fin (2 ^ n) := bitsToVertex n b
    have hws_eq : ws = List.ofFn (vertexBits n x) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        have hin : i < n := by omega
        simp only [List.getElem_ofFn, x, vertexBits_bitsToVertex, b, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi1, Option.getD_some]
    rw [hws_eq, (domCheckCircuit_spec E D x).1]
    rcases hdom x with hxD | ⟨u, huD, hux⟩
    · simp [hxD]
    · exact Bool.or_eq_true _ _ |>.mpr (Or.inr (List.any_eq_true.mpr ⟨u, huD, hux⟩))

/-- A **Succinct Implicit Dominating-Set Certificate (`SuccinctDomSetCert Q E`)** in proof system
`Q : CNFProofSystem`: a duplicate-free list `domSet` of `≤ n` vertices together with a `Q`-refutation
of the polynomial-size certificate CNF `domCertCNF E domSet`. -/
structure SuccinctDomSetCert (Q : CNFProofSystem) {n : Nat} (E : ExpTournament n) where
  -- Candidate dominating set of at most `n` vertices.
  domSet : List (Fin (2 ^ n))
  -- Duplicate-freeness of the candidate dominating set.
  nodup : domSet.Nodup
  -- Logarithmic cardinality bound `|domSet| ≤ n`.
  len_le : domSet.length ≤ n
  -- `Q`-refutation of the succinct certificate CNF `domCertCNF E domSet`.
  cert : Q.Proof (domCertCNF E domSet)

/-- **Unconditional Soundness of Succinct Dominating-Set Certificates (`succinctDomSetCert_sound`):**
every `SuccinctDomSetCert Q E` certifies that `c.domSet` is a dominating set of the `2 ^ n`-vertex
tournament `E.toTournament` of size `≤ n`. -/
theorem succinctDomSetCert_sound {Q : CNFProofSystem} {n : Nat} {E : ExpTournament n}
    (c : SuccinctDomSetCert Q E) :
    IsDominatingSet E.toTournament c.domSet ∧ c.domSet.length ≤ n :=
  ⟨(domCertCNF_unsat_iff_isDominatingSet E c.domSet).mp (Q.sound c.cert), c.len_le⟩

/-- Lifting an `ER`-certified `SuccinctDomSetCert erSystem E` into a tree-shaped implicit resolution
refutation `ImplicitProof resFormat erSystem .tree (domCertCNF E c.domSet)`. -/
theorem succinctDomSetCert_to_iTreeRes {n : Nat} {E : ExpTournament n}
    (c : SuccinctDomSetCert erSystem E) :
    ∃ ρ : ImplicitProof resFormat erSystem .tree (domCertCNF E c.domSet),
      ρ.k = n + (domCheckCircuit E c.domSet).1.length ∧
      ρ.L = n + (domCheckCircuit E c.domSet).1.length ∧
      (unfoldGens ρ.gens).Valid resFormat (domCertCNF E c.domSet) ∧
      Fintype.card (Fin (ρ.L + 1) × (Fin ρ.k → Bool)) =
        (n + (domCheckCircuit E c.domSet).1.length + 1) *
          2 ^ (n + (domCheckCircuit E c.domSet).1.length) ∧
      ρ.size ≤ 2 * (n + (domCheckCircuit E c.domSet).1.length) + 1 +
        (n + (domCheckCircuit E c.domSet).1.length + 1) *
          (4 * (n + (domCheckCircuit E c.domSet).1.length) +
            (c.cert.size + 5 * cnfSize (domCertCNF E c.domSet) + 1)) := by
  obtain ⟨ρ, hk, hL, hsz⟩ := iTreeRes_of_er c.cert
  obtain ⟨hval, hcard⟩ := implicitProof_unfold ρ
  refine ⟨ρ, hk, hL, hval, ?_, hsz⟩
  rw [hcard, hk, hL]

/-! ### Concrete Exponential Compression Witness: `kingExpTournament n` -/

/-- The **King Exponential Tournament (`kingExpTournament n`)** on `2 ^ n` vertices: presented by
the `0`-gate constant-`true` circuit, so `u` beats `v` iff `u < v` and vertex `0` dominates all
`2 ^ n` vertices. -/
def kingExpTournament (n : Nat) : ExpTournament n :=
  ⟨⟨[], .const true⟩⟩

/-- Vertex `0` alone dominates all `2 ^ n` vertices of `kingExpTournament n`. -/
theorem kingExpTournament_zero_dominates (n : Nat) :
    IsDominatingSet (kingExpTournament n).toTournament [⟨0, Nat.two_pow_pos n⟩] := by
  intro v
  by_cases hv : v.val = 0
  · left; exact List.mem_singleton.mpr (Fin.ext hv)
  · right
    refine ⟨⟨0, Nat.two_pow_pos n⟩, List.mem_singleton_self _, ?_⟩
    have hpos : 0 < v.val := Nat.pos_of_ne_zero hv
    simp [kingExpTournament, ExpTournament.toTournament, ExpStruct.evalRel, evalGates,
      Wire.eval, hpos]

/-- Helper builder for constructing valid `DAGResProof` derivations step by step. -/
private structure DAGResBuilder {N : Nat} (F : CNF N) where
  steps : List (DAGResStep N)
  valid : dagStepsValid F [] steps = true

private def DAGResBuilder.empty {N : Nat} (F : CNF N) : DAGResBuilder F :=
  ⟨[], rfl⟩

private def DAGResBuilder.clauses {N : Nat} {F : CNF N} (b : DAGResBuilder F) : List (Clause N) :=
  b.steps.map DAGResStep.clause

private theorem dagStepsValid_append_local {N : Nat} (F : CNF N)
    (prev : List (Clause N)) (s₁ s₂ : List (DAGResStep N)) :
    dagStepsValid F prev (s₁ ++ s₂) =
      (dagStepsValid F prev s₁ && dagStepsValid F (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [dagStepsValid]
  | cons s ss ih =>
      simp only [List.cons_append, dagStepsValid, List.map_cons, ih, Bool.and_assoc,
        List.append_assoc, List.cons_append, List.nil_append]

private def DAGResBuilder.push {N : Nat} {F : CNF N} (b : DAGResBuilder F) (s : DAGResStep N)
    (hs : s.isValid F b.clauses = true) : DAGResBuilder F where
  steps := b.steps ++ [s]
  valid := by
    rw [dagStepsValid_append_local, b.valid, Bool.true_and]
    simpa [DAGResBuilder.clauses, dagStepsValid] using hs

private theorem DAGResBuilder.push_length {N : Nat} {F : CNF N} (b : DAGResBuilder F)
    (s : DAGResStep N) (hs : s.isValid F b.clauses = true) :
    (b.push s hs).steps.length = b.steps.length + 1 := by
  simp [DAGResBuilder.push]

private def DAGResBuilder.HasClause {N : Nat} {F : CNF N} (b : DAGResBuilder F)
    (i : Nat) (c : Clause N) : Prop :=
  b.clauses[i]? = some c

private theorem DAGResBuilder.hasClause_push_self {N : Nat} {F : CNF N} (b : DAGResBuilder F)
    (s : DAGResStep N) (hs : s.isValid F b.clauses = true) :
    (b.push s hs).HasClause b.steps.length s.clause := by
  dsimp only [DAGResBuilder.HasClause, DAGResBuilder.clauses, DAGResBuilder.push]
  rw [List.map_append, List.getElem?_append_right (by simp)]
  simp

private theorem DAGResBuilder.hasClause_push_old {N : Nat} {F : CNF N} (b : DAGResBuilder F)
    (s : DAGResStep N) (hs : s.isValid F b.clauses = true) {i : Nat} {c : Clause N}
    (hi : b.HasClause i c) : (b.push s hs).HasClause i c := by
  dsimp only [DAGResBuilder.HasClause, DAGResBuilder.clauses, DAGResBuilder.push] at hi ⊢
  have hlt : i < (b.steps.map DAGResStep.clause).length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi
    cases hi
  rw [List.map_append, List.getElem?_append_left hlt]
  exact hi

private def DAGResBuilder.pushAx {N : Nat} {F : CNF N} (b : DAGResBuilder F) (c : Clause N)
    (hc : c ∈ F) : DAGResBuilder F :=
  b.push (.axiomClause c) (by simpa [DAGResStep.isValid] using hc)

private def DAGResBuilder.pushRes {N : Nat} {F : CNF N} (b : DAGResBuilder F)
    (i j : Nat) (v : Fin N) (cL cR c : Clause N)
    (hi : b.HasClause i cL) (hj : b.HasClause j cR)
    (hL : ⟨v, true⟩ ∈ cL) (hR : ⟨v, false⟩ ∈ cR)
    (hsL : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c)
    (hsR : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c) : DAGResBuilder F :=
  b.push (.resolve v i j c) (by
    dsimp only [DAGResStep.isValid]
    dsimp only [DAGResBuilder.HasClause] at hi hj
    rw [hi, hj]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    exact ⟨⟨⟨hL, hR⟩, fun lt hlt => hsL lt hlt⟩, fun lt hlt => hsR lt hlt⟩)

private theorem vertexBits_zero_eq (n : Nat) :
    vertexBits n ⟨0, Nat.two_pow_pos n⟩ = fun _ => false := by
  funext i; simp [vertexBits]

private theorem compile_gtBitsPrefix_zero (n : Nat) (env : Fin n → Wire) :
    ∀ (k : Nat) (hk : k ≤ n) (next : Nat),
      compile env (gtBitsPrefix n (fun _ => false) k hk) next = ([], .const false)
  | 0, _, _ => rfl
  | k + 1, hk, next => by
      simp only [gtBitsPrefix, Bool.false_eq_true, ↓reduceIte, compile,
        compile_gtBitsPrefix_zero n env k (Nat.le_of_lt hk), andW, or_true, ↓reduceIte,
        List.append_nil]

private theorem compile_mapLeaves {m m' : Nat} (f : Fin m → Fin m') (env : Fin m' → Wire) :
    ∀ (e : BForm m) (next : Nat),
      compile env (e.mapLeaves f) next = compile (env ∘ f) e next
  | .leaf _, _ => rfl
  | .const _, _ => rfl
  | .neg a, next => by
      simp only [BForm.mapLeaves, compile, compile_mapLeaves f env a next]
  | .and a b, next => by
      simp only [BForm.mapLeaves, compile, compile_mapLeaves f env a next,
        compile_mapLeaves f env b]
  | .iff a b, next => by
      simp only [BForm.mapLeaves, compile, compile_mapLeaves f env a next,
        compile_mapLeaves f env b]

private def shiftWireFrom (base delta : Nat) : Wire → Wire
  | .const b => .const b
  | .var i p => if i < base then .var i p else .var (i + delta) p

private theorem andW_const_true_right (next : Nat) (a : Wire) :
    andW next a (.const true) = ([], a) := by
  unfold andW
  cases a with
  | const b => cases b <;> rfl
  | var _ _ => rfl

private theorem orW_const_false_left (next : Nat) (b : Wire) :
    orW next (.const false) b = ([], b) := by
  unfold orW andW
  cases b with
  | const c => cases c <;> rfl
  | var _ p => cases p <;> rfl

/-- Exact structural correspondence between `compile` of `eqBitsPrefix` and `ltBitsPrefix` on the
all-`false` bit-vector `0`: identical gate list shifted by `off₂ - off₁`, with negated output wire,
and every gate input is a variable wire (never a constant). -/
private theorem compile_eq_lt_zero_corresp (n : Nat) (env : Fin n → Wire)
    (henv : ∀ i : Fin n, ∃ idx < n, env i = .var idx true) :
    ∀ (k : Nat) (hk : k ≤ n) (off₁ off₂ : Nat),
      n ≤ off₁ → off₁ ≤ off₂ →
      let rEq := compile env (eqBitsPrefix n (fun _ => false) k hk) off₁
      let rLt := compile env (ltBitsPrefix n (fun _ => false) k hk) off₂
      rEq.1.length ≤ k ∧
      rLt.1 = rEq.1.map (fun g => (shiftWireFrom off₁ (off₂ - off₁) g.1,
                                    shiftWireFrom off₁ (off₂ - off₁) g.2)) ∧
      rLt.2 = (shiftWireFrom off₁ (off₂ - off₁) rEq.2).neg ∧
      rEq.2.Bounded (off₁ + rEq.1.length) ∧
      (∀ j : Nat, (hj : j < rEq.1.length) →
        (∃ a pa, (rEq.1[j]'hj).1 = .var a pa ∧ a < off₁ + j) ∧
        (∃ b pb, (rEq.1[j]'hj).2 = .var b pb ∧ b < off₁ + j))
  | 0, _, off₁, off₂, _, _ => by
      refine ⟨Nat.le_refl 0, rfl, rfl, trivial, fun _ hj => by cases hj⟩
  | k + 1, hk, off₁, off₂, hoff₁, hoff₂ => by
      have ih := compile_eq_lt_zero_corresp n env henv k (Nat.le_of_lt hk) off₁ off₂ hoff₁ hoff₂
      set rEq0 := compile env (eqBitsPrefix n (fun _ => false) k (Nat.le_of_lt hk)) off₁
      set rLt0 := compile env (ltBitsPrefix n (fun _ => false) k (Nat.le_of_lt hk)) off₂
      obtain ⟨hlen0, hgs0, hout0, hbd0, hstep0⟩ := ih
      obtain ⟨idx, hidx, hidx_eq⟩ := henv ⟨k, hk⟩
      have hlen_lt0 : rLt0.1.length = rEq0.1.length := by rw [hgs0, List.length_map]
      have hshift_idx : shiftWireFrom off₁ (off₂ - off₁) (.var idx false) = .var idx false := by
        have hlt : idx < off₁ := by omega
        simp [shiftWireFrom, hlt]
      have hneg_lt0 : rLt0.2.neg = shiftWireFrom off₁ (off₂ - off₁) rEq0.2 := by
        rw [hout0, Wire.neg_neg]
      have hEq_unfold : compile env (eqBitsPrefix n (fun _ => false) (k + 1) hk) off₁ =
          let rc := andW (off₁ + rEq0.1.length) (.var idx false) rEq0.2
          (rEq0.1 ++ rc.1, rc.2) := by
        simp [eqBitsPrefix, compile, hidx_eq, Wire.neg, rEq0]
      have hLt_unfold : compile env (ltBitsPrefix n (fun _ => false) (k + 1) hk) off₂ =
          let rc := andW (off₂ + rLt0.1.length) (.var idx false) rLt0.2.neg
          (rLt0.1 ++ rc.1, rc.2.neg) := by
        simp [ltBitsPrefix, BForm.or, compile, hidx_eq, Wire.neg, rLt0]
      rw [hEq_unfold, hLt_unfold, hlen_lt0, hneg_lt0]
      have hshift_eq_const : ∀ b : Bool,
          shiftWireFrom off₁ (off₂ - off₁) rEq0.2 = .const b ↔ rEq0.2 = .const b := by
        intro b
        cases hw : rEq0.2 with
        | const c => simp [shiftWireFrom]
        | var i p => dsimp only [shiftWireFrom]; split_ifs <;> simp
      have hshift_eq_idx :
          shiftWireFrom off₁ (off₂ - off₁) rEq0.2 = .var idx false ↔ rEq0.2 = .var idx false := by
        cases hw : rEq0.2 with
        | const c => simp [shiftWireFrom]
        | var i p =>
            dsimp only [shiftWireFrom]
            split_ifs with hi
            · simp
            · constructor
              · intro h; injection h with hi' _; omega
              · intro h; injection h with hi' _; omega
      have hrc_and :
          let rc1 := andW (off₁ + rEq0.1.length) (.var idx false) rEq0.2
          let rc2 := andW (off₂ + rEq0.1.length) (.var idx false)
            (shiftWireFrom off₁ (off₂ - off₁) rEq0.2)
          rc1.1.length ≤ 1 ∧
          rc2.1 = rc1.1.map (fun g => (shiftWireFrom off₁ (off₂ - off₁) g.1,
                                        shiftWireFrom off₁ (off₂ - off₁) g.2)) ∧
          rc2.2 = shiftWireFrom off₁ (off₂ - off₁) rc1.2 ∧
          rc1.2.Bounded (off₁ + (rEq0.1 ++ rc1.1).length) ∧
          (∀ j : Nat, (hj : j < rc1.1.length) →
            (∃ a pa, (rc1.1[j]'hj).1 = .var a pa ∧ a < off₁ + rEq0.1.length + j) ∧
            (∃ b pb, (rc1.1[j]'hj).2 = .var b pb ∧ b < off₁ + rEq0.1.length + j)) := by
        dsimp only [andW]
        have heq_iff : Wire.var idx false = shiftWireFrom off₁ (off₂ - off₁) rEq0.2 ↔
            Wire.var idx false = rEq0.2 := by
          constructor <;> intro h <;> [exact (hshift_eq_idx.mp h.symm).symm;
            exact (hshift_eq_idx.mpr h.symm).symm]
        by_cases h1 : rEq0.2 = .const false
        · have h1' : shiftWireFrom off₁ (off₂ - off₁) rEq0.2 = .const false :=
            (hshift_eq_const false).mpr h1
          simp [h1, h1', shiftWireFrom, Wire.Bounded]
        · have h1' : shiftWireFrom off₁ (off₂ - off₁) rEq0.2 ≠ .const false :=
            fun h => h1 ((hshift_eq_const false).mp h)
          by_cases h2 : rEq0.2 = .const true
          · rw [h2]
            have hidx_lt : idx < off₁ + (rEq0.1 ++ []).length := by simp; omega
            refine ⟨by simp, by simp [shiftWireFrom], by simp [shiftWireFrom, hshift_idx]; omega,
              ?_, fun _ hj => by simp at hj⟩
            simpa [Wire.Bounded] using hidx_lt
          · have h2' : shiftWireFrom off₁ (off₂ - off₁) rEq0.2 ≠ .const true :=
              fun h => h2 ((hshift_eq_const true).mp h)
            by_cases h3 : Wire.var idx false = rEq0.2
            · rw [← h3]
              have hidx_lt : idx < off₁ + (rEq0.1 ++ []).length := by simp; omega
              refine ⟨by simp, by simp [hshift_idx], by simp [hshift_idx], ?_,
                fun _ hj => by simp at hj⟩
              simpa [Wire.Bounded] using hidx_lt
            · have h3' : Wire.var idx false ≠ shiftWireFrom off₁ (off₂ - off₁) rEq0.2 :=
                fun h => h3 (heq_iff.mp h)
              simp only [h1, h1', h2, h2', h3, h3', false_or, reduceCtorEq, ↓reduceIte,
                List.length_singleton, Nat.le_refl, List.map_cons, List.map_nil, hshift_idx,
                List.length_append, true_and]
              have hge_off : ¬ (off₁ + rEq0.1.length < off₁) := by omega
              have hadd_eq : off₁ + rEq0.1.length + (off₂ - off₁) = off₂ + rEq0.1.length := by omega
              refine ⟨?_, ?_, ?_⟩
              · simp [shiftWireFrom, hge_off, hadd_eq]
              · show off₁ + rEq0.1.length < off₁ + (rEq0.1.length + 1); omega
              · intro j hj
                have hj0 : j = 0 := by omega
                subst hj0
                dsimp only [List.getElem_cons_zero]
                refine ⟨⟨idx, false, rfl, by omega⟩, ?_⟩
                cases hw : rEq0.2 with
                | const c =>
                    cases c
                    · exact absurd hw h1
                    · exact absurd hw h2
                | var b pb =>
                    rw [hw] at hbd0
                    exact ⟨b, pb, rfl, by simpa [Wire.Bounded] using hbd0⟩
      obtain ⟨hrc_len, hrc_gs, hrc_out, hrc_bd, hrc_step⟩ := hrc_and
      dsimp only
      refine ⟨by simp; omega, ?_, ?_, hrc_bd, ?_⟩
      · rw [List.map_append, hgs0, hrc_gs]
      · rw [hrc_out]
      · intro j hj
        by_cases hj0 : j < rEq0.1.length
        · rw [List.getElem_append_left hj0]
          exact hstep0 j hj0
        · rw [List.getElem_append_right (Nat.le_of_not_lt hj0)]
          have hs := hrc_step (j - rEq0.1.length) (by simp at hj; omega)
          have heq : off₁ + rEq0.1.length + (j - rEq0.1.length) = off₁ + j := by omega
          rw [heq] at hs
          exact hs

private theorem gateCNF_subset_tseitinCNF {N : Nat} :
    ∀ (pos : Nat) (gs : List Gate) (j : Nat) (hj : j < gs.length) (c : Clause N),
      c ∈ gateCNF N (pos + j) (gs[j]'hj) → c ∈ tseitinCNF N pos gs
  | _, [], _, hj, _, _ => by cases hj
  | pos, g :: gs, 0, _, c, hc => by
      simp only [Nat.add_zero, List.getElem_cons_zero] at hc
      exact List.mem_append_left _ hc
  | pos, g :: gs, j + 1, hj, c, hc => by
      simp only [List.getElem_cons_succ] at hc
      have hpos : pos + (j + 1) = (pos + 1) + j := by omega
      rw [hpos] at hc
      exact List.mem_append_right _ (gateCNF_subset_tseitinCNF (pos + 1) gs j (by simp at hj; omega) c hc)

private theorem gateCNF_var_clauses {N pos a b : Nat} {pa pb : Bool}
    (hpos : pos < N) (ha : a < pos) (hb : b < pos) :
    let z : Fin N := ⟨pos, hpos⟩
    let fa : Fin N := ⟨a, Nat.lt_trans ha hpos⟩
    let fb : Fin N := ⟨b, Nat.lt_trans hb hpos⟩
    [⟨z, false⟩, ⟨fa, pa⟩] ∈ gateCNF N pos (.var a pa, .var b pb) ∧
    [⟨z, false⟩, ⟨fb, pb⟩] ∈ gateCNF N pos (.var a pa, .var b pb) ∧
    [⟨z, true⟩, ⟨fa, !pa⟩, ⟨fb, !pb⟩] ∈ gateCNF N pos (.var a pa, .var b pb) := by
  have haN : a < N := Nat.lt_trans ha hpos
  have hbN : b < N := Nat.lt_trans hb hpos
  refine ⟨?_, ?_, ?_⟩
  · unfold gateCNF
    refine List.mem_filterMap.mpr ⟨some [⟨⟨pos, hpos⟩, false⟩, ⟨⟨a, haN⟩, pa⟩], ?_, rfl⟩
    have hc : wiresClause N [(Wire.var pos true).neg, (Wire.var a pa).clamp pos] =
        some [⟨⟨pos, hpos⟩, false⟩, ⟨⟨a, haN⟩, pa⟩] := by
      simp [Wire.neg, Wire.clamp, ha, wiresClause, hpos, haN]
    rw [← hc]; exact List.mem_cons_self
  · unfold gateCNF
    refine List.mem_filterMap.mpr ⟨some [⟨⟨pos, hpos⟩, false⟩, ⟨⟨b, hbN⟩, pb⟩], ?_, rfl⟩
    have hc : wiresClause N [(Wire.var pos true).neg, (Wire.var b pb).clamp pos] =
        some [⟨⟨pos, hpos⟩, false⟩, ⟨⟨b, hbN⟩, pb⟩] := by
      simp [Wire.neg, Wire.clamp, hb, wiresClause, hpos, hbN]
    rw [← hc]; exact List.mem_cons_of_mem _ List.mem_cons_self
  · unfold gateCNF
    refine List.mem_filterMap.mpr ⟨some [⟨⟨pos, hpos⟩, true⟩, ⟨⟨a, haN⟩, !pa⟩, ⟨⟨b, hbN⟩, !pb⟩],
      ?_, rfl⟩
    have hc : wiresClause N [Wire.var pos true, ((Wire.var a pa).clamp pos).neg,
        ((Wire.var b pb).clamp pos).neg] =
        some [⟨⟨pos, hpos⟩, true⟩, ⟨⟨a, haN⟩, !pa⟩, ⟨⟨b, hbN⟩, !pb⟩] := by
      simp [Wire.neg, Wire.clamp, ha, hb, wiresClause, hpos, haN, hbN]
    rw [← hc]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Symmetric equivalence-clause predicate in a `DAGResBuilder`: either `v₁ = v₂` or both
implication clauses `[¬v₁, v₂]` and `[¬v₂, v₁]` have already been derived. -/
private def BuilderHasEquiv {N : Nat} {F : CNF N} (b : DAGResBuilder F) (v₁ v₂ : Fin N) : Prop :=
  v₁ = v₂ ∨ (∃ i₁ i₂, b.HasClause i₁ [⟨v₁, false⟩, ⟨v₂, true⟩] ∧
                       b.HasClause i₂ [⟨v₂, false⟩, ⟨v₁, true⟩])

private theorem BuilderHasEquiv.symm {N : Nat} {F : CNF N} {b : DAGResBuilder F} {v₁ v₂ : Fin N}
    (h : BuilderHasEquiv b v₁ v₂) : BuilderHasEquiv b v₂ v₁ :=
  h.elim (fun heq => Or.inl heq.symm) (fun ⟨i₁, i₂, h1, h2⟩ => Or.inr ⟨i₂, i₁, h2, h1⟩)

private theorem BuilderHasEquiv.mono {N : Nat} {F : CNF N} {b₁ b₂ : DAGResBuilder F}
    (hpres : ∀ i c, b₁.HasClause i c → b₂.HasClause i c) {v₁ v₂ : Fin N}
    (h : BuilderHasEquiv b₁ v₁ v₂) : BuilderHasEquiv b₂ v₁ v₂ :=
  h.elim Or.inl (fun ⟨i₁, i₂, h1, h2⟩ => Or.inr ⟨i₁, i₂, hpres _ _ h1, hpres _ _ h2⟩)

private theorem deriveOneSide {N : Nat} {F : CNF N}
    (b : DAGResBuilder F) (u v₁ v₂ : Fin N) (pv : Bool)
    (hax : [⟨u, false⟩, ⟨v₁, pv⟩] ∈ F) (hEq : BuilderHasEquiv b v₁ v₂) :
    ∃ b' : DAGResBuilder F,
      b'.steps.length ≤ b.steps.length + 2 ∧
      (∀ i c, b.HasClause i c → b'.HasClause i c) ∧
      ∃ k, b'.HasClause k [⟨u, false⟩, ⟨v₂, pv⟩] := by
  rcases hEq with rfl | ⟨i₁, i₂, hi₁, hi₂⟩
  · let b1 := b.pushAx [⟨u, false⟩, ⟨v₁, pv⟩] hax
    exact ⟨b1, by simp [b1, DAGResBuilder.pushAx, DAGResBuilder.push_length],
      fun _ _ h => b.hasClause_push_old _ _ h,
      ⟨b.steps.length, b.hasClause_push_self _ _⟩⟩
  · let b1 := b.pushAx [⟨u, false⟩, ⟨v₁, pv⟩] hax
    have hax1 : b1.HasClause b.steps.length [⟨u, false⟩, ⟨v₁, pv⟩] := b.hasClause_push_self _ _
    have hi1' : b1.HasClause i₁ [⟨v₁, false⟩, ⟨v₂, true⟩] := b.hasClause_push_old _ _ hi₁
    have hi2' : b1.HasClause i₂ [⟨v₂, false⟩, ⟨v₁, true⟩] := b.hasClause_push_old _ _ hi₂
    cases pv with
    | true =>
        let b2 := b1.pushRes b.steps.length i₁ v₁
          [⟨u, false⟩, ⟨v₁, true⟩] [⟨v₁, false⟩, ⟨v₂, true⟩] [⟨u, false⟩, ⟨v₂, true⟩]
          hax1 hi1' (by simp) (by simp)
          (by intro lt hlt; simp at hlt; rcases hlt with rfl | rfl <;> simp)
          (by intro lt hlt; simp at hlt; rcases hlt with rfl | rfl <;> simp)
        exact ⟨b2, by simp [b2, b1, DAGResBuilder.pushRes, DAGResBuilder.pushAx,
            DAGResBuilder.push_length],
          fun _ _ h => b1.hasClause_push_old _ _ (b.hasClause_push_old _ _ h),
          ⟨b1.steps.length, b1.hasClause_push_self _ _⟩⟩
    | false =>
        let b2 := b1.pushRes i₂ b.steps.length v₁
          [⟨v₂, false⟩, ⟨v₁, true⟩] [⟨u, false⟩, ⟨v₁, false⟩] [⟨u, false⟩, ⟨v₂, false⟩]
          hi2' hax1 (by simp) (by simp)
          (by intro lt hlt; simp at hlt; rcases hlt with rfl | rfl <;> simp)
          (by intro lt hlt; simp at hlt; rcases hlt with rfl | rfl <;> simp)
        exact ⟨b2, by simp [b2, b1, DAGResBuilder.pushRes, DAGResBuilder.pushAx,
            DAGResBuilder.push_length],
          fun _ _ h => b1.hasClause_push_old _ _ (b.hasClause_push_old _ _ h),
          ⟨b1.steps.length, b1.hasClause_push_self _ _⟩⟩

private theorem deriveImplication {N : Nat} {F : CNF N}
    (b : DAGResBuilder F) (u w x y : Fin N) (px py : Bool)
    (hax3 : [⟨w, true⟩, ⟨x, !px⟩, ⟨y, !py⟩] ∈ F)
    {ix iy : Nat}
    (hx : b.HasClause ix [⟨u, false⟩, ⟨x, px⟩])
    (hy : b.HasClause iy [⟨u, false⟩, ⟨y, py⟩]) :
    ∃ b' : DAGResBuilder F,
      b'.steps.length ≤ b.steps.length + 3 ∧
      (∀ i c, b.HasClause i c → b'.HasClause i c) ∧
      ∃ k, b'.HasClause k [⟨u, false⟩, ⟨w, true⟩] := by
  let b1 := b.pushAx [⟨w, true⟩, ⟨x, !px⟩, ⟨y, !py⟩] hax3
  have h3 : b1.HasClause b.steps.length [⟨w, true⟩, ⟨x, !px⟩, ⟨y, !py⟩] := b.hasClause_push_self _ _
  have hx1 : b1.HasClause ix [⟨u, false⟩, ⟨x, px⟩] := b.hasClause_push_old _ _ hx
  have hy1 : b1.HasClause iy [⟨u, false⟩, ⟨y, py⟩] := b.hasClause_push_old _ _ hy
  have hstep1 : ∃ b2 : DAGResBuilder F,
      b2.steps.length = b1.steps.length + 1 ∧
      (∀ i c, b1.HasClause i c → b2.HasClause i c) ∧
      b2.HasClause b1.steps.length [⟨u, false⟩, ⟨w, true⟩, ⟨y, !py⟩] := by
    cases px with
    | true =>
        let b2 := b1.pushRes ix b.steps.length x
          [⟨u, false⟩, ⟨x, true⟩] [⟨w, true⟩, ⟨x, false⟩, ⟨y, !py⟩]
          [⟨u, false⟩, ⟨w, true⟩, ⟨y, !py⟩] hx1 h3 (by simp) (by simp)
          (by intro lt hlt; simp at hlt; rcases hlt with rfl | rfl <;> simp)
          (by intro lt hlt; simp at hlt; rcases hlt with rfl | rfl | rfl <;> simp)
        exact ⟨b2, by simp [b2, DAGResBuilder.pushRes, DAGResBuilder.push_length],
          fun _ _ h => b1.hasClause_push_old _ _ h, b1.hasClause_push_self _ _⟩
    | false =>
        let b2 := b1.pushRes b.steps.length ix x
          [⟨w, true⟩, ⟨x, true⟩, ⟨y, !py⟩] [⟨u, false⟩, ⟨x, false⟩]
          [⟨u, false⟩, ⟨w, true⟩, ⟨y, !py⟩] h3 hx1 (by simp) (by simp)
          (by intro lt hlt; simp at hlt; rcases hlt with rfl | rfl | rfl <;> simp)
          (by intro lt hlt; simp at hlt; rcases hlt with rfl | rfl <;> simp)
        exact ⟨b2, by simp [b2, DAGResBuilder.pushRes, DAGResBuilder.push_length],
          fun _ _ h => b1.hasClause_push_old _ _ h, b1.hasClause_push_self _ _⟩
  obtain ⟨b2, hlen2, hpres2, hmid⟩ := hstep1
  have hy2 : b2.HasClause iy [⟨u, false⟩, ⟨y, py⟩] := hpres2 _ _ hy1
  have hlen1 : b1.steps.length = b.steps.length + 1 := by
    simp [b1, DAGResBuilder.pushAx, DAGResBuilder.push_length]
  cases py with
  | true =>
      let b3 := b2.pushRes iy b1.steps.length y
        [⟨u, false⟩, ⟨y, true⟩] [⟨u, false⟩, ⟨w, true⟩, ⟨y, false⟩] [⟨u, false⟩, ⟨w, true⟩]
        hy2 hmid (by simp) (by simp)
        (by intro lt hlt; simp at hlt; rcases hlt with rfl | rfl <;> simp)
        (by intro lt hlt; simp at hlt; rcases hlt with rfl | rfl | rfl <;> simp)
      exact ⟨b3, by simp [b3, DAGResBuilder.pushRes, DAGResBuilder.push_length]; omega,
        fun _ _ h => b2.hasClause_push_old _ _ (hpres2 _ _ (b.hasClause_push_old _ _ h)),
        ⟨b2.steps.length, b2.hasClause_push_self _ _⟩⟩
  | false =>
      let b3 := b2.pushRes b1.steps.length iy y
        [⟨u, false⟩, ⟨w, true⟩, ⟨y, true⟩] [⟨u, false⟩, ⟨y, false⟩] [⟨u, false⟩, ⟨w, true⟩]
        hmid hy2 (by simp) (by simp)
        (by intro lt hlt; simp at hlt; rcases hlt with rfl | rfl | rfl <;> simp)
        (by intro lt hlt; simp at hlt; rcases hlt with rfl | rfl <;> simp)
      exact ⟨b3, by simp [b3, DAGResBuilder.pushRes, DAGResBuilder.push_length]; omega,
        fun _ _ h => b2.hasClause_push_old _ _ (hpres2 _ _ (b.hasClause_push_old _ _ h)),
        ⟨b2.steps.length, b2.hasClause_push_self _ _⟩⟩

private theorem deriveGateCopyEquiv {N : Nat} {F : CNF N}
    (b : DAGResBuilder F)
    (a₁ a₂ b₁ b₂ z₁ z₂ : Fin N) (pa pb : Bool)
    (hz1_a : [⟨z₁, false⟩, ⟨a₁, pa⟩] ∈ F)
    (hz1_b : [⟨z₁, false⟩, ⟨b₁, pb⟩] ∈ F)
    (hz1_ab : [⟨z₁, true⟩, ⟨a₁, !pa⟩, ⟨b₁, !pb⟩] ∈ F)
    (hz2_a : [⟨z₂, false⟩, ⟨a₂, pa⟩] ∈ F)
    (hz2_b : [⟨z₂, false⟩, ⟨b₂, pb⟩] ∈ F)
    (hz2_ab : [⟨z₂, true⟩, ⟨a₂, !pa⟩, ⟨b₂, !pb⟩] ∈ F)
    (hEqA : BuilderHasEquiv b a₁ a₂)
    (hEqB : BuilderHasEquiv b b₁ b₂) :
    ∃ b' : DAGResBuilder F,
      b'.steps.length ≤ b.steps.length + 14 ∧
      (∀ i c, b.HasClause i c → b'.HasClause i c) ∧
      BuilderHasEquiv b' z₁ z₂ := by
  obtain ⟨s1, hl1, hp1, ia2, hia2⟩ := deriveOneSide b z₁ a₁ a₂ pa hz1_a hEqA
  obtain ⟨s2, hl2, hp2, ib2, hib2⟩ := deriveOneSide s1 z₁ b₁ b₂ pb hz1_b (hEqB.mono hp1)
  obtain ⟨s3, hl3, hp3, k1, hk1⟩ := deriveImplication s2 z₁ z₂ a₂ b₂ pa pb hz2_ab (hp2 _ _ hia2) hib2
  have hp03 : ∀ i c, b.HasClause i c → s3.HasClause i c := fun i c h => hp3 _ _ (hp2 _ _ (hp1 _ _ h))
  obtain ⟨s4, hl4, hp4, ia1, hia1⟩ := deriveOneSide s3 z₂ a₂ a₁ pa hz2_a (hEqA.mono hp03).symm
  obtain ⟨s5, hl5, hp5, ib1, hib1⟩ :=
    deriveOneSide s4 z₂ b₂ b₁ pb hz2_b ((hEqB.mono hp03).mono hp4).symm
  obtain ⟨s6, hl6, hp6, k2, hk2⟩ := deriveImplication s5 z₂ z₁ a₁ b₁ pa pb hz1_ab (hp5 _ _ hia1) hib1
  have hp36 : ∀ i c, s3.HasClause i c → s6.HasClause i c := fun i c h => hp6 _ _ (hp5 _ _ (hp4 _ _ h))
  refine ⟨s6, by omega, fun i c h => hp36 _ _ (hp03 _ _ h), Or.inr ⟨k1, k2, hp36 _ _ hk1, hk2⟩⟩

/-- **Explicit `O(n)`-Size `DAGRes` Certificate for `kingExpTournament n` (`kingExpTournament_dagRes_cert`):**
for every `n : Nat`, the circuit-compressed dominating-set certificate CNF
`domCertCNF (kingExpTournament n) [0]` (certifying domination over `2 ^ n` vertices) admits a
`DAGResProof` of size `≤ 14 * n + 8`. -/
theorem kingExpTournament_dagRes_cert (n : Nat) :
    ∃ π : DAGResProof (domCertCNF (kingExpTournament n) [⟨0, Nat.two_pow_pos n⟩]),
      π.size ≤ 14 * n + 8 := by
  let E := kingExpTournament n
  let u0 : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩
  let env0 : Fin n → Wire := fun i => .var i.val true
  have henv0 : ∀ i : Fin n, ∃ idx < n, env0 i = .var idx true := fun i => ⟨i.val, i.isLt, rfl⟩
  let rEq := compile env0 (eqBitsPrefix n (fun _ => false) n (Nat.le_refl n)) n
  let off2 := n + rEq.1.length
  let rLt := compile env0 (ltBitsPrefix n (fun _ => false) n (Nat.le_refl n)) off2
  have hcor := compile_eq_lt_zero_corresp n env0 henv0 n (Nat.le_refl n) n off2 (Nat.le_refl n)
    (Nat.le_add_right n rEq.1.length)
  obtain ⟨hrEq_len, hrLt_gs, hrLt_out, hrEq_bd, hrEq_step⟩ := hcor
  have hsub_off : off2 - n = rEq.1.length := Nat.add_sub_cancel_left n rEq.1.length
  have hrLt_len : rLt.1.length = rEq.1.length := by rw [hrLt_gs, List.length_map]
  -- Simplify `domCheckCircuit E [u0]` explicitly to `rEq.1 ++ rLt.1 ++ rcFin.1` and `rcFin.2.neg`
  let rcFin := andW (n + rEq.1.length + rLt.1.length) rEq.2.neg rLt.2.neg
  have hcirc_eq : domCheckCircuit E [u0] = (rEq.1 ++ rLt.1 ++ rcFin.1, rcFin.2.neg) := by
    let envBig : Fin (n + 2) → Wire := fun j =>
      if h : j.val < n then .var j.val true
      else if j.val = n then .const true else .const true
    have hcomp_lift : envBig ∘ (fun i : Fin n => ⟨i.val, by omega⟩) = env0 := by
      funext i; simp [envBig, env0, i.isLt]
    have hbyOne : domByOneCircuit E u0 n = (rEq.1 ++ rLt.1 ++ rcFin.1, rcFin.2.neg) := by
      unfold domByOneCircuit
      change (compile envBig (domByOneForm u0) (n + 0 + 0)) = _
      have h0 : n + 0 + 0 = n := by omega
      rw [h0]
      unfold domByOneForm BForm.or
      rw [vertexBits_zero_eq n]
      simp only [compile, compile_mapLeaves, hcomp_lift]
      have hgt := compile_gtBitsPrefix_zero n env0 n (Nat.le_refl n)
      have hconst1 : envBig ⟨n, by omega⟩ = .const true := by simp [envBig]
      have hconst2 : envBig ⟨n + 1, by omega⟩ = .const true := by simp [envBig]
      have hnegT : (Wire.const true).neg = .const false := rfl
      have hnegF : (Wire.const false).neg = .const true := rfl
      have handF : ∀ nxt, andW nxt (.const false) (.const false) = ([], .const false) :=
        fun _ => rfl
      simp only [hconst1, hconst2, andW_const_true_right, hnegT, hgt, handF, hnegF,
        Wire.neg_neg, List.append_nil, Nat.add_zero]
      rfl
    unfold domCheckCircuit domCheckCircuitAux
    rw [hbyOne]
    dsimp only
    rw [orW_const_false_left]
    simp [domCheckCircuitAux]
  -- Transport `domCertCNF E [u0]` to `certCNF n (rEq.1 ++ rLt.1 ++ rcFin.1) rcFin.2.neg`
  let G := rEq.1 ++ rLt.1 ++ rcFin.1
  let outW := rcFin.2.neg
  have hF_suff : ∃ π : DAGResProof (certCNF n G outW), π.size ≤ 14 * n + 8 := by
    let F : CNF (n + G.length) := certCNF n G outW
    have hGL : G.length = rEq.1.length + rEq.1.length + rcFin.1.length := by
      simp only [G, List.length_append, hrLt_len]
    -- Case split on `rEq.2`
    cases hrEq2 : rEq.2 with
    | const b =>
        have hlt_const : rLt.2 = .const (!b) := by
          rw [hrLt_out, hrEq2]; rfl
        have hrc_out : rcFin.2 = .const false := by
          dsimp only [rcFin]; rw [hrEq2, hlt_const]; cases b <;> rfl
        have hmem_nil : ([] : Clause (n + G.length)) ∈ F := by
          apply List.mem_append_right
          simp [outW, hrc_out, Wire.neg, wiresClause]
        refine ⟨⟨[.axiomClause []], by simp [dagStepsValid, DAGResStep.isValid]; exact hmem_nil,
          by simp, rfl⟩, by simp [DAGResProof.size]⟩
    | var iOut pOut =>
        rw [hrEq2] at hrEq_bd
        have hiOut_lt : iOut < n + rEq.1.length := hrEq_bd
        -- Derive equivalence between gate `n + j` and gate `off2 + j` for all `j < rEq.1.length`
        have hbuild : ∀ (m : Nat) (hm : m ≤ rEq.1.length),
            ∃ b : DAGResBuilder F,
              b.steps.length ≤ 14 * m ∧
              ∀ j : Nat, (hj : j < m) →
                BuilderHasEquiv b
                  ⟨n + j, by omega⟩
                  ⟨off2 + j, by dsimp only [off2]; omega⟩ := by
          intro m
          induction m with
          | zero =>
              intro _
              exact ⟨DAGResBuilder.empty F, Nat.le_refl 0, fun _ hj => by cases hj⟩
          | succ m ih =>
              intro hm
              obtain ⟨b, hblen, hbeq⟩ := ih (Nat.le_of_lt hm)
              have hm_lt : m < rEq.1.length := hm
              obtain ⟨⟨a, pa, ha_eq, ha_lt⟩, ⟨bVar, pb, hb_eq, hb_lt⟩⟩ := hrEq_step m hm_lt
              have hg1_eq : G[m]'(by omega) = (.var a pa, .var bVar pb) := by
                have h1 : m < (rEq.1 ++ rLt.1).length := by simp [hrLt_len]; omega
                dsimp only [G]
                rw [List.getElem_append_left h1, List.getElem_append_left hm_lt]
                exact Prod.ext ha_eq hb_eq
              have hg2_idx : rEq.1.length + m < G.length := by omega
              have hg2_eq : G[rEq.1.length + m]'hg2_idx =
                  (shiftWireFrom n rEq.1.length (.var a pa),
                   shiftWireFrom n rEq.1.length (.var bVar pb)) := by
                have h1 : rEq.1.length + m < (rEq.1 ++ rLt.1).length := by simp [hrLt_len]; omega
                dsimp only [G]
                rw [List.getElem_append_left h1,
                    List.getElem_append_right (Nat.le_add_right rEq.1.length m)]
                have hsub : rEq.1.length + m - rEq.1.length = m := Nat.add_sub_cancel_left _ _
                have hrLt_gs' : rLt.1 = rEq.1.map (fun g =>
                    (shiftWireFrom n (off2 - n) g.1, shiftWireFrom n (off2 - n) g.2)) := hrLt_gs
                have hrLt_m : rLt.1[m]'(by rw [hrLt_len]; exact hm_lt) =
                    (shiftWireFrom n rEq.1.length (rEq.1[m]'hm_lt).1,
                     shiftWireFrom n rEq.1.length (rEq.1[m]'hm_lt).2) := by
                  simp only [hrLt_gs', List.getElem_map, hsub_off]
                have ha_eq' : (rEq.1[m]'hm_lt).1 = .var a pa := ha_eq
                have hb_eq' : (rEq.1[m]'hm_lt).2 = .var bVar pb := hb_eq
                simp only [hsub, hrLt_m, ha_eq', hb_eq']
              let a₂ := if a < n then a else a + rEq.1.length
              let b₂ := if bVar < n then bVar else bVar + rEq.1.length
              have ha2_wire : shiftWireFrom n rEq.1.length (.var a pa) = .var a₂ pa := by
                dsimp only [shiftWireFrom, a₂]; split_ifs <;> rfl
              have hb2_wire : shiftWireFrom n rEq.1.length (.var bVar pb) = .var b₂ pb := by
                dsimp only [shiftWireFrom, b₂]; split_ifs <;> rfl
              have ha2_lt : a₂ < off2 + m := by dsimp only [a₂, off2]; split_ifs <;> omega
              have hb2_lt : b₂ < off2 + m := by dsimp only [b₂, off2]; split_ifs <;> omega
              have hcl1 := gateCNF_var_clauses (N := n + G.length) (pos := n + m)
                (a := a) (b := bVar) (pa := pa) (pb := pb) (by omega) ha_lt hb_lt
              have hcl2 := gateCNF_var_clauses (N := n + G.length) (pos := off2 + m)
                (a := a₂) (b := b₂) (pa := pa) (pb := pb) (by omega) ha2_lt hb2_lt
              have hmem1 : ∀ c, c ∈ gateCNF (n + G.length) (n + m) (.var a pa, .var bVar pb) →
                  c ∈ F := fun c hc =>
                List.mem_append_left _ (gateCNF_subset_tseitinCNF n G m (by omega) c (hg1_eq ▸ hc))
              have hmem2 : ∀ c, c ∈ gateCNF (n + G.length) (off2 + m) (.var a₂ pa, .var b₂ pb) →
                  c ∈ F := fun c hc => by
                have hpos_eq : n + (rEq.1.length + m) = off2 + m := by dsimp only [off2]; omega
                refine List.mem_append_left _
                  (gateCNF_subset_tseitinCNF n G (rEq.1.length + m) hg2_idx c ?_)
                rw [hpos_eq, hg2_eq, ha2_wire, hb2_wire]
                exact hc
              have hEqA : BuilderHasEquiv b ⟨a, by omega⟩ ⟨a₂, by omega⟩ := by
                by_cases hlt : a < n
                · left; exact Fin.ext (by simp [a₂, hlt])
                · have hge : n ≤ a := Nat.le_of_not_lt hlt
                  have hjm : a - n < m := by omega
                  have h1 : n + (a - n) = a := by omega
                  have h2 : off2 + (a - n) = a₂ := by simp [a₂, hlt, off2]; omega
                  simpa [Fin.ext_iff, h1, h2] using hbeq (a - n) hjm
              have hEqB : BuilderHasEquiv b ⟨bVar, by omega⟩ ⟨b₂, by omega⟩ := by
                by_cases hlt : bVar < n
                · left; exact Fin.ext (by simp [b₂, hlt])
                · have hge : n ≤ bVar := Nat.le_of_not_lt hlt
                  have hjm : bVar - n < m := by omega
                  have h1 : n + (bVar - n) = bVar := by omega
                  have h2 : off2 + (bVar - n) = b₂ := by simp [b₂, hlt, off2]; omega
                  simpa [Fin.ext_iff, h1, h2] using hbeq (bVar - n) hjm
              obtain ⟨b', hb'len, hb'pres, hb'eq⟩ := deriveGateCopyEquiv b
                ⟨a, by omega⟩ ⟨a₂, by omega⟩ ⟨bVar, by omega⟩ ⟨b₂, by omega⟩
                ⟨n + m, by omega⟩ ⟨off2 + m, by omega⟩ pa pb
                (hmem1 _ hcl1.1) (hmem1 _ hcl1.2.1) (hmem1 _ hcl1.2.2)
                (hmem2 _ hcl2.1) (hmem2 _ hcl2.2.1) (hmem2 _ hcl2.2.2) hEqA hEqB
              refine ⟨b', by omega, fun j hj => ?_⟩
              by_cases hjm : j < m
              · exact (hbeq j hjm).mono hb'pres
              · have hjeq : j = m := by omega
                subst hjeq
                exact hb'eq
        obtain ⟨b, hblen, hbeq⟩ := hbuild rEq.1.length (Nat.le_refl _)
        have hblen_n : b.steps.length ≤ 14 * n := Nat.le_trans hblen (Nat.mul_le_mul_left 14 hrEq_len)
        let iOut₂ := if iOut < n then iOut else iOut + rEq.1.length
        have hlt_wire : rLt.2.neg = .var iOut₂ pOut := by
          rw [hrLt_out, Wire.neg_neg, hrEq2, hsub_off]
          dsimp only [shiftWireFrom, iOut₂]; split_ifs <;> rfl
        have hrc_eq : rcFin = ([(.var iOut (!pOut), .var iOut₂ pOut)],
            .var (n + rEq.1.length + rLt.1.length) true) := by
          dsimp only [rcFin]
          rw [hrEq2, hlt_wire]
          unfold andW Wire.neg
          have hne_w : Wire.var iOut (!pOut) ≠ Wire.var iOut₂ pOut := by
            intro h; injection h with _ hp; cases pOut <;> cases hp
          simp [hne_w]
        have hposFin : n + rEq.1.length + rLt.1.length < n + G.length := by
          dsimp only [G]; rw [hrc_eq]; simp; omega
        let zOut : Fin (n + G.length) := ⟨n + rEq.1.length + rLt.1.length, hposFin⟩
        let v1 : Fin (n + G.length) := ⟨iOut, by omega⟩
        let v2 : Fin (n + G.length) := ⟨iOut₂, by dsimp only [iOut₂]; split_ifs <;> omega⟩
        have hzOut_ax : [⟨zOut, true⟩] ∈ F := by
          apply List.mem_append_right
          simp only [outW, hrc_eq, Wire.neg, Bool.not_true, Bool.not_false, wiresClause,
            hposFin, ↓reduceDIte, Option.map_some, Option.toList_some, List.mem_singleton]
          rfl
        have hgateFin_idx : rEq.1.length + rLt.1.length < G.length := by
          dsimp only [G]; rw [hrc_eq]; simp
        have hgateFin_eq : G[rEq.1.length + rLt.1.length]'hgateFin_idx =
            (.var iOut (!pOut), .var iOut₂ pOut) := by
          dsimp only [G]
          rw [List.getElem_append_right (by simp)]
          have hsub : rEq.1.length + rLt.1.length - (rEq.1 ++ rLt.1).length = 0 := by simp
          simp [hsub, hrc_eq]
        have hclFin := gateCNF_var_clauses (N := n + G.length)
          (pos := n + (rEq.1.length + rLt.1.length))
          (a := iOut) (b := iOut₂) (pa := !pOut) (pb := pOut)
          (by omega) (by omega) (by dsimp only [iOut₂]; split_ifs <;> omega)
        have hmemFin : ∀ c, c ∈ gateCNF (n + G.length) (n + (rEq.1.length + rLt.1.length))
            (.var iOut (!pOut), .var iOut₂ pOut) → c ∈ F := fun c hc =>
          List.mem_append_left _ (gateCNF_subset_tseitinCNF n G (rEq.1.length + rLt.1.length)
            hgateFin_idx c (hgateFin_eq ▸ hc))
        have hpos_eq' : (⟨n + (rEq.1.length + rLt.1.length), by omega⟩ : Fin (n + G.length)) = zOut :=
          Fin.ext (by dsimp only [zOut]; omega)
        have hcl_z1 : [⟨zOut, false⟩, ⟨v1, !pOut⟩] ∈ F := hpos_eq' ▸ hmemFin _ hclFin.1
        have hcl_z2 : [⟨zOut, false⟩, ⟨v2, pOut⟩] ∈ F := hpos_eq' ▸ hmemFin _ hclFin.2.1
        -- Push `[zOut]`, `[¬zOut, v1^(!pOut)]`, `[¬zOut, v2^pOut]` and resolve to `[v1^(!pOut)]`, `[v2^pOut]`
        let c1 := b.pushAx [⟨zOut, true⟩] hzOut_ax
        let c2 := c1.pushAx [⟨zOut, false⟩, ⟨v1, !pOut⟩] hcl_z1
        let c3 := c2.pushAx [⟨zOut, false⟩, ⟨v2, pOut⟩] hcl_z2
        have hZ : c3.HasClause b.steps.length [⟨zOut, true⟩] :=
          c2.hasClause_push_old _ _ (c1.hasClause_push_old _ _ (b.hasClause_push_self _ _))
        have hZ1 : c3.HasClause c1.steps.length [⟨zOut, false⟩, ⟨v1, !pOut⟩] :=
          c2.hasClause_push_old _ _ (c1.hasClause_push_self _ _)
        have hZ2 : c3.HasClause c2.steps.length [⟨zOut, false⟩, ⟨v2, pOut⟩] :=
          c2.hasClause_push_self _ _
        let c4 := c3.pushRes b.steps.length c1.steps.length zOut
          [⟨zOut, true⟩] [⟨zOut, false⟩, ⟨v1, !pOut⟩] [⟨v1, !pOut⟩] hZ hZ1 (by simp) (by simp)
          (by intro lt hlt; simp at hlt; left; exact hlt)
          (by intro lt hlt; simp at hlt; rcases hlt with rfl | rfl <;> simp)
        let c5 := c4.pushRes b.steps.length c2.steps.length zOut
          [⟨zOut, true⟩] [⟨zOut, false⟩, ⟨v2, pOut⟩] [⟨v2, pOut⟩]
          (c3.hasClause_push_old _ _ hZ) (c3.hasClause_push_old _ _ hZ2) (by simp) (by simp)
          (by intro lt hlt; simp at hlt; left; exact hlt)
          (by intro lt hlt; simp at hlt; rcases hlt with rfl | rfl <;> simp)
        have hu1 : c5.HasClause c3.steps.length [⟨v1, !pOut⟩] :=
          c4.hasClause_push_old _ _ (c3.hasClause_push_self _ _)
        have hu2 : c5.HasClause c4.steps.length [⟨v2, pOut⟩] := c4.hasClause_push_self _ _
        have hpres_b_c5 : ∀ i c, b.HasClause i c → c5.HasClause i c := fun i c h =>
          c4.hasClause_push_old _ _ (c3.hasClause_push_old _ _ (c2.hasClause_push_old _ _
            (c1.hasClause_push_old _ _ (b.hasClause_push_old _ _ h))))
        have hc5_len : c5.steps.length = b.steps.length + 5 := by
          simp [c5, c4, c3, c2, c1, DAGResBuilder.pushRes, DAGResBuilder.pushAx,
            DAGResBuilder.push_length]
        have hEqOut : BuilderHasEquiv c5 v1 v2 := by
          have hbEq : BuilderHasEquiv b v1 v2 := by
            by_cases hlt : iOut < n
            · left; exact Fin.ext (by simp [v1, v2, iOut₂, hlt])
            · have hjm : iOut - n < rEq.1.length := by omega
              have h1 : n + (iOut - n) = iOut := by omega
              have h2 : off2 + (iOut - n) = iOut₂ := by simp [iOut₂, hlt, off2]; omega
              simpa [v1, v2, Fin.ext_iff, h1, h2] using hbeq (iOut - n) hjm
          exact hbEq.mono hpres_b_c5
        rcases hEqOut with heqv | ⟨ie1, ie2, hie1, hie2⟩
        · -- `v1 = v2`: directly resolve `[v1^(!pOut)]` and `[v1^pOut]` to `[]`
          have hu2' : c5.HasClause c4.steps.length [⟨v1, pOut⟩] := heqv ▸ hu2
          cases pOut with
          | true =>
              let c6 := c5.pushRes c4.steps.length c3.steps.length v1
                [⟨v1, true⟩] [⟨v1, false⟩] [] hu2' hu1 (by simp) (by simp)
                (by intro lt hlt; simp at hlt; left; exact hlt)
                (by intro lt hlt; simp at hlt; left; exact hlt)
              refine ⟨⟨c6.steps, c6.valid, by simp [c6, DAGResBuilder.pushRes, DAGResBuilder.push],
                by simp [c6, DAGResBuilder.pushRes, DAGResBuilder.push, DAGResStep.clause]⟩, ?_⟩
              simp [DAGResProof.size, c6, DAGResBuilder.pushRes, DAGResBuilder.push_length, hc5_len]
              omega
          | false =>
              let c6 := c5.pushRes c3.steps.length c4.steps.length v1
                [⟨v1, true⟩] [⟨v1, false⟩] [] hu1 hu2' (by simp) (by simp)
                (by intro lt hlt; simp at hlt; left; exact hlt)
                (by intro lt hlt; simp at hlt; left; exact hlt)
              refine ⟨⟨c6.steps, c6.valid, by simp [c6, DAGResBuilder.pushRes, DAGResBuilder.push],
                by simp [c6, DAGResBuilder.pushRes, DAGResBuilder.push, DAGResStep.clause]⟩, ?_⟩
              simp [DAGResProof.size, c6, DAGResBuilder.pushRes, DAGResBuilder.push_length, hc5_len]
              omega
        · -- Resolve `[v1^(!pOut)]` with equivalence clause to `[v2^(!pOut)]`, then with `[v2^pOut]` to `[]`
          cases pOut with
          | true =>
              let c6 := c5.pushRes ie2 c3.steps.length v1
                [⟨v2, false⟩, ⟨v1, true⟩] [⟨v1, false⟩] [⟨v2, false⟩] hie2 hu1 (by simp) (by simp)
                (by intro lt hlt; simp at hlt; rcases hlt with rfl | rfl <;> simp)
                (by intro lt hlt; simp at hlt; left; exact hlt)
              let c7 := c6.pushRes c4.steps.length c5.steps.length v2
                [⟨v2, true⟩] [⟨v2, false⟩] [] (c5.hasClause_push_old _ _ hu2)
                (c5.hasClause_push_self _ _) (by simp) (by simp)
                (by intro lt hlt; simp at hlt; left; exact hlt)
                (by intro lt hlt; simp at hlt; left; exact hlt)
              refine ⟨⟨c7.steps, c7.valid, by simp [c7, DAGResBuilder.pushRes, DAGResBuilder.push],
                by simp [c7, DAGResBuilder.pushRes, DAGResBuilder.push, DAGResStep.clause]⟩, ?_⟩
              simp [DAGResProof.size, c7, c6, DAGResBuilder.pushRes, DAGResBuilder.push_length,
                hc5_len]; omega
          | false =>
              let c6 := c5.pushRes c3.steps.length ie1 v1
                [⟨v1, true⟩] [⟨v1, false⟩, ⟨v2, true⟩] [⟨v2, true⟩] hu1 hie1 (by simp) (by simp)
                (by intro lt hlt; simp at hlt; left; exact hlt)
                (by intro lt hlt; simp at hlt; rcases hlt with rfl | rfl <;> simp)
              let c7 := c6.pushRes c5.steps.length c4.steps.length v2
                [⟨v2, true⟩] [⟨v2, false⟩] [] (c5.hasClause_push_self _ _)
                (c5.hasClause_push_old _ _ hu2) (by simp) (by simp)
                (by intro lt hlt; simp at hlt; left; exact hlt)
                (by intro lt hlt; simp at hlt; left; exact hlt)
              refine ⟨⟨c7.steps, c7.valid, by simp [c7, DAGResBuilder.pushRes, DAGResBuilder.push],
                by simp [c7, DAGResBuilder.pushRes, DAGResBuilder.push, DAGResStep.clause]⟩, ?_⟩
              simp [DAGResProof.size, c7, c6, DAGResBuilder.pushRes, DAGResBuilder.push_length,
                hc5_len]; omega
  -- Transport proof across `hcirc_eq`
  have h1 : (domCheckCircuit E [u0]).1 = G := congrArg Prod.fst hcirc_eq
  have h2 : (domCheckCircuit E [u0]).2 = outW := congrArg Prod.snd hcirc_eq
  unfold domCertCNF
  rw [h1, h2]
  exact hF_suff

/-- **Polynomial-in-`n` Implicit Certificate for `kingExpTournament n` (`kingExpTournament_implicit_cert`):**
for every `n ≥ 1`, `kingExpTournament n` (a `2 ^ n`-vertex tournament) admits:
1. a `SuccinctDomSetCert erSystem (kingExpTournament n)` with `domSet = [0]` and `ERProof` size
   `≤ 14 * n + 8`, and
2. a tree-shaped implicit resolution refutation
   `ρ : ImplicitProof resFormat erSystem .tree (domCertCNF (kingExpTournament n) [0])` of size
   `O(n ^ 2)` whose explicit unfolding has `(n + L + 1) * 2 ^ (n + L) ≥ 2 ^ n` locally valid
   resolution lines. -/
theorem kingExpTournament_implicit_cert {n : Nat} (hn : 1 ≤ n) :
    ∃ (c : SuccinctDomSetCert erSystem (kingExpTournament n)),
      c.domSet = [⟨0, Nat.two_pow_pos n⟩] ∧
      c.cert.size ≤ 14 * n + 8 ∧
      ∃ ρ : ImplicitProof resFormat erSystem .tree (domCertCNF (kingExpTournament n) c.domSet),
        (unfoldGens ρ.gens).Valid resFormat (domCertCNF (kingExpTournament n) c.domSet) ∧
        2 ^ n ≤ Fintype.card (Fin (ρ.L + 1) × (Fin ρ.k → Bool)) ∧
        ρ.size ≤ 300000 * (n + 2) ^ 2 := by
  obtain ⟨πdag, hπdag⟩ := kingExpTournament_dagRes_cert n
  let πer : ERProof (domCertCNF (kingExpTournament n) [⟨0, Nat.two_pow_pos n⟩]) := dagResToER πdag
  have hπer : πer.size ≤ 14 * n + 8 := by rw [dagResToER_size]; exact hπdag
  let c : SuccinctDomSetCert erSystem (kingExpTournament n) :=
    ⟨[⟨0, Nat.two_pow_pos n⟩], List.nodup_singleton _, by simpa using hn, πer⟩
  obtain ⟨ρ, hk, hL, hval, hcard, hsz⟩ := succinctDomSetCert_to_iTreeRes c
  refine ⟨c, rfl, hπer, ρ, hval, ?_, ?_⟩
  · rw [hcard]
    have hpow : 2 ^ n ≤ 2 ^ (n + (domCheckCircuit (kingExpTournament n) c.domSet).1.length) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    have h1 : 1 ≤ n + (domCheckCircuit (kingExpTournament n) c.domSet).1.length + 1 := by omega
    calc 2 ^ n = 1 * 2 ^ n := (Nat.one_mul _).symm
      _ ≤ (n + (domCheckCircuit (kingExpTournament n) c.domSet).1.length + 1) *
            2 ^ (n + (domCheckCircuit (kingExpTournament n) c.domSet).1.length) :=
          Nat.mul_le_mul h1 hpow
  · have hg : (domCheckCircuit (kingExpTournament n) c.domSet).1.length ≤ 48 * n + 61 := by
      have := domCheckCircuit_length_le (kingExpTournament n) c.domSet
      simpa [c, kingExpTournament, ExpTournament.size, ExpStruct.size] using this
    have hcnf : cnfSize (domCertCNF (kingExpTournament n) c.domSet) ≤ 12 * (48 * n + 61) + 2 := by
      have := domCertCNF_size_le (kingExpTournament n) c.domSet
      simpa [c, kingExpTournament, ExpTournament.size, ExpStruct.size] using this
    have hlin : n + (domCheckCircuit (kingExpTournament n) c.domSet).1.length ≤ 49 * n + 61 := by
      omega
    have hcert_sz : c.cert.size ≤ 14 * n + 8 := hπer
    have hstep1 : 2 * (n + (domCheckCircuit (kingExpTournament n) c.domSet).1.length) + 1 +
        (n + (domCheckCircuit (kingExpTournament n) c.domSet).1.length + 1) *
          (4 * (n + (domCheckCircuit (kingExpTournament n) c.domSet).1.length) +
            (c.cert.size + 5 * cnfSize (domCertCNF (kingExpTournament n) c.domSet) + 1)) ≤
        2 * (49 * n + 61) + 1 + (49 * n + 62) *
          (4 * (49 * n + 61) + ((14 * n + 8) + 5 * (12 * (48 * n + 61) + 2) + 1)) := by
      have hm1 := Nat.mul_le_mul (show n + (domCheckCircuit (kingExpTournament n) c.domSet).1.length + 1 ≤
          49 * n + 62 by omega)
        (show 4 * (n + (domCheckCircuit (kingExpTournament n) c.domSet).1.length) +
            (c.cert.size + 5 * cnfSize (domCertCNF (kingExpTournament n) c.domSet) + 1) ≤
          4 * (49 * n + 61) + ((14 * n + 8) + 5 * (12 * (48 * n + 61) + 2) + 1) by omega)
      omega
    have hquad : 2 * (49 * n + 61) + 1 + (49 * n + 62) *
        (4 * (49 * n + 61) + ((14 * n + 8) + 5 * (12 * (48 * n + 61) + 2) + 1)) ≤
        300000 * (n + 2) ^ 2 := by
      nlinarith
    exact Nat.le_trans hsz (Nat.le_trans hstep1 hquad)

/-! ## Section 2: Implicit Proofs of Propositional Ramsey & Strong-to-Implicit Reductions -/

/-- Helper: `2 * k ≤ 4 ^ k` for all `k : Nat`. -/
private theorem two_mul_le_four_pow : ∀ k : Nat, 2 * k ≤ 4 ^ k
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
      have ih := two_mul_le_four_pow (k + 1)
      have hpow : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

/-- Helper: `Nat.choose N 2 ≤ Nat.choose N k` whenever `2 ≤ k` and `2 * k ≤ N`. -/
private theorem choose_two_le_choose_of_two_mul_le :
    ∀ {N k : Nat}, 2 ≤ k → 2 * k ≤ N → Nat.choose N 2 ≤ Nat.choose N k := by
  intro N k hk h2k
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hk2 : k + 1 = 2
      · rw [hk2]
      · have hk_ge : 2 ≤ k := by omega
        have hstep : Nat.choose N k ≤ Nat.choose N (k + 1) := by
          have heq := Nat.choose_succ_right_eq N k
          rw [Nat.mul_comm (Nat.choose N (k + 1)), Nat.mul_comm (Nat.choose N k)] at heq
          have hle : k + 1 ≤ N - k := by omega
          have hmul : (k + 1) * Nat.choose N k ≤ (N - k) * Nat.choose N k :=
            Nat.mul_le_mul_right _ hle
          rw [← heq] at hmul
          exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
        exact Nat.le_trans (ih hk_ge (by omega)) hstep

/-- Helper: `cnfSize F ≤ F.length * (B + 1)` when every clause of `F` has length `≤ B`. -/
private theorem cnfSize_le_length_mul {n : Nat} :
    ∀ (F : CNF n) (B : Nat), (∀ c ∈ F, c.length ≤ B) → cnfSize F ≤ F.length * (B + 1)
  | [], _, _ => by simp [cnfSize]
  | c :: cs, B, h => by
      have hc := h c List.mem_cons_self
      have hcs := cnfSize_le_length_mul cs B (fun d hd => h d (List.mem_cons_of_mem _ hd))
      simp only [cnfSize, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- For `k ≥ 2` and `4 ^ k ≤ N`, `cnfSize (diagRamseyCNF k N) + ramseyNumVars N + 2` is bounded
by `((diagRamseyCNF k N).length + 2) ^ 2`. -/
theorem diagRamseyCNF_cnfSize_plus_vars_le_sq {k N : Nat} (hk : 2 ≤ k) (hN : 4 ^ k ≤ N) :
    cnfSize (diagRamseyCNF k N) + ramseyNumVars N + 2 ≤ ((diagRamseyCNF k N).length + 2) ^ 2 := by
  have h2k : 2 * k ≤ N := Nat.le_trans (two_mul_le_four_pow k) hN
  have hrv : ramseyNumVars N ≤ Nat.choose N k := by
    have hch2 : ramseyNumVars N = Nat.choose N 2 := by
      unfold ramseyNumVars
      rw [Nat.choose_two_right]
    rw [hch2]
    exact choose_two_le_choose_of_two_mul_le hk h2k
  have hcl_len : ∀ c ∈ diagRamseyCNF k N, c.length ≤ Nat.choose N k := by
    intro c hc
    have hle : c.length ≤ Nat.choose k 2 := Nat.le_of_eq (diagRamseyCNF_vars_and_width hc).2.1
    have hch : Nat.choose k 2 ≤ Nat.choose N k := by
      have hkN : k ≤ N := by omega
      exact Nat.le_trans (Nat.choose_le_choose 2 hkN) (choose_two_le_choose_of_two_mul_le hk h2k)
    exact Nat.le_trans hle hch
  have hcnf := cnfSize_le_length_mul (diagRamseyCNF k N) (Nat.choose N k) hcl_len
  rw [length_diagRamseyCNF] at hcnf ⊢
  nlinarith

/-- Pure arithmetic helper for lifting a polynomial `ER` bound on `diagRamseyCNF` through
`iTreeRes_of_er` without putting large concrete powers in `omega`'s context. -/
private theorem diagRamsey_iTreeRes_poly_arith
    {E0 cMax dMax B0 r cnfSz piSz L : Nat}
    (hL2 : 2 ≤ L) (hB0 : 1 ≤ B0) (hr : r ≤ L ^ 2) (hcnf : cnfSz ≤ L ^ 2)
    (hpi : piSz ≤ (cMax + 1) * B0 ^ dMax * L ^ (E0 * dMax)) :
    2 * r + 1 + (r + 1) * (4 * r + (piSz + 5 * cnfSz + 1)) ≤
      (20 * (cMax + 1) * B0 ^ dMax + 20) * L ^ (E0 * dMax + 6) := by
  have hL1 : 1 ≤ L := by omega
  have hL2_1 : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hL1
  have hM_pos : 1 ≤ (cMax + 1) * B0 ^ dMax := Nat.mul_pos (by omega) (Nat.pow_pos hB0)
  obtain ⟨M, hM⟩ : ∃ M : Nat, M = (cMax + 1) * B0 ^ dMax := ⟨_, rfl⟩
  rw [← hM] at hpi hM_pos
  have hinner : 4 * r + (piSz + 5 * cnfSz + 1) ≤ 11 * M * L ^ (E0 * dMax + 2) := by
    have h1 : L ^ 2 ≤ L ^ (E0 * dMax + 2) := Nat.pow_le_pow_right hL1 (by omega)
    have h2 : L ^ (E0 * dMax) ≤ L ^ (E0 * dMax + 2) := Nat.pow_le_pow_right hL1 (by omega)
    have h3 : M * L ^ (E0 * dMax) ≤ M * L ^ (E0 * dMax + 2) := Nat.mul_le_mul_left M h2
    have h4 : L ^ 2 ≤ M * L ^ (E0 * dMax + 2) := by
      calc L ^ 2 = 1 * L ^ 2 := (Nat.one_mul _).symm
        _ ≤ M * L ^ (E0 * dMax + 2) := Nat.mul_le_mul hM_pos h1
    have h5 : 1 ≤ M * L ^ (E0 * dMax + 2) := Nat.le_trans hL2_1 h4
    rw [Nat.mul_assoc 11 M]
    omega
  have houter : (r + 1) * (4 * r + (piSz + 5 * cnfSz + 1)) ≤
      (2 * L ^ 2) * (11 * M * L ^ (E0 * dMax + 2)) :=
    Nat.mul_le_mul (by omega) hinner
  have hprod_eq : (2 * L ^ 2) * (11 * M * L ^ (E0 * dMax + 2)) =
      22 * M * L ^ (E0 * dMax + 4) := by
    have hp : L ^ 2 * L ^ (E0 * dMax + 2) = L ^ (E0 * dMax + 4) := by
      rw [← Nat.pow_add]; exact congrArg (L ^ ·) (by omega)
    rw [← hp]
    calc (2 * L ^ 2) * (11 * M * L ^ (E0 * dMax + 2))
        = 2 * (11 * M) * (L ^ 2 * L ^ (E0 * dMax + 2)) := by ac_rfl
      _ = 22 * M * (L ^ 2 * L ^ (E0 * dMax + 2)) := by rw [← Nat.mul_assoc 2 11 M]
  rw [hprod_eq] at houter
  have h2r : 2 * r + 1 ≤ 3 * L ^ 2 := by omega
  have hL2_le_D : L ^ 2 ≤ L ^ (E0 * dMax + 6) := Nat.pow_le_pow_right hL1 (by omega)
  have hL4_le_D : 4 * L ^ (E0 * dMax + 4) ≤ L ^ (E0 * dMax + 6) := by
    have h4 : 4 ≤ L ^ 2 := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ L ^ 2 := Nat.pow_le_pow_left hL2 2
    calc 4 * L ^ (E0 * dMax + 4) ≤ L ^ 2 * L ^ (E0 * dMax + 4) := Nat.mul_le_mul_right _ h4
      _ = L ^ (E0 * dMax + 6) := by rw [← Nat.pow_add]; exact congrArg (L ^ ·) (by omega)
  have h22_le : 22 * M * L ^ (E0 * dMax + 4) ≤ 6 * M * L ^ (E0 * dMax + 6) := by
    calc 22 * M * L ^ (E0 * dMax + 4)
        ≤ 24 * M * L ^ (E0 * dMax + 4) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = 6 * M * (4 * L ^ (E0 * dMax + 4)) := by
          calc 24 * M * L ^ (E0 * dMax + 4)
              = (6 * 4) * M * L ^ (E0 * dMax + 4) := rfl
            _ = 6 * M * (4 * L ^ (E0 * dMax + 4)) := by ac_rfl
      _ ≤ 6 * M * L ^ (E0 * dMax + 6) := Nat.mul_le_mul_left _ hL4_le_D
  have hC_eq : 20 * (cMax + 1) * B0 ^ dMax + 20 = 20 * M + 20 := by
    rw [hM, Nat.mul_assoc 20 (cMax + 1)]
  rw [hC_eq]
  have hfin : 3 * L ^ 2 + 6 * M * L ^ (E0 * dMax + 6) ≤ (20 * M + 20) * L ^ (E0 * dMax + 6) := by
    have h3 : 3 * L ^ 2 ≤ 3 * L ^ (E0 * dMax + 6) := Nat.mul_le_mul_left 3 hL2_le_D
    calc 3 * L ^ 2 + 6 * M * L ^ (E0 * dMax + 6)
        ≤ 3 * L ^ (E0 * dMax + 6) + 6 * M * L ^ (E0 * dMax + 6) := Nat.add_le_add_right h3 _
      _ = (3 + 6 * M) * L ^ (E0 * dMax + 6) := (Nat.add_mul 3 (6 * M) _).symm
      _ ≤ (20 * M + 20) * L ^ (E0 * dMax + 6) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Unconditional Polynomial-in-`|CNF|` Implicit Proofs of Diagonal Ramsey (`implicit_proves_diagRamsey_poly`):**
combining Krishnamurthy–Pudlák `PK`-Frege upper bounds (`frege_proves_diagRamsey_poly`) with the
unconditional `p`-simulations `PK`-Frege `≤_p` `ER` `≤_p` `[TreeRes, ER]` and `PK`-Frege `≤_p` `EF`
`≤_p` `[TreeRes, EF]` `≤_p` `[DAGRes, EF]` `≤_p` `iEF`, there exist fixed polynomial constants
`(C, D)` such that for every `k ≥ 2` and `N ≥ 4 ^ k`, `diagRamseyCNF k N` admits refutations of
size `≤ C * ((diagRamseyCNF k N).length + 2) ^ D` in:
1. `[TreeRes, ER]` (unfolding explicitly to `(ramseyNumVars N + 1) * 2 ^ (ramseyNumVars N)` lines),
2. `[TreeRes, EF]`,
3. `[DAGRes, EF]`, and
4. `iEF`. -/
theorem implicit_proves_diagRamsey_poly :
    ∃ C D : Nat, ∀ k N : Nat, 2 ≤ k → 4 ^ k ≤ N →
      (∃ ρ : ImplicitProof resFormat erSystem .tree (diagRamseyCNF k N),
        ρ.k = ramseyNumVars N ∧ ρ.L = ramseyNumVars N ∧
        Fintype.card (Fin (ρ.L + 1) × (Fin ρ.k → Bool)) =
          (ramseyNumVars N + 1) * 2 ^ (ramseyNumVars N) ∧
        ρ.size ≤ C * ((diagRamseyCNF k N).length + 2) ^ D) ∧
      (∃ π : (iTreeResSystem efSystem).Proof (diagRamseyCNF k N),
        (iTreeResSystem efSystem).size π ≤ C * ((diagRamseyCNF k N).length + 2) ^ D) ∧
      (∃ π : (iResSystem efSystem).Proof (diagRamseyCNF k N),
        (iResSystem efSystem).size π ≤ C * ((diagRamseyCNF k N).length + 2) ^ D) ∧
      (∃ π : iEFSystem.Proof (diagRamseyCNF k N),
        iEFSystem.size π ≤ C * ((diagRamseyCNF k N).length + 2) ^ D) := by
  obtain ⟨cER, dER, hER⟩ := er_p_simulates_pkFrege
  obtain ⟨cT, dT, hT⟩ := ImplicitProofs.pSimulates_trans iTreeRes_ef_p_simulates_ef ef_p_simulates_pkFrege
  obtain ⟨cR, dR, hR⟩ := ImplicitProofs.pSimulates_trans iRes_ef_p_simulates_ef ef_p_simulates_pkFrege
  obtain ⟨cI, dI, hI⟩ := ImplicitProofs.pSimulates_trans ef_p_simulates_in_iEF ef_p_simulates_pkFrege
  obtain ⟨K0, hK0⟩ : ∃ K0 : Nat, K0 = 2 ^ 77 * (2 ^ 23) ^ 34 + 1 := ⟨_, rfl⟩
  obtain ⟨E0, hE0⟩ : ∃ E0 : Nat, E0 = 18 * 34 := ⟨_, rfl⟩
  let B0 : Nat := K0 + 1
  let dMax : Nat := max (max dER dT) (max dR dI)
  let cMax : Nat := max (max cER cT) (max cR cI)
  let C : Nat := 20 * (cMax + 1) * B0 ^ dMax + 20
  let D : Nat := E0 * dMax + 6
  refine ⟨C, D, fun k N hk hN => ?_⟩
  obtain ⟨πpk, hπpk⟩ := frege_proves_diagRamsey_poly k N hN
  set L := (diagRamseyCNF k N).length + 2 with hL_def
  have hL1 : 1 ≤ L := Nat.le_add_left 1 _
  have hL2 : 2 ≤ L := Nat.le_add_left 2 _
  have hpowE0 : (L ^ 18) ^ 34 = L ^ E0 := by rw [hE0, Nat.pow_mul]
  have hsz_cnf : cnfSize (diagRamseyCNF k N) + ramseyNumVars N + 2 ≤ L ^ 2 :=
    diagRamseyCNF_cnfSize_plus_vars_le_sq hk hN
  have h2_le_E0 : 2 ≤ E0 := by rw [hE0]; decide
  have hLsq_le : L ^ 2 ≤ L ^ E0 := Nat.pow_le_pow_right hL1 h2_le_E0
  have hbase : pkFregeSystem.size πpk + cnfSize (diagRamseyCNF k N) + ramseyNumVars N + 2 ≤
      B0 * L ^ E0 := by
    have hpk_le : pkFregeSystem.size πpk ≤ (K0 - 1) * L ^ E0 := by
      have hK0_sub : 2 ^ 77 * (2 ^ 23) ^ 34 = K0 - 1 := by
        rw [hK0]; exact (Nat.add_sub_cancel _ 1).symm
      rw [← hK0_sub, ← hpowE0]; exact hπpk
    have hsum : (K0 - 1) * L ^ E0 + L ^ E0 ≤ B0 * L ^ E0 := by
      have hleB : K0 - 1 + 1 ≤ B0 := by
        have hK0_ge : 1 ≤ K0 := by rw [hK0]; exact Nat.succ_le_succ (Nat.zero_le _)
        have h1 : K0 - 1 + 1 = K0 := Nat.sub_add_cancel hK0_ge
        rw [h1]; exact Nat.le_succ K0
      calc (K0 - 1) * L ^ E0 + L ^ E0
          = (K0 - 1) * L ^ E0 + 1 * L ^ E0 := by rw [Nat.one_mul]
        _ = (K0 - 1 + 1) * L ^ E0 := (Nat.add_mul (K0 - 1) 1 (L ^ E0)).symm
        _ ≤ B0 * L ^ E0 := Nat.mul_le_mul_right _ hleB
    have hassoc : pkFregeSystem.size πpk + cnfSize (diagRamseyCNF k N) + ramseyNumVars N + 2 =
        pkFregeSystem.size πpk + (cnfSize (diagRamseyCNF k N) + ramseyNumVars N + 2) := by
      simp [Nat.add_assoc]
    rw [hassoc]
    exact Nat.le_trans (Nat.add_le_add hpk_le (Nat.le_trans hsz_cnf hLsq_le)) hsum
  clear hK0 hE0 hπpk hpowE0
  have hB0_pos : 1 ≤ B0 := Nat.succ_le_succ (Nat.zero_le _)
  have hlift : ∀ (c d : Nat), c ≤ cMax → d ≤ dMax →
      c * (pkFregeSystem.size πpk + cnfSize (diagRamseyCNF k N) + ramseyNumVars N + 2) ^ d ≤
        (cMax + 1) * B0 ^ dMax * L ^ (E0 * dMax) := by
    intro c d hc hd
    have h1 : (pkFregeSystem.size πpk + cnfSize (diagRamseyCNF k N) + ramseyNumVars N + 2) ^ d ≤
        (B0 * L ^ E0) ^ d := Nat.pow_le_pow_left hbase d
    have h2 : (B0 * L ^ E0) ^ d = B0 ^ d * L ^ (E0 * d) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    have h3 : B0 ^ d ≤ B0 ^ dMax := Nat.pow_le_pow_right hB0_pos hd
    have h4 : L ^ (E0 * d) ≤ L ^ (E0 * dMax) := Nat.pow_le_pow_right hL1 (Nat.mul_le_mul_left E0 hd)
    calc c * (pkFregeSystem.size πpk + cnfSize (diagRamseyCNF k N) + ramseyNumVars N + 2) ^ d
        ≤ (cMax + 1) * (B0 ^ d * L ^ (E0 * d)) := by
          rw [← h2]; exact Nat.mul_le_mul (Nat.le_succ_of_le hc) h1
      _ ≤ (cMax + 1) * (B0 ^ dMax * L ^ (E0 * dMax)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h3 h4)
      _ = (cMax + 1) * B0 ^ dMax * L ^ (E0 * dMax) := (Nat.mul_assoc _ _ _).symm
  have hLD : (cMax + 1) * B0 ^ dMax * L ^ (E0 * dMax) ≤ C * L ^ D := by
    have hpowD : L ^ (E0 * dMax) ≤ L ^ D := Nat.pow_le_pow_right hL1 (Nat.le_add_right _ 6)
    have hcoeff : (cMax + 1) * B0 ^ dMax ≤ C := by
      dsimp only [C]
      have h1 : (cMax + 1) * B0 ^ dMax ≤ 20 * ((cMax + 1) * B0 ^ dMax) :=
        Nat.le_mul_of_pos_left _ (by decide)
      rw [← Nat.mul_assoc] at h1
      exact Nat.le_trans h1 (Nat.le_add_right _ 20)
    exact Nat.mul_le_mul hcoeff hpowD
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨πer, hπer⟩ := hER πpk
    have hπer' : πer.size ≤ (cMax + 1) * B0 ^ dMax * L ^ (E0 * dMax) :=
      Nat.le_trans hπer (hlift cER dER
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
    obtain ⟨ρ, hkρ, hLρ, hszρ⟩ := iTreeRes_of_er πer
    obtain ⟨_, hcard⟩ := implicitProof_unfold ρ
    refine ⟨ρ, hkρ, hLρ, by rw [hcard, hkρ, hLρ], Nat.le_trans hszρ ?_⟩
    exact diagRamsey_iTreeRes_poly_arith hL2 hB0_pos
      (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_trans (Nat.le_add_left _ _) hsz_cnf))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 2) hsz_cnf))
      hπer'
  · obtain ⟨π, hπ⟩ := hT πpk
    exact ⟨π, Nat.le_trans hπ (Nat.le_trans (hlift cT dT
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hLD)⟩
  · obtain ⟨π, hπ⟩ := hR πpk
    exact ⟨π, Nat.le_trans hπ (Nat.le_trans (hlift cR dR
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))) hLD)⟩
  · obtain ⟨π, hπ⟩ := hI πpk
    exact ⟨π, Nat.le_trans hπ (Nat.le_trans (hlift cI dI
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hLD)⟩

/-- **Unconditional Separation of Weak Systems from Implicit Proof Systems on Diagonal Ramsey
(`diagRamsey_weak_vs_implicit_separation`):**
1. `[TreeRes, EF]`, `[DAGRes, EF]`, and `iEF` all refute `diagRamseyCNF k N` in fixed polynomial
   size in `|(diagRamseyCNF k N)|` for every `k ≥ 2` and `N ≥ 4 ^ k`, whereas
2. `DAGRes` (hence `TreeRes`) and every constant-depth `AC⁰`-Frege system require super-polynomial
   size in `|(diagRamseyCNF K (diagRamseyNumber K))|`. -/
theorem diagRamsey_weak_vs_implicit_separation :
    (∃ C D : Nat, ∀ k N : Nat, 2 ≤ k → 4 ^ k ≤ N →
      (∃ π : (iTreeResSystem efSystem).Proof (diagRamseyCNF k N),
        (iTreeResSystem efSystem).size π ≤ C * ((diagRamseyCNF k N).length + 2) ^ D) ∧
      (∃ π : (iResSystem efSystem).Proof (diagRamseyCNF k N),
        (iResSystem efSystem).size π ≤ C * ((diagRamseyCNF k N).length + 2) ^ D) ∧
      (∃ π : iEFSystem.Proof (diagRamseyCNF k N),
        iEFSystem.size π ≤ C * ((diagRamseyCNF k N).length + 2) ^ D)) ∧
    (∀ C D : Nat, ∃ K : Nat, 4 ≤ K ∧
      (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
      ∀ π : DAGResProof (diagRamseyCNF K (diagRamseyNumber K)),
        C * ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D < π.size) ∧
    (∀ d C D : Nat, ∃ K : Nat, 4 ≤ K ∧
      (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
      ∀ π : AC0FregeRefutation (diagRamseyCNF K (diagRamseyNumber K)) d,
        C * ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D < π.symbolSize) := by
  obtain ⟨C, D, hU⟩ := implicit_proves_diagRamsey_poly
  refine ⟨⟨C, D, fun k N hk hN => let h := hU k N hk hN; ⟨h.2.1, h.2.2.1, h.2.2.2⟩⟩,
    dagRes_diagRamsey_superpoly_in_cnfSize, ac0Frege_diagRamsey_superpoly_in_cnfSize⟩

/-- **Krajíček's Reduction of Strong Proof Systems to Implicit Proof Systems (`strong_to_implicit_reduction`):**
cleanly separates the unconditional simulations of `PK`-Frege and `EF` by `[TreeRes, EF]`,
`[DAGRes, EF]`, and `iEF` from the explicit local-reflection interface `LocalReflection P Q shape S`
for an arbitrary strong proof system `S`:
1. Unconditionally: `PSimulates (iTreeResSystem efSystem) pkFregeSystem`,
   `PSimulates (iResSystem efSystem) pkFregeSystem`, and `PSimulates iEFSystem pkFregeSystem`.
2. Parametrically: for any local format `P`, certificate system `Q`, shape `shape`, and proof
   system `S` satisfying `LocalReflection P Q shape S`, `[P, Q]` polynomially simulates `S`
   (`PSimulates (implicitSystem P Q shape) S`). -/
theorem strong_to_implicit_reduction :
    (PSimulates (iTreeResSystem efSystem) pkFregeSystem ∧
     PSimulates (iResSystem efSystem) pkFregeSystem ∧
     PSimulates iEFSystem pkFregeSystem) ∧
    (∀ (P : LocalFormat) (Q : CNFProofSystem) (shape : Shape) (S : CNFProofSystem),
      LocalReflection P Q shape S → PSimulates (implicitSystem P Q shape) S) :=
  ⟨⟨ImplicitProofs.pSimulates_trans iTreeRes_ef_p_simulates_ef ef_p_simulates_pkFrege,
    ImplicitProofs.pSimulates_trans iRes_ef_p_simulates_ef ef_p_simulates_pkFrege,
    ImplicitProofs.pSimulates_trans ef_p_simulates_in_iEF ef_p_simulates_pkFrege⟩,
   fun _ _ _ _ h => localReflection_implies_implicit_simulation h⟩

/-- **Hardness Transfer from Implicit Proof Systems to Strong Systems (`strong_to_implicit_hardness_transfer`):**
if `S` satisfies `LocalReflection P Q shape S` (so `[P, Q]` `p`-simulates `S`), then any CNF
family hard for `[P, Q]` (super-polynomial proof size) is also hard for `S`. -/
theorem strong_to_implicit_hardness_transfer {P : LocalFormat} {Q : CNFProofSystem} {shape : Shape}
    {S : CNFProofSystem} (hrefl : LocalReflection P Q shape S)
    {nVar : Nat → Nat} (fam : ∀ k : Nat, CNF (nVar k))
    (hhard : ∀ C D : Nat, ∃ k : Nat,
      ∀ π : (implicitSystem P Q shape).Proof (fam k),
        C * (cnfSize (fam k) + nVar k + 2) ^ D < (implicitSystem P Q shape).size π) :
    ∀ C D : Nat, ∃ k : Nat,
      ∀ π : S.Proof (fam k), C * (cnfSize (fam k) + nVar k + 2) ^ D < S.size π := by
  obtain ⟨cSim, dSim, hsim⟩ := localReflection_implies_implicit_simulation hrefl
  intro C D
  let C' := cSim * (C + 2) ^ dSim + 1
  let D' := (D + 1) * dSim
  obtain ⟨k, hk⟩ := hhard C' D'
  refine ⟨k, fun π => ?_⟩
  by_contra hle
  have hS : S.size π ≤ C * (cnfSize (fam k) + nVar k + 2) ^ D := by omega
  obtain ⟨π', hπ'⟩ := hsim π
  have hlb := hk π'
  set M := cnfSize (fam k) + nVar k + 2 with hM
  have hM1 : 1 ≤ M := by omega
  have hMD : M ^ D ≤ M ^ (D + 1) := Nat.pow_le_pow_right hM1 (by omega)
  have hM_le : M ≤ M ^ (D + 1) := by
    calc M = M ^ 1 := (Nat.pow_one M).symm
      _ ≤ M ^ (D + 1) := Nat.pow_le_pow_right hM1 (by omega)
  have hsum_le : S.size π + M ≤ (C + 2) * M ^ (D + 1) := by
    have h1 : C * M ^ D ≤ C * M ^ (D + 1) := Nat.mul_le_mul_left C hMD
    have h2 : (C + 2) * M ^ (D + 1) = C * M ^ (D + 1) + 2 * M ^ (D + 1) := by ring
    omega
  have hpow_le : (S.size π + M) ^ dSim ≤ (C + 2) ^ dSim * M ^ D' := by
    calc (S.size π + M) ^ dSim ≤ ((C + 2) * M ^ (D + 1)) ^ dSim := Nat.pow_le_pow_left hsum_le dSim
      _ = (C + 2) ^ dSim * M ^ D' := by rw [Nat.mul_pow, ← Nat.pow_mul]
  have hup : (implicitSystem P Q shape).size π' ≤ C' * M ^ D' := by
    have h1 : cSim * (S.size π + M) ^ dSim ≤ cSim * ((C + 2) ^ dSim * M ^ D') :=
      Nat.mul_le_mul_left cSim hpow_le
    have h2 : cSim * ((C + 2) ^ dSim * M ^ D') = (cSim * (C + 2) ^ dSim) * M ^ D' := by ring
    have h3 : (cSim * (C + 2) ^ dSim) * M ^ D' ≤ C' * M ^ D' :=
      Nat.mul_le_mul_right _ (by dsimp only [C']; omega)
    have harg : S.size π + cnfSize (fam k) + nVar k + 2 = S.size π + M := by dsimp only [M]; omega
    rw [harg] at hπ'
    exact Nat.le_trans hπ' (Nat.le_trans h1 (h2 ▸ h3))
  omega

/-- **Iterability Transfer from Implicit Systems to Strong Systems
(`strong_iterability_from_implicit_iterability`):**
if `S` satisfies `LocalReflection P Q shape S` and a proof complexity generator `g : PCGen` is
iterable for the implicit proof system `[P, Q]`, then `g` is also iterable for `S` (and therefore
induces hard pullback dominating-set tautologies for `S` under `DomSetIterSimulation`). -/
theorem strong_iterability_from_implicit_iterability {P : LocalFormat} {Q : CNFProofSystem}
    {shape : Shape} {S : CNFProofSystem} (hrefl : LocalReflection P Q shape S)
    (g : PCGen) (hiter : IsIterable (implicitSystem P Q shape) g) :
    IsIterable S g := by
  obtain ⟨cSim, dSim, hsim⟩ := localReflection_implies_implicit_simulation hrefl
  intro k c₀ d₀
  let Ctot : Nat := c₀ + 13 * k * c₀ + 13 * k + 3
  let C' : Nat := max c₀ (cSim * Ctot ^ dSim)
  let D' : Nat := max (max d₀ 1) (max d₀ 1 * dSim)
  obtain ⟨n₀, hn₀⟩ := hiter k C' D'
  refine ⟨n₀, fun n hn St N hN hSt hwin π => Nat.lt_of_not_le fun hle => ?_⟩
  set T := g.tauSize n + 1 with hT_def
  have hT1 : 1 ≤ T := Nat.succ_pos _
  have hTd0 : T ^ d₀ ≤ T ^ max d₀ 1 := Nat.pow_le_pow_right hT1 (Nat.le_max_left _ _)
  have hT_le_pow : T ≤ T ^ max d₀ 1 := by
    calc T = T ^ 1 := (Nat.pow_one T).symm
      _ ≤ T ^ max d₀ 1 := Nat.pow_le_pow_right hT1 (Nat.le_max_right _ _)
  have h1_le_pow : 1 ≤ T ^ max d₀ 1 := Nat.one_le_pow _ _ hT1
  have hSt' : St.gates.length ≤ C' * T ^ D' := by
    calc St.gates.length ≤ c₀ * T ^ d₀ := hSt
      _ ≤ C' * T ^ d₀ := Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
      _ ≤ C' * T ^ D' := Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hT1 (Nat.le_trans (Nat.le_max_left d₀ 1) (Nat.le_max_left _ _)))
  obtain ⟨π', hπ'⟩ := hsim π
  have hlb := hn₀ n hn St N hN hSt' hwin π'
  have hcnf_len := gameCNF_length_le N (g.circ n) St k
  have hcnf_sz : cnfSize (gameCNF N (g.circ n) St k) ≤
      (gameCNF N (g.circ n) St k).length * 4 :=
    cnfSize_le_length_mul _ 3 (gameCNF_width_le N (g.circ n) St k)
  have hG_le : (g.circ n).inLen + (g.circ n).gates.length + (g.circ n).outputs.length ≤ T := by
    dsimp only [T, PCGen.tauSize]; omega
  have hN_le : N ≤ k * (T + St.gates.length) := by
    rw [hN]; unfold blockWidth; exact Nat.mul_le_mul_left k (by omega)
  have hcnf_le : cnfSize (gameCNF N (g.circ n) St k) ≤ 12 * k * (T + St.gates.length) := by
    have h1 : (gameCNF N (g.circ n) St k).length ≤ 3 * k * (T + St.gates.length) := by
      have hm : 3 * (St.gates.length + (g.circ n).gates.length) + 2 * (g.circ n).outputs.length ≤
          3 * (T + St.gates.length) := by omega
      have h2 := Nat.mul_le_mul_left k hm
      have h3 : k * (3 * (T + St.gates.length)) = 3 * k * (T + St.gates.length) := by ring
      omega
    have h2 : (gameCNF N (g.circ n) St k).length * 4 ≤ (3 * k * (T + St.gates.length)) * 4 :=
      Nat.mul_le_mul_right 4 h1
    have h3 : (3 * k * (T + St.gates.length)) * 4 = 12 * k * (T + St.gates.length) := by ring
    omega
  have hSt_pow : St.gates.length ≤ c₀ * T ^ max d₀ 1 :=
    Nat.le_trans hSt (Nat.mul_le_mul_left c₀ hTd0)
  have hS_pow : S.size π ≤ c₀ * T ^ max d₀ 1 :=
    Nat.le_trans hle (Nat.mul_le_mul_left c₀ hTd0)
  have hsum_T : T + St.gates.length ≤ (c₀ + 1) * T ^ max d₀ 1 := by
    have heq : (c₀ + 1) * T ^ max d₀ 1 = c₀ * T ^ max d₀ 1 + T ^ max d₀ 1 := by ring
    omega
  have hsum_arg : S.size π + cnfSize (gameCNF N (g.circ n) St k) + N + 2 ≤
      Ctot * T ^ max d₀ 1 := by
    have h13 : 13 * k * (T + St.gates.length) ≤ 13 * k * ((c₀ + 1) * T ^ max d₀ 1) :=
      Nat.mul_le_mul_left (13 * k) hsum_T
    have heq1 : 13 * k * ((c₀ + 1) * T ^ max d₀ 1) =
        (13 * k * c₀ + 13 * k) * T ^ max d₀ 1 := by ring
    have heq2 : Ctot * T ^ max d₀ 1 =
        c₀ * T ^ max d₀ 1 + (13 * k * c₀ + 13 * k) * T ^ max d₀ 1 + 3 * T ^ max d₀ 1 := by
      dsimp only [Ctot]; ring
    have h13split : 12 * k * (T + St.gates.length) + k * (T + St.gates.length) =
        13 * k * (T + St.gates.length) := by ring
    omega
  have hup : (implicitSystem P Q shape).size π' ≤ C' * T ^ D' := by
    calc (implicitSystem P Q shape).size π'
        ≤ cSim * (S.size π + cnfSize (gameCNF N (g.circ n) St k) + N + 2) ^ dSim := hπ'
      _ ≤ cSim * (Ctot * T ^ max d₀ 1) ^ dSim :=
          Nat.mul_le_mul_left cSim (Nat.pow_le_pow_left hsum_arg dSim)
      _ = (cSim * Ctot ^ dSim) * T ^ (max d₀ 1 * dSim) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
      _ ≤ C' * T ^ (max d₀ 1 * dSim) := Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
      _ ≤ C' * T ^ D' := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT1 (Nat.le_max_right _ _))
  exact Nat.not_lt.mpr hup hlb

/-! ## Section 3: Unconditional Weak-System Lower Bounds on `domSetCNF` and `diagRamseyCNF` -/

/-- Decidable check whether a partial assignment `ρ` to `domSetCNF N k` directly forces directed
edge `a → b` (either via the edge variable `{a, b}` or via a witness variable `y_{idx, a} = true`
with `b ∈ kSubsetOf N k idx`). -/
def ForcedBeat {N k : Nat} (ρ : PartialAssign (domSetNumVars N k)) (a b : Fin N) : Prop :=
  (∃ h : a.val < b.val, ρ (domSetEdgeVar a b h) = some true) ∨
  (∃ h : b.val < a.val, ρ (domSetEdgeVar b a h) = some false) ∨
  (∃ idx : Fin (numKSubsets N k), b ∈ kSubsetOf N k idx ∧ ρ (domSetWitVar idx a) = some true)

/-- Computable Boolean decider for `ForcedBeat ρ a b`. -/
def forcedBeatBool {N k : Nat} (ρ : PartialAssign (domSetNumVars N k)) (a b : Fin N) : Bool :=
  (if h : a.val < b.val then ρ (domSetEdgeVar a b h) == some true else false) ||
  (if h : b.val < a.val then ρ (domSetEdgeVar b a h) == some false else false) ||
  (List.finRange (numKSubsets N k)).any fun idx =>
    decide (b ∈ kSubsetOf N k idx) && (ρ (domSetWitVar idx a) == some true)

/-- Exact Boolean reflection for `ForcedBeat`. -/
theorem forcedBeatBool_eq_true_iff {N k : Nat} (ρ : PartialAssign (domSetNumVars N k))
    (a b : Fin N) : forcedBeatBool ρ a b = true ↔ ForcedBeat ρ a b := by
  unfold forcedBeatBool ForcedBeat
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ((h1 | h2) | h3)
    · by_cases hlt : a.val < b.val
      · simp only [hlt, ↓reduceDIte, beq_iff_eq] at h1; exact Or.inl ⟨hlt, h1⟩
      · simp only [hlt, ↓reduceDIte] at h1; cases h1
    · by_cases hlt : b.val < a.val
      · simp only [hlt, ↓reduceDIte, beq_iff_eq] at h2; exact Or.inr (Or.inl ⟨hlt, h2⟩)
      · simp only [hlt, ↓reduceDIte] at h2; cases h2
    · exact Or.inr (Or.inr h3)
  · rintro (⟨hlt, h1⟩ | ⟨hlt, h2⟩ | h3)
    · left; left; simp [hlt, h1]
    · left; right; simp [hlt, h2]
    · right; exact h3

/-- **Edge consistency invariant (`EdgeConsistent ρ`):**
1. no witness variable `y_{idx, u}` with `u ∈ kSubsetOf N k idx` is set to `true`, and
2. no distinct pair `a ≠ b` is forced in both directions (`a → b` and `b → a`). -/
def EdgeConsistent {N k : Nat} (ρ : PartialAssign (domSetNumVars N k)) : Prop :=
  (∀ (idx : Fin (numKSubsets N k)) (u : Fin N),
    u ∈ kSubsetOf N k idx → ρ (domSetWitVar idx u) ≠ some true) ∧
  (∀ a b : Fin N, a ≠ b → ¬ (ForcedBeat ρ a b ∧ ForcedBeat ρ b a))

/-- `ForcedBeat` is monotone under `SubAssign`. -/
theorem forcedBeat_mono {N k : Nat} {ρ₁ ρ₂ : PartialAssign (domSetNumVars N k)}
    (hsub : SubAssign ρ₁ ρ₂) {a b : Fin N} (hf : ForcedBeat ρ₁ a b) : ForcedBeat ρ₂ a b := by
  rcases hf with ⟨h, h1⟩ | ⟨h, h2⟩ | ⟨idx, hmem, h3⟩
  · exact Or.inl ⟨h, hsub _ true h1⟩
  · exact Or.inr (Or.inl ⟨h, hsub _ false h2⟩)
  · exact Or.inr (Or.inr ⟨idx, hmem, hsub _ true h3⟩)

/-- `EdgeConsistent` is downward closed under `SubAssign`. -/
theorem edgeConsistent_of_subAssign {N k : Nat} {ρ₁ ρ₂ : PartialAssign (domSetNumVars N k)}
    (hsub : SubAssign ρ₁ ρ₂) (hec : EdgeConsistent ρ₂) : EdgeConsistent ρ₁ :=
  ⟨fun idx u hu htrue => hec.1 idx u hu (hsub _ true htrue),
   fun a b hne ⟨hab, hba⟩ => hec.2 a b hne ⟨forcedBeat_mono hsub hab, forcedBeat_mono hsub hba⟩⟩

/-- `EdgeConsistent` holds for `emptyAssign`. -/
theorem edgeConsistent_emptyAssign (N k : Nat) :
    EdgeConsistent (N := N) (k := k) (emptyAssign (domSetNumVars N k)) := by
  refine ⟨(fun _ _ _ h => by cases h), fun _ _ _ h => ?_⟩
  rcases h.1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

/-- `EdgeConsistent` prevents any exclusion or non-domination clause of `domSetCNF N k` from being
falsified by `ρ`. -/
private theorem edgeConsistent_blocks_excl_and_nondom {N k : Nat}
    {ρ : PartialAssign (domSetNumVars N k)} (hec : EdgeConsistent ρ) :
    (∀ (idx : Fin (numKSubsets N k)) (u : Fin N), u ∈ kSubsetOf N k idx →
      Clause.falsifiedBy ρ [⟨domSetWitVar idx u, false⟩] = false) ∧
    (∀ (idx : Fin (numKSubsets N k)) (v u : Fin N) (hne : u ≠ v), u ∈ kSubsetOf N k idx →
      Clause.falsifiedBy ρ [⟨domSetWitVar idx v, false⟩, notBeatsLit u v hne] = false) := by
  refine ⟨fun idx u hu => ?_, fun idx v u hne hu => ?_⟩
  · cases hf : Clause.falsifiedBy ρ [⟨domSetWitVar idx u, false⟩] with
    | false => rfl
    | true =>
        exfalso
        have h1 := (Clause.falsifiedBy_iff ρ _).mp hf ⟨domSetWitVar idx u, false⟩ List.mem_cons_self
        exact hec.1 idx u hu h1
  · cases hf : Clause.falsifiedBy ρ [⟨domSetWitVar idx v, false⟩, notBeatsLit u v hne] with
    | false => rfl
    | true =>
        exfalso
        have hall := (Clause.falsifiedBy_iff ρ _).mp hf
        have h1 : ρ (domSetWitVar idx v) = some true := hall _ List.mem_cons_self
        have h2 := hall (notBeatsLit u v hne) (List.mem_cons_of_mem _ List.mem_cons_self)
        have hvu : ForcedBeat ρ v u := Or.inr (Or.inr ⟨idx, hu, h1⟩)
        have huv : ForcedBeat ρ u v := by
          dsimp only [notBeatsLit] at h2
          by_cases hlt : u.val < v.val
          · simp only [hlt, ↓reduceDIte] at h2
            exact Or.inl ⟨hlt, h2⟩
          · simp only [hlt, ↓reduceDIte] at h2
            exact Or.inr (Or.inl ⟨Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
              fun he => hne (Fin.ext he.symm), h2⟩)
        exact hec.2 u v hne ⟨huv, hvu⟩

/-- Variable decoder for `domSetNumVars N k`: splits each variable index into either an edge pair
`(u, v)` (`u < v`) or a witness pair `(idx, v)`. -/
private def decodeDomSetVar {N k : Nat} (q : Fin (domSetNumVars N k)) :
    Sum { p : Fin N × Fin N // p.1.val < p.2.val } (Fin (numKSubsets N k) × Fin N) :=
  if hlt : q.val < ramseyNumVars N then
    Sum.inl (decodeEdgeVar ⟨q.val, hlt⟩)
  else
    have hN : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      have hq : q.val < ramseyNumVars N + numKSubsets N k * N := q.isLt
      have hmul0 : numKSubsets N k * N = 0 := by rw [hN0, Nat.mul_zero]
      omega
    let off := q.val - ramseyNumVars N
    have hoff_lt : off < numKSubsets N k * N := by
      have hq := q.isLt; unfold domSetNumVars at hq; omega
    have hidx_lt : off / N < numKSubsets N k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    Sum.inr (⟨off / N, hidx_lt⟩, ⟨off % N, Nat.mod_lt off hN⟩)

private theorem decodeDomSetVar_eq_inl {N k : Nat} {q : Fin (domSetNumVars N k)}
    {p : { p : Fin N × Fin N // p.1.val < p.2.val }} (h : decodeDomSetVar q = Sum.inl p) :
    domSetEdgeVar p.1.1 p.1.2 p.2 = q := by
  unfold decodeDomSetVar at h
  split_ifs at h with hlt
  · injection h with hp
    subst hp
    apply Fin.ext
    dsimp only [domSetEdgeVar]
    have hed := edgeVar_decodeEdgeVar ⟨q.val, hlt⟩
    exact congrArg Fin.val hed

private theorem decodeDomSetVar_eq_inr {N k : Nat} {q : Fin (domSetNumVars N k)}
    {idx : Fin (numKSubsets N k)} {v : Fin N} (h : decodeDomSetVar q = Sum.inr (idx, v)) :
    domSetWitVar idx v = q := by
  unfold decodeDomSetVar at h
  split_ifs at h with hlt
  · injection h with hp
    have hidx : idx.val = (q.val - ramseyNumVars N) / N := by
      have := congrArg (fun x => x.1.val) hp; exact this.symm
    have hv : v.val = (q.val - ramseyNumVars N) % N := by
      have := congrArg (fun x => x.2.val) hp; exact this.symm
    apply Fin.ext
    dsimp only [domSetWitVar]
    have hdm : N * ((q.val - ramseyNumVars N) / N) + (q.val - ramseyNumVars N) % N =
        q.val - ramseyNumVars N := Nat.div_add_mod (q.val - ramseyNumVars N) N
    rw [hidx, hv, Nat.mul_comm ((q.val - ramseyNumVars N) / N) N]
    omega

/-- Edge-variable injectivity inside `domSetCNF N k`. -/
private theorem domSetEdgeVar_inj {N k : Nat} {a₁ b₁ a₂ b₂ : Fin N}
    {h₁ : a₁.val < b₁.val} {h₂ : a₂.val < b₂.val}
    (heq : domSetEdgeVar (k := k) a₁ b₁ h₁ = domSetEdgeVar a₂ b₂ h₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hv_val : (domSetEdgeVar (k := k) a₁ b₁ h₁).val =
      (domSetEdgeVar (k := k) a₂ b₂ h₂).val := congrArg Fin.val heq
  exact edgeVar_inj h₁ h₂ (Fin.ext hv_val)

/-- Helper: setting an unassigned edge variable `e = domSetEdgeVar a b h` to `true` (when
`¬ ForcedBeat ρ b a`) or `false` (when `¬ ForcedBeat ρ a b`) preserves `EdgeConsistent`. -/
private theorem edgeConsistent_assignSet_edge {N k : Nat}
    {ρ : PartialAssign (domSetNumVars N k)} (hec : EdgeConsistent ρ)
    {a b : Fin N} (h : a.val < b.val) (hnone : ρ (domSetEdgeVar a b h) = none)
    (val : Bool) (hguard : if val then ¬ ForcedBeat ρ b a else ¬ ForcedBeat ρ a b) :
    EdgeConsistent (assignSet ρ (domSetEdgeVar a b h) val) := by
  let q := domSetEdgeVar (k := k) a b h
  have hforced_iff : ∀ x y : Fin N, ForcedBeat (assignSet ρ q val) x y ↔
      ForcedBeat ρ x y ∨ (if val then x = a ∧ y = b else x = b ∧ y = a) := by
    intro x y
    constructor
    · rintro (⟨hxy, h1⟩ | ⟨hyx, h2⟩ | ⟨idx, hmem, h3⟩)
      · by_cases heq : domSetEdgeVar (k := k) x y hxy = q
        · rw [heq, assignSet_self] at h1
          obtain ⟨rfl, rfl⟩ := domSetEdgeVar_inj heq
          have hvt : val = true := Option.some.inj h1
          subst hvt; exact Or.inr ⟨rfl, rfl⟩
        · rw [assignSet_ne _ heq] at h1; exact Or.inl (Or.inl ⟨hxy, h1⟩)
      · by_cases heq : domSetEdgeVar (k := k) y x hyx = q
        · rw [heq, assignSet_self] at h2
          obtain ⟨rfl, rfl⟩ := domSetEdgeVar_inj heq
          have hvf : val = false := Option.some.inj h2
          subst hvf; exact Or.inr ⟨rfl, rfl⟩
        · rw [assignSet_ne _ heq] at h2; exact Or.inl (Or.inr (Or.inl ⟨hyx, h2⟩))
      · have hne : domSetWitVar idx x ≠ q := (domSetEdgeVar_ne_witVar a b h idx x).symm
        rw [assignSet_ne _ hne] at h3
        exact Or.inl (Or.inr (Or.inr ⟨idx, hmem, h3⟩))
    · rintro (hf | hnew)
      · exact forcedBeat_mono (subAssign_assignSet_of_none hnone val) hf
      · cases val with
        | true =>
            obtain ⟨rfl, rfl⟩ := hnew
            exact Or.inl ⟨h, assignSet_self ρ q true⟩
        | false =>
            obtain ⟨rfl, rfl⟩ := hnew
            exact Or.inr (Or.inl ⟨h, assignSet_self ρ q false⟩)
  refine ⟨fun idx u hu htrue => ?_, fun x y hne ⟨hxy, hyx⟩ => ?_⟩
  · have hne : domSetWitVar idx u ≠ q := (domSetEdgeVar_ne_witVar a b h idx u).symm
    rw [assignSet_ne _ hne] at htrue
    exact hec.1 idx u hu htrue
  · rw [hforced_iff] at hxy hyx
    rcases hxy with hxy0 | hxyN
    · rcases hyx with hyx0 | hyxN
      · exact hec.2 x y hne ⟨hxy0, hyx0⟩
      · cases val with
        | true => obtain ⟨rfl, rfl⟩ := hyxN; exact hguard hxy0
        | false => obtain ⟨rfl, rfl⟩ := hyxN; exact hguard hxy0
    · rcases hyx with hyx0 | hyxN
      · cases val with
        | true => obtain ⟨rfl, rfl⟩ := hxyN; exact hguard hyx0
        | false => obtain ⟨rfl, rfl⟩ := hxyN; exact hguard hyx0
      · cases val with
        | true => obtain ⟨rfl, rfl⟩ := hxyN; exact hne hyxN.1.symm
        | false => obtain ⟨rfl, rfl⟩ := hxyN; exact hne hyxN.1.symm

/-- Helper: setting any unassigned witness variable to `false` preserves `EdgeConsistent` and never
creates new `ForcedBeat` pairs. -/
private theorem edgeConsistent_assignSet_wit_false {N k : Nat}
    {ρ : PartialAssign (domSetNumVars N k)} (hec : EdgeConsistent ρ)
    (idx : Fin (numKSubsets N k)) (v : Fin N) (hnone : ρ (domSetWitVar idx v) = none) :
    EdgeConsistent (assignSet ρ (domSetWitVar idx v) false) ∧
    ∀ x y : Fin N, ForcedBeat (assignSet ρ (domSetWitVar idx v) false) x y ↔ ForcedBeat ρ x y := by
  let q := domSetWitVar idx v
  have hforced : ∀ x y : Fin N, ForcedBeat (assignSet ρ q false) x y ↔ ForcedBeat ρ x y := by
    intro x y
    constructor
    · rintro (⟨hxy, h1⟩ | ⟨hyx, h2⟩ | ⟨idx', hmem, h3⟩)
      · rw [assignSet_ne _ (domSetEdgeVar_ne_witVar x y hxy idx v)] at h1
        exact Or.inl ⟨hxy, h1⟩
      · rw [assignSet_ne _ (domSetEdgeVar_ne_witVar y x hyx idx v)] at h2
        exact Or.inr (Or.inl ⟨hyx, h2⟩)
      · by_cases heq : domSetWitVar idx' x = q
        · rw [heq, assignSet_self] at h3; cases h3
        · rw [assignSet_ne _ heq] at h3; exact Or.inr (Or.inr ⟨idx', hmem, h3⟩)
    · exact forcedBeat_mono (subAssign_assignSet_of_none hnone false)
  refine ⟨⟨fun idx' u hu htrue => ?_, fun x y hne ⟨hxy, hyx⟩ =>
      hec.2 x y hne ⟨(hforced x y).mp hxy, (hforced y x).mp hyx⟩⟩, hforced⟩
  by_cases heq : domSetWitVar idx' u = q
  · rw [heq, assignSet_self] at htrue; cases htrue
  · rw [assignSet_ne _ heq] at htrue; exact hec.1 idx' u hu htrue

/-- Helper: setting an unassigned witness variable `domSetWitVar idx v` to `true` preserves
`EdgeConsistent` whenever `v ∉ kSubsetOf N k idx` and no `u ∈ kSubsetOf N k idx` has
`ForcedBeat ρ u v`. -/
private theorem edgeConsistent_assignSet_wit_true {N k : Nat}
    {ρ : PartialAssign (domSetNumVars N k)} (hec : EdgeConsistent ρ)
    (idx : Fin (numKSubsets N k)) (v : Fin N) (hnone : ρ (domSetWitVar idx v) = none)
    (hvnin : v ∉ kSubsetOf N k idx)
    (hguard : ∀ u ∈ kSubsetOf N k idx, ¬ ForcedBeat ρ u v) :
    EdgeConsistent (assignSet ρ (domSetWitVar idx v) true) ∧
    ∀ x y : Fin N, ForcedBeat (assignSet ρ (domSetWitVar idx v) true) x y ↔
      ForcedBeat ρ x y ∨ (x = v ∧ y ∈ kSubsetOf N k idx) := by
  let q := domSetWitVar idx v
  have hforced : ∀ x y : Fin N, ForcedBeat (assignSet ρ q true) x y ↔
      ForcedBeat ρ x y ∨ (x = v ∧ y ∈ kSubsetOf N k idx) := by
    intro x y
    constructor
    · rintro (⟨hxy, h1⟩ | ⟨hyx, h2⟩ | ⟨idx', hmem, h3⟩)
      · rw [assignSet_ne _ (domSetEdgeVar_ne_witVar x y hxy idx v)] at h1
        exact Or.inl (Or.inl ⟨hxy, h1⟩)
      · rw [assignSet_ne _ (domSetEdgeVar_ne_witVar y x hyx idx v)] at h2
        exact Or.inl (Or.inr (Or.inl ⟨hyx, h2⟩))
      · by_cases heq : domSetWitVar idx' x = q
        · obtain ⟨rfl, rfl⟩ := domSetWitVar_inj heq
          exact Or.inr ⟨rfl, hmem⟩
        · rw [assignSet_ne _ heq] at h3
          exact Or.inl (Or.inr (Or.inr ⟨idx', hmem, h3⟩))
    · rintro (hf | ⟨rfl, hmem⟩)
      · exact forcedBeat_mono (subAssign_assignSet_of_none hnone true) hf
      · exact Or.inr (Or.inr ⟨idx, hmem, assignSet_self ρ q true⟩)
  refine ⟨⟨fun idx' u hu htrue => ?_, fun x y hne ⟨hxy, hyx⟩ => ?_⟩, hforced⟩
  · by_cases heq : domSetWitVar idx' u = q
    · obtain ⟨rfl, rfl⟩ := domSetWitVar_inj heq
      exact hvnin hu
    · rw [assignSet_ne _ heq] at htrue
      exact hec.1 idx' u hu htrue
  · rw [hforced] at hxy hyx
    rcases hxy with hxy0 | ⟨rfl, hyD⟩
    · rcases hyx with hyx0 | ⟨rfl, hxD⟩
      · exact hec.2 x y hne ⟨hxy0, hyx0⟩
      · exact hguard x hxD hxy0
    · rcases hyx with hyx0 | ⟨rfl, _⟩
      · exact hguard y hyD hyx0
      · exact hne rfl

/-! ### Part 3A: Unconditional Exponential `TreeRes` Lower Bound on `domSetCNF N k` -/

/-- State of the Pudlák–Impagliazzo Prover–Delayer adversary for `domSetCNF N k`:
a partial assignment `assign` together with the list `stars` of variables on which the Delayer
allowed a free split (`*`). -/
private structure DomSetDelayerState (N k : Nat) where
  assign : PartialAssign (domSetNumVars N k)
  stars : List (Fin (domSetNumVars N k))

/-- Vertices of `Fin N` charged to a single starred variable `q` under partial assignment `ρ`:
at most `max k 1` vertices per starred variable. -/
private def coveredByStar {N k : Nat} (ρ : PartialAssign (domSetNumVars N k))
    (q : Fin (domSetNumVars N k)) : List (Fin N) :=
  match decodeDomSetVar q with
  | Sum.inl p => if ρ q = some true then [p.1.2] else [p.1.1]
  | Sum.inr (idx, v) => if ρ q = some true then kSubsetOf N k idx else [v]

private theorem coveredByStar_length_le {N k : Nat} (ρ : PartialAssign (domSetNumVars N k))
    (q : Fin (domSetNumVars N k)) : (coveredByStar ρ q).length ≤ max k 1 := by
  unfold coveredByStar
  cases h : decodeDomSetVar q with
  | inl p => split_ifs <;> simp [Nat.le_max_right]
  | inr iv =>
      split_ifs
      · rw [kSubsetOf_length]; exact Nat.le_max_left k 1
      · simp [Nat.le_max_right]

private theorem coveredByStar_assignSet_ne {N k : Nat} (ρ : PartialAssign (domSetNumVars N k))
    {q q' : Fin (domSetNumVars N k)} (hne : q' ≠ q) (val : Bool) :
    coveredByStar (assignSet ρ q val) q' = coveredByStar ρ q' := by
  unfold coveredByStar
  cases decodeDomSetVar q' <;> simp [assignSet_ne ρ hne]

/-- All vertices charged to the list of starred variables `stars`. -/
private def coveredVerts {N k : Nat} (ρ : PartialAssign (domSetNumVars N k))
    (stars : List (Fin (domSetNumVars N k))) : List (Fin N) :=
  stars.flatMap (coveredByStar ρ)

private theorem coveredVerts_length_le {N k : Nat} (ρ : PartialAssign (domSetNumVars N k))
    (stars : List (Fin (domSetNumVars N k))) :
    (coveredVerts ρ stars).length ≤ stars.length * max k 1 := by
  induction stars with
  | nil => simp [coveredVerts]
  | cons q qs ih =>
      simp only [coveredVerts, List.flatMap_cons, List.length_append, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      have h1 := coveredByStar_length_le ρ q
      change (coveredByStar ρ q).length + (coveredVerts ρ qs).length ≤
        qs.length * max k 1 + max k 1
      omega

private theorem coveredVerts_assignSet_of_all_ne {N k : Nat}
    (ρ : PartialAssign (domSetNumVars N k)) {stars : List (Fin (domSetNumVars N k))}
    {q : Fin (domSetNumVars N k)} (hall : ∀ q' ∈ stars, q' ≠ q) (val : Bool) :
    coveredVerts (assignSet ρ q val) stars = coveredVerts ρ stars := by
  induction stars with
  | nil => rfl
  | cons q' qs ih =>
      unfold coveredVerts
      rw [List.flatMap_cons, List.flatMap_cons,
          coveredByStar_assignSet_ne ρ (hall q' List.mem_cons_self) val]
      exact congrArg _ (ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)))

/-- Invariant maintained by the `domSetCNF N k` Delayer strategy. -/
private def domSetDelayerInv {N k : Nat} (s : DomSetDelayerState N k) : Prop :=
  (∀ q ∈ s.stars, s.assign q ≠ none) ∧
  EdgeConsistent s.assign ∧
  (∀ a b : Fin N, ForcedBeat s.assign a b → b ∈ coveredVerts s.assign s.stars) ∧
  (∀ (idx : Fin (numKSubsets N k)) (v : Fin N),
    v ∉ kSubsetOf N k idx → s.assign (domSetWitVar idx v) = some false →
      v ∈ coveredVerts s.assign s.stars)

/-- Explicit Pudlák–Impagliazzo `DelayerStrategy` for `domSetCNF N k` with initial potential
`(N - k) / max k 1`. -/
def domSetDelayerStrategy (N k : Nat) : DelayerStrategy (domSetCNF N k) where
  State := DomSetDelayerState N k
  assignOf s := s.assign
  pot s := (N - k) / max k 1 - s.stars.length
  Inv := domSetDelayerInv
  no_falsified s hs hpos := by
    obtain ⟨_, hec, _, hfalse_cov⟩ := hs
    have hmk_pos : 0 < max k 1 := by omega
    have hlt_div : s.stars.length < (N - k) / max k 1 := by omega
    have hmul_lt : s.stars.length * max k 1 < N - k := by
      have h1 : (s.stars.length + 1) * max k 1 ≤ ((N - k) / max k 1) * max k 1 :=
        Nat.mul_le_mul_right _ hlt_div
      have h2 : ((N - k) / max k 1) * max k 1 ≤ N - k := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le (N - k) (max k 1)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    have hk_le_N : k ≤ N := by omega
    have hcov_lt : k + (coveredVerts s.assign s.stars).length < N := by
      have hlen := coveredVerts_length_le s.assign s.stars
      omega
    have hblocks := edgeConsistent_blocks_excl_and_nondom hec
    exact (locallyConsistent_iff (domSetCNF N k) s.assign).mpr fun c hc => by
      rcases (mem_domSetCNF_iff c).mp hc with
        ⟨idx, rfl⟩ | ⟨idx, u, hu, rfl⟩ | ⟨idx, v, u, hne, hu, rfl⟩
      · cases hf : Clause.falsifiedBy s.assign (domSetExistClause N k idx) with
        | false => rfl
        | true =>
            exfalso
            have hall_f := (Clause.falsifiedBy_iff s.assign _).mp hf
            have hsub : ∀ v ∈ List.finRange N,
                v ∈ kSubsetOf N k idx ++ coveredVerts s.assign s.stars := by
              intro v _
              by_cases hvD : v ∈ kSubsetOf N k idx
              · exact List.mem_append_left _ hvD
              · have hlit_mem : ⟨domSetWitVar idx v, true⟩ ∈ domSetExistClause N k idx :=
                  List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
                have hvf : s.assign (domSetWitVar idx v) = some false := hall_f _ hlit_mem
                exact List.mem_append_right _ (hfalse_cov idx v hvD hvf)
            have hle := nodup_length_le_of_subset (List.finRange N)
              (kSubsetOf N k idx ++ coveredVerts s.assign s.stars)
              (List.nodup_finRange N) hsub
            simp only [List.length_finRange, List.length_append, kSubsetOf_length] at hle
            omega
      · exact hblocks.1 idx u hu
      · exact hblocks.2 idx v u hne hu
  move s hs _ q hq_none := by
    obtain ⟨hstars_ne, hec, hbeat_cov, hfalse_cov⟩ := hs
    have hall_ne : ∀ q' ∈ s.stars, q' ≠ q := fun q' hq' heq => hstars_ne q' hq' (heq ▸ hq_none)
    cases hdec : decodeDomSetVar q with
    | inl p =>
        have hq_eq : domSetEdgeVar (k := k) p.1.1 p.1.2 p.2 = q := decodeDomSetVar_eq_inl hdec
        let a := p.1.1
        let b := p.1.2
        have hab_lt : a.val < b.val := p.2
        have hne_ab : a ≠ b := fun h => by rw [h] at hab_lt; exact Nat.lt_irrefl _ hab_lt
        have hnone_e : s.assign (domSetEdgeVar a b hab_lt) = none := hq_eq.symm ▸ hq_none
        cases hfb_ab : forcedBeatBool s.assign a b with
        | true =>
            -- Already forced `a → b`: answer `true` at 0 cost!
            have hfab : ForcedBeat s.assign a b := (forcedBeatBool_eq_true_iff _ _ _).mp hfb_ab
            have hnfba : ¬ ForcedBeat s.assign b a := fun h => hec.2 a b hne_ab ⟨hfab, h⟩
            have hec' : EdgeConsistent (assignSet s.assign q true) :=
              hq_eq ▸ edgeConsistent_assignSet_edge hec hab_lt hnone_e true hnfba
            have hcov_eq := coveredVerts_assignSet_of_all_ne s.assign hall_ne true
            right; left
            refine ⟨⟨assignSet s.assign q true, s.stars⟩, ⟨?_, hec', ?_, ?_⟩, rfl, Nat.le_refl _⟩
            · intro q' hq'; dsimp only at hq' ⊢
              rw [assignSet_ne _ (hall_ne q' hq')]; exact hstars_ne q' hq'
            · intro x y hxy; dsimp only at hxy ⊢
              rw [hcov_eq]
              have hxy0 : ForcedBeat s.assign x y := by
                rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨idx, hm, h3⟩
                · by_cases he : domSetEdgeVar (k := k) x y h1 = q
                  · rw [← hq_eq] at he; obtain ⟨rfl, rfl⟩ := domSetEdgeVar_inj he; exact hfab
                  · rw [assignSet_ne _ he] at h2; exact Or.inl ⟨h1, h2⟩
                · by_cases he : domSetEdgeVar (k := k) y x h1 = q
                  · rw [he, assignSet_self] at h2; cases h2
                  · rw [assignSet_ne _ he] at h2; exact Or.inr (Or.inl ⟨h1, h2⟩)
                · rw [← hq_eq] at h3
                  rw [assignSet_ne _ (domSetEdgeVar_ne_witVar a b hab_lt idx x).symm] at h3
                  exact Or.inr (Or.inr ⟨idx, hm, h3⟩)
              exact hbeat_cov x y hxy0
            · intro idx v hvD hvf; dsimp only at hvf ⊢
              rw [hcov_eq]
              rw [← hq_eq, assignSet_ne _ (domSetEdgeVar_ne_witVar a b hab_lt idx v).symm] at hvf
              exact hfalse_cov idx v hvD hvf
        | false =>
            have hnfab : ¬ ForcedBeat s.assign a b := fun h => by
              have ht := (forcedBeatBool_eq_true_iff _ _ _).mpr h; rw [hfb_ab] at ht; cases ht
            cases hfb_ba : forcedBeatBool s.assign b a with
            | true =>
                -- Already forced `b → a`: answer `false` at 0 cost!
                have hfba : ForcedBeat s.assign b a := (forcedBeatBool_eq_true_iff _ _ _).mp hfb_ba
                have hec' : EdgeConsistent (assignSet s.assign q false) :=
                  hq_eq ▸ edgeConsistent_assignSet_edge hec hab_lt hnone_e false hnfab
                have hcov_eq := coveredVerts_assignSet_of_all_ne s.assign hall_ne false
                left
                refine ⟨⟨assignSet s.assign q false, s.stars⟩, ⟨?_, hec', ?_, ?_⟩, rfl, Nat.le_refl _⟩
                · intro q' hq'; dsimp only at hq' ⊢
                  rw [assignSet_ne _ (hall_ne q' hq')]; exact hstars_ne q' hq'
                · intro x y hxy; dsimp only at hxy ⊢
                  rw [hcov_eq]
                  have hxy0 : ForcedBeat s.assign x y := by
                    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨idx, hm, h3⟩
                    · by_cases he : domSetEdgeVar (k := k) x y h1 = q
                      · rw [he, assignSet_self] at h2; cases h2
                      · rw [assignSet_ne _ he] at h2; exact Or.inl ⟨h1, h2⟩
                    · by_cases he : domSetEdgeVar (k := k) y x h1 = q
                      · rw [← hq_eq] at he; obtain ⟨rfl, rfl⟩ := domSetEdgeVar_inj he; exact hfba
                      · rw [assignSet_ne _ he] at h2; exact Or.inr (Or.inl ⟨h1, h2⟩)
                    · rw [← hq_eq] at h3
                      rw [assignSet_ne _ (domSetEdgeVar_ne_witVar a b hab_lt idx x).symm] at h3
                      exact Or.inr (Or.inr ⟨idx, hm, h3⟩)
                  exact hbeat_cov x y hxy0
                · intro idx v hvD hvf; dsimp only at hvf ⊢
                  rw [hcov_eq]
                  rw [← hq_eq, assignSet_ne _ (domSetEdgeVar_ne_witVar a b hab_lt idx v).symm] at hvf
                  exact hfalse_cov idx v hvD hvf
            | false =>
                -- Neither direction forced: branch `*` (+1 star, -1 potential)!
                have hnfba : ¬ ForcedBeat s.assign b a := fun h => by
                  have ht := (forcedBeatBool_eq_true_iff _ _ _).mpr h; rw [hfb_ba] at ht; cases ht
                have hec0 : EdgeConsistent (assignSet s.assign q false) :=
                  hq_eq ▸ edgeConsistent_assignSet_edge hec hab_lt hnone_e false hnfab
                have hec1 : EdgeConsistent (assignSet s.assign q true) :=
                  hq_eq ▸ edgeConsistent_assignSet_edge hec hab_lt hnone_e true hnfba
                have hcov0 := coveredVerts_assignSet_of_all_ne s.assign hall_ne false
                have hcov1 := coveredVerts_assignSet_of_all_ne s.assign hall_ne true
                right; right
                refine ⟨⟨assignSet s.assign q false, q :: s.stars⟩,
                        ⟨assignSet s.assign q true, q :: s.stars⟩,
                        ⟨?_, hec0, ?_, ?_⟩, ⟨?_, hec1, ?_, ?_⟩, rfl, rfl,
                        by simp; omega, by simp; omega⟩
                · intro q' hq'; dsimp only at hq' ⊢
                  rcases List.mem_cons.mp hq' with rfl | hrest
                  · simp [assignSet_self]
                  · rw [assignSet_ne _ (hall_ne q' hrest)]; exact hstars_ne q' hrest
                · intro x y hxy; dsimp only at hxy ⊢
                  simp only [coveredVerts, List.flatMap_cons, List.mem_append]
                  rw [show s.stars.flatMap (coveredByStar (assignSet s.assign q false)) =
                      coveredVerts s.assign s.stars from hcov0]
                  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨idx, hm, h3⟩
                  · by_cases he : domSetEdgeVar (k := k) x y h1 = q
                    · rw [he, assignSet_self] at h2; cases h2
                    · rw [assignSet_ne _ he] at h2; exact Or.inr (hbeat_cov x y (Or.inl ⟨h1, h2⟩))
                  · by_cases he : domSetEdgeVar (k := k) y x h1 = q
                    · rw [← hq_eq] at he; obtain ⟨rfl, rfl⟩ := domSetEdgeVar_inj he
                      left; simp [coveredByStar, hdec, assignSet_self]
                    · rw [assignSet_ne _ he] at h2
                      exact Or.inr (hbeat_cov x y (Or.inr (Or.inl ⟨h1, h2⟩)))
                  · rw [← hq_eq] at h3
                    rw [assignSet_ne _ (domSetEdgeVar_ne_witVar a b hab_lt idx x).symm] at h3
                    exact Or.inr (hbeat_cov x y (Or.inr (Or.inr ⟨idx, hm, h3⟩)))
                · intro idx v hvD hvf; dsimp only at hvf ⊢
                  simp only [coveredVerts, List.flatMap_cons, List.mem_append]
                  rw [show s.stars.flatMap (coveredByStar (assignSet s.assign q false)) =
                      coveredVerts s.assign s.stars from hcov0]
                  rw [← hq_eq, assignSet_ne _ (domSetEdgeVar_ne_witVar a b hab_lt idx v).symm] at hvf
                  exact Or.inr (hfalse_cov idx v hvD hvf)
                · intro q' hq'; dsimp only at hq' ⊢
                  rcases List.mem_cons.mp hq' with rfl | hrest
                  · simp [assignSet_self]
                  · rw [assignSet_ne _ (hall_ne q' hrest)]; exact hstars_ne q' hrest
                · intro x y hxy; dsimp only at hxy ⊢
                  simp only [coveredVerts, List.flatMap_cons, List.mem_append]
                  rw [show s.stars.flatMap (coveredByStar (assignSet s.assign q true)) =
                      coveredVerts s.assign s.stars from hcov1]
                  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨idx, hm, h3⟩
                  · by_cases he : domSetEdgeVar (k := k) x y h1 = q
                    · rw [← hq_eq] at he; obtain ⟨rfl, rfl⟩ := domSetEdgeVar_inj he
                      left; simp [coveredByStar, hdec, assignSet_self]
                    · rw [assignSet_ne _ he] at h2; exact Or.inr (hbeat_cov x y (Or.inl ⟨h1, h2⟩))
                  · by_cases he : domSetEdgeVar (k := k) y x h1 = q
                    · rw [he, assignSet_self] at h2; cases h2
                    · rw [assignSet_ne _ he] at h2
                      exact Or.inr (hbeat_cov x y (Or.inr (Or.inl ⟨h1, h2⟩)))
                  · rw [← hq_eq] at h3
                    rw [assignSet_ne _ (domSetEdgeVar_ne_witVar a b hab_lt idx x).symm] at h3
                    exact Or.inr (hbeat_cov x y (Or.inr (Or.inr ⟨idx, hm, h3⟩)))
                · intro idx v hvD hvf; dsimp only at hvf ⊢
                  simp only [coveredVerts, List.flatMap_cons, List.mem_append]
                  rw [show s.stars.flatMap (coveredByStar (assignSet s.assign q true)) =
                      coveredVerts s.assign s.stars from hcov1]
                  rw [← hq_eq, assignSet_ne _ (domSetEdgeVar_ne_witVar a b hab_lt idx v).symm] at hvf
                  exact Or.inr (hfalse_cov idx v hvD hvf)
    | inr iv =>
        let idx := iv.1
        let v := iv.2
        have hq_eq : domSetWitVar idx v = q := decodeDomSetVar_eq_inr hdec
        have hnone_w : s.assign (domSetWitVar idx v) = none := hq_eq.symm ▸ hq_none
        obtain ⟨hec0, hforced0⟩ := edgeConsistent_assignSet_wit_false hec idx v hnone_w
        have hcov0 := coveredVerts_assignSet_of_all_ne s.assign hall_ne false
        by_cases hvD : v ∈ kSubsetOf N k idx
        · -- `v ∈ D_idx`: force `false` at 0 cost!
          left
          refine ⟨⟨assignSet s.assign q false, s.stars⟩,
            ⟨?_, hq_eq ▸ hec0, ?_, ?_⟩, rfl, Nat.le_refl _⟩
          · intro q' hq'; dsimp only at hq' ⊢
            rw [assignSet_ne _ (hall_ne q' hq')]; exact hstars_ne q' hq'
          · intro x y hxy; dsimp only at hxy ⊢
            rw [hcov0]; exact hbeat_cov x y ((hforced0 x y).mp (hq_eq.symm ▸ hxy))
          · intro idx' w hwD hwf; dsimp only at hwf ⊢
            rw [hcov0]
            by_cases he : domSetWitVar idx' w = q
            · rw [← hq_eq] at he; obtain ⟨rfl, rfl⟩ := domSetWitVar_inj he
              exact absurd hvD hwD
            · rw [assignSet_ne _ he] at hwf; exact hfalse_cov idx' w hwD hwf
        · cases hdom_u : (kSubsetOf N k idx).any (fun u => forcedBeatBool s.assign u v) with
          | true =>
              -- Some `u ∈ D_idx` already beats `v`, so `v ∈ coveredVerts`: force `false` at 0 cost!
              obtain ⟨u, huD, huv_b⟩ := List.any_eq_true.mp hdom_u
              have hv_cov : v ∈ coveredVerts s.assign s.stars :=
                hbeat_cov u v ((forcedBeatBool_eq_true_iff _ _ _).mp huv_b)
              left
              refine ⟨⟨assignSet s.assign q false, s.stars⟩,
                ⟨?_, hq_eq ▸ hec0, ?_, ?_⟩, rfl, Nat.le_refl _⟩
              · intro q' hq'; dsimp only at hq' ⊢
                rw [assignSet_ne _ (hall_ne q' hq')]; exact hstars_ne q' hq'
              · intro x y hxy; dsimp only at hxy ⊢
                rw [hcov0]; exact hbeat_cov x y ((hforced0 x y).mp (hq_eq.symm ▸ hxy))
              · intro idx' w hwD hwf; dsimp only at hwf ⊢
                rw [hcov0]
                by_cases he : domSetWitVar idx' w = q
                · rw [← hq_eq] at he; obtain ⟨rfl, rfl⟩ := domSetWitVar_inj he
                  exact hv_cov
                · rw [assignSet_ne _ he] at hwf; exact hfalse_cov idx' w hwD hwf
          | false =>
              -- Neither in `D_idx` nor beaten by `D_idx`: branch `*` (+1 star, -1 potential)!
              have hguard : ∀ u ∈ kSubsetOf N k idx, ¬ ForcedBeat s.assign u v := by
                intro u huD hfb
                have ht := (forcedBeatBool_eq_true_iff _ _ _).mpr hfb
                exact absurd ht (List.any_eq_false.mp hdom_u u huD)
              obtain ⟨hec1, hforced1⟩ :=
                edgeConsistent_assignSet_wit_true hec idx v hnone_w hvD hguard
              have hcov1 := coveredVerts_assignSet_of_all_ne s.assign hall_ne true
              right; right
              refine ⟨⟨assignSet s.assign q false, q :: s.stars⟩,
                      ⟨assignSet s.assign q true, q :: s.stars⟩,
                      ⟨?_, hq_eq ▸ hec0, ?_, ?_⟩, ⟨?_, hq_eq ▸ hec1, ?_, ?_⟩, rfl, rfl,
                      by simp; omega, by simp; omega⟩
              · intro q' hq'; dsimp only at hq' ⊢
                rcases List.mem_cons.mp hq' with rfl | hrest
                · simp [assignSet_self]
                · rw [assignSet_ne _ (hall_ne q' hrest)]; exact hstars_ne q' hrest
              · intro x y hxy; dsimp only at hxy ⊢
                simp only [coveredVerts, List.flatMap_cons, List.mem_append]
                rw [show s.stars.flatMap (coveredByStar (assignSet s.assign q false)) =
                    coveredVerts s.assign s.stars from hcov0]
                exact Or.inr (hbeat_cov x y ((hforced0 x y).mp (hq_eq.symm ▸ hxy)))
              · intro idx' w hwD hwf; dsimp only at hwf ⊢
                simp only [coveredVerts, List.flatMap_cons, List.mem_append]
                rw [show s.stars.flatMap (coveredByStar (assignSet s.assign q false)) =
                    coveredVerts s.assign s.stars from hcov0]
                by_cases he : domSetWitVar idx' w = q
                · rw [← hq_eq] at he; obtain ⟨rfl, rfl⟩ := domSetWitVar_inj he
                  left; simp [coveredByStar, hdec, assignSet_self, v]
                · rw [assignSet_ne _ he] at hwf; exact Or.inr (hfalse_cov idx' w hwD hwf)
              · intro q' hq'; dsimp only at hq' ⊢
                rcases List.mem_cons.mp hq' with rfl | hrest
                · simp [assignSet_self]
                · rw [assignSet_ne _ (hall_ne q' hrest)]; exact hstars_ne q' hrest
              · intro x y hxy; dsimp only at hxy ⊢
                simp only [coveredVerts, List.flatMap_cons, List.mem_append]
                rw [show s.stars.flatMap (coveredByStar (assignSet s.assign q true)) =
                    coveredVerts s.assign s.stars from hcov1]
                rcases (hforced1 x y).mp (hq_eq.symm ▸ hxy) with h0 | ⟨rfl, hyD⟩
                · exact Or.inr (hbeat_cov x y h0)
                · left; simp [coveredByStar, hdec, assignSet_self]; exact hyD
              · intro idx' w hwD hwf; dsimp only at hwf ⊢
                simp only [coveredVerts, List.flatMap_cons, List.mem_append]
                rw [show s.stars.flatMap (coveredByStar (assignSet s.assign q true)) =
                    coveredVerts s.assign s.stars from hcov1]
                by_cases he : domSetWitVar idx' w = q
                · rw [he, assignSet_self] at hwf; cases hwf
                · rw [assignSet_ne _ he] at hwf; exact Or.inr (hfalse_cov idx' w hwD hwf)

/-- **Unconditional Exponential `TreeRes` Lower Bound on `domSetCNF N k` (`domSetCNF_treeRes_exp_lb`):**
every Tree-Like Resolution refutation `t` of `domSetCNF N k` has at least `2 ^ ((N - k) / max k 1)`
leaves and nodes. -/
theorem domSetCNF_treeRes_exp_lb (N k : Nat) (t : TreeResProof (domSetCNF N k)) :
    2 ^ ((N - k) / max k 1) ≤ t.tree.leaves ∧ 2 ^ ((N - k) / max k 1) ≤ t.tree.size := by
  obtain ⟨d, hd_leaves, hd_size⟩ := (treeRes_dpll_equivalence (domSetCNF N k)).1 t
  let s0 : DomSetDelayerState N k := ⟨emptyAssign (domSetNumVars N k), []⟩
  have hs0 : (domSetDelayerStrategy N k).Inv s0 := by
    refine ⟨(fun _ h => nomatch h), edgeConsistent_emptyAssign N k, ?_,
            (fun _ _ _ h => by cases h)⟩
    intro _ _ hf
    rcases hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hlb := prover_delayer_dpll_lower_bound (domSetDelayerStrategy N k) d.tree s0 hs0 d.valid
  have hpot : (domSetDelayerStrategy N k).pot s0 = (N - k) / max k 1 := by
    simp [domSetDelayerStrategy, s0]
  rw [hpot] at hlb
  exact ⟨Nat.le_trans hlb hd_leaves, Nat.le_trans hlb hd_size⟩

/-- **Unconditional Doubly-Exponential-in-`n` `TreeRes` Lower Bound on `domSetCNF (2 ^ n) n`
(`domSetCNF_exp_treeRes_lb`):**
for every `n ≥ 1`, `domSetCNF (2 ^ n) n` is unsatisfiable and every Tree-Like Resolution refutation
`t` has size at least `2 ^ ((2 ^ n - n) / n)`. -/
theorem domSetCNF_exp_treeRes_lb {n : Nat} (hn : 1 ≤ n) :
    (domSetCNF (2 ^ n) n).Unsatisfiable ∧
    ∀ t : TreeResProof (domSetCNF (2 ^ n) n), 2 ^ ((2 ^ n - n) / n) ≤ t.tree.size := by
  refine ⟨domSetCNF_unsat hn, fun t => ?_⟩
  have hmax : max n 1 = n := Nat.max_eq_left hn
  simpa [hmax] using (domSetCNF_treeRes_exp_lb (2 ^ n) n t).2

/-! ### Part 3B: Unconditional Linear `DAGRes` Narrow-Width Lower Bound on `domSetCNF N k` -/

/-- Explicit Atserias–Dalmau `m`-consistency family for `domSetCNF N k` whenever `m < N`. -/
def domSetConsistencyFamily (N k m : Nat) (hm : m < N) :
    KConsistencyFamily (domSetCNF N k) m where
  mem ρ := assignCard ρ ≤ m ∧ EdgeConsistent ρ
  witness := emptyAssign (domSetNumVars N k)
  witness_mem := ⟨by rw [assignCard_emptyAssign]; exact Nat.zero_le m, edgeConsistent_emptyAssign N k⟩
  card_le h := h.1
  locally_consistent {ρ} hρ := by
    obtain ⟨hcard, hec⟩ := hρ
    have hblocks := edgeConsistent_blocks_excl_and_nondom hec
    exact (locallyConsistent_iff (domSetCNF N k) ρ).mpr fun c hc => by
      rcases (mem_domSetCNF_iff c).mp hc with
        ⟨idx, rfl⟩ | ⟨idx, u, hu, rfl⟩ | ⟨idx, v, u, hne, hu, rfl⟩
      · cases hf : Clause.falsifiedBy ρ (domSetExistClause N k idx) with
        | false => rfl
        | true =>
            exfalso
            have hall_f := (Clause.falsifiedBy_iff ρ _).mp hf
            let domList := (List.finRange N).map (domSetWitVar idx)
            have hnd : domList.Nodup :=
              (List.nodup_finRange N).map fun v₁ v₂ heq => (domSetWitVar_inj heq).2
            have hsub : ∀ q ∈ domList, q ∈ assignDom ρ := by
              intro q hq
              obtain ⟨v, _, rfl⟩ := List.mem_map.mp hq
              have hlit_mem : ⟨domSetWitVar idx v, true⟩ ∈ domSetExistClause N k idx :=
                List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
              have hvf : ρ (domSetWitVar idx v) = some false := hall_f _ hlit_mem
              exact (mem_assignDom_iff ρ _).mpr (by simp [hvf])
            have hle := nodup_length_le_of_subset domList (assignDom ρ) hnd hsub
            simp only [domList, List.length_map, List.length_finRange] at hle
            unfold assignCard at hcard
            omega
      · exact hblocks.1 idx u hu
      · exact hblocks.2 idx v u hne hu
  downward_closed hρ hsub :=
    ⟨Nat.le_trans (assignCard_mono_of_subAssign hsub) hρ.1, edgeConsistent_of_subAssign hsub hρ.2⟩
  forth {ρ} q hρ hcard_lt := by
    cases hq : ρ q with
    | some b0 =>
        exact ⟨b0, by rw [assignSet_eq_self_of_some hq]; exact hρ⟩
    | none =>
        have hcard_next : ∀ b : Bool, assignCard (assignSet ρ q b) ≤ m := fun b =>
          Nat.le_trans (assignCard_assignSet_le ρ q b) hcard_lt
        cases hdec : decodeDomSetVar q with
        | inl p =>
            have hq_eq : domSetEdgeVar (k := k) p.1.1 p.1.2 p.2 = q := decodeDomSetVar_eq_inl hdec
            have hne : p.1.1 ≠ p.1.2 := fun h => by
              have := p.2; rw [h] at this; exact Nat.lt_irrefl _ this
            have hnone_e : ρ (domSetEdgeVar p.1.1 p.1.2 p.2) = none := hq_eq.symm ▸ hq
            cases hfb : forcedBeatBool ρ p.1.2 p.1.1 with
            | false =>
                have hnf : ¬ ForcedBeat ρ p.1.2 p.1.1 := fun h => by
                  have ht := (forcedBeatBool_eq_true_iff _ _ _).mpr h; rw [hfb] at ht; cases ht
                exact ⟨true, hcard_next true,
                  hq_eq ▸ edgeConsistent_assignSet_edge hρ.2 p.2 hnone_e true hnf⟩
            | true =>
                have hf : ForcedBeat ρ p.1.2 p.1.1 := (forcedBeatBool_eq_true_iff _ _ _).mp hfb
                have hnf : ¬ ForcedBeat ρ p.1.1 p.1.2 := fun h => hρ.2.2 p.1.1 p.1.2 hne ⟨h, hf⟩
                exact ⟨false, hcard_next false,
                  hq_eq ▸ edgeConsistent_assignSet_edge hρ.2 p.2 hnone_e false hnf⟩
        | inr iv =>
            have hq_eq : domSetWitVar iv.1 iv.2 = q := decodeDomSetVar_eq_inr hdec
            have hnone_w : ρ (domSetWitVar iv.1 iv.2) = none := hq_eq.symm ▸ hq
            exact ⟨false, hcard_next false,
              hq_eq ▸ (edgeConsistent_assignSet_wit_false hρ.2 iv.1 iv.2 hnone_w).1⟩

/-- **Unconditional Linear `DAGRes` Narrow-Width Lower Bound on `domSetCNF N k`
(`domSetCNF_dagRes_narrowWidth_lb`):**
for every `N, k, w : Nat` with `w + 1 < N`, `domSetCNF N k` admits NO narrow width-`≤ w`
`DAGRes` refutation (in particular, every `DAGResProof (domSetCNF N k)` has `w < narrowWidth π`
and `w < π.width`). -/
theorem domSetCNF_dagRes_narrowWidth_lb {N k w : Nat} (hw : w + 1 < N) :
    ¬ HasNarrowWidthRefutation (domSetCNF N k) w ∧
    ∀ π : DAGResProof (domSetCNF N k), w < narrowWidth π ∧ w < π.width := by
  have hno : ¬ HasNarrowWidthRefutation (domSetCNF N k) w :=
    kConsistencyFamily_blocks_narrow_refutation (domSetConsistencyFamily N k (w + 1) hw)
  refine ⟨hno, fun π => ?_⟩
  have h1 : w < narrowWidth π := by
    by_contra hle
    exact hno ⟨⟨π, by omega⟩⟩
  exact ⟨h1, Nat.lt_of_lt_of_le h1 (narrowWidth_le_width π)⟩

/-- **Unconditional Exponential-in-`n` `DAGRes` Width Lower Bound on `domSetCNF (2 ^ n) n`
(`domSetCNF_exp_dagRes_width_lb`):**
for every `n ≥ 1`, `domSetCNF (2 ^ n) n` is unsatisfiable and every `DAGResProof` of
`domSetCNF (2 ^ n) n` has narrow derived width and total width at least `2 ^ n - 1`. -/
theorem domSetCNF_exp_dagRes_width_lb {n : Nat} (hn : 1 ≤ n) :
    (domSetCNF (2 ^ n) n).Unsatisfiable ∧
    ∀ π : DAGResProof (domSetCNF (2 ^ n) n), 2 ^ n - 1 ≤ narrowWidth π ∧ 2 ^ n - 1 ≤ π.width := by
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  refine ⟨domSetCNF_unsat hn, fun π => ?_⟩
  obtain ⟨h1, h2'⟩ := (domSetCNF_dagRes_narrowWidth_lb (N := 2 ^ n) (k := n) (w := 2 ^ n - 2)
    (by omega)).2 π
  exact ⟨by omega, by omega⟩

/-! ### Part 3C: Bundled Ramsey Weak-System Lower Bounds -/

/-- **Ramsey Weak-System Lower-Bound Bundle (`ramsey_weak_systems_lb_bundle`):**
unites Pudlák's doubly-exponential-in-`K` lower bounds on `diagRamseyCNF K (diagRamseyNumber K)`
for `TreeRes` (via `dagRes_p_simulates_treeRes'`), general `DAGRes`, and constant-depth `AC⁰`-Frege,
together with their super-polynomial-in-`|CNF|` formulations. -/
theorem ramsey_weak_systems_lb_bundle :
    (let E := 5 ^ 6
     ∀ K : Nat, 8 * E ≤ K →
       (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
       (∀ π : DAGResProof (diagRamseyCNF K (diagRamseyNumber K)),
         2 ^ (2 ^ (K / (2 * E))) ≤ 2 ^ (13 * K ^ 2) * π.size) ∧
       (∀ t : TreeResProof (diagRamseyCNF K (diagRamseyNumber K)),
         2 ^ (2 ^ (K / (2 * E))) ≤ 2 ^ (13 * K ^ 2) * t.tree.size)) ∧
    (∀ d : Nat,
      let d' := max (d + 3) 4
      let E := 5 ^ (d' + 2)
      ∀ K : Nat, 8 * E ≤ K →
        (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
        ∀ π : AC0FregeRefutation (diagRamseyCNF K (diagRamseyNumber K)) d,
          2 ^ (2 ^ (K / (2 * E))) ≤ 2 ^ (10 * K ^ 2) * π.symbolSize) ∧
    (∀ C D : Nat, ∃ K : Nat, 4 ≤ K ∧
      (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
      ∀ π : DAGResProof (diagRamseyCNF K (diagRamseyNumber K)),
        C * ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D < π.size) ∧
    (∀ d C D : Nat, ∃ K : Nat, 4 ≤ K ∧
      (diagRamseyCNF K (diagRamseyNumber K)).Unsatisfiable ∧
      ∀ π : AC0FregeRefutation (diagRamseyCNF K (diagRamseyNumber K)) d,
        C * ((diagRamseyCNF K (diagRamseyNumber K)).length + 2) ^ D < π.symbolSize) := by
  refine ⟨?_, ac0Frege_diagRamsey_exp_lb, dagRes_diagRamsey_superpoly_in_cnfSize,
    ac0Frege_diagRamsey_superpoly_in_cnfSize⟩
  intro E K hK
  obtain ⟨hunsat, hdag⟩ := dagRes_diagRamsey_pudlak_lb K hK
  refine ⟨hunsat, hdag, fun t => ?_⟩
  let π := treeResToDAGRes t
  have hle : π.size ≤ t.tree.size := Nat.le_of_eq (treeResToDAGSteps_length t.tree)
  exact Nat.le_trans (hdag π) (Nat.mul_le_mul_left _ hle)

end PNP.KrajicekImplicitRamseyHardness
