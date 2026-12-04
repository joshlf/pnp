/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Zwick91Mod3AndThresholdCaseCore

/-!
# Zwick (1991) `4n - O(1)` Unate-Basis Circuit Lower Bound — Main Theorem & Tightness

This module packages the headline unconditional `4n - 9` circuit lower bound over the unate dyadic
basis `U_2 = B_2 \ {⊕, ≡}` for `MOD_3^r` and general admissible symmetric Boolean functions
(Uri Zwick, *SIAM J. Comput.* 20(3):545–564, 1991, `doi:10.1137/0220032`), together with
constructive upper bounds establishing non-vacuity, base-case sharpness, and strict separations:

1. **Headline `4n - 9` Lower Bounds:**
   - `zwick91_four_n_lower_bound`: every `U2Circuit n` computing `mod3Fn r` (`r < 3`) has
     size `≥ 4 * n - 9`.
   - `zwick91_beats_blum_3n`: for all `n ≥ 10` and `r < 3`, `3 * n < C.size`, breaking the
     classical `3n` barrier.
   - `zwick91_general_symmetric_four_n_lower_bound`: every `U2Circuit n` computing `symFn s`
     for any spectrum `s` satisfying `ZwickSpectrum n s` (avoiding `000`, `111`, `0101`, `1010`
     on `{0, …, n}`) has size `≥ 4 * n - 9`.
   - `zwick91_bit1Sum_four_n_lower_bound`: concrete non-`MOD_3` witness `bit1SumFn`
     (`(bitSum z / 2) % 2 = 0`, spectrum `11001100…`) also requires `≥ 4 * n - 9` `U_2` gates.
2. **Exact Sharpness of the `n = 3` Base Case (`MAJ_3`):**
   - `maj3U2Circuit`: explicit 4-gate `U_2` circuit computing `MAJ_3` (`symFn (fun k => decide (2 ≤ k))`),
     with `size = 4`, `hasOneVar = 1`, and `zwickPotential = 3 = 4 * 3 - 9`.
3. **Exact `PARITY_n` Complexity Over `U_2` (`3n - 3`) and `B_2` (`n - 1`):**
   - `parityU2Circuit n`: explicit `U_2` circuit of size `3 * n - 3` computing `parity`, matching
     `u2_parity_warmup_three_n_bound` (`≥ 3n - 3`) tightly (`u2_parity_exact_complexity`).
   - `zwick91_mod3_strictly_harder_than_parity_over_u2`: for every `n ≥ 7` and `r < 3`, every
     `U_2` circuit computing `mod3Fn r` is strictly larger than `parityU2Circuit n`
     (`3n - 3 < 4n - 9 ≤ C.size`).
   - `parityB2Circuit n`: explicit `B_2` circuit of size `n - 1` computing `parity`, contrasting
     the full dyadic basis `B_2` (`n - 1`) against the unate basis `U_2` (`3n - 3`).
4. **Constructive Linear-Size `MOD_3^r` Upper Bounds (`U_2` `≤ 6n`, `B_2` `≤ 4n`):**
   - `mod3U2Circuit n r`: explicit 6-gate-per-bit ripple mod-3 counter over `U_2` proving
     `4 * n - 9 ≤ C_{U_2}(MOD_3^r) ≤ 6 * n` (non-vacuity and linear tightness).
   - `mod3B2Circuit n r`: explicit 4-gate-per-bit ripple mod-3 counter over `B_2` of size `≤ 4 * n`,
     paired with Schnorr's `2 * n - 3` `B_2` lower bound from `NearMaxCircuitAndLinearBounds`.
-/

namespace PNP.Zwick91

open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: Headline `4n - 9` Unate-Basis Lower Bounds -/

/-- **Zwick (1991) Headline `4n - 9` Lower Bound for `MOD_3^r`:**
Every well-formed `U_2` Boolean circuit on `n` variables computing `mod3Fn r` (`r < 3`) has
at least `4 * n - 9` gates. -/
theorem zwick91_four_n_lower_bound (n r : Nat) (hr : r < 3)
    (C : U2Circuit n) (hcomp : C.Computes (mod3Fn r)) :
    4 * n - 9 ≤ C.size :=
  zwick91_mod3_four_n_lower_bound n r hr C hcomp

/-- **Breaking the `3n` Barrier Over `U_2`:**
For every `n ≥ 10` and `r < 3`, every `U_2` circuit computing `mod3Fn r` has strictly more
than `3 * n` gates. -/
theorem zwick91_beats_blum_3n (n r : Nat) (hn : 10 ≤ n) (hr : r < 3)
    (C : U2Circuit n) (hcomp : C.Computes (mod3Fn r)) :
    3 * n < C.size := by
  have h := zwick91_four_n_lower_bound n r hr C hcomp
  omega

/-- **General Symmetric-Function `4n - 9` Lower Bound:**
Every `U_2` circuit on `n` variables computing `symFn s` for a spectrum `s` satisfying
`ZwickSpectrum n s` (avoiding `000`, `111`, `0101`, `1010` on `{0, …, n}`) has size
at least `4 * n - 9`.

Note on threshold functions: `Th_k^n` has constant runs of `0`s (length `k`) and `1`s
(length `n - k + 1`), so `ZwickSpectrum n` holds for `Th_k^n` only when `k ≤ 2` and
`n - k + 1 ≤ 2` (i.e., `n ≤ 3`, such as `MAJ_3` below). For larger `n`, Zwick's lower bound
applies to symmetric functions whose value spectrum avoids constant runs of length 3 and
alternating runs of length 4, such as `MOD_3^r` and `bit1SumFn`. -/
theorem zwick91_general_symmetric_four_n_lower_bound (n : Nat) (s : Nat → Bool)
    (hz : ZwickSpectrum n s) (C : U2Circuit n) (hcomp : C.Computes (symFn s)) :
    4 * n - 9 ≤ C.size :=
  zwick91_symFn_four_n_lower_bound n s hz C hcomp

/-- Second bit of the Hamming weight: `bit1SumFn z = true` iff `(bitSum z / 2) % 2 = 0`
(spectrum `1, 1, 0, 0, 1, 1, 0, 0, …`). -/
def bit1SumFn (z : Word) : Bool :=
  decide ((bitSum z / 2) % 2 = 0)

/-- **Concrete Non-`MOD_3` Symmetric Witness (`≥ 4n - 9` over `U_2`):**
Every `U_2` circuit computing `bit1SumFn` on `n` variables has at least `4 * n - 9` gates. -/
theorem zwick91_bit1Sum_four_n_lower_bound (n : Nat)
    (C : U2Circuit n) (hcomp : C.Computes bit1SumFn) :
    4 * n - 9 ≤ C.size :=
  zwick91_symFn_four_n_lower_bound n (fun k => decide ((k / 2) % 2 = 0))
    (bit1Sum_zwickSpectrum n) C hcomp

/-! ## Section 2: Exact Sharpness of the `n = 3` Base Case (`MAJ_3`) -/

/-- Majority-of-3 symmetric Boolean function (`bitSum z ≥ 2`). -/
def maj3Fn (z : Word) : Bool :=
  symFn (fun k => decide (2 ≤ k)) z

/-- `MAJ_3` satisfies `ZwickSpectrum 3` (spectrum `0, 0, 1, 1`). -/
theorem maj3_zwickSpectrum : ZwickSpectrum 3 (fun k => decide (2 ≤ k)) := by
  refine ⟨?_, ?_⟩
  · intro k hk
    match k, hk with
    | 0, _ => decide
    | 1, _ => decide
    | k + 2, hk => omega
  · intro k hk
    match k, hk with
    | 0, _ => decide
    | k + 1, hk => omega

/-- Explicit 4-gate `U_2` circuit computing `MAJ_3` as `(x₀ ∧ x₁) ∨ ((x₀ ∨ x₁) ∧ x₂)`. -/
def maj3U2Circuit : U2Circuit 3 where
  circuit :=
    { varCount := 3
      gates :=
        [ ⟨B2Op.andOp, 0, 1⟩,
          ⟨B2Op.orOp, 0, 1⟩,
          ⟨B2Op.andOp, 4, 2⟩,
          ⟨B2Op.orOp, 3, 5⟩ ]
      out := .wire 6 false }
  varCount_eq := rfl
  wellFormed := by
    apply B2Circuit.wellFormed_of_forall (by decide)
    intro i hi
    match i, hi with
    | 0, _ => simp
    | 1, _ => simp
    | 2, _ => simp
    | 3, _ => simp
    | i + 4, hi => simp at hi
  isU2 := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> decide

/-- `maj3U2Circuit` computes `maj3Fn` with `size = 4` and `zwickPotential = 3 = 4 * 3 - 9`,
showing the `n = 3` base bound is exact. -/
theorem maj3U2Circuit_spec :
    maj3U2Circuit.size = 4 ∧
    zwickPotential maj3U2Circuit.circuit = 3 ∧
    maj3U2Circuit.Computes maj3Fn := by
  refine ⟨rfl, ?_, ?_⟩
  · decide
  · intro z hz
    rcases z with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hz
    cases a <;> cases b <;> cases c <;> decide

/-! ## Section 3: Shared Evaluation Helpers for Constructive Circuits -/

/-- Evaluating a circuit prefix extended by a single gate appends that gate's output. -/
theorem evalB2Gates_append_singleton (gs : List B2Gate) (g : B2Gate) (init : List Bool) :
    evalB2Gates (gs ++ [g]) init =
      let p := evalB2Gates gs init
      p ++ [g.op.eval (OracleCircuit.lookup p g.lhs) (OracleCircuit.lookup p g.rhs)] := by
  rw [evalB2Gates_append]
  rfl

/-- `B2Op.andOp` lies in `U_2`. -/
theorem andOp_isU2 : B2Op.andOp.isU2 = true := by decide

/-- `B2Op.orOp` lies in `U_2`. -/
theorem orOp_isU2 : B2Op.orOp.isU2 = true := by decide

/-- `B2Op.constOp c` lies in `U_2`. -/
theorem constOp_isU2 (c : Bool) : (B2Op.constOp c).isU2 = true := by cases c <;> decide

/-- `andNotRightOp` lies in `U_2`. -/
theorem andNotRightOp_isU2 : andNotRightOp.isU2 = true := by decide

/-- `andNotLeftOp` lies in `U_2`. -/
theorem andNotLeftOp_isU2 : andNotLeftOp.isU2 = true := by decide

/-- `norOp` lies in `U_2`. -/
theorem norOp_isU2 : norOp.isU2 = true := by decide

/-- Evaluating `B2Op.andOp` is `a && b`. -/
theorem eval_andOp (a b : Bool) : B2Op.andOp.eval a b = (a && b) := by
  cases a <;> cases b <;> rfl

/-- Evaluating `B2Op.orOp` is `a || b`. -/
theorem eval_orOp (a b : Bool) : B2Op.orOp.eval a b = (a || b) := by
  cases a <;> cases b <;> rfl

/-- Evaluating `B2Op.xorOp` is `xor a b`. -/
theorem eval_xorOp (a b : Bool) : B2Op.xorOp.eval a b = xor a b := by
  cases a <;> cases b <;> rfl

/-- Evaluating `B2Op.constOp c` is `c`. -/
theorem eval_constOp (c a b : Bool) : (B2Op.constOp c).eval a b = c := by
  cases c <;> cases a <;> cases b <;> rfl

/-- Prefix parity over the first `k` bits of `z`: `parity (z.take k)`. -/
theorem parity_take_succ {z : Word} {k : Nat} (hk : k < z.length) :
    parity (z.take (k + 1)) = xor (parity (z.take k)) (OracleCircuit.lookup z k) := by
  rw [List.take_succ_eq_append_getElem hk]
  have hlu : OracleCircuit.lookup z k = z[k]'hk := by
    dsimp only [OracleCircuit.lookup]; simp [hk]
  rw [hlu]
  induction (z.take k) with
  | nil => simp [parity]
  | cons a rest ih =>
      simp only [List.cons_append, parity, ih, Bool.xor_assoc]

/-- Prefix Hamming weight over the first `k` bits of `z`: `bitSum (z.take k)`. -/
theorem bitSum_take_succ {z : Word} {k : Nat} (hk : k < z.length) :
    bitSum (z.take (k + 1)) =
      bitSum (z.take k) + (if OracleCircuit.lookup z k then 1 else 0) := by
  rw [List.take_succ_eq_append_getElem hk]
  have hlu : OracleCircuit.lookup z k = z[k]'hk := by
    dsimp only [OracleCircuit.lookup]; simp [hk]
  rw [hlu]
  induction (z.take k) with
  | nil => simp [bitSum]
  | cons a rest ih =>
      simp only [List.cons_append, bitSum, ih]
      omega

/-! ## Section 4: Exact `3n - 3` `U_2` Circuit and `n - 1` `B_2` Circuit for `PARITY_n` -/

/-- Three-gate `U_2` XOR gadget combining wires `acc` and `inp` starting at wire `base`. -/
def xorU2Step (acc inp base : Nat) : List B2Gate :=
  [ ⟨B2Op.orOp, acc, inp⟩,
    ⟨B2Op.andOp, acc, inp⟩,
    ⟨andNotRightOp, base, base + 1⟩ ]

/-- Iteratively build the `3 * k` `U_2` gates computing `x₀ ⊕ x₁ ⊕ … ⊕ x_k` on `n` variables. -/
def parityU2GatesAux (n : Nat) : Nat → List B2Gate
  | 0 => []
  | k + 1 =>
      let prev := parityU2GatesAux n k
      let acc := if k = 0 then 0 else n + 3 * k - 1
      prev ++ xorU2Step acc (k + 1) (n + 3 * k)

/-- Length of `parityU2GatesAux n k` is `3 * k`. -/
theorem parityU2GatesAux_length (n k : Nat) :
    (parityU2GatesAux n k).length = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [parityU2GatesAux, xorU2Step]
      rw [List.length_append, ih]; simp; omega

/-- Every gate in `parityU2GatesAux n k` belongs to `U_2`. -/
theorem parityU2GatesAux_isU2 (n k : Nat) :
    ∀ g ∈ parityU2GatesAux n k, g.op.isU2 = true := by
  induction k with
  | zero => intro g hg; cases hg
  | succ k ih =>
      intro g hg
      dsimp only [parityU2GatesAux, xorU2Step] at hg
      rcases List.mem_append.mp hg with hp | hs
      · exact ih g hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        · exact orOp_isU2
        · exact andOp_isU2
        · exact andNotRightOp_isU2

/-- Every gate in `parityU2GatesAux n k` is topologically well-formed when `k < n`. -/
theorem parityU2GatesAux_wf (n k : Nat) (hkn : k < n) :
    let gs := parityU2GatesAux n k
    ∀ (i : Nat) (hi : i < gs.length),
      (gs[i]'hi).lhs < n + i ∧ (gs[i]'hi).rhs < n + i := by
  induction k with
  | zero => intro gs i hi; simp [gs, parityU2GatesAux] at hi
  | succ k ih =>
      intro gs i hi
      dsimp only [gs, parityU2GatesAux] at hi ⊢
      have hlen : (parityU2GatesAux n k).length = 3 * k := parityU2GatesAux_length n k
      by_cases hilt : i < (parityU2GatesAux n k).length
      · rw [List.getElem_append_left hilt]
        exact ih (by omega) i hilt
      · have hge : (parityU2GatesAux n k).length ≤ i := by omega
        rw [List.getElem_append_right hge]
        have hidx : i - (parityU2GatesAux n k).length < 3 := by
          rw [List.length_append, hlen] at hi; dsimp only [xorU2Step] at hi; simp at hi; omega
        have hsub : i - (parityU2GatesAux n k).length = 0 ∨
            i - (parityU2GatesAux n k).length = 1 ∨
            i - (parityU2GatesAux n k).length = 2 := by omega
        rcases hsub with h0 | h1 | h2
        · simp only [h0, xorU2Step, List.getElem_cons_zero]
          split_ifs <;> omega
        · simp only [h1, xorU2Step, List.getElem_cons_succ, List.getElem_cons_zero]
          split_ifs <;> omega
        · simp only [h2, xorU2Step, List.getElem_cons_succ, List.getElem_cons_zero]
          omega

/-- Correctness invariant for `parityU2GatesAux n k`: after evaluating `parityU2GatesAux n k`,
wire `if k = 0 then 0 else n + 3 * k - 1` holds `parity (z.take (k + 1))`. -/
theorem parityU2GatesAux_eval (n k : Nat) (hkn : k < n) (z : Word) (hz : z.length = n) :
    let vals := evalB2Gates (parityU2GatesAux n k) (padInput n z)
    OracleCircuit.lookup vals (if k = 0 then 0 else n + 3 * k - 1) = parity (z.take (k + 1)) := by
  induction k with
  | zero =>
      dsimp only [parityU2GatesAux, evalB2Gates]
      rw [padInput_eq_self hz]; simp only [↓reduceIte]
      have h1 : z.take 1 = [OracleCircuit.lookup z 0] := by
        have h0 : 0 < z.length := by omega
        rw [List.take_succ_eq_append_getElem h0, List.take_zero, List.nil_append]
        dsimp only [OracleCircuit.lookup]; simp [h0]
      rw [h1]; simp [parity]
  | succ k ih =>
      have hk_lt : k < n := by omega
      have hih := ih hk_lt
      let acc := if k = 0 then 0 else n + 3 * k - 1
      let p := evalB2Gates (parityU2GatesAux n k) (padInput n z)
      have hp_len : p.length = n + 3 * k := by
        dsimp only [p]; rw [evalB2Gates_length, padInput_length, parityU2GatesAux_length]
      have hacc_lt : acc < p.length := by dsimp only [acc]; rw [hp_len]; split_ifs <;> omega
      have hinp_lt : k + 1 < p.length := by rw [hp_len]; omega
      have hlu_inp : OracleCircuit.lookup p (k + 1) = OracleCircuit.lookup z (k + 1) := by
        dsimp only [p]
        rw [evalB2Gates_prefix _ _ (by rw [padInput_length]; omega), padInput_eq_self hz]
      dsimp only [parityU2GatesAux, xorU2Step]
      have hstep : parityU2GatesAux n k ++
          [⟨B2Op.orOp, acc, k + 1⟩, ⟨B2Op.andOp, acc, k + 1⟩,
           ⟨andNotRightOp, n + 3 * k, n + 3 * k + 1⟩] =
          ((parityU2GatesAux n k ++ [⟨B2Op.orOp, acc, k + 1⟩]) ++
            [⟨B2Op.andOp, acc, k + 1⟩]) ++
            [⟨andNotRightOp, n + 3 * k, n + 3 * k + 1⟩] := by simp [List.append_assoc]
      rw [hstep, evalB2Gates_append_singleton, evalB2Gates_append_singleton,
        evalB2Gates_append_singleton]
      have hne0 : ¬ (k + 1 = 0) := by omega
      have hidx : n + 3 * (k + 1) - 1 = (p ++ [B2Op.orOp.eval (OracleCircuit.lookup p acc)
          (OracleCircuit.lookup p (k + 1))] ++ [B2Op.andOp.eval
          (OracleCircuit.lookup (p ++ [B2Op.orOp.eval (OracleCircuit.lookup p acc)
            (OracleCircuit.lookup p (k + 1))]) acc)
          (OracleCircuit.lookup (p ++ [B2Op.orOp.eval (OracleCircuit.lookup p acc)
            (OracleCircuit.lookup p (k + 1))]) (k + 1))]).length := by
        simp only [List.length_append, List.length_singleton, hp_len]; omega
      simp only [hne0, ↓reduceIte]
      change OracleCircuit.lookup (_ ++ [_]) (n + 3 * (k + 1) - 1) = _
      rw [lookup_append_singleton_eq hidx.symm]
      have hl1 : OracleCircuit.lookup (p ++ [B2Op.orOp.eval (OracleCircuit.lookup p acc)
          (OracleCircuit.lookup p (k + 1))]) acc = OracleCircuit.lookup p acc :=
        lookup_append_left_lt hacc_lt
      have hl2 : OracleCircuit.lookup (p ++ [B2Op.orOp.eval (OracleCircuit.lookup p acc)
          (OracleCircuit.lookup p (k + 1))]) (k + 1) = OracleCircuit.lookup p (k + 1) :=
        lookup_append_left_lt hinp_lt
      rw [hl1, hl2]
      have hl_or : OracleCircuit.lookup ((p ++ [B2Op.orOp.eval (OracleCircuit.lookup p acc)
          (OracleCircuit.lookup p (k + 1))]) ++ [B2Op.andOp.eval (OracleCircuit.lookup p acc)
          (OracleCircuit.lookup p (k + 1))]) (n + 3 * k) =
          B2Op.orOp.eval (OracleCircuit.lookup p acc) (OracleCircuit.lookup p (k + 1)) := by
        rw [lookup_append_left_lt (by simp [hp_len]), lookup_append_singleton_eq hp_len]
      have hl_and : OracleCircuit.lookup ((p ++ [B2Op.orOp.eval (OracleCircuit.lookup p acc)
          (OracleCircuit.lookup p (k + 1))]) ++ [B2Op.andOp.eval (OracleCircuit.lookup p acc)
          (OracleCircuit.lookup p (k + 1))]) (n + 3 * k + 1) =
          B2Op.andOp.eval (OracleCircuit.lookup p acc) (OracleCircuit.lookup p (k + 1)) := by
        rw [lookup_append_singleton_eq (by simp [hp_len])]
      rw [hl_or, hl_and, eval_andNotRightOp, eval_orOp, eval_andOp, hih, hlu_inp,
        parity_take_succ (k := k + 1) (by omega)]
      cases parity (z.take (k + 1)) <;> cases OracleCircuit.lookup z (k + 1) <;> rfl

/-- Explicit `U_2` circuit of size `3 * n - 3` computing `PARITY_n`. -/
def parityU2Circuit (n : Nat) : U2Circuit n where
  circuit :=
    match n with
    | 0 => ⟨0, [], .const false⟩
    | m + 1 =>
        ⟨m + 1, parityU2GatesAux (m + 1) m,
         .wire (if m = 0 then 0 else (m + 1) + 3 * m - 1) false⟩
  varCount_eq := by cases n <;> rfl
  wellFormed := by
    cases n with
    | zero =>
        apply B2Circuit.wellFormed_of_forall (by decide)
        intro i hi; cases hi
    | succ m =>
        apply B2Circuit.wellFormed_of_forall
        · dsimp only [B2Out.valid]
          rw [parityU2GatesAux_length]
          exact decide_eq_true (by split_ifs <;> omega)
        · exact parityU2GatesAux_wf (m + 1) m (Nat.lt_succ_self m)
  isU2 := by
    cases n with
    | zero => intro g hg; cases hg
    | succ m => exact parityU2GatesAux_isU2 (m + 1) m

/-- `parityU2Circuit n` has exact size `3 * n - 3`. -/
theorem parityU2Circuit_size (n : Nat) : (parityU2Circuit n).size = 3 * n - 3 := by
  cases n with
  | zero => rfl
  | succ m =>
      dsimp only [U2Circuit.size, B2Circuit.size, parityU2Circuit]
      rw [parityU2GatesAux_length]; omega

/-- `parityU2Circuit n` computes `parity` on every `n`-bit input. -/
theorem parityU2Circuit_computes (n : Nat) : (parityU2Circuit n).Computes parity := by
  cases n with
  | zero =>
      intro z hz
      cases z with
      | nil => rfl
      | cons _ _ => simp at hz
  | succ m =>
      intro z hz
      dsimp only [U2Circuit.eval, B2Circuit.eval, parityU2Circuit, B2Out.eval]
      rw [Bool.xor_false, parityU2GatesAux_eval (m + 1) m (Nat.lt_succ_self m) z hz,
        List.take_of_length_le (Nat.le_of_eq hz)]

/-- **Exact `U_2` Complexity of `PARITY_n` (`3n - 3`):**
`parityU2Circuit n` achieves size `3 * n - 3`, matching `u2_parity_warmup_three_n_bound`
with zero slack. -/
theorem u2_parity_exact_complexity (n : Nat) :
    (parityU2Circuit n).size = 3 * n - 3 ∧
    (parityU2Circuit n).Computes parity ∧
    ∀ (C : U2Circuit n), C.Computes parity → 3 * n - 3 ≤ C.size :=
  ⟨parityU2Circuit_size n, parityU2Circuit_computes n,
   fun C hC => u2_parity_warmup_three_n_bound n C hC⟩

/-- **Strict Separation of `MOD_3^r` and `PARITY_n` Over `U_2`:**
For every `n ≥ 7` and `r < 3`, every `U_2` circuit computing `mod3Fn r` has strictly more
gates than `parityU2Circuit n` (`3n - 3 < 4n - 9 ≤ C.size`). -/
theorem zwick91_mod3_strictly_harder_than_parity_over_u2 (n r : Nat) (hn : 7 ≤ n) (hr : r < 3)
    (C : U2Circuit n) (hcomp : C.Computes (mod3Fn r)) :
    (parityU2Circuit n).size < C.size := by
  have hlo := zwick91_four_n_lower_bound n r hr C hcomp
  have hhi := parityU2Circuit_size n
  omega

/-- Iteratively build `k` `B_2` `XOR` gates computing `x₀ ⊕ … ⊕ x_k` on `n` variables. -/
def parityB2GatesAux (n : Nat) : Nat → List B2Gate
  | 0 => []
  | k + 1 =>
      let prev := parityB2GatesAux n k
      let acc := if k = 0 then 0 else n + k - 1
      prev ++ [⟨B2Op.xorOp, acc, k + 1⟩]

/-- Length of `parityB2GatesAux n k` is `k`. -/
theorem parityB2GatesAux_length (n k : Nat) :
    (parityB2GatesAux n k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [parityB2GatesAux]
      rw [List.length_append, ih, List.length_singleton]

/-- Every gate in `parityB2GatesAux n k` is topologically well-formed when `k < n`. -/
theorem parityB2GatesAux_wf (n k : Nat) (hkn : k < n) :
    let gs := parityB2GatesAux n k
    ∀ (i : Nat) (hi : i < gs.length),
      (gs[i]'hi).lhs < n + i ∧ (gs[i]'hi).rhs < n + i := by
  induction k with
  | zero => intro gs i hi; simp [gs, parityB2GatesAux] at hi
  | succ k ih =>
      intro gs i hi
      dsimp only [gs, parityB2GatesAux] at hi ⊢
      have hlen := parityB2GatesAux_length n k
      by_cases hilt : i < (parityB2GatesAux n k).length
      · rw [List.getElem_append_left hilt]; exact ih (by omega) i hilt
      · have hge : (parityB2GatesAux n k).length ≤ i := by omega
        rw [List.getElem_append_right hge]
        have h0 : i - (parityB2GatesAux n k).length = 0 := by
          rw [List.length_append, List.length_singleton, hlen] at hi; omega
        simp only [h0, List.getElem_cons_zero]
        split_ifs <;> omega

/-- Correctness invariant for `parityB2GatesAux n k`. -/
theorem parityB2GatesAux_eval (n k : Nat) (hkn : k < n) (z : Word) (hz : z.length = n) :
    let vals := evalB2Gates (parityB2GatesAux n k) (padInput n z)
    OracleCircuit.lookup vals (if k = 0 then 0 else n + k - 1) = parity (z.take (k + 1)) := by
  induction k with
  | zero =>
      dsimp only [parityB2GatesAux, evalB2Gates]
      rw [padInput_eq_self hz]; simp only [↓reduceIte]
      have h1 : z.take 1 = [OracleCircuit.lookup z 0] := by
        have h0 : 0 < z.length := by omega
        rw [List.take_succ_eq_append_getElem h0, List.take_zero, List.nil_append]
        dsimp only [OracleCircuit.lookup]; simp [h0]
      rw [h1]; simp [parity]
  | succ k ih =>
      have hih := ih (by omega)
      let p := evalB2Gates (parityB2GatesAux n k) (padInput n z)
      have hp_len : p.length = n + k := by
        dsimp only [p]; rw [evalB2Gates_length, padInput_length, parityB2GatesAux_length]
      have hlu_inp : OracleCircuit.lookup p (k + 1) = OracleCircuit.lookup z (k + 1) := by
        dsimp only [p]
        rw [evalB2Gates_prefix _ _ (by rw [padInput_length]; omega), padInput_eq_self hz]
      dsimp only [parityB2GatesAux]
      rw [evalB2Gates_append_singleton]
      have hne0 : ¬ (k + 1 = 0) := by omega
      have hidx : n + (k + 1) - 1 = p.length := by omega
      simp only [hne0, ↓reduceIte]
      change OracleCircuit.lookup (p ++ [_]) (n + (k + 1) - 1) = _
      rw [lookup_append_singleton_eq hidx.symm, eval_xorOp, hih, hlu_inp,
        parity_take_succ (k := k + 1) (by omega)]

/-- Explicit `B_2` circuit of size `n - 1` computing `PARITY_n`. -/
def parityB2Circuit (n : Nat) : B2Circuit :=
  match n with
  | 0 => ⟨0, [], .const false⟩
  | m + 1 =>
      ⟨m + 1, parityB2GatesAux (m + 1) m,
       .wire (if m = 0 then 0 else (m + 1) + m - 1) false⟩

/-- `parityB2Circuit n` is well-formed, has `size = n - 1`, and computes `parity`,
contrasting `n - 1` over `B_2` against `3 * n - 3` over `U_2`. -/
theorem parityB2Circuit_spec (n : Nat) :
    (parityB2Circuit n).WellFormed ∧
    (parityB2Circuit n).varCount = n ∧
    (parityB2Circuit n).size = n - 1 ∧
    ∀ z, z.length = n → (parityB2Circuit n).eval z = parity z := by
  cases n with
  | zero =>
      refine ⟨?_, rfl, rfl, fun z hz => by cases z with | nil => rfl | cons _ _ => simp at hz⟩
      apply B2Circuit.wellFormed_of_forall (by decide)
      intro i hi; cases hi
  | succ m =>
      refine ⟨?_, rfl, ?_, ?_⟩
      · apply B2Circuit.wellFormed_of_forall
        · dsimp only [parityB2Circuit, B2Out.valid]
          rw [parityB2GatesAux_length]
          exact decide_eq_true (by split_ifs <;> omega)
        · exact parityB2GatesAux_wf (m + 1) m (Nat.lt_succ_self m)
      · dsimp only [parityB2Circuit, B2Circuit.size]
        rw [parityB2GatesAux_length]; omega
      · intro z hz
        dsimp only [parityB2Circuit, B2Circuit.eval, B2Out.eval]
        rw [Bool.xor_false, parityB2GatesAux_eval (m + 1) m (Nat.lt_succ_self m) z hz,
          List.take_of_length_le (Nat.le_of_eq hz)]

/-! ## Section 5: Constructive Linear-Size `MOD_3^r` Circuits Over `U_2` (`≤ 6n`) and `B_2` (`≤ 4n`) -/

/-- Two-bit one-hot encoding of `m % 3`: `(a, b) = (m % 3 == 1, m % 3 == 2)`. -/
def encodesMod3 (m : Nat) (a b : Bool) : Prop :=
  a = decide (m % 3 = 1) ∧ b = decide (m % 3 = 2)

/-- Six-gate `U_2` ripple step advancing `(wa, wb)` by input bit `wx` starting at wire `base`. -/
def mod3U2Step (wa wb wx base : Nat) : List B2Gate :=
  [ ⟨B2Op.orOp, wa, wx⟩,
    ⟨andNotLeftOp, wb, base⟩,
    ⟨B2Op.andOp, wa, wx⟩,
    ⟨andNotRightOp, base + 1, base + 2⟩,
    ⟨andNotRightOp, wb, wx⟩,
    ⟨B2Op.orOp, base + 4, base + 2⟩ ]

/-- Wire index holding `a` after `k` steps of the `U_2` mod-3 counter on `n` variables. -/
def mod3U2WireA (n k : Nat) : Nat :=
  if k = 0 then 0 else n + 6 * k - 2

/-- Wire index holding `b` after `k` steps of the `U_2` mod-3 counter on `n` variables. -/
def mod3U2WireB (n k : Nat) : Nat :=
  if k = 0 then n else n + 6 * k

/-- Build the `1 + 6 * k` `U_2` gates encoding `(bitSum (z.take (k + 1))) % 3` on `n ≥ 1` inputs. -/
def mod3U2GatesAux (n : Nat) : Nat → List B2Gate
  | 0 => [⟨B2Op.constOp false, 0, 0⟩]
  | k + 1 =>
      mod3U2GatesAux n k ++
        mod3U2Step (mod3U2WireA n k) (mod3U2WireB n k) (k + 1) (n + 1 + 6 * k)

/-- Length of `mod3U2GatesAux n k` is `1 + 6 * k`. -/
theorem mod3U2GatesAux_length (n k : Nat) :
    (mod3U2GatesAux n k).length = 1 + 6 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [mod3U2GatesAux, mod3U2Step]
      rw [List.length_append, ih]; simp; omega

/-- Every gate in `mod3U2GatesAux n k` belongs to `U_2`. -/
theorem mod3U2GatesAux_isU2 (n k : Nat) :
    ∀ g ∈ mod3U2GatesAux n k, g.op.isU2 = true := by
  induction k with
  | zero =>
      intro g hg; simp only [mod3U2GatesAux, List.mem_singleton] at hg
      rw [hg]; exact constOp_isU2 false
  | succ k ih =>
      intro g hg
      dsimp only [mod3U2GatesAux, mod3U2Step] at hg
      rcases List.mem_append.mp hg with hp | hs
      · exact ih g hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
        · exact orOp_isU2
        · exact andNotLeftOp_isU2
        · exact andOp_isU2
        · exact andNotRightOp_isU2
        · exact andNotRightOp_isU2
        · exact orOp_isU2

/-- Topological well-formedness of `mod3U2GatesAux n k` for `k < n`. -/
theorem mod3U2GatesAux_wf (n k : Nat) (hkn : k < n) :
    let gs := mod3U2GatesAux n k
    ∀ (i : Nat) (hi : i < gs.length),
      (gs[i]'hi).lhs < n + i ∧ (gs[i]'hi).rhs < n + i := by
  induction k with
  | zero =>
      intro gs i hi
      dsimp only [gs, mod3U2GatesAux] at hi ⊢
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp; omega
  | succ k ih =>
      intro gs i hi
      dsimp only [gs, mod3U2GatesAux] at hi ⊢
      have hlen := mod3U2GatesAux_length n k
      by_cases hilt : i < (mod3U2GatesAux n k).length
      · rw [List.getElem_append_left hilt]; exact ih (by omega) i hilt
      · have hge : (mod3U2GatesAux n k).length ≤ i := by omega
        rw [List.getElem_append_right hge]
        have hidx : i - (mod3U2GatesAux n k).length < 6 := by
          rw [List.length_append, hlen] at hi; dsimp only [mod3U2Step] at hi; simp at hi; omega
        have hwa : mod3U2WireA n k < n + 1 + 6 * k := by
          dsimp only [mod3U2WireA]; split_ifs <;> omega
        have hwb : mod3U2WireB n k < n + 1 + 6 * k := by
          dsimp only [mod3U2WireB]; split_ifs <;> omega
        have hsub : i - (mod3U2GatesAux n k).length = 0 ∨
            i - (mod3U2GatesAux n k).length = 1 ∨
            i - (mod3U2GatesAux n k).length = 2 ∨
            i - (mod3U2GatesAux n k).length = 3 ∨
            i - (mod3U2GatesAux n k).length = 4 ∨
            i - (mod3U2GatesAux n k).length = 5 := by omega
        rcases hsub with h0 | h1 | h2 | h3 | h4 | h5
        · simp only [h0, mod3U2Step, List.getElem_cons_zero]; omega
        · simp only [h1, mod3U2Step, List.getElem_cons_succ, List.getElem_cons_zero]; omega
        · simp only [h2, mod3U2Step, List.getElem_cons_succ, List.getElem_cons_zero]; omega
        · simp only [h3, mod3U2Step, List.getElem_cons_succ, List.getElem_cons_zero]; omega
        · simp only [h4, mod3U2Step, List.getElem_cons_succ, List.getElem_cons_zero]; omega
        · simp only [h5, mod3U2Step, List.getElem_cons_succ, List.getElem_cons_zero]; omega

/-- Boolean transition truth table for the 6-gate `U_2` mod-3 ripple step. -/
theorem mod3U2Step_arith (m : Nat) (x : Bool) :
    let a := decide (m % 3 = 1)
    let b := decide (m % 3 = 2)
    let g0 := a || x
    let g1 := !b && g0
    let g2 := a && x
    let a' := g1 && !g2
    let g4 := b && !x
    let b' := g4 || g2
    a' = decide ((m + (if x then 1 else 0)) % 3 = 1) ∧
    b' = decide ((m + (if x then 1 else 0)) % 3 = 2) := by
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hm with h | h | h <;> cases x <;> simp [h, Nat.add_mod]

/-- Evaluation invariant for `mod3U2GatesAux n k`: wires `mod3U2WireA n k` and `mod3U2WireB n k`
encode `(bitSum (z.take (k + 1))) % 3`. -/
theorem mod3U2GatesAux_eval (n k : Nat) (hkn : k < n) (z : Word) (hz : z.length = n) :
    let vals := evalB2Gates (mod3U2GatesAux n k) (padInput n z)
    encodesMod3 (bitSum (z.take (k + 1)))
      (OracleCircuit.lookup vals (mod3U2WireA n k))
      (OracleCircuit.lookup vals (mod3U2WireB n k)) := by
  induction k with
  | zero =>
      dsimp only [mod3U2GatesAux, mod3U2WireA, mod3U2WireB, encodesMod3]
      simp only [↓reduceIte]
      have hpad : (padInput n z).length = n := padInput_length n z
      have hstep : evalB2Gates [⟨B2Op.constOp false, 0, 0⟩] (padInput n z) =
          padInput n z ++ [false] := by
        dsimp only [evalB2Gates]; rw [eval_constOp]
      rw [hstep, lookup_append_left_lt (by omega), lookup_append_singleton_eq hpad,
        padInput_eq_self hz]
      have h1 : z.take 1 = [OracleCircuit.lookup z 0] := by
        have h0 : 0 < z.length := by omega
        rw [List.take_succ_eq_append_getElem h0, List.take_zero, List.nil_append]
        dsimp only [OracleCircuit.lookup]; simp [h0]
      rw [h1]; cases OracleCircuit.lookup z 0 <;> decide
  | succ k ih =>
      have hih := ih (by omega)
      let p := evalB2Gates (mod3U2GatesAux n k) (padInput n z)
      let B := n + 1 + 6 * k
      let wa := mod3U2WireA n k
      let wb := mod3U2WireB n k
      have hp_len : p.length = B := by
        dsimp only [p, B]; rw [evalB2Gates_length, padInput_length, mod3U2GatesAux_length]; omega
      have hwa_lt : wa < B := by dsimp only [wa, B, mod3U2WireA]; split_ifs <;> omega
      have hwb_lt : wb < B := by dsimp only [wb, B, mod3U2WireB]; split_ifs <;> omega
      have hwx_lt : k + 1 < B := by dsimp only [B]; omega
      have hlu_x : OracleCircuit.lookup p (k + 1) = OracleCircuit.lookup z (k + 1) := by
        dsimp only [p]
        rw [evalB2Gates_prefix _ _ (by rw [padInput_length]; omega), padInput_eq_self hz]
      set a := OracleCircuit.lookup p wa
      set b := OracleCircuit.lookup p wb
      set x := OracleCircuit.lookup p (k + 1)
      let v0 := a || x
      let v1 := !b && v0
      let v2 := a && x
      let v3 := v1 && !v2
      let v4 := b && !x
      let v5 := v4 || v2
      have hfull : evalB2Gates (mod3U2GatesAux n (k + 1)) (padInput n z) =
          p ++ [v0, v1, v2, v3, v4, v5] := by
        dsimp only [mod3U2GatesAux, mod3U2Step]
        rw [evalB2Gates_append]
        change evalB2Gates
          ([⟨B2Op.orOp, wa, k + 1⟩] ++ [⟨andNotLeftOp, wb, B⟩] ++ [⟨B2Op.andOp, wa, k + 1⟩] ++
           [⟨andNotRightOp, B + 1, B + 2⟩] ++ [⟨andNotRightOp, wb, k + 1⟩] ++
           [⟨B2Op.orOp, B + 4, B + 2⟩]) p = _
        have hstep6 : ∀ (q : List Bool) (g0 g1 g2 g3 g4 g5 : B2Gate),
            evalB2Gates ([g0] ++ [g1] ++ [g2] ++ [g3] ++ [g4] ++ [g5]) q =
              let q1 := q ++ [g0.op.eval (OracleCircuit.lookup q g0.lhs) (OracleCircuit.lookup q g0.rhs)]
              let q2 := q1 ++ [g1.op.eval (OracleCircuit.lookup q1 g1.lhs) (OracleCircuit.lookup q1 g1.rhs)]
              let q3 := q2 ++ [g2.op.eval (OracleCircuit.lookup q2 g2.lhs) (OracleCircuit.lookup q2 g2.rhs)]
              let q4 := q3 ++ [g3.op.eval (OracleCircuit.lookup q3 g3.lhs) (OracleCircuit.lookup q3 g3.rhs)]
              let q5 := q4 ++ [g4.op.eval (OracleCircuit.lookup q4 g4.lhs) (OracleCircuit.lookup q4 g4.rhs)]
              q5 ++ [g5.op.eval (OracleCircuit.lookup q5 g5.lhs) (OracleCircuit.lookup q5 g5.rhs)] := by
          intro q g0 g1 g2 g3 g4 g5; rfl
        rw [hstep6]
        dsimp only
        rw [eval_orOp]
        have hq1_wb : OracleCircuit.lookup (p ++ [v0]) wb = b := lookup_append_left_lt (by omega)
        have hq1_B : OracleCircuit.lookup (p ++ [v0]) B = v0 := lookup_append_singleton_eq hp_len
        rw [hq1_wb, hq1_B, eval_andNotLeftOp]
        have hq2_wa : OracleCircuit.lookup ((p ++ [v0]) ++ [v1]) wa = a := by
          rw [lookup_append_left_lt (by simp [hp_len]; omega), lookup_append_left_lt (by omega)]
        have hq2_wx : OracleCircuit.lookup ((p ++ [v0]) ++ [v1]) (k + 1) = x := by
          rw [lookup_append_left_lt (by simp [hp_len]; omega), lookup_append_left_lt (by omega)]
        rw [hq2_wa, hq2_wx, eval_andOp]
        have hq3_B1 : OracleCircuit.lookup (((p ++ [v0]) ++ [v1]) ++ [v2]) (B + 1) = v1 := by
          rw [lookup_append_left_lt (by simp only [List.length_append, List.length_singleton, hp_len]; omega),
            lookup_append_singleton_eq (by simp only [List.length_append, List.length_singleton, hp_len])]
        have hq3_B2 : OracleCircuit.lookup (((p ++ [v0]) ++ [v1]) ++ [v2]) (B + 2) = v2 := by
          rw [lookup_append_singleton_eq (by simp only [List.length_append, List.length_singleton, hp_len])]
        rw [hq3_B1, hq3_B2, eval_andNotRightOp]
        have hq4_wb : OracleCircuit.lookup ((((p ++ [v0]) ++ [v1]) ++ [v2]) ++ [v3]) wb = b := by
          rw [lookup_append_left_lt (by simp only [List.length_append, List.length_singleton, hp_len]; omega),
            lookup_append_left_lt (by simp only [List.length_append, List.length_singleton, hp_len]; omega),
            lookup_append_left_lt (by simp only [List.length_append, List.length_singleton, hp_len]; omega),
            lookup_append_left_lt (by omega)]
        have hq4_wx : OracleCircuit.lookup ((((p ++ [v0]) ++ [v1]) ++ [v2]) ++ [v3]) (k + 1) = x := by
          rw [lookup_append_left_lt (by simp only [List.length_append, List.length_singleton, hp_len]; omega),
            lookup_append_left_lt (by simp only [List.length_append, List.length_singleton, hp_len]; omega),
            lookup_append_left_lt (by simp only [List.length_append, List.length_singleton, hp_len]; omega),
            lookup_append_left_lt (by omega)]
        rw [hq4_wb, hq4_wx, eval_andNotRightOp]
        have hq5_B4 : OracleCircuit.lookup (((((p ++ [v0]) ++ [v1]) ++ [v2]) ++ [v3]) ++ [v4]) (B + 4) = v4 := by
          rw [lookup_append_singleton_eq (by simp only [List.length_append, List.length_singleton, hp_len])]
        have hq5_B2 : OracleCircuit.lookup (((((p ++ [v0]) ++ [v1]) ++ [v2]) ++ [v3]) ++ [v4]) (B + 2) = v2 := by
          rw [lookup_append_left_lt (by simp only [List.length_append, List.length_singleton, hp_len]; omega),
            lookup_append_left_lt (by simp only [List.length_append, List.length_singleton, hp_len]; omega),
            lookup_append_singleton_eq (by simp only [List.length_append, List.length_singleton, hp_len])]
        rw [hq5_B4, hq5_B2, eval_orOp]
        simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
      dsimp only [encodesMod3]
      rw [hfull]
      have hwa' : mod3U2WireA n (k + 1) = B + 3 := by
        dsimp only [mod3U2WireA, B]; simp; omega
      have hwb' : mod3U2WireB n (k + 1) = B + 5 := by
        dsimp only [mod3U2WireB, B]; simp; omega
      rw [hwa', hwb']
      have hlu_a' : OracleCircuit.lookup (p ++ [v0, v1, v2, v3, v4, v5]) (B + 3) = v3 := by
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_append_right (by omega), hp_len]
        have : B + 3 - B = 3 := by omega
        rw [this]; rfl
      have hlu_b' : OracleCircuit.lookup (p ++ [v0, v1, v2, v3, v4, v5]) (B + 5) = v5 := by
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_append_right (by omega), hp_len]
        have : B + 5 - B = 5 := by omega
        rw [this]; rfl
      rw [hlu_a', hlu_b', bitSum_take_succ (by omega), ← hlu_x]
      have htr := mod3U2Step_arith (bitSum (z.take (k + 1))) x
      change a = decide (bitSum (z.take (k + 1)) % 3 = 1) ∧
        b = decide (bitSum (z.take (k + 1)) % 3 = 2) at hih
      dsimp only [v3, v4, v5, v1, v2, v0]
      rw [hih.1, hih.2]
      exact htr

/-- Explicit linear-size `U_2` circuit computing `mod3Fn r` (`r < 3`) with at most `6 * n` gates. -/
def mod3U2Circuit (n r : Nat) : U2Circuit n where
  circuit :=
    match n with
    | 0 => ⟨0, [], .const (decide (0 = r))⟩
    | m + 1 =>
        let baseGates := mod3U2GatesAux (m + 1) m
        let wa := mod3U2WireA (m + 1) m
        let wb := mod3U2WireB (m + 1) m
        if r = 0 then
          ⟨m + 1, baseGates ++ [⟨norOp, wa, wb⟩], .wire ((m + 1) + (1 + 6 * m)) false⟩
        else if r = 1 then
          ⟨m + 1, baseGates, .wire wa false⟩
        else
          ⟨m + 1, baseGates, .wire wb false⟩
  varCount_eq := by
    cases n with
    | zero => rfl
    | succ m => dsimp only; split_ifs <;> rfl
  wellFormed := by
    cases n with
    | zero =>
        apply B2Circuit.wellFormed_of_forall rfl
        intro i hi; cases hi
    | succ m =>
        dsimp only
        have hlen := mod3U2GatesAux_length (m + 1) m
        have hwa : mod3U2WireA (m + 1) m < (m + 1) + (1 + 6 * m) := by
          dsimp only [mod3U2WireA]; split_ifs <;> omega
        have hwb : mod3U2WireB (m + 1) m < (m + 1) + (1 + 6 * m) := by
          dsimp only [mod3U2WireB]; split_ifs <;> omega
        by_cases hr0 : r = 0
        · simp only [hr0, ↓reduceIte]
          apply B2Circuit.wellFormed_of_forall
          · dsimp only [B2Out.valid]; rw [List.length_append, hlen, List.length_singleton]
            exact decide_eq_true (by omega)
          · intro i hi
            by_cases hilt : i < (mod3U2GatesAux (m + 1) m).length
            · rw [List.getElem_append_left hilt]
              exact mod3U2GatesAux_wf (m + 1) m (Nat.lt_succ_self m) i hilt
            · have hge : (mod3U2GatesAux (m + 1) m).length ≤ i := by omega
              rw [List.getElem_append_right hge]
              have hi0 : i - (mod3U2GatesAux (m + 1) m).length = 0 := by
                rw [List.length_append, List.length_singleton, hlen] at hi; omega
              simp only [hi0, List.getElem_cons_zero]
              omega
        · simp only [hr0, ↓reduceIte]
          by_cases hr1 : r = 1
          · simp only [hr1, ↓reduceIte]
            apply B2Circuit.wellFormed_of_forall
            · dsimp only [B2Out.valid]; rw [hlen]; exact decide_eq_true hwa
            · exact mod3U2GatesAux_wf (m + 1) m (Nat.lt_succ_self m)
          · simp only [hr1, ↓reduceIte]
            apply B2Circuit.wellFormed_of_forall
            · dsimp only [B2Out.valid]; rw [hlen]; exact decide_eq_true hwb
            · exact mod3U2GatesAux_wf (m + 1) m (Nat.lt_succ_self m)
  isU2 := by
    cases n with
    | zero => intro g hg; cases hg
    | succ m =>
        dsimp only
        by_cases hr0 : r = 0
        · simp only [hr0, ↓reduceIte]
          intro g hg
          rcases List.mem_append.mp hg with hp | hs
          · exact mod3U2GatesAux_isU2 (m + 1) m g hp
          · simp only [List.mem_singleton] at hs; rw [hs]; exact norOp_isU2
        · simp only [hr0, ↓reduceIte]
          by_cases hr1 : r = 1
          · simp only [hr1, ↓reduceIte]; exact mod3U2GatesAux_isU2 (m + 1) m
          · simp only [hr1, ↓reduceIte]; exact mod3U2GatesAux_isU2 (m + 1) m

/-- `mod3U2Circuit n r` has size at most `6 * n`. -/
theorem mod3U2Circuit_size_le (n r : Nat) : (mod3U2Circuit n r).size ≤ 6 * n := by
  cases n with
  | zero => simp [mod3U2Circuit, U2Circuit.size, B2Circuit.size]
  | succ m =>
      dsimp only [mod3U2Circuit, U2Circuit.size, B2Circuit.size]
      have hlen := mod3U2GatesAux_length (m + 1) m
      split_ifs
      · rw [List.length_append, hlen, List.length_singleton]; omega
      · rw [hlen]; omega
      · rw [hlen]; omega

/-- `mod3U2Circuit n r` computes `mod3Fn r` for every `r < 3`. -/
theorem mod3U2Circuit_computes (n r : Nat) (hr : r < 3) :
    (mod3U2Circuit n r).Computes (mod3Fn r) := by
  cases n with
  | zero =>
      intro z hz
      cases z with
      | nil => rfl
      | cons _ _ => simp at hz
  | succ m =>
      intro z hz
      have hev := mod3U2GatesAux_eval (m + 1) m (Nat.lt_succ_self m) z hz
      rw [List.take_of_length_le (Nat.le_of_eq hz)] at hev
      dsimp only [encodesMod3] at hev
      dsimp only [U2Circuit.eval, B2Circuit.eval, mod3U2Circuit, mod3Fn]
      by_cases hr0 : r = 0
      · subst hr0
        simp only [↓reduceIte, B2Out.eval, Bool.xor_false]
        rw [evalB2Gates_append_singleton]
        have hlen : (evalB2Gates (mod3U2GatesAux (m + 1) m) (padInput (m + 1) z)).length =
            (m + 1) + (1 + 6 * m) := by
          rw [evalB2Gates_length, padInput_length, mod3U2GatesAux_length]
        rw [lookup_append_singleton_eq hlen, eval_norOp, hev.1, hev.2]
        dsimp only [mod3Target]
        have hmod : bitSum z % 3 = 0 ∨ bitSum z % 3 = 1 ∨ bitSum z % 3 = 2 := by omega
        rcases hmod with h | h | h <;> simp [h]
      · by_cases hr1 : r = 1
        · subst hr1
          simp only [hr0, ↓reduceIte, B2Out.eval, Bool.xor_false]
          exact hev.1
        · have hr2 : r = 2 := by omega
          subst hr2
          simp only [hr0, hr1, ↓reduceIte, B2Out.eval, Bool.xor_false]
          exact hev.2

/-- **Linear Tightness of Zwick's `4n - 9` Bound for `MOD_3^r` Over `U_2`:**
For every `n` and `r < 3`, there exists a `U_2` circuit of size `≤ 6 * n` computing `mod3Fn r`,
while every `U_2` circuit computing `mod3Fn r` has size `≥ 4 * n - 9`. -/
theorem mod3_u2_linear_tightness (n r : Nat) (hr : r < 3) :
    (mod3U2Circuit n r).size ≤ 6 * n ∧
    (mod3U2Circuit n r).Computes (mod3Fn r) ∧
    ∀ (C : U2Circuit n), C.Computes (mod3Fn r) → 4 * n - 9 ≤ C.size :=
  ⟨mod3U2Circuit_size_le n r, mod3U2Circuit_computes n r hr,
   fun C hC => zwick91_four_n_lower_bound n r hr C hC⟩

/-- Four-gate `B_2` ripple step advancing `(wa, wb)` by input bit `wx` starting at wire `base`. -/
def mod3B2Step (wa wb wx base : Nat) : List B2Gate :=
  [ ⟨B2Op.xorOp, wa, wx⟩,
    ⟨andNotRightOp, base, wb⟩,
    ⟨B2Op.xorOp, wb, wx⟩,
    ⟨andNotRightOp, base + 2, base + 1⟩ ]

/-- Wire index holding `a` after `k` steps of the `B_2` mod-3 counter on `n` variables. -/
def mod3B2WireA (n k : Nat) : Nat :=
  if k = 0 then 0 else n + 4 * k - 2

/-- Wire index holding `b` after `k` steps of the `B_2` mod-3 counter on `n` variables. -/
def mod3B2WireB (n k : Nat) : Nat :=
  if k = 0 then n else n + 4 * k

/-- Build the `1 + 4 * k` `B_2` gates encoding `(bitSum (z.take (k + 1))) % 3` on `n ≥ 1` inputs. -/
def mod3B2GatesAux (n : Nat) : Nat → List B2Gate
  | 0 => [⟨B2Op.constOp false, 0, 0⟩]
  | k + 1 =>
      mod3B2GatesAux n k ++
        mod3B2Step (mod3B2WireA n k) (mod3B2WireB n k) (k + 1) (n + 1 + 4 * k)

/-- Length of `mod3B2GatesAux n k` is `1 + 4 * k`. -/
theorem mod3B2GatesAux_length (n k : Nat) :
    (mod3B2GatesAux n k).length = 1 + 4 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [mod3B2GatesAux, mod3B2Step]
      rw [List.length_append, ih]; simp; omega

/-- Topological well-formedness of `mod3B2GatesAux n k` for `k < n`. -/
theorem mod3B2GatesAux_wf (n k : Nat) (hkn : k < n) :
    let gs := mod3B2GatesAux n k
    ∀ (i : Nat) (hi : i < gs.length),
      (gs[i]'hi).lhs < n + i ∧ (gs[i]'hi).rhs < n + i := by
  induction k with
  | zero =>
      intro gs i hi
      dsimp only [gs, mod3B2GatesAux] at hi ⊢
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp; omega
  | succ k ih =>
      intro gs i hi
      dsimp only [gs, mod3B2GatesAux] at hi ⊢
      have hlen := mod3B2GatesAux_length n k
      by_cases hilt : i < (mod3B2GatesAux n k).length
      · rw [List.getElem_append_left hilt]; exact ih (by omega) i hilt
      · have hge : (mod3B2GatesAux n k).length ≤ i := by omega
        rw [List.getElem_append_right hge]
        have hidx : i - (mod3B2GatesAux n k).length < 4 := by
          rw [List.length_append, hlen] at hi; dsimp only [mod3B2Step] at hi; simp at hi; omega
        have hwa : mod3B2WireA n k < n + 1 + 4 * k := by
          dsimp only [mod3B2WireA]; split_ifs <;> omega
        have hwb : mod3B2WireB n k < n + 1 + 4 * k := by
          dsimp only [mod3B2WireB]; split_ifs <;> omega
        have hsub : i - (mod3B2GatesAux n k).length = 0 ∨
            i - (mod3B2GatesAux n k).length = 1 ∨
            i - (mod3B2GatesAux n k).length = 2 ∨
            i - (mod3B2GatesAux n k).length = 3 := by omega
        rcases hsub with h0 | h1 | h2 | h3
        · simp only [h0, mod3B2Step, List.getElem_cons_zero]; omega
        · simp only [h1, mod3B2Step, List.getElem_cons_succ, List.getElem_cons_zero]; omega
        · simp only [h2, mod3B2Step, List.getElem_cons_succ, List.getElem_cons_zero]; omega
        · simp only [h3, mod3B2Step, List.getElem_cons_succ, List.getElem_cons_zero]; omega

/-- Boolean transition truth table for the 4-gate `B_2` mod-3 ripple step. -/
theorem mod3B2Step_arith (m : Nat) (x : Bool) :
    let a := decide (m % 3 = 1)
    let b := decide (m % 3 = 2)
    let g0 := xor a x
    let a' := g0 && !b
    let g2 := xor b x
    let b' := g2 && !a'
    a' = decide ((m + (if x then 1 else 0)) % 3 = 1) ∧
    b' = decide ((m + (if x then 1 else 0)) % 3 = 2) := by
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hm with h | h | h <;> cases x <;> simp [h, Nat.add_mod]

/-- Evaluation invariant for `mod3B2GatesAux n k`. -/
theorem mod3B2GatesAux_eval (n k : Nat) (hkn : k < n) (z : Word) (hz : z.length = n) :
    let vals := evalB2Gates (mod3B2GatesAux n k) (padInput n z)
    encodesMod3 (bitSum (z.take (k + 1)))
      (OracleCircuit.lookup vals (mod3B2WireA n k))
      (OracleCircuit.lookup vals (mod3B2WireB n k)) := by
  induction k with
  | zero =>
      dsimp only [mod3B2GatesAux, mod3B2WireA, mod3B2WireB, encodesMod3]
      simp only [↓reduceIte]
      have hpad : (padInput n z).length = n := padInput_length n z
      have hstep : evalB2Gates [⟨B2Op.constOp false, 0, 0⟩] (padInput n z) =
          padInput n z ++ [false] := by
        dsimp only [evalB2Gates]; rw [eval_constOp]
      rw [hstep, lookup_append_left_lt (by omega), lookup_append_singleton_eq hpad,
        padInput_eq_self hz]
      have h1 : z.take 1 = [OracleCircuit.lookup z 0] := by
        have h0 : 0 < z.length := by omega
        rw [List.take_succ_eq_append_getElem h0, List.take_zero, List.nil_append]
        dsimp only [OracleCircuit.lookup]; simp [h0]
      rw [h1]; cases OracleCircuit.lookup z 0 <;> decide
  | succ k ih =>
      have hih := ih (by omega)
      let p := evalB2Gates (mod3B2GatesAux n k) (padInput n z)
      let B := n + 1 + 4 * k
      let wa := mod3B2WireA n k
      let wb := mod3B2WireB n k
      have hp_len : p.length = B := by
        dsimp only [p, B]; rw [evalB2Gates_length, padInput_length, mod3B2GatesAux_length]; omega
      have hwa_lt : wa < B := by dsimp only [wa, B, mod3B2WireA]; split_ifs <;> omega
      have hwb_lt : wb < B := by dsimp only [wb, B, mod3B2WireB]; split_ifs <;> omega
      have hwx_lt : k + 1 < B := by dsimp only [B]; omega
      have hlu_x : OracleCircuit.lookup p (k + 1) = OracleCircuit.lookup z (k + 1) := by
        dsimp only [p]
        rw [evalB2Gates_prefix _ _ (by rw [padInput_length]; omega), padInput_eq_self hz]
      set a := OracleCircuit.lookup p wa
      set b := OracleCircuit.lookup p wb
      set x := OracleCircuit.lookup p (k + 1)
      let v0 := xor a x
      let v1 := v0 && !b
      let v2 := xor b x
      let v3 := v2 && !v1
      have hfull : evalB2Gates (mod3B2GatesAux n (k + 1)) (padInput n z) =
          p ++ [v0, v1, v2, v3] := by
        dsimp only [mod3B2GatesAux, mod3B2Step]
        rw [evalB2Gates_append]
        change evalB2Gates
          ([⟨B2Op.xorOp, wa, k + 1⟩] ++ [⟨andNotRightOp, B, wb⟩] ++
           [⟨B2Op.xorOp, wb, k + 1⟩] ++ [⟨andNotRightOp, B + 2, B + 1⟩]) p = _
        have hstep4 : ∀ (q : List Bool) (g0 g1 g2 g3 : B2Gate),
            evalB2Gates ([g0] ++ [g1] ++ [g2] ++ [g3]) q =
              let q1 := q ++ [g0.op.eval (OracleCircuit.lookup q g0.lhs) (OracleCircuit.lookup q g0.rhs)]
              let q2 := q1 ++ [g1.op.eval (OracleCircuit.lookup q1 g1.lhs) (OracleCircuit.lookup q1 g1.rhs)]
              let q3 := q2 ++ [g2.op.eval (OracleCircuit.lookup q2 g2.lhs) (OracleCircuit.lookup q2 g2.rhs)]
              q3 ++ [g3.op.eval (OracleCircuit.lookup q3 g3.lhs) (OracleCircuit.lookup q3 g3.rhs)] := by
          intro q g0 g1 g2 g3; rfl
        rw [hstep4]; dsimp only
        rw [eval_xorOp]
        have hq1_B : OracleCircuit.lookup (p ++ [v0]) B = v0 := lookup_append_singleton_eq hp_len
        have hq1_wb : OracleCircuit.lookup (p ++ [v0]) wb = b := lookup_append_left_lt (by omega)
        rw [hq1_B, hq1_wb, eval_andNotRightOp]
        have hq2_wb : OracleCircuit.lookup ((p ++ [v0]) ++ [v1]) wb = b := by
          rw [lookup_append_left_lt (by simp [hp_len]; omega), lookup_append_left_lt (by omega)]
        have hq2_wx : OracleCircuit.lookup ((p ++ [v0]) ++ [v1]) (k + 1) = x := by
          rw [lookup_append_left_lt (by simp [hp_len]; omega), lookup_append_left_lt (by omega)]
        rw [hq2_wb, hq2_wx, eval_xorOp]
        have hq3_B2 : OracleCircuit.lookup (((p ++ [v0]) ++ [v1]) ++ [v2]) (B + 2) = v2 := by
          rw [lookup_append_singleton_eq (by simp only [List.length_append, List.length_singleton, hp_len])]
        have hq3_B1 : OracleCircuit.lookup (((p ++ [v0]) ++ [v1]) ++ [v2]) (B + 1) = v1 := by
          rw [lookup_append_left_lt (by simp only [List.length_append, List.length_singleton, hp_len]; omega),
            lookup_append_singleton_eq (by simp only [List.length_append, List.length_singleton, hp_len])]
        rw [hq3_B2, hq3_B1, eval_andNotRightOp]
        simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
      dsimp only [encodesMod3]
      rw [hfull]
      have hwa' : mod3B2WireA n (k + 1) = B + 1 := by
        dsimp only [mod3B2WireA, B]; simp; omega
      have hwb' : mod3B2WireB n (k + 1) = B + 3 := by
        dsimp only [mod3B2WireB, B]; simp; omega
      rw [hwa', hwb']
      have hlu_a' : OracleCircuit.lookup (p ++ [v0, v1, v2, v3]) (B + 1) = v1 := by
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_append_right (by omega), hp_len]
        have : B + 1 - B = 1 := by omega
        rw [this]; rfl
      have hlu_b' : OracleCircuit.lookup (p ++ [v0, v1, v2, v3]) (B + 3) = v3 := by
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_append_right (by omega), hp_len]
        have : B + 3 - B = 3 := by omega
        rw [this]; rfl
      rw [hlu_a', hlu_b', bitSum_take_succ (by omega), ← hlu_x]
      have htr := mod3B2Step_arith (bitSum (z.take (k + 1))) x
      change a = decide (bitSum (z.take (k + 1)) % 3 = 1) ∧
        b = decide (bitSum (z.take (k + 1)) % 3 = 2) at hih
      dsimp only [v3, v2, v1, v0]
      rw [hih.1, hih.2]
      exact htr

/-- Explicit `B_2` circuit computing `mod3Fn r` (`r < 3`) with at most `4 * n` gates
(`≤ 4 * n - 2` for `n ≥ 1`), illustrating the `B_2` advantage over `U_2`. -/
def mod3B2Circuit (n r : Nat) : B2Circuit :=
  match n with
  | 0 => ⟨0, [], .const (decide (0 = r))⟩
  | m + 1 =>
      let baseGates := mod3B2GatesAux (m + 1) m
      let wa := mod3B2WireA (m + 1) m
      let wb := mod3B2WireB (m + 1) m
      if r = 0 then
        ⟨m + 1, baseGates ++ [⟨norOp, wa, wb⟩], .wire ((m + 1) + (1 + 4 * m)) false⟩
      else if r = 1 then
        ⟨m + 1, baseGates, .wire wa false⟩
      else
        ⟨m + 1, baseGates, .wire wb false⟩

/-- `mod3B2Circuit n r` is well-formed, has `size ≤ 4 * n`, and computes `mod3Fn r`
for every `r < 3`. -/
theorem mod3B2Circuit_spec (n r : Nat) (hr : r < 3) :
    (mod3B2Circuit n r).WellFormed ∧
    (mod3B2Circuit n r).varCount = n ∧
    (mod3B2Circuit n r).size ≤ 4 * n ∧
    ∀ z, z.length = n → (mod3B2Circuit n r).eval z = mod3Fn r z := by
  cases n with
  | zero =>
      refine ⟨?_, rfl, by simp [mod3B2Circuit, B2Circuit.size], fun z hz => ?_⟩
      · apply B2Circuit.wellFormed_of_forall rfl
        intro i hi; cases hi
      · cases z with
        | nil => rfl
        | cons _ _ => simp at hz
  | succ m =>
      have hlen := mod3B2GatesAux_length (m + 1) m
      have hwa : mod3B2WireA (m + 1) m < (m + 1) + (1 + 4 * m) := by
        dsimp only [mod3B2WireA]; split_ifs <;> omega
      have hwb : mod3B2WireB (m + 1) m < (m + 1) + (1 + 4 * m) := by
        dsimp only [mod3B2WireB]; split_ifs <;> omega
      have hwf : (mod3B2Circuit (m + 1) r).WellFormed := by
        dsimp only [mod3B2Circuit]
        by_cases hr0 : r = 0
        · simp only [hr0, ↓reduceIte]
          apply B2Circuit.wellFormed_of_forall
          · dsimp only [B2Out.valid]; rw [List.length_append, hlen, List.length_singleton]
            exact decide_eq_true (by omega)
          · intro i hi
            by_cases hilt : i < (mod3B2GatesAux (m + 1) m).length
            · rw [List.getElem_append_left hilt]
              exact mod3B2GatesAux_wf (m + 1) m (Nat.lt_succ_self m) i hilt
            · have hge : (mod3B2GatesAux (m + 1) m).length ≤ i := by omega
              rw [List.getElem_append_right hge]
              have hi0 : i - (mod3B2GatesAux (m + 1) m).length = 0 := by
                rw [List.length_append, List.length_singleton, hlen] at hi; omega
              simp only [hi0, List.getElem_cons_zero]
              omega
        · simp only [hr0, ↓reduceIte]
          by_cases hr1 : r = 1
          · simp only [hr1, ↓reduceIte]
            apply B2Circuit.wellFormed_of_forall
            · dsimp only [B2Out.valid]; rw [hlen]; exact decide_eq_true hwa
            · exact mod3B2GatesAux_wf (m + 1) m (Nat.lt_succ_self m)
          · simp only [hr1, ↓reduceIte]
            apply B2Circuit.wellFormed_of_forall
            · dsimp only [B2Out.valid]; rw [hlen]; exact decide_eq_true hwb
            · exact mod3B2GatesAux_wf (m + 1) m (Nat.lt_succ_self m)
      have hvc : (mod3B2Circuit (m + 1) r).varCount = m + 1 := by
        dsimp only [mod3B2Circuit]; split_ifs <;> rfl
      have hsz : (mod3B2Circuit (m + 1) r).size ≤ 4 * (m + 1) := by
        dsimp only [mod3B2Circuit, B2Circuit.size]
        split_ifs
        · rw [List.length_append, hlen, List.length_singleton]; omega
        · rw [hlen]; omega
        · rw [hlen]; omega
      have hev_all : ∀ z, z.length = m + 1 → (mod3B2Circuit (m + 1) r).eval z = mod3Fn r z := by
        intro z hz
        have hev := mod3B2GatesAux_eval (m + 1) m (Nat.lt_succ_self m) z hz
        rw [List.take_of_length_le (Nat.le_of_eq hz)] at hev
        dsimp only [encodesMod3] at hev
        dsimp only [mod3B2Circuit, B2Circuit.eval, mod3Fn]
        by_cases hr0 : r = 0
        · subst hr0
          simp only [↓reduceIte, B2Out.eval, Bool.xor_false]
          rw [evalB2Gates_append_singleton]
          have hlen_ev : (evalB2Gates (mod3B2GatesAux (m + 1) m) (padInput (m + 1) z)).length =
              (m + 1) + (1 + 4 * m) := by
            rw [evalB2Gates_length, padInput_length, mod3B2GatesAux_length]
          rw [lookup_append_singleton_eq hlen_ev, eval_norOp, hev.1, hev.2]
          dsimp only [mod3Target]
          have hmod : bitSum z % 3 = 0 ∨ bitSum z % 3 = 1 ∨ bitSum z % 3 = 2 := by omega
          rcases hmod with h | h | h <;> simp [h]
        · by_cases hr1 : r = 1
          · subst hr1
            simp only [hr0, ↓reduceIte, B2Out.eval, Bool.xor_false]
            exact hev.1
          · have hr2 : r = 2 := by omega
            subst hr2
            simp only [hr0, hr1, ↓reduceIte, B2Out.eval, Bool.xor_false]
            exact hev.2
      exact ⟨hwf, hvc, hsz, hev_all⟩

/-- Equivalence between `mod3Fn r` and `NearMaxCircuitAndLinearBounds.mod3Target r`. -/
theorem mod3Fn_eq_mod3Target (r : Nat) (z : Word) : mod3Fn r z = mod3Target r z := rfl

/-- **Full Basis Comparison (`B_2` vs. `U_2`) for `MOD_3^r` and `PARITY_n`:**
Packages Zwick's `4n - 9` `U_2` lower bound, Schnorr's `2n - 3` `B_2` lower bound,
the exact `3n - 3` `U_2` and `n - 1` `B_2` `PARITY` circuits, and the linear `MOD_3^r`
upper bounds (`≤ 6n` in `U_2`, `≤ 4n` in `B_2`). -/
theorem zwick91_basis_comparison_package (n r : Nat) (hr : r < 3) :
    (∀ C : U2Circuit n, C.Computes (mod3Fn r) → 4 * n - 9 ≤ C.size) ∧
    (∀ C : B2Circuit, C.WellFormed → C.varCount = n →
      (∀ z, z.length = n → C.eval z = mod3Fn r z) → 2 * n - 3 ≤ C.size) ∧
    ((mod3U2Circuit n r).size ≤ 6 * n ∧ (mod3U2Circuit n r).Computes (mod3Fn r)) ∧
    ((mod3B2Circuit n r).WellFormed ∧ (mod3B2Circuit n r).size ≤ 4 * n ∧
      ∀ z, z.length = n → (mod3B2Circuit n r).eval z = mod3Fn r z) ∧
    ((parityU2Circuit n).size = 3 * n - 3 ∧ (parityU2Circuit n).Computes parity) ∧
    ((parityB2Circuit n).WellFormed ∧ (parityB2Circuit n).size = n - 1 ∧
      ∀ z, z.length = n → (parityB2Circuit n).eval z = parity z) := by
  have hb := mod3B2Circuit_spec n r hr
  have hp := parityB2Circuit_spec n
  exact
    ⟨fun C hC => zwick91_four_n_lower_bound n r hr C hC,
     fun C hwf hvc hcomp => b2_gate_elim_mod3Target n r hr C hwf hvc hcomp,
     ⟨mod3U2Circuit_size_le n r, mod3U2Circuit_computes n r hr⟩,
     ⟨hb.1, hb.2.2.1, hb.2.2.2⟩,
     ⟨parityU2Circuit_size n, parityU2Circuit_computes n⟩,
     ⟨hp.1, hp.2.2.1, hp.2.2.2⟩⟩

end PNP.Zwick91
