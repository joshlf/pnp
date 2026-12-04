/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.BIS90AC0FOBitEquivalenceTheorem
import PNP.AC0ParityLowerBound
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.WilliamsACC0Bridge
import PNP.BasisFormulaBalancing
import PNP.GrandBarrierSynthesis

/-!
# Barrington–Immerman–Straubing (1990) Uniformity Within `NC¹` Atlas

This atlas module completes the formalization of David A. Mix Barrington, Neil Immerman, and
Howard Straubing (1990), *"On uniformity within `NC¹`"* (*Journal of Computer and System Sciences*
41(3):274–306, `doi:10.1016/0022-0000(90)90022-d`; preliminary version in *SCT '88*, pp. 47–59,
`doi:10.1109/sct.1988.5262`), adding:

1. **Lower-Bound Transfers (`PNP.AC0ParityLowerBound`):**
   - Compiles `BISCircuit n d k` (`IsAC0Mod 3` / `IsAC0`) directly to `AC0ParityLowerBound.AC0Circuit`
     (`compileBISToAC0Circuit`), transferring `PARITY ∉ AC⁰[3]` into `DLOGTIME`-uniform and
     descriptive-complexity separations: `PARITY ∉ DLOGTIME-uniform AC⁰[3]`, `PARITY ∉ FO[<, Bit]`,
     `FO[<, Bit] ⊊ FOM`, `FO[<, Bit] ⊊ FO + MOD_2`, and `FO + MOD_2 ⊈ FO + MOD_3`.
2. **Concrete Non-Vacuity & `FO[<]` vs. `FO[<, Bit]` Sharpness:**
   - Exhibits explicit `FO[<, Bit]` and `FOM` formulas for `ALL_ONES`, `EXISTS_ADJ_11`, `MAJ`, and
     `EVEN_LEN`.
   - Formalizes order-only logic `FO[<]` (`FOOrderForm`) and finite linear-order Ehrenfeucht–Fraïssé
     games (`OrdMatch`, `ef_evalFOOrder`), proving `EVEN_LEN ∉ FO[<]` and `FO[<] ⊊ FO[<, Bit]`.
3. **Multi-Module Complexity-Frontier Bridges:**
   - `PNP.ThresholdAndNaturalProofsFrontier`: connects `FOM = DLOGTIME-uniform TC⁰` and
     `FO[<, Bit] ⊊ FOM` to unit-weight depth-2 `TC⁰` parity circuits and the discrepancy
     Razborov–Rudich natural-proofs barrier.
   - `PNP.WilliamsACC0Bridge`: connects `FO + MOD_m = DLOGTIME-uniform AC⁰[m]` and
     `FO + MOD_2 ⊈ FO + MOD_3` to the `SYM⁺` / `PTF` degree-monomial barrier for `ACC⁰`.
   - `PNP.BasisFormulaBalancing`: connects `DLOGTIME`-uniform `NC¹` and Barrington's `4^d` width-5
     `S₅` branching-program reduction to arbitrary-basis dyadic formula balancing (`O(log |φ|)`
     depth, polynomial size).
   - `PNP.GrandBarrierSynthesis`: synthesizes the descriptive-circuit hierarchy inside `NC¹`
     alongside the repository's unconditional separation and barrier panorama.

## Prior-Art Attribution and Scope Notes

- **Related Lean formalizations:** External descriptive-complexity projects include
  `PierreSenellart/descriptive-complexity` (which formalizes `FO(+, ×) = LH` / descriptive
  arithmetic in Lean) and external mechanizations of Fagin's theorem (`NP = ∃SO`). The present
  four-module development is distinct: it formalizes Barrington–Immerman–Straubing's
  `DLOGTIME`-uniform circuit-family equivalences (`AC⁰ = FO[<, Bit]`, `TC⁰ = FOM`,
  `AC⁰[m] = FO + MOD_m`), the `S₅` branching-program / `L_EC` characterization of `NC¹`, and
  unconditional `PARITY` / `EVEN_LEN` separations inside `NC¹`.
- **Machine and uniformity abstraction:** `DlogtimeMachine` models `O(log n)`-time deterministic
  random-access indexing via explicit `O(log n)`-bit binary queries on input-length and argument
  coordinates (rather than raw single-tape unary indexing). For `NC¹`, `IsDlogtimeUniformNC1`
  encodes binary tree paths in `Nat.log2 n`-bit chunks for `L_EC(C)`.
- **Quantifiers and algebraic direction:** `FOMForm` and `FOModForm` follow BIS (1990) in using
  vector majority (`M`) and modular (`MOD_m`) quantifiers over `Fin n`. For `NC¹`, Theorem 3 proves
  `FO[<, Bit]`-definability of `L_EC(C)` together with Barrington's `4^d` width-5 `S₅`
  branching-program reduction; direct evaluation of `S₅` word products by `DLOGTIME`-uniform `NC¹`
  binary trees is the complementary algebraic direction.
-/

namespace PNP.UniformityWithinNC1BIS90Atlas

open PNP.BIS90DlogtimeUniformityCore PNP.BIS90FirstOrderBitLogicCore
open PNP.BIS90AC0FOBitEquivalenceTheorem

/-! ## Section 1: `AC0ParityLowerBound` Bridge and Strict Descriptive Separations -/

private theorem countFin_eq_filter_len : ∀ {N : Nat} (f : Fin N → Bool),
    countFin f = ((List.finRange N).filter (fun i => f i)).length
  | 0, _ => rfl
  | N + 1, f => by
      unfold countFin
      rw [countFin_eq_filter_len (fun i : Fin N => f i.castSucc), List.finRange_succ_last,
        List.filter_append, List.length_append]
      have hmap : ((List.finRange N).map Fin.castSucc).filter (fun i => f i) =
          ((List.finRange N).filter (fun i => f i.castSucc)).map Fin.castSucc := by
        rw [List.filter_map]; rfl
      rw [hmap, List.length_map]; cases h : f (Fin.last N) <;> simp [boolNat, h]

private theorem foldl_snoc_inv {α β : Type} (step : List β → α → β) (P : Nat → β → Prop) :
    ∀ (gs : List α) (acc : List β),
      (∀ i (hi : i < acc.length), P i acc[i]) →
      (∀ j (hj : j < gs.length) (pref : List β), pref.length = acc.length + j →
        (∀ i (hi : i < pref.length), P i pref[i]) → P (acc.length + j) (step pref gs[j])) →
      let out := gs.foldl (fun a g => a ++ [step a g]) acc
      out.length = acc.length + gs.length ∧ ∀ i (hi : i < out.length), P i out[i]
  | [], acc, hacc, _ => ⟨by simp, hacc⟩
  | g :: gs, acc, hacc, hstep => by
      have h0 : P acc.length (step acc g) := by
        simpa using hstep 0 (Nat.zero_lt_succ _) acc (Nat.add_zero _) hacc
      let acc1 := acc ++ [step acc g]
      have hacc1 : ∀ i (hi : i < acc1.length), P i acc1[i] := fun i hi => by
        dsimp only [acc1] at hi ⊢
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < acc.length
        · rw [List.getElem_append_left hlt]; exact hacc i hlt
        · have heq : i = acc.length := by omega
          subst heq; rw [List.getElem_append_right (Nat.le_refl _)]; simpa using h0
      have hrec := foldl_snoc_inv step P gs acc1 hacc1 (fun j hj pref hlen hp => by
        dsimp only [acc1] at hlen ⊢
        rw [List.length_append, List.length_singleton] at hlen ⊢
        have h1 := hstep (j + 1) (Nat.succ_lt_succ hj) pref (by omega) hp
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1)
      simp only [List.foldl_cons, List.length_cons, acc1, List.length_append, List.length_nil] at hrec ⊢
      exact ⟨by omega, hrec.2⟩

private def bisGateAt {n d k : Nat} (C : BISCircuit n d k)
    (idx : Fin (2 * (d + 1) * n ^ k)) : AC0ParityLowerBound.AC0GateOp :=
  let N := n ^ k
  let wiredSrcs : Nat → Fin N → List Nat := fun f' g =>
    ((List.finRange N).filter (fun h => C.wire g h)).map (fun h => 2 * (f' * N + h.val) + 1)
  if hN : 0 < N then
    let f := idx.val / (2 * N)
    let g : Fin N := ⟨(idx.val % (2 * N)) / 2, by
      have := Nat.mod_lt idx.val (by omega : 0 < 2 * N); omega⟩
    if idx.val % 2 = 0 then
      match f with
      | 0 => .const false
      | f' + 1 => match C.kind g with | .neg => .orGate (wiredSrcs f' g) | _ => .const false
    else
      match f with
      | 0 => match C.kind g with
          | .constF | .orG | .majG | .modG _ => .const false
          | .constT | .neg | .andG => .const true
          | .input => .input (C.inputIdx g).val
      | f' + 1 => match C.kind g with
          | .constF => .const false | .constT => .const true | .input => .input (C.inputIdx g).val
          | .neg => .neg (2 * ((f' + 1) * N + g.val))
          | .andG => .andGate (wiredSrcs f' g) | .orG => .orGate (wiredSrcs f' g)
          | .modG 3 => .mod3 (wiredSrcs f' g) | _ => .const false
  else .const false

/-- Compiles a `BISCircuit n d k` into an `AC0ParityLowerBound.AC0Circuit` with `2 * (d + 1) * n ^ k` gates. -/
def compileBISToAC0Circuit {n d k : Nat} (C : BISCircuit n d k) : AC0ParityLowerBound.AC0Circuit :=
  { varCount := n, gates := List.ofFn (bisGateAt C), output := 2 * (d * n ^ k + C.output.val) + 1 }

/-- Correctness, well-formedness, depth, and size bounds for `compileBISToAC0Circuit` on `AC⁰[3]` circuits. -/
theorem compileBISToAC0Circuit_props {n d k : Nat} (hn : 0 < n) (C : BISCircuit n d k)
    (hMod3 : C.IsAC0Mod 3) :
    let A := compileBISToAC0Circuit C
    A.WellFormed ∧ A.varCount = n ∧ A.depth ≤ d ∧ A.gates.length = 2 * (d + 1) * n ^ k ∧
    ∀ x : AC0ParityLowerBound.Word, x.length = n →
      A.eval x = C.eval (fun i => OracleCircuit.lookup x i.val) := by
  intro A
  have hN : 0 < n ^ k := Nat.pow_pos hn
  have hLen : A.gates.length = 2 * (d + 1) * n ^ k := List.length_ofFn
  have hGateAt : ∀ (j : Nat) (hj : j < A.gates.length),
      A.gates[j] = bisGateAt C ⟨j, by rwa [hLen] at hj⟩ := fun j hj => by
    dsimp only [A, compileBISToAC0Circuit]; exact List.getElem_ofFn _
  have hOutLt : A.output < A.gates.length := by
    rw [hLen]; dsimp only [A, compileBISToAC0Circuit]
    have hmul : 2 * (d + 1) * n ^ k = 2 * (d * n ^ k) + 2 * n ^ k := by
      rw [Nat.mul_add 2 d 1, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
    have := C.output.isLt; omega
  have hSrcLt : ∀ (f' : Nat) (h : Fin (n ^ k)) (idx : Nat), f' + 1 ≤ idx / (2 * n ^ k) →
      2 * (f' * n ^ k + h.val) + 1 < idx := fun f' h idx hf => by
    have h1 : (f' + 1) * (2 * n ^ k) ≤ idx := by
      have := Nat.mul_le_mul_right (2 * n ^ k) hf; have hdm := Nat.div_add_mod idx (2 * n ^ k)
      rw [Nat.mul_comm] at hdm; omega
    have h2 : (f' + 1) * (2 * n ^ k) = 2 * (f' * n ^ k) + 2 * n ^ k := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_left_comm f' 2 (n ^ k)]
    have := h.isLt; omega
  have hSlotVal : ∀ (idx : Nat),
      2 * ((idx / (2 * n ^ k)) * n ^ k + (idx % (2 * n ^ k)) / 2) + idx % 2 = idx := fun idx => by
    have hdm := Nat.div_add_mod idx (2 * n ^ k)
    have h1 : (2 * n ^ k) * (idx / (2 * n ^ k)) = 2 * ((idx / (2 * n ^ k)) * n ^ k) := by
      rw [Nat.mul_comm (2 * n ^ k), Nat.mul_left_comm]
    have h2 : idx % (2 * n ^ k) % 2 = idx % 2 := by
      conv_rhs => rw [← hdm]
      rw [show 2 * n ^ k * (idx / (2 * n ^ k)) = 2 * (n ^ k * (idx / (2 * n ^ k))) by rw [Nat.mul_assoc],
        Nat.mul_add_mod]
    omega
  have hWf : A.WellFormed := ⟨hOutLt, fun i => by
    rw [hGateAt i.val i.isLt]; dsimp only [bisGateAt]; rw [dite_eq_left_of_eq_true (eq_true hN)]
    split
    · split
      · rfl
      · rename_i f' hf'; split
        · simp only [AC0ParityLowerBound.AC0GateOp.valid, List.all_map, List.all_eq_true,
            Function.comp_apply, decide_eq_true_eq]
          intro h _; exact hSrcLt f' h i.val (by omega)
        · rfl
    · split
      · cases C.kind _ <;> simp [AC0ParityLowerBound.AC0GateOp.valid, A, compileBISToAC0Circuit]
      · rename_i f' hf'; cases C.kind _ with
        | constF | constT | majG => rfl
        | input => simp [AC0ParityLowerBound.AC0GateOp.valid, A, compileBISToAC0Circuit]
        | neg =>
            simp only [AC0ParityLowerBound.AC0GateOp.valid, decide_eq_true_eq]
            have hEq := hSlotVal i.val; rw [hf'] at hEq
            conv_rhs => rw [← hEq]
            exact Nat.lt_add_of_pos_right (by omega)
        | andG | orG =>
            simp only [AC0ParityLowerBound.AC0GateOp.valid, List.all_map, List.all_eq_true,
              Function.comp_apply, decide_eq_true_eq]
            intro h _; exact hSrcLt f' h i.val (by omega)
        | modG m =>
            rcases m with _ | _ | _ | _ | m
            · rfl
            · rfl
            · rfl
            · simp only [AC0ParityLowerBound.AC0GateOp.valid, List.all_map, List.all_eq_true,
                Function.comp_apply, decide_eq_true_eq]
              intro h _; exact hSrcLt f' h i.val (by omega)
            · rfl⟩
  have hDepInv := foldl_snoc_inv AC0ParityLowerBound.ac0GateDepth (fun i dep => dep ≤ i / (2 * n ^ k)) A.gates []
    (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun j hj pref hplen hp => by
      simp only [List.length_nil, Nat.zero_add] at hplen ⊢
      have hFoldMax : ∀ (srcs : List Nat) (b acc : Nat), acc ≤ b → (∀ s ∈ srcs, pref.getD s 0 ≤ b) →
          srcs.foldl (fun a s => max a (pref.getD s 0)) acc ≤ b := fun srcs b => by
        induction srcs with
        | nil => intro acc ha _; exact ha
        | cons s ss ih =>
            intro acc ha hall
            exact ih _ (Nat.max_le.mpr ⟨ha, hall s (by simp)⟩) (fun t ht => hall t (by simp [ht]))
      have hSrcDep : ∀ (f' : Nat) (g : Fin (n ^ k)), f' + 1 = j / (2 * n ^ k) →
          ∀ s ∈ ((List.finRange (n ^ k)).filter (fun h => C.wire g h)).map
              (fun h => 2 * (f' * n ^ k + h.val) + 1),
            pref.getD s 0 ≤ f' := fun f' g hf s hs => by
        rcases List.mem_map.mp hs with ⟨h, _, rfl⟩
        have hslt : 2 * (f' * n ^ k + h.val) + 1 < pref.length := by
          rw [hplen]; exact hSrcLt f' h j (by omega)
        rw [List.getD_eq_getElem _ _ hslt]; have h1 := hp _ hslt
        have hdiv : (2 * (f' * n ^ k + h.val) + 1) / (2 * n ^ k) = f' := by
          have : 2 * (f' * n ^ k + h.val) + 1 = (2 * h.val + 1) + (2 * n ^ k) * f' := by
            rw [Nat.mul_add, Nat.mul_left_comm 2 f' (n ^ k), Nat.mul_comm f' (2 * n ^ k)]; omega
          rw [this, Nat.add_mul_div_left _ _ (by omega),
            Nat.div_eq_of_lt (by have := h.isLt; omega), Nat.zero_add]
        rwa [hdiv] at h1
      have hgLt : (j % (2 * n ^ k)) / 2 < n ^ k := by
        have := Nat.mod_lt j (by omega : 0 < 2 * n ^ k); omega
      rw [hGateAt j hj]; dsimp only [bisGateAt]; rw [dite_eq_left_of_eq_true (eq_true hN)]
      split
      · split
        · simp [AC0ParityLowerBound.ac0GateDepth]
        · rename_i f' hf'; split
          · simp only [AC0ParityLowerBound.ac0GateDepth]
            have := hFoldMax _ f' 0 (Nat.zero_le _)
              (hSrcDep f' ⟨(j % (2 * n ^ k)) / 2, hgLt⟩ hf'.symm)
            omega
          · simp [AC0ParityLowerBound.ac0GateDepth]
      · split
        · cases C.kind _ <;> simp [AC0ParityLowerBound.ac0GateDepth]
        · rename_i f' hf'; cases C.kind _ with
          | constF | constT | input | majG => simp [AC0ParityLowerBound.ac0GateDepth]
          | neg =>
              simp only [AC0ParityLowerBound.ac0GateDepth]
              have hslt : 2 * ((f' + 1) * n ^ k + (j % (2 * n ^ k)) / 2) < pref.length := by
                have hEq := hSlotVal j; rw [hf'] at hEq
                rw [hplen]; conv_rhs => rw [← hEq]
                exact Nat.lt_add_of_pos_right (by omega)
              rw [List.getD_eq_getElem _ _ hslt]; have h1 := hp _ hslt
              have hdiv : (2 * ((f' + 1) * n ^ k + (j % (2 * n ^ k)) / 2)) / (2 * n ^ k) = f' + 1 := by
                have : 2 * ((f' + 1) * n ^ k + (j % (2 * n ^ k)) / 2) =
                    2 * ((j % (2 * n ^ k)) / 2) + (2 * n ^ k) * (f' + 1) := by
                  rw [Nat.mul_add, Nat.mul_left_comm 2 (f' + 1) (n ^ k),
                    Nat.mul_comm (f' + 1) (2 * n ^ k), Nat.add_comm]
                rw [this, Nat.add_mul_div_left _ _ (by omega),
                  Nat.div_eq_of_lt (by have := Nat.mod_lt j (by omega : 0 < 2 * n ^ k); omega), Nat.zero_add]
              rw [hdiv] at h1; omega
          | andG | orG =>
              simp only [AC0ParityLowerBound.ac0GateDepth]
              have := hFoldMax _ f' 0 (Nat.zero_le _)
                (hSrcDep f' ⟨(j % (2 * n ^ k)) / 2, hgLt⟩ hf'.symm)
              omega
          | modG m =>
              rcases m with _ | _ | _ | _ | m
              · simp [AC0ParityLowerBound.ac0GateDepth]
              · simp [AC0ParityLowerBound.ac0GateDepth]
              · simp [AC0ParityLowerBound.ac0GateDepth]
              · simp only [AC0ParityLowerBound.ac0GateDepth]
                have := hFoldMax _ f' 0 (Nat.zero_le _)
                  (hSrcDep f' ⟨(j % (2 * n ^ k)) / 2, hgLt⟩ hf'.symm)
                omega
              · simp [AC0ParityLowerBound.ac0GateDepth])
  have hDep : A.depth ≤ d := by
    have hAllLe : ∀ (l : List Nat) (acc : Nat), acc ≤ d → (∀ x ∈ l, x ≤ d) → l.foldl max acc ≤ d := fun l => by
      induction l with
      | nil => intro acc ha _; exact ha
      | cons x xs ih =>
          intro acc ha hall
          exact ih _ (Nat.max_le.mpr ⟨ha, hall x (by simp)⟩) (fun y hy => hall y (by simp [hy]))
    apply hAllLe _ 0 (Nat.zero_le _); intro x hx
    unfold AC0ParityLowerBound.ac0Depths at hx
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    have h1 := hDepInv.2 i hi
    have h2 : i < 2 * (d + 1) * n ^ k := by
      rw [hDepInv.1, List.length_nil, Nat.zero_add, hLen] at hi; exact hi
    have hdiv : i / (2 * n ^ k) ≤ d := by
      have hlt : i < (d + 1) * (2 * n ^ k) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (d + 1) 2]; exact h2
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * n ^ k)).mpr hlt; omega
    omega
  refine ⟨hWf, rfl, hDep, hLen, fun x hx => ?_⟩
  let w : BitWord n := fun i => OracleCircuit.lookup x i.val
  let expVal : Nat → Bool := fun idx =>
    let f := idx / (2 * n ^ k)
    let g : Fin (n ^ k) := ⟨(idx % (2 * n ^ k)) / 2 % n ^ k, Nat.mod_lt _ hN⟩
    if idx % 2 = 0 then
      match f with
      | 0 => false
      | f' + 1 => match C.kind g with
          | .neg => finAnyBool (fun h => C.wire g h && C.evalFuel w f' h)
          | _ => false
    else C.evalFuel w f g
  have hEvalInv := foldl_snoc_inv (fun acc g => g.eval x acc) (fun i b => b = expVal i) A.gates []
    (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun j hj pref hplen hp => by
      simp only [List.length_nil, Nat.zero_add] at hplen ⊢
      have hgLt : (j % (2 * n ^ k)) / 2 < n ^ k := by
        have := Nat.mod_lt j (by omega : 0 < 2 * n ^ k); omega
      have hgEq : (⟨(j % (2 * n ^ k)) / 2 % n ^ k, Nat.mod_lt _ hN⟩ : Fin (n ^ k)) =
          ⟨(j % (2 * n ^ k)) / 2, hgLt⟩ := Fin.ext (Nat.mod_eq_of_lt hgLt)
      have hLk : ∀ (f' : Nat) (h : Fin (n ^ k)), f' + 1 = j / (2 * n ^ k) →
          OracleCircuit.lookup pref (2 * (f' * n ^ k + h.val) + 1) = C.evalFuel w f' h := fun f' h hf => by
        have hslt : 2 * (f' * n ^ k + h.val) + 1 < pref.length := by
          rw [hplen]; exact hSrcLt f' h j (by omega)
        unfold OracleCircuit.lookup; rw [List.getElem?_eq_getElem hslt, Option.getD_some, hp _ hslt]
        dsimp only [expVal]
        have hdiv : (2 * (f' * n ^ k + h.val) + 1) / (2 * n ^ k) = f' := by
          have : 2 * (f' * n ^ k + h.val) + 1 = (2 * h.val + 1) + (2 * n ^ k) * f' := by
            rw [Nat.mul_add, Nat.mul_left_comm 2 f' (n ^ k), Nat.mul_comm f' (2 * n ^ k)]; omega
          rw [this, Nat.add_mul_div_left _ _ (by omega),
            Nat.div_eq_of_lt (by have := h.isLt; omega), Nat.zero_add]
        have hmod : (2 * (f' * n ^ k + h.val) + 1) % (2 * n ^ k) = 2 * h.val + 1 := by
          have : 2 * (f' * n ^ k + h.val) + 1 = (2 * h.val + 1) + (2 * n ^ k) * f' := by
            rw [Nat.mul_add, Nat.mul_left_comm 2 f' (n ^ k), Nat.mul_comm f' (2 * n ^ k)]; omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := h.isLt; omega)]
        have hodd : (2 * (f' * n ^ k + h.val) + 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte, hdiv, hmod, show (2 * h.val + 1) / 2 = h.val by omega,
          Nat.mod_eq_of_lt h.isLt]
      have hBoolEq : ∀ a b : Bool, (a = true ↔ b = true) → a = b := fun a b h => by
        cases a <;> cases b <;> simp_all
      rw [hGateAt j hj]; dsimp only [bisGateAt, expVal]
      rw [dite_eq_left_of_eq_true (eq_true hN)]; simp only [hgEq]
      split
      · split
        · rfl
        · rename_i f' hf'
          cases hk : C.kind ⟨(j % (2 * n ^ k)) / 2, hgLt⟩ <;>
            simp only [AC0ParityLowerBound.AC0GateOp.eval]
          refine hBoolEq _ _ ?_
          simp only [List.any_map, List.any_eq_true, List.mem_filter, List.mem_finRange, true_and,
            Function.comp_apply, finAnyBool_iff, Bool.and_eq_true]
          exact ⟨fun ⟨h, hw, he⟩ => ⟨h, hw, by rwa [hLk f' h hf'.symm] at he⟩,
            fun ⟨h, hw, he⟩ => ⟨h, hw, by rwa [hLk f' h hf'.symm]⟩⟩
      · split
        · rename_i hf0; rw [hf0]; unfold BISCircuit.evalFuel
          cases C.kind ⟨(j % (2 * n ^ k)) / 2, hgLt⟩ <;> rfl
        · rename_i f' hf'; rw [hf']; have hM3 := hMod3 ⟨(j % (2 * n ^ k)) / 2, hgLt⟩
          unfold BISCircuit.evalFuel
          cases hk : C.kind ⟨(j % (2 * n ^ k)) / 2, hgLt⟩ with
          | constF | constT | input => rfl
          | neg =>
              simp only [AC0ParityLowerBound.AC0GateOp.eval]
              have hslt : 2 * ((f' + 1) * n ^ k + (j % (2 * n ^ k)) / 2) < pref.length := by
                have hEq := hSlotVal j; rw [hf'] at hEq
                rw [hplen]; conv_rhs => rw [← hEq]
                exact Nat.lt_add_of_pos_right (by omega)
              unfold OracleCircuit.lookup; rw [List.getElem?_eq_getElem hslt, Option.getD_some, hp _ hslt]
              dsimp only [expVal]
              have hdiv : (2 * ((f' + 1) * n ^ k + (j % (2 * n ^ k)) / 2)) / (2 * n ^ k) = f' + 1 := by
                have : 2 * ((f' + 1) * n ^ k + (j % (2 * n ^ k)) / 2) =
                    2 * ((j % (2 * n ^ k)) / 2) + (2 * n ^ k) * (f' + 1) := by
                  rw [Nat.mul_add, Nat.mul_left_comm 2 (f' + 1) (n ^ k),
                    Nat.mul_comm (f' + 1) (2 * n ^ k), Nat.add_comm]
                rw [this, Nat.add_mul_div_left _ _ (by omega),
                  Nat.div_eq_of_lt (by omega), Nat.zero_add]
              have hmod : (2 * ((f' + 1) * n ^ k + (j % (2 * n ^ k)) / 2)) % (2 * n ^ k) =
                  2 * ((j % (2 * n ^ k)) / 2) := by
                have : 2 * ((f' + 1) * n ^ k + (j % (2 * n ^ k)) / 2) =
                    2 * ((j % (2 * n ^ k)) / 2) + (2 * n ^ k) * (f' + 1) := by
                  rw [Nat.mul_add, Nat.mul_left_comm 2 (f' + 1) (n ^ k),
                    Nat.mul_comm (f' + 1) (2 * n ^ k), Nat.add_comm]
                rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              simp only [Nat.mul_mod_right, ↓reduceIte, hdiv, hmod,
                show 2 * ((j % (2 * n ^ k)) / 2) / 2 = (j % (2 * n ^ k)) / 2 by omega,
                Nat.mod_eq_of_lt hgLt, hk]
          | andG =>
              simp only [AC0ParityLowerBound.AC0GateOp.eval]; refine hBoolEq _ _ ?_
              simp only [List.all_map, List.all_eq_true, List.mem_filter, List.mem_finRange, true_and,
                Function.comp_apply, finAllBool_iff, Bool.or_eq_true, Bool.not_eq_true']
              constructor
              · intro h h'; cases hw : C.wire ⟨(j % (2 * n ^ k)) / 2, hgLt⟩ h'
                · exact Or.inl rfl
                · right; rw [← hLk f' h' hf'.symm]; exact h h' hw
              · intro h h' hw; rw [hLk f' h' hf'.symm]; rcases h h' with hwf | he
                · rw [hwf] at hw; exact Bool.noConfusion hw
                · exact he
          | orG =>
              simp only [AC0ParityLowerBound.AC0GateOp.eval]; refine hBoolEq _ _ ?_
              simp only [List.any_map, List.any_eq_true, List.mem_filter, List.mem_finRange, true_and,
                Function.comp_apply, finAnyBool_iff, Bool.and_eq_true]
              exact ⟨fun ⟨h, hw, he⟩ => ⟨h, hw, by rwa [hLk f' h hf'.symm] at he⟩,
                fun ⟨h, hw, he⟩ => ⟨h, hw, by rwa [hLk f' h hf'.symm]⟩⟩
          | majG => simp [hk] at hM3
          | modG m' =>
              simp only [hk] at hM3; subst hM3; simp only [AC0ParityLowerBound.AC0GateOp.eval]
              rw [List.filter_map, List.length_map, List.filter_filter, countFin_eq_filter_len]
              have hflt : (List.finRange (n ^ k)).filter
                  (fun a => (OracleCircuit.lookup pref ∘ fun h : Fin (n ^ k) =>
                    2 * (f' * n ^ k + h.val) + 1) a && C.wire ⟨(j % (2 * n ^ k)) / 2, hgLt⟩ a) =
                  (List.finRange (n ^ k)).filter
                    (fun i => C.wire ⟨(j % (2 * n ^ k)) / 2, hgLt⟩ i && C.evalFuel w f' i) :=
                List.filter_congr fun h _ => by
                  simp only [Function.comp_apply, hLk f' h hf'.symm, Bool.and_comm]
              rw [hflt])
  unfold AC0ParityLowerBound.AC0Circuit.eval AC0ParityLowerBound.ac0EvalGates
  have hout : A.output < (A.gates.foldl (fun acc g => acc ++ [g.eval x acc]) []).length := by
    rw [hEvalInv.1, List.length_nil, Nat.zero_add]; exact hOutLt
  unfold OracleCircuit.lookup; rw [List.getElem?_eq_getElem hout, Option.getD_some, hEvalInv.2 A.output hout]
  dsimp only [A, compileBISToAC0Circuit, expVal]
  have hdiv : (2 * (d * n ^ k + C.output.val) + 1) / (2 * n ^ k) = d := by
    have : 2 * (d * n ^ k + C.output.val) + 1 = (2 * C.output.val + 1) + (2 * n ^ k) * d := by
      rw [Nat.mul_add, Nat.mul_left_comm 2 d (n ^ k), Nat.mul_comm d (2 * n ^ k)]; omega
    rw [this, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (by have := C.output.isLt; omega), Nat.zero_add]
  have hmod : (2 * (d * n ^ k + C.output.val) + 1) % (2 * n ^ k) = 2 * C.output.val + 1 := by
    have : 2 * (d * n ^ k + C.output.val) + 1 = (2 * C.output.val + 1) + (2 * n ^ k) * d := by
      rw [Nat.mul_add, Nat.mul_left_comm 2 d (n ^ k), Nat.mul_comm d (2 * n ^ k)]; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := C.output.isLt; omega)]
  have hodd : (2 * (d * n ^ k + C.output.val) + 1) % 2 ≠ 0 := by omega
  simp only [hodd, ↓reduceIte, hdiv, hmod, show (2 * C.output.val + 1) / 2 = C.output.val by omega,
    Nat.mod_eq_of_lt C.output.isLt]; rfl

/-- Exact agreement between `parityWordLang` on `BitWord x.length` and `AC0ParityLowerBound.parityWord x`. -/
theorem parityWordLang_eq_parityWord (x : AC0ParityLowerBound.Word) :
    parityWordLang x.length (fun i => OracleCircuit.lookup x i.val) = AC0ParityLowerBound.parityWord x := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
      rw [AC0ParityLowerBound.parityWord_cons, ← ih]
      unfold parityWordLang; rw [countFin_eq_filter_len, countFin_eq_filter_len]
      have hsplit : ((List.finRange (xs.length + 1)).filter
          (fun i => OracleCircuit.lookup (b :: xs) i.val)).length =
          boolNat b + ((List.finRange xs.length).filter (fun i => OracleCircuit.lookup xs i.val)).length := by
        rw [List.finRange_succ, List.filter_cons, List.filter_map]
        have h0 : OracleCircuit.lookup (b :: xs) (0 : Fin (xs.length + 1)).val = b := rfl
        have htl : (List.finRange xs.length).filter
            ((fun i : Fin (xs.length + 1) => OracleCircuit.lookup (b :: xs) i.val) ∘ Fin.succ) =
            (List.finRange xs.length).filter (fun i => OracleCircuit.lookup xs i.val) :=
          List.filter_congr fun i _ => rfl
        rw [h0, htl]; cases b <;> simp [boolNat, List.length_map, Nat.add_comm]
      rw [List.length_cons, hsplit]; cases b <;> simp only [boolNat]
      · simp
      · cases h : (((List.finRange xs.length).filter (fun i => OracleCircuit.lookup xs i.val)).length % 2) with
        | zero => simp [Nat.add_mod, h]
        | succ r =>
            have hr : r = 0 := by
              have := Nat.mod_lt ((List.finRange xs.length).filter
                (fun i => OracleCircuit.lookup xs i.val)).length (by decide : 0 < 2)
              omega
            subst hr; simp [Nat.add_mod, h]

/-- Unconditional separation: `PARITY ∉ DLOGTIME-uniform AC⁰[3]` (Razborov–Smolensky transfer). -/
theorem parityWordLang_not_in_dlogtimeAC0Mod3 : ¬ InDlogtimeAC0Mod 3 parityWordLang := by
  rintro ⟨d, k, C, _, hM3, hEv⟩
  let A : Nat → AC0ParityLowerBound.AC0Circuit := fun n =>
    if hn : 2 ≤ n then compileBISToAC0Circuit (C n hn)
    else if n = 0 then { varCount := 0, gates := [.const false], output := 0 }
    else { varCount := 1, gates := [.input 0], output := 0 }
  refine AC0ParityLowerBound.parity_not_in_AC0 d (2 * (d + 1) + 1) k A ?_ ?_ ?_ ?_ ?_
  · intro n; dsimp only [A]; by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceDIte]; exact (compileBISToAC0Circuit_props (by omega) (C n hn) (hM3 n hn)).1
    · simp only [hn, ↓reduceDIte]
      split <;> exact ⟨by decide, fun ⟨v, hv⟩ => by
        cases v with | zero => rfl | succ _ => exfalso; exact Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le _)) hv⟩
  · intro n; dsimp only [A]; by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceDIte]; exact (compileBISToAC0Circuit_props (by omega) (C n hn) (hM3 n hn)).2.1
    · simp only [hn, ↓reduceDIte]; split <;> dsimp <;> omega
  · intro n; dsimp only [A]; by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceDIte]; exact (compileBISToAC0Circuit_props (by omega) (C n hn) (hM3 n hn)).2.2.1
    · simp only [hn, ↓reduceDIte]; split <;> exact Nat.zero_le _
  · intro n; dsimp only [A]; by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceDIte]; rw [(compileBISToAC0Circuit_props (by omega) (C n hn) (hM3 n hn)).2.2.2.1]
      exact Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (by omega) k)
    · simp only [hn, ↓reduceDIte]; split <;>
        (simp only [List.length_singleton]
         exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))))
  · intro n x hx; have hxl : x.length = n := (ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hx
    dsimp only [A]; by_cases hn : 2 ≤ n
    · simp only [hn, ↓reduceDIte]
      rw [(compileBISToAC0Circuit_props (by omega) (C n hn) (hM3 n hn)).2.2.2.2 x hxl, hEv n hn]
      subst hxl; exact parityWordLang_eq_parityWord x
    · simp only [hn, ↓reduceDIte]; cases x with
      | nil =>
          simp [hxl.symm, AC0ParityLowerBound.AC0Circuit.eval, AC0ParityLowerBound.ac0EvalGates,
            AC0ParityLowerBound.AC0GateOp.eval, OracleCircuit.lookup]
      | cons b xs =>
          have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simp at hxl; omega)
          subst hnil
          simp [hxl.symm, AC0ParityLowerBound.AC0Circuit.eval, AC0ParityLowerBound.ac0EvalGates,
            AC0ParityLowerBound.AC0GateOp.eval, OracleCircuit.lookup, AC0ParityLowerBound.parityWord]

/-- Unconditional separation: `PARITY ∉ DLOGTIME-uniform AC⁰`. -/
theorem parityWordLang_not_in_dlogtimeAC0 : ¬ InDlogtimeAC0 parityWordLang := by
  rintro ⟨d, k, C, hU, hAC0, hEv⟩
  refine parityWordLang_not_in_dlogtimeAC0Mod3 ⟨d, k, C, hU, fun n hn g => ?_, hEv⟩
  have hg := hAC0 n hn g
  cases hk : (C n hn).kind g <;> simp [hk] at hg ⊢

/-- Unconditional separation: `PARITY ∉ FO[<, Bit]` (direct BIS90 transfer from `AC0ParityLowerBound`). -/
theorem parityWordLang_not_in_foBit : ¬ InFOBit parityWordLang :=
  fun h => parityWordLang_not_in_dlogtimeAC0 (foBit_subset_dlogtimeAC0 h)

/-- Strict separation: `FO[<, Bit] ⊊ FOM` (equivalently `DLOGTIME-uniform AC⁰ ⊊ TC⁰`). -/
theorem foBit_strict_subset_foM : (∀ L, InFOBit L → InFOM L) ∧ ∃ L, InFOM L ∧ ¬ InFOBit L :=
  ⟨fun _ h => foBit_subset_foM h, parityWordLang, parityWordLang_in_foM, parityWordLang_not_in_foBit⟩

/-- Strict separation: `FO[<, Bit] ⊊ FO + MOD_2` (equivalently `DLOGTIME-uniform AC⁰ ⊊ AC⁰[2]`). -/
theorem foBit_strict_subset_foMod2 : (∀ L, InFOBit L → InFOMod 2 L) ∧ ∃ L, InFOMod 2 L ∧ ¬ InFOBit L :=
  ⟨fun _ h => foBit_subset_foMod h, parityWordLang, parityWordLang_in_foMod2, parityWordLang_not_in_foBit⟩

/-- Razborov–Smolensky separation in BIS90 descriptive form: `FO + MOD_2 ⊈ FO + MOD_3`. -/
theorem foMod2_not_subset_foMod3 : ∃ L, InFOMod 2 L ∧ ¬ InFOMod 3 L :=
  ⟨parityWordLang, parityWordLang_in_foMod2,
    fun h => parityWordLang_not_in_dlogtimeAC0Mod3 (foMod_subset_dlogtimeAC0Mod h)⟩

/-! ## Section 2: Non-Vacuity Witnesses and `FO[<]` vs. `FO[<, Bit]` Sharpness -/

/-- Non-vacuity language `ALL_ONES`: all input bits are `true`. -/
def allOnesLang : WordLang := fun _ w => finAllBool w

/-- Non-vacuity language `EXISTS_ADJ_11`: two adjacent positions `x, x + 1` both hold `true`. -/
def existsAdj11Lang : WordLang := fun n w =>
  finAnyBool (fun x : Fin n => finAnyBool (fun y : Fin n => decide (x.val + 1 = y.val) && w x && w y))

/-- Non-vacuity language `MAJ`: strictly more than half of the input bits are `true`. -/
def majWordLang : WordLang := fun n w => decide (n + 1 ≤ 2 * countFin w)

/-- Sharpness language `EVEN_LEN`: the word length `n` is even (`n % 2 = 0`). -/
def evenLenLang : WordLang := fun n _ => decide (n % 2 = 0)

/-- Explicit `FO[<, Bit]` witness for `ALL_ONES`. -/
theorem allOnesLang_in_foBit : InFOBit allOnesLang :=
  ⟨.all (.input ⟨0, Nat.zero_lt_one⟩), fun _ _ w => by simp [evalFO, allOnesLang, snocEnv]⟩

/-- Explicit `FO[<, Bit]` witness for `EXISTS_ADJ_11`. -/
theorem existsAdj11Lang_in_foBit : InFOBit existsAdj11Lang := by
  let x0 : Fin 2 := ⟨0, by decide⟩; let y1 : Fin 2 := ⟨1, by decide⟩
  rcases (((foSucc_def x0 y1).and ((FODef.input x0).and (FODef.input y1))).ex.ex) with ⟨φ, hφ⟩
  refine ⟨φ, fun n _ w => ?_⟩
  have hiff := hφ n w (emptyEnv n); dsimp only at hiff
  cases hv : evalFO w (emptyEnv n) φ <;> cases hl : existsAdj11Lang n w
  · rfl
  · unfold existsAdj11Lang at hl; rw [finAnyBool_iff] at hl; rcases hl with ⟨x, hx⟩
    rw [finAnyBool_iff] at hx; rcases hx with ⟨y, hy⟩; simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
    exact absurd (hiff.mpr ⟨x, y, by simpa [x0, y1, snocEnv] using hy.1.1,
      by simpa [x0, snocEnv] using hy.1.2, by simpa [y1, snocEnv] using hy.2⟩) (by rw [hv]; decide)
  · rcases hiff.mp hv with ⟨x, y, hs, hwx, hwy⟩
    simp only [x0, y1, snocEnv, Nat.zero_lt_one, Nat.lt_irrefl, ↓reduceDIte] at hs hwx hwy
    have : existsAdj11Lang n w = true :=
      (finAnyBool_iff _).mpr ⟨x, (finAnyBool_iff _).mpr ⟨y, by simp [hs, hwx, hwy]⟩⟩
    rw [hl] at this; exact Bool.noConfusion this
  · rfl

/-- Explicit `FOM` witness for `MAJ`. -/
theorem majWordLang_in_foM : InFOM majWordLang := by
  refine ⟨.maj 1 (.input ⟨0, Nat.zero_lt_one⟩), fun n _ w => ?_⟩
  simp only [evalFOM, majWordLang, countTuples, Nat.pow_one]
  have hCast : ∀ {A B : Nat} (h : A = B) (f : Nat → Bool),
      ((List.finRange A).filter (fun x => f x.val)).length =
      ((List.finRange B).filter (fun x => f x.val)).length := fun h _ => by subst h; rfl
  have hC : countFin (fun idx : Fin (n ^ 1) =>
      w (appendEnv (emptyEnv n) (decodeTuple idx) ⟨0, Nat.zero_lt_one⟩)) = countFin w := by
    rw [countFin_eq_filter_len, countFin_eq_filter_len]
    let fNat : Nat → Bool := fun x => if hx : x < n then w ⟨x, hx⟩ else false
    have h1 : ((List.finRange (n ^ 1)).filter (fun idx =>
        w (appendEnv (emptyEnv n) (decodeTuple idx) ⟨0, Nat.zero_lt_one⟩))).length =
        ((List.finRange (n ^ 1)).filter (fun idx => fNat idx.val)).length := by
      congr 1; refine List.filter_congr fun idx _ => ?_
      have hlt : idx.val < n := Nat.lt_of_lt_of_le idx.isLt (Nat.le_of_eq (Nat.pow_one n))
      simp only [fNat, hlt, ↓reduceDIte, appendEnv, Nat.not_lt_zero]
      congr 1; apply Fin.ext; unfold decodeTuple decodeTupleVal; simp
    have h2 : ((List.finRange n).filter (fun x => fNat x.val)).length =
        ((List.finRange n).filter (fun x => w x)).length := by
      congr 1; refine List.filter_congr fun x _ => by simp [fNat, x.isLt]
    rw [h1, hCast (Nat.pow_one n) fNat, h2]
  rw [hC]

/-- Explicit `FO[<, Bit]` witness for `EVEN_LEN` (`n % 2 = 0 ↔ bitPred (n - 1) 0 = true`). -/
theorem evenLenLang_in_foBit : InFOBit evenLenLang := by
  let x0 : Fin 2 := ⟨0, by decide⟩; let z1 : Fin 2 := ⟨1, by decide⟩
  rcases (((foMax_def (k := 2) x0).and ((foZero_def (k := 2) z1).and (FODef.bit x0 z1))).ex.ex) with ⟨φ, hφ⟩
  refine ⟨φ, fun n hn w => ?_⟩
  have hiff := hφ n w (emptyEnv n); dsimp only at hiff
  cases hv : evalFO w (emptyEnv n) φ <;> cases hl : evenLenLang n w
  · rfl
  · have hev : n % 2 = 0 := of_decide_eq_true hl
    have h1 : evalFO w (emptyEnv n) φ = true := hiff.mpr ⟨⟨n - 1, by omega⟩, ⟨0, by omega⟩,
      by simp [x0, snocEnv]; omega, by simp [z1, snocEnv], by simp [x0, z1, snocEnv, bitPred]; omega⟩
    rw [hv] at h1; exact Bool.noConfusion h1
  · rcases hiff.mp hv with ⟨mx, z, hmx, hz, hb⟩
    simp only [x0, z1, snocEnv, Nat.zero_lt_one, Nat.lt_irrefl, ↓reduceDIte] at hmx hz hb
    rw [hz] at hb; unfold bitPred at hb; simp at hb
    have : evenLenLang n w = true := by unfold evenLenLang; simp; omega
    rw [hl] at this; exact Bool.noConfusion this
  · rfl

/-- Order-only first-order logic `FO[<]` without the `Bit` predicate. -/
inductive FOOrderForm : Nat → Type where
  | input {k : Nat} (x : Fin k) : FOOrderForm k
  | eq {k : Nat} (x y : Fin k) : FOOrderForm k
  | lt {k : Nat} (x y : Fin k) : FOOrderForm k
  | const {k : Nat} (b : Bool) : FOOrderForm k
  | not {k : Nat} (φ : FOOrderForm k) : FOOrderForm k
  | and {k : Nat} (φ ψ : FOOrderForm k) : FOOrderForm k
  | or {k : Nat} (φ ψ : FOOrderForm k) : FOOrderForm k
  | ex {k : Nat} (φ : FOOrderForm (k + 1)) : FOOrderForm k
  | all {k : Nat} (φ : FOOrderForm (k + 1)) : FOOrderForm k

/-- Semantic evaluation of an `FO[<]` formula over a finite binary word `w : BitWord n`. -/
def evalFOOrder {n k : Nat} (w : BitWord n) (env : Fin k → Fin n) : FOOrderForm k → Bool
  | .input x => w (env x)
  | .eq x y => decide (env x = env y)
  | .lt x y => decide ((env x).val < (env y).val)
  | .const b => b
  | .not φ => !(evalFOOrder w env φ)
  | .and φ ψ => evalFOOrder w env φ && evalFOOrder w env ψ
  | .or φ ψ => evalFOOrder w env φ || evalFOOrder w env ψ
  | .ex φ => finAnyBool (fun v : Fin n => evalFOOrder w (snocEnv env v) φ)
  | .all φ => finAllBool (fun v : Fin n => evalFOOrder w (snocEnv env v) φ)

/-- Quantifier depth of an `FO[<]` formula. -/
def FOOrderForm.qdepth : {k : Nat} → FOOrderForm k → Nat
  | _, .input _ | _, .eq _ _ | _, .lt _ _ | _, .const _ => 0
  | _, .not φ => φ.qdepth
  | _, .and φ ψ | _, .or φ ψ => max φ.qdepth ψ.qdepth
  | _, .ex φ | _, .all φ => φ.qdepth + 1

/-- Embeds `FO[<]` syntactically into `FO[<, Bit]`. -/
def FOOrderForm.toFO : {k : Nat} → FOOrderForm k → FOForm k
  | _, .input x => .input x | _, .eq x y => .eq x y | _, .lt x y => .lt x y
  | _, .const b => .const b | _, .not φ => .not φ.toFO
  | _, .and φ ψ => .and φ.toFO ψ.toFO | _, .or φ ψ => .or φ.toFO ψ.toFO
  | _, .ex φ => .ex φ.toFO | _, .all φ => .all φ.toFO

/-- Languages definable in order-only first-order logic `FO[<]`. -/
def InFOOrder (L : WordLang) : Prop :=
  ∃ φ : FOOrderForm 0, ∀ (n : Nat), 2 ≤ n → ∀ w : BitWord n, evalFOOrder w (emptyEnv n) φ = L n w

/-- Every `FO[<]` language is in `FO[<, Bit]`. -/
theorem foOrder_subset_foBit {L : WordLang} (h : InFOOrder L) : InFOBit L := by
  have heq : ∀ {n k : Nat} (w : BitWord n) (env : Fin k → Fin n) (φ : FOOrderForm k),
      evalFO w env φ.toFO = evalFOOrder w env φ := by
    intro n k w env φ; induction φ with
    | input _ | eq _ _ | lt _ _ | const _ => rfl
    | not _ ih => simp [FOOrderForm.toFO, evalFO, evalFOOrder, ih]
    | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [FOOrderForm.toFO, evalFO, evalFOOrder, ih1, ih2]
    | ex _ ih | all _ ih =>
        simp only [FOOrderForm.toFO, evalFO, evalFOOrder]; congr 1; funext v; exact ih _
  rcases h with ⟨φ, hφ⟩; exact ⟨φ.toFO, fun n hn w => (heq w (emptyEnv n) φ).trans (hφ n hn w)⟩

private def clipEq (B a b : Nat) : Prop := (a < B → b = a) ∧ (b < B → a = b)

private def padPt {n k : Nat} (env : Fin k → Fin n) (i : Fin (k + 2)) : Nat :=
  if h0 : i.val = 0 then 0 else if hk : i.val ≤ k then (env ⟨i.val - 1, by omega⟩).val + 1 else n + 1

private def OrdMatch (r : Nat) {n₁ n₂ k : Nat} (e₁ : Fin k → Fin n₁) (e₂ : Fin k → Fin n₂) : Prop :=
  ∀ a b : Fin (k + 2), (padPt e₁ a ≤ padPt e₁ b ↔ padPt e₂ a ≤ padPt e₂ b) ∧
    (padPt e₁ a ≤ padPt e₁ b → clipEq (2 ^ r) (padPt e₁ b - padPt e₁ a) (padPt e₂ b - padPt e₂ a))

private theorem ordMatch_forth {r n₁ n₂ k : Nat} {e₁ : Fin k → Fin n₁} {e₂ : Fin k → Fin n₂}
    (hm : OrdMatch (r + 1) e₁ e₂) (v₁ : Fin n₁) :
    ∃ v₂ : Fin n₂, OrdMatch r (snocEnv e₁ v₁) (snocEnv e₂ v₂) := by
  let p₁ := v₁.val + 1
  have hExMax : ∀ (m : Nat) (f : Fin (m + 1) → Nat) (target : Nat), f ⟨0, Nat.zero_lt_succ m⟩ ≤ target →
      ∃ i : Fin (m + 1), f i ≤ target ∧ ∀ j, f j ≤ target → f j ≤ f i := fun m f target h0 => by
    induction m with
    | zero =>
        exact ⟨⟨0, by decide⟩, h0, fun j _ => by
          have : j = ⟨0, by decide⟩ := Fin.ext (by omega)
          rw [this]⟩
    | succ m ih =>
        rcases ih (fun i => f i.castSucc) h0 with ⟨i, hi, hmax⟩
        by_cases hl : f (Fin.last (m + 1)) ≤ target
        · by_cases hgt : f i.castSucc ≤ f (Fin.last (m + 1))
          · refine ⟨Fin.last (m + 1), hl, fun j hj => ?_⟩
            by_cases hjL : j.val < m + 1
            · exact Nat.le_trans (hmax ⟨j.val, hjL⟩ (by simpa using hj)) hgt
            · have : j = Fin.last (m + 1) := Fin.ext (by simp [Fin.last]; have := j.isLt; omega)
              rw [this]
          · refine ⟨i.castSucc, hi, fun j hj => ?_⟩
            by_cases hjL : j.val < m + 1
            · exact hmax ⟨j.val, hjL⟩ (by simpa using hj)
            · have : j = Fin.last (m + 1) := Fin.ext (by simp [Fin.last]; have := j.isLt; omega)
              rw [this]; omega
        · refine ⟨i.castSucc, hi, fun j hj => ?_⟩
          by_cases hjL : j.val < m + 1
          · exact hmax ⟨j.val, hjL⟩ (by simpa using hj)
          · exfalso
            have : j = Fin.last (m + 1) := Fin.ext (by simp [Fin.last]; have := j.isLt; omega)
            rw [this] at hj; exact hl hj
  have hExMin : ∀ (m : Nat) (f : Fin (m + 1) → Nat) (target : Nat), target ≤ f (Fin.last m) →
      ∃ i : Fin (m + 1), target ≤ f i ∧ ∀ j, target ≤ f j → f i ≤ f j := fun m f target hL => by
    induction m with
    | zero =>
        exact ⟨⟨0, by decide⟩, hL, fun j _ => by
          have : j = ⟨0, by decide⟩ := Fin.ext (by omega)
          rw [this]⟩
    | succ m ih =>
        rcases ih (fun i => f i.succ) (by simpa [Fin.last] using hL) with ⟨i, hi, hmin⟩
        by_cases h0 : target ≤ f 0
        · by_cases hlt : f 0 ≤ f i.succ
          · refine ⟨0, h0, fun j hj => ?_⟩
            cases j using Fin.cases with
            | zero => exact Nat.le_refl _
            | succ j' => exact Nat.le_trans hlt (hmin j' hj)
          · refine ⟨i.succ, hi, fun j hj => ?_⟩
            cases j using Fin.cases with | zero => omega | succ j' => exact hmin j' hj
        · refine ⟨i.succ, hi, fun j hj => ?_⟩
          cases j using Fin.cases with | zero => exact absurd hj h0 | succ j' => exact hmin j' hj
  rcases hExMax (k + 1) (padPt e₁) p₁ (by simp [padPt]) with ⟨aL, hLle, hLmax⟩
  rcases hExMin (k + 1) (padPt e₁) p₁ (by simp [padPt]; omega) with ⟨aR, hRge, hRmin⟩
  have hLR1 : padPt e₁ aL ≤ padPt e₁ aR := Nat.le_trans hLle hRge
  have hLR2 : padPt e₂ aL ≤ padPt e₂ aR := (hm aL aR).1.mp hLR1
  have hLRc := (hm aL aR).2 hLR1
  let B := 2 ^ r; have hBpos : 0 < B := Nat.pow_pos (by decide)
  have h2B : 2 ^ (r + 1) = 2 * B := by rw [Nat.pow_succ, Nat.mul_comm]
  let p₂ := if p₁ - padPt e₁ aL < B then padPt e₂ aL + (p₁ - padPt e₁ aL)
            else if padPt e₁ aR - p₁ < B then padPt e₂ aR - (padPt e₁ aR - p₁)
            else padPt e₂ aL + B
  have hp2Bounds : padPt e₂ aL ≤ p₂ ∧ p₂ ≤ padPt e₂ aR ∧
      clipEq B (p₁ - padPt e₁ aL) (p₂ - padPt e₂ aL) ∧ clipEq B (padPt e₁ aR - p₁) (padPt e₂ aR - p₂) := by
    dsimp only [clipEq] at hLRc ⊢; rw [h2B] at hLRc
    by_cases h1 : p₁ - padPt e₁ aL < B
    · have hp2eq : p₂ = padPt e₂ aL + (p₁ - padPt e₁ aL) := by dsimp only [p₂]; simp [h1]
      rw [hp2eq]
      have hleR : padPt e₂ aL + (p₁ - padPt e₁ aL) ≤ padPt e₂ aR := by
        by_cases hlt : padPt e₂ aR - padPt e₂ aL < 2 * B
        · have := hLRc.2 hlt; omega
        · omega
      refine ⟨by omega, hleR, ⟨fun h => by omega, fun h => by omega⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
      · have := hLRc.1 (by omega); omega
      · have := hLRc.2 (by omega); omega
    · by_cases h2 : padPt e₁ aR - p₁ < B
      · have hp2eq : p₂ = padPt e₂ aR - (padPt e₁ aR - p₁) := by dsimp only [p₂]; simp [h1, h2]
        rw [hp2eq]
        have hgeL : padPt e₂ aL ≤ padPt e₂ aR - (padPt e₁ aR - p₁) := by
          by_cases hlt : padPt e₂ aR - padPt e₂ aL < 2 * B
          · have := hLRc.2 hlt; omega
          · omega
        refine ⟨hgeL, by omega, ⟨fun h => absurd h h1, fun h => ?_⟩, ⟨fun h => by omega, fun h => by omega⟩⟩
        have := hLRc.2 (by omega); omega
      · have hp2eq : p₂ = padPt e₂ aL + B := by dsimp only [p₂]; simp [h1, h2]
        rw [hp2eq]
        have h2ge : 2 * B ≤ padPt e₂ aR - padPt e₂ aL := by
          by_contra hlt; have := hLRc.2 (by omega); omega
        refine ⟨by omega, by omega, ⟨fun h => absurd h h1, fun h => by omega⟩,
          ⟨fun h => absurd h h2, fun h => by omega⟩⟩
  have hp2Pos : 1 ≤ p₂ := by
    by_cases heq : p₁ = padPt e₁ aL
    · have h0lt : padPt e₁ 0 < padPt e₁ aL := by rw [← heq]; dsimp only [p₁]; simp [padPt]
      have h0le2 := (hm 0 aL).1.mp (Nat.le_of_lt h0lt)
      have h0ne2 : padPt e₂ 0 ≠ padPt e₂ aL := fun h => by
        have := (hm aL 0).1.mpr (Nat.le_of_eq h.symm); omega
      have : padPt e₂ 0 = 0 := by simp [padPt]
      omega
    · have hlt : padPt e₂ aL < p₂ := by
        have h := hp2Bounds.2.2.1.2; by_contra hle; have h0 := h (by omega); omega
      exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hlt
  have hp2Lt : p₂ ≤ n₂ := by
    by_cases heq : p₁ = padPt e₁ aR
    · have hRlt : padPt e₁ aR < padPt e₁ (Fin.last (k + 1)) := by
        rw [← heq]; dsimp only [p₁]; simp [padPt, Fin.last]
      have hRle2 := (hm aR (Fin.last (k + 1))).1.mp (Nat.le_of_lt hRlt)
      have hRne2 : padPt e₂ aR ≠ padPt e₂ (Fin.last (k + 1)) := fun h => by
        have := (hm (Fin.last (k + 1)) aR).1.mpr (Nat.le_of_eq h.symm); omega
      have : padPt e₂ (Fin.last (k + 1)) = n₂ + 1 := by simp [padPt, Fin.last]
      omega
    · have hlt : p₂ < padPt e₂ aR := by
        have h := hp2Bounds.2.2.2.2; by_contra hle; have h0 := h (by omega); omega
      have hR1le : padPt e₁ aR ≤ padPt e₁ (Fin.last (k + 1)) := by
        unfold padPt; simp only [Fin.val_last, show k + 1 ≠ 0 by omega, show ¬ (k + 1 ≤ k) by omega, ↓reduceDIte]
        by_cases h0 : aR.val = 0
        · simp [h0]
        · by_cases hk : aR.val ≤ k
          · simp only [h0, hk, ↓reduceDIte]; have := (e₁ ⟨aR.val - 1, by omega⟩).isLt; omega
          · simp [h0, hk]
      have hlast : padPt e₂ aR ≤ n₂ + 1 := by
        have := (hm aR (Fin.last (k + 1))).1.mp hR1le; simpa [padPt, Fin.last] using this
      omega
  let v₂ : Fin n₂ := ⟨p₂ - 1, by omega⟩
  refine ⟨v₂, fun a b => ?_⟩
  let toOld : ∀ (i : Fin (k + 3)), i.val ≠ k + 1 → Fin (k + 2) := fun i hi =>
    if hlt : i.val ≤ k then ⟨i.val, by omega⟩ else Fin.last (k + 1)
  have hPadEq : ∀ {m : Nat} (e : Fin k → Fin m) (v : Fin m) (i : Fin (k + 3)),
      padPt (snocEnv e v) i = if hi : i.val = k + 1 then v.val + 1 else padPt e (toOld i hi) := fun e v i => by
    unfold padPt toOld; by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases hk : i.val ≤ k
      · simp [h0, hk, show i.val ≠ k + 1 by omega, show i.val ≤ k + 1 by omega, snocEnv,
          show i.val - 1 < k by omega]
      · by_cases heq : i.val = k + 1
        · simp [heq, snocEnv]
        · have : ¬ (i.val ≤ k + 1) := by have := i.isLt; omega
          simp [h0, hk, heq, this, Fin.last]
  have hNewPt : ∀ (c : Fin (k + 2)),
      ((padPt e₁ c ≤ p₁ ↔ padPt e₂ c ≤ p₂) ∧ (padPt e₁ c ≤ p₁ → clipEq B (p₁ - padPt e₁ c) (p₂ - padPt e₂ c))) ∧
      ((p₁ ≤ padPt e₁ c ↔ p₂ ≤ padPt e₂ c) ∧ (p₁ ≤ padPt e₁ c → clipEq B (padPt e₁ c - p₁) (padPt e₂ c - p₂))) :=
    fun c => by
      by_cases hcL : padPt e₁ c ≤ p₁
      · have h1 := hLmax c hcL; have h2 := (hm c aL).1.mp h1; have h3 := (hm c aL).2 h1
        rw [h2B] at h3; have h4 := hp2Bounds.2.2.1
        refine ⟨⟨⟨fun _ => Nat.le_trans h2 hp2Bounds.1, fun _ => hcL⟩, fun _ => ⟨fun h => ?_, fun h => ?_⟩⟩,
          ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩⟩
        · have := h3.1 (by omega); have := h4.1 (by omega); omega
        · have := h3.2 (by omega); have := h4.2 (by omega); omega
        · have hEq : padPt e₁ c = padPt e₁ aL := by omega
          have hEq2 : padPt e₂ c = padPt e₂ aL := by have := h3.1 (by omega); omega
          have : p₂ = padPt e₂ aL := by have := h4.1 (by omega); omega
          omega
        · have hEq : padPt e₂ c = padPt e₂ aL ∧ p₂ = padPt e₂ aL := by omega
          have := h3.2 (by omega); have := h4.2 (by omega); omega
        · have := h3.1 (by omega); have := h4.1 (by omega); exact ⟨fun _ => by omega, fun _ => by omega⟩
      · have hcR : p₁ ≤ padPt e₁ c := by omega
        have h1 := hRmin c hcR; have h2 := (hm aR c).1.mp h1; have h3 := (hm aR c).2 h1
        rw [h2B] at h3; have h4 := hp2Bounds.2.2.2
        have h2gt : p₂ < padPt e₂ c := by
          by_contra hle; have hEq : padPt e₂ c = padPt e₂ aR ∧ p₂ = padPt e₂ aR := by omega
          have := h3.2 (by omega); have := h4.2 (by omega); omega
        refine ⟨⟨⟨fun h => absurd h hcL, fun h => by omega⟩, fun h => absurd h hcL⟩,
          ⟨⟨fun _ => Nat.le_of_lt h2gt, fun _ => hcR⟩, fun _ => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
        · have := h3.1 (by omega); have := h4.1 (by omega); omega
        · have := h3.2 (by omega); have := h4.2 (by omega); omega
  rw [hPadEq e₁ v₁ a, hPadEq e₁ v₁ b, hPadEq e₂ v₂ a, hPadEq e₂ v₂ b]
  have hv2eq : v₂.val + 1 = p₂ := by dsimp only [v₂]; omega
  by_cases ha : a.val = k + 1 <;> by_cases hb : b.val = k + 1
  · simp [ha, hb, clipEq]
  · simp only [ha, hb, ↓reduceDIte, hv2eq]; exact (hNewPt (toOld b hb)).2
  · simp only [ha, hb, ↓reduceDIte, hv2eq]; exact (hNewPt (toOld a ha)).1
  · simp only [ha, hb, ↓reduceDIte]
    have ⟨h1, h2⟩ := hm (toOld a ha) (toOld b hb)
    exact ⟨h1, fun hle => ⟨fun h => (h2 hle).1 (by rw [h2B]; omega),
      fun h => (h2 hle).2 (by rw [h2B]; omega)⟩⟩

private theorem ordMatch_symm {r n₁ n₂ k : Nat} {e₁ : Fin k → Fin n₁} {e₂ : Fin k → Fin n₂}
    (hm : OrdMatch r e₁ e₂) : OrdMatch r e₂ e₁ := fun a b =>
  ⟨(hm a b).1.symm, fun h => let ⟨h1, h2⟩ := (hm a b).2 ((hm a b).1.mpr h); ⟨h2, h1⟩⟩

private theorem ef_evalFOOrder : ∀ {k : Nat} (φ : FOOrderForm k) {n₁ n₂ : Nat}
    (e₁ : Fin k → Fin n₁) (e₂ : Fin k → Fin n₂), OrdMatch φ.qdepth e₁ e₂ →
    evalFOOrder (fun _ => false) e₁ φ = evalFOOrder (fun _ => false) e₂ φ
  | _, .input _, _, _, _, _, _ => rfl
  | _, .const _, _, _, _, _, _ => rfl
  | k, .eq x y, _, _, e₁, e₂, hm => by
      have h1 := (hm ⟨x.val + 1, by omega⟩ ⟨y.val + 1, by omega⟩).1
      have h2 := (hm ⟨y.val + 1, by omega⟩ ⟨x.val + 1, by omega⟩).1
      simp only [padPt, show x.val + 1 ≠ 0 by omega, show y.val + 1 ≠ 0 by omega,
        show x.val + 1 ≤ k by omega, show y.val + 1 ≤ k by omega, Nat.add_sub_cancel, ↓reduceDIte] at h1 h2
      have hx : (⟨x.val, x.isLt⟩ : Fin k) = x := rfl
      have hy : (⟨y.val, y.isLt⟩ : Fin k) = y := rfl
      simp only [hx, hy] at h1 h2
      simp only [evalFOOrder, Fin.ext_iff]; by_cases hxy : (e₁ x).val = (e₁ y).val
      · have : (e₂ x).val = (e₂ y).val := by omega
        simp [hxy, this]
      · have : (e₂ x).val ≠ (e₂ y).val := by omega
        simp [hxy, this]
  | k, .lt x y, _, _, e₁, e₂, hm => by
      have h2 := (hm ⟨y.val + 1, by omega⟩ ⟨x.val + 1, by omega⟩).1
      simp only [padPt, show x.val + 1 ≠ 0 by omega, show y.val + 1 ≠ 0 by omega,
        show x.val + 1 ≤ k by omega, show y.val + 1 ≤ k by omega, Nat.add_sub_cancel, ↓reduceDIte] at h2
      have hx : (⟨x.val, x.isLt⟩ : Fin k) = x := rfl
      have hy : (⟨y.val, y.isLt⟩ : Fin k) = y := rfl
      simp only [hx, hy] at h2
      simp only [evalFOOrder]; by_cases hxy : (e₁ x).val < (e₁ y).val
      · have : (e₂ x).val < (e₂ y).val := by omega
        simp [hxy, this]
      · have : ¬ ((e₂ x).val < (e₂ y).val) := by omega
        simp [hxy, this]
  | _, .not φ, _, _, e₁, e₂, hm => by simp [evalFOOrder, ef_evalFOOrder φ e₁ e₂ hm]
  | _, .and φ ψ, _, _, e₁, e₂, hm => by
      have hMono : ∀ r₁ r₂, r₁ ≤ r₂ → OrdMatch r₂ e₁ e₂ → OrdMatch r₁ e₁ e₂ := fun r₁ r₂ hr h a b =>
        ⟨(h a b).1, fun hle =>
          ⟨fun h1 => ((h a b).2 hle).1 (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hr)),
           fun h1 => ((h a b).2 hle).2 (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hr))⟩⟩
      simp [evalFOOrder, ef_evalFOOrder φ e₁ e₂ (hMono _ _ (Nat.le_max_left _ _) hm),
        ef_evalFOOrder ψ e₁ e₂ (hMono _ _ (Nat.le_max_right _ _) hm)]
  | _, .or φ ψ, _, _, e₁, e₂, hm => by
      have hMono : ∀ r₁ r₂, r₁ ≤ r₂ → OrdMatch r₂ e₁ e₂ → OrdMatch r₁ e₁ e₂ := fun r₁ r₂ hr h a b =>
        ⟨(h a b).1, fun hle =>
          ⟨fun h1 => ((h a b).2 hle).1 (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hr)),
           fun h1 => ((h a b).2 hle).2 (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hr))⟩⟩
      simp [evalFOOrder, ef_evalFOOrder φ e₁ e₂ (hMono _ _ (Nat.le_max_left _ _) hm),
        ef_evalFOOrder ψ e₁ e₂ (hMono _ _ (Nat.le_max_right _ _) hm)]
  | _, .ex φ, _, _, e₁, e₂, hm => by
      simp only [evalFOOrder]; cases h1 : finAnyBool (fun v => evalFOOrder (fun _ => false) (snocEnv e₁ v) φ)
      · symm; apply Bool.eq_false_iff.mpr; intro h2
        rcases (finAnyBool_iff _).mp h2 with ⟨v₂, hv₂⟩
        rcases ordMatch_forth (ordMatch_symm hm) v₂ with ⟨v₁, hm'⟩
        have hv1 : evalFOOrder (fun _ => false) (snocEnv e₁ v₁) φ = true := by
          rw [ef_evalFOOrder φ _ _ (ordMatch_symm hm')]; exact hv₂
        have := (finAnyBool_iff (fun v => evalFOOrder (fun _ => false) (snocEnv e₁ v) φ)).mpr ⟨v₁, hv1⟩
        rw [h1] at this; exact Bool.noConfusion this
      · rcases (finAnyBool_iff _).mp h1 with ⟨v₁, hv₁⟩
        rcases ordMatch_forth hm v₁ with ⟨v₂, hm'⟩
        symm; exact (finAnyBool_iff _).mpr ⟨v₂, by rw [← ef_evalFOOrder φ _ _ hm']; exact hv₁⟩
  | _, .all φ, _, _, e₁, e₂, hm => by
      simp only [evalFOOrder]; cases h1 : finAllBool (fun v => evalFOOrder (fun _ => false) (snocEnv e₁ v) φ)
      · symm; apply Bool.eq_false_iff.mpr; intro h2
        have hall2 := (finAllBool_iff _).mp h2
        have hall1 : ∀ v₁, evalFOOrder (fun _ => false) (snocEnv e₁ v₁) φ = true := fun v₁ => by
          rcases ordMatch_forth hm v₁ with ⟨v₂, hm'⟩
          rw [ef_evalFOOrder φ _ _ hm']; exact hall2 v₂
        have := (finAllBool_iff (fun v => evalFOOrder (fun _ => false) (snocEnv e₁ v) φ)).mpr hall1
        rw [h1] at this; exact Bool.noConfusion this
      · have hall1 := (finAllBool_iff _).mp h1
        symm; refine (finAllBool_iff _).mpr fun v₂ => ?_
        rcases ordMatch_forth (ordMatch_symm hm) v₂ with ⟨v₁, hm'⟩
        rw [← ef_evalFOOrder φ _ _ (ordMatch_symm hm')]; exact hall1 v₁

/-- Ehrenfeucht–Fraïssé separation: `EVEN_LEN` is not definable in order-only `FO[<]`. -/
theorem evenLenLang_not_in_foOrder : ¬ InFOOrder evenLenLang := by
  rintro ⟨φ, hφ⟩
  let r := max 1 φ.qdepth; let n₁ := 2 ^ r; let n₂ := 2 ^ r + 1
  have hge2 : 2 ≤ n₁ := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _); omega
  have hMatch : OrdMatch φ.qdepth (emptyEnv n₁) (emptyEnv n₂) := fun a b => by
    have hr : 2 ^ φ.qdepth ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    have ha : a.val = 0 ∨ a.val = 1 := by omega
    have hb : b.val = 0 ∨ b.val = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      (simp [padPt, ha, hb, clipEq, n₁, n₂]; try omega)
  have heq := ef_evalFOOrder φ (emptyEnv n₁) (emptyEnv n₂) hMatch
  rw [hφ n₁ hge2, hφ n₂ (by omega)] at heq
  have hpow2 : 2 ^ r = 2 * 2 ^ (r - 1) := by
    have hr1 : 1 ≤ r := Nat.le_max_left _ _
    conv_lhs => rw [show r = (r - 1) + 1 by omega]
    rw [Nat.pow_succ, Nat.mul_comm]
  have h1 : evenLenLang n₁ (fun _ => false) = true := by
    unfold evenLenLang; simp only [decide_eq_true_eq, n₁]; omega
  have h2 : evenLenLang n₂ (fun _ => false) = false := by
    unfold evenLenLang; simp only [decide_eq_false_iff_not, n₂]; omega
  rw [h1, h2] at heq; exact Bool.noConfusion heq

/-- Strict sharpness of the `Bit` predicate: `FO[<] ⊊ FO[<, Bit]`. -/
theorem foOrder_strict_subset_foBit : (∀ L, InFOOrder L → InFOBit L) ∧ ∃ L, InFOBit L ∧ ¬ InFOOrder L :=
  ⟨fun _ h => foOrder_subset_foBit h, evenLenLang, evenLenLang_in_foBit, evenLenLang_not_in_foOrder⟩

/-! ## Section 3: Bridges to `TC⁰`, `ACC⁰`, Formula Balancing, and Grand Barrier Synthesis -/

/-- **Bridge 2 (`ThresholdAndNaturalProofsFrontier`):** unites BIS90's `DLOGTIME-uniform TC⁰ = FOM`
characterization and `FO[<, Bit] ⊊ FOM` separation with the repository's depth-2 unit-weight `TC⁰`
`PARITY` witness and the Razborov–Rudich natural-proofs barrier for discrepancy. -/
theorem bis90_foM_threshold_frontier_bridge (S : Nat → Nat) (hS : ∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) :
    (∀ L, InDlogtimeTC0 L ↔ InFOM L) ∧
    (InFOM parityWordLang ∧ ¬ InFOBit parityWordLang) ∧
    (ThresholdAndNaturalProofsFrontier.InTC0 AC0ParityLowerBound.parityWord ∧
      ¬ ThresholdAndNaturalProofsFrontier.InAC0_3 AC0ParityLowerBound.parityWord) ∧
    (NaturalProofsBarrier.LargeDensity ThresholdAndNaturalProofsFrontier.highDiscrepancyProp (fun _ => 2) ∧
      NaturalProofsBarrier.UsefulAgainstBitSize
        ThresholdAndNaturalProofsFrontier.highDiscrepancyProp (fun m => m + m / 4)) := by
  have hbar := ThresholdAndNaturalProofsFrontier.discrepancy_razborov_rudich_barrier S hS
  exact ⟨bis90_dlogtimeTC0_iff_foM, ⟨parityWordLang_in_foM, parityWordLang_not_in_foBit⟩,
    ⟨ThresholdAndNaturalProofsFrontier.parity_in_TC0, ThresholdAndNaturalProofsFrontier.parity_not_in_AC0_3⟩,
    ⟨hbar.1, hbar.2.1⟩⟩

/-- **Bridge 3 (`WilliamsACC0Bridge`):** unites BIS90's `DLOGTIME-uniform AC⁰[m] = FO + MOD_m`
equivalence and `FO + MOD_2 ⊈ FO + MOD_3` separation with the `SYM⁺` / `PTF` degree-monomial barrier
governing Williams' `ACC⁰` satisfiability-to-lower-bound framework. -/
theorem bis90_foMod_williams_acc0_bridge (n : Nat) :
    (∀ m L, InDlogtimeAC0Mod m L ↔ InFOMod m L) ∧
    (InFOMod 2 parityWordLang ∧ ¬ InFOMod 3 parityWordLang) ∧
    ((WilliamsACC0Bridge.majMajParity n).level1.length ≤ n + 1 ∧
      ∀ x : AC0ParityLowerBound.Word, x.length = n →
        (WilliamsACC0Bridge.majMajParity n).eval x = AC0ParityLowerBound.parityWord x) ∧
    (∀ P : WilliamsACC0Bridge.IntPTF n,
      (∀ x : AC0ParityLowerBound.Word, x.length = n →
        P.evalMask (WilliamsPolynomialMethod.wordToMask x) = (WilliamsACC0Bridge.majMajParity n).eval x) →
      n ≤ P.deg) :=
  ⟨bis90_dlogtimeAC0Mod_iff_foMod,
    ⟨parityWordLang_in_foMod2, fun h => parityWordLang_not_in_dlogtimeAC0Mod3 (foMod_subset_dlogtimeAC0Mod h)⟩,
    WilliamsACC0Bridge.majMajParity_eval n, WilliamsACC0Bridge.parity_ptf_requires_degree_n n⟩

/-- **Bridge 4 (`BasisFormulaBalancing`):** unites BIS90's `NC¹` / `S₅` branching-program reduction
(`O(log n)` depth, `≤ 4^d` `S₅` length, `FO[<, Bit]`-definable `L_EC`) with dyadic formula balancing
over arbitrary finite Boolean bases `B` (`O(log |φ|)` depth, polynomial size, exact semantic preservation). -/
theorem bis90_nc1_formula_balancing_bridge {B : PNP.GeneralFregeRobustness.ConnectiveSig}
    (φ : PNP.GeneralFregeRobustness.BasisForm B) :
    (∀ {L : WordLang}, InDlogtimeNC1 L →
      ∃ (k pk : Nat) (dFn : Nat → Nat) (C : (n : Nat) → 2 ≤ n → NC1Circuit n (dFn n) k),
        (∃ c c0, ∀ n, 2 ≤ n → dFn n ≤ c * bitLen n + c0) ∧
        FOArithDef (fun n args => extendedConnPath (pk := pk) C n args = true) ∧
        ∀ n (_ : 2 ≤ n) (σ : Perm5), σ.Is5Cycle →
          ∃ bp : S5BranchingProgram n, bp.length ≤ 4 ^ dFn n ∧
            ∀ w : BitWord n, evalS5BP bp w = if L n w then σ else Perm5.id) ∧
    ((BasisFormulaBalancing.dyadicToBForm φ).bDepth ≤ (12 + 3 * B.maxArity) * Nat.log2 φ.formSize ∧
      (BasisFormulaBalancing.dyadicToBForm φ).bSize ≤ 40 * 3 ^ B.maxArity * φ.formSize ^ (8 + 2 * B.maxArity) ∧
      ∀ ρ : Nat → Bool, (BasisFormulaBalancing.dyadicToBForm φ).bEval ρ = φ.eval ρ) :=
  ⟨fun h => let ⟨k, pk, dFn, C, hlog, _, _, hec, hbp⟩ := bis90_nc1_reduces_to_s5_word_product h
     ⟨k, pk, dFn, C, hlog, hec, hbp⟩,
   ⟨(BasisFormulaBalancing.dyadicToBForm_bounds φ).1, (BasisFormulaBalancing.dyadicToBForm_bounds φ).2,
     fun ρ => BasisFormulaBalancing.bEval_dyadicToBForm ρ φ⟩⟩

/-- **Bridge 5 (`GrandBarrierSynthesis`):** embeds the BIS90 uniform descriptive-circuit hierarchy
within `NC¹` alongside the repository's unconditional separation and barrier synthesis. -/
theorem bis90_grand_barrier_synthesis_bridge :
    ((∀ L, InDlogtimeAC0 L ↔ InFOBit L) ∧
      (∀ L, InDlogtimeTC0 L ↔ InFOM L) ∧
      (∀ m L, InDlogtimeAC0Mod m L ↔ InFOMod m L) ∧
      ((∀ L, InFOOrder L → InFOBit L) ∧ ∃ L, InFOBit L ∧ ¬ InFOOrder L) ∧
      ((∀ L, InFOBit L → InFOM L) ∧ ∃ L, InFOM L ∧ ¬ InFOBit L)) ∧
    (¬ ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang ∧
      ∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) := by
  have hgs := GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  exact ⟨⟨bis90_dlogtimeAC0_iff_foBit, bis90_dlogtimeTC0_iff_foM, bis90_dlogtimeAC0Mod_iff_foMod,
    foOrder_strict_subset_foBit, foBit_strict_subset_foM⟩, ⟨hgs.2.1, hgs.1⟩⟩

/-! ## Section 4: Capstone Atlas Theorem -/

/-- **Capstone Atlas — Barrington–Immerman–Straubing (1990) Uniformity Within `NC¹`:**
consolidates all flagship equivalences, strict descriptive separations, `S₅` branching-program
reductions, non-vacuity witnesses, and cross-frontier bridges into one self-contained theorem. -/
theorem bis90_uniformity_within_nc1_grand_atlas :
    -- (1) Immerman–BIS arithmetic completeness (`Bit ∈ DLOGTIME`; `PLUS`, `TIMES ∈ FO[<, Bit]`):
    ((∀ {k : Nat} (a b : Fin k), InDlogtimePred (fun _ args => bitPred (args a).val (args b).val)) ∧
      (∀ {k : Nat} (x y z : Fin k), FOArithDef (fun _ env => (env x).val + (env y).val = (env z).val)) ∧
      (∀ {k : Nat} (x y z : Fin k), FOArithDef (fun _ env => (env x).val * (env y).val = (env z).val))) ∧
    -- (2) BIS90 Flagship Theorems 1 & 2 (`AC⁰ = FO[<, Bit]`, `TC⁰ = FOM`, `AC⁰[m] = FO + MOD_m`):
    ((∀ L, InDlogtimeAC0 L ↔ InFOBit L) ∧
      (∀ L, InDlogtimeTC0 L ↔ InFOM L) ∧
      (∀ m L, InDlogtimeAC0Mod m L ↔ InFOMod m L)) ∧
    -- (3) Strict separations (`FO[<] ⊊ FO[<, Bit] ⊊ FOM`, `FO[<, Bit] ⊊ FO + MOD_2`, `MOD_2 ⊈ MOD_3`):
    (((∀ L, InFOOrder L → InFOBit L) ∧ ∃ L, InFOBit L ∧ ¬ InFOOrder L) ∧
      ((∀ L, InFOBit L → InFOM L) ∧ ∃ L, InFOM L ∧ ¬ InFOBit L) ∧
      ((∀ L, InFOBit L → InFOMod 2 L) ∧ ∃ L, InFOMod 2 L ∧ ¬ InFOBit L) ∧
      (∃ L, InFOMod 2 L ∧ ¬ InFOMod 3 L)) ∧
    -- (4) BIS90 Flagship Theorem 3 (`S₅` non-solvable commutator & `NC¹ → FO[<, Bit]`-uniform `S₅` BP):
    ((Perm5.alpha5.Is5Cycle ∧ Perm5.beta5.Is5Cycle ∧ (Perm5.commutator Perm5.alpha5 Perm5.beta5).Is5Cycle) ∧
      ∀ {L : WordLang}, InDlogtimeNC1 L →
        ∃ (k pk : Nat) (dFn : Nat → Nat) (C : (n : Nat) → 2 ≤ n → NC1Circuit n (dFn n) k),
          (∃ c c0, ∀ n, 2 ≤ n → dFn n ≤ c * bitLen n + c0) ∧
          FOArithDef (fun n args => extendedConnPath (pk := pk) C n args = true) ∧
          ∀ n (_ : 2 ≤ n) (σ : Perm5), σ.Is5Cycle →
            ∃ bp : S5BranchingProgram n, bp.length ≤ 4 ^ dFn n ∧
              ∀ w : BitWord n, evalS5BP bp w = if L n w then σ else Perm5.id) ∧
    -- (5) Concrete non-vacuity witnesses (`ALL_ONES`, `EXISTS_ADJ_11`, `EVEN_LEN`, `MAJ`, `PARITY`):
    (InFOBit allOnesLang ∧ InFOBit existsAdj11Lang ∧ InFOBit evenLenLang ∧
      InFOM majWordLang ∧ InFOM parityWordLang ∧ InFOMod 2 parityWordLang ∧ ¬ InFOBit parityWordLang) :=
  ⟨⟨fun a b => bitPred_inDlogtime a b, fun x y z => foPlus_def x y z, fun x y z => foTimes_def x y z⟩,
   ⟨bis90_dlogtimeAC0_iff_foBit, bis90_dlogtimeTC0_iff_foM, bis90_dlogtimeAC0Mod_iff_foMod⟩,
   ⟨foOrder_strict_subset_foBit, foBit_strict_subset_foM, foBit_strict_subset_foMod2, foMod2_not_subset_foMod3⟩,
   ⟨Perm5.s5_commutator_is5Cycle, fun h =>
     let ⟨k, pk, dFn, C, hlog, _, _, hec, hbp⟩ := bis90_nc1_reduces_to_s5_word_product h
     ⟨k, pk, dFn, C, hlog, hec, hbp⟩⟩,
   ⟨allOnesLang_in_foBit, existsAdj11Lang_in_foBit, evenLenLang_in_foBit,
     majWordLang_in_foM, parityWordLang_in_foM, parityWordLang_in_foMod2, parityWordLang_not_in_foBit⟩⟩

end PNP.UniformityWithinNC1BIS90Atlas
