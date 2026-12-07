/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BellantoniCookSafeRecCore
import PNP.PV1BoundedArithmetic
import PNP.HeytingFPBinaryBridge
import PNP.BussS12Witnessing

/-!
# Bellantoni–Cook (1992) & Leivant (1994) Machine-Free Characterization of Polynomial Time (`FP`)

This module completes the bidirectional equivalence between Bellantoni and Cook's (1992) tiered
function algebra `BC` of safe recursion on notation, Leivant's (1994) ramified word recurrence
`RamifiedRec`, Cook's Cobham function algebra `PV₁`, Buss's `S¹₂` / `IS¹₂` `Σ₁ᵇ`-definable
functions, and physical clocked 3-symbol `BinaryMachine` transducers (`BMPolyTimeFn`).

## Main Results

1. **Soundness: `BC → Cobham PV₁ → Physical BinaryMachine FP` (`Section 1`):**
   - Compiles every `f : BCFunc m n` constructively into an explicit unrelativized Cobham function
     `bcToPV1 f : PV1Func false (m + n)` using `pv1EnvBC f` (`PNP.BellantoniCookSafeRecCore`) to
     discharge the `lrn` size bound, proving exact pointwise semantic agreement
     (`evalPV1Pure_bcToPV1`, `evalPV1Pure_bcNormalToPV1`) with zero `Classical.choice`.
   - Connects `encodeWordBC` / `decodeWordBC` to `encodeWordNZ` / `decodeWordNZ` and compiles every
     `BC`-definable word function into a physical clocked `BinaryMachine` transducer
     (`bc_computable_in_bm_fp`).

2. **Algebraic Completeness: Bellantoni–Cook Simulation Lemma `PV₁ → BC` (`Section 2`):**
   - Constructs for every `g : PV1Func false k` an explicit polynomial pad specification
     `simPadPoly g : PolyBound` and a safe-input simulator `simPV1 g : BCFunc 1 k`, proving
     `simPV1_spec`: whenever `(simPadPoly g).eval (maxBitLen ys) ≤ bitLen w`,
     `evalBC (simPV1 g) (vec1BC w) ys = evalPV1Pure g ys` (`[propext, Quot.sound]`).
   - Pairs `simPV1 g` with the pure-normal pad builder `polyPadBC k (simPadPoly g)` (built with
     zero smash primitive!) to obtain `pv1ToBC g : BCFunc k 0` (`evalBC_pv1ToBC`), establishing
     `inBCNatFunc_iff_inPV1NatFunc` and `inBCFunc_iff_inPV1Func`.

3. **Machine Completeness: Direct `BinaryMachine → BC` Simulation & `BC = FP` (`Section 3`):**
   - Formalizes a blank-invariant base-4 half-tape encoding (`encSymBM`, `encHalfBM`), fixed-width
     configuration packing (`packCfgBM`), pure-`BC` single-transition simulation (`bcTickBM p`),
     input encoding (`bcInitCfgBM`), base-4 reset-on-blank output decoding (`bcDecodeTapeBM`), and
     the full safe-recursion transducer simulator `bcSimulatesBM p c d : BCFunc 1 0`.
   - Proves `bcSimulatesBM_boundedRun_eq`, `bcSimulatesBM_evalTransducer_eq`, `bm_fp_imp_inBCFunc`,
     and the exact three-way equivalence **`bellantoni_cook_fp_equivalence`**:
     `InBCFunc F ↔ InPV1Func F ↔ BMPolyTimeFn F`.

4. **Leivant (1994) Tiered Word Recurrence & Implicit-Complexity Grand Synthesis (`Section 4`):**
   - Formalizes Leivant's two-tier word recurrence algebra `RamifiedRec m n` natively over
     `Word := List Bool` with zero explicit bounds, clocks, or smash operations (`evalRamified`).
   - Constructs choice-free bidirectional compilers `ramifiedToBC` (`evalBC_ramifiedToBC`) and
     `bcToRamified` (`evalRamified_bcToRamified`), proving `inRamifiedRec_iff_inBCFunc`.
   - Proves equivalence with `IS¹₂` and `S¹₂` `Σ₁ᵇ`-witnessable word functions
     (`inPV1Func_iff_is12Sigma1bWitnessableFn`, `inPV1Func_iff_s12Sigma1bWitnessableFn`) and
     bundles the five-way characterization plus impredicative exponential separation in
     **`bellantoni_cook_leivant_grand_synthesis`**.
-/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace PNP.BellantoniCookFPCharacterization

open PNP.PV1BoundedArithmetic
open PNP.BellantoniCookSafeRecCore
open PNP.WindowCollapseAndMetaComplexity hiding Word
open PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge
open PNP.BussS12Witnessing hiding Word bitLen_div_two_pow

/-- Binary word alias (`List Bool`) shared across all complexity characterizations. -/
abbrev Word := PNP.BellantoniCookSafeRecCore.Word

/-! ## Section 1: Soundness — `BC → Cobham PV₁` (`bcToPV1`) & `BC → BinaryMachine FP` -/

/-- Parity test `y % 2 = 0` inside `PV1Func false 3` (`1` when `2 * (ys 0 / 2) = ys 0`, else `0`). -/
def isEvenFirstPV1 : PV1Func false 3 :=
  .comp .eqB (vec2 (.comp .s0 (fun _ => .comp .half (fun _ => .proj 0))) (.proj 0))

/-- Exact evaluation of `isEvenFirstPV1` on `ys : Fin 3 → Nat`. -/
theorem evalPV1Pure_isEvenFirstPV1 (ys : Fin 3 → Nat) :
    evalPV1Pure isEvenFirstPV1 ys = if ys 0 % 2 = 0 then 1 else 0 := by
  simp only [isEvenFirstPV1, evalPV1Pure_comp, evalPV1Pure_eqB, evalPV1Pure_s0, evalPV1Pure_half,
    evalPV1Pure_proj, vec2_zero, vec2_one]
  rcases Decidable.em (ys 0 % 2 = 0) with hev | hodd
  · have heq : 2 * (ys 0 / 2) = ys 0 := by omega
    simp only [hev, heq, ↓reduceIte]
  · have hne : 2 * (ys 0 / 2) ≠ ys 0 := by omega
    simp only [hodd, hne, ↓reduceIte]

/-- Argument router mapping `.lrn` step context `(cur, prev, x₁..xₘ, y₁..yₙ)` in `Fin (m + n + 2)`
to `(cur / 2, x₁..xₘ ; prev, y₁..yₙ)` in `Fin ((m + 1) + (n + 1))`. -/
def bcStepArgsPV1 (m n : Nat) (idx : Fin ((m + 1) + (n + 1))) : PV1Func false (m + n + 2) :=
  if h0 : idx.val = 0 then
    .comp .half (fun _ => .proj 0)
  else if hm : idx.val < m + 1 then
    .proj ⟨idx.val + 1, by omega⟩
  else if hp : idx.val = m + 1 then
    .proj ⟨1, by omega⟩
  else
    .proj ⟨idx.val, by have := idx.isLt; omega⟩

private theorem evalPV1Pure_bcStepArgsPV1 {m n : Nat} (cur prev : Nat)
    (xs : Fin m → Nat) (ys : Fin n → Nat) (idx : Fin ((m + 1) + (n + 1))) :
    evalPV1Pure (bcStepArgsPV1 m n idx) (consEnv cur (consEnv prev (appendEnv xs ys))) =
      appendEnv (consEnv (cur / 2) xs) (consEnv prev ys) idx := by
  rcases idx with ⟨iv, hiv⟩
  dsimp only [bcStepArgsPV1]
  rcases Decidable.em (iv = 0) with h0 | h0
  · subst h0
    simp only [↓reduceDIte, evalPV1Pure_comp, evalPV1Pure_half, evalPV1Pure_proj]
    simp only [appendEnv, Nat.zero_lt_succ, ↓reduceDIte]
    rfl
  · simp only [h0, ↓reduceDIte]
    rcases Decidable.em (iv < m + 1) with hm | hm
    · simp only [hm, ↓reduceDIte, evalPV1Pure_proj]
      cases iv with
      | zero => exact absurd rfl h0
      | succ a =>
          have ha : a < m := by omega
          change appendEnv xs ys ⟨a, by omega⟩ =
            appendEnv (consEnv (cur / 2) xs) (consEnv prev ys) ⟨a + 1, hiv⟩
          simp only [appendEnv, ha, hm, ↓reduceDIte]
          rfl
    · simp only [hm, ↓reduceDIte]
      rcases Decidable.em (iv = m + 1) with hp | hp
      · subst hp
        simp only [↓reduceDIte, evalPV1Pure_proj, appendEnv, hm, Nat.sub_self]
        rfl
      · simp only [hp, ↓reduceDIte, evalPV1Pure_proj]
        have hgt : m + 2 ≤ iv := by omega
        set j := iv - (m + 2)
        have hj : j < n := by omega
        have hfin2 : (⟨iv, by omega⟩ : Fin (m + n + 2)) =
            (⟨m + j, by omega⟩ : Fin (m + n)).succ.succ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [hfin2, consEnv_succ, consEnv_succ, appendEnv_right xs ys ⟨j, hj⟩]
        have hnlt : ¬(iv < m + 1) := hm
        simp only [appendEnv, hnlt, ↓reduceDIte]
        have hsub : iv - (m + 1) = j + 1 := by omega
        change ys ⟨j, hj⟩ = consEnv prev ys ⟨iv - (m + 1), by omega⟩
        have hfin : (⟨iv - (m + 1), by omega⟩ : Fin (n + 1)) = (⟨j, hj⟩ : Fin n).succ :=
          Fin.ext hsub
        rw [hfin, consEnv_succ]

/-- Constructive compiler from Bellantoni–Cook `BCFunc m n` into pure Cobham `PV1Func false (m + n)`,
bounding `.safeRec` via Theorem 1's combined polynomial bit-length envelope `pv1EnvBC`. -/
def bcToPV1 : ∀ {m n : Nat}, BCFunc m n → PV1Func false (m + n)
  | _, _, .zeroBC => .zero 0
  | m, n, .projNormal i => .proj ⟨i.val, by have := i.isLt; omega⟩
  | m, n, .projSafe j => .proj ⟨m + j.val, by have := j.isLt; omega⟩
  | _, _, .s0Safe => .s0
  | _, _, .s1Safe => .s1
  | _, _, .predSafe => .half
  | _, _, .condSafe => .comp .cond (vec3 isEvenFirstPV1 (.proj 1) (.proj 2))
  | _, _, .safeComp (m := m) (n := n) h gs ts =>
      .comp (bcToPV1 h)
        (appendEnv
          (fun i => .comp (bcToPV1 (gs i)) (fun a : Fin m => .proj ⟨a.val, by have := a.isLt; omega⟩))
          (fun j => bcToPV1 (ts j)))
  | m + 1, n, .safeRec g h0 h1 =>
      let lrnCore : PV1Func false (m + n + 1) :=
        .lrn (bcToPV1 g)
          (.comp (bcToPV1 h0) (bcStepArgsPV1 m n))
          (.comp (bcToPV1 h1) (bcStepArgsPV1 m n))
          (polyBoundFunc (b := false) (m + n + 1) (pv1EnvBC (.safeRec g h0 h1)))
      .comp lrnCore (fun k : Fin (m + n + 1) => .proj ⟨k.val, by have := k.isLt; omega⟩)

private theorem maxBitLen_reindex_eq :
    ∀ {a b : Nat} (_hab : a = b) (u : Fin a → Nat) (v : Fin b → Nat),
      (∀ (i : Fin a) (j : Fin b), i.val = j.val → u i = v j) →
      maxBitLen u = maxBitLen v
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, hab, _, _, _ => by omega
  | _ + 1, 0, hab, _, _, _ => by omega
  | a + 1, b + 1, _hab, u, v, h => by
      simp only [maxBitLen]
      have h0 : u 0 = v 0 := h 0 0 rfl
      have htail : maxBitLen (tailEnv u) = maxBitLen (tailEnv v) :=
        maxBitLen_reindex_eq (by omega) (tailEnv u) (tailEnv v) fun i j hij =>
          h i.succ j.succ (by simp only [Fin.val_succ]; exact congrArg (· + 1) hij)
      rw [h0, htail]

/-- **Theorem 2a (`BC → Cobham PV₁` Exact Pointwise Soundness, `[propext, Quot.sound]`):**
Every `f : BCFunc m n` compiles to `bcToPV1 f : PV1Func false (m + n)` with identical standard
evaluation across all normal inputs `xs` and safe inputs `ys`. -/
theorem evalPV1Pure_bcToPV1 :
    ∀ {m n : Nat} (f : BCFunc m n) (xs : Fin m → Nat) (ys : Fin n → Nat),
      evalPV1Pure (bcToPV1 f) (appendEnv xs ys) = evalBC f xs ys
  | _, _, .zeroBC, _, _ => rfl
  | _, _, .projNormal i, xs, ys => by
      simp only [bcToPV1, evalPV1Pure_proj, appendEnv_left]; rfl
  | _, _, .projSafe j, xs, ys => by
      simp only [bcToPV1, evalPV1Pure_proj, appendEnv_right]; rfl
  | _, _, .s0Safe, xs, ys => by
      simp only [bcToPV1, evalPV1Pure_s0]
      exact congrArg (2 * ·) (appendEnv_right xs ys 0)
  | _, _, .s1Safe, xs, ys => by
      simp only [bcToPV1, evalPV1Pure_s1]
      exact congrArg (fun v => 2 * v + 1) (appendEnv_right xs ys 0)
  | _, _, .predSafe, xs, ys => by
      simp only [bcToPV1, evalPV1Pure_half]
      exact congrArg (· / 2) (appendEnv_right xs ys 0)
  | _, _, .condSafe, xs, ys => by
      simp only [bcToPV1, evalPV1Pure_comp, evalPV1Pure_cond, vec3_zero, vec3_one, vec3_two,
        evalPV1Pure_isEvenFirstPV1, evalPV1Pure_proj, evalBC]
      have h0 : appendEnv xs ys 0 = ys 0 := appendEnv_right xs ys 0
      have h1 : appendEnv xs ys 1 = ys 1 := appendEnv_right xs ys 1
      have h2 : appendEnv xs ys 2 = ys 2 := appendEnv_right xs ys 2
      rw [h0, h1, h2]
      rcases Decidable.em (ys 0 % 2 = 0) with hm | hm <;>
        simp only [hm, ↓reduceIte, Nat.one_ne_zero]
  | _, _, .safeComp (p := p) (q := q) (m := m) (n := n) h gs ts, xs, ys => by
      simp only [bcToPV1, evalPV1Pure_comp, evalBC]
      have hargs :
          (fun idx : Fin (p + q) =>
            evalPV1Pure
              (appendEnv
                (fun i => .comp (bcToPV1 (gs i))
                  (fun a : Fin m => .proj ⟨a.val, by have := a.isLt; omega⟩))
                (fun j => bcToPV1 (ts j)) idx)
              (appendEnv xs ys)) =
          appendEnv (fun i => evalBC (gs i) xs emptyEnv) (fun j => evalBC (ts j) xs ys) := by
        funext idx
        rcases idx with ⟨kv, hkv⟩
        rcases Decidable.em (kv < p) with hlt | hlt
        · have hl1 : appendEnv
              (fun i => .comp (bcToPV1 (gs i))
                (fun a : Fin m => .proj ⟨a.val, by have := a.isLt; omega⟩))
              (fun j => bcToPV1 (ts j)) ⟨kv, hkv⟩ =
              .comp (bcToPV1 (gs ⟨kv, hlt⟩))
                (fun a : Fin m => .proj ⟨a.val, by have := a.isLt; omega⟩) :=
            appendEnv_left _ _ ⟨kv, hlt⟩
          have hl2 : appendEnv (fun i => evalBC (gs i) xs emptyEnv)
              (fun j => evalBC (ts j) xs ys) ⟨kv, hkv⟩ =
              evalBC (gs ⟨kv, hlt⟩) xs emptyEnv :=
            appendEnv_left _ _ ⟨kv, hlt⟩
          rw [hl1, hl2, evalPV1Pure_comp]
          have harg_eq : ∀ j : Fin m,
              evalPV1Pure (.proj ⟨j.val, by have := j.isLt; omega⟩) (appendEnv xs ys) =
                appendEnv xs emptyEnv j := fun j => by
            rw [evalPV1Pure_proj, appendEnv_left xs ys j, appendEnv_empty_right xs j]
          exact (congrArg (evalPV1Pure (bcToPV1 (gs ⟨kv, hlt⟩))) (funext harg_eq)).trans
            (evalPV1Pure_bcToPV1 (gs ⟨kv, hlt⟩) xs emptyEnv)
        · have hr1 : appendEnv
              (fun i => .comp (bcToPV1 (gs i))
                (fun a : Fin m => .proj ⟨a.val, by have := a.isLt; omega⟩))
              (fun j => bcToPV1 (ts j)) ⟨kv, hkv⟩ =
              bcToPV1 (ts ⟨kv - p, by omega⟩) := by
            simp only [appendEnv, hlt, ↓reduceDIte]
          have hr2 : appendEnv (fun i => evalBC (gs i) xs emptyEnv)
              (fun j => evalBC (ts j) xs ys) ⟨kv, hkv⟩ =
              evalBC (ts ⟨kv - p, by omega⟩) xs ys := by
            simp only [appendEnv, hlt, ↓reduceDIte]
          rw [hr1, hr2]
          exact evalPV1Pure_bcToPV1 (ts ⟨kv - p, by omega⟩) xs ys
      rw [hargs]
      exact evalPV1Pure_bcToPV1 h _ _
  | m + 1, n, .safeRec g h0 h1, xs, ys => by
      simp only [bcToPV1, evalPV1Pure_comp, evalPV1Pure_lrn, evalPV1Pure_proj, evalBC]
      set rest := tailEnv xs
      set ρ : Fin (m + n + 1) → Nat := fun k => appendEnv xs ys ⟨k.val, by have := k.isLt; omega⟩
      have htail : tailEnv ρ = appendEnv rest ys := by
        funext k
        rcases k with ⟨kv, hkv⟩
        change appendEnv xs ys ⟨kv + 1, by omega⟩ = appendEnv rest ys ⟨kv, hkv⟩
        rcases Decidable.em (kv < m) with hlt | hlt
        · have hlt1 : kv + 1 < m + 1 := by omega
          simp only [appendEnv, hlt1, hlt, ↓reduceDIte]; rfl
        · have hnlt1 : ¬(kv + 1 < m + 1) := by omega
          simp only [appendEnv, hnlt1, hlt, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
      change evalLRN (evalPV1Pure (bcToPV1 g) (tailEnv ρ))
          (fun cur prev =>
            evalPV1Pure (.comp (bcToPV1 h0) (bcStepArgsPV1 m n))
              (consEnv cur (consEnv prev (tailEnv ρ))))
          (fun cur prev =>
            evalPV1Pure (.comp (bcToPV1 h1) (bcStepArgsPV1 m n))
              (consEnv cur (consEnv prev (tailEnv ρ))))
          (fun cur =>
            evalPV1Pure (polyBoundFunc (b := false) (m + n + 1) (pv1EnvBC (.safeRec g h0 h1)))
              (consEnv cur (tailEnv ρ)))
          (ρ 0) = _
      have hρ0 : ρ 0 = xs 0 := appendEnv_left xs ys 0
      rw [hρ0, htail, evalPV1Pure_bcToPV1 g rest ys]
      have hs0 : ∀ cur prev : Nat,
          evalPV1Pure (.comp (bcToPV1 h0) (bcStepArgsPV1 m n))
            (consEnv cur (consEnv prev (appendEnv rest ys))) =
          evalBC h0 (consEnv (cur / 2) rest) (consEnv prev ys) := by
        intro cur prev
        rw [evalPV1Pure_comp]
        have heq := funext (evalPV1Pure_bcStepArgsPV1 cur prev rest ys)
        rw [heq]
        exact evalPV1Pure_bcToPV1 h0 (consEnv (cur / 2) rest) (consEnv prev ys)
      have hs1 : ∀ cur prev : Nat,
          evalPV1Pure (.comp (bcToPV1 h1) (bcStepArgsPV1 m n))
            (consEnv cur (consEnv prev (appendEnv rest ys))) =
          evalBC h1 (consEnv (cur / 2) rest) (consEnv prev ys) := by
        intro cur prev
        rw [evalPV1Pure_comp]
        have heq := funext (evalPV1Pure_bcStepArgsPV1 cur prev rest ys)
        rw [heq]
        exact evalPV1Pure_bcToPV1 h1 (consEnv (cur / 2) rest) (consEnv prev ys)
      have hloop : ∀ z : Nat,
          evalLRN (evalBC g rest ys)
            (fun cur prev =>
              evalPV1Pure (.comp (bcToPV1 h0) (bcStepArgsPV1 m n))
                (consEnv cur (consEnv prev (appendEnv rest ys))))
            (fun cur prev =>
              evalPV1Pure (.comp (bcToPV1 h1) (bcStepArgsPV1 m n))
                (consEnv cur (consEnv prev (appendEnv rest ys))))
            (fun cur =>
              evalPV1Pure (polyBoundFunc (b := false) (m + n + 1) (pv1EnvBC (.safeRec g h0 h1)))
                (consEnv cur (appendEnv rest ys)))
            z =
          evalSafeRec (evalBC g rest ys)
            (fun z' prev => evalBC h0 (consEnv z' rest) (consEnv prev ys))
            (fun z' prev => evalBC h1 (consEnv z' rest) (consEnv prev ys))
            z := by
        intro z
        induction z using Nat.strongRecOn with
        | ind z ih =>
            cases z with
            | zero => rw [evalLRN, evalSafeRec_zero]
            | succ c =>
                have hsub := ih ((c + 1) / 2) (by omega)
                set prev := evalSafeRec (evalBC g rest ys)
                  (fun z' pr => evalBC h0 (consEnv z' rest) (consEnv pr ys))
                  (fun z' pr => evalBC h1 (consEnv z' rest) (consEnv pr ys)) ((c + 1) / 2)
                set raw := if (c + 1) % 2 = 0 then
                    evalBC h0 (consEnv ((c + 1) / 2) rest) (consEnv prev ys)
                  else
                    evalBC h1 (consEnv ((c + 1) / 2) rest) (consEnv prev ys)
                have hraw_eq : raw = evalBC (.safeRec g h0 h1) (consEnv (c + 1) rest) ys := by
                  simp only [evalBC, tailEnv_consEnv, consEnv_zero]
                  rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c)]
                have hbit_raw : bitLen raw ≤
                    (pv1EnvBC (.safeRec g h0 h1)).eval
                      (maxBitLen (consEnv (c + 1) (appendEnv rest ys))) := by
                  have hbd := bc_combined_poly_bitLen_bound (.safeRec g h0 h1)
                    (consEnv (c + 1) rest) ys
                  have hmb : maxBitLen (appendEnv (consEnv (c + 1) rest) ys) =
                      maxBitLen (consEnv (c + 1) (appendEnv rest ys)) :=
                    maxBitLen_reindex_eq (by omega) _ _ fun i j hij => by
                      rw [appendEnv_consEnv_eq]
                      congr 1; exact Fin.ext hij
                  rw [← hraw_eq, hmb] at hbd
                  exact hbd
                have hle_bd : raw ≤
                    evalPV1Pure
                      (polyBoundFunc (b := false) (m + n + 1) (pv1EnvBC (.safeRec g h0 h1)))
                      (consEnv (c + 1) (appendEnv rest ys)) :=
                  le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily
                    (pv1EnvBC (.safeRec g h0 h1)) hbit_raw
                rw [evalLRN, evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c)]
                change Nat.min
                  (if (c + 1) % 2 = 0 then
                    evalPV1Pure (.comp (bcToPV1 h0) (bcStepArgsPV1 m n))
                      (consEnv (c + 1) (consEnv _ (appendEnv rest ys)))
                  else
                    evalPV1Pure (.comp (bcToPV1 h1) (bcStepArgsPV1 m n))
                      (consEnv (c + 1) (consEnv _ (appendEnv rest ys))))
                  _ = raw
                rw [hsub]
                have hbranch :
                    (if (c + 1) % 2 = 0 then
                      evalPV1Pure (.comp (bcToPV1 h0) (bcStepArgsPV1 m n))
                        (consEnv (c + 1) (consEnv prev (appendEnv rest ys)))
                    else
                      evalPV1Pure (.comp (bcToPV1 h1) (bcStepArgsPV1 m n))
                        (consEnv (c + 1) (consEnv prev (appendEnv rest ys)))) = raw := by
                  rcases Decidable.em ((c + 1) % 2 = 0) with hm | hm <;>
                    simp only [hm, ↓reduceIte, hs0, hs1, raw]
                rw [hbranch]
                exact Nat.min_eq_left hle_bd
      exact hloop (xs 0)

/-- Pure-normal `BC → Cobham PV₁` compiler (`n = 0`): compiles `f : BCFunc m 0` directly into
`PV1Func false m`. -/
def bcNormalToPV1 {m : Nat} (f : BCFunc m 0) : PV1Func false m :=
  bcToPV1 f

/-- Exact semantic agreement for pure-normal `bcNormalToPV1`. -/
@[simp] theorem evalPV1Pure_bcNormalToPV1 {m : Nat} (f : BCFunc m 0) (xs : Fin m → Nat) :
    evalPV1Pure (bcNormalToPV1 f) xs = evalBC f xs emptyEnv := by
  have heq : xs = appendEnv xs emptyEnv := funext fun i => (appendEnv_empty_right xs i).symm
  conv_lhs => rw [heq]
  exact evalPV1Pure_bcToPV1 f xs emptyEnv

/-- `encodeWordBC` agrees identically with `PNP.HeytingRefutationLattice.encodeWordNZ` on all
binary words `w : Word`. -/
theorem encodeWordBC_eq_encodeWordNZ : ∀ w : Word, encodeWordBC w = encodeWordNZ w
  | [] => rfl
  | b :: ws => by
      simp only [encodeWordBC, encodeWordNZ, List.cons_append]
      change 2 * encodeWordBC ws + (if b then 1 else 0) =
        (if b then 1 else 0) + 2 * bitsToNat (ws ++ [true])
      rw [encodeWordBC_eq_encodeWordNZ ws, encodeWordNZ]
      omega

/-- `decodeWordBC` agrees identically with `PNP.HeytingRefutationLattice.decodeWordNZ` on all
`n : Nat`. -/
theorem decodeWordBC_eq_decodeWordNZ (n : Nat) : decodeWordBC n = decodeWordNZ n := by
  cases n with
  | zero =>
      rw [decodeWordBC, decodeWordNZ, natToBits]
      rfl
  | succ m =>
      have heq : m + 1 = encodeWordNZ (decodeWordBC (m + 1)) :=
        (encodeWordBC_decodeWordBC (Nat.succ_pos m)).symm.trans (encodeWordBC_eq_encodeWordNZ _)
      conv_rhs => rw [heq, decodeWordNZ_encodeWordNZ]

/-- `k`-ary natural-number function definability in Bellantoni–Cook `BCFunc k 0`. -/
def InBCNatFunc {k : Nat} (F : (Fin k → Nat) → Nat) : Prop :=
  ∃ f : BCFunc k 0, ∀ xs : Fin k → Nat, evalBC f xs emptyEnv = F xs

/-- `k`-ary natural-number function definability in pure Cobham `PV1Func false k`. -/
def InPV1NatFunc {k : Nat} (F : (Fin k → Nat) → Nat) : Prop :=
  ∃ g : PV1Func false k, ∀ xs : Fin k → Nat, evalPV1Pure g xs = F xs

/-- Word-function definability `F : Word → Word` in Bellantoni–Cook `BCFunc 1 0` under the
sentinel bijection `encodeWordNZ` / `decodeWordNZ` (preserving leading and trailing zeros). -/
def InBCFunc (F : Word → Word) : Prop :=
  ∃ f : BCFunc 1 0, ∀ w : Word,
    decodeWordNZ (evalBC f (vec1BC (encodeWordNZ w)) emptyEnv) = F w

/-- Word-function definability `F : Word → Word` in pure Cobham `PV1Func false 1` under
`encodeWordNZ` / `decodeWordNZ`. -/
def InPV1Func (F : Word → Word) : Prop :=
  ∃ g : PV1Func false 1, ∀ w : Word,
    decodeWordNZ (evalPV1Pure g (vec1BC (encodeWordNZ w))) = F w

/-- Every `BC`-definable `Nat` function is definable in Cobham `PV₁`. -/
theorem inBCNatFunc_imp_inPV1NatFunc {k : Nat} {F : (Fin k → Nat) → Nat}
    (h : InBCNatFunc F) : InPV1NatFunc F := by
  rcases h with ⟨f, hf⟩
  exact ⟨bcNormalToPV1 f, fun xs => (evalPV1Pure_bcNormalToPV1 f xs).trans (hf xs)⟩

/-- Every `BC`-definable word function `F : Word → Word` is definable in Cobham `PV₁`. -/
theorem inBCFunc_imp_inPV1Func {F : Word → Word} (h : InBCFunc F) : InPV1Func F := by
  rcases h with ⟨f, hf⟩
  exact ⟨bcNormalToPV1 f, fun w => by
    rw [evalPV1Pure_bcNormalToPV1]
    exact hf w⟩

/-- Every `PV₁`-definable word function is computable in polynomial time on a physical clocked
3-symbol `BinaryMachine` transducer (`BMPolyTimeFn`). -/
theorem inPV1Func_imp_bmPolyTimeFn {F : Word → Word} (h : InPV1Func F) : BMPolyTimeFn F := by
  rcases h with ⟨g, hg⟩
  exact (pv1_wordNZ_to_bmPolyTimeFn g).of_eq hg

/-- **Theorem 2b (`BC → Physical BinaryMachine FP`):**
Every word function definable in Bellantoni–Cook's bound-free, clock-free, smash-free algebra `BC`
is computable in polynomial time by a physical clocked `BinaryMachine` transducer. -/
theorem bc_computable_in_bm_fp {F : Word → Word} (h : InBCFunc F) : BMPolyTimeFn F :=
  inPV1Func_imp_bmPolyTimeFn (inBCFunc_imp_inPV1Func h)

/-! ## Section 2: Algebraic Completeness — Bellantoni–Cook Simulation Lemma (`PV₁ → BC`) -/

/-- Polynomial pad-length envelope `simPadPoly g : PolyBound` sufficient for `simPV1 g` to simulate
`g : PV1Func false k` on safe inputs `ys` whenever `(simPadPoly g).eval (maxBitLen ys) ≤ bitLen w`. -/
def simPadPoly : ∀ {k : Nat}, PV1Func false k → PolyBound
  | _, .zero _ => PolyBound.const 0
  | _, .proj _ | _, .s0 | _, .s1 | _, .half | _, .smash | _, .cond
  | _, .eqB | _, .leB => PolyBound.id
  | _, .comp f hs =>
      (maxPolyFin (fun j => simPadPoly (hs j))).max
        ((simPadPoly f).comp (maxPolyFin (fun j => lenPoly (hs j))))
  | _, .lrn base step0 step1 bound =>
      let pStepEnv := PolyBound.id.max (lenPoly (.lrn base step0 step1 bound))
      PolyBound.id.max
        ((simPadPoly base).max
          ((simPadPoly bound).max
            ((lenPoly bound).max
              ((((simPadPoly step0).max (simPadPoly step1)).max
                ((lenPoly step0).max (lenPoly step1))).comp pStepEnv))))
  | _, .oracleF hb | _, .oracleG hb => by cases hb

/-- Helper building the `safeRec` step of `simPV1 (.lrn base step0 step1 bound)` using only safe
recursion on the normal pad word and `remShiftNormBC` + `shrBC` to extract MSB prefixes of safe
`ys 0` without pairing. -/
def simLRNStepBC {k : Nat} (sStep0 sStep1 : BCFunc 1 (k + 2)) (sBound : BCFunc 1 (k + 1)) :
    BCFunc 2 (k + 2) :=
  let d : BCFunc 2 0 := remShiftNormBC
  let wNorm : BCFunc 2 0 := .projNormal 1
  let uNext : BCFunc 2 (k + 2) := .safeComp shrBC (vec1BC d) (vec1BC (.projSafe 1))
  let isZeroU : BCFunc 2 (k + 2) := .safeComp isZeroLowBC (vec1BC wNorm) (vec1BC uNext)
  let stepSafeEnv : Fin (k + 2) → BCFunc 2 (k + 2) :=
    Fin.cases uNext (Fin.cases (.projSafe 0) (fun i => .projSafe i.succ.succ))
  let boundSafeEnv : Fin (k + 1) → BCFunc 2 (k + 2) :=
    Fin.cases uNext (fun i => .projSafe i.succ.succ)
  let val0 : BCFunc 2 (k + 2) := .safeComp sStep0 (vec1BC wNorm) stepSafeEnv
  let val1 : BCFunc 2 (k + 2) := .safeComp sStep1 (vec1BC wNorm) stepSafeEnv
  let raw : BCFunc 2 (k + 2) := condOn uNext val0 val1
  let bd : BCFunc 2 (k + 2) := .safeComp sBound (vec1BC wNorm) boundSafeEnv
  let capped : BCFunc 2 (k + 2) := .safeComp minLowBC (vec1BC wNorm) (vec2 raw bd)
  condOn isZeroU capped (.projSafe 0)

/-- Safe-input simulator `simPV1 g : BCFunc 1 k` simulating any pure Cobham `g : PV1Func false k`
on `k` **safe** arguments `ys` given a single **normal** unary pad `w` of polynomial bit-length. -/
def simPV1 : ∀ {k : Nat}, PV1Func false k → BCFunc 1 k
  | k, .zero _ => zeroConstBC 1 k
  | _, .proj i => .projSafe i
  | _, .s0 => s0On (.projSafe 0)
  | _, .s1 => s1On (.projSafe 0)
  | _, .half => predOn (.projSafe 0)
  | _, .smash => .safeComp smashSafeBC (vec1BC (.projNormal 0)) (vec2 (.projSafe 0) (.projSafe 1))
  | _, .cond =>
      condOn (.safeComp isZeroLowBC (vec1BC (.projNormal 0)) (vec1BC (.projSafe 0)))
        (.projSafe 1) (.projSafe 2)
  | _, .eqB => eqLowBC
  | _, .leB => leLowBC
  | _, .comp f hs =>
      .safeComp (simPV1 f) (vec1BC (.projNormal 0)) (fun j => simPV1 (hs j))
  | _, .lrn base step0 step1 bound =>
      let sBase : BCFunc 1 _ :=
        .safeComp (simPV1 base) (vec1BC (.projNormal 0)) (fun i => .projSafe i.succ)
      let st := simLRNStepBC (simPV1 step0) (simPV1 step1) (simPV1 bound)
      .safeComp (.safeRec sBase st st)
        (vec2 (.projNormal 0) (.projNormal 0))
        (fun j => .projSafe j)
  | _, .oracleF hb | _, .oracleG hb => by cases hb

private theorem evalBC_simLRNStepBC {k : Nat} (sStep0 sStep1 : BCFunc 1 (k + 2))
    (sBound : BCFunc 1 (k + 1)) (z' w prev : Nat) (ys : Fin (k + 1) → Nat) :
    evalBC (simLRNStepBC sStep0 sStep1 sBound) (vec2 z' w) (consEnv prev ys) =
      let u := ys 0 / 2 ^ (bitLen w - (bitLen z' + 1))
      let rest := tailEnv ys
      if (u % 2 ^ bitLen w = 0) then prev
      else
        let raw := if u % 2 = 0 then
            evalBC sStep0 (vec1BC w) (consEnv u (consEnv prev rest))
          else
            evalBC sStep1 (vec1BC w) (consEnv u (consEnv prev rest))
        let bd := evalBC sBound (vec1BC w) (consEnv u rest)
        if raw % 2 ^ bitLen w ≤ bd % 2 ^ bitLen w then raw else bd := by
  dsimp only [simLRNStepBC]
  rw [evalBC_condOn]
  simp only [evalBC_comp11, evalBC_comp12, evalBC_projNormal, evalBC_projSafe, vec2_zero_bc,
    vec2_one_bc, consEnv_zero, consEnv_one, evalBC_remShiftNormBC, evalBC_shrBC,
    bitLen_div_two_pow, evalBC_isZeroLowBC, evalBC_minLowBC, evalBC_condOn]
  set u := ys 0 / 2 ^ (bitLen w - (bitLen z' + 1))
  have hstepEnv :
      (fun j : Fin (k + 2) =>
        evalBC
          (Fin.cases (.safeComp shrBC (vec1BC remShiftNormBC) (vec1BC (.projSafe 1)))
            (Fin.cases (.projSafe 0) (fun i => .projSafe i.succ.succ)) j)
          (vec2 z' w) (consEnv prev ys)) =
      consEnv u (consEnv prev (tailEnv ys)) := by
    funext j
    cases j using Fin.cases with
    | zero =>
        change evalBC (.safeComp shrBC (vec1BC remShiftNormBC) (vec1BC (.projSafe 1)))
          (vec2 z' w) (consEnv prev ys) = u
        simp only [evalBC_comp11, evalBC_remShiftNormBC, evalBC_projSafe, consEnv_one,
          evalBC_shrBC, bitLen_div_two_pow]
        rfl
    | succ j1 =>
        cases j1 using Fin.cases with
        | zero => rfl
        | succ j2 => rfl
  have hbdEnv :
      (fun j : Fin (k + 1) =>
        evalBC
          (Fin.cases (.safeComp shrBC (vec1BC remShiftNormBC) (vec1BC (.projSafe 1)))
            (fun i => .projSafe i.succ.succ) j)
          (vec2 z' w) (consEnv prev ys)) =
      consEnv u (tailEnv ys) := by
    funext j
    cases j using Fin.cases with
    | zero =>
        change evalBC (.safeComp shrBC (vec1BC remShiftNormBC) (vec1BC (.projSafe 1)))
          (vec2 z' w) (consEnv prev ys) = u
        simp only [evalBC_comp11, evalBC_remShiftNormBC, evalBC_projSafe, consEnv_one,
          evalBC_shrBC, bitLen_div_two_pow]
        rfl
    | succ j1 => rfl
  have hs0 : evalBC (.safeComp sStep0 (vec1BC (.projNormal 1))
      (Fin.cases (.safeComp shrBC (vec1BC remShiftNormBC) (vec1BC (.projSafe 1)))
        (Fin.cases (.projSafe 0) (fun i => .projSafe i.succ.succ))))
      (vec2 z' w) (consEnv prev ys) =
      evalBC sStep0 (vec1BC w) (consEnv u (consEnv prev (tailEnv ys))) := by
    rw [evalBC]
    have hx : (fun _ : Fin 1 => evalBC (.projNormal 1) (vec2 z' w) emptyEnv) = vec1BC w := rfl
    rw [hx, hstepEnv]
  have hs1 : evalBC (.safeComp sStep1 (vec1BC (.projNormal 1))
      (Fin.cases (.safeComp shrBC (vec1BC remShiftNormBC) (vec1BC (.projSafe 1)))
        (Fin.cases (.projSafe 0) (fun i => .projSafe i.succ.succ))))
      (vec2 z' w) (consEnv prev ys) =
      evalBC sStep1 (vec1BC w) (consEnv u (consEnv prev (tailEnv ys))) := by
    rw [evalBC]
    have hx : (fun _ : Fin 1 => evalBC (.projNormal 1) (vec2 z' w) emptyEnv) = vec1BC w := rfl
    rw [hx, hstepEnv]
  have hbd : evalBC (.safeComp sBound (vec1BC (.projNormal 1))
      (Fin.cases (.safeComp shrBC (vec1BC remShiftNormBC) (vec1BC (.projSafe 1)))
        (fun i => .projSafe i.succ.succ)))
      (vec2 z' w) (consEnv prev ys) =
      evalBC sBound (vec1BC w) (consEnv u (tailEnv ys)) := by
    rw [evalBC]
    have hx : (fun _ : Fin 1 => evalBC (.projNormal 1) (vec2 z' w) emptyEnv) = vec1BC w := rfl
    rw [hx, hbdEnv]
  rw [hs0, hs1, hbd]
  have h1m : 1 % 2 ≠ 0 := by decide
  rcases Decidable.em (u % 2 ^ bitLen w = 0) with hz | hz <;>
    simp only [hz, h1m, ↓reduceIte]

/-- **Theorem 3a (Bellantoni–Cook 1992, Lemma 3.2 — Algebraic Simulation Lemma,
`[propext, Quot.sound]`):**
For every pure Cobham function `g : PV1Func false k`, normal pad `w : Nat`, and safe input vector
`ys : Fin k → Nat`, if `(simPadPoly g).eval (maxBitLen ys) ≤ bitLen w`, then
`evalBC (simPV1 g) (vec1BC w) ys = evalPV1Pure g ys`. -/
theorem simPV1_spec :
    ∀ {k : Nat} (g : PV1Func false k) {w : Nat} {ys : Fin k → Nat},
      (simPadPoly g).eval (maxBitLen ys) ≤ bitLen w →
      evalBC (simPV1 g) (vec1BC w) ys = evalPV1Pure g ys
  | _, .zero _, _, _, _ => rfl
  | _, .proj _, _, _, _ => rfl
  | _, .s0, _, _, _ => rfl
  | _, .s1, _, _, _ => rfl
  | _, .half, _, _, _ => rfl
  | _, .smash, w, ys, hpad => by
      simp only [simPadPoly, PolyBound.eval_id] at hpad
      have h0 : bitLen (ys 0) ≤ bitLen w :=
        Nat.le_trans (bitLen_le_maxBitLen ys 0) (by omega)
      have h1 : bitLen (ys 1) ≤ bitLen w :=
        Nat.le_trans (bitLen_le_maxBitLen ys 1) (by omega)
      rw [simPV1, evalBC_comp12]
      simp only [evalBC_projNormal, evalBC_projSafe]
      exact evalBC_smashSafeBC_of_bitLen_le h0 h1
  | _, .cond, w, ys, hpad => by
      simp only [simPadPoly, PolyBound.eval_id] at hpad
      have h0 : bitLen (ys 0) ≤ bitLen w :=
        Nat.le_trans (bitLen_le_maxBitLen ys 0) (by omega)
      have hmod : ys 0 % 2 ^ bitLen w = ys 0 :=
        Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp h0)
      simp only [simPV1, evalBC_condOn, evalBC_comp11, evalBC_projNormal, evalBC_projSafe,
        evalBC_isZeroLowBC, evalPV1Pure_cond]
      dsimp only [vec1BC]
      rw [hmod]
      have h1m : 1 % 2 ≠ 0 := by decide
      rcases Decidable.em (ys 0 = 0) with hz | hz <;>
        simp only [hz, h1m, ↓reduceIte]
  | _, .eqB, w, ys, hpad => by
      simp only [simPadPoly, PolyBound.eval_id] at hpad
      have h0 : ys 0 % 2 ^ bitLen w = ys 0 :=
        Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp
          (Nat.le_trans (bitLen_le_maxBitLen ys 0) (by omega)))
      have h1 : ys 1 % 2 ^ bitLen w = ys 1 :=
        Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp
          (Nat.le_trans (bitLen_le_maxBitLen ys 1) (by omega)))
      have hys : ys = vec2 (ys 0) (ys 1) := by
        funext j; rcases j with ⟨jv, hjv⟩; cases jv with
        | zero => rfl
        | succ j1 =>
            have hj0 : j1 = 0 := by omega
            subst hj0
            exact congrArg ys (Fin.ext rfl)
      conv_lhs => rw [hys, simPV1, evalBC_eqLowBC]
      rw [h0, h1, evalPV1Pure_eqB]
  | _, .leB, w, ys, hpad => by
      simp only [simPadPoly, PolyBound.eval_id] at hpad
      have h0 : ys 0 % 2 ^ bitLen w = ys 0 :=
        Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp
          (Nat.le_trans (bitLen_le_maxBitLen ys 0) (by omega)))
      have h1 : ys 1 % 2 ^ bitLen w = ys 1 :=
        Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp
          (Nat.le_trans (bitLen_le_maxBitLen ys 1) (by omega)))
      have hys : ys = vec2 (ys 0) (ys 1) := by
        funext j; rcases j with ⟨jv, hjv⟩; cases jv with
        | zero => rfl
        | succ j1 =>
            have hj0 : j1 = 0 := by omega
            subst hj0
            exact congrArg ys (Fin.ext rfl)
      conv_lhs => rw [hys, simPV1, evalBC_leLowBC]
      rw [h0, h1, evalPV1Pure_leB]
  | _, .comp f hs, w, ys, hpad => by
      simp only [simPadPoly] at hpad
      have hpad_hs : (maxPolyFin (fun j => simPadPoly (hs j))).eval (maxBitLen ys) ≤ bitLen w :=
        Nat.le_trans (PolyBound.le_eval_max_left _ _ _) hpad
      have hpad_f_comp :
          ((simPadPoly f).comp (maxPolyFin (fun j => lenPoly (hs j)))).eval (maxBitLen ys) ≤
            bitLen w :=
        Nat.le_trans (PolyBound.le_eval_max_right _ _ _) hpad
      simp only [simPV1, evalBC, evalPV1Pure_comp]
      have hx : (fun _ : Fin 1 => w) = vec1BC w := rfl
      have hsub : (fun j => evalBC (simPV1 (hs j)) (vec1BC w) ys) =
          (fun j => evalPV1Pure (hs j) ys) :=
        funext fun j => simPV1_spec (hs j)
          (Nat.le_trans (le_eval_maxPolyFin (fun i => simPadPoly (hs i)) j _) hpad_hs)
      have hlen_us : maxBitLen (fun j => evalPV1Pure (hs j) ys) ≤
          (maxPolyFin (fun j => lenPoly (hs j))).eval (maxBitLen ys) :=
        maxBitLen_le fun j =>
          Nat.le_trans (pv1_poly_bitLen (hs j) ys)
            (le_eval_maxPolyFin (fun i => lenPoly (hs i)) j _)
      have hpad_f : (simPadPoly f).eval (maxBitLen (fun j => evalPV1Pure (hs j) ys)) ≤ bitLen w :=
        Nat.le_trans ((simPadPoly f).eval_mono hlen_us)
          (Nat.le_trans (PolyBound.le_eval_comp _ _ _) hpad_f_comp)
      rw [hx, hsub]
      exact simPV1_spec f hpad_f
  | _, .lrn base step0 step1 bound, w, ys, hpad => by
      set K := bitLen w
      set M := maxBitLen ys
      set rest := tailEnv ys
      set pStepEnv := PolyBound.id.max (lenPoly (.lrn base step0 step1 bound))
      set pBig := (((simPadPoly step0).max (simPadPoly step1)).max
        ((lenPoly step0).max (lenPoly step1)))
      have hpad_unfold :
          (PolyBound.id.max
            ((simPadPoly base).max
              ((simPadPoly bound).max
                ((lenPoly bound).max (pBig.comp pStepEnv))))).eval M ≤ K := hpad
      have h_id : PolyBound.id.eval M ≤ K :=
        Nat.le_trans (PolyBound.le_eval_max_left _ _ M) hpad_unfold
      have hr1 := Nat.le_trans (PolyBound.le_eval_max_right _ _ M) hpad_unfold
      have h_base : (simPadPoly base).eval M ≤ K :=
        Nat.le_trans (PolyBound.le_eval_max_left _ _ M) hr1
      have hr2 := Nat.le_trans (PolyBound.le_eval_max_right _ _ M) hr1
      have h_bd_pad : (simPadPoly bound).eval M ≤ K :=
        Nat.le_trans (PolyBound.le_eval_max_left _ _ M) hr2
      have hr3 := Nat.le_trans (PolyBound.le_eval_max_right _ _ M) hr2
      have h_bd_len : (lenPoly bound).eval M ≤ K :=
        Nat.le_trans (PolyBound.le_eval_max_left _ _ M) hr3
      have h_comp : (pBig.comp pStepEnv).eval M ≤ K :=
        Nat.le_trans (PolyBound.le_eval_max_right _ _ M) hr3
      have hM_le_K : M < K := by
        simp only [PolyBound.eval_id] at h_id; omega
      have hx0_len : bitLen (ys 0) ≤ M := bitLen_le_maxBitLen ys 0
      have hrest_M : maxBitLen rest ≤ M := maxBitLen_tailEnv_le ys
      rw [simPV1, evalBC]
      have hx2 : (fun i : Fin 2 => evalBC (vec2 (.projNormal 0) (.projNormal 0) i)
          (vec1BC w) emptyEnv) = vec2 w w := by
        funext i; simp only [vec2]; rcases Decidable.em (i.val = 0) with h | h <;>
          simp only [h, ↓reduceIte]; all_goals rfl
      have hy_id : (fun j => evalBC (.projSafe j) (vec1BC w) ys) = ys := rfl
      rw [hx2, hy_id, evalBC_safeRec2]
      have hbase_eq : evalBC (.safeComp (simPV1 base) (vec1BC (.projNormal 0))
          (fun i => .projSafe i.succ)) (vec1BC w) ys = evalPV1Pure base rest := by
        rw [evalBC]
        have hx1 : (fun i : Fin 1 => evalBC (vec1BC (.projNormal 0) i) (vec1BC w) emptyEnv) =
            vec1BC w := rfl
        have hy1 : (fun j => evalBC (.projSafe j.succ) (vec1BC w) ys) = rest := rfl
        rw [hx1, hy1]
        exact simPV1_spec base (Nat.le_trans ((simPadPoly base).eval_mono hrest_M) h_base)
      rw [hbase_eq, evalPV1Pure_lrn]
      set lrnFn := evalLRN (evalPV1Pure base rest)
        (fun cur prev => evalPV1Pure step0 (consEnv cur (consEnv prev rest)))
        (fun cur prev => evalPV1Pure step1 (consEnv cur (consEnv prev rest)))
        (fun cur => evalPV1Pure bound (consEnv cur rest))
      have hloop : ∀ cur : Nat, bitLen cur ≤ K →
          evalSafeRec (evalPV1Pure base rest)
            (fun z' prev =>
              evalBC (simLRNStepBC (simPV1 step0) (simPV1 step1) (simPV1 bound))
                (vec2 z' w) (consEnv prev ys))
            (fun z' prev =>
              evalBC (simLRNStepBC (simPV1 step0) (simPV1 step1) (simPV1 bound))
                (vec2 z' w) (consEnv prev ys))
            cur = lrnFn (ys 0 / 2 ^ (K - bitLen cur)) := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind cur ih =>
            intro hle
            cases cur with
            | zero =>
                rw [evalSafeRec_zero, bitLen_zero, Nat.sub_zero]
                have hx_lt : ys 0 < 2 ^ K :=
                  bitLen_le_iff_lt_two_pow.mp (Nat.le_trans hx0_len (by omega))
                rw [Nat.div_eq_of_lt hx_lt]
                dsimp only [lrnFn]; rw [evalLRN]
            | succ c =>
                have hbit : bitLen (c + 1) = bitLen ((c + 1) / 2) + 1 :=
                  bitLen_pos (Nat.succ_ne_zero c)
                set t := bitLen ((c + 1) / 2)
                have htK : t + 1 ≤ K := by omega
                have hsub := ih ((c + 1) / 2) (by omega) (by omega)
                set u := ys 0 / 2 ^ (K - (t + 1))
                have hu_div : u / 2 = ys 0 / 2 ^ (K - t) := by
                  have hexp : K - t = (K - (t + 1)) + 1 := by omega
                  rw [hexp, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
                set prev := lrnFn (ys 0 / 2 ^ (K - t))
                have hu_len : bitLen u ≤ M := by
                  rw [bitLen_div_two_pow]; omega
                have hu_mod : u % 2 ^ K = u :=
                  Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp (by omega : bitLen u ≤ K))
                have hst : evalBC (simLRNStepBC (simPV1 step0) (simPV1 step1) (simPV1 bound))
                    (vec2 ((c + 1) / 2) w) (consEnv prev ys) = lrnFn u := by
                  rw [evalBC_simLRNStepBC]
                  dsimp only
                  change (if (u % 2 ^ K = 0) then prev
                    else
                      let raw := if u % 2 = 0 then
                          evalBC (simPV1 step0) (vec1BC w) (consEnv u (consEnv prev rest))
                        else
                          evalBC (simPV1 step1) (vec1BC w) (consEnv u (consEnv prev rest))
                      let bd := evalBC (simPV1 bound) (vec1BC w) (consEnv u rest)
                      if raw % 2 ^ K ≤ bd % 2 ^ K then raw else bd) = lrnFn u
                  rw [hu_mod]
                  dsimp only
                  cases hu : u with
                  | zero =>
                      simp only [↓reduceIte, prev, ← hu_div, hu, Nat.zero_div]
                  | succ um =>
                      simp only [Nat.succ_ne_zero, ↓reduceIte]
                      have hprev_eq : prev = evalPV1Pure (.lrn base step0 step1 bound)
                          (consEnv ((um + 1) / 2) rest) := by
                        rw [evalPV1Pure_lrn, tailEnv_consEnv, consEnv_zero]
                        dsimp only [prev]
                        rw [← hu_div, hu]
                      have hmb_prev_in : maxBitLen (consEnv ((um + 1) / 2) rest) ≤ M := by
                        rw [maxBitLen_consEnv]
                        have hl : bitLen ((um + 1) / 2) ≤ M := by
                          rw [← hu] at *; rw [bitLen_div_two]; omega
                        exact Nat.max_le.mpr ⟨hl, hrest_M⟩
                      have hprev_len : bitLen prev ≤
                          (lenPoly (.lrn base step0 step1 bound)).eval M := by
                        rw [hprev_eq]
                        exact Nat.le_trans
                          (pv1_poly_bitLen (.lrn base step0 step1 bound) _)
                          ((lenPoly (.lrn base step0 step1 bound)).eval_mono hmb_prev_in)
                      have hstep_mb : maxBitLen (consEnv (um + 1) (consEnv prev rest)) ≤
                          pStepEnv.eval M := by
                        rw [maxBitLen_consEnv, maxBitLen_consEnv]
                        have hu1 : bitLen (um + 1) ≤ pStepEnv.eval M := by
                          rw [← hu] at *
                          exact Nat.le_trans
                            (by simp only [PolyBound.eval_id]; omega :
                              bitLen u ≤ PolyBound.id.eval M)
                            (PolyBound.le_eval_max_left _ _ M)
                        have hp1 : bitLen prev ≤ pStepEnv.eval M :=
                          Nat.le_trans hprev_len (PolyBound.le_eval_max_right _ _ M)
                        have hr_m : maxBitLen rest ≤ pStepEnv.eval M :=
                          Nat.le_trans
                            (by simp only [PolyBound.eval_id]; omega :
                              maxBitLen rest ≤ PolyBound.id.eval M)
                            (PolyBound.le_eval_max_left _ _ M)
                        exact Nat.max_le.mpr ⟨hu1, Nat.max_le.mpr ⟨hp1, hr_m⟩⟩
                      have hpBig_K : pBig.eval (maxBitLen (consEnv (um + 1) (consEnv prev rest))) ≤
                          K :=
                        Nat.le_trans (pBig.eval_mono hstep_mb)
                          (Nat.le_trans (PolyBound.le_eval_comp _ _ M) h_comp)
                      have hp_sim01 := Nat.le_trans (PolyBound.le_eval_max_left _ _ _) hpBig_K
                      have hp_len01 := Nat.le_trans (PolyBound.le_eval_max_right _ _ _) hpBig_K
                      have hs0_eq : evalBC (simPV1 step0) (vec1BC w)
                          (consEnv (um + 1) (consEnv prev rest)) =
                          evalPV1Pure step0 (consEnv (um + 1) (consEnv prev rest)) :=
                        simPV1_spec step0
                          (Nat.le_trans (PolyBound.le_eval_max_left _ _ _) hp_sim01)
                      have hs1_eq : evalBC (simPV1 step1) (vec1BC w)
                          (consEnv (um + 1) (consEnv prev rest)) =
                          evalPV1Pure step1 (consEnv (um + 1) (consEnv prev rest)) :=
                        simPV1_spec step1
                          (Nat.le_trans (PolyBound.le_eval_max_right _ _ _) hp_sim01)
                      have hmb_bd : maxBitLen (consEnv (um + 1) rest) ≤ M := by
                        rw [maxBitLen_consEnv, ← hu]
                        exact Nat.max_le.mpr ⟨hu_len, hrest_M⟩
                      have hbd_eq : evalBC (simPV1 bound) (vec1BC w) (consEnv (um + 1) rest) =
                          evalPV1Pure bound (consEnv (um + 1) rest) :=
                        simPV1_spec bound
                          (Nat.le_trans ((simPadPoly bound).eval_mono hmb_bd) h_bd_pad)
                      rw [hs0_eq, hs1_eq, hbd_eq]
                      set rawV := if (um + 1) % 2 = 0 then
                          evalPV1Pure step0 (consEnv (um + 1) (consEnv prev rest))
                        else
                          evalPV1Pure step1 (consEnv (um + 1) (consEnv prev rest))
                      set bdV := evalPV1Pure bound (consEnv (um + 1) rest)
                      have hraw_len : bitLen rawV ≤ K := by
                        dsimp only [rawV]
                        rcases Decidable.em ((um + 1) % 2 = 0) with hm | hm
                        · simp only [hm, ↓reduceIte]
                          exact Nat.le_trans (pv1_poly_bitLen step0 _)
                            (Nat.le_trans (PolyBound.le_eval_max_left _ _ _) hp_len01)
                        · simp only [hm, ↓reduceIte]
                          exact Nat.le_trans (pv1_poly_bitLen step1 _)
                            (Nat.le_trans (PolyBound.le_eval_max_right _ _ _) hp_len01)
                      have hbd_len : bitLen bdV ≤ K :=
                        Nat.le_trans (pv1_poly_bitLen bound _)
                          (Nat.le_trans ((lenPoly bound).eval_mono hmb_bd) h_bd_len)
                      rw [Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp hraw_len),
                        Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp hbd_len)]
                      dsimp only [lrnFn]
                      rw [evalLRN]
                      have hprev_match : lrnFn ((um + 1) / 2) = prev := by
                        dsimp only [prev]; rw [← hu_div, hu]
                      change (if rawV ≤ bdV then rawV else bdV) =
                        Nat.min
                          (if (um + 1) % 2 = 0 then
                            evalPV1Pure step0 (consEnv (um + 1) (consEnv (lrnFn ((um + 1) / 2)) rest))
                          else
                            evalPV1Pure step1 (consEnv (um + 1) (consEnv (lrnFn ((um + 1) / 2)) rest)))
                          bdV
                      rw [hprev_match]
                      change (if rawV ≤ bdV then rawV else bdV) = min rawV bdV
                      rcases Decidable.em (rawV ≤ bdV) with hle_rb | hle_rb
                      · simp only [hle_rb, ↓reduceIte]; exact (Nat.min_eq_left hle_rb).symm
                      · simp only [hle_rb, ↓reduceIte]
                        exact (Nat.min_eq_right (by omega)).symm
                rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c)]
                rcases Decidable.em ((c + 1) % 2 = 0) with hm0 | hm0 <;>
                  simp only [hm0, ↓reduceIte, hsub, hst, hbit] <;> rfl
      have hfin := hloop w (Nat.le_refl K)
      simpa only [K, Nat.sub_self, Nat.pow_zero, Nat.div_one] using hfin
  | _, .oracleF hb, _, _, _ | _, .oracleG hb, _, _, _ => by cases hb

/-- Constructive `PV₁ → BC` compiler (`pv1ToBC g : BCFunc k 0`), feeding the pure-normal pad
`polyPadBC k (simPadPoly g)` into `simPV1 g` and promoting `xs` into the safe slots. -/
def pv1ToBC {k : Nat} (g : PV1Func false k) : BCFunc k 0 :=
  .safeComp (simPV1 g) (vec1BC (polyPadBC k (simPadPoly g))) (fun j => .projNormal j)

/-- **Exact Pointwise Completeness `PV₁ → BC` (`evalBC_pv1ToBC`, `[propext, Quot.sound]`):**
`evalBC (pv1ToBC g) xs emptyEnv = evalPV1Pure g xs` for every `g : PV1Func false k` and `xs`. -/
@[simp] theorem evalBC_pv1ToBC {k : Nat} (g : PV1Func false k) (xs : Fin k → Nat) :
    evalBC (pv1ToBC g) xs emptyEnv = evalPV1Pure g xs := by
  rw [pv1ToBC, evalBC]
  have hx : (fun _ : Fin 1 => evalBC (polyPadBC k (simPadPoly g)) xs emptyEnv) =
      vec1BC (evalBC (polyPadBC k (simPadPoly g)) xs emptyEnv) := rfl
  have hy : (fun j => evalBC (.projNormal j) xs emptyEnv) = xs := rfl
  rw [hx, hy]
  exact simPV1_spec g (eval_maxBitLen_le_bitLen_polyPadBC k (simPadPoly g) xs)

/-- Exact natural-number function equivalence `InBCNatFunc F ↔ InPV1NatFunc F`. -/
theorem inBCNatFunc_iff_inPV1NatFunc {k : Nat} (F : (Fin k → Nat) → Nat) :
    InBCNatFunc F ↔ InPV1NatFunc F :=
  ⟨inBCNatFunc_imp_inPV1NatFunc,
   fun ⟨g, hg⟩ => ⟨pv1ToBC g, fun xs => (evalBC_pv1ToBC g xs).trans (hg xs)⟩⟩

/-- Exact word-function equivalence `InBCFunc F ↔ InPV1Func F`. -/
theorem inBCFunc_iff_inPV1Func (F : Word → Word) :
    InBCFunc F ↔ InPV1Func F :=
  ⟨inBCFunc_imp_inPV1Func,
   fun ⟨g, hg⟩ => ⟨pv1ToBC g, fun w => by rw [evalBC_pv1ToBC]; exact hg w⟩⟩

/-! ## Section 3: Machine Completeness — Direct `BinaryMachine → BC` Simulation (`bcSimulatesBM`) -/

/-- Blank-invariant 2-bit symbol encoding for `BinaryMachine.Symbol`:
`none ↦ 0`, `some false ↦ 2`, `some true ↦ 3`. -/
def encSymBM : BinaryMachine.Symbol → Nat
  | none => 0
  | some false => 2
  | some true => 3

/-- Every encoded symbol lies strictly below `4`. -/
theorem encSymBM_lt_four (s : BinaryMachine.Symbol) : encSymBM s < 4 := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

/-- Base-4 half-tape encoding (`[] ↦ 0`, `s :: ss ↦ 4 * encHalfBM ss + encSymBM s`), invariant
under trailing blank cells because `encSymBM none = 0`. -/
def encHalfBM : List BinaryMachine.Symbol → Nat
  | [] => 0
  | s :: ss => 4 * encHalfBM ss + encSymBM s

/-- Modulo-4 head extraction on `encHalfBM`: `(encHalfBM ss) % 4 = encSymBM (ss.head?.getD none)`. -/
@[simp] theorem encHalfBM_mod_four :
    ∀ ss : List BinaryMachine.Symbol, encHalfBM ss % 4 = encSymBM (ss.head?.getD none)
  | [] => rfl
  | s :: ss => by
      have hlt := encSymBM_lt_four s
      simp only [encHalfBM, List.head?_cons, Option.getD_some]
      omega

/-- Division-by-4 tail shift on `encHalfBM`: `(encHalfBM ss) / 4 = encHalfBM ss.tail`. -/
@[simp] theorem encHalfBM_div_four :
    ∀ ss : List BinaryMachine.Symbol, encHalfBM ss / 4 = encHalfBM ss.tail
  | [] => rfl
  | s :: ss => by
      have hlt := encSymBM_lt_four s
      simp only [encHalfBM, List.tail_cons]
      omega

/-- Upper bound `encHalfBM ss < 4 ^ ss.length = 2 ^ (2 * ss.length)`. -/
theorem encHalfBM_lt_pow :
    ∀ ss : List BinaryMachine.Symbol, encHalfBM ss < 2 ^ (2 * ss.length)
  | [] => Nat.zero_lt_one
  | s :: ss => by
      have ih := encHalfBM_lt_pow ss
      have hlt := encSymBM_lt_four s
      simp only [encHalfBM, List.length_cons]
      have hexp : 2 * (ss.length + 1) = 2 * ss.length + 2 := by omega
      rw [hexp, Nat.pow_add]
      change 4 * encHalfBM ss + encSymBM s < 2 ^ (2 * ss.length) * 4
      omega

/-- Fixed-width `K`-bit configuration packing `(((q * 2^K + R) * 2^K) + L) * 4 + H`. -/
def packCfgBM (K : Nat) (cfg : BinaryMachine.Config) : Nat :=
  (((cfg.1 * 2 ^ K + encHalfBM cfg.2.2.2) * 2 ^ K) + encHalfBM cfg.2.1) * 4 +
    encSymBM cfg.2.2.1

/-- Safe 2-bit extraction `mod4BC : BCFunc 0 1` computing `(; y) ↦ y % 4` with zero normal inputs. -/
def mod4BC : BCFunc 0 1 :=
  condOn (.projSafe 0)
    (condOn (predOn (.projSafe 0)) (zeroConstBC 0 1) (s0On (oneConstBC 0 1)))
    (condOn (predOn (.projSafe 0)) (oneConstBC 0 1) (s1On (oneConstBC 0 1)))

/-- Apply `mod4BC` to any `t : BCFunc m n`. -/
def mod4On {m n : Nat} (t : BCFunc m n) : BCFunc m n :=
  .safeComp mod4BC emptyEnv (vec1BC t)

/-- `mod4On t` evaluates to `evalBC t xs ys % 4`. -/
@[simp] theorem evalBC_mod4On {m n : Nat} (t : BCFunc m n) (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalBC (mod4On t) xs ys = evalBC t xs ys % 4 := by
  simp only [mod4On, evalBC_comp01, mod4BC, evalBC_condOn, evalBC_predOn, evalBC_projSafe,
    evalBC_zeroConstBC, evalBC_oneConstBC, evalBC_s0On, evalBC_s1On]
  dsimp only [vec1BC]
  set v := evalBC t xs ys
  rcases Decidable.em (v % 2 = 0) with h0 | h0 <;>
    rcases Decidable.em ((v / 2) % 2 = 0) with h1 | h1 <;>
      simp only [h0, h1, ↓reduceIte] <;> omega

/-- Shift the low 2 bits of `lo` onto `hi`: computes `4 * hi + lo % 4` using zero normal inputs. -/
def pack4On {m n : Nat} (hi lo : BCFunc m n) : BCFunc m n :=
  let hi1 := condOn (predOn lo) (s0On hi) (s1On hi)
  condOn lo (s0On hi1) (s1On hi1)

/-- `pack4On hi lo` evaluates to `4 * evalBC hi xs ys + evalBC lo xs ys % 4`. -/
@[simp] theorem evalBC_pack4On {m n : Nat} (hi lo : BCFunc m n)
    (xs : Fin m → Nat) (ys : Fin n → Nat) :
    evalBC (pack4On hi lo) xs ys = 4 * evalBC hi xs ys + evalBC lo xs ys % 4 := by
  change (if evalBC lo xs ys % 2 = 0 then
      2 * (if (evalBC lo xs ys / 2) % 2 = 0 then 2 * evalBC hi xs ys else 2 * evalBC hi xs ys + 1)
    else
      2 * (if (evalBC lo xs ys / 2) % 2 = 0 then 2 * evalBC hi xs ys else 2 * evalBC hi xs ys + 1) +
        1) = 4 * evalBC hi xs ys + evalBC lo xs ys % 4
  set b := evalBC lo xs ys
  rcases Decidable.em ((b / 2) % 2 = 0) with h1 | h1 <;>
    rcases Decidable.em (b % 2 = 0) with h0 | h0 <;>
      simp only [h1, h0, ↓reduceIte] <;> omega

/-- Repack `(q', R', L', H')` in `BCFunc 1 1` with normal pad `pad` (`bitLen pad = K`). -/
def repackCfgBM (q' r' l' h' : BCFunc 1 1) : BCFunc 1 1 :=
  let qr := .safeComp concatLowBC (vec1BC (.projNormal 0)) (vec2 q' r')
  let qrl := .safeComp concatLowBC (vec1BC (.projNormal 0)) (vec2 qr l')
  pack4On qrl h'

private theorem evalBC_repackCfgBM (pad cfgNat : Nat) (q' r' l' h' : BCFunc 1 1) :
    evalBC (repackCfgBM q' r' l' h') (vec1BC pad) (vec1BC cfgNat) =
      (((evalBC q' (vec1BC pad) (vec1BC cfgNat) * 2 ^ bitLen pad +
          evalBC r' (vec1BC pad) (vec1BC cfgNat) % 2 ^ bitLen pad) * 2 ^ bitLen pad +
          evalBC l' (vec1BC pad) (vec1BC cfgNat) % 2 ^ bitLen pad) * 4) +
        evalBC h' (vec1BC pad) (vec1BC cfgNat) % 4 := by
  simp only [repackCfgBM, evalBC_pack4On, evalBC_comp12, evalBC_projNormal, evalBC_concatLowBC]
  dsimp only [vec1BC]
  omega

/-- Execute opcode `op ∈ {1..5}` on unpacked `(rVal, lVal, hVal)` and next state `qNext` in `BC`. -/
def bcApplyInsBM (qNext op : Nat) (rVal lVal hVal : BCFunc 1 1) : BCFunc 1 1 :=
  let qC := natConstBC 1 1 qNext
  if op = 1 then
    repackCfgBM qC (pack4On rVal hVal) (predOn (predOn lVal)) (mod4On lVal)
  else if op = 2 then
    repackCfgBM qC (predOn (predOn rVal)) (pack4On lVal hVal) (mod4On rVal)
  else if op = 3 then
    repackCfgBM qC rVal lVal (zeroConstBC 1 1)
  else if op = 4 then
    repackCfgBM qC rVal lVal (natConstBC 1 1 2)
  else if op = 5 then
    repackCfgBM qC rVal lVal (natConstBC 1 1 3)
  else
    .projSafe 0

/-- Single-cell lookup branch for `(q₀, s₀)` in `bcTickBM p`, chaining onto `fallback`. -/
def bcBranchCellBM (p : BinaryMachine.Program) (q₀ : Nat) (s₀ : BinaryMachine.Symbol)
    (qVal rVal lVal hVal fallback : BCFunc 1 1) : BCFunc 1 1 :=
  match BinaryMachine.lookup p q₀ s₀ with
  | none => fallback
  | some ins =>
      if ins.1 < p.length && (1 ≤ ins.2 && ins.2 ≤ 5) then
        let qMatch := .safeComp eqLowBC (vec1BC (.projNormal 0)) (vec2 qVal (natConstBC 1 1 q₀))
        let sMatch := .safeComp eqLowBC (vec1BC (.projNormal 0))
          (vec2 hVal (natConstBC 1 1 (encSymBM s₀)))
        condOn qMatch fallback (condOn sMatch fallback (bcApplyInsBM ins.1 ins.2 rVal lVal hVal))
      else
        fallback

/-- Fold all 3 symbols `[none, some false, some true]` for state `q₀` in `bcTickBM p`. -/
def bcBranchStateBM (p : BinaryMachine.Program) (q₀ : Nat)
    (qVal rVal lVal hVal fallback : BCFunc 1 1) : BCFunc 1 1 :=
  bcBranchCellBM p q₀ none qVal rVal lVal hVal
    (bcBranchCellBM p q₀ (some false) qVal rVal lVal hVal
      (bcBranchCellBM p q₀ (some true) qVal rVal lVal hVal fallback))

/-- Fold states `0, …, n - 1` of `p` into a pure-`BC` transition table. -/
def bcFoldStatesBM (p : BinaryMachine.Program) :
    Nat → BCFunc 1 1 → BCFunc 1 1 → BCFunc 1 1 → BCFunc 1 1 → BCFunc 1 1
  | 0, _, _, _, _ => .projSafe 0
  | m + 1, qVal, rVal, lVal, hVal =>
      bcBranchStateBM p m qVal rVal lVal hVal
        (bcFoldStatesBM p m qVal rVal lVal hVal)

/-- Pure-`BC` single absorbing transition `bcTickBM p : BCFunc 1 1` simulating
`(BinaryMachine.tick p (cfg, t)).1` on packed configuration `packCfgBM (bitLen pad) cfg` with
**zero `safeRec` inside the step**. -/
def bcTickBM (p : BinaryMachine.Program) : BCFunc 1 1 :=
  let hVal : BCFunc 1 1 := mod4On (.projSafe 0)
  let rest1 : BCFunc 1 1 := predOn (predOn (.projSafe 0))
  let lVal : BCFunc 1 1 := .safeComp modPow2BC (vec1BC (.projNormal 0)) (vec1BC rest1)
  let rest2 : BCFunc 1 1 := .safeComp shrBC (vec1BC (.projNormal 0)) (vec1BC rest1)
  let rVal : BCFunc 1 1 := .safeComp modPow2BC (vec1BC (.projNormal 0)) (vec1BC rest2)
  let qVal : BCFunc 1 1 := .safeComp shrBC (vec1BC (.projNormal 0)) (vec1BC rest2)
  bcFoldStatesBM p p.length qVal rVal lVal hVal

/-- Configuration width invariant `CfgFitsBM p K cfg`: control state `q < 2 ^ K`, `p.length < 2 ^ K`,
`2 ≤ K`, and both half-tapes fit with 2 bits of headroom (`4 * encHalfBM < 2 ^ K`). -/
def CfgFitsBM (p : BinaryMachine.Program) (K : Nat) (cfg : BinaryMachine.Config) : Prop :=
  2 ≤ K ∧ p.length < 2 ^ K ∧ cfg.1 < 2 ^ K ∧
    4 * encHalfBM cfg.2.1 + 4 ≤ 2 ^ K ∧ 4 * encHalfBM cfg.2.2.2 + 4 ≤ 2 ^ K

private theorem unpack_packCfgBM {K : Nat} (cfg : BinaryMachine.Config)
    (hL : encHalfBM cfg.2.1 < 2 ^ K) (hR : encHalfBM cfg.2.2.2 < 2 ^ K) :
    let packed := packCfgBM K cfg
    packed % 4 = encSymBM cfg.2.2.1 ∧
    (packed / 4) % 2 ^ K = encHalfBM cfg.2.1 ∧
    ((packed / 4) / 2 ^ K) % 2 ^ K = encHalfBM cfg.2.2.2 ∧
    ((packed / 4) / 2 ^ K) / 2 ^ K = cfg.1 := by
  dsimp only [packCfgBM]
  have hH := encSymBM_lt_four cfg.2.2.1
  have hposK : 0 < 2 ^ K := Nat.two_pow_pos K
  set q := cfg.1
  set R := encHalfBM cfg.2.2.2
  set L := encHalfBM cfg.2.1
  set H := encSymBM cfg.2.2.1
  have hd4 : (((q * 2 ^ K + R) * 2 ^ K + L) * 4 + H) / 4 = (q * 2 ^ K + R) * 2 ^ K + L := by
    omega
  have hm4 : (((q * 2 ^ K + R) * 2 ^ K + L) * 4 + H) % 4 = H := by omega
  have hmL : ((q * 2 ^ K + R) * 2 ^ K + L) % 2 ^ K = L := by
    rw [Nat.mul_comm (q * 2 ^ K + R) (2 ^ K), Nat.mul_add_mod, Nat.mod_eq_of_lt hL]
  have hdL : ((q * 2 ^ K + R) * 2 ^ K + L) / 2 ^ K = q * 2 ^ K + R := by
    rw [Nat.mul_comm (q * 2 ^ K + R) (2 ^ K), Nat.mul_add_div hposK,
      Nat.div_eq_of_lt hL, Nat.add_zero]
  have hmR : (q * 2 ^ K + R) % 2 ^ K = R := by
    rw [Nat.mul_comm q (2 ^ K), Nat.mul_add_mod, Nat.mod_eq_of_lt hR]
  have hdR : (q * 2 ^ K + R) / 2 ^ K = q := by
    rw [Nat.mul_comm q (2 ^ K), Nat.mul_add_div hposK, Nat.div_eq_of_lt hR, Nat.add_zero]
  exact ⟨hm4, by rw [hd4, hmL], by rw [hd4, hdL, hmR], by rw [hd4, hdL, hdR]⟩

private theorem evalBC_bcApplyInsBM {p : BinaryMachine.Program} {pad : Nat}
    {cfg : BinaryMachine.Config} (hfit : CfgFitsBM p (bitLen pad) cfg)
    {qNext op : Nat} {rVal lVal hVal : BCFunc 1 1}
    (hr : evalBC rVal (vec1BC pad) (vec1BC (packCfgBM (bitLen pad) cfg)) = encHalfBM cfg.2.2.2)
    (hl : evalBC lVal (vec1BC pad) (vec1BC (packCfgBM (bitLen pad) cfg)) = encHalfBM cfg.2.1)
    (hh : evalBC hVal (vec1BC pad) (vec1BC (packCfgBM (bitLen pad) cfg)) = encSymBM cfg.2.2.1)
    (hop1 : 1 ≤ op) (hop5 : op ≤ 5) :
    ∃ tape', BinaryMachine.action op cfg.2 = some tape' ∧
      evalBC (bcApplyInsBM qNext op rVal lVal hVal)
        (vec1BC pad) (vec1BC (packCfgBM (bitLen pad) cfg)) =
        packCfgBM (bitLen pad) (qNext, tape') := by
  have ⟨_, _, _, hLfit, hRfit⟩ := hfit
  have hRLt : encHalfBM cfg.2.2.2 < 2 ^ bitLen pad := by omega
  have hLLt : encHalfBM cfg.2.1 < 2 ^ bitLen pad := by omega
  have hHlt := encSymBM_lt_four cfg.2.2.1
  have hdiv4 : ∀ v : Nat, v / 2 / 2 = v / 4 := fun _ => by omega
  rcases (by omega : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5) with
    rfl | rfl | rfl | rfl | rfl
  · refine ⟨BinaryMachine.left cfg.2, rfl, ?_⟩
    simp only [bcApplyInsBM, ↓reduceIte, evalBC_repackCfgBM, evalBC_natConstBC, evalBC_pack4On,
      evalBC_predOn, evalBC_mod4On, hr, hl, hh, hdiv4, Nat.mod_eq_of_lt hHlt]
    rw [encHalfBM_div_four, encHalfBM_mod_four]
    have hR' : 4 * encHalfBM cfg.2.2.2 + encSymBM cfg.2.2.1 < 2 ^ bitLen pad := by omega
    have hL' : encHalfBM cfg.2.1.tail < 2 ^ bitLen pad := by
      have := encHalfBM_div_four cfg.2.1; omega
    have hH' := encSymBM_lt_four (cfg.2.1.head?.getD none)
    rw [Nat.mod_eq_of_lt hR', Nat.mod_eq_of_lt hL', Nat.mod_eq_of_lt hH']
    rfl
  · refine ⟨BinaryMachine.right cfg.2, rfl, ?_⟩
    simp only [bcApplyInsBM, Nat.reduceEqDiff, ↓reduceIte, evalBC_repackCfgBM, evalBC_natConstBC,
      evalBC_pack4On, evalBC_predOn, evalBC_mod4On, hr, hl, hh, hdiv4, Nat.mod_eq_of_lt hHlt]
    rw [encHalfBM_div_four, encHalfBM_mod_four]
    have hL' : 4 * encHalfBM cfg.2.1 + encSymBM cfg.2.2.1 < 2 ^ bitLen pad := by omega
    have hR' : encHalfBM cfg.2.2.2.tail < 2 ^ bitLen pad := by
      have := encHalfBM_div_four cfg.2.2.2; omega
    have hH' := encSymBM_lt_four (cfg.2.2.2.head?.getD none)
    rw [Nat.mod_eq_of_lt hR', Nat.mod_eq_of_lt hL', Nat.mod_eq_of_lt hH']
    rfl
  · refine ⟨BinaryMachine.write none cfg.2, rfl, ?_⟩
    simp only [bcApplyInsBM, Nat.reduceEqDiff, ↓reduceIte, evalBC_repackCfgBM, evalBC_natConstBC,
      evalBC_zeroConstBC, hr, hl, Nat.mod_eq_of_lt hRLt, Nat.mod_eq_of_lt hLLt]
    rfl
  · refine ⟨BinaryMachine.write (some false) cfg.2, rfl, ?_⟩
    simp only [bcApplyInsBM, Nat.reduceEqDiff, ↓reduceIte, evalBC_repackCfgBM, evalBC_natConstBC,
      hr, hl, Nat.mod_eq_of_lt hRLt, Nat.mod_eq_of_lt hLLt]
    rfl
  · refine ⟨BinaryMachine.write (some true) cfg.2, rfl, ?_⟩
    simp only [bcApplyInsBM, Nat.reduceEqDiff, ↓reduceIte, evalBC_repackCfgBM, evalBC_natConstBC,
      hr, hl, Nat.mod_eq_of_lt hRLt, Nat.mod_eq_of_lt hLLt]
    rfl

private theorem encSymBM_inj {s₁ s₂ : BinaryMachine.Symbol}
    (h : encSymBM s₁ = encSymBM s₂) : s₁ = s₂ := by
  cases s₁ with
  | none =>
      cases s₂ with
      | none => rfl
      | some b => cases b <;> cases h
  | some b₁ =>
      cases s₂ with
      | none => cases b₁ <;> cases h
      | some b₂ => cases b₁ <;> cases b₂ <;> cases h <;> rfl

private theorem evalBC_bcBranchCellBM {p : BinaryMachine.Program} {pad : Nat}
    {cfg : BinaryMachine.Config} (hfit : CfgFitsBM p (bitLen pad) cfg)
    (q₀ : Nat) (hq₀ : q₀ < p.length) (s₀ : BinaryMachine.Symbol)
    {qVal rVal lVal hVal fallback : BCFunc 1 1}
    (hq : evalBC qVal (vec1BC pad) (vec1BC (packCfgBM (bitLen pad) cfg)) = cfg.1)
    (hr : evalBC rVal (vec1BC pad) (vec1BC (packCfgBM (bitLen pad) cfg)) = encHalfBM cfg.2.2.2)
    (hl : evalBC lVal (vec1BC pad) (vec1BC (packCfgBM (bitLen pad) cfg)) = encHalfBM cfg.2.1)
    (hh : evalBC hVal (vec1BC pad) (vec1BC (packCfgBM (bitLen pad) cfg)) = encSymBM cfg.2.2.1) :
    evalBC (bcBranchCellBM p q₀ s₀ qVal rVal lVal hVal fallback)
      (vec1BC pad) (vec1BC (packCfgBM (bitLen pad) cfg)) =
    if cfg.1 = q₀ ∧ cfg.2.2.1 = s₀ then
      match BinaryMachine.step p cfg with
      | some cfg' => packCfgBM (bitLen pad) cfg'
      | none => evalBC fallback (vec1BC pad) (vec1BC (packCfgBM (bitLen pad) cfg))
    else
      evalBC fallback (vec1BC pad) (vec1BC (packCfgBM (bitLen pad) cfg)) := by
  have ⟨h2K, hpK, hqK, _, _⟩ := hfit
  have h4K : 4 ≤ 2 ^ bitLen pad := Nat.pow_le_pow_right (Nat.le_succ 1) h2K
  dsimp only [bcBranchCellBM]
  cases hlook : BinaryMachine.lookup p q₀ s₀ with
  | none =>
      rcases Decidable.em (cfg.1 = q₀ ∧ cfg.2.2.1 = s₀) with ⟨rfl, rfl⟩ | hne
      · simp only [and_self, ↓reduceIte, BinaryMachine.step, hlook, Option.bind_none]
      · simp only [hne, ↓reduceIte]
  | some ins =>
      rcases Decidable.em (ins.1 < p.length ∧ 1 ≤ ins.2 ∧ ins.2 ≤ 5) with hvalid | hinv
      · have hcond : (ins.1 < p.length && (1 ≤ ins.2 && ins.2 ≤ 5)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hvalid
        simp only [hcond, ↓reduceIte, evalBC_condOn, evalBC_comp12, evalBC_projNormal,
          evalBC_natConstBC, evalBC_eqLowBC, hq, hh]
        dsimp only [vec1BC]
        rw [Nat.mod_eq_of_lt hqK, Nat.mod_eq_of_lt (Nat.lt_trans hq₀ hpK),
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (encSymBM_lt_four _) h4K),
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (encSymBM_lt_four _) h4K)]
        have h1m : 1 % 2 ≠ 0 := by decide
        rcases Decidable.em (cfg.1 = q₀) with hqe | hqne
        · subst hqe
          simp only [↓reduceIte, h1m, true_and]
          rcases Decidable.em (cfg.2.2.1 = s₀) with hse | hsne
          · subst hse
            simp only [↓reduceIte, h1m]
            obtain ⟨tape', hact, heval⟩ :=
              evalBC_bcApplyInsBM hfit hr hl hh hvalid.2.1 hvalid.2.2
            simp only [BinaryMachine.step, hlook, Option.bind_some, hvalid.1, ↓reduceIte, hact,
              Option.map_some]
            exact heval
          · have henc_ne : encSymBM cfg.2.2.1 ≠ encSymBM s₀ :=
              fun he => hsne (encSymBM_inj he)
            simp only [hsne, henc_ne, ↓reduceIte]
        · simp only [hqne, false_and, ↓reduceIte]
      · have hcond : (ins.1 < p.length && (1 ≤ ins.2 && ins.2 ≤ 5)) = false := by
          rcases Decidable.em ((ins.1 < p.length && (1 ≤ ins.2 && ins.2 ≤ 5)) = true) with ht | hf
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact absurd ht hinv
          · exact Bool.eq_false_iff.mpr hf
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        rcases Decidable.em (cfg.1 = q₀ ∧ cfg.2.2.1 = s₀) with ⟨rfl, rfl⟩ | hne
        · simp only [and_self, ↓reduceIte, BinaryMachine.step, hlook, Option.bind_some]
          rcases Decidable.em (ins.1 < p.length) with hlt | hnlt
          · simp only [hlt, ↓reduceIte]
            have hactNone : BinaryMachine.action ins.2 cfg.2 = none := by
              unfold BinaryMachine.action
              rcases Decidable.em (ins.2 = 1) with h1 | h1
              · exfalso; exact hinv ⟨hlt, by omega, by omega⟩
              · rcases Decidable.em (ins.2 = 2) with h2 | h2
                · exfalso; exact hinv ⟨hlt, by omega, by omega⟩
                · rcases Decidable.em (ins.2 = 3) with h3 | h3
                  · exfalso; exact hinv ⟨hlt, by omega, by omega⟩
                  · rcases Decidable.em (ins.2 = 4) with h4 | h4
                    · exfalso; exact hinv ⟨hlt, by omega, by omega⟩
                    · rcases Decidable.em (ins.2 = 5) with h5 | h5
                      · exfalso; exact hinv ⟨hlt, by omega, by omega⟩
                      · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
            simp only [hactNone, Option.map_none]
          · simp only [hnlt, ↓reduceIte]
        · simp only [hne, ↓reduceIte]

private theorem evalBC_bcFoldStatesBM {p : BinaryMachine.Program} {pad : Nat}
    {cfg : BinaryMachine.Config} (hfit : CfgFitsBM p (bitLen pad) cfg)
    {qVal rVal lVal hVal : BCFunc 1 1}
    (hq : evalBC qVal (vec1BC pad) (vec1BC (packCfgBM (bitLen pad) cfg)) = cfg.1)
    (hr : evalBC rVal (vec1BC pad) (vec1BC (packCfgBM (bitLen pad) cfg)) = encHalfBM cfg.2.2.2)
    (hl : evalBC lVal (vec1BC pad) (vec1BC (packCfgBM (bitLen pad) cfg)) = encHalfBM cfg.2.1)
    (hh : evalBC hVal (vec1BC pad) (vec1BC (packCfgBM (bitLen pad) cfg)) = encSymBM cfg.2.2.1) :
    ∀ m : Nat, m ≤ p.length →
      evalBC (bcFoldStatesBM p m qVal rVal lVal hVal)
        (vec1BC pad) (vec1BC (packCfgBM (bitLen pad) cfg)) =
      if cfg.1 < m then
        match BinaryMachine.step p cfg with
        | some cfg' => packCfgBM (bitLen pad) cfg'
        | none => packCfgBM (bitLen pad) cfg
      else
        packCfgBM (bitLen pad) cfg
  | 0, _ => by simp only [bcFoldStatesBM, Nat.not_lt_zero, ↓reduceIte]; rfl
  | m + 1, hm => by
      have hm_lt : m < p.length := by omega
      have ih := evalBC_bcFoldStatesBM hfit hq hr hl hh m (by omega)
      dsimp only [bcFoldStatesBM, bcBranchStateBM]
      rw [evalBC_bcBranchCellBM hfit m hm_lt none hq hr hl hh,
        evalBC_bcBranchCellBM hfit m hm_lt (some false) hq hr hl hh,
        evalBC_bcBranchCellBM hfit m hm_lt (some true) hq hr hl hh, ih]
      rcases Decidable.em (cfg.1 = m) with rfl | hne
      · have hnot : ¬(cfg.1 < cfg.1) := Nat.lt_irrefl _
        have hlt_s : cfg.1 < cfg.1 + 1 := Nat.lt_succ_self _
        simp only [true_and, hnot, hlt_s, ↓reduceIte]
        have hexh : cfg.2.2.1 = none ∨ cfg.2.2.1 = some false ∨ cfg.2.2.1 = some true := by
          cases cfg.2.2.1 with
          | none => exact Or.inl rfl
          | some b => cases b; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
        rcases hexh with hsym | hsym | hsym <;> simp only [hsym, ↓reduceIte, reduceCtorEq,
          Option.some.injEq, Bool.false_eq_true]
      · simp only [hne, false_and, ↓reduceIte]
        have hiff : (cfg.1 < m) ↔ (cfg.1 < m + 1) := by omega
        rcases Decidable.em (cfg.1 < m) with hlt | hnlt
        · have hlt1 : cfg.1 < m + 1 := hiff.mp hlt
          simp only [hlt, hlt1, ↓reduceIte]
        · have hnlt1 : ¬(cfg.1 < m + 1) := fun h => hnlt (hiff.mpr h)
          simp only [hnlt, hnlt1, ↓reduceIte]

/-- **Exact Single-Tick Simulation (`evalBC_bcTickBM`):**
Whenever `CfgFitsBM p (bitLen pad) cfg` holds, `bcTickBM p` advances `packCfgBM` by one absorbing
`BinaryMachine.tick p` transition. -/
theorem evalBC_bcTickBM {p : BinaryMachine.Program} {pad : Nat} {cfg : BinaryMachine.Config}
    (hfit : CfgFitsBM p (bitLen pad) cfg) (cnt : Nat) :
    evalBC (bcTickBM p) (vec1BC pad) (vec1BC (packCfgBM (bitLen pad) cfg)) =
      packCfgBM (bitLen pad) (BinaryMachine.tick p (cfg, cnt)).1 := by
  set P := packCfgBM (bitLen pad) cfg
  have ⟨_, _, _, hLfit, hRfit⟩ := hfit
  obtain ⟨hH, hL, hR, hQ⟩ := unpack_packCfgBM (K := bitLen pad) cfg (by omega) (by omega)
  have hdiv4 : P / 2 / 2 = P / 4 := by omega
  have hh_ev : evalBC (mod4On (.projSafe 0)) (vec1BC pad) (vec1BC P) = encSymBM cfg.2.2.1 := by
    rw [evalBC_mod4On]; exact hH
  have hl_ev : evalBC (.safeComp modPow2BC (vec1BC (.projNormal 0))
      (vec1BC (predOn (predOn (.projSafe 0))))) (vec1BC pad) (vec1BC P) = encHalfBM cfg.2.1 := by
    simp only [evalBC_comp11, evalBC_projNormal, evalBC_predOn, evalBC_projSafe, evalBC_modPow2BC]
    dsimp only [vec1BC]; rw [hdiv4]; exact hL
  have hr_ev : evalBC (.safeComp modPow2BC (vec1BC (.projNormal 0))
      (vec1BC (.safeComp shrBC (vec1BC (.projNormal 0))
        (vec1BC (predOn (predOn (.projSafe 0))))))) (vec1BC pad) (vec1BC P) =
      encHalfBM cfg.2.2.2 := by
    simp only [evalBC_comp11, evalBC_projNormal, evalBC_predOn, evalBC_projSafe, evalBC_shrBC,
      evalBC_modPow2BC]
    dsimp only [vec1BC]; rw [hdiv4]; exact hR
  have hq_ev : evalBC (.safeComp shrBC (vec1BC (.projNormal 0))
      (vec1BC (.safeComp shrBC (vec1BC (.projNormal 0))
        (vec1BC (predOn (predOn (.projSafe 0))))))) (vec1BC pad) (vec1BC P) = cfg.1 := by
    simp only [evalBC_comp11, evalBC_projNormal, evalBC_predOn, evalBC_projSafe, evalBC_shrBC]
    dsimp only [vec1BC]; rw [hdiv4]; exact hQ
  dsimp only [bcTickBM]
  rw [evalBC_bcFoldStatesBM hfit hq_ev hr_ev hl_ev hh_ev p.length (Nat.le_refl _)]
  rcases Decidable.em (cfg.1 < p.length) with hql | hql
  · simp only [hql, ↓reduceIte, BinaryMachine.tick]
    cases BinaryMachine.step p cfg <;> rfl
  · simp only [hql, ↓reduceIte, BinaryMachine.tick]
    have hnone : BinaryMachine.lookup p cfg.1 cfg.2.2.1 = none := by
      unfold BinaryMachine.lookup
      rw [List.getElem?_eq_none (by omega)]
      rfl
    simp only [BinaryMachine.step, hnone, Option.bind_none]

/-- Pure-normal zero test `isZeroNormBC : BCFunc 1 0` returning `1` on `0` and `0` on `z > 0`. -/
def isZeroNormBC : BCFunc 1 0 :=
  .safeRec (oneConstBC 0 0) (zeroConstBC 1 1) (zeroConstBC 1 1)

/-- Exact evaluation of `isZeroNormBC`. -/
@[simp] theorem evalBC_isZeroNormBC (z : Nat) :
    evalBC isZeroNormBC (vec1BC z) emptyEnv = if z = 0 then 1 else 0 := by
  rw [isZeroNormBC, evalBC_safeRec1]
  simp only [evalBC_oneConstBC, evalBC_zeroConstBC]
  cases z with
  | zero => rw [evalSafeRec_zero]; rfl
  | succ m =>
      rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero m)]
      rcases Decidable.em ((m + 1) % 2 = 0) with hm | hm <;>
        simp only [hm, Nat.succ_ne_zero m, ↓reduceIte]

/-- Pure-normal encoder `encWord4FromBC : BCFunc 1 0` mapping `encodeWordBC w` directly to
`encHalfBM (w.map some)` (`[] ↦ 0`, `false :: ws ↦ 4v + 2`, `true :: ws ↦ 4v + 3`). -/
def encWord4FromBC : BCFunc 1 0 :=
  .safeRec (zeroConstBC 0 0)
    (s0On (s1On (.projSafe 0)))
    (condOn (.safeComp isZeroNormBC (vec1BC (.projNormal 0)) emptyEnv)
      (s1On (s1On (.projSafe 0)))
      (zeroConstBC 1 1))

/-- Exact evaluation of `encWord4FromBC` on `encodeWordBC w`. -/
@[simp] theorem evalBC_encWord4FromBC :
    ∀ w : Word, evalBC encWord4FromBC (vec1BC (encodeWordBC w)) emptyEnv = encHalfBM (w.map some)
  | [] => by
      rw [encWord4FromBC, evalBC_safeRec1, encodeWordBC]
      rw [evalSafeRec_pos _ _ _ (by omega)]
      simp only [Nat.one_mod, Nat.one_ne_zero, ↓reduceIte, Nat.div_self Nat.zero_lt_two,
        evalBC_condOn, evalBC_comp10, evalBC_projNormal, evalBC_isZeroNormBC, evalBC_zeroConstBC]
      rfl
  | false :: ws => by
      have hpos := encodeWordBC_pos ws
      have ih := evalBC_encWord4FromBC ws
      rw [encWord4FromBC, evalBC_safeRec1] at ih ⊢
      simp only [encodeWordBC, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [evalSafeRec_s0 _ _ _ (by omega), ih]
      simp only [evalBC_s0On, evalBC_s1On, evalBC_projSafe, consEnv_zero, List.map_cons,
        encHalfBM, encSymBM]
      omega
  | true :: ws => by
      have hpos := encodeWordBC_pos ws
      have ih := evalBC_encWord4FromBC ws
      rw [encWord4FromBC, evalBC_safeRec1] at ih ⊢
      simp only [encodeWordBC, ↓reduceIte]
      rw [evalSafeRec_s1, ih]
      have hnz : encodeWordBC ws ≠ 0 := by omega
      simp only [evalBC_condOn, evalBC_comp10, evalBC_projNormal, evalBC_isZeroNormBC,
        evalBC_s1On, evalBC_projSafe, consEnv_zero, evalBC_zeroConstBC]
      dsimp only [vec1BC]
      simp only [hnz, ↓reduceIte, List.map_cons, encHalfBM, encSymBM]
      omega

/-- Pure-normal initial configuration builder `bcInitCfgBM : BCFunc 2 0` mapping
`(encodeWordBC w, pad ;)` to `packCfgBM (bitLen pad) (BinaryMachine.initial w)`. -/
def bcInitCfgBM : BCFunc 2 0 :=
  let x := BCFunc.projNormal (m := 2) (n := 0) 0
  let pad := BCFunc.projNormal (m := 2) (n := 0) 1
  let isEmptyW := .safeComp isZeroNormBC (vec1BC (predOn x)) emptyEnv
  let hInit := condOn x (natConstBC 2 0 2) (natConstBC 2 0 3)
  let rInit := .safeComp encWord4FromBC (vec1BC (predOn x)) emptyEnv
  let rShifted := .safeComp shlBC (vec1BC pad) (vec1BC rInit)
  let packedNonEmpty := pack4On rShifted hInit
  condOn isEmptyW packedNonEmpty (zeroConstBC 2 0)

/-- Exact evaluation of `bcInitCfgBM` on `(encodeWordBC w, pad)`. -/
theorem evalBC_bcInitCfgBM (w : Word) (pad : Nat) :
    evalBC bcInitCfgBM (vec2 (encodeWordBC w) pad) emptyEnv =
      packCfgBM (bitLen pad) (BinaryMachine.initial w) := by
  dsimp only [bcInitCfgBM]
  rw [evalBC_condOn]
  simp only [evalBC_comp10, evalBC_predOn, evalBC_projNormal, vec2_zero_bc, vec2_one_bc,
    evalBC_isZeroNormBC, evalBC_zeroConstBC, evalBC_pack4On, evalBC_comp11, evalBC_shlBC,
    evalBC_condOn, evalBC_natConstBC]
  cases w with
  | nil =>
      simp only [encodeWordBC, Nat.div_eq_of_lt (by omega : 1 < 2), ↓reduceIte]
      have h1m : 1 % 2 ≠ 0 := by decide
      simp only [h1m, ↓reduceIte, BinaryMachine.initial, packCfgBM, List.map_nil, List.head?_nil,
        Option.getD_none, List.tail_nil, encHalfBM, encSymBM, Nat.zero_mul, Nat.add_zero]
  | cons b ws =>
      have hpos := encodeWordBC_pos ws
      have hdiv : encodeWordBC (b :: ws) / 2 = encodeWordBC ws := by
        simp only [encodeWordBC]; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have hnz : encodeWordBC ws ≠ 0 := by omega
      rw [hdiv]
      simp only [hnz, ↓reduceIte, evalBC_encWord4FromBC]
      have hpar : (if encodeWordBC (b :: ws) % 2 = 0 then 2 else 3) % 4 =
          encSymBM (some b) := by
        simp only [encodeWordBC, encSymBM]
        cases b
        · have hev : (2 * encodeWordBC ws + 0) % 2 = 0 := by omega
          simp only [Bool.false_eq_true, ↓reduceIte, hev]
        · have hodd : (2 * encodeWordBC ws + 1) % 2 ≠ 0 := by omega
          simp only [↓reduceIte, hodd]
      rw [hpar]
      simp only [BinaryMachine.initial, packCfgBM, List.map_cons, List.head?_cons,
        Option.getD_some, List.tail_cons, encHalfBM, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      rw [Nat.mul_comm (2 ^ bitLen pad), Nat.mul_comm 4]

/-- Step function for `bcDecodePrefixLoop`: scans cell `j = |pad| - 1 - |z'|` via `remShiftNormBC`
and `shr4BC`, resetting to `1` on blank (`0`) and shifting `0`/`1` on `some false`/`some true`. -/
private def stepDecodeTapeBM : BCFunc 2 2 :=
  let d : BCFunc 2 0 := remShiftNormBC
  let shifted : BCFunc 2 2 := .safeComp shr4BC (vec1BC d) (vec1BC (.projSafe 1))
  condOn shifted
    (condOn (predOn shifted) (oneConstBC 2 2) (s0On (.projSafe 0)))
    (s1On (.projSafe 0))

/-- Auxiliary base-4 right-to-left prefix decoder `(z, pad ; hr) ↦ encodeWordBC (readTapePrefix ...)`. -/
private def bcDecodePrefixLoop : BCFunc 2 1 :=
  .safeRec (oneConstBC 1 1) stepDecodeTapeBM stepDecodeTapeBM

/-- Safe output word extractor `bcDecodeTapeBM : BCFunc 1 1` mapping `(pad ; packCfgBM K cfg)` to
`encodeWordBC (tapeWord cfg.2)` whenever `cfg` fits in `K = bitLen pad` and `(cfg.2.2.1 :: cfg.2.2.2).length ≤ K`. -/
def bcDecodeTapeBM : BCFunc 1 1 :=
  let hVal : BCFunc 1 1 := mod4On (.projSafe 0)
  let rest1 : BCFunc 1 1 := predOn (predOn (.projSafe 0))
  let rest2 : BCFunc 1 1 := .safeComp shrBC (vec1BC (.projNormal 0)) (vec1BC rest1)
  let rVal : BCFunc 1 1 := .safeComp modPow2BC (vec1BC (.projNormal 0)) (vec1BC rest2)
  let hrVal : BCFunc 1 1 := pack4On rVal hVal
  .safeComp bcDecodePrefixLoop (vec2 (.projNormal 0) (.projNormal 0)) (vec1BC hrVal)

private theorem encHalfBM_cell_at :
    ∀ (cells : List BinaryMachine.Symbol) (j : Nat),
      (encHalfBM cells / 4 ^ j) % 4 =
        if h : j < cells.length then encSymBM cells[j] else 0
  | [], j => by
      simp only [encHalfBM, Nat.zero_div, Nat.zero_mod, List.length_nil, Nat.not_lt_zero,
        ↓reduceDIte]
  | s :: ss, 0 => by
      have hlt := encSymBM_lt_four s
      simp only [Nat.pow_zero, Nat.div_one, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte,
        List.getElem_cons_zero, encHalfBM]
      omega
  | s :: ss, j + 1 => by
      have hlt := encSymBM_lt_four s
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      have hd : (4 * encHalfBM ss + encSymBM s) / 4 = encHalfBM ss := by omega
      simp only [encHalfBM, hd, encHalfBM_cell_at ss j, List.length_cons, List.getElem_cons_succ]
      rcases Decidable.em (j < ss.length) with hj | hj
      · have hj1 : j + 1 < ss.length + 1 := by omega
        simp only [hj, hj1, ↓reduceDIte]
      · have hnj1 : ¬(j + 1 < ss.length + 1) := by omega
        simp only [hj, hnj1, ↓reduceDIte]

private theorem drop_eq_getElem_cons :
    ∀ (xs : List BinaryMachine.Symbol) (j : Nat) (hj : j < xs.length),
      xs.drop j = xs[j] :: xs.drop (j + 1)
  | [], _, hj => by simp at hj
  | _ :: _, 0, _ => rfl
  | _ :: xs, j + 1, hj => drop_eq_getElem_cons xs j (by simp at hj; omega)

/-- Exact correctness of `bcDecodeTapeBM`: recovers `encodeWordBC (tapeWord cfg.2)`. -/
theorem evalBC_bcDecodeTapeBM {pad : Nat} {cfg : BinaryMachine.Config}
    (hL : encHalfBM cfg.2.1 < 2 ^ bitLen pad)
    (hR : encHalfBM cfg.2.2.2 < 2 ^ bitLen pad)
    (hlen : (cfg.2.2.1 :: cfg.2.2.2).length ≤ bitLen pad) :
    evalBC bcDecodeTapeBM (vec1BC pad) (vec1BC (packCfgBM (bitLen pad) cfg)) =
      encodeWordBC (tapeWord cfg.2) := by
  set K := bitLen pad
  set P := packCfgBM K cfg
  obtain ⟨hH, _, hRm, _⟩ := unpack_packCfgBM cfg hL hR
  have hdiv4 : P / 2 / 2 = P / 4 := by omega
  set cells := cfg.2.2.1 :: cfg.2.2.2
  have hhr : evalBC (pack4On
      (.safeComp modPow2BC (vec1BC (.projNormal 0))
        (vec1BC (.safeComp shrBC (vec1BC (.projNormal 0)) (vec1BC (predOn (predOn (.projSafe 0)))))))
      (mod4On (.projSafe 0))) (vec1BC pad) (vec1BC P) = encHalfBM cells := by
    simp only [evalBC_pack4On, evalBC_comp11, evalBC_projNormal, evalBC_predOn, evalBC_projSafe,
      evalBC_shrBC, evalBC_modPow2BC, evalBC_mod4On]
    dsimp only [vec1BC]
    rw [hdiv4, hRm, hH, Nat.mod_eq_of_lt (encSymBM_lt_four _)]
    rfl
  dsimp only [bcDecodeTapeBM]
  rw [evalBC_comp21]
  simp only [evalBC_projNormal, hhr]
  rw [bcDecodePrefixLoop, evalBC_safeRec2, evalBC_oneConstBC]
  have hloop : ∀ cur : Nat, bitLen cur ≤ K →
      evalSafeRec 1
        (fun z' prev => evalBC stepDecodeTapeBM (vec2 z' pad) (consEnv prev (vec1BC (encHalfBM cells))))
        (fun z' prev => evalBC stepDecodeTapeBM (vec2 z' pad) (consEnv prev (vec1BC (encHalfBM cells))))
        cur = encodeWordBC (readTapePrefix (cells.drop (K - bitLen cur))) := by
    intro cur
    induction cur using Nat.strongRecOn with
    | ind cur ih =>
        intro hle
        cases cur with
        | zero =>
            rw [evalSafeRec_zero, bitLen_zero, Nat.sub_zero, List.drop_of_length_le hlen]
            rfl
        | succ c =>
            have hbit : bitLen (c + 1) = bitLen ((c + 1) / 2) + 1 :=
              bitLen_pos (Nat.succ_ne_zero c)
            set m := bitLen ((c + 1) / 2)
            have hmK : m < K := by omega
            have hsub := ih ((c + 1) / 2) (by omega) (by omega)
            set j := K - (m + 1)
            have hj_succ : K - m = j + 1 := by omega
            set prev := encodeWordBC (readTapePrefix (cells.drop (j + 1)))
            have hst : evalBC stepDecodeTapeBM (vec2 ((c + 1) / 2) pad)
                (consEnv prev (vec1BC (encHalfBM cells))) =
                encodeWordBC (readTapePrefix (cells.drop j)) := by
              simp only [stepDecodeTapeBM, evalBC_condOn, evalBC_predOn, evalBC_comp11,
                evalBC_projNormal, evalBC_projSafe, vec2_zero_bc, vec2_one_bc, consEnv_zero,
                consEnv_one, evalBC_remShiftNormBC, evalBC_shr4BC, bitLen_div_two_pow,
                evalBC_oneConstBC, evalBC_s0On, evalBC_s1On]
              dsimp only [vec1BC]
              set q := encHalfBM cells / 4 ^ j
              have hq_mod4 : q % 4 = if h : j < cells.length then encSymBM cells[j] else 0 :=
                encHalfBM_cell_at cells j
              have hq_par : q % 2 = (q % 4) % 2 := by omega
              have hq_div2 : (q / 2) % 2 = (q % 4) / 2 := by omega
              rcases Decidable.em (j < cells.length) with hj | hnj
              · simp only [hj, ↓reduceDIte] at hq_mod4
                rw [drop_eq_getElem_cons cells j hj]
                cases hcell : cells[j] with
                | none =>
                    rw [hcell, encSymBM] at hq_mod4
                    have hp0 : q % 2 = 0 := by omega
                    have hp1 : (q / 2) % 2 = 0 := by omega
                    simp only [hp0, hp1, ↓reduceIte, readTapePrefix, encodeWordBC]
                | some b =>
                    cases b with
                    | false =>
                        rw [hcell, encSymBM] at hq_mod4
                        have hp0 : q % 2 = 0 := by omega
                        have hp1 : (q / 2) % 2 ≠ 0 := by omega
                        simp only [hp0, hp1, ↓reduceIte, readTapePrefix, encodeWordBC,
                          Bool.false_eq_true, Nat.add_zero, prev]
                    | true =>
                        rw [hcell, encSymBM] at hq_mod4
                        have hp0 : q % 2 ≠ 0 := by omega
                        simp only [hp0, ↓reduceIte, readTapePrefix, encodeWordBC, prev]
              · simp only [hnj, ↓reduceDIte] at hq_mod4
                have hp0 : q % 2 = 0 := by omega
                have hp1 : (q / 2) % 2 = 0 := by omega
                rw [List.drop_of_length_le (by omega : cells.length ≤ j)]
                simp only [hp0, hp1, ↓reduceIte, readTapePrefix, encodeWordBC]
            change evalSafeRec 1 _ _ (c + 1) =
              encodeWordBC (readTapePrefix (cells.drop (K - bitLen (c + 1))))
            have hsub' : evalSafeRec 1
                (fun z' prev =>
                  evalBC stepDecodeTapeBM (vec2 z' pad) (consEnv prev (vec1BC (encHalfBM cells))))
                (fun z' prev =>
                  evalBC stepDecodeTapeBM (vec2 z' pad) (consEnv prev (vec1BC (encHalfBM cells))))
                ((c + 1) / 2) = prev := by
              rw [hsub]
              dsimp only [prev]
              rw [← hj_succ]
            rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c), hbit]
            have hk_eq : K - (m + 1) = j := rfl
            rw [hk_eq]
            rcases Decidable.em ((c + 1) % 2 = 0) with hm0 | hm0 <;>
              simp only [hm0, ↓reduceIte, hsub', hst]
  have hfin := hloop pad (Nat.le_refl K)
  simpa only [K, Nat.sub_self, List.drop_zero, tapeWord] using hfin

/-- Iterate `bcTickBM p` along normal clock `clock` with fixed normal width pad `pad`:
`(clock, pad ; initCfg) ↦ packCfgBM (bitLen pad) (boundedRun p (bitLen clock) initCfg).1`. -/
def bcRunTicksBM (p : BinaryMachine.Program) : BCFunc 2 1 :=
  let stepTick : BCFunc 2 2 :=
    .safeComp (bcTickBM p) (vec1BC (.projNormal 1)) (vec1BC (.projSafe 0))
  .safeRec (.projSafe 0) stepTick stepTick

/-- Clock polynomial `clockPolyBM c d` giving `c * (|w| + 1) ^ d ≤ (clockPolyBM c d).eval |encodeWordNZ w|`. -/
def clockPolyBM (c d : Nat) : PolyBound :=
  ⟨c + 1, d, Nat.succ_pos c⟩

/-- Pure-normal clock builder `clockPadBM c d : BCFunc 1 0` on `encodeWordNZ w`. -/
def clockPadBM (c d : Nat) : BCFunc 1 0 :=
  polyPadBC 1 (clockPolyBM c d)

/-- Pure-normal width pad builder `spacePadBM p c d : BCFunc 1 0` on `encodeWordNZ w`, built from
`clockPadBM c d` and input `x` so `bitLen spacePad ≥ 2 * (|x| + |clock|) + p.length + 6`. -/
def spacePadBM (p : BinaryMachine.Program) (c d : Nat) : BCFunc 1 0 :=
  let xPlusClock := .safeComp concatOnesNormBC (vec2 (.projNormal 0) (clockPadBM c d)) emptyEnv
  let doubled := .safeComp concatOnesNormBC (vec2 xPlusClock xPlusClock) emptyEnv
  iterS1BC (p.length + 6) doubled

/-- **Direct `BinaryMachine → BC` Transducer Simulator (`bcSimulatesBM p c d : BCFunc 1 0`):**
Simulates `BinaryMachine.Program` `p` clocked by `c * (|w| + 1) ^ d` transitions using **only safe
recursion on notation** over the unary clock word built from normal input `encodeWordNZ w`. -/
def bcSimulatesBM (p : BinaryMachine.Program) (c d : Nat) : BCFunc 1 0 :=
  let clock := clockPadBM c d
  let pad := spacePadBM p c d
  let initCfg := .safeComp bcInitCfgBM (vec2 (.projNormal 0) pad) emptyEnv
  let finalCfg := .safeComp (bcRunTicksBM p) (vec2 clock pad) (vec1BC initCfg)
  .safeComp bcDecodeTapeBM (vec1BC pad) (vec1BC finalCfg)

private theorem tick_preserves_bounds (p : BinaryMachine.Program) (s : BinaryMachine.Config × Nat)
    (B : Nat) (hq : s.1.1 < p.length + 1)
    (hL : s.1.2.1.length ≤ B) (hR : s.1.2.2.2.length ≤ B) :
    (BinaryMachine.tick p s).1.1 < p.length + 1 ∧
    (BinaryMachine.tick p s).1.2.1.length ≤ B + 1 ∧
    (BinaryMachine.tick p s).1.2.2.2.length ≤ B + 1 := by
  unfold BinaryMachine.tick BinaryMachine.step
  cases hlook : BinaryMachine.lookup p s.1.1 s.1.2.2.1 with
  | none =>
      simp only [Option.bind_none]
      exact ⟨hq, by omega, by omega⟩
  | some ins =>
      simp only [Option.bind_some]
      rcases Decidable.em (ins.1 < p.length) with hlt | hnlt
      · simp only [hlt, ↓reduceIte]
        unfold BinaryMachine.action
        rcases Decidable.em (ins.2 = 1) with h1 | h1
        · simp only [h1, Nat.reduceEqDiff, ↓reduceIte, Option.map_some, BinaryMachine.left,
            List.length_tail, List.length_cons]
          exact ⟨by omega, by omega, by omega⟩
        · rcases Decidable.em (ins.2 = 2) with h2 | h2
          · simp only [h2, Nat.reduceEqDiff, ↓reduceIte, Option.map_some, BinaryMachine.right,
              List.length_cons, List.length_tail]
            exact ⟨by omega, by omega, by omega⟩
          · rcases Decidable.em (ins.2 = 3) with h3 | h3
            · simp only [h3, Nat.reduceEqDiff, ↓reduceIte, Option.map_some, BinaryMachine.write]
              exact ⟨by omega, by omega, by omega⟩
            · rcases Decidable.em (ins.2 = 4) with h4 | h4
              · simp only [h4, Nat.reduceEqDiff, ↓reduceIte, Option.map_some, BinaryMachine.write]
                exact ⟨by omega, by omega, by omega⟩
              · rcases Decidable.em (ins.2 = 5) with h5 | h5
                · simp only [h5, Nat.reduceEqDiff, ↓reduceIte, Option.map_some, BinaryMachine.write]
                  exact ⟨by omega, by omega, by omega⟩
                · simp only [h1, h2, h3, h4, h5, ↓reduceIte, Option.map_none]
                  exact ⟨hq, by omega, by omega⟩
      · simp only [hnlt, ↓reduceIte]
        exact ⟨hq, by omega, by omega⟩

private theorem boundedRun_tape_bounds (p : BinaryMachine.Program) (w : Word) :
    ∀ t : Nat,
      (BinaryMachine.boundedRun p t (BinaryMachine.initial w)).1.1 < p.length + 1 ∧
      (BinaryMachine.boundedRun p t (BinaryMachine.initial w)).1.2.1.length ≤ w.length + t ∧
      (BinaryMachine.boundedRun p t (BinaryMachine.initial w)).1.2.2.2.length ≤ w.length + t
  | 0 => by
      change (BinaryMachine.initial w).1 < p.length + 1 ∧
        (BinaryMachine.initial w).2.1.length ≤ w.length + 0 ∧
        (BinaryMachine.initial w).2.2.2.length ≤ w.length + 0
      simp only [BinaryMachine.initial, List.length_nil, List.length_tail, List.length_map,
        Nat.add_zero]
      exact ⟨Nat.succ_pos _, Nat.zero_le _, Nat.sub_le _ _⟩
  | t + 1 => by
      rw [BinaryMachine.boundedRun_succ]
      obtain ⟨hq, hL, hR⟩ := boundedRun_tape_bounds p w t
      obtain ⟨hq', hL', hR'⟩ := tick_preserves_bounds p _ (w.length + t) hq hL hR
      exact ⟨hq', by omega, by omega⟩

private theorem lt_two_pow_self_bc (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
      rw [Nat.pow_succ]
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega

/-- **Unconditional Trajectory Theorem (`bcSimulatesBM_boundedRun_eq`):**
For every `p : BinaryMachine.Program`, `c d : Nat`, and `w : Word`, `bcSimulatesBM p c d` executes
`T ≥ c * (w.length + 1) ^ d` transitions of `BinaryMachine.boundedRun` and decodes `tapeWord`. -/
theorem bcSimulatesBM_boundedRun_eq (p : BinaryMachine.Program) (c d : Nat) (w : Word) :
    let T := bitLen (evalBC (clockPadBM c d) (vec1BC (encodeWordNZ w)) emptyEnv)
    c * (w.length + 1) ^ d ≤ T ∧
      decodeWordNZ (evalBC (bcSimulatesBM p c d) (vec1BC (encodeWordNZ w)) emptyEnv) =
        tapeWord (BinaryMachine.boundedRun p T (BinaryMachine.initial w)).1.2 := by
  set x := encodeWordNZ w
  have hx_bc : x = encodeWordBC w := (encodeWordBC_eq_encodeWordNZ w).symm
  have hx_len : bitLen x = w.length + 1 := by rw [hx_bc, bitLen_encodeWordBC]
  set clock := evalBC (clockPadBM c d) (vec1BC x) emptyEnv
  set T := bitLen clock
  have hT_ge : c * (w.length + 1) ^ d ≤ T := by
    have hp := eval_sumBitLen_le_bitLen_polyPadBC 1 (clockPolyBM c d) (vec1BC x)
    have hsum : sumBitLen (vec1BC x) = w.length + 1 := by
      simp only [sumBitLen, hx_len]
    rw [hsum] at hp
    simp only [clockPolyBM, PolyBound.eval] at hp
    have hpow_le : (w.length + 1) ^ d ≤ (w.length + 1 + 1) ^ d :=
      Nat.pow_le_pow_left (by omega) d
    have hmul_le : c * (w.length + 1) ^ d ≤ (c + 1) * (w.length + 1 + 1) ^ d :=
      Nat.mul_le_mul (by omega) hpow_le
    exact Nat.le_trans hmul_le hp
  set pad := evalBC (spacePadBM p c d) (vec1BC x) emptyEnv
  set K := bitLen pad
  have hK_eq : K = 2 * (bitLen x + T) + (p.length + 6) := by
    dsimp only [K, pad, spacePadBM]
    rw [bitLen_evalBC_iterS1BC, evalBC_comp20, evalBC_concatOnesNormBC, bitLen_onesWord,
      evalBC_comp20, evalBC_projNormal, evalBC_concatOnesNormBC, bitLen_onesWord]
    dsimp only [vec1BC, clock, T]
    omega
  refine ⟨hT_ge, ?_⟩
  have hfit_step : ∀ t : Nat, t ≤ T →
      CfgFitsBM p K (BinaryMachine.boundedRun p t (BinaryMachine.initial w)).1 := by
    intro t ht
    obtain ⟨hq, hL, hR⟩ := boundedRun_tape_bounds p w t
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · have hp_le : 2 ^ p.length ≤ 2 ^ K :=
        Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : p.length ≤ K)
      exact Nat.lt_of_lt_of_le (lt_two_pow_self_bc p.length) hp_le
    · have hp1_le : 2 ^ (p.length + 1) ≤ 2 ^ K :=
        Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : p.length + 1 ≤ K)
      exact Nat.lt_of_lt_of_le (Nat.lt_trans hq (lt_two_pow_self_bc (p.length + 1))) hp1_le
    · have hl1 := encHalfBM_lt_pow (BinaryMachine.boundedRun p t (BinaryMachine.initial w)).1.2.1
      have hexp : 2 * (BinaryMachine.boundedRun p t (BinaryMachine.initial w)).1.2.1.length + 3 ≤ K := by
        omega
      have hp2 : 2 ^ (2 * (BinaryMachine.boundedRun p t (BinaryMachine.initial w)).1.2.1.length + 3) ≤
          2 ^ K := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hexp
      rw [Nat.pow_add] at hp2
      have h8 : (2 : Nat) ^ 3 = 8 := by decide
      rw [h8] at hp2
      omega
    · have hr1 := encHalfBM_lt_pow (BinaryMachine.boundedRun p t (BinaryMachine.initial w)).1.2.2.2
      have hexp : 2 * (BinaryMachine.boundedRun p t (BinaryMachine.initial w)).1.2.2.2.length + 3 ≤ K := by
        omega
      have hp2 : 2 ^ (2 * (BinaryMachine.boundedRun p t (BinaryMachine.initial w)).1.2.2.2.length + 3) ≤
          2 ^ K := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hexp
      rw [Nat.pow_add] at hp2
      have h8 : (2 : Nat) ^ 3 = 8 := by decide
      rw [h8] at hp2
      omega
  have hrun : ∀ cur : Nat, bitLen cur ≤ T →
      evalSafeRec (packCfgBM K (BinaryMachine.initial w))
        (fun _ prev => evalBC (bcTickBM p) (vec1BC pad) (vec1BC prev))
        (fun _ prev => evalBC (bcTickBM p) (vec1BC pad) (vec1BC prev))
        cur =
      packCfgBM K (BinaryMachine.boundedRun p (bitLen cur) (BinaryMachine.initial w)).1 := by
    intro cur
    induction cur using Nat.strongRecOn with
    | ind cur ih =>
        intro hle
        cases cur with
        | zero => rw [evalSafeRec_zero, bitLen_zero]; rfl
        | succ m =>
            have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 :=
              bitLen_pos (Nat.succ_ne_zero m)
            set t := bitLen ((m + 1) / 2)
            have hsub := ih ((m + 1) / 2) (by omega) (by omega)
            have hfit : CfgFitsBM p (bitLen pad)
                (BinaryMachine.boundedRun p t (BinaryMachine.initial w)).1 := hfit_step t (by omega)
            have htick := evalBC_bcTickBM hfit
              (BinaryMachine.boundedRun p t (BinaryMachine.initial w)).2
            rw [Prod.mk.eta] at htick
            change evalSafeRec _ _ _ ((m + 1) / 2) =
              packCfgBM (bitLen pad) (BinaryMachine.boundedRun p t (BinaryMachine.initial w)).1
              at hsub
            rw [evalSafeRec_pos _ _ _ (Nat.succ_ne_zero m), hbit, BinaryMachine.boundedRun_succ]
            rcases Decidable.em ((m + 1) % 2 = 0) with hm | hm <;>
              simp only [hm, ↓reduceIte, hsub] <;> exact htick
  dsimp only [bcSimulatesBM]
  rw [evalBC_comp11, evalBC_comp21, evalBC_comp20]
  simp only [evalBC_projNormal]
  dsimp only [vec1BC]
  change decodeWordNZ
    (evalBC bcDecodeTapeBM (vec1BC pad)
      (vec1BC (evalBC (bcRunTicksBM p) (vec2 clock pad)
        (vec1BC (evalBC bcInitCfgBM (vec2 x pad) emptyEnv))))) = _
  rw [hx_bc, evalBC_bcInitCfgBM w pad, bcRunTicksBM, evalBC_safeRec2]
  simp only [evalBC_projSafe, evalBC_comp11, evalBC_projNormal, vec2_one_bc, consEnv_zero]
  dsimp only [vec1BC]
  change decodeWordNZ
    (evalBC bcDecodeTapeBM (vec1BC pad)
      (vec1BC (evalSafeRec (packCfgBM K (BinaryMachine.initial w))
        (fun _ prev => evalBC (bcTickBM p) (vec1BC pad) (vec1BC prev))
        (fun _ prev => evalBC (bcTickBM p) (vec1BC pad) (vec1BC prev)) clock))) = _
  rw [hrun clock (Nat.le_refl T)]
  obtain ⟨_, _, _, hLfit, hRfit⟩ := hfit_step T (Nat.le_refl T)
  obtain ⟨_, _, hRlen⟩ := boundedRun_tape_bounds p w T
  have hL_pad : encHalfBM (BinaryMachine.boundedRun p T (BinaryMachine.initial w)).1.2.1 <
      2 ^ bitLen pad := by change _ < 2 ^ K; omega
  have hR_pad : encHalfBM (BinaryMachine.boundedRun p T (BinaryMachine.initial w)).1.2.2.2 <
      2 ^ bitLen pad := by change _ < 2 ^ K; omega
  have hlen_pad : ((BinaryMachine.boundedRun p T (BinaryMachine.initial w)).1.2.2.1 ::
      (BinaryMachine.boundedRun p T (BinaryMachine.initial w)).1.2.2.2).length ≤ bitLen pad := by
    change _ ≤ K; simp only [List.length_cons]; omega
  rw [evalBC_bcDecodeTapeBM hL_pad hR_pad hlen_pad,
    ← decodeWordBC_eq_decodeWordNZ, decodeWordBC_encodeWordBC]

private theorem boundedRun_stationary_of_halt {p : BinaryMachine.Program} {fuel : Nat}
    {c₀ : BinaryMachine.Config}
    (hhalt : BinaryMachine.step p (BinaryMachine.boundedRun p fuel c₀).1 = none) :
    ∀ extra : Nat,
      (BinaryMachine.boundedRun p (fuel + extra) c₀).1 = (BinaryMachine.boundedRun p fuel c₀).1
  | 0 => rfl
  | extra + 1 => by
      rw [← Nat.add_assoc, BinaryMachine.boundedRun_succ]
      have ih := boundedRun_stationary_of_halt hhalt extra
      dsimp only [BinaryMachine.tick]
      rw [ih, hhalt]
      exact ih

/-- **Halting Transducer Simulation (`bcSimulatesBM_evalTransducer_eq`):**
Whenever `evalTransducer p w (c * (w.length + 1) ^ d) = some out`, `bcSimulatesBM p c d` outputs
`out` verbatim under `encodeWordNZ` / `decodeWordNZ`. -/
theorem bcSimulatesBM_evalTransducer_eq {p : BinaryMachine.Program} {c d : Nat}
    {w out : Word} (heval : evalTransducer p w (c * (w.length + 1) ^ d) = some out) :
    decodeWordNZ (evalBC (bcSimulatesBM p c d) (vec1BC (encodeWordNZ w)) emptyEnv) = out := by
  obtain ⟨hT, hsim⟩ := bcSimulatesBM_boundedRun_eq p c d w
  rw [hsim]
  set fuel := c * (w.length + 1) ^ d
  set T := bitLen (evalBC (clockPadBM c d) (vec1BC (encodeWordNZ w)) emptyEnv)
  have hhalt : BinaryMachine.step p (BinaryMachine.boundedRun p fuel (BinaryMachine.initial w)).1 =
      none := haltWordOutput_halts p _ heval
  have hextra : T = fuel + (T - fuel) := by omega
  rw [hextra, boundedRun_stationary_of_halt hhalt (T - fuel)]
  unfold evalTransducer haltWordOutput at heval
  rcases Decidable.em (isHaltConfig p (BinaryMachine.boundedRun p fuel (BinaryMachine.initial w)).1 = true)
    with hh | hnh
  · simp only [hh, ↓reduceIte, Option.some.injEq] at heval
    exact heval
  · have hfalse : isHaltConfig p (BinaryMachine.boundedRun p fuel (BinaryMachine.initial w)).1 = false :=
      Bool.eq_false_iff.mpr hnh
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at heval
    nomatch heval

/-- **Direct Machine Completeness (`bm_fp_imp_inBCFunc`):**
Every physical clocked `BinaryMachine` polynomial-time word function (`BMPolyTimeFn F`) is computed
directly by `bcSimulatesBM` inside `BCFunc 1 0`. -/
theorem bm_fp_imp_inBCFunc {F : Word → Word} (h : BMPolyTimeFn F) : InBCFunc F := by
  rcases h with ⟨w⟩
  exact ⟨bcSimulatesBM w.prog w.coeff w.deg,
    fun x => bcSimulatesBM_evalTransducer_eq (w.spec x)⟩

/-- **Exact Machine-Free Polynomial-Time Equivalence (`bellantoni_cook_fp_equivalence`):**
Bellantoni–Cook safe recursion on notation (`InBCFunc`), Cobham's `PV₁` algebra (`InPV1Func`),
and physical clocked `BinaryMachine` transducers (`BMPolyTimeFn`) define the **exact same class
`FP`** of word functions, with zero clocks, zero size bounds, and zero smash primitives in `BC`. -/
theorem bellantoni_cook_fp_equivalence (F : Word → Word) :
    (InBCFunc F ↔ InPV1Func F) ∧
    (InPV1Func F ↔ BMPolyTimeFn F) ∧
    (InBCFunc F ↔ BMPolyTimeFn F) :=
  ⟨inBCFunc_iff_inPV1Func F,
   ⟨inPV1Func_imp_bmPolyTimeFn, fun h => inBCFunc_imp_inPV1Func (bm_fp_imp_inBCFunc h)⟩,
   ⟨bc_computable_in_bm_fp, bm_fp_imp_inBCFunc⟩⟩

/-! ## Section 4: Leivant (1994) Tiered Word Recurrence & Implicit-Complexity Grand Synthesis -/

/-- **Leivant (1994) Two-Tier Predicative Word Recurrence Algebra `RamifiedRec m n`:**
Takes `m` **Tier-`1`** (driving) word arguments and `n` **Tier-`0`** (value) word arguments over the
free binary word algebra `Word := List Bool` (`[]`, `false :: ·`, `true :: ·`), with zero numerical
bounds, zero clocks, and zero smash primitives:
- `compRR` enforces tier stratification: Tier-`1` inputs of `h` may receive only pure Tier-`1`
  functions `gs i : RamifiedRec m 0` (`n = 0`), while Tier-`0` inputs receive `ts j : RamifiedRec m n`.
- `recRR` performs structural word recursion on a **Tier-`1`** word `z` while passing the recursive
  result strictly into a **Tier-`0`** slot of `hFalse` and `hTrue`. -/
inductive RamifiedRec : Nat → Nat → Type
  | nilRR : RamifiedRec 0 0
  | projTier1 {m n : Nat} (i : Fin m) : RamifiedRec m n
  | projTier0 {m n : Nat} (j : Fin n) : RamifiedRec m n
  | consFalseRR : RamifiedRec 0 1
  | consTrueRR : RamifiedRec 0 1
  | tailRR : RamifiedRec 0 1
  | casesRR : RamifiedRec 0 4
  | compRR {p q m n : Nat} (h : RamifiedRec p q)
      (gs : Fin p → RamifiedRec m 0) (ts : Fin q → RamifiedRec m n) : RamifiedRec m n
  | recRR {m n : Nat} (g : RamifiedRec m n)
      (hFalse hTrue : RamifiedRec (m + 1) (n + 1)) : RamifiedRec (m + 1) n

/-- Structural word-recurrence operator underlying `RamifiedRec.recRR` directly on `List Bool`. -/
def evalWordRec (base : Word) (stepF stepT : Word → Word → Word) : Word → Word
  | [] => base
  | false :: ws => stepF ws (evalWordRec base stepF stepT ws)
  | true :: ws => stepT ws (evalWordRec base stepF stepT ws)

/-- Native word-algebra semantics of `RamifiedRec m n` over `Word := List Bool`. -/
def evalRamified : ∀ {m n : Nat}, RamifiedRec m n → (Fin m → Word) → (Fin n → Word) → Word
  | _, _, .nilRR, _, _ => []
  | _, _, .projTier1 i, xs, _ => xs i
  | _, _, .projTier0 j, _, ys => ys j
  | _, _, .consFalseRR, _, ys => false :: ys 0
  | _, _, .consTrueRR, _, ys => true :: ys 0
  | _, _, .tailRR, _, ys => (ys 0).tail
  | _, _, .casesRR, _, ys =>
      match ys 0 with
      | [] => ys 1
      | false :: _ => ys 2
      | true :: _ => ys 3
  | _, _, .compRR h gs ts, xs, ys =>
      evalRamified h (fun i => evalRamified (gs i) xs emptyEnv) (fun j => evalRamified (ts j) xs ys)
  | _, _, .recRR g hF hT, xs, ys =>
      let rest : Fin _ → Word := fun i => xs i.succ
      evalWordRec
        (evalRamified g rest ys)
        (fun ws prev => evalRamified hF (Fin.cases ws rest) (Fin.cases prev ys))
        (fun ws prev => evalRamified hT (Fin.cases ws rest) (Fin.cases prev ys))
        (xs 0)

/-- Base-4 word encoding `encWord4 w := encHalfBM (w.map some)` (`[] ↦ 0`, `false :: ws ↦ 4k + 2`,
`true :: ws ↦ 4k + 3`), giving `bitLen (encWord4 w) = 2 * w.length`. -/
def encWord4 (w : Word) : Nat := encHalfBM (w.map some)

/-- Exact even bit-length law `bitLen (encWord4 w) = 2 * w.length` for all `w : Word`. -/
@[simp] theorem bitLen_encWord4 : ∀ w : Word, bitLen (encWord4 w) = 2 * w.length
  | [] => bitLen_zero
  | false :: ws => by
      have ih := bitLen_encWord4 ws
      simp only [encWord4, List.map_cons, encHalfBM, encSymBM, List.length_cons] at ih ⊢
      have heq : 4 * encHalfBM (ws.map some) + 2 = 2 * (2 * encHalfBM (ws.map some) + 1) := by omega
      rw [heq, bitLen_pos (by omega), Nat.mul_div_right _ Nat.zero_lt_two, bitLen_s1, ih]
      omega
  | true :: ws => by
      have ih := bitLen_encWord4 ws
      simp only [encWord4, List.map_cons, encHalfBM, encSymBM, List.length_cons] at ih ⊢
      have heq : 4 * encHalfBM (ws.map some) + 3 = 2 * (2 * encHalfBM (ws.map some) + 1) + 1 := by
        omega
      rw [heq, bitLen_s1, bitLen_s1, ih]
      omega

/-- Compile Leivant `RamifiedRec m n` directly into Bellantoni–Cook `BCFunc m n` under `encWord4`:
uses parity of `bitLenNormBC z'` inside `safeRec` to step once every two binary bits (`false` vs
`true`) while passing half-bit intermediate states through unchanged! -/
def ramifiedToBC : ∀ {m n : Nat}, RamifiedRec m n → BCFunc m n
  | _, _, .nilRR => .zeroBC
  | _, _, .projTier1 i => .projNormal i
  | _, _, .projTier0 j => .projSafe j
  | _, _, .consFalseRR => s0On (s1On (.projSafe 0))
  | _, _, .consTrueRR => s1On (s1On (.projSafe 0))
  | _, _, .tailRR => predOn (predOn (.projSafe 0))
  | _, _, .casesRR =>
      condOn (.projSafe 0)
        (condOn (predOn (.projSafe 0)) (.projSafe 1) (.projSafe 2))
        (.projSafe 3)
  | _, _, .compRR h gs ts =>
      .safeComp (ramifiedToBC h) (fun i => ramifiedToBC (gs i)) (fun j => ramifiedToBC (ts j))
  | m + 1, n, .recRR g hF hT =>
      let isHalfStep : BCFunc (m + 1) (n + 1) :=
        .safeComp bitLenNormBC (vec1BC (.projNormal 0)) emptyEnv
      let normArgs : Fin (m + 1) → BCFunc (m + 1) 0 :=
        Fin.cases (predOn (.projNormal 0)) (fun i => .projNormal i.succ)
      let safeArgs : Fin (n + 1) → BCFunc (m + 1) (n + 1) := fun j => .projSafe j
      let callF : BCFunc (m + 1) (n + 1) := .safeComp (ramifiedToBC hF) normArgs safeArgs
      let callT : BCFunc (m + 1) (n + 1) := .safeComp (ramifiedToBC hT) normArgs safeArgs
      .safeRec (ramifiedToBC g)
        (condOn isHalfStep (.projSafe 0) callF)
        (condOn isHalfStep (.projSafe 0) callT)

/-- **Theorem 4a (Leivant `RamifiedRec → BC` Exact Embedding, `[propext, Quot.sound]`):**
Every `r : RamifiedRec m n` compiles to `ramifiedToBC r : BCFunc m n` with exact commutation
`evalBC (ramifiedToBC r) (encWord4 ∘ xs) (encWord4 ∘ ys) = encWord4 (evalRamified r xs ys)`. -/
theorem evalBC_ramifiedToBC :
    ∀ {m n : Nat} (r : RamifiedRec m n) (xs : Fin m → Word) (ys : Fin n → Word),
      evalBC (ramifiedToBC r) (fun i => encWord4 (xs i)) (fun j => encWord4 (ys j)) =
        encWord4 (evalRamified r xs ys)
  | _, _, .nilRR, _, _ => rfl
  | _, _, .projTier1 _, _, _ => rfl
  | _, _, .projTier0 _, _, _ => rfl
  | _, _, .consFalseRR, _, ys => by
      simp only [ramifiedToBC, evalBC_s0On, evalBC_s1On, evalBC_projSafe, evalRamified, encWord4,
        List.map_cons, encHalfBM, encSymBM]
      omega
  | _, _, .consTrueRR, _, ys => by
      simp only [ramifiedToBC, evalBC_s1On, evalBC_projSafe, evalRamified, encWord4,
        List.map_cons, encHalfBM, encSymBM]
      omega
  | _, _, .tailRR, _, ys => by
      simp only [ramifiedToBC, evalBC_predOn, evalBC_projSafe, evalRamified, encWord4]
      have hd4 : encHalfBM ((ys 0).map some) / 2 / 2 = encHalfBM ((ys 0).map some) / 4 := by omega
      rw [hd4, encHalfBM_div_four, List.map_tail]
  | _, _, .casesRR, _, ys => by
      change (if encWord4 (ys 0) % 2 = 0 then
          if (encWord4 (ys 0) / 2) % 2 = 0 then encWord4 (ys 1) else encWord4 (ys 2)
        else encWord4 (ys 3)) =
        encWord4 (match ys 0 with | [] => ys 1 | false :: _ => ys 2 | true :: _ => ys 3)
      cases h0 : ys 0 with
      | nil =>
          simp only [encWord4, List.map_nil, encHalfBM, Nat.zero_mod, Nat.zero_div, ↓reduceIte]
      | cons b ws =>
          cases b with
          | false =>
              simp only [encWord4, List.map_cons, encHalfBM, encSymBM]
              have hp0 : (4 * encHalfBM (ws.map some) + 2) % 2 = 0 := by omega
              have hp1 : ((4 * encHalfBM (ws.map some) + 2) / 2) % 2 ≠ 0 := by omega
              simp only [hp0, hp1, ↓reduceIte]
          | true =>
              simp only [encWord4, List.map_cons, encHalfBM, encSymBM]
              have hp0 : (4 * encHalfBM (ws.map some) + 3) % 2 ≠ 0 := by omega
              simp only [hp0, ↓reduceIte]
  | _, _, .compRR h gs ts, xs, ys => by
      simp only [ramifiedToBC, evalBC, evalRamified]
      have hg : (fun i => evalBC (ramifiedToBC (gs i)) (fun k => encWord4 (xs k)) emptyEnv) =
          (fun i => encWord4 (evalRamified (gs i) xs emptyEnv)) := by
        funext i
        have he : (emptyEnv : Fin 0 → Nat) = (fun j : Fin 0 => encWord4 (emptyEnv j)) :=
          funext fun j => Fin.elim0 j
        rw [he]
        exact evalBC_ramifiedToBC (gs i) xs emptyEnv
      have ht : (fun j => evalBC (ramifiedToBC (ts j)) (fun k => encWord4 (xs k))
          (fun l => encWord4 (ys l))) =
          (fun j => encWord4 (evalRamified (ts j) xs ys)) :=
        funext fun j => evalBC_ramifiedToBC (ts j) xs ys
      rw [hg, ht]
      exact evalBC_ramifiedToBC h _ _
  | m + 1, n, .recRR g hF hT, xs, ys => by
      simp only [ramifiedToBC, evalBC, evalRamified]
      set restW : Fin m → Word := fun i => xs i.succ
      have htail : tailEnv (fun i => encWord4 (xs i)) = (fun i => encWord4 (restW i)) := rfl
      rw [htail, evalBC_ramifiedToBC g restW ys]
      set baseW := evalRamified g restW ys
      set stepFW := fun ws prev => evalRamified hF (Fin.cases ws restW) (Fin.cases prev ys)
      set stepTW := fun ws prev => evalRamified hT (Fin.cases ws restW) (Fin.cases prev ys)
      set bcStep0 : Nat → Nat → Nat := fun z' prev =>
        evalBC
          (condOn (.safeComp bitLenNormBC (vec1BC (.projNormal 0)) emptyEnv) (.projSafe 0)
            (.safeComp (ramifiedToBC hF)
              (Fin.cases (predOn (.projNormal 0)) (fun i => .projNormal i.succ))
              (fun j => .projSafe j)))
          (consEnv z' (fun i => encWord4 (restW i)))
          (consEnv prev (fun j => encWord4 (ys j)))
      set bcStep1 : Nat → Nat → Nat := fun z' prev =>
        evalBC
          (condOn (.safeComp bitLenNormBC (vec1BC (.projNormal 0)) emptyEnv) (.projSafe 0)
            (.safeComp (ramifiedToBC hT)
              (Fin.cases (predOn (.projNormal 0)) (fun i => .projNormal i.succ))
              (fun j => .projSafe j)))
          (consEnv z' (fun i => encWord4 (restW i)))
          (consEnv prev (fun j => encWord4 (ys j)))
      have hrec : ∀ w : Word,
          evalSafeRec (encWord4 baseW) bcStep0 bcStep1 (encWord4 w) =
            encWord4 (evalWordRec baseW stepFW stepTW w) := by
        intro w
        induction w with
        | nil =>
            change evalSafeRec (encWord4 baseW) bcStep0 bcStep1 0 = encWord4 baseW
            rw [evalSafeRec_zero]
        | cons b ws ih =>
            have hhalf :
                evalSafeRec (encWord4 baseW) bcStep0 bcStep1 (2 * encWord4 ws + 1) =
                  encWord4 (evalWordRec baseW stepFW stepTW ws) := by
              rw [evalSafeRec_s1, ih]
              simp only [bcStep1, evalBC_condOn, evalBC_comp10, evalBC_projNormal, consEnv_zero,
                evalBC_bitLenNormBC, evalBC_projSafe]
              have hev : bitLen (encWord4 ws) % 2 = 0 := by rw [bitLen_encWord4]; omega
              simp only [hev, ↓reduceIte]
            have hodd_half : bitLen (2 * encWord4 ws + 1) % 2 ≠ 0 := by
              rw [bitLen_s1, bitLen_encWord4]; omega
            have hdiv_half : (2 * encWord4 ws + 1) / 2 = encWord4 ws := by omega
            have hnorm_args :
                (fun idx : Fin (m + 1) =>
                  evalBC (Fin.cases (predOn (.projNormal 0)) (fun i => .projNormal i.succ) idx)
                    (consEnv (2 * encWord4 ws + 1) (fun i => encWord4 (restW i))) emptyEnv) =
                (fun idx : Fin (m + 1) => encWord4 (Fin.cases ws restW idx)) := by
              funext idx
              cases idx using Fin.cases with
              | zero =>
                  change (2 * encWord4 ws + 1) / 2 = encWord4 ws
                  exact hdiv_half
              | succ i => rfl
            have hsafe_args : ∀ prevW : Word,
                (fun j : Fin (n + 1) =>
                  consEnv (encWord4 prevW) (fun k => encWord4 (ys k)) j) =
                (fun j : Fin (n + 1) => encWord4 (Fin.cases prevW ys j)) := by
              intro prevW; funext j; cases j using Fin.cases <;> rfl
            cases b with
            | false =>
                have henc : encWord4 (false :: ws) = 2 * (2 * encWord4 ws + 1) := by
                  simp only [encWord4, List.map_cons, encHalfBM, encSymBM]; omega
                rw [henc, evalSafeRec_s0 _ bcStep0 bcStep1 (by omega), hhalf]
                simp only [bcStep0, evalBC_condOn, evalBC_comp10, evalBC_projNormal, consEnv_zero,
                  evalBC_bitLenNormBC]
                simp only [hodd_half, ↓reduceIte, evalBC, evalBC_projSafe]
                rw [hnorm_args, hsafe_args, evalBC_ramifiedToBC hF, evalWordRec]
            | true =>
                have henc : encWord4 (true :: ws) = 2 * (2 * encWord4 ws + 1) + 1 := by
                  simp only [encWord4, List.map_cons, encHalfBM, encSymBM]; omega
                rw [henc, evalSafeRec_s1, hhalf]
                simp only [bcStep1, evalBC_condOn, evalBC_comp10, evalBC_projNormal, consEnv_zero,
                  evalBC_bitLenNormBC]
                simp only [hodd_half, ↓reduceIte, evalBC, evalBC_projSafe]
                rw [hnorm_args, hsafe_args, evalBC_ramifiedToBC hT, evalWordRec]
      exact hrec (xs 0)

/-- Pure-normal decoder `word4ToEncodeBC : BCFunc 1 0` converting `encWord4 w` back into
`encodeWordBC w` (`encodeWordNZ w`). -/
def word4ToEncodeBC : BCFunc 1 0 :=
  let isHalf : BCFunc 1 1 := .safeComp bitLenNormBC (vec1BC (.projNormal 0)) emptyEnv
  .safeRec (oneConstBC 0 0)
    (condOn isHalf (.projSafe 0) (s0On (.projSafe 0)))
    (condOn isHalf (.projSafe 0) (s1On (.projSafe 0)))

/-- Exact evaluation of `word4ToEncodeBC` on `encWord4 w`. -/
@[simp] theorem evalBC_word4ToEncodeBC :
    ∀ w : Word, evalBC word4ToEncodeBC (vec1BC (encWord4 w)) emptyEnv = encodeWordBC w
  | [] => by
      rw [word4ToEncodeBC, evalBC_safeRec1, encWord4, List.map_nil, encHalfBM, evalSafeRec_zero]
      rfl
  | false :: ws => by
      have ih := evalBC_word4ToEncodeBC ws
      rw [word4ToEncodeBC, evalBC_safeRec1] at ih ⊢
      have henc : encWord4 (false :: ws) = 2 * (2 * encWord4 ws + 1) := by
        simp only [encWord4, List.map_cons, encHalfBM, encSymBM]; omega
      rw [henc, evalSafeRec_s0 _ _ _ (by omega), evalSafeRec_s1, ih]
      simp only [evalBC_condOn, evalBC_comp10, evalBC_projNormal, evalBC_bitLenNormBC,
        evalBC_projSafe, consEnv_zero, evalBC_s0On]
      dsimp only [vec1BC]
      have hev : bitLen (encWord4 ws) % 2 = 0 := by rw [bitLen_encWord4]; omega
      have hodd : bitLen (2 * encWord4 ws + 1) % 2 ≠ 0 := by
        rw [bitLen_s1, bitLen_encWord4]; omega
      simp only [hev, hodd, ↓reduceIte, encodeWordBC, Bool.false_eq_true, Nat.add_zero]
  | true :: ws => by
      have ih := evalBC_word4ToEncodeBC ws
      rw [word4ToEncodeBC, evalBC_safeRec1] at ih ⊢
      have henc : encWord4 (true :: ws) = 2 * (2 * encWord4 ws + 1) + 1 := by
        simp only [encWord4, List.map_cons, encHalfBM, encSymBM]; omega
      rw [henc, evalSafeRec_s1, evalSafeRec_s1, ih]
      simp only [evalBC_condOn, evalBC_comp10, evalBC_projNormal, evalBC_bitLenNormBC,
        evalBC_projSafe, consEnv_zero, evalBC_s1On]
      dsimp only [vec1BC]
      have hev : bitLen (encWord4 ws) % 2 = 0 := by rw [bitLen_encWord4]; omega
      have hodd : bitLen (2 * encWord4 ws + 1) % 2 ≠ 0 := by
        rw [bitLen_s1, bitLen_encWord4]; omega
      simp only [hev, hodd, ↓reduceIte, encodeWordBC]

private def vec4 {α : Type} (a b c d : α) : Fin 4 → α :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

/-- Reverse syntactic compiler `bcToRamified : BCFunc m n → RamifiedRec m n` under canonical binary
notation `natToBits : Nat → Word`. -/
def bcToRamified : ∀ {m n : Nat}, BCFunc m n → RamifiedRec m n
  | _, _, .zeroBC => .nilRR
  | _, _, .projNormal i => .projTier1 i
  | _, _, .projSafe j => .projTier0 j
  | _, _, .s0Safe =>
      .compRR .casesRR emptyEnv
        (vec4 (.projTier0 0) (.compRR .nilRR emptyEnv emptyEnv) .consFalseRR .consFalseRR)
  | _, _, .s1Safe => .consTrueRR
  | _, _, .predSafe => .tailRR
  | _, _, .condSafe =>
      .compRR .casesRR emptyEnv
        (vec4 (.projTier0 0) (.projTier0 1) (.projTier0 1) (.projTier0 2))
  | _, _, .safeComp h gs ts =>
      .compRR (bcToRamified h) (fun i => bcToRamified (gs i)) (fun j => bcToRamified (ts j))
  | _, _, .safeRec g h0 h1 =>
      .recRR (bcToRamified g) (bcToRamified h0) (bcToRamified h1)

/-- **Theorem 4b (`BC → Leivant RamifiedRec` Exact Reverse Compiler, `[propext, Quot.sound]`):**
Every `f : BCFunc m n` compiles into `bcToRamified f : RamifiedRec m n` commuting with `natToBits`. -/
theorem evalRamified_bcToRamified :
    ∀ {m n : Nat} (f : BCFunc m n) (xs : Fin m → Nat) (ys : Fin n → Nat),
      evalRamified (bcToRamified f) (fun i => natToBits (xs i)) (fun j => natToBits (ys j)) =
        natToBits (evalBC f xs ys)
  | _, _, .zeroBC, _, _ => by
      change [] = natToBits 0
      rw [natToBits]
  | _, _, .projNormal _, _, _ => rfl
  | _, _, .projSafe _, _, _ => rfl
  | _, _, .s0Safe, _, ys => by
      change (match natToBits (ys 0) with
        | [] => []
        | false :: _ => false :: natToBits (ys 0)
        | true :: _ => false :: natToBits (ys 0)) = natToBits (2 * ys 0)
      rw [natToBits_s0]
      cases hy : ys 0 with
      | zero => rw [natToBits]; rfl
      | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          rw [natToBits]
          cases decide ((m + 1) % 2 = 1) <;> rfl
  | _, _, .s1Safe, _, ys => by
      simp only [bcToRamified, evalRamified, evalBC, natToBits_s1]
  | _, _, .predSafe, _, ys => by
      simp only [bcToRamified, evalRamified, evalBC, natToBits_half]
  | _, _, .condSafe, _, ys => by
      change (match natToBits (ys 0) with
        | [] => natToBits (ys 1)
        | false :: _ => natToBits (ys 1)
        | true :: _ => natToBits (ys 2)) =
        natToBits (if ys 0 % 2 = 0 then ys 1 else ys 2)
      cases hy : ys 0 with
      | zero =>
          rw [natToBits]; rfl
      | succ m =>
          rw [natToBits]
          rcases Decidable.em ((m + 1) % 2 = 0) with hm | hm
          · have hd : decide ((m + 1) % 2 = 1) = false := decide_eq_false (by omega)
            rw [hd]
            simp only [hm, ↓reduceIte]
          · have hd : decide ((m + 1) % 2 = 1) = true := decide_eq_true (by omega)
            rw [hd]
            simp only [hm, ↓reduceIte]
  | _, _, .safeComp h gs ts, xs, ys => by
      simp only [bcToRamified, evalRamified, evalBC]
      have hg : (fun i => evalRamified (bcToRamified (gs i)) (fun k => natToBits (xs k)) emptyEnv) =
          (fun i => natToBits (evalBC (gs i) xs emptyEnv)) := by
        funext i
        have he : (emptyEnv : Fin 0 → Word) = (fun j : Fin 0 => natToBits (emptyEnv j)) :=
          funext fun j => Fin.elim0 j
        rw [he]
        exact evalRamified_bcToRamified (gs i) xs emptyEnv
      have ht : (fun j => evalRamified (bcToRamified (ts j)) (fun k => natToBits (xs k))
          (fun l => natToBits (ys l))) =
          (fun j => natToBits (evalBC (ts j) xs ys)) :=
        funext fun j => evalRamified_bcToRamified (ts j) xs ys
      rw [hg, ht]
      exact evalRamified_bcToRamified h _ _
  | m + 1, n, .safeRec g h0 h1, xs, ys => by
      simp only [bcToRamified, evalRamified, evalBC]
      set rest := tailEnv xs
      have hrest : (fun i : Fin m => natToBits (xs i.succ)) = (fun i => natToBits (rest i)) := rfl
      rw [hrest, evalRamified_bcToRamified g rest ys]
      have hgen : ∀ z : Nat,
          evalWordRec (natToBits (evalBC g rest ys))
            (fun ws prev =>
              evalRamified (bcToRamified h0) (Fin.cases ws (fun i => natToBits (rest i)))
                (Fin.cases prev (fun j => natToBits (ys j))))
            (fun ws prev =>
              evalRamified (bcToRamified h1) (Fin.cases ws (fun i => natToBits (rest i)))
                (Fin.cases prev (fun j => natToBits (ys j))))
            (natToBits z) =
          natToBits
            (evalSafeRec (evalBC g rest ys)
              (fun z' prev => evalBC h0 (consEnv z' rest) (consEnv prev ys))
              (fun z' prev => evalBC h1 (consEnv z' rest) (consEnv prev ys))
              z) := by
        intro z
        induction z using Nat.strongRecOn with
        | ind z ih =>
            cases z with
            | zero => rw [natToBits, evalWordRec, evalSafeRec_zero]
            | succ c =>
                have hsub := ih ((c + 1) / 2) (by omega)
                set prev := evalSafeRec (evalBC g rest ys)
                  (fun z' pr => evalBC h0 (consEnv z' rest) (consEnv pr ys))
                  (fun z' pr => evalBC h1 (consEnv z' rest) (consEnv pr ys)) ((c + 1) / 2)
                have hnx : (Fin.cases (natToBits ((c + 1) / 2)) (fun i => natToBits (rest i))) =
                    (fun i => natToBits (consEnv ((c + 1) / 2) rest i)) := by
                  funext i; cases i using Fin.cases <;> rfl
                have hny : (Fin.cases (natToBits prev) (fun j => natToBits (ys j))) =
                    (fun j => natToBits (consEnv prev ys j)) := by
                  funext j; cases j using Fin.cases <;> rfl
                rw [natToBits, evalSafeRec_pos _ _ _ (Nat.succ_ne_zero c)]
                rcases Decidable.em ((c + 1) % 2 = 0) with hm | hm
                · have hd : decide ((c + 1) % 2 = 1) = false := decide_eq_false (by omega)
                  rw [hd]
                  simp only [hm, ↓reduceIte, evalWordRec, hsub, hnx, hny]
                  exact evalRamified_bcToRamified h0 _ _
                · have hd : decide ((c + 1) % 2 = 1) = true := decide_eq_true (by omega)
                  rw [hd]
                  simp only [hm, ↓reduceIte, evalWordRec, hsub, hnx, hny]
                  exact evalRamified_bcToRamified h1 _ _
      exact hgen (xs 0)

/-- Word-function definability `F : Word → Word` directly in Leivant's `RamifiedRec 1 0`
(with **zero numeric encoding** — direct `Word → Word` execution!). -/
def InRamifiedRec (F : Word → Word) : Prop :=
  ∃ r : RamifiedRec 1 0, ∀ w : Word, evalRamified r (vec1BC w) emptyEnv = F w

/-- Append `[true]` sentinel at the end of a `Word` in `RamifiedRec 1 0` (`w ↦ w ++ [true]`). -/
def appendTrueRR : RamifiedRec 1 0 :=
  .recRR
    (.compRR .consTrueRR emptyEnv (fun _ => .compRR .nilRR emptyEnv emptyEnv))
    (.compRR .consFalseRR emptyEnv (fun _ => .projTier0 0))
    (.compRR .consTrueRR emptyEnv (fun _ => .projTier0 0))

/-- `appendTrueRR` evaluates to `w ++ [true]`. -/
@[simp] theorem evalRamified_appendTrueRR :
    ∀ w : Word, evalRamified appendTrueRR (vec1BC w) emptyEnv = w ++ [true]
  | [] => rfl
  | false :: ws => congrArg (false :: ·) (evalRamified_appendTrueRR ws)
  | true :: ws => congrArg (true :: ·) (evalRamified_appendTrueRR ws)

/-- Tier-`1` emptiness test in `RamifiedRec 1 0`: returns `[true]` on `[]` and `[]` on `_ :: _`. -/
def isNilTier1RR : RamifiedRec 1 0 :=
  .recRR
    (.compRR .consTrueRR emptyEnv (fun _ => .compRR .nilRR emptyEnv emptyEnv))
    (.compRR .nilRR emptyEnv emptyEnv)
    (.compRR .nilRR emptyEnv emptyEnv)

/-- `isNilTier1RR` evaluates to `[true]` on `[]` and `[]` on nonempty words. -/
theorem evalRamified_isNilTier1RR (w : Word) :
    evalRamified isNilTier1RR (vec1BC w) emptyEnv = if w.isEmpty then [true] else [] := by
  cases w with
  | nil => rfl
  | cons b _ => cases b <;> rfl

/-- Drop the final bit (`List.dropLast`) of a `Word` in `RamifiedRec 1 0`. -/
def dropLastRR : RamifiedRec 1 0 :=
  let flag : RamifiedRec 1 1 := .compRR isNilTier1RR (vec1BC (.projTier1 0)) emptyEnv
  let nilOut : RamifiedRec 1 1 := .compRR .nilRR emptyEnv emptyEnv
  let consF : RamifiedRec 1 1 := .compRR .consFalseRR emptyEnv (vec1BC (.projTier0 0))
  let consT : RamifiedRec 1 1 := .compRR .consTrueRR emptyEnv (vec1BC (.projTier0 0))
  .recRR
    (.compRR .nilRR emptyEnv emptyEnv)
    (.compRR .casesRR emptyEnv (vec4 flag consF consF nilOut))
    (.compRR .casesRR emptyEnv (vec4 flag consT consT nilOut))

/-- `dropLastRR` evaluates to `w.dropLast` for every `w : Word`. -/
@[simp] theorem evalRamified_dropLastRR :
    ∀ w : Word, evalRamified dropLastRR (vec1BC w) emptyEnv = w.dropLast
  | [] => rfl
  | false :: ws => by
      have ih := evalRamified_dropLastRR ws
      dsimp only [dropLastRR, evalRamified, evalWordRec] at ih ⊢
      cases ws with
      | nil => rfl
      | cons b' _ => cases b' <;> exact congrArg (false :: ·) ih
  | true :: ws => by
      have ih := evalRamified_dropLastRR ws
      dsimp only [dropLastRR, evalRamified, evalWordRec] at ih ⊢
      cases ws with
      | nil => rfl
      | cons b' _ => cases b' <;> exact congrArg (true :: ·) ih

/-- **Exact Equivalence `InRamifiedRec F ↔ InBCFunc F`:**
Leivant's (1994) word-native two-tier recurrence `RamifiedRec` defines the exact same word
functions `F : Word → Word` as Bellantoni–Cook's `BCFunc`. -/
theorem inRamifiedRec_iff_inBCFunc (F : Word → Word) :
    InRamifiedRec F ↔ InBCFunc F := by
  constructor
  · rintro ⟨r, hr⟩
    let bcProg : BCFunc 1 0 :=
      .safeComp word4ToEncodeBC
        (vec1BC (.safeComp (ramifiedToBC r) (vec1BC encWord4FromBC) emptyEnv))
        emptyEnv
    refine ⟨bcProg, fun w => ?_⟩
    dsimp only [bcProg]
    rw [evalBC_comp10, evalBC_comp10, ← encodeWordBC_eq_encodeWordNZ w, evalBC_encWord4FromBC]
    change decodeWordNZ (evalBC word4ToEncodeBC
      (vec1BC (evalBC (ramifiedToBC r) (fun _ => encWord4 w) emptyEnv)) emptyEnv) = F w
    have he : (emptyEnv : Fin 0 → Nat) = (fun j : Fin 0 => encWord4 (emptyEnv j)) :=
      funext fun j => Fin.elim0 j
    rw [he, evalBC_ramifiedToBC r (vec1BC w) emptyEnv, ← he, evalBC_word4ToEncodeBC,
      ← decodeWordBC_eq_decodeWordNZ, decodeWordBC_encodeWordBC, hr w]
  · rintro ⟨f, hf⟩
    let rrProg : RamifiedRec 1 0 :=
      .compRR dropLastRR
        (vec1BC (.compRR (bcToRamified f) (vec1BC appendTrueRR) emptyEnv))
        emptyEnv
    refine ⟨rrProg, fun w => ?_⟩
    dsimp only [rrProg]
    simp only [evalRamified]
    have hx1 : (fun _ : Fin 1 => evalRamified appendTrueRR (vec1BC w) emptyEnv) =
        (fun _ : Fin 1 => natToBits (encodeWordNZ w)) := by
      funext _
      rw [evalRamified_appendTrueRR, encodeWordNZ, natToBits_bitsToNat_append_true]
    have hy0 : (fun j : Fin 0 => evalRamified (emptyEnv j) (vec1BC w) emptyEnv) =
        (fun j : Fin 0 => natToBits (emptyEnv j)) :=
      funext fun j => Fin.elim0 j
    rw [hx1, hy0, evalRamified_bcToRamified f (vec1BC (encodeWordNZ w)) emptyEnv]
    have hd : (fun _ : Fin 1 => natToBits (evalBC f (vec1BC (encodeWordNZ w)) emptyEnv)) =
        vec1BC (natToBits (evalBC f (vec1BC (encodeWordNZ w)) emptyEnv)) := rfl
    have he0 : (fun j : Fin 0 => natToBits (emptyEnv j)) = emptyEnv :=
      funext fun j => Fin.elim0 j
    rw [hd, he0, evalRamified_dropLastRR]
    exact hf w

/-- Unary word function `F : Word → Word` is `Σ₁ᵇ`-witnessable in classical Buss `S¹₂` if `S¹₂`
proves `∃y ≤ t(x), φ(y, x)` for a `Σ₁ᵇ` formula `φ` whose standard-model solutions decode to `F`. -/
def S12Sigma1bWitnessableFn (F : Word → Word) : Prop :=
  ∃ (t : PV1Term false 1) (φ : BussForm 2),
    IsSigma1b φ = true ∧
    Nonempty (S12Proof [] [.exB t φ]) ∧
    ∀ (w : Word) (y : Nat),
      Sat (consEnv y (vec1BC (encodeWordNZ w))) φ → decodeWordNZ y = F w

/-- Unary word function `F : Word → Word` is `Σ₁ᵇ`-witnessable in intuitionistic Buss `IS¹₂`. -/
def IS12Sigma1bWitnessableFn (F : Word → Word) : Prop :=
  ∃ (t : PV1Term false 1) (φ : BussForm 2),
    IsSigma1b φ = true ∧
    Nonempty (IS12Proof [] (.exB t φ)) ∧
    ∀ (w : Word) (y : Nat),
      Sat (consEnv y (vec1BC (encodeWordNZ w))) φ → decodeWordNZ y = F w

/-- Every `PV₁`-definable word function is `Σ₁ᵇ`-witnessable in intuitionistic `IS¹₂`. -/
theorem inPV1Func_imp_is12Sigma1bWitnessableFn {F : Word → Word} (h : InPV1Func F) :
    IS12Sigma1bWitnessableFn F := by
  rcases h with ⟨f, hf⟩
  let u : PV1Term false 1 := .app f (fun _ => .var 0)
  let uLift : PV1Term false 2 := .app f (fun _ => .var ((0 : Fin 1).succ))
  let φ : BussForm 2 := .eq (.var 0) uLift
  have hsub : φ.subst (substOne u) = .eq u u := by
    dsimp only [φ, uLift, BussForm.subst, PV1Term.subst, substOne]
    congr 1
  have hπ : IS12Proof [] (.exB u φ) :=
    .exBR u (.basicAx (.leRefl u)) (by rw [hsub]; exact .eqRefl u)
  refine ⟨u, φ, rfl, ⟨hπ⟩, fun w y hsat => ?_⟩
  simp only [φ, uLift, Sat, evalTermPure, evalTerm, consEnv_zero, consEnv_succ] at hsat
  rw [hsat]
  exact hf w

/-- Every `IS¹₂` `Σ₁ᵇ`-witnessable word function is `S¹₂` `Σ₁ᵇ`-witnessable. -/
theorem is12Sigma1bWitnessableFn_imp_s12Sigma1bWitnessableFn {F : Word → Word}
    (h : IS12Sigma1bWitnessableFn F) : S12Sigma1bWitnessableFn F := by
  rcases h with ⟨t, φ, hφ, ⟨π⟩, hspec⟩
  exact ⟨t, φ, hφ, ⟨is12_to_s12 π⟩, hspec⟩

/-- Buss's Witnessing Theorem extracts a pure `PV₁` word function from every `S¹₂`
`Σ₁ᵇ`-witnessable specification. -/
theorem s12Sigma1bWitnessableFn_imp_inPV1Func {F : Word → Word}
    (h : S12Sigma1bWitnessableFn F) : InPV1Func F := by
  rcases h with ⟨t, φ, hφ, ⟨π⟩, hspec⟩
  obtain ⟨fTerm, hfTerm⟩ := s12_witnessing_extracts_pv1 hφ π
  refine ⟨fTerm.toFunc, fun w => ?_⟩
  rw [evalPV1Pure_termToFunc]
  exact hspec w _ (hfTerm (vec1BC (encodeWordNZ w))).2

/-- Exact equivalence `InPV1Func F ↔ IS12Sigma1bWitnessableFn F`. -/
theorem inPV1Func_iff_is12Sigma1bWitnessableFn (F : Word → Word) :
    InPV1Func F ↔ IS12Sigma1bWitnessableFn F :=
  ⟨inPV1Func_imp_is12Sigma1bWitnessableFn,
   fun h => s12Sigma1bWitnessableFn_imp_inPV1Func
     (is12Sigma1bWitnessableFn_imp_s12Sigma1bWitnessableFn h)⟩

/-- Exact equivalence `InPV1Func F ↔ S12Sigma1bWitnessableFn F`. -/
theorem inPV1Func_iff_s12Sigma1bWitnessableFn (F : Word → Word) :
    InPV1Func F ↔ S12Sigma1bWitnessableFn F :=
  ⟨fun h => is12Sigma1bWitnessableFn_imp_s12Sigma1bWitnessableFn
     (inPV1Func_imp_is12Sigma1bWitnessableFn h),
   s12Sigma1bWitnessableFn_imp_inPV1Func⟩

/-- **Implicit Computational Complexity Grand Synthesis (`bellantoni_cook_leivant_grand_synthesis`):**
Unites:
1. **Poly-Max Bounding (`bc_poly_max_bitLen_bound`):** every `f : BCFunc m n` satisfies
   `bitLen (evalBC f xs ys) ≤ polyBoundBC f (sumBitLen xs) + maxBitLen ys`,
2. **Five-Way Exact Characterization of `FP`:** for every `F : Word → Word`,
   `InBCFunc F ↔ InRamifiedRec F ↔ InPV1Func F ↔ IS12Sigma1bWitnessableFn F ↔
    S12Sigma1bWitnessableFn F ↔ BMPolyTimeFn F`, and
3. **Impredicative Safe-Substitution Separation (`unsafeComp_yields_exponential`,
   `bc_strict_subset_unsafeBC`):** dropping tier discipline in `safeComp` defines `2 ^ x` in
   `≤ 45` AST constructors and strictly escapes `BC` / `FP`. -/
theorem bellantoni_cook_leivant_grand_synthesis :
    (∀ {m n : Nat} (f : BCFunc m n) (xs : Fin m → Nat) (ys : Fin n → Nat),
      bitLen (evalBC f xs ys) ≤ polyBoundBC f (sumBitLen xs) + maxBitLen ys) ∧
    (∀ F : Word → Word,
      (InBCFunc F ↔ InRamifiedRec F) ∧
      (InBCFunc F ↔ InPV1Func F) ∧
      (InBCFunc F ↔ IS12Sigma1bWitnessableFn F) ∧
      (InBCFunc F ↔ S12Sigma1bWitnessableFn F) ∧
      (InBCFunc F ↔ BMPolyTimeFn F)) ∧
    (exp2Unsafe.astSize ≤ 45 ∧
      (∀ n : Nat, evalUnsafeBC exp2Unsafe (vec1BC n) emptyEnv = 2 ^ n) ∧
      (∀ f : BCFunc 1 0, ∃ x : Nat, evalBC f (vec1BC x) emptyEnv ≠ 2 ^ x)) := by
  refine ⟨fun f xs ys => bc_poly_max_bitLen_bound f xs ys, ?_, ?_⟩
  · intro F
    have hbc_rr := (inRamifiedRec_iff_inBCFunc F).symm
    have hbc_pv1 := inBCFunc_iff_inPV1Func F
    have hpv1_is12 := inPV1Func_iff_is12Sigma1bWitnessableFn F
    have hpv1_s12 := inPV1Func_iff_s12Sigma1bWitnessableFn F
    have hbc_bm := (bellantoni_cook_fp_equivalence F).2.2
    exact ⟨hbc_rr, hbc_pv1, hbc_pv1.trans hpv1_is12, hbc_pv1.trans hpv1_s12, hbc_bm⟩
  · exact ⟨exp2Unsafe_astSize_le, evalUnsafeBC_exp2Unsafe, exp2_not_in_BCFunc⟩

end PNP.BellantoniCookFPCharacterization
