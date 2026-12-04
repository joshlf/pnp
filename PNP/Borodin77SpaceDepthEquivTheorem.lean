/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Borodin77DepthSpaceCore
import PNP.Borodin77SavitchMatrixSquareCore
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Borodin (1977) Space–Depth Equivalence Theorems & Concrete Witnesses

Assembles the main complexity-class theorems and concrete sharpness witnesses of Allan Borodin,
*On Relating Time and Space to Size and Depth*, *SIAM Journal on Computing* 6(4):733–744, 1977
(`doi:10.1137/0206054`):

1. **Circuit and Space Complexity Classes (`Section 1`):**
   - Parameterized Boolean function families `f : (n : Nat) → (Fin (vars n) → Bool) → Bool` and
     standard `n`-bit families (`vars = id`): `InDEPTH`, `InSIZE_DEPTH`, `InDSPACE`, `InNSPACE`,
     `InNCk`, `InNC`, `InL`, `InNL`, `InDSPACE_log_sq`, `InPolylogSPACE`, `InPolylogDEPTH`,
     `InPSPACE_space`, and `InDEPTH_poly`.

2. **Flagship Borodin (1977) Theorems (`Section 2`):**
   - `borodin77_depth_in_dspace`: `DEPTH(D) ⊆ DSPACE(2 * D + 3)` (yielding `NC¹ ⊆ L`).
   - `borodin77_nspace_in_size_depth` / `borodin77_nspace_in_depth_sq`:
     `NSPACE(S) ⊆ SIZE_DEPTH(2 * (S + 1) * 2^(3 * S) + 1, (S + 1)²)` (yielding `NL ⊆ NC²`).
   - `borodin77_savitch_from_space_depth`: Circuit-theoretic derivation of Savitch's Theorem
     `NSPACE(S) ⊆ DSPACE(2 * (S + 1)² + 3)` by composing Theorem 2 with Theorem 1.
   - `borodin77_nc_space_sandwich`: Unconditional inclusion chain
     `NC¹ ⊆ L ⊆ NL ⊆ NC² ⊆ DSPACE(log² n) ⊆ …`, `NC ⊆ DSPACE(polylog)`,
     exact bidirectional `DSPACE(polylog) ↔ DEPTH(polylog)`, and exact bidirectional
     `DSPACE(poly) ↔ DEPTH(poly)`.

3. **Concrete Witnesses & Sharpness (`Section 3`):**
   - **Explicit `STCONN` (`stconnCircuit`, `stconn_in_nc2_var`):** `m`-vertex directed `s-t`
     reachability (`0 →* m - 1`) in depth `≤ (Nat.clog 2 m + 1)²` and size
     `≤ 2 * m² + 2 * Nat.clog 2 m * m³ + 1`, verified on concrete 4-vertex directed path,
     directed cycle with isolated target, and disconnected self-loop graphs.
   - **Size-vs.-Depth Tightness (`balancedOrCircuit`, `balancedOrCircuit_beats_naive_tableau`):**
     The `n`-variable balanced binary `OR_n` circuit has depth `≤ Nat.clog 2 n` and evaluates in
     `2 * Nat.clog 2 n` DFS stack bits (`2 * Nat.clog 2 n + 3` deterministic space bits), strictly
     beating `n`-bit naive tableau storage for every `n ≥ 16`.
-/

namespace PNP.Borodin77SpaceDepthEquivTheorem

open PNP.Borodin77DepthSpaceCore
open PNP.Borodin77SavitchMatrixSquareCore

/-! ## Section 1: Circuit-Depth and Space-Bounded Complexity Classes -/

/-- Boolean function family `f` over `vars n` inputs computed by well-formed fan-in-2 circuits of
depth `≤ D n`. -/
def InDEPTHVar (vars D : Nat → Nat) (f : (n : Nat) → (Fin (vars n) → Bool) → Bool) : Prop :=
  ∃ C : (n : Nat) → BorCircuit (vars n),
    ∀ n : Nat, (C n).WellFormed ∧ (C n).depth ≤ D n ∧ ∀ x, (C n).eval x = f n x

/-- Boolean function family `f` over `vars n` inputs computed by well-formed fan-in-2 circuits of
size `≤ Z n` and depth `≤ D n`. -/
def InSIZE_DEPTHVar (vars Z D : Nat → Nat) (f : (n : Nat) → (Fin (vars n) → Bool) → Bool) : Prop :=
  ∃ C : (n : Nat) → BorCircuit (vars n),
    ∀ n : Nat, (C n).WellFormed ∧ (C n).size ≤ Z n ∧ (C n).depth ≤ D n ∧ ∀ x, (C n).eval x = f n x

/-- Boolean function family `f` over `vars n` inputs decided by deterministic `SpaceMachine`s of
space `≤ S n`. -/
def InDSPACEVar (vars S : Nat → Nat) (f : (n : Nat) → (Fin (vars n) → Bool) → Bool) : Prop :=
  ∃ M : (n : Nat) → SpaceMachine (vars n),
    ∀ n : Nat, (M n).space ≤ S n ∧ ∀ x, (M n).accepts x ↔ f n x = true

/-- Boolean function family `f` over `vars n` inputs decided by nondeterministic `NSpaceMachine`s
of space `≤ S n`. -/
def InNSPACEVar (vars S : Nat → Nat) (f : (n : Nat) → (Fin (vars n) → Bool) → Bool) : Prop :=
  ∃ M : (n : Nat) → NSpaceMachine (vars n),
    ∀ n : Nat, (M n).space ≤ S n ∧ ∀ x, (M n).accepts x ↔ f n x = true

/-- `NC^k` over `vars n` inputs: polynomial size `cs * (n + 2) ^ ks` and depth
`cd * (Nat.log2 (n + 2) + 1) ^ k`. -/
def InNCkVar (vars : Nat → Nat) (k : Nat) (f : (n : Nat) → (Fin (vars n) → Bool) → Bool) : Prop :=
  ∃ cs ks cd : Nat,
    InSIZE_DEPTHVar vars (fun n => cs * (n + 2) ^ ks) (fun n => cd * (Nat.log2 (n + 2) + 1) ^ k) f

/-- Standard `n`-input `DEPTH(D)` class. -/
def InDEPTH (D : Nat → Nat) (f : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  InDEPTHVar id D f

/-- Standard `n`-input `SIZE_DEPTH(Z, D)` class. -/
def InSIZE_DEPTH (Z D : Nat → Nat) (f : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  InSIZE_DEPTHVar id Z D f

/-- Standard `n`-input deterministic `DSPACE(S)` class. -/
def InDSPACE (S : Nat → Nat) (f : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  InDSPACEVar id S f

/-- Standard `n`-input nondeterministic `NSPACE(S)` class. -/
def InNSPACE (S : Nat → Nat) (f : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  InNSPACEVar id S f

/-- Standard `n`-input `NC^k`: polynomial size and `O(log^k n)` depth. -/
def InNCk (k : Nat) (f : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  InNCkVar id k f

/-- Standard `n`-input `NC = ⋃_k NC^k`. -/
def InNC (f : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ k : Nat, InNCk k f

/-- Standard `n`-input `L = DSPACE(O(log n))`. -/
def InL (f : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ c : Nat, InDSPACE (fun n => c * (Nat.log2 (n + 2) + 1)) f

/-- Standard `n`-input `NL = NSPACE(O(log n))`. -/
def InNL (f : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ c : Nat, InNSPACE (fun n => c * (Nat.log2 (n + 2) + 1)) f

/-- Standard `n`-input `DSPACE(O(log² n))`. -/
def InDSPACE_log_sq (f : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ c : Nat, InDSPACE (fun n => c * (Nat.log2 (n + 2) + 1) ^ 2) f

/-- Standard `n`-input `DSPACE(polylog n) = ⋃_k DSPACE(O(log^k n))`. -/
def InPolylogSPACE (f : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ c k : Nat, InDSPACE (fun n => c * (Nat.log2 (n + 2) + 1) ^ k) f

/-- Standard `n`-input `DEPTH(polylog n) = ⋃_k DEPTH(O(log^k n))`. -/
def InPolylogDEPTH (f : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ c k : Nat, InDEPTH (fun n => c * (Nat.log2 (n + 2) + 1) ^ k) f

/-- Standard `n`-input `PSPACE = DSPACE(poly n) = ⋃_k DSPACE(O(n^k))`. -/
def InPSPACE_space (f : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ c k : Nat, InDSPACE (fun n => c * (n + 2) ^ k) f

/-- Standard `n`-input `DEPTH(poly n) = ⋃_k DEPTH(O(n^k))`. -/
def InDEPTH_poly (f : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ c k : Nat, InDEPTH (fun n => c * (n + 2) ^ k) f

/-- Dropping the size constraint maps `InSIZE_DEPTHVar` into `InDEPTHVar`. -/
theorem inSIZE_DEPTHVar_to_inDEPTHVar {vars Z D : Nat → Nat}
    {f : (n : Nat) → (Fin (vars n) → Bool) → Bool}
    (h : InSIZE_DEPTHVar vars Z D f) : InDEPTHVar vars D f := by
  rcases h with ⟨C, hC⟩
  exact ⟨C, fun n => ⟨(hC n).1, (hC n).2.2.1, (hC n).2.2.2⟩⟩

/-- Monotonicity of `InDSPACEVar` in the space bound. -/
theorem inDSPACEVar_mono {vars S₁ S₂ : Nat → Nat}
    {f : (n : Nat) → (Fin (vars n) → Bool) → Bool}
    (hle : ∀ n, S₁ n ≤ S₂ n) (h : InDSPACEVar vars S₁ f) : InDSPACEVar vars S₂ f := by
  rcases h with ⟨M, hM⟩
  exact ⟨M, fun n => ⟨Nat.le_trans (hM n).1 (hle n), (hM n).2⟩⟩

/-- Monotonicity of `InDEPTHVar` in the depth bound. -/
theorem inDEPTHVar_mono {vars D₁ D₂ : Nat → Nat}
    {f : (n : Nat) → (Fin (vars n) → Bool) → Bool}
    (hle : ∀ n, D₁ n ≤ D₂ n) (h : InDEPTHVar vars D₁ f) : InDEPTHVar vars D₂ f := by
  rcases h with ⟨C, hC⟩
  exact ⟨C, fun n => ⟨(hC n).1, Nat.le_trans (hC n).2.1 (hle n), (hC n).2.2⟩⟩

/-! ## Section 2: Flagship Borodin (1977) Theorems -/

/-- **Borodin's Theorem 1 (Parameterized `DEPTH(D) ⊆ DSPACE(2 * D + 3)`):**
Every fan-in-2 circuit family of depth `≤ D n` is simulated in `2 * D n + 3` deterministic space
bits (`2 * D n` DFS stack bits plus `3` control/sentinel bits). -/
theorem borodin77_depth_in_dspace_var {vars D : Nat → Nat}
    {f : (n : Nat) → (Fin (vars n) → Bool) → Bool}
    (h : InDEPTHVar vars D f) : InDSPACEVar vars (fun n => 2 * D n + 3) f := by
  rcases h with ⟨C, hC⟩
  refine ⟨fun n => dfsSpaceMachine (C n), fun n => ?_⟩
  have h1 := borodin77_depth_subseteq_dspace (hC n).1
  refine ⟨?_, fun x => ?_⟩
  · dsimp only
    have hd := (hC n).2.1
    omega
  · rw [h1.2 x, (hC n).2.2 x]

/-- **Borodin's Theorem 1 (`borodin77_depth_in_dspace`):**
`DEPTH(D) ⊆ DSPACE(2 * D + 3)` on `n`-bit Boolean function families. -/
theorem borodin77_depth_in_dspace {D : Nat → Nat} {f : (n : Nat) → (Fin n → Bool) → Bool}
    (h : InDEPTH D f) : InDSPACE (fun n => 2 * D n + 3) f :=
  borodin77_depth_in_dspace_var h

/-- **`NC^k ⊆ DSPACE(O(log^k n))` (`borodin77_nck_subseteq_dspace`):**
Every `NC^k` family is simulated in `O(log^k n)` deterministic space. -/
theorem borodin77_nck_subseteq_dspace {k : Nat} {f : (n : Nat) → (Fin n → Bool) → Bool}
    (h : InNCk k f) :
    ∃ c : Nat, InDSPACE (fun n => c * (Nat.log2 (n + 2) + 1) ^ k) f := by
  rcases h with ⟨_, _, cd, hsd⟩
  have hds := borodin77_depth_in_dspace (inSIZE_DEPTHVar_to_inDEPTHVar hsd)
  refine ⟨2 * cd + 3, inDSPACEVar_mono (fun n => ?_) hds⟩
  have hpow_pos : 1 ≤ (Nat.log2 (n + 2) + 1) ^ k := Nat.pow_pos (by omega)
  have hlin : (2 * cd + 3) * (Nat.log2 (n + 2) + 1) ^ k =
      2 * (cd * (Nat.log2 (n + 2) + 1) ^ k) + 3 * (Nat.log2 (n + 2) + 1) ^ k := by ring
  omega

/-- **`NC¹ ⊆ L` (`borodin77_nc1_subseteq_L`):**
Every `NC¹` function family belongs to `L = DSPACE(O(log n))`. -/
theorem borodin77_nc1_subseteq_L {f : (n : Nat) → (Fin n → Bool) → Bool} (h : InNCk 1 f) :
    InL f := by
  obtain ⟨c, hc⟩ := borodin77_nck_subseteq_dspace h
  exact ⟨c, inDSPACEVar_mono (fun n => by simp) hc⟩

/-- **`NC² ⊆ DSPACE(O(log² n))` (`borodin77_nc2_subseteq_dspace_log_sq`):**
Every `NC²` function family belongs to `DSPACE(O(log² n))`. -/
theorem borodin77_nc2_subseteq_dspace_log_sq {f : (n : Nat) → (Fin n → Bool) → Bool}
    (h : InNCk 2 f) : InDSPACE_log_sq f :=
  borodin77_nck_subseteq_dspace h

/-- **Deterministic Space Embeds into Nondeterministic Space (`borodin77_dspace_subseteq_nspace`):**
`DSPACE(S) ⊆ NSPACE(S)` with exact space preservation. -/
theorem borodin77_dspace_subseteq_nspace_var {vars S : Nat → Nat}
    {f : (n : Nat) → (Fin (vars n) → Bool) → Bool}
    (h : InDSPACEVar vars S f) : InNSPACEVar vars S f := by
  rcases h with ⟨M, hM⟩
  refine ⟨fun n => (M n).toNSpaceMachine, fun n => ?_⟩
  refine ⟨(hM n).1, fun x => ?_⟩
  rw [(M n).toNSpaceMachine_accepts_iff x, (hM n).2 x]

/-- **`L ⊆ NL` (`borodin77_L_subseteq_NL`):** Every `L` family belongs to `NL`. -/
theorem borodin77_L_subseteq_NL {f : (n : Nat) → (Fin n → Bool) → Bool} (h : InL f) : InNL f := by
  rcases h with ⟨c, hc⟩
  exact ⟨c, borodin77_dspace_subseteq_nspace_var hc⟩

/-- **Borodin's Theorem 2 (Parameterized Size & Depth):**
Every `NSPACE(S)` family is computed by fan-in-2 Boolean circuits of size
`≤ 2 * (S n + 1) * 2 ^ (3 * S n) + 1` and depth `≤ (S n + 1)²`. -/
theorem borodin77_nspace_in_size_depth_var {vars S : Nat → Nat}
    {f : (n : Nat) → (Fin (vars n) → Bool) → Bool}
    (h : InNSPACEVar vars S f) :
    InSIZE_DEPTHVar vars
      (fun n => 2 * (S n + 1) * 2 ^ (3 * S n) + 1)
      (fun n => (S n + 1) ^ 2) f := by
  rcases h with ⟨M, hM⟩
  refine ⟨fun n => borodinReachCircuit (M n), fun n => ?_⟩
  have hwf := borodinReachCircuit_wellFormed (M n)
  have hsp := (hM n).1
  have hdep := (borodinReachCircuit_depth_le (M n)).2
  have hsz := (borodinReachCircuit_size_le (M n)).2
  refine ⟨hwf, ?_, ?_, fun x => ?_⟩
  · dsimp only
    have hpow : 2 ^ (3 * (M n).space) ≤ 2 ^ (3 * S n) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 3 hsp)
    have hmul : 2 * ((M n).space + 1) * 2 ^ (3 * (M n).space) ≤ 2 * (S n + 1) * 2 ^ (3 * S n) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hsp)) hpow
    omega
  · exact Nat.le_trans hdep (Nat.pow_le_pow_left (Nat.succ_le_succ hsp) 2)
  · apply Bool.eq_iff_iff.mpr
    rw [borodin77_matSq_reach_iff (M n) x, (hM n).2 x]

/-- **Borodin's Theorem 2 (`borodin77_nspace_in_depth_sq`):**
`NSPACE(S) ⊆ DEPTH((S + 1)²)` on `n`-bit Boolean function families. -/
theorem borodin77_nspace_in_depth_sq {S : Nat → Nat} {f : (n : Nat) → (Fin n → Bool) → Bool}
    (h : InNSPACE S f) : InDEPTH (fun n => (S n + 1) ^ 2) f :=
  inSIZE_DEPTHVar_to_inDEPTHVar (borodin77_nspace_in_size_depth_var h)

private theorem two_pow_log2_succ_le (m : Nat) : 2 ^ (Nat.log2 m + 1) ≤ 2 * (m + 1) := by
  by_cases hm : m = 0
  · subst hm; decide
  · have hle : 2 ^ Nat.log2 m ≤ m := by
      rw [Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self 2 hm
    have hpow : 2 ^ (Nat.log2 m + 1) = 2 * 2 ^ Nat.log2 m := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

private theorem log2_succ_le (m : Nat) : Nat.log2 (m + 2) + 1 ≤ m + 2 := by
  have hlt : Nat.log2 (m + 2) < m + 2 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_lt_self 2 (by omega)
  omega

/-- **`NL ⊆ NC²` (`borodin77_nl_subseteq_nc2`):**
Every nondeterministic log-space language family is computed by polynomial-size `O(log² n)`-depth
fan-in-2 Boolean circuits via Borodin's parallel Boolean matrix squaring. -/
theorem borodin77_nl_subseteq_nc2 {f : (n : Nat) → (Fin n → Bool) → Bool} (h : InNL f) :
    InNCk 2 f := by
  rcases h with ⟨c, hM⟩
  have hsd := borodin77_nspace_in_size_depth_var hM
  rcases hsd with ⟨C, hC⟩
  refine ⟨2 * (c + 1) * 4 ^ (3 * c) + 1, 3 * c + 1, (c + 1) ^ 2, C, fun n => ?_⟩
  refine ⟨(hC n).1, ?_, ?_, (hC n).2.2.2⟩
  · have hsz := (hC n).2.1
    have hlog_le : Nat.log2 (n + 2) + 1 ≤ n + 2 := log2_succ_le n
    have hpow_base : 2 ^ (Nat.log2 (n + 2) + 1) ≤ 4 * (n + 2) := by
      have h1 := two_pow_log2_succ_le (n + 2)
      omega
    have hpow3c : 2 ^ (3 * (c * (Nat.log2 (n + 2) + 1))) ≤ 4 ^ (3 * c) * (n + 2) ^ (3 * c) := by
      calc 2 ^ (3 * (c * (Nat.log2 (n + 2) + 1)))
          = 2 ^ ((Nat.log2 (n + 2) + 1) * (3 * c)) := by congr 1; ring
        _ = (2 ^ (Nat.log2 (n + 2) + 1)) ^ (3 * c) := Nat.pow_mul 2 _ _
        _ ≤ (4 * (n + 2)) ^ (3 * c) := Nat.pow_le_pow_left hpow_base (3 * c)
        _ = 4 ^ (3 * c) * (n + 2) ^ (3 * c) := Nat.mul_pow 4 (n + 2) (3 * c)
    have hlin : c * (Nat.log2 (n + 2) + 1) + 1 ≤ (c + 1) * (n + 2) := by
      have h1 : c * (Nat.log2 (n + 2) + 1) ≤ c * (n + 2) := Nat.mul_le_mul_left c hlog_le
      have h2 : (c + 1) * (n + 2) = c * (n + 2) + (n + 2) := by ring
      omega
    have hprod :
        2 * (c * (Nat.log2 (n + 2) + 1) + 1) * 2 ^ (3 * (c * (Nat.log2 (n + 2) + 1))) ≤
          2 * (c + 1) * 4 ^ (3 * c) * (n + 2) ^ (3 * c + 1) := by
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hlin) hpow3c
      have hre : 2 * ((c + 1) * (n + 2)) * (4 ^ (3 * c) * (n + 2) ^ (3 * c)) =
          2 * (c + 1) * 4 ^ (3 * c) * (n + 2) ^ (3 * c + 1) := by
        rw [Nat.pow_succ]; ring
      exact Nat.le_trans hmul (Nat.le_of_eq hre)
    have hpos : 1 ≤ (n + 2) ^ (3 * c + 1) := Nat.pow_pos (by omega)
    have hrhs : (2 * (c + 1) * 4 ^ (3 * c) + 1) * (n + 2) ^ (3 * c + 1) =
        2 * (c + 1) * 4 ^ (3 * c) * (n + 2) ^ (3 * c + 1) + (n + 2) ^ (3 * c + 1) := by ring
    dsimp only at hsz ⊢
    omega
  · have hdep := (hC n).2.2.1
    have h1 : c * (Nat.log2 (n + 2) + 1) + 1 ≤ (c + 1) * (Nat.log2 (n + 2) + 1) := by
      have hpos : 1 ≤ Nat.log2 (n + 2) + 1 := by omega
      have hre : (c + 1) * (Nat.log2 (n + 2) + 1) =
          c * (Nat.log2 (n + 2) + 1) + (Nat.log2 (n + 2) + 1) := by ring
      omega
    calc (C n).depth ≤ (c * (Nat.log2 (n + 2) + 1) + 1) ^ 2 := hdep
      _ ≤ ((c + 1) * (Nat.log2 (n + 2) + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (c + 1) ^ 2 * (Nat.log2 (n + 2) + 1) ^ 2 := Nat.mul_pow _ _ 2

/-- **Borodin's Circuit-Theoretic Proof of Savitch's Theorem (`borodin77_savitch_from_space_depth`):**
Composing Theorem 2 (`borodin77_nspace_in_depth_sq`) with Theorem 1 (`borodin77_depth_in_dspace`)
proves `NSPACE(S) ⊆ DSPACE(2 * (S + 1)² + 3)` in two lines. -/
theorem borodin77_savitch_from_space_depth {S : Nat → Nat}
    {f : (n : Nat) → (Fin n → Bool) → Bool}
    (h : InNSPACE S f) : InDSPACE (fun n => 2 * (S n + 1) ^ 2 + 3) f :=
  borodin77_depth_in_dspace (borodin77_nspace_in_depth_sq h)

/-- **`DSPACE(polylog n) ↔ DEPTH(polylog n)` (`borodin77_polylog_space_iff_polylog_depth`):**
Unconditional bidirectional equivalence between polylogarithmic space and polylogarithmic circuit
depth (`DSPACE(O(log^k)) ⊆ DEPTH(O(log^{2k})) ⊆ DSPACE(O(log^{2k}))`). -/
theorem borodin77_polylog_space_iff_polylog_depth {f : (n : Nat) → (Fin n → Bool) → Bool} :
    InPolylogSPACE f ↔ InPolylogDEPTH f := by
  constructor
  · rintro ⟨c, k, hds⟩
    have hdep := borodin77_nspace_in_depth_sq (borodin77_dspace_subseteq_nspace_var hds)
    refine ⟨(c + 1) ^ 2, 2 * k, inDEPTHVar_mono (fun n => ?_) hdep⟩
    have hpos : 1 ≤ (Nat.log2 (n + 2) + 1) ^ k := Nat.pow_pos (by omega)
    have h1 : c * (Nat.log2 (n + 2) + 1) ^ k + 1 ≤ (c + 1) * (Nat.log2 (n + 2) + 1) ^ k := by
      have hre : (c + 1) * (Nat.log2 (n + 2) + 1) ^ k =
          c * (Nat.log2 (n + 2) + 1) ^ k + (Nat.log2 (n + 2) + 1) ^ k := by ring
      omega
    calc (c * (Nat.log2 (n + 2) + 1) ^ k + 1) ^ 2
        ≤ ((c + 1) * (Nat.log2 (n + 2) + 1) ^ k) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (c + 1) ^ 2 * ((Nat.log2 (n + 2) + 1) ^ k) ^ 2 := Nat.mul_pow _ _ 2
      _ = (c + 1) ^ 2 * (Nat.log2 (n + 2) + 1) ^ (2 * k) := by
          rw [← Nat.pow_mul, Nat.mul_comm k 2]
  · rintro ⟨c, k, hdep⟩
    have hds := borodin77_depth_in_dspace hdep
    refine ⟨2 * c + 3, k, inDSPACEVar_mono (fun n => ?_) hds⟩
    have hpos : 1 ≤ (Nat.log2 (n + 2) + 1) ^ k := Nat.pow_pos (by omega)
    have hre : (2 * c + 3) * (Nat.log2 (n + 2) + 1) ^ k =
        2 * (c * (Nat.log2 (n + 2) + 1) ^ k) + 3 * (Nat.log2 (n + 2) + 1) ^ k := by ring
    omega

/-- **`PSPACE = DSPACE(poly) ↔ DEPTH(poly)` (`borodin77_pspace_iff_poly_depth`):**
Unconditional bidirectional equivalence between polynomial space and polynomial circuit depth. -/
theorem borodin77_pspace_iff_poly_depth {f : (n : Nat) → (Fin n → Bool) → Bool} :
    InPSPACE_space f ↔ InDEPTH_poly f := by
  constructor
  · rintro ⟨c, k, hds⟩
    have hdep := borodin77_nspace_in_depth_sq (borodin77_dspace_subseteq_nspace_var hds)
    refine ⟨(c + 1) ^ 2, 2 * k, inDEPTHVar_mono (fun n => ?_) hdep⟩
    have hpos : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
    have h1 : c * (n + 2) ^ k + 1 ≤ (c + 1) * (n + 2) ^ k := by
      have hre : (c + 1) * (n + 2) ^ k = c * (n + 2) ^ k + (n + 2) ^ k := by ring
      omega
    calc (c * (n + 2) ^ k + 1) ^ 2
        ≤ ((c + 1) * (n + 2) ^ k) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (c + 1) ^ 2 * ((n + 2) ^ k) ^ 2 := Nat.mul_pow _ _ 2
      _ = (c + 1) ^ 2 * (n + 2) ^ (2 * k) := by rw [← Nat.pow_mul, Nat.mul_comm k 2]
  · rintro ⟨c, k, hdep⟩
    have hds := borodin77_depth_in_dspace hdep
    refine ⟨2 * c + 3, k, inDSPACEVar_mono (fun n => ?_) hds⟩
    have hpos : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
    have hre : (2 * c + 3) * (n + 2) ^ k =
        2 * (c * (n + 2) ^ k) + 3 * (n + 2) ^ k := by ring
    omega

/-- **Borodin's `NC`/Space Hierarchy Sandwich (`borodin77_nc_space_sandwich`):**
Packs the full unconditional inclusion chain:
`NC¹ ⊆ L ⊆ NL ⊆ NC² ⊆ DSPACE(log² n) ⊆ DSPACE(polylog n) = DEPTH(polylog n)`,
together with `NC ⊆ DSPACE(polylog n)` and `PSPACE = DEPTH(poly)`. -/
theorem borodin77_nc_space_sandwich {f : (n : Nat) → (Fin n → Bool) → Bool} :
    (InNCk 1 f → InL f) ∧
    (InL f → InNL f) ∧
    (InNL f → InNCk 2 f) ∧
    (InNCk 2 f → InDSPACE_log_sq f) ∧
    (InDSPACE_log_sq f → InPolylogSPACE f) ∧
    (InNC f → InPolylogSPACE f) ∧
    (InPolylogSPACE f ↔ InPolylogDEPTH f) ∧
    (InPSPACE_space f ↔ InDEPTH_poly f) :=
  ⟨borodin77_nc1_subseteq_L,
   borodin77_L_subseteq_NL,
   borodin77_nl_subseteq_nc2,
   borodin77_nc2_subseteq_dspace_log_sq,
   fun ⟨c, hc⟩ => ⟨c, 2, hc⟩,
   fun ⟨k, hk⟩ => let ⟨c, hc⟩ := borodin77_nck_subseteq_dspace hk; ⟨c, k, hc⟩,
   borodin77_polylog_space_iff_polylog_depth,
   borodin77_pspace_iff_poly_depth⟩

/-! ## Section 3: Concrete Witnesses — Explicit `STCONN` and `OR_n` Depth–Space Tightness -/

/-- Row-major index `(u, v) ↦ u * m + v` into `Fin (m * m)`. -/
def adjIdx {m : Nat} (u v : Fin m) : Fin (m * m) :=
  ⟨u.val * m + v.val, by
    have hu : u.val + 1 ≤ m := u.isLt
    have hv : v.val < m := v.isLt
    calc u.val * m + v.val < u.val * m + m := Nat.add_lt_add_left hv _
      _ = (u.val + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m hu⟩

/-- Decode an `m * m`-bit input vector `x` into a directed graph adjacency matrix on `Fin m`. -/
def decodeAdj (m : Nat) (x : Fin (m * m) → Bool) (u v : Fin m) : Bool :=
  x (adjIdx u v)

/-- Nondeterministic `⌈log₂(m + 1)⌉`-space machine solving `STCONN` (`0 →* m`) on `(m + 1)`-vertex
directed graphs encoded by `(m + 1) * (m + 1)` Boolean adjacency bits. -/
def stconnMachine (m : Nat) : NSpaceMachine ((m + 1) * (m + 1)) where
  numConfigs := m + 1
  space := Nat.clog 2 (m + 1)
  configs_le := Nat.le_pow_clog (by omega) (m + 1)
  start := ⟨0, Nat.zero_lt_succ m⟩
  accept := ⟨m, Nat.lt_succ_self m⟩
  guard u v := .varTrue (adjIdx u v)

/-- Explicit `O(log² m)`-depth, `O(m³ log m)`-size fan-in-2 Boolean circuit solving `STCONN` on
`(m + 1)`-vertex directed graphs via Borodin's parallel Boolean matrix squaring. -/
def stconnCircuit (m : Nat) : BorCircuit ((m + 1) * (m + 1)) :=
  borodinReachCircuit (stconnMachine m)

/-- Exact correctness, `O(log² m)` depth, and `O(m³ log m)` size for `stconnCircuit m`. -/
theorem stconnCircuit_spec (m : Nat) :
    (stconnCircuit m).WellFormed ∧
    (stconnCircuit m).depth ≤ (Nat.clog 2 (m + 1) + 1) ^ 2 ∧
    (stconnCircuit m).size ≤
      2 * (m + 1) ^ 2 + 2 * Nat.clog 2 (m + 1) * (m + 1) ^ 3 + 1 ∧
    ∀ x : Fin ((m + 1) * (m + 1)) → Bool,
      (stconnCircuit m).eval x = true ↔
        Reachable (decodeAdj (m + 1) x) ⟨0, Nat.zero_lt_succ m⟩ ⟨m, Nat.lt_succ_self m⟩ := by
  refine ⟨borodinReachCircuit_wellFormed (stconnMachine m),
    (borodinReachCircuit_depth_le (stconnMachine m)).2,
    (borodinReachCircuit_size_le (stconnMachine m)).1,
    fun x => ?_⟩
  exact borodin77_matSq_reach_iff (stconnMachine m) x

/-- Concrete 4-vertex directed path `0 → 1 → 2 → 3`. -/
def graphPath4 : Fin (4 * 4) → Bool := fun idx =>
  idx.val == 1 || idx.val == 6 || idx.val == 11

/-- Concrete 4-vertex directed cycle `0 → 1 → 2 → 0` with isolated target `3`. -/
def graphCycle4Iso : Fin (4 * 4) → Bool := fun idx =>
  idx.val == 1 || idx.val == 6 || idx.val == 8

/-- Concrete 4-vertex disconnected graph with self-loops only (`u → u`). -/
def graphDisconn4 : Fin (4 * 4) → Bool := fun idx =>
  idx.val == 0 || idx.val == 5 || idx.val == 10 || idx.val == 15

/-- Kernel-verified concrete `STCONN` witness 1: `stconnCircuit 3` accepts the directed path
`0 → 1 → 2 → 3`. -/
theorem stconn_witness_path4 : (stconnCircuit 3).eval graphPath4 = true := by
  rw [(stconnCircuit_spec 3).2.2.2 graphPath4]
  refine ⟨3, ?_⟩
  exact WalkLe.step (w := ⟨1, by decide⟩) (by decide)
    (WalkLe.step (w := ⟨2, by decide⟩) (by decide)
      (WalkLe.step (w := ⟨3, by decide⟩) (by decide) (WalkLe.refl 0 ⟨3, by decide⟩)))

/-- Kernel-verified concrete `STCONN` witness 2: `stconnCircuit 3` rejects the directed cycle
`0 → 1 → 2 → 0` with isolated target `3`. -/
theorem stconn_witness_cycle4Iso : (stconnCircuit 3).eval graphCycle4Iso = false := by
  apply Bool.eq_false_iff.mpr
  intro htrue
  rw [(stconnCircuit_spec 3).2.2.2 graphCycle4Iso] at htrue
  obtain ⟨k, hk⟩ := htrue
  have hdec : ∀ u w : Fin 4, decodeAdj 4 graphCycle4Iso u w = true → u.val < 3 → w.val < 3 := by
    decide
  have hstay : ∀ {k : Nat} {u v : Fin 4},
      WalkLe (decodeAdj 4 graphCycle4Iso) k u v → u.val < 3 → v.val < 3 := by
    intro k u v hw
    induction hw with
    | refl _ _ => exact id
    | @step _ u w v hedge _ ih =>
        intro hu
        exact ih (hdec u w hedge hu)
  have hlt : (3 : Nat) < 3 := hstay hk (by decide)
  omega

/-- Kernel-verified concrete `STCONN` witness 3: `stconnCircuit 3` rejects the disconnected
self-loop graph. -/
theorem stconn_witness_disconn4 : (stconnCircuit 3).eval graphDisconn4 = false := by
  apply Bool.eq_false_iff.mpr
  intro htrue
  rw [(stconnCircuit_spec 3).2.2.2 graphDisconn4] at htrue
  obtain ⟨k, hk⟩ := htrue
  have hdec : ∀ u w : Fin 4, decodeAdj 4 graphDisconn4 u w = true → u = w := by decide
  have hstay : ∀ {k : Nat} {u v : Fin 4},
      WalkLe (decodeAdj 4 graphDisconn4) k u v → u = v := by
    intro k u v hw
    induction hw with
    | refl _ _ => rfl
    | @step _ u w v hedge _ ih =>
        exact (hdec u w hedge).trans ih
  have h03 : (⟨0, by decide⟩ : Fin 4) = ⟨3, by decide⟩ := hstay hk
  cases h03

/-- Emit input variable wires `var i` for `i ∈ is`. -/
def emitVarList {n : Nat} (b : BorBuilder n) : List (Fin n) → BorBuilder n × List Nat
  | [] => (b, [])
  | i :: is =>
      let (b₁, w) := b.emit (.var i)
      let (b₂, ws) := emitVarList b₁ is
      (b₂, w :: ws)

/-- Exact specification for `emitVarList`. -/
theorem emitVarList_spec {n : Nat} :
    ∀ (is : List (Fin n)) (b : BorBuilder n),
      b.WellFormed →
      let res := emitVarList b is
      b.IsPrefix res.1 ∧
      res.1.WellFormed ∧
      res.2.length = is.length ∧
      res.1.size = b.size + is.length ∧
      (∀ w ∈ res.2, w < res.1.size ∧ depthWire res.1.gates w ≤ 0) ∧
      ∀ x : Fin n → Bool, res.2.any (evalWire res.1.gates x) = is.any x
  | [], b, hb => by
      dsimp only [emitVarList]
      refine ⟨BorBuilder.IsPrefix.refl b, hb, rfl, (Nat.add_zero _).symm,
        (fun _ h => nomatch h), fun _ => rfl⟩
  | i :: is, b, hb => by
      dsimp only [emitVarList]
      have hp1 : b.IsPrefix (b.emit (.var i)).1 := b.emit_isPrefix _
      have hb1 : (b.emit (.var i)).1.WellFormed := b.emit_wellFormed hb trivial
      have hsz1 : (b.emit (.var i)).1.size = b.size + 1 := b.emit_size _
      have hw1_lt : (b.emit (.var i)).2 < (b.emit (.var i)).1.size := by
        rw [hsz1]; exact Nat.lt_succ_self _
      have hw1_dep : depthWire (b.emit (.var i)).1.gates (b.emit (.var i)).2 ≤ 0 := by
        rw [(b.emit_var_spec i (fun _ => false)).2]
      have ih := emitVarList_spec is (b.emit (.var i)).1 hb1
      refine ⟨hp1.trans ih.1, ih.2.1, ?_, ?_, ?_, fun x => ?_⟩
      · simp only [List.length_cons, ih.2.2.1]
      · have hsz2 := ih.2.2.2.1
        simp only [List.length_cons]
        omega
      · intro w hw
        rw [List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact ⟨Nat.lt_of_lt_of_le hw1_lt ih.1.size_le,
            by rw [ih.1.depthWire_eq (b.emit (.var i)).2 hw1_lt]; exact hw1_dep⟩
        · exact ih.2.2.2.2.1 w hw
      · simp only [List.any_cons]
        rw [ih.1.evalWire_eq x (b.emit (.var i)).2 hw1_lt, (b.emit_var_spec i x).1, ih.2.2.2.2.2 x]

/-- Explicit `n`-variable balanced binary `OR_n` circuit of depth `≤ Nat.clog 2 n` and linear size
`≤ 2 * n + 2`. -/
def balancedOrCircuit (n : Nat) : BorCircuit n :=
  let (b₁, ws) := emitVarList (BorBuilder.empty n) (List.finRange n)
  let (b₂, out) := emitBalancedOr b₁ ws
  b₂.toCircuit out

/-- Exact correctness, `⌈log₂ n⌉` depth, linear size, and `2 * ⌈log₂ n⌉ + 3` DFS space bound
for `balancedOrCircuit n`. -/
theorem balancedOrCircuit_spec (n : Nat) :
    (balancedOrCircuit n).WellFormed ∧
    (balancedOrCircuit n).depth ≤ Nat.clog 2 n ∧
    (balancedOrCircuit n).size ≤ 2 * n + 2 ∧
    (dfsSpaceMachine (balancedOrCircuit n)).space ≤ 2 * Nat.clog 2 n + 3 ∧
    ∀ x : Fin n → Bool,
      (balancedOrCircuit n).eval x = true ↔ ∃ i : Fin n, x i = true := by
  dsimp only [balancedOrCircuit, BorBuilder.toCircuit, BorCircuit.WellFormed, BorCircuit.depth,
    BorCircuit.depthWire, BorCircuit.size, BorCircuit.eval, BorCircuit.evalWire, dfsSpaceMachine]
  have hvars := emitVarList_spec (List.finRange n) (BorBuilder.empty n) (BorBuilder.empty_wellFormed n)
  have hvlen : (emitVarList (BorBuilder.empty n) (List.finRange n)).2.length = n := by
    rw [hvars.2.2.1, List.length_finRange]
  have hor := emitBalancedOr_spec hvars.2.1
    (emitVarList (BorBuilder.empty n) (List.finRange n)).2 0 hvars.2.2.2.2.1
  have hdep : depthWire (emitBalancedOr (emitVarList (BorBuilder.empty n) (List.finRange n)).1
      (emitVarList (BorBuilder.empty n) (List.finRange n)).2).1.gates
      (emitBalancedOr (emitVarList (BorBuilder.empty n) (List.finRange n)).1
      (emitVarList (BorBuilder.empty n) (List.finRange n)).2).2 ≤ Nat.clog 2 n := by
    have hd := hor.2.2.2.2.1
    rw [hvlen, Nat.zero_add] at hd
    exact hd
  refine ⟨⟨hor.2.2.1, hor.2.1⟩, hdep, ?_, ?_, fun x => ?_⟩
  · have hsz1 := hvars.2.2.2.1
    rw [List.length_finRange] at hsz1
    have hsz2 := hor.2.2.2.1
    rw [hvlen] at hsz2
    dsimp only [BorBuilder.empty, BorBuilder.size, List.length_nil] at hsz1 hsz2 ⊢
    omega
  · omega
  · rw [hor.2.2.2.2.2 x, hvars.2.2.2.2.2 x, List.any_eq_true]
    constructor
    · rintro ⟨i, _, hi⟩; exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩; exact ⟨i, List.mem_finRange i, hi⟩

/-- **Size-vs.-Depth Tightness (`balancedOrCircuit_beats_naive_tableau`):**
For every `n ≥ 16`, Borodin's DFS stack evaluator evaluates `OR_n` in strictly fewer than `n`
bits of deterministic space (`2 * ⌈log₂ n⌉ + 3 < n`), strictly beating `n`-bit naive tableau
storage. -/
theorem balancedOrCircuit_beats_naive_tableau {n : Nat} (hn : 16 ≤ n) :
    (dfsSpaceMachine (balancedOrCircuit n)).space < n := by
  have hsp := (balancedOrCircuit_spec n).2.2.2.1
  -- Show `2 * Nat.clog 2 n + 3 < n` by noting `n ≤ 2 ^ k` implies `2 * k + 3 < n` for `k ≥ 4`.
  have hclog_bound : ∀ m : Nat, 16 ≤ m → 2 * Nat.clog 2 m + 3 < m := by
    intro m hm
    have hpow : ∀ k : Nat, 4 ≤ k → 2 * k + 3 < 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
          by_cases hk4 : 4 ≤ k
          · have hih := ih hk4
            have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
            omega
          · have hkeq : k = 3 := by omega
            subst hkeq; decide
    by_cases hlt5 : Nat.clog 2 m ≤ 4
    · omega
    · have hgt : 2 ^ (Nat.clog 2 m - 1) < m :=
        Nat.pow_pred_clog_lt_self (by omega) (by omega)
      have hge4 : 4 ≤ Nat.clog 2 m - 1 := by omega
      have h1 := hpow (Nat.clog 2 m - 1) hge4
      have h2 : 2 * (Nat.clog 2 m - 1) + 3 + 2 < 2 ^ (Nat.clog 2 m - 1) + 2 := by omega
      -- Since `k - 1 ≥ 4`, `2 ^ (k - 1) ≥ 16`, and `2 * k + 3 = 2 * (k - 1) + 5 ≤ 2 ^ (k - 1) < m`!
      have hpow5 : ∀ j : Nat, 4 ≤ j → 2 * j + 5 ≤ 2 ^ j := by
        intro j hj
        induction j with
        | zero => omega
        | succ j ihj =>
            by_cases hj4 : 4 ≤ j
            · have hihj := ihj hj4
              have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
              omega
            · have hjeq : j = 3 := by omega
              subst hjeq; decide
      have h3 := hpow5 (Nat.clog 2 m - 1) hge4
      omega
  exact Nat.lt_of_le_of_lt hsp (hclog_bound n hn)

end PNP.Borodin77SpaceDepthEquivTheorem
