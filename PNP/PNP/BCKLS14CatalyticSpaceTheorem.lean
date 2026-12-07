/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCKLS14CatalyticTC1CompilerCore
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Bertrand

/-!
# Catalytic Space, `TC¹` in Catalytic Logspace, and Reachability

This module turns the transparent programs of `PNP.BCKLS14CatalyticTC1CompilerCore` into
catalytic computations in the sense of Buhrman, Cleve, Koucký, Loff, and Speelman, *Computing
with a full memory: catalytic space* (*STOC 2014*).

1. **Catalytic register machines (`CatState`, `catStep`, `catalytic_run`).** The catalytic
   tape is the register file `ρ → R`, which starts in an arbitrary state `τ`. The clean memory is
   a program counter and one accumulator in `R`. The machine records `τ t`, runs `P`, stores
   `σ t - τ t` where `σ` is the state after `P`, and runs `P⁻¹`. After `2 |P| + 2` steps it
   halts with the tape restored to exactly `τ`, for every `τ` (`catalytic_run`). This is the
   simulation of Lemma 15 of Buhrman et al., at register granularity. Restoration only uses the
   reversibility of `P`; the output is correct whenever `P` adds `f x` to register `t`
   (`catalytic_run_output`). The tape outside the registers mentioned by `P` is never touched
   (`catStep_iterate_tape_of_not_mem`).

2. **Configuration counting (`halts_within_card`, `CatMachine.time_bound`).** A deterministic
   system on a finite configuration space that halts does so within as many steps as there are
   configurations. For a bit-level catalytic machine with `s` clean bits and `c` catalytic bits
   that halts and restores its tape on every initial tape, this gives a running time below
   `2 ^ (s + c)`, so catalytic space `(s, c)` lies in deterministic time `2 ^ (s + c)` (and in
   deterministic space `s + c`, by running the machine itself).

3. **`TC¹` in catalytic logspace (`bckls14_tc1_subset_cl`).** Every layered threshold circuit of
   depth `d`, width `W`, `n` inputs, and fan-in below a prime `p` is computed by the catalytic
   register machine running the compiled program: every output bit is produced for every initial
   tape, the tape is restored exactly, the running time is `2 |P| + 2` with
   `|P| ≤ 8 ^ d · (n + 16 · d · W · p²)`, the catalytic tape consists of
   `(d + 1) · W · (p + 2)` registers over `ZMod p`, and the clean memory is
   `⌈log₂ (2 |P| + 3)⌉ + ⌈log₂ p⌉` bits. When `d ≤ K · ⌈log₂ (n + 2)⌉` and the remaining
   parameters are bounded by `(n + 2) ^ K`, the clean memory is at most
   `5 K ⌈log₂ (n + 2)⌉` bits (`bckls14_tc1_cleanBits_log`), which is the catalytic logspace bound
   of Theorem 17 of Buhrman et al. for these circuits.

4. **Reachability (`stconnTC`, `stconnTC_eval`, `bckls14_nl_subset_tc1_subset_cl`).** Directed
   `s`-`t` reachability on `n` vertices is computed by a layered threshold circuit of depth
   `2 ⌈log₂ n⌉ + 1`, width `n³`, and fan-in `≤ max n 2` that squares the reflexive adjacency
   matrix `⌈log₂ n⌉` times (`AND` gates are `Th₂`, `OR` gates are `Th₁`). Combined with the
   compiler and a Bertrand prime `n + 2 < p ≤ 2 (n + 2)`, reachability is decided by a catalytic
   register machine with `O(log n)` clean bits and polynomially many catalytic registers.

## Scope

The catalytic tape is modelled as a file of `ZMod p` registers rather than as a bit string; the
compact bit encoding of `ZMod p` used by Buhrman et al. when `p` is not a power of two is not
formalized here, and neither are logspace uniformity of circuit families or the `NL`-hardness of
reachability under logspace reductions.
-/

namespace PNP.BCKLS14

/-! ### 1. Catalytic register machines -/

section CatMachineRegs

variable {R : Type*} {ι : Type*} {ρ : Type*}

/-- The state of the catalytic register machine: program counter, accumulator, and catalytic
tape. -/
structure CatState (R : Type*) (ρ : Type*) : Type _ where
  -- The program counter.
  pc : ℕ
  -- The accumulator.
  acc : R
  -- The catalytic tape.
  tape : ρ → R

variable [DecidableEq ρ] [Ring R]

/-- One step of the catalytic simulation of `P` with output register `t`: at `pc = 0` record
`τ t`; for `1 ≤ pc ≤ |P|` run instruction `pc - 1` of `P`; at `pc = |P| + 1` store the
difference; for `|P| + 2 ≤ pc ≤ 2 |P| + 1` run the inverse program; afterwards halt. -/
def catStep (P : Prog R ι ρ) (t : ρ) (x : ι → R) (s : CatState R ρ) : CatState R ρ :=
  if h0 : s.pc = 0 then ⟨1, s.tape t, s.tape⟩
  else if h1 : s.pc ≤ P.length then
    ⟨s.pc + 1, s.acc, (P[s.pc - 1]'(by omega)).step x s.tape⟩
  else if h2 : s.pc = P.length + 1 then ⟨s.pc + 1, s.tape t - s.acc, s.tape⟩
  else if h3 : s.pc ≤ 2 * P.length + 1 then
    ⟨s.pc + 1, s.acc, ((Prog.inv P)[s.pc - P.length - 2]'(by simp; omega)).step x s.tape⟩
  else s

/-- Executing one more instruction of a prefix. -/
theorem exec_take_succ (P : Prog R ι ρ) (x : ι → R) (σ : ρ → R) {k : ℕ} (hk : k < P.length) :
    exec (P.take (k + 1)) x σ = (P[k]).step x (exec (P.take k) x σ) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, exec_append]
  rfl

/-- The first phase runs `P`. -/
theorem catStep_iterate_phase1 (P : Prog R ι ρ) (t : ρ) (x : ι → R) (a : R) (σ : ρ → R) :
    ∀ k ≤ P.length, (catStep P t x)^[k] ⟨1, a, σ⟩ = ⟨k + 1, a, exec (P.take k) x σ⟩ := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have h1 : k + 1 ≤ P.length := by omega
    simp [catStep, h1, exec_take_succ P x σ (show k < P.length by omega)]

/-- The second phase runs `P⁻¹`. -/
theorem catStep_iterate_phase2 (P : Prog R ι ρ) (t : ρ) (x : ι → R) (a : R) (σ : ρ → R) :
    ∀ k ≤ P.length, (catStep P t x)^[k] ⟨P.length + 2, a, σ⟩ =
      ⟨P.length + 2 + k, a, exec ((Prog.inv P).take k) x σ⟩ := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have h1 : ¬ P.length + 2 + k ≤ P.length := by omega
    have h2 : P.length + 2 + k ≠ P.length + 1 := by omega
    have h3 : P.length + 2 + k ≤ 2 * P.length + 1 := by omega
    have hidx : P.length + 2 + k - P.length - 2 = k := by omega
    simp [catStep, h1, h2, h3, hidx,
      exec_take_succ (Prog.inv P) x σ (show k < (Prog.inv P).length by simp; omega)]
    omega

/-- **Catalytic restoration.** After `2 |P| + 2` steps the machine has stored
`σ t - τ t` in its accumulator, where `σ = exec P x τ`, and the catalytic tape is back to exactly
`τ`, for every initial tape `τ`. -/
theorem catalytic_run (P : Prog R ι ρ) (t : ρ) (x : ι → R) (a : R) (τ : ρ → R) :
    (catStep P t x)^[2 * P.length + 2] ⟨0, a, τ⟩ =
      ⟨2 * P.length + 2, exec P x τ t - τ t, τ⟩ := by
  have e : 2 * P.length + 2 = P.length + (1 + (P.length + 1)) := by omega
  rw [e, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
  have s1 : (catStep P t x)^[1] ⟨0, a, τ⟩ = ⟨1, τ t, τ⟩ := by simp [catStep]
  rw [s1, catStep_iterate_phase1 P t x _ _ _ le_rfl, List.take_length]
  have s2 : (catStep P t x)^[1] ⟨P.length + 1, τ t, exec P x τ⟩ =
      ⟨P.length + 2, exec P x τ t - τ t, exec P x τ⟩ := by
    have h1 : ¬ P.length + 1 ≤ P.length := by omega
    simp [catStep, h1]
  rw [s2, catStep_iterate_phase2 P t x _ _ _ le_rfl]
  have hlen : (Prog.inv P).take P.length = Prog.inv P := by
    rw [List.take_of_length_le (by simp)]
  rw [hlen, exec_inv_exec]
  congr 1
  omega

/-- The output of the catalytic run when `P` adds `y` to register `t`. -/
theorem catalytic_run_output (P : Prog R ι ρ) (t : ρ) (x : ι → R) (a y : R) (τ : ρ → R)
    (hP : exec P x τ t = τ t + y) :
    (catStep P t x)^[2 * P.length + 2] ⟨0, a, τ⟩ = ⟨2 * P.length + 2, y, τ⟩ := by
  rw [catalytic_run, hP, add_sub_cancel_left]

/-- The machine halts at `pc = 2 |P| + 2`: the step function fixes every later state. -/
theorem catStep_halted (P : Prog R ι ρ) (t : ρ) (x : ι → R) (s : CatState R ρ)
    (hs : 2 * P.length + 2 ≤ s.pc) : catStep P t x s = s := by
  have h0 : s.pc ≠ 0 := by omega
  have h1 : ¬ s.pc ≤ P.length := by omega
  have h2 : s.pc ≠ P.length + 1 := by omega
  have h3 : ¬ s.pc ≤ 2 * P.length + 1 := by omega
  simp [catStep, h0, h1, h2, h3]

/-- One step never changes a tape register outside the registers used by `P`. -/
theorem catStep_tape_of_not_mem {P : Prog R ι ρ} {S : Finset ρ} (hP : UsesOnly P S) (t : ρ)
    (x : ι → R) (s : CatState R ρ) {r : ρ} (hr : r ∉ S) : (catStep P t x s).tape r = s.tape r := by
  have hPi : UsesOnly (Prog.inv P) S := hP.inv
  unfold catStep
  split_ifs with h0 h1 h2 h3
  · rfl
  · refine Instr.step_apply_of_ne _ x _ (fun h => hr ?_)
    exact h ▸ hP _ (List.getElem_mem _) _ (Instr.target_mem_regs _)
  · rfl
  · refine Instr.step_apply_of_ne _ x _ (fun h => hr ?_)
    exact h ▸ hPi _ (List.getElem_mem _) _ (Instr.target_mem_regs _)
  · rfl

/-- **Catalytic frame.** At every time step, the tape agrees with the initial tape outside the
registers used by `P`. -/
theorem catStep_iterate_tape_of_not_mem {P : Prog R ι ρ} {S : Finset ρ} (hP : UsesOnly P S)
    (t : ρ) (x : ι → R) (s : CatState R ρ) {r : ρ} (hr : r ∉ S) (k : ℕ) :
    ((catStep P t x)^[k] s).tape r = s.tape r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', catStep_tape_of_not_mem hP t x _ hr, ih]

end CatMachineRegs

/-- The clean memory of the catalytic register machine, in bits: the program counter ranges over
`0, …, 2 |P| + 2` and the accumulator over a ring with `q` elements. -/
def cleanBits (len q : ℕ) : ℕ := Nat.clog 2 (2 * len + 3) + Nat.clog 2 q

/-! ### 2. Configuration counting -/

/-- **Configuration counting.** A deterministic system on a finite configuration space that
reaches a halting configuration does so within fewer steps than there are configurations. -/
theorem halts_within_card {α : Type*} [Fintype α] (f : α → α) (H : α → Prop) (a : α)
    (h : ∃ k, H (f^[k] a)) : ∃ k < Fintype.card α, H (f^[k] a) := by
  classical
  have hk0 : H (f^[Nat.find h] a) := Nat.find_spec h
  refine ⟨Nat.find h, ?_, hk0⟩
  by_contra hge'
  have hge : Fintype.card α ≤ Nat.find h := Nat.le_of_not_lt hge'
  have key : ∀ i j : ℕ, i < j → j ≤ Nat.find h → f^[i] a = f^[j] a → False := by
    intro i j hij hj heq
    have hval : f^[Nat.find h - (j - i)] a = f^[Nat.find h] a := by
      have e1 : Nat.find h = (Nat.find h - j) + j := by omega
      have e2 : Nat.find h - (j - i) = (Nat.find h - j) + i := by omega
      rw [e2, Function.iterate_add_apply, heq, ← Function.iterate_add_apply, ← e1]
    exact Nat.find_min h (show Nat.find h - (j - i) < Nat.find h by omega) (hval ▸ hk0)
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card α + 1) => f^[i.val] a) (by simp)
  have hi := i.isLt
  have hj := j.isLt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact key i j hlt (by omega) heq
  · exact key j i hlt (by omega) heq.symm

/-- A bit-level catalytic machine with `s` clean bits and `c` catalytic bits on inputs `Inp`.
A configuration is a clean state together with the catalytic tape. -/
structure CatMachine (s c : ℕ) (Inp : Type*) : Type _ where
  -- The transition function.
  step : Inp → Fin (2 ^ s) × (Fin c → Bool) → Fin (2 ^ s) × (Fin c → Bool)
  -- The initial clean state.
  start : Fin (2 ^ s)
  -- The halting clean states.
  halted : Fin (2 ^ s) → Prop
  -- The accepting clean states.
  accept : Fin (2 ^ s) → Prop

namespace CatMachine

variable {s c : ℕ} {Inp : Type*}

/-- The configuration after `k` steps on input `x` and initial catalytic tape `τ`. -/
def run (M : CatMachine s c Inp) (x : Inp) (τ : Fin c → Bool) (k : ℕ) :
    Fin (2 ^ s) × (Fin c → Bool) :=
  (M.step x)^[k] (M.start, τ)

/-- Halting states are absorbing. -/
def Absorbing (M : CatMachine s c Inp) : Prop :=
  ∀ x q τ, M.halted q → M.step x (q, τ) = (q, τ)

/-- `M` catalytically decides `L`: on every input and every initial catalytic tape it reaches a
halting state with the tape restored and with acceptance equal to membership in `L`. -/
def Decides (M : CatMachine s c Inp) (L : Inp → Prop) : Prop :=
  ∀ x τ, ∃ k, M.halted (M.run x τ k).1 ∧ (M.run x τ k).2 = τ ∧ (M.accept (M.run x τ k).1 ↔ L x)

/-- The number of configurations is `2 ^ (s + c)`. -/
theorem card_config : Fintype.card (Fin (2 ^ s) × (Fin c → Bool)) = 2 ^ (s + c) := by
  simp [Fintype.card_prod, pow_add]

/-- Absorbing runs stay put once halted. -/
theorem run_eq_of_halted (M : CatMachine s c Inp) (hM : M.Absorbing) (x : Inp)
    (τ : Fin c → Bool) {k : ℕ} (hk : M.halted (M.run x τ k).1) (m : ℕ) :
    M.run x τ (k + m) = M.run x τ k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← add_assoc, run, Function.iterate_succ_apply', ← run, ih]
    exact hM x _ _ hk

/-- **Catalytic space `(s, c)` lies in deterministic time `2 ^ (s + c)`.** A catalytic machine
with absorbing halting states that catalytically decides `L` halts, restores its tape, and
answers correctly within fewer than `2 ^ (s + c)` steps, on every input and every initial
tape. -/
theorem time_bound (M : CatMachine s c Inp) (hM : M.Absorbing) {L : Inp → Prop}
    (hdec : M.Decides L) (x : Inp) (τ : Fin c → Bool) :
    ∃ k < 2 ^ (s + c), M.halted (M.run x τ k).1 ∧ (M.run x τ k).2 = τ ∧
      (M.accept (M.run x τ k).1 ↔ L x) := by
  obtain ⟨k, hk, htape, hacc⟩ := hdec x τ
  obtain ⟨k', hk', hhalt⟩ := halts_within_card (M.step x) (fun q => M.halted q.1) (M.start, τ)
    ⟨k, hk⟩
  rw [card_config] at hk'
  have hsame : M.run x τ k' = M.run x τ k := by
    rcases le_total k' k with hle | hle
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact (M.run_eq_of_halted hM x τ hhalt m).symm
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact M.run_eq_of_halted hM x τ hk m
  exact ⟨k', hk', hhalt, by rw [hsame]; exact htape, by rw [hsame]; exact hacc⟩

end CatMachine

/-! ### 3. `TC¹` in catalytic logspace -/

/-- `8 ^ d = 2 ^ (3 d)`. -/
theorem eight_pow (d : ℕ) : (8 : ℕ) ^ d = 2 ^ (3 * d) := by
  rw [pow_mul]
  norm_num

/-- Program-counter bits for a program of length `≤ 8 ^ d · M`. -/
theorem clog_pc_le {len d M : ℕ} (h : len ≤ 8 ^ d * M) :
    Nat.clog 2 (2 * len + 3) ≤ 3 * d + Nat.clog 2 (2 * M + 3) := by
  apply Nat.clog_le_of_le_pow
  have h1 : 2 * M + 3 ≤ 2 ^ Nat.clog 2 (2 * M + 3) := Nat.le_pow_clog (by norm_num) _
  have h2 : 1 ≤ 8 ^ d := Nat.one_le_pow _ _ (by norm_num)
  calc 2 * len + 3 ≤ 8 ^ d * (2 * M + 3) := by nlinarith
    _ ≤ 2 ^ (3 * d) * 2 ^ Nat.clog 2 (2 * M + 3) := by
        rw [eight_pow]
        exact Nat.mul_le_mul_left _ h1
    _ = 2 ^ (3 * d + Nat.clog 2 (2 * M + 3)) := by rw [pow_add]

/-- Logarithms of polynomially bounded quantities. -/
theorem clog_le_of_le_pow_poly {m n K : ℕ} (h : m ≤ (n + 2) ^ K) :
    Nat.clog 2 m ≤ K * Nat.clog 2 (n + 2) := by
  apply Nat.clog_le_of_le_pow
  calc m ≤ (n + 2) ^ K := h
    _ ≤ (2 ^ Nat.clog 2 (n + 2)) ^ K := Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) _
    _ = 2 ^ (K * Nat.clog 2 (n + 2)) := by rw [← pow_mul, mul_comm]

/-- **`TC¹ ⊆ CL` for one circuit.** For a layered threshold circuit with width bound `W`, a
prime `p` exceeding every fan-in, and any output index `g`, the catalytic register machine
running `P = compileTC p C` with output register `(depth, g, out)`:
* on every Boolean input `b` and every initial catalytic tape `τ`, halts after `2 |P| + 2` steps
  with the encoded output bit in its accumulator and the tape restored to exactly `τ`;
* runs a program of length `|P| ≤ 8 ^ d · (n + d · 16 · W · p²)`;
* touches only the `(d + 1) · W · (p + 2)` registers of the register box. -/
theorem bckls14_tc1_subset_cl {p : ℕ} [hp : Fact p.Prime] (C : LayeredTC) {W : ℕ}
    (hW : C.WidthLE W) (hfan : C.FaninLT p) (g : ℕ) :
    (∀ (b : ℕ → Bool) (τ : Reg → ZMod p),
      (catStep (compileTC p C) (C.depth, g, Role.out) (fun i => encB (b i)))^[
          2 * (compileTC p C).length + 2] ⟨0, 0, τ⟩ =
        ⟨2 * (compileTC p C).length + 2, encB (C.eval b g), τ⟩) ∧
    (compileTC p C).length ≤ 8 ^ C.depth * (C.inputs + C.depth * (16 * (W * p ^ 2))) ∧
    UsesOnly (compileTC p C) (regBox C.depth W (p - 1)) ∧
    (regBox C.depth W (p - 1)).card = (C.depth + 1) * (W * (p + 2)) := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  refine ⟨fun b τ => ?_, length_compileTC_le hp1 C hW hfan, compileTC_usesOnly C hW, ?_⟩
  · refine catalytic_run_output _ _ _ _ _ τ ?_
    rw [compileTC_correct C hfan b τ]
    simp [outVec]
  · rw [card_regBox]
    congr 2
    omega

/-- **Logarithmic clean memory.** If the depth is at most `K · ⌈log₂ (n + 2)⌉` and both
`2 (n + 16 · d · W · p²) + 3` and `p` are at most `(n + 2) ^ K`, the clean memory of the
catalytic simulation of `compileTC p C` is at most `5 K ⌈log₂ (n + 2)⌉` bits. -/
theorem bckls14_tc1_cleanBits_log {p : ℕ} [hp : Fact p.Prime] (C : LayeredTC) {W K : ℕ}
    (hW : C.WidthLE W) (hfan : C.FaninLT p) (hd : C.depth ≤ K * Nat.clog 2 (C.inputs + 2))
    (hM : 2 * (C.inputs + C.depth * (16 * (W * p ^ 2))) + 3 ≤ (C.inputs + 2) ^ K)
    (hpK : p ≤ (C.inputs + 2) ^ K) :
    cleanBits (compileTC p C).length p ≤ 5 * K * Nat.clog 2 (C.inputs + 2) := by
  have h1 := clog_pc_le (length_compileTC_le hp.out.one_lt.le C hW hfan)
  have h2 := clog_le_of_le_pow_poly hM
  have h3 := clog_le_of_le_pow_poly hpK
  unfold cleanBits
  nlinarith

/-! ### 4. Reachability -/

section Reach

/-- One edge of the digraph on vertices `0, …, n - 1` with adjacency `adj`. -/
def Step (n : ℕ) (adj : ℕ → ℕ → Prop) (m j : ℕ) : Prop := m < n ∧ j < n ∧ adj m j

/-- Reachability: the reflexive-transitive closure of `Step`. -/
def Reach (n : ℕ) (adj : ℕ → ℕ → Prop) (i j : ℕ) : Prop := Relation.ReflTransGen (Step n adj) i j

/-- Walks with at most `k` edges. -/
def WalkLE (n : ℕ) (adj : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop
  | 0, i, j => i = j
  | k + 1, i, j => WalkLE n adj k i j ∨ ∃ m, WalkLE n adj k i m ∧ Step n adj m j

variable {n : ℕ} {adj : ℕ → ℕ → Prop}

/-- Walks with at most `k` edges also have at most `k'` edges for `k ≤ k'`. -/
theorem WalkLE.mono {k k' i j : ℕ} (h : WalkLE n adj k i j) (hk : k ≤ k') :
    WalkLE n adj k' i j := by
  induction k' with
  | zero => obtain rfl : k = 0 := by omega
            exact h
  | succ k' ih =>
    rcases Nat.lt_or_ge k (k' + 1) with hlt | hge
    · exact Or.inl (ih (by omega))
    · obtain rfl : k = k' + 1 := by omega
      exact h

/-- Concatenation of walks. -/
theorem walkLE_add {a b i j : ℕ} :
    WalkLE n adj (a + b) i j ↔ ∃ m, WalkLE n adj a i m ∧ WalkLE n adj b m j := by
  induction b generalizing j with
  | zero => exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨m, h, hm⟩ => hm ▸ h⟩
  | succ b ih =>
    rw [← add_assoc]
    show (WalkLE n adj (a + b) i j ∨ ∃ m, WalkLE n adj (a + b) i m ∧ Step n adj m j) ↔ _
    constructor
    · rintro (h | ⟨m', hm', hs⟩)
      · obtain ⟨m, h1, h2⟩ := ih.1 h
        exact ⟨m, h1, Or.inl h2⟩
      · obtain ⟨m, h1, h2⟩ := ih.1 hm'
        exact ⟨m, h1, Or.inr ⟨m', h2, hs⟩⟩
    · rintro ⟨m, h1, h2 | ⟨m', hm', hs⟩⟩
      · exact Or.inl (ih.2 ⟨m, h1, h2⟩)
      · exact Or.inr ⟨m', ih.2 ⟨m, h1, hm'⟩, hs⟩

/-- Reachability is the existence of a walk. -/
theorem reach_iff {i j : ℕ} : Reach n adj i j ↔ ∃ k, WalkLE n adj k i j := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hs ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, Or.inr ⟨_, hk, hs⟩⟩
  · rintro ⟨k, hk⟩
    induction k generalizing j with
    | zero => exact hk ▸ Relation.ReflTransGen.refl
    | succ k ih =>
      rcases hk with h | ⟨m, hm, hs⟩
      · exact ih h
      · exact Relation.ReflTransGen.tail (ih hm) hs

/-- Walks from a vertex stay among the vertices. -/
theorem WalkLE.lt {k i j : ℕ} (hi : i < n) (h : WalkLE n adj k i j) : j < n := by
  induction k generalizing j with
  | zero => exact (show i = j from h) ▸ hi
  | succ k ih =>
    rcases h with h | ⟨m, -, hs⟩
    · exact ih h
    · exact hs.2.1

/-- The set of vertices reachable from `i` with at most `k` edges. -/
noncomputable def reachSet (n : ℕ) (adj : ℕ → ℕ → Prop) (i k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun j => WalkLE n adj k i j

/-- Membership in the reachable set. -/
theorem mem_reachSet {i k j : ℕ} (hi : i < n) : j ∈ reachSet n adj i k ↔ WalkLE n adj k i j := by
  classical
  simp only [reachSet, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.lt hi, h⟩⟩

/-- Reachable sets grow. -/
theorem reachSet_mono {i k : ℕ} (hi : i < n) : reachSet n adj i k ⊆ reachSet n adj i (k + 1) := by
  intro j hj
  rw [mem_reachSet hi] at hj ⊢
  exact Or.inl hj

/-- Once the reachable set stops growing, it is stable forever. -/
theorem reachSet_stable {i k : ℕ} (hi : i < n) (h : reachSet n adj i k = reachSet n adj i (k + 1)) :
    ∀ m, reachSet n adj i (k + m) = reachSet n adj i k := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    ext j
    rw [← add_assoc, mem_reachSet hi]
    show (WalkLE n adj (k + m) i j ∨ ∃ m', WalkLE n adj (k + m) i m' ∧ Step n adj m' j) ↔ _
    have e : ∀ l, WalkLE n adj (k + m) i l ↔ WalkLE n adj k i l := fun l => by
      rw [← mem_reachSet hi, ← mem_reachSet hi, ih]
    simp only [e]
    rw [← mem_reachSet (k := k) hi, h, mem_reachSet hi]
    exact ⟨fun h' => h'.elim id (fun hb => Or.inr hb), Or.inl⟩

/-- **Pigeonhole for reachability.** Anything reachable from `i < n` is reachable with at most
`n` edges. -/
theorem WalkLE.le_n {k i j : ℕ} (hi : i < n) (h : WalkLE n adj k i j) : WalkLE n adj n i j := by
  have claim : ∀ k, (∃ l ≤ k, reachSet n adj i l = reachSet n adj i (l + 1)) ∨
      k + 1 ≤ (reachSet n adj i k).card := by
    intro k
    induction k with
    | zero =>
      right
      have : i ∈ reachSet n adj i 0 := (mem_reachSet hi).2 rfl
      exact Finset.card_pos.2 ⟨i, this⟩
    | succ k ih =>
      by_cases hfix : reachSet n adj i k = reachSet n adj i (k + 1)
      · exact Or.inl ⟨k, by omega, hfix⟩
      · rcases ih with ⟨l, hl, hl'⟩ | hcard
        · exact Or.inl ⟨l, by omega, hl'⟩
        · right
          have hss : reachSet n adj i k ⊂ reachSet n adj i (k + 1) :=
            Finset.ssubset_iff_subset_ne.2 ⟨reachSet_mono hi, hfix⟩
          have := Finset.card_lt_card hss
          omega
  have hcardle : ∀ k, (reachSet n adj i k).card ≤ n := fun k => by
    classical
    calc (reachSet n adj i k).card ≤ (Finset.range n).card := Finset.card_le_card (by
          intro j hj
          simp only [reachSet, Finset.mem_filter] at hj
          exact hj.1)
      _ = n := Finset.card_range n
  obtain ⟨l, hl, hfix⟩ : ∃ l ≤ n, reachSet n adj i l = reachSet n adj i (l + 1) := by
    rcases claim n with h' | h'
    · exact h'
    · exact absurd (hcardle n) (by omega)
  have hstab := reachSet_stable hi hfix
  have hk : j ∈ reachSet n adj i (k + l) := (mem_reachSet hi).2 (h.mono (by omega))
  rw [show k + l = l + k by omega, hstab] at hk
  exact ((mem_reachSet hi).1 hk).mono hl

/-- The gate of the reflexive adjacency layer for the index `g = n i + j`. -/
def stM0Gate (n g : ℕ) : ThrGate :=
  if g / n = g % n then ⟨[], 0⟩ else ⟨[(g, true)], 1⟩

/-- The `AND` gate for the index `g = n (n i + m) + j`: entries `(i, m)` and `(m, j)`. -/
def stAndGate (n g : ℕ) : ThrGate :=
  ⟨[(n * (g / n / n) + g / n % n, true), (n * (g / n % n) + g % n, true)], 2⟩

/-- The `OR` gate for the index `g = n i + j` over all intermediate vertices `m`. -/
def stOrGate (n g : ℕ) : ThrGate :=
  ⟨(List.range n).map fun m => (n * (n * (g / n) + m) + g % n, true), 1⟩

/-- The reflexive adjacency layer. -/
def stM0 (n : ℕ) : List ThrGate := (List.range (n * n)).map (stM0Gate n)

/-- The `AND` layer of one squaring. -/
def stAnd (n : ℕ) : List ThrGate := (List.range (n * n * n)).map (stAndGate n)

/-- The `OR` layer of one squaring. -/
def stOr (n : ℕ) : List ThrGate := (List.range (n * n)).map (stOrGate n)

/-- The reachability circuit: the reflexive adjacency layer followed by `k` squarings. -/
def stconnTC (n k : ℕ) : LayeredTC := ⟨n * n, stM0 n :: (List.replicate k [stAnd n, stOr n]).flatten⟩

/-- Evaluation of a layer given by a gate function on `List.range w`. -/
theorem layerEval_map_range (w : ℕ) (f : ℕ → ThrGate) (v : ℕ → Bool) (g : ℕ) :
    layerEval ((List.range w).map f) v g = if g < w then (f g).eval v else false := by
  by_cases hg : g < w
  · simp [layerEval, gateAt, hg, List.getD_eq_getElem?_getD]
  · simp [layerEval, hg]

/-- One squaring step on layer values. -/
def stSq (n : ℕ) (v : ℕ → Bool) : ℕ → Bool := layerEval (stOr n) (layerEval (stAnd n) v)

/-- Evaluating `k` squarings iterates `stSq`. -/
theorem evalLayers_squarings (n k : ℕ) (v : ℕ → Bool) :
    evalLayers v (List.replicate k [stAnd n, stOr n]).flatten = (stSq n)^[k] v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, evalLayers, List.foldl_append]
    rw [← evalLayers, ih, Function.iterate_succ_apply]
    rfl

/-- Index decoding: `(n i + j) / n = i` for `j < n`. -/
theorem idx_div {n i j : ℕ} (hj : j < n) : (n * i + j) / n = i := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]

/-- Index decoding: `(n i + j) % n = j` for `j < n`. -/
theorem idx_mod {n i j : ℕ} (hj : j < n) : (n * i + j) % n = j := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

/-- Index bound: `n i + j < n · n` for `i, j < n`. -/
theorem idx_lt {n i j : ℕ} (hi : i < n) (hj : j < n) : n * i + j < n * n := by
  nlinarith

/-- `v` represents walks with at most `2 ^ k` edges on the index `n i + j`. -/
def Represents (n : ℕ) (adj : ℕ → ℕ → Prop) (k : ℕ) (v : ℕ → Bool) : Prop :=
  ∀ i j, i < n → j < n → (v (n * i + j) = true ↔ WalkLE n adj (2 ^ k) i j)

/-- The reflexive adjacency layer represents walks with at most one edge. -/
theorem represents_M0 (n : ℕ) (b : ℕ → Bool) :
    Represents n (fun i j => b (n * i + j) = true) 0
      (layerEval (stM0 n) (inputVals (n * n) b)) := by
  intro i j hi hj
  have hlt := idx_lt hi hj
  rw [stM0, layerEval_map_range, stM0Gate, idx_div hj, idx_mod hj, pow_zero]
  simp only [hlt, ite_true]
  show _ ↔ (i = j ∨ ∃ m, i = m ∧ Step n _ m j)
  by_cases hij : i = j
  · subst hij
    simp [ThrGate.eval]
  · simp [hij, ThrGate.eval, ThrGate.count, litVal, inputVals, hlt, Step, hi, hj]
    cases b (n * i + j) <;> simp

/-- One squaring doubles the represented walk length. -/
theorem represents_sq {n k : ℕ} {adj : ℕ → ℕ → Prop} {v : ℕ → Bool}
    (hv : Represents n adj k v) : Represents n adj (k + 1) (stSq n v) := by
  intro i j hi hj
  have hand : ∀ m, m < n → (layerEval (stAnd n) v (n * (n * i + m) + j) = true ↔
      WalkLE n adj (2 ^ k) i m ∧ WalkLE n adj (2 ^ k) m j) := by
    intro m hm
    have h1 : n * i + m < n * n := idx_lt hi hm
    have hlt : n * (n * i + m) + j < n * n * n := by nlinarith
    rw [stAnd, layerEval_map_range, stAndGate, idx_div hj, idx_mod hj, idx_div hm,
      idx_mod hm, ← hv i m hi hm, ← hv m j hm hj]
    simp only [hlt, ite_true]
    simp only [ThrGate.eval, ThrGate.count, List.countP_cons, List.countP_nil, litVal]
    cases v (n * i + m) <;> cases v (n * m + j) <;> simp
  rw [stSq, stOr, layerEval_map_range, stOrGate, idx_div hj, idx_mod hj,
    pow_succ, mul_two, walkLE_add]
  simp only [idx_lt hi hj, ite_true]
  show decide (1 ≤ ((List.range n).map fun m => (n * (n * i + m) + j, true)).countP
      (litVal (layerEval (stAnd n) v))) = true ↔ _
  rw [decide_eq_true_iff, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, List.countP_pos_iff]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, hlit⟩
    exact ⟨m, (hand m hm).1 (by simpa [litVal] using hlit)⟩
  · rintro ⟨m, h1, h2⟩
    exact ⟨_, ⟨m, h1.lt hi, rfl⟩, by simpa [litVal] using (hand m (h1.lt hi)).2 ⟨h1, h2⟩⟩

/-- **The reachability circuit is correct.** For `n ≤ 2 ^ k` and vertices `s, t < n`, the
output at index `n s + t` is `true` exactly when `t` is reachable from `s`. -/
theorem stconnTC_eval {n k : ℕ} (hk : n ≤ 2 ^ k) (b : ℕ → Bool) {s t : ℕ} (hs : s < n)
    (ht : t < n) :
    (stconnTC n k).eval b (n * s + t) = true ↔ Reach n (fun i j => b (n * i + j) = true) s t := by
  have hrep : Represents n (fun i j => b (n * i + j) = true) k ((stSq n)^[k]
      (layerEval (stM0 n) (inputVals (n * n) b))) := by
    have h0 := represents_M0 n b
    clear hk
    induction k with
    | zero => exact h0
    | succ k ih => rw [Function.iterate_succ_apply']; exact represents_sq ih
  have heval : (stconnTC n k).eval b = (stSq n)^[k] (layerEval (stM0 n) (inputVals (n * n) b)) := by
    simp only [LayeredTC.eval, stconnTC]
    rw [evalLayers, List.foldl_cons, ← evalLayers, evalLayers_squarings]
  rw [heval, hrep s t hs ht, reach_iff]
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨k', hk'⟩
    exact (hk'.le_n hs).mono hk

/-- The depth of the reachability circuit. -/
theorem stconnTC_depth (n k : ℕ) : (stconnTC n k).depth = 2 * k + 1 := by
  simp [stconnTC, LayeredTC.depth, List.length_flatten]
  ring

/-- Every gate of the reachability circuit has fan-in at most `max n 2`. -/
theorem stconnTC_faninLT {n k p : ℕ} (hp : n + 2 < p) : (stconnTC n k).FaninLT p := by
  intro layer hlayer g hg
  simp only [stconnTC, List.mem_cons, List.mem_flatten, List.mem_replicate] at hlayer
  rcases hlayer with rfl | ⟨l, ⟨-, rfl⟩, hl⟩
  · simp only [stM0, List.mem_map] at hg
    obtain ⟨g', -, rfl⟩ := hg
    unfold stM0Gate
    split_ifs <;> simp [ThrGate.fanin] <;> omega
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl
    · simp only [stAnd, List.mem_map] at hg
      obtain ⟨g', -, rfl⟩ := hg
      simp [stAndGate, ThrGate.fanin]
      omega
    · simp only [stOr, List.mem_map] at hg
      obtain ⟨g', -, rfl⟩ := hg
      simp [stOrGate, ThrGate.fanin]
      omega

/-- The reachability circuit has width at most `n³`. -/
theorem stconnTC_widthLE (n k : ℕ) : (stconnTC n k).WidthLE (n * n * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨by simp [stconnTC], fun layer hlayer => ?_⟩
    simp only [stconnTC, List.mem_cons, List.mem_flatten, List.mem_replicate] at hlayer
    rcases hlayer with rfl | ⟨l, ⟨-, rfl⟩, hl⟩
    · simp [stM0]
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl | rfl <;> simp [stAnd, stOr]
  have hnn : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ hn
  refine ⟨hnn, fun layer hlayer => ?_⟩
  simp only [stconnTC, List.mem_cons, List.mem_flatten, List.mem_replicate] at hlayer
  rcases hlayer with rfl | ⟨l, ⟨-, rfl⟩, hl⟩
  · refine ⟨by simpa [stM0] using hnn, fun g hg c hc => ?_⟩
    simp only [stM0, List.mem_map, List.mem_range] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    unfold stM0Gate at hc
    split_ifs at hc
    · simp at hc
    · simp only [List.mem_singleton] at hc
      subst hc
      exact lt_of_lt_of_le hg' hnn
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl
    · refine ⟨by simp [stAnd], fun g hg c hc => ?_⟩
      simp only [stAnd, List.mem_map, List.mem_range] at hg
      obtain ⟨g', hg', rfl⟩ := hg
      have h1 : g' / n < n * n := by
        rw [Nat.div_lt_iff_lt_mul hn]
        simpa [mul_comm, mul_assoc] using hg'
      have h2 : g' / n / n < n := by
        rw [Nat.div_lt_iff_lt_mul hn]
        exact h1
      have h3 : g' / n % n < n := Nat.mod_lt _ hn
      have h4 : g' % n < n := Nat.mod_lt _ hn
      simp only [stAndGate, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl
      · exact lt_of_lt_of_le (idx_lt h2 h3) hnn
      · exact lt_of_lt_of_le (idx_lt h3 h4) hnn
    · refine ⟨by simpa [stOr] using hnn, fun g hg c hc => ?_⟩
      simp only [stOr, List.mem_map, List.mem_range] at hg
      obtain ⟨g', hg', rfl⟩ := hg
      have h1 : g' / n < n := by
        rw [Nat.div_lt_iff_lt_mul hn]
        exact hg'
      have h4 : g' % n < n := Nat.mod_lt _ hn
      simp only [stOrGate, List.mem_map, List.mem_range] at hc
      obtain ⟨m, hm, rfl⟩ := hc
      have h5 : n * (g' / n) + m < n * n := idx_lt h1 hm
      calc n * (n * (g' / n) + m) + g' % n < n * (n * (g' / n) + m) + n := by omega
        _ = n * (n * (g' / n) + m + 1) := by ring
        _ ≤ n * (n * n) := Nat.mul_le_mul_left _ h5
        _ = n * n * n := by ring

open Classical in
/-- **Reachability in catalytic logspace via `TC¹`.** For every `n ≥ 1` there is a prime
`n + 2 < p ≤ 2 (n + 2)` such that, with `k = ⌈log₂ n⌉` squarings and `P = compileTC p
(stconnTC n k)`, for all vertices `s, t < n`, every adjacency matrix `b`, and every initial
catalytic tape `τ`, the catalytic register machine with output register
`(2 k + 1, n s + t, out)` halts after `2 |P| + 2` steps with accumulator `[t reachable from s]`
and tape exactly `τ`; moreover `|P| ≤ 8 ^ (2 k + 1) · (n² + (2 k + 1) · 16 · n³ · p²)` and only
the `(2 k + 2) · n³ · (p + 2)` registers of the register box are used. -/
theorem bckls14_nl_subset_tc1_subset_cl (n : ℕ) (hn : 1 ≤ n) :
    ∃ (p : ℕ) (_ : Fact p.Prime), n + 2 < p ∧ p ≤ 2 * (n + 2) ∧
        (∀ (b : ℕ → Bool) (τ : Reg → ZMod p) (s t : ℕ), s < n → t < n →
          (catStep (compileTC p (stconnTC n (Nat.clog 2 n)))
              (2 * Nat.clog 2 n + 1, n * s + t, Role.out) (fun i => encB (b i)))^[
              2 * (compileTC p (stconnTC n (Nat.clog 2 n))).length + 2] ⟨0, 0, τ⟩ =
            ⟨2 * (compileTC p (stconnTC n (Nat.clog 2 n))).length + 2,
              encB (decide (Reach n (fun i j => b (n * i + j) = true) s t)), τ⟩) ∧
        (compileTC p (stconnTC n (Nat.clog 2 n))).length ≤
          8 ^ (2 * Nat.clog 2 n + 1) *
            (n * n + (2 * Nat.clog 2 n + 1) * (16 * (n * n * n * p ^ 2))) ∧
        UsesOnly (compileTC p (stconnTC n (Nat.clog 2 n)))
          (regBox (2 * Nat.clog 2 n + 1) (n * n * n) (p - 1)) ∧
        (regBox (2 * Nat.clog 2 n + 1) (n * n * n) (p - 1)).card =
          (2 * Nat.clog 2 n + 2) * (n * n * n * (p + 2)) := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n + 2) (by omega)
  have hfact : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hfact, hlt, hle, ?_⟩
  have hk : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have hfan := stconnTC_faninLT (k := Nat.clog 2 n) hlt
  have hW := stconnTC_widthLE n (Nat.clog 2 n)
  obtain ⟨hrun, hlen, huse, hcard⟩ := bckls14_tc1_subset_cl (stconnTC n (Nat.clog 2 n)) hW hfan
    0
  have hdepth := stconnTC_depth n (Nat.clog 2 n)
  refine ⟨fun b τ s t hs ht => ?_, ?_, ?_, ?_⟩
  · obtain ⟨hrun', -, -, -⟩ := bckls14_tc1_subset_cl (stconnTC n (Nat.clog 2 n)) hW hfan
      (n * s + t)
    have h := hrun' b τ
    rw [hdepth] at h
    have hval : (stconnTC n (Nat.clog 2 n)).eval b (n * s + t) =
        decide (Reach n (fun i j => b (n * i + j) = true) s t) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact stconnTC_eval hk b hs ht
    rw [h, hval]
  · rw [hdepth] at hlen
    exact hlen
  · rw [hdepth] at huse
    exact huse
  · rw [hdepth] at hcard
    rw [hcard]

end Reach

end PNP.BCKLS14
