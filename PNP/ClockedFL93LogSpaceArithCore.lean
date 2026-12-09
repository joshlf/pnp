/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedFL93InteractiveAndATISPRepair
import PNP.FL93InteractiveAlternationTheorem

/-!
# Clocked Fortnow-Lund (1993) Log-Space Register-Machine Arithmetic Core

This module builds a verified, composable log-space arithmetic, prime-search, loop, switch,
input-tape, and prefix-header scanner library atop the track-encoded register-machine compiler
(`WProg`, `SRInstr`, `srToOfflineTM`, `canonicalizeOfflineTM`) of
`PNP.ClockedFL93InteractiveAndATISPRepair`.

Primary archival references:
- Lance Fortnow and Carsten Lund, *"Interactive proof systems and alternating time-space
  complexity"*, *Theoret. Comput. Sci.* **113**(1):55-73 (1993), `doi:10.1016/0304-3975(93)90210-k`.
- Richard E. Stearns, Juris Hartmanis, and Philip M. Lewis II, *"Hierarchies of memory limited
  computations"*, *FOCS* (1965), pp. 179-190, `doi:10.1109/FOCS.1965.11`.

## Main Components

1. **Relational `WRuns` Kernel & Raw Register Primitives (`uL`, `sL`, `WRuns`):**
   - Composable macro-step and peak-register relational specs (`WRuns.mono`, `WRuns.seq_true`,
     `WRuns.seq_false`, `WRuns.seq_bool`, `WRuns.loopDec_shortCircuit`), plus raw arithmetic
     primitives (`wSetConst`, `wPred`, `wAddToRaw`, `wCopyRaw`, `wSubFromRaw`).
2. **User-Register Arithmetic & Bounded Loops (`wConstU`..`wFirstPrimeGeU`, `wForLoopU`, `wSwitchU`):**
   - Direct `12`-scratch-register (`sL 0 .. sL 11`) implementations of addition, subtraction,
     conditionals, multiplication, Euclidean division/modulo, modular arithmetic, modular
     exponentiation, `Nat.clog 2`, Bertrand prime search (`firstPrimeGe`, `wFirstPrimeGeU`),
     `3`-deep nested bounded loops (`wForLoopU`), and static multi-way dispatch (`wSwitchU`).
3. **Self-Delimiting Input-Prefix Scanner & Tape Subroutines (`encInputPrefix`, `compileWithPrefixScan`):**
   - Self-delimiting doubled-bit input encoding `encInputPrefix x`, bit-reading/rewinding
     primitives (`wReadBitsU`, `wSkipRightU`, `wRewindLeftU`, `wReadInputBitU`), and the
     `9`-instruction `SRInstr` prefix-length header `scanPrefixHeader` compiling any `WProg`
     into a canonical `ClockedOfflineSpaceTM` initialized with `r0 = x.length`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.ClockedFL93LogSpaceArithCore

open scoped BigOperators
open PNP.HeytingRefutationLattice (Word)
open PNP.ClockedFL93InteractiveAndATISPRepair
  (ClockedOfflineSpaceTM WProg WRes wLoopAux maxRegVal regs_le_maxRegVal maxRegVal_le_iff
    SRInstr SRCfg SRStepOut srStep SRRunsTo srToOfflineTM srToOfflineTM_halts_and_space
    canonicalizeOfflineTM canonicalizeOfflineTM_spec)
open PNP.FL93InteractiveAlternationTheorem
  (clog_two_mono clog_two_mul_le clog_two_pow_le clog_two_le_self)

/-! ## Section 1: Composable `WProg` Specifications, Prefix Scanner & Log-Space Arithmetic -/

section WProgArithmetic

/-- Lift a user/interface register `u : Fin U` into `Fin (U + 12)` alongside `12` dedicated
arithmetic and loop-counter scratch registers `sL 0 .. sL 11`. -/
def uL {U : ℕ} (u : Fin U) : Fin (U + 12) :=
  Fin.castAdd 12 u

/-- Access the `i`-th dedicated scratch register (`i : Fin 12`) in `Fin (U + 12)`. -/
def sL {U : ℕ} (i : Fin 12) : Fin (U + 12) :=
  Fin.natAdd U i

@[simp] private theorem uL_ne_sL {U : ℕ} (u : Fin U) (i : Fin 12) : uL u ≠ sL i := by
  intro h; have hv := congrArg Fin.val h; simp only [uL, sL, Fin.val_castAdd, Fin.val_natAdd] at hv; omega

@[simp] private theorem sL_ne_uL {U : ℕ} (i : Fin 12) (u : Fin U) : sL i ≠ uL u :=
  (uL_ne_sL u i).symm

private theorem sL_ne_sL {U : ℕ} {i j : Fin 12} (h : i ≠ j) : (sL i : Fin (U + 12)) ≠ sL j := by
  intro heq; apply h; ext; have hv := congrArg Fin.val heq; simp only [sL, Fin.val_natAdd] at hv; omega

@[simp] private theorem sL_eq_sL_iff {U : ℕ} (i j : Fin 12) :
    (sL i : Fin (U + 12)) = sL j ↔ i = j :=
  ⟨fun h => by ext; have hv := congrArg Fin.val h; simp only [sL, Fin.val_natAdd] at hv; omega,
   fun h => by subst h; rfl⟩

private theorem sL_ne {U : ℕ} (i j : Fin 12) (h : i ≠ j := by decide) :
    (sL i : Fin (U + 12)) ≠ sL j := sL_ne_sL h

private theorem uL_injective {U : ℕ} : Function.Injective (uL : Fin U → Fin (U + 12)) := by
  intro a b h; ext; simpa [uL] using congrArg Fin.val h

/-- Composable relational specification for `p : WProg R` on input `w`, tape head `ip`, and
initial registers `regs`: certifies exact termination flag `ok'`, final head `ip'`, register
postcondition `P`, macro-step upper bound `B_steps`, and peak register value `B_peak`. -/
structure WRuns {R : ℕ} (p : WProg R) (w : List Bool) (ip : ℕ) (regs : Fin R → ℕ)
    (ok' : Bool) (ip' : ℕ) (P : (Fin R → ℕ) → Prop) (B_steps B_peak : ℕ) : Prop where
  -- Exact Boolean outcome (`true` on normal completion, `false` on `.fail`).
  ok_eq : (p.eval w ip regs).ok = ok'
  -- Final input head position when `ok' = true`.
  inPos_eq : ok' = true → (p.eval w ip regs).inPos = ip'
  -- Final register postcondition when `ok' = true`.
  regs_prop : ok' = true → P (p.eval w ip regs).regs
  -- Macro-step upper bound.
  steps_le : (p.eval w ip regs).steps ≤ B_steps
  -- Peak register value upper bound across all intermediate states.
  peak_le : (p.eval w ip regs).peak ≤ B_peak

/-- Weaken postcondition, step bound, and peak bound of a `WRuns` certificate. -/
theorem WRuns.mono {R : ℕ} {p : WProg R} {w : List Bool} {ip : ℕ} {regs : Fin R → ℕ}
    {ok' : Bool} {ip' : ℕ} {P Q : (Fin R → ℕ) → Prop} {S₁ S₂ K₁ K₂ : ℕ}
    (h : WRuns p w ip regs ok' ip' P S₁ K₁)
    (hPQ : ∀ r, P r → Q r) (hS : S₁ ≤ S₂) (hK : K₁ ≤ K₂) :
    WRuns p w ip regs ok' ip' Q S₂ K₂ :=
  ⟨h.ok_eq, h.inPos_eq, fun hok => hPQ _ (h.regs_prop hok),
    le_trans h.steps_le hS, le_trans h.peak_le hK⟩

/-- Conjoin preservation of any unwritten register `r` (`p.writes r = false`) onto `WRuns`. -/
theorem WRuns.preserves_unwritten {R : ℕ} {p : WProg R} {w : List Bool} {ip ip' : ℕ}
    {regs : Fin R → ℕ} {ok' : Bool} {P : (Fin R → ℕ) → Prop} {S K : ℕ}
    (h : WRuns p w ip regs ok' ip' P S K) {r : Fin R} (hnw : p.writes r = false) :
    WRuns p w ip regs ok' ip' (fun r' => P r' ∧ r' r = regs r) S K :=
  ⟨h.ok_eq, h.inPos_eq,
    fun hok => ⟨h.regs_prop hok, WProg.eval_preserves_unwritten w r p ip regs hnw⟩,
    h.steps_le, h.peak_le⟩

/-- Sequential composition of `WRuns` when the first program succeeds (`ok₁ = true`). -/
theorem WRuns.seq_true {R : ℕ} {p q : WProg R} {w : List Bool} {ip ip₁ ip₂ : ℕ}
    {regs : Fin R → ℕ} {ok₂ : Bool} {P₁ P₂ : (Fin R → ℕ) → Prop} {S₁ S₂ K₁ K₂ : ℕ}
    (hp : WRuns p w ip regs true ip₁ P₁ S₁ K₁)
    (hq : ∀ regs₁, P₁ regs₁ → maxRegVal regs₁ ≤ K₁ → WRuns q w ip₁ regs₁ ok₂ ip₂ P₂ S₂ K₂) :
    WRuns (p ;; q) w ip regs ok₂ ip₂ P₂ (S₁ + S₂) (max K₁ K₂) := by
  have hmax₁ : maxRegVal (p.eval w ip regs).regs ≤ K₁ :=
    le_trans ((WProg.eval_peak_bounds w p ip regs).2 hp.ok_eq) hp.peak_le
  have hq' := hq (p.eval w ip regs).regs (hp.regs_prop rfl) hmax₁
  rw [← hp.inPos_eq rfl] at hq'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [WProg.eval]; simp [hp.ok_eq, hq'.ok_eq]
  · intro hok; dsimp only [WProg.eval]; simp [hp.ok_eq, hq'.inPos_eq hok]
  · intro hok; dsimp only [WProg.eval]; simpa [hp.ok_eq] using hq'.regs_prop hok
  · dsimp only [WProg.eval]; simp only [hp.ok_eq, ↓reduceIte]; exact Nat.add_le_add hp.steps_le hq'.steps_le
  · dsimp only [WProg.eval]; simp only [hp.ok_eq, ↓reduceIte]; exact max_le_max hp.peak_le hq'.peak_le

/-- Sequential composition of `WRuns` with shared peak cap `K`. -/
theorem WRuns.seq_true_k {R : ℕ} {p q : WProg R} {w : List Bool} {ip ip₁ ip₂ : ℕ}
    {regs : Fin R → ℕ} {ok₂ : Bool} {P₁ P₂ : (Fin R → ℕ) → Prop} {S₁ S₂ K : ℕ}
    (hp : WRuns p w ip regs true ip₁ P₁ S₁ K)
    (hq : ∀ regs₁, P₁ regs₁ → maxRegVal regs₁ ≤ K → WRuns q w ip₁ regs₁ ok₂ ip₂ P₂ S₂ K) :
    WRuns (p ;; q) w ip regs ok₂ ip₂ P₂ (S₁ + S₂) K :=
  (WRuns.seq_true hp hq).mono (fun _ h => h) le_rfl (le_of_eq (max_self _))

/-- Sequential composition of `WRuns` with shared peak cap `K` and final step weakening `S₁ + S₂ ≤ S_tot`. -/
theorem WRuns.seq_step {R : ℕ} {p q : WProg R} {w : List Bool} {ip ip₁ ip₂ : ℕ}
    {regs : Fin R → ℕ} {ok₂ : Bool} {P₁ P₂ : (Fin R → ℕ) → Prop} {S₁ S₂ S_tot K : ℕ}
    (hp : WRuns p w ip regs true ip₁ P₁ S₁ K)
    (hq : ∀ regs₁, P₁ regs₁ → maxRegVal regs₁ ≤ K → WRuns q w ip₁ regs₁ ok₂ ip₂ P₂ S₂ K)
    (hS : S₁ + S₂ ≤ S_tot) :
    WRuns (p ;; q) w ip regs ok₂ ip₂ P₂ S_tot K :=
  (WRuns.seq_true hp hq).mono (fun _ h => h) hS (le_of_eq (max_self _))

private theorem nat_le_sub {a b c : ℕ} (h : a + c ≤ b) : a ≤ b - c := by omega

/-- Sequential composition of `WRuns` with shared peak cap `K`, subtracting `S₁` from the step budget. -/
theorem WRuns.seq_sub {R : ℕ} {p q : WProg R} {w : List Bool} {ip ip₁ ip₂ : ℕ}
    {regs : Fin R → ℕ} {ok₂ : Bool} {P₁ P₂ : (Fin R → ℕ) → Prop} {S₁ S_tot K : ℕ}
    (hp : WRuns p w ip regs true ip₁ P₁ S₁ K)
    (hS : S₁ ≤ S_tot)
    (hq : ∀ regs₁, P₁ regs₁ → maxRegVal regs₁ ≤ K →
      WRuns q w ip₁ regs₁ ok₂ ip₂ P₂ (S_tot - S₁) K) :
    WRuns (p ;; q) w ip regs ok₂ ip₂ P₂ S_tot K :=
  (WRuns.seq_true hp hq).mono (fun _ h => h) (by omega) (le_of_eq (max_self _))

/-- Charge an explicit clean step budget `C` against `S_tot`, eliminating intermediate register
variables from the remaining budget `S_tot - C`. -/
theorem WRuns.seq_cut {R : ℕ} {p q : WProg R} {w : List Bool} {ip ip₁ ip₂ : ℕ}
    {regs : Fin R → ℕ} {ok₂ : Bool} {P₁ P₂ : (Fin R → ℕ) → Prop} {S₁ S_tot K : ℕ}
    (hp : WRuns p w ip regs true ip₁ P₁ S₁ K)
    (C : ℕ) (h1 : S₁ ≤ C) (hS : C ≤ S_tot)
    (hq : ∀ regs₁, P₁ regs₁ → maxRegVal regs₁ ≤ K →
      WRuns q w ip₁ regs₁ ok₂ ip₂ P₂ (S_tot - C) K) :
    WRuns (p ;; q) w ip regs ok₂ ip₂ P₂ S_tot K :=
  (WRuns.seq_true hp hq).mono (fun _ h => h) (by omega) (le_of_eq (max_self _))

/-- Sequential composition of `WRuns` when the first program fails (`ok₁ = false`). -/
theorem WRuns.seq_false {R : ℕ} {p q : WProg R} {w : List Bool} {ip ip₁ ip₂ : ℕ}
    {regs : Fin R → ℕ} {P₁ P₂ : (Fin R → ℕ) → Prop} {S₁ S₂ K₁ K₂ : ℕ}
    (hp : WRuns p w ip regs false ip₁ P₁ S₁ K₁) :
    WRuns (p ;; q) w ip regs false ip₂ P₂ (S₁ + S₂) (max K₁ K₂) := by
  refine ⟨?_, (fun h => by cases h), (fun h => by cases h), ?_, ?_⟩
  · dsimp only [WProg.eval]; simp [hp.ok_eq]
  · dsimp only [WProg.eval]; simp only [hp.ok_eq, Bool.false_eq_true, ↓reduceIte]
    exact le_trans hp.steps_le (Nat.le_add_right _ _)
  · dsimp only [WProg.eval]; simp only [hp.ok_eq, Bool.false_eq_true, ↓reduceIte]
    exact le_trans hp.peak_le (le_max_left _ _)

/-- Sequential composition of `WRuns` for general Boolean outcome `ok₁ : Bool`. -/
theorem WRuns.seq_bool {R : ℕ} {p q : WProg R} {w : List Bool} {ip ip₁ ip₂ : ℕ}
    {regs : Fin R → ℕ} {ok₁ : Bool} {ok₂ : Bool} {P₁ P₂ : (Fin R → ℕ) → Prop} {S₁ S₂ K : ℕ}
    (hp : WRuns p w ip regs ok₁ ip₁ P₁ S₁ K)
    (hq : ok₁ = true → ∀ regs₁, P₁ regs₁ → maxRegVal regs₁ ≤ K →
      WRuns q w ip₁ regs₁ ok₂ ip₂ P₂ S₂ K) :
    WRuns (p ;; q) w ip regs (ok₁ && ok₂) ip₂ P₂ (S₁ + S₂) K := by
  cases ok₁ with
  | false => exact (WRuns.seq_false hp).mono (fun _ h => h) le_rfl (le_of_eq (max_self _))
  | true => exact (WRuns.seq_true hp (hq rfl)).mono (fun _ h => h) le_rfl (le_of_eq (max_self _))

/-- Helper bound `maxRegVal (Function.update regs r v) ≤ max (maxRegVal regs) v`. -/
theorem maxRegVal_update_le {R : ℕ} (regs : Fin R → ℕ) (r : Fin R) (v : ℕ) :
    maxRegVal (Function.update regs r v) ≤ max (maxRegVal regs) v := by
  rw [maxRegVal_le_iff]; intro r'
  by_cases h : r' = r
  · subst h; simp
  · simp [Function.update, h, le_trans (regs_le_maxRegVal regs r') (le_max_left _ _)]

/-- Updating a register to `v ≤ K` preserves `maxRegVal ≤ K`. -/
theorem maxRegVal_update_le_of_le {R : ℕ} {regs : Fin R → ℕ} {K : ℕ}
    (hK : maxRegVal regs ≤ K) (r : Fin R) {v : ℕ} (hv : v ≤ K) :
    maxRegVal (Function.update regs r v) ≤ K :=
  le_trans (maxRegVal_update_le regs r v) (max_le hK hv)

/-- Composable `WRuns` rule for `.setZero r` under peak cap `K ≥ maxRegVal regs`. -/
theorem wSetZero_runs_le {R : ℕ} (r : Fin R) (w : List Bool) (ip : ℕ) (regs : Fin R → ℕ)
    {K : ℕ} (hK : maxRegVal regs ≤ K) :
    WRuns (.setZero r) w ip regs true ip (fun r' => r' = Function.update regs r 0) 1 K :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, le_rfl,
    by dsimp only [WProg.eval]; exact max_le hK (maxRegVal_update_le_of_le hK r (Nat.zero_le K))⟩

/-- Composable `WRuns` rule for `.inc r` under peak cap `K ≥ max (maxRegVal regs) (regs r + 1)`. -/
theorem wInc_runs_le {R : ℕ} (r : Fin R) (w : List Bool) (ip : ℕ) (regs : Fin R → ℕ)
    {K : ℕ} (hK : maxRegVal regs ≤ K) (h1 : regs r + 1 ≤ K) :
    WRuns (.inc r) w ip regs true ip (fun r' => r' = Function.update regs r (regs r + 1)) 1 K :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, le_rfl,
    by dsimp only [WProg.eval]; exact max_le hK (maxRegVal_update_le_of_le hK r h1)⟩

/-- Composable `WRuns` rule for `.ifDec r pZ pP` under peak cap `K`. -/
theorem wIfDec_runs_le {R : ℕ} (r : Fin R) (pZ pP : WProg R) (w : List Bool) (ip : ℕ)
    (regs : Fin R → ℕ) {ok' : Bool} {ip' : ℕ} {P : (Fin R → ℕ) → Prop} {S_Z S_P K : ℕ}
    (hK : maxRegVal regs ≤ K)
    (hZ : regs r = 0 → WRuns pZ w ip regs ok' ip' P S_Z K)
    (hP : regs r ≠ 0 → WRuns pP w ip (Function.update regs r (regs r - 1)) ok' ip' P S_P K) :
    WRuns (.ifDec r pZ pP) w ip regs ok' ip' P (max S_Z S_P + 2) K := by
  by_cases hz : regs r = 0
  · have h := hZ hz
    exact ⟨by dsimp [WProg.eval]; simp [hz, h.ok_eq],
      fun hok => by dsimp [WProg.eval]; simp [hz, h.inPos_eq hok],
      fun hok => by dsimp [WProg.eval]; simpa [hz] using h.regs_prop hok,
      by
        dsimp [WProg.eval]; simp only [hz, ↓reduceIte]
        exact Nat.add_le_add_right (le_trans h.steps_le (le_max_left _ _)) 2,
      by dsimp [WProg.eval]; simp only [hz, ↓reduceIte]; exact max_le hK h.peak_le⟩
  · have h := hP hz
    exact ⟨by dsimp [WProg.eval]; simp [hz, h.ok_eq],
      fun hok => by dsimp [WProg.eval]; simp [hz, h.inPos_eq hok],
      fun hok => by dsimp [WProg.eval]; simpa [hz] using h.regs_prop hok,
      by
        dsimp [WProg.eval]; simp only [hz, ↓reduceIte]
        exact Nat.add_le_add_right (le_trans h.steps_le (le_max_right _ _)) 2,
      by dsimp [WProg.eval]; simp only [hz, ↓reduceIte]; exact max_le hK h.peak_le⟩

/-- Upward-indexed short-circuit loop induction rule for `WProg.loopDec rCnt body`: handles both
accepting (`all = true`) and rejecting (`all = false`, short-circuiting on `.fail`) executions. -/
theorem WRuns.loopDec_shortCircuit {R : ℕ} {rCnt : Fin R} {body : WProg R}
    (hnw : body.writes rCnt = false) {w : List Bool} {ip : ℕ} {regs : Fin R → ℕ}
    (okStep : ℕ → Bool) (ipStep : ℕ → ℕ) (Inv : ℕ → (Fin R → ℕ) → Prop) {S_body K : ℕ}
    (hip0 : ipStep 0 = ip) (hinit : Inv 0 regs) (hK0 : maxRegVal regs ≤ K)
    (hstep : ∀ (i : ℕ) (curRegs : Fin R → ℕ),
      i < regs rCnt → (∀ j < i, okStep j = true) → curRegs rCnt = regs rCnt - i →
      maxRegVal curRegs ≤ K → Inv i curRegs →
      WRuns body w (ipStep i) (Function.update curRegs rCnt (regs rCnt - 1 - i))
        (okStep i) (ipStep (i + 1)) (Inv (i + 1)) S_body K) :
    let N := regs rCnt
    let allOk := (List.range N).all okStep
    WRuns (.loopDec rCnt body) w ip regs allOk (ipStep N)
      (fun r' => Inv N r' ∧ r' rCnt = 0) (N * (S_body + 2) + 1) K := by
  intro N allOk
  have haux : ∀ (k : ℕ) (hk : k ≤ N) (curRegs : Fin R → ℕ) (st pk : ℕ),
      (∀ j < N - k, okStep j = true) → curRegs rCnt = k → maxRegVal curRegs ≤ K → pk ≤ K →
      Inv (N - k) curRegs →
      let res := wLoopAux (body.eval w) rCnt k (ipStep (N - k)) curRegs st pk
      let remOk := (List.range' (N - k) k).all okStep
      res.ok = remOk ∧
      (remOk = true → res.inPos = ipStep N ∧ Inv N res.regs ∧ res.regs rCnt = 0) ∧
      res.steps ≤ st + (k * (S_body + 2) + 1) ∧ res.peak ≤ K := by
    intro k; induction k with
    | zero =>
      intro _ curRegs st pk _ hr0 hcurK hpkK hinv
      have hiN : N - 0 = N := Nat.sub_zero N
      dsimp only [wLoopAux, List.range']
      exact ⟨rfl, fun _ => ⟨by rw [hiN], by rwa [hiN] at hinv, hr0⟩, by omega, max_le hpkK hcurK⟩
    | succ k ih =>
      intro hk curRegs st pk hprev hrk hcurK hpkK hinv
      set i := N - (k + 1)
      have hB := hstep i curRegs (by omega) hprev (by omega) hcurK hinv
      rw [show N - 1 - i = k by omega] at hB
      have hupdK : maxRegVal (Function.update curRegs rCnt k) ≤ K :=
        maxRegVal_update_le_of_le hcurK rCnt
          (le_trans (by omega : k ≤ curRegs rCnt) (le_trans (regs_le_maxRegVal curRegs rCnt) hcurK))
      have hpk1K : max (max pk (max (maxRegVal curRegs)
          (maxRegVal (Function.update curRegs rCnt k))))
          (body.eval w (ipStep i) (Function.update curRegs rCnt k)).peak ≤ K :=
        max_le (max_le hpkK (max_le hcurK hupdK)) hB.peak_le
      dsimp only [wLoopAux, List.range']
      rw [show curRegs rCnt - 1 = k by omega]
      cases hoki : okStep i with
      | false =>
        have hBok : (body.eval w (ipStep i) (Function.update curRegs rCnt k)).ok = false := by
          rw [hB.ok_eq, hoki]
        simp only [hBok, Bool.false_eq_true, ↓reduceIte, List.all_cons, hoki, Bool.false_and]
        have hBS := hB.steps_le
        have hmul : (k + 1) * (S_body + 2) = k * (S_body + 2) + S_body + 2 := by ring
        exact ⟨by simp, (fun h => by cases h), by omega, hpk1K⟩
      | true =>
        have hBok : (body.eval w (ipStep i) (Function.update curRegs rCnt k)).ok = true := by
          rw [hB.ok_eq, hoki]
        simp only [hBok, ↓reduceIte, List.all_cons, hoki, Bool.true_and]
        have hip_next : (body.eval w (ipStep i) (Function.update curRegs rCnt k)).inPos =
            ipStep (N - k) := by rw [hB.inPos_eq (by rw [hoki])]; congr 1; omega
        have hinv_next : Inv (N - k)
            (body.eval w (ipStep i) (Function.update curRegs rCnt k)).regs := by
          have := hB.regs_prop (by rw [hoki]); rwa [show i + 1 = N - k by omega] at this
        have hrCnt_after :
            (body.eval w (ipStep i) (Function.update curRegs rCnt k)).regs rCnt = k := by
          rw [WProg.eval_preserves_unwritten w rCnt body _ _ hnw]; simp
        have hresK := le_trans ((WProg.eval_peak_bounds w body _ _).2 hBok) hB.peak_le
        have hprev' : ∀ j < N - k, okStep j = true := fun j hj =>
          if hji : j < i then hprev j hji
          else by
            have hji' : j = i := by omega
            rw [hji']; exact hoki
        rw [hip_next, show i + 1 = N - k by omega]
        obtain ⟨hok', hpost', hst', hpk'⟩ :=
          ih (by omega) _ _ _ hprev' hrCnt_after hresK hpk1K hinv_next
        have hBS := hB.steps_le
        have hmul : (k + 1) * (S_body + 2) = k * (S_body + 2) + S_body + 2 := by ring
        exact ⟨hok', hpost', by omega, hpk'⟩
  have hrng : List.range' 0 N = List.range N := List.range_eq_range'.symm
  have h0 := haux N le_rfl regs 0 (maxRegVal regs) (fun _ h => by simp at h)
    rfl hK0 hK0 (by simpa using hinit)
  dsimp only at h0; rw [Nat.sub_self, hip0, hrng] at h0
  exact ⟨h0.1, fun hok => (h0.2.1 hok).1, fun hok => ⟨(h0.2.1 hok).2.1, (h0.2.1 hok).2.2⟩,
    by simpa [WProg.eval] using h0.2.2.1, by simpa [WProg.eval] using h0.2.2.2⟩

/-- Load a fixed natural-number constant `c` into register `dst`. -/
def wSetConst {R : ℕ} (dst : Fin R) : ℕ → WProg R
  | 0 => .setZero dst
  | c + 1 => wSetConst dst c ;; .inc dst

/-- `wSetConst` never writes any register `r ≠ dst`. -/
theorem wSetConst_writes_ne {R : ℕ} (dst r : Fin R) (hne : r ≠ dst) :
    ∀ c : ℕ, (wSetConst dst c).writes r = false
  | 0 => by simp [wSetConst, WProg.writes, hne.symm]
  | c + 1 => by simp [wSetConst, WProg.writes, wSetConst_writes_ne dst r hne c, hne.symm]

/-- `wSetConst` is always well-formed. -/
theorem wSetConst_wf {R : ℕ} (dst : Fin R) : ∀ c : ℕ, (wSetConst dst c).WF = true
  | 0 => rfl
  | c + 1 => by simp [wSetConst, WProg.WF, wSetConst_wf dst c]

/-- Exact specification of `wSetConst dst c`. -/
theorem wSetConst_runs {R : ℕ} (dst : Fin R) (c : ℕ) (w : List Bool) (ip : ℕ)
    (regs : Fin R → ℕ) :
    WRuns (wSetConst dst c) w ip regs true ip
      (fun regs' => regs' = Function.update regs dst c) (c + 1) (max (maxRegVal regs) c) := by
  induction c with
  | zero =>
    exact wSetZero_runs_le dst w ip regs (le_max_left _ _)
  | succ c ih =>
    have ih' := ih.mono (fun _ h => h) le_rfl (max_le_max le_rfl (Nat.le_succ c))
    exact WRuns.seq_step ih' (fun r1 hr1 h1K => by
      subst hr1
      exact (wInc_runs_le dst w ip _ h1K (by
        show Function.update regs dst c dst + 1 ≤ max (maxRegVal regs) (c + 1)
        simp only [Function.update_self]; exact le_max_right _ _)).mono
        (fun _ h => by simpa using h) le_rfl le_rfl) (by omega)

/-- Saturating predecessor `dst := dst - 1` (`0 ↦ 0`, `k + 1 ↦ k`). -/
def wPred {R : ℕ} (dst : Fin R) : WProg R := .ifDec dst .skip .skip

/-- `wPred dst` is always well-formed. -/
@[simp] theorem wPred_wf {R : ℕ} (dst : Fin R) : (wPred dst).WF = true := rfl

/-- `wPred dst` does not write any `r ≠ dst`. -/
@[simp] theorem wPred_writes_ne {R : ℕ} {dst r : Fin R} (hne : r ≠ dst) :
    (wPred dst).writes r = false := by simp [wPred, WProg.writes, hne.symm]

/-- Exact specification of `wPred dst`. -/
theorem wPred_runs {R : ℕ} (dst : Fin R) (w : List Bool) (ip : ℕ) (regs : Fin R → ℕ) :
    WRuns (wPred dst) w ip regs true ip
      (fun regs' => regs' = Function.update regs dst (regs dst - 1)) 2 (maxRegVal regs) := by
  refine wIfDec_runs_le dst .skip .skip w ip regs le_rfl
    (fun hz => ⟨rfl, fun _ => rfl,
      fun _ => by ext x; by_cases h : x = dst <;> simp [WProg.eval, Function.update, h, hz],
      le_rfl, le_rfl⟩)
    (fun _ => ⟨rfl, fun _ => rfl, fun _ => rfl, le_rfl,
      maxRegVal_update_le_of_le le_rfl dst (le_trans (Nat.sub_le _ _) (regs_le_maxRegVal regs dst))⟩)

/-- Raw non-aliasing additive transfer `dst := dst + src` using disjoint `tmp` (`tmp := 0`),
preserving `src`. -/
def wAddToRaw {R : ℕ} (dst src tmp : Fin R) : WProg R :=
  .setZero tmp ;; .loopDec src (.inc dst ;; .inc tmp) ;; .loopDec tmp (.inc src)

/-- Well-formedness of `wAddToRaw` for pairwise distinct `(dst, src, tmp)`. -/
@[simp] theorem wAddToRaw_wf {R : ℕ} {dst src tmp : Fin R}
    (hds : dst ≠ src) (_hdt : dst ≠ tmp) (hst : src ≠ tmp) :
    (wAddToRaw dst src tmp).WF = true := by
  simp [wAddToRaw, WProg.WF, WProg.writes, hds, hst, hst.symm]

/-- `wAddToRaw dst src tmp` does not write any register outside `{dst, src, tmp}`. -/
@[simp] theorem wAddToRaw_writes_ne {R : ℕ} {dst src tmp r : Fin R}
    (hrd : r ≠ dst) (hrs : r ≠ src) (hrt : r ≠ tmp) :
    (wAddToRaw dst src tmp).writes r = false := by
  simp [wAddToRaw, WProg.writes, hrd.symm, hrs.symm, hrt.symm]

/-- Exact specification of `wAddToRaw dst src tmp` for pairwise distinct `(dst, src, tmp)`. -/
theorem wAddToRaw_runs {R : ℕ} {dst src tmp : Fin R}
    (hds : dst ≠ src) (hdt : dst ≠ tmp) (hst : src ≠ tmp)
    (w : List Bool) (ip : ℕ) (regs : Fin R → ℕ) :
    WRuns (wAddToRaw dst src tmp) w ip regs true ip
      (fun regs' => regs' = Function.update (Function.update regs dst (regs dst + regs src)) tmp 0)
      (7 * regs src + 4) (max (maxRegVal regs) (regs dst + regs src)) := by
  let K := max (maxRegVal regs) (regs dst + regs src)
  have hK0 : maxRegVal regs ≤ K := le_max_left _ _
  have hs0 := wSetZero_runs_le tmp w ip regs hK0
  exact WRuns.seq_step hs0 (fun r1 hr1 hK1 => by
    subst hr1
    have hnw1 : ((.inc dst ;; .inc tmp : WProg R).writes src) = false := by
      simp [WProg.writes, hds, hst.symm]
    let Inv1 (i : ℕ) (cur : Fin R → ℕ) : Prop :=
      cur = Function.update (Function.update (Function.update regs dst (regs dst + i))
        src (regs src - i)) tmp i
    have hL1 := WRuns.loopDec_shortCircuit (rCnt := src) (body := .inc dst ;; .inc tmp) hnw1
      (fun _ => true) (fun _ => ip) Inv1 (S_body := 2) (K := K) rfl
      (by
        dsimp only [Inv1]; funext x
        by_cases h1 : x = tmp
        · subst h1; simp [Function.update]
        · by_cases h2 : x = src
          · subst h2; simp [Function.update, h1]
          · by_cases h3 : x = dst
            · subst h3; simp [Function.update, h1, h2]
            · simp [Function.update, h1, h2, h3])
      hK1
      (fun i cur hilt _ _ hcurK hcurEq => by
        simp only [Function.update_of_ne hst] at hilt
        subst hcurEq
        set c0 := Function.update (Function.update (Function.update (Function.update regs dst
          (regs dst + i)) src (regs src - i)) tmp i) src (Function.update regs tmp 0 src - 1 - i)
        have hc0K : maxRegVal c0 ≤ K := maxRegVal_update_le_of_le hcurK src
          (le_trans (by simp [Function.update, hst]; omega : _ ≤ regs src)
            (le_trans (regs_le_maxRegVal regs src) hK0))
        have hc0_dst : c0 dst = regs dst + i := by
          simp [c0, Function.update, hds, hdt]
        have hc0_tmp : c0 tmp = i := by
          simp [c0, Function.update, hst.symm]
        have p1 := wInc_runs_le dst w ip c0 hc0K
          (by rw [hc0_dst]; exact le_trans (by omega) (le_max_right _ _))
        exact WRuns.seq_step p1 (fun c1 hc1 hc1K => by
          subst hc1
          have hc1_tmp : Function.update c0 dst (c0 dst + 1) tmp = i := by
            simp [Function.update, hdt.symm, hc0_tmp]
          exact (wInc_runs_le tmp w ip _ hc1K
            (by rw [hc1_tmp]
                exact le_trans (by omega : i + 1 ≤ regs src)
                  (le_trans (regs_le_maxRegVal regs src) hK0))).mono
            (fun c2 hc2 => by
              rw [hc2]; dsimp only [Inv1]; funext x
              by_cases h1 : x = tmp
              · subst h1; simp [Function.update, hdt.symm, hc0_tmp]
              · by_cases h2 : x = dst
                · subst h2; simp [Function.update, h1, hds, hc0_dst]; omega
                · by_cases h3 : x = src
                  · subst h3; simp [c0, Function.update, h1, h2, hst]; omega
                  · simp [c0, Function.update, h1, h2, h3])
            le_rfl le_rfl) (by omega))
    simp only [Function.update_of_ne hst,
      show (List.range (regs src)).all (fun _ => true) = true by simp] at hL1
    exact WRuns.seq_true_k hL1 fun r2 ⟨hr2, _⟩ hK2 => by
      subst hr2; simp only [Nat.sub_self] at hK2 ⊢
      have hnw2 : ((.inc src : WProg R).writes tmp) = false := by simp [WProg.writes, hst]
      let Inv2 (i : ℕ) (cur : Fin R → ℕ) : Prop :=
        cur = Function.update (Function.update (Function.update regs dst (regs dst + regs src))
          src i) tmp (regs src - i)
      have hL2 := WRuns.loopDec_shortCircuit (rCnt := tmp) (body := .inc src) hnw2
        (fun _ => true) (fun _ => ip) Inv2 (S_body := 1) (K := K) rfl (by simp [Inv2]) hK2
        (fun i cur hilt _ _ hcurK hcurEq => by
          simp only [Function.update_self] at hilt ⊢
          subst hcurEq
          set c0 := Function.update (Function.update (Function.update (Function.update regs dst
            (regs dst + regs src)) src i) tmp (regs src - i)) tmp (regs src - 1 - i)
          have hc0K : maxRegVal c0 ≤ K := maxRegVal_update_le_of_le hcurK tmp
            (le_trans (by omega : _ ≤ regs src) (le_trans (regs_le_maxRegVal regs src) hK0))
          have hc0_src : c0 src = i := by simp [c0, Function.update, hst]
          exact (wInc_runs_le src w ip c0 hc0K
            (by rw [hc0_src]
                exact le_trans (by omega : i + 1 ≤ regs src)
                  (le_trans (regs_le_maxRegVal regs src) hK0))).mono
            (fun c1 hc1 => by
              rw [hc1]; dsimp only [Inv2]; funext x
              by_cases h1 : x = src
              · subst h1; simp [Function.update, hc0_src, hst]
              · by_cases h2 : x = tmp
                · subst h2; simp [c0, Function.update, h1]; omega
                · by_cases h3 : x = dst
                  · subst h3; simp [c0, Function.update, h1, h2]
                  · simp [c0, Function.update, h1, h2, h3])
            le_rfl le_rfl)
      simp only [Function.update_self,
        show (List.range (regs src)).all (fun _ => true) = true by simp] at hL2
      refine hL2.mono (fun r3 ⟨hr3, _⟩ => ?_) le_rfl le_rfl
      rw [hr3, Nat.sub_self]; funext x
      by_cases h1 : x = tmp
      · subst h1; simp [Function.update]
      · by_cases h2 : x = src
        · subst h2; simp [Function.update, h1, hds.symm]
        · by_cases h3 : x = dst
          · subst h3; simp [Function.update, h1, h2]
          · simp [Function.update, h1, h2, h3]) (by omega)

/-- Raw non-aliasing copy `dst := src` using disjoint `tmp` (`tmp := 0`), preserving `src`. -/
def wCopyRaw {R : ℕ} (dst src tmp : Fin R) : WProg R :=
  .setZero dst ;; wAddToRaw dst src tmp

/-- Well-formedness of `wCopyRaw` for pairwise distinct `(dst, src, tmp)`. -/
@[simp] theorem wCopyRaw_wf {R : ℕ} {dst src tmp : Fin R}
    (hds : dst ≠ src) (hdt : dst ≠ tmp) (hst : src ≠ tmp) :
    (wCopyRaw dst src tmp).WF = true := by
  simp [wCopyRaw, WProg.WF, wAddToRaw_wf hds hdt hst]

/-- `wCopyRaw dst src tmp` does not write any register outside `{dst, src, tmp}`. -/
@[simp] theorem wCopyRaw_writes_ne {R : ℕ} {dst src tmp r : Fin R}
    (hrd : r ≠ dst) (hrs : r ≠ src) (hrt : r ≠ tmp) :
    (wCopyRaw dst src tmp).writes r = false := by
  simp [wCopyRaw, WProg.writes, hrd.symm, wAddToRaw_writes_ne hrd hrs hrt]

/-- Exact specification of `wCopyRaw dst src tmp` under any peak cap `K ≥ maxRegVal regs`. -/
theorem wCopyRaw_runs_le {R : ℕ} {dst src tmp : Fin R}
    (hds : dst ≠ src) (hdt : dst ≠ tmp) (hst : src ≠ tmp)
    (w : List Bool) (ip : ℕ) (regs : Fin R → ℕ) {K : ℕ} (hK : maxRegVal regs ≤ K) :
    WRuns (wCopyRaw dst src tmp) w ip regs true ip
      (fun regs' => regs' = Function.update (Function.update regs dst (regs src)) tmp 0)
      (7 * regs src + 5) K := by
  have s1 := wSetZero_runs_le dst w ip regs hK
  refine WRuns.seq_sub s1 (by omega) fun r1 hr1 h1K => ?_
  subst hr1
  exact (wAddToRaw_runs hds hdt hst w ip _).mono
    (fun r2 hr2 => by rw [hr2]; simp [hds.symm])
    (by simp [hds.symm])
    (max_le h1K (by simp [hds.symm]; exact le_trans (regs_le_maxRegVal regs src) hK))

/-- Raw non-aliasing saturating subtraction `dst := dst - src` using disjoint `tmp` (`tmp := 0`),
preserving `src`. -/
def wSubFromRaw {R : ℕ} (dst src tmp : Fin R) : WProg R :=
  .setZero tmp ;; .loopDec src (wPred dst ;; .inc tmp) ;; .loopDec tmp (.inc src)

/-- Well-formedness of `wSubFromRaw` for pairwise distinct `(dst, src, tmp)`. -/
@[simp] theorem wSubFromRaw_wf {R : ℕ} {dst src tmp : Fin R}
    (hds : dst ≠ src) (_hdt : dst ≠ tmp) (hst : src ≠ tmp) :
    (wSubFromRaw dst src tmp).WF = true := by
  simp [wSubFromRaw, WProg.WF, WProg.writes, wPred_writes_ne hds.symm, hst, hst.symm]

/-- `wSubFromRaw dst src tmp` does not write any register outside `{dst, src, tmp}`. -/
@[simp] theorem wSubFromRaw_writes_ne {R : ℕ} {dst src tmp r : Fin R}
    (hrd : r ≠ dst) (hrs : r ≠ src) (hrt : r ≠ tmp) :
    (wSubFromRaw dst src tmp).writes r = false := by
  simp [wSubFromRaw, WProg.writes, wPred_writes_ne hrd, hrs.symm, hrt.symm]

/-- Exact specification of `wSubFromRaw dst src tmp` for pairwise distinct `(dst, src, tmp)`. -/
theorem wSubFromRaw_runs {R : ℕ} {dst src tmp : Fin R}
    (hds : dst ≠ src) (hdt : dst ≠ tmp) (hst : src ≠ tmp)
    (w : List Bool) (ip : ℕ) (regs : Fin R → ℕ) :
    WRuns (wSubFromRaw dst src tmp) w ip regs true ip
      (fun regs' => regs' = Function.update (Function.update regs dst (regs dst - regs src)) tmp 0)
      (8 * regs src + 4) (maxRegVal regs) := by
  let K := maxRegVal regs
  have hs0 := wSetZero_runs_le tmp w ip regs le_rfl
  exact WRuns.seq_step hs0 (fun r1 hr1 hK1 => by
    subst hr1
    have hnw1 : ((wPred dst ;; .inc tmp : WProg R).writes src) = false := by
      simp [WProg.writes, wPred_writes_ne hds.symm, hst.symm]
    let Inv1 (i : ℕ) (cur : Fin R → ℕ) : Prop :=
      cur = Function.update (Function.update (Function.update regs dst (regs dst - i))
        src (regs src - i)) tmp i
    have hL1 := WRuns.loopDec_shortCircuit (rCnt := src) (body := wPred dst ;; .inc tmp) hnw1
      (fun _ => true) (fun _ => ip) Inv1 (S_body := 3) (K := K) rfl
      (by
        dsimp only [Inv1]; funext x
        by_cases h1 : x = tmp
        · subst h1; simp [Function.update]
        · by_cases h2 : x = src
          · subst h2; simp [Function.update, h1]
          · by_cases h3 : x = dst
            · subst h3; simp [Function.update, h1, h2]
            · simp [Function.update, h1, h2, h3])
      hK1
      (fun i cur hilt _ _ hcurK hcurEq => by
        simp only [Function.update_of_ne hst] at hilt
        subst hcurEq
        set c0 := Function.update (Function.update (Function.update (Function.update regs dst
          (regs dst - i)) src (regs src - i)) tmp i) src (Function.update regs tmp 0 src - 1 - i)
        have hc0K : maxRegVal c0 ≤ K := maxRegVal_update_le_of_le hcurK src
          (le_trans (by simp [Function.update, hst]; omega : _ ≤ regs src)
            (regs_le_maxRegVal regs src))
        have hc0_dst : c0 dst = regs dst - i := by
          simp [c0, Function.update, hds, hdt]
        have hc0_tmp : c0 tmp = i := by
          simp [c0, Function.update, hst.symm]
        have p1 := (wPred_runs dst w ip c0).mono (fun _ h => h) le_rfl hc0K
        exact WRuns.seq_step p1 (fun c1 hc1 hc1K => by
          subst hc1
          have hc1_tmp : Function.update c0 dst (c0 dst - 1) tmp = i := by
            simp [Function.update, hdt.symm, hc0_tmp]
          exact (wInc_runs_le tmp w ip _ hc1K
            (by rw [hc1_tmp]
                exact le_trans (by omega : i + 1 ≤ regs src) (regs_le_maxRegVal regs src))).mono
            (fun c2 hc2 => by
              rw [hc2]; dsimp only [Inv1]; funext x
              by_cases h1 : x = tmp
              · subst h1; simp [Function.update, hdt.symm, hc0_tmp]
              · by_cases h2 : x = dst
                · subst h2; simp [Function.update, h1, hds, hc0_dst]; omega
                · by_cases h3 : x = src
                  · subst h3; simp [c0, Function.update, h1, h2, hst]; omega
                  · simp [c0, Function.update, h1, h2, h3])
            le_rfl le_rfl) (by omega))
    simp only [Function.update_of_ne hst,
      show (List.range (regs src)).all (fun _ => true) = true by simp] at hL1
    exact WRuns.seq_true_k hL1 fun r2 ⟨hr2, _⟩ hK2 => by
      subst hr2; simp only [Nat.sub_self] at hK2 ⊢
      have hnw2 : ((.inc src : WProg R).writes tmp) = false := by simp [WProg.writes, hst]
      let Inv2 (i : ℕ) (cur : Fin R → ℕ) : Prop :=
        cur = Function.update (Function.update (Function.update regs dst (regs dst - regs src))
          src i) tmp (regs src - i)
      have hL2 := WRuns.loopDec_shortCircuit (rCnt := tmp) (body := .inc src) hnw2
        (fun _ => true) (fun _ => ip) Inv2 (S_body := 1) (K := K) rfl (by simp [Inv2]) hK2
        (fun i cur hilt _ _ hcurK hcurEq => by
          simp only [Function.update_self] at hilt ⊢
          subst hcurEq
          set c0 := Function.update (Function.update (Function.update (Function.update regs dst
            (regs dst - regs src)) src i) tmp (regs src - i)) tmp (regs src - 1 - i)
          have hc0K : maxRegVal c0 ≤ K := maxRegVal_update_le_of_le hcurK tmp
            (le_trans (by omega : _ ≤ regs src) (regs_le_maxRegVal regs src))
          have hc0_src : c0 src = i := by simp [c0, Function.update, hst]
          exact (wInc_runs_le src w ip c0 hc0K
            (by rw [hc0_src]
                exact le_trans (by omega : i + 1 ≤ regs src) (regs_le_maxRegVal regs src))).mono
            (fun c1 hc1 => by
              rw [hc1]; dsimp only [Inv2]; funext x
              by_cases h1 : x = src
              · subst h1; simp [Function.update, hc0_src, hst]
              · by_cases h2 : x = tmp
                · subst h2; simp [c0, Function.update, h1]; omega
                · by_cases h3 : x = dst
                  · subst h3; simp [c0, Function.update, h1, h2]
                  · simp [c0, Function.update, h1, h2, h3])
            le_rfl le_rfl)
      simp only [Function.update_self,
        show (List.range (regs src)).all (fun _ => true) = true by simp] at hL2
      refine hL2.mono (fun r3 ⟨hr3, _⟩ => ?_) le_rfl le_rfl
      rw [hr3, Nat.sub_self]; funext x
      by_cases h1 : x = tmp
      · subst h1; simp [Function.update]
      · by_cases h2 : x = src
        · subst h2; simp [Function.update, h1, hds.symm]
        · by_cases h3 : x = dst
          · subst h3; simp [Function.update, h1, h2]
          · simp [Function.update, h1, h2, h3]) (by omega)

/-- Syntactic guarantee that `p : WProg (U + 12)` never modifies any scratch register `sL i` with
`k ≤ i.val` (keeping `sL 9, sL 10, sL 11` free for 3-deep nested `wForLoopU` loops). -/
def NoHighScratch {U : ℕ} (k : ℕ) (p : WProg (U + 12)) : Prop :=
  ∀ i : Fin 12, k ≤ i.val → p.writes (sL i) = false

/-- Monotonicity of `NoHighScratch` in the scratch threshold `k`. -/
theorem NoHighScratch.mono {U k₁ k₂ : ℕ} {p : WProg (U + 12)}
    (h : NoHighScratch k₁ p) (hle : k₁ ≤ k₂) : NoHighScratch k₂ p :=
  fun i hi => h i (le_trans hle hi)

/-- Sequential composition preserves `NoHighScratch k`. -/
theorem NoHighScratch.seq {U k : ℕ} {p q : WProg (U + 12)}
    (hp : NoHighScratch k p) (hq : NoHighScratch k q) : NoHighScratch k (p ;; q) := by
  intro i hi; simp [WProg.writes, hp i hi, hq i hi]

/-- Postcondition asserting that user register `dst` is updated to `val` and every `u ≠ dst`
retains `regs (uL u)`. -/
def UserUpd {U : ℕ} (regs : Fin (U + 12) → ℕ) (dst : Fin U) (val : ℕ)
    (regs' : Fin (U + 12) → ℕ) : Prop :=
  ∀ u : Fin U, regs' (uL u) = if u = dst then val else regs (uL u)

/-- Postcondition asserting that all user registers `uL u` retain `regs (uL u)`. -/
def UserPreserved {U : ℕ} (regs regs' : Fin (U + 12) → ℕ) : Prop :=
  ∀ u : Fin U, regs' (uL u) = regs (uL u)

/-- Load constant `c` into user register `dst` (`NoHighScratch 0`). -/
def wConstU {U : ℕ} (dst : Fin U) (c : ℕ) : WProg (U + 12) := wSetConst (uL dst) c

/-- `wConstU` is always well-formed. -/
theorem wConstU_wf {U : ℕ} (dst : Fin U) (c : ℕ) : (wConstU dst c).WF = true :=
  wSetConst_wf (uL dst) c

/-- `wConstU` satisfies `NoHighScratch 0`. -/
theorem wConstU_nhs {U : ℕ} (dst : Fin U) (c : ℕ) : NoHighScratch 0 (wConstU dst c) :=
  fun i _ => wSetConst_writes_ne (uL dst) (sL i) (sL_ne_uL i dst) c

/-- Exact specification of `wConstU dst c`. -/
theorem wConstU_runs {U : ℕ} (dst : Fin U) (c : ℕ) (w : List Bool) (ip : ℕ)
    (regs : Fin (U + 12) → ℕ) :
    WRuns (wConstU dst c) w ip regs true ip (UserUpd regs dst c)
      (c + 1) (max (maxRegVal regs) c) := by
  refine (wSetConst_runs (uL dst) c w ip regs).mono (fun regs' h u => ?_) le_rfl le_rfl
  subst h; by_cases hu : u = dst
  · subst hu; simp
  · simp [Function.update, uL_injective.ne hu, hu]

/-- Aliasing-safe user copy `dst := a` (`NoHighScratch 2`). -/
def wCopyU {U : ℕ} (dst a : Fin U) : WProg (U + 12) :=
  wCopyRaw (sL 0) (uL a) (sL 1) ;; wCopyRaw (uL dst) (sL 0) (sL 1)

/-- `wCopyU` is always well-formed. -/
theorem wCopyU_wf {U : ℕ} (dst a : Fin U) : (wCopyU dst a).WF = true := by
  simp [wCopyU, WProg.WF,
    wCopyRaw_wf (sL_ne_uL 0 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1),
    wCopyRaw_wf (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide))]

/-- `wCopyU` satisfies `NoHighScratch 2`. -/
theorem wCopyU_nhs {U : ℕ} (dst a : Fin U) : NoHighScratch 2 (wCopyU dst a) := by
  intro i hi
  have h0 : sL i ≠ (sL 0 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h1 : sL i ≠ (sL 1 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  simp [wCopyU, WProg.writes, wCopyRaw_writes_ne h0 (sL_ne_uL i a) h1,
    wCopyRaw_writes_ne (sL_ne_uL i dst) h0 h1]

/-- Exact specification of `wCopyU dst a`. -/
theorem wCopyU_runs {U : ℕ} (dst a : Fin U) (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ) :
    WRuns (wCopyU dst a) w ip regs true ip (UserUpd regs dst (regs (uL a)))
      (14 * regs (uL a) + 10) (maxRegVal regs) := by
  have s1 := wCopyRaw_runs_le (sL_ne_uL 0 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1) w ip regs le_rfl
  refine WRuns.seq_sub s1 (by omega) fun r1 hr1 h1K => ?_
  have hr1_0 : r1 (sL 0) = regs (uL a) := by rw [hr1]; simp [sL_ne_sL (by decide : (0 : Fin 12) ≠ 1)]
  exact (wCopyRaw_runs_le (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide)) w ip r1 h1K).mono
    (fun r2 hr2 u => by
      rw [hr2, hr1_0, hr1]; by_cases hu : u = dst
      · subst hu; simp
      · simp [Function.update, uL_injective.ne hu, hu])
    (by rw [hr1_0]; omega) le_rfl

/-- Aliasing-safe user addition `dst := a + b` (`NoHighScratch 2`). -/
def wAddU {U : ℕ} (dst a b : Fin U) : WProg (U + 12) :=
  wCopyRaw (sL 0) (uL a) (sL 1) ;; wAddToRaw (sL 0) (uL b) (sL 1) ;; wCopyRaw (uL dst) (sL 0) (sL 1)

/-- `wAddU` is always well-formed. -/
theorem wAddU_wf {U : ℕ} (dst a b : Fin U) : (wAddU dst a b).WF = true := by
  simp [wAddU, WProg.WF,
    wCopyRaw_wf (sL_ne_uL 0 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1),
    wAddToRaw_wf (sL_ne_uL 0 b) (sL_ne_sL (by decide)) (uL_ne_sL b 1),
    wCopyRaw_wf (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide))]

/-- `wAddU` satisfies `NoHighScratch 2`. -/
theorem wAddU_nhs {U : ℕ} (dst a b : Fin U) : NoHighScratch 2 (wAddU dst a b) := by
  intro i hi
  have h0 : sL i ≠ (sL 0 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h1 : sL i ≠ (sL 1 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  simp [wAddU, WProg.writes, wCopyRaw_writes_ne h0 (sL_ne_uL i a) h1,
    wAddToRaw_writes_ne h0 (sL_ne_uL i b) h1, wCopyRaw_writes_ne (sL_ne_uL i dst) h0 h1]

/-- Exact specification of `wAddU dst a b`. -/
theorem wAddU_runs {U : ℕ} (dst a b : Fin U) (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ) :
    WRuns (wAddU dst a b) w ip regs true ip (UserUpd regs dst (regs (uL a) + regs (uL b)))
      (14 * (regs (uL a) + regs (uL b)) + 14)
      (max (maxRegVal regs) (regs (uL a) + regs (uL b))) := by
  let K := max (maxRegVal regs) (regs (uL a) + regs (uL b))
  have s1 := wCopyRaw_runs_le (sL_ne_uL 0 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1) w ip regs (K := K) (le_max_left _ _)
  refine WRuns.seq_sub s1 (by omega) fun r1 hr1 h1K => ?_
  have hr1_0 : r1 (sL 0) = regs (uL a) := by rw [hr1]; simp [sL_ne_sL (by decide : (0 : Fin 12) ≠ 1)]
  have hr1_b : r1 (uL b) = regs (uL b) := by rw [hr1]; simp
  have s2 := (wAddToRaw_runs (sL_ne_uL 0 b) (sL_ne_sL (by decide)) (uL_ne_sL b 1) w ip r1).mono
    (fun _ h => h) (by rw [hr1_b]) (max_le h1K (by rw [hr1_0, hr1_b]; exact le_max_right _ _))
  refine WRuns.seq_sub s2 (by omega) fun r2 hr2 h2K => ?_
  have hr2_0 : r2 (sL 0) = regs (uL a) + regs (uL b) := by
    rw [hr2]; simp [hr1_0, hr1_b, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1)]
  exact (wCopyRaw_runs_le (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide)) w ip r2 h2K).mono
    (fun r3 hr3 u => by
      rw [hr3, hr2_0, hr2, hr1]; by_cases hu : u = dst
      · subst hu; simp
      · simp [Function.update, uL_injective.ne hu, hu])
    (by rw [hr2_0]; omega) le_rfl

/-- Aliasing-safe user subtraction `dst := a - b` (`NoHighScratch 2`). -/
def wSubU {U : ℕ} (dst a b : Fin U) : WProg (U + 12) :=
  wCopyRaw (sL 0) (uL a) (sL 1) ;; wSubFromRaw (sL 0) (uL b) (sL 1) ;; wCopyRaw (uL dst) (sL 0) (sL 1)

/-- `wSubU` is always well-formed. -/
theorem wSubU_wf {U : ℕ} (dst a b : Fin U) : (wSubU dst a b).WF = true := by
  simp [wSubU, WProg.WF,
    wCopyRaw_wf (sL_ne_uL 0 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1),
    wSubFromRaw_wf (sL_ne_uL 0 b) (sL_ne_sL (by decide)) (uL_ne_sL b 1),
    wCopyRaw_wf (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide))]

/-- `wSubU` satisfies `NoHighScratch 2`. -/
theorem wSubU_nhs {U : ℕ} (dst a b : Fin U) : NoHighScratch 2 (wSubU dst a b) := by
  intro i hi
  have h0 : sL i ≠ (sL 0 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h1 : sL i ≠ (sL 1 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  simp [wSubU, WProg.writes, wCopyRaw_writes_ne h0 (sL_ne_uL i a) h1,
    wSubFromRaw_writes_ne h0 (sL_ne_uL i b) h1, wCopyRaw_writes_ne (sL_ne_uL i dst) h0 h1]

/-- Exact specification of `wSubU dst a b`. -/
theorem wSubU_runs {U : ℕ} (dst a b : Fin U) (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ) :
    WRuns (wSubU dst a b) w ip regs true ip (UserUpd regs dst (regs (uL a) - regs (uL b)))
      (14 * regs (uL a) + 8 * regs (uL b) + 14) (maxRegVal regs) := by
  have s1 := wCopyRaw_runs_le (sL_ne_uL 0 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1) w ip regs le_rfl
  refine WRuns.seq_sub s1 (by omega) fun r1 hr1 h1K => ?_
  have hr1_0 : r1 (sL 0) = regs (uL a) := by rw [hr1]; simp [sL_ne_sL (by decide : (0 : Fin 12) ≠ 1)]
  have hr1_b : r1 (uL b) = regs (uL b) := by rw [hr1]; simp
  have s2 := (wSubFromRaw_runs (sL_ne_uL 0 b) (sL_ne_sL (by decide)) (uL_ne_sL b 1) w ip r1).mono
    (fun _ h => h) (by rw [hr1_b]) h1K
  refine WRuns.seq_sub s2 (by omega) fun r2 hr2 h2K => ?_
  have hr2_0 : r2 (sL 0) = regs (uL a) - regs (uL b) := by
    rw [hr2]; simp [hr1_0, hr1_b, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1)]
  exact (wCopyRaw_runs_le (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide)) w ip r2 h2K).mono
    (fun r3 hr3 u => by
      rw [hr3, hr2_0, hr2, hr1]; by_cases hu : u = dst
      · subst hu; simp
      · simp [Function.update, uL_injective.ne hu, hu])
    (by rw [hr2_0]; omega) le_rfl

/-- Non-destructive conditional branch on `regs (uL a) = 0` (`NoHighScratch (max 3 k)`). -/
def wIfZeroU {U : ℕ} (a : Fin U) (pZ pP : WProg (U + 12)) : WProg (U + 12) :=
  wCopyRaw (sL 2) (uL a) (sL 1) ;; .ifDec (sL 2) pZ pP

/-- Well-formedness of `wIfZeroU`. -/
theorem wIfZeroU_wf {U : ℕ} (a : Fin U) {pZ pP : WProg (U + 12)}
    (hZ : pZ.WF = true) (hP : pP.WF = true) : (wIfZeroU a pZ pP).WF = true := by
  simp [wIfZeroU, WProg.WF, wCopyRaw_wf (sL_ne_uL 2 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1), hZ, hP]

/-- `wIfZeroU` preserves `NoHighScratch k` for every `k ≥ 3`. -/
theorem wIfZeroU_nhs {U k : ℕ} (hk : 3 ≤ k) (a : Fin U) {pZ pP : WProg (U + 12)}
    (hZ : NoHighScratch k pZ) (hP : NoHighScratch k pP) : NoHighScratch k (wIfZeroU a pZ pP) := by
  intro i hi
  have h1 : sL i ≠ (sL 1 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h2 : sL i ≠ (sL 2 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  simp [wIfZeroU, WProg.writes, h2.symm, wCopyRaw_writes_ne h2 (sL_ne_uL i a) h1, hZ i hi, hP i hi]

/-- Exact specification of `wIfZeroU a pZ pP`. -/
theorem wIfZeroU_runs {U : ℕ} (a : Fin U) (pZ pP : WProg (U + 12))
    (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ)
    {ok' : Bool} {ip' : ℕ} {P : (Fin (U + 12) → ℕ) → Prop} {S_br K : ℕ}
    (hK : maxRegVal regs ≤ K)
    (hZ : regs (uL a) = 0 → ∀ r1, UserPreserved regs r1 → maxRegVal r1 ≤ K →
      WRuns pZ w ip r1 ok' ip' P S_br K)
    (hP : regs (uL a) ≠ 0 → ∀ r1, UserPreserved regs r1 → maxRegVal r1 ≤ K →
      WRuns pP w ip r1 ok' ip' P S_br K) :
    WRuns (wIfZeroU a pZ pP) w ip regs ok' ip' P (7 * regs (uL a) + S_br + 7) K := by
  have s1 := wCopyRaw_runs_le (sL_ne_uL 2 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1) w ip regs hK
  refine WRuns.seq_sub s1 (by omega) fun r1 hr1 h1K => ?_
  have hr1u : UserPreserved regs r1 := fun u => by rw [hr1]; simp
  have hr1_2 : r1 (sL 2) = regs (uL a) := by rw [hr1]; simp [sL_ne_sL (by decide : (2 : Fin 12) ≠ 1)]
  refine (wIfDec_runs_le (sL 2) pZ pP w ip r1 h1K
    (fun hz => hZ (hr1_2 ▸ hz) r1 hr1u h1K)
    (fun hnz => hP (hr1_2 ▸ hnz) _ (fun u => by simp [hr1u u])
      (maxRegVal_update_le_of_le h1K _ (le_trans (Nat.sub_le _ _)
        (le_trans (regs_le_maxRegVal r1 _) h1K))))).mono (fun _ h => h) (by omega) le_rfl

/-- Non-destructive strict comparison branch `if a < b then pLt else pGe` (`NoHighScratch (max 4 k)`). -/
def wIfLtU {U : ℕ} (a b : Fin U) (pLt pGe : WProg (U + 12)) : WProg (U + 12) :=
  wCopyRaw (sL 3) (uL b) (sL 1) ;; wSubFromRaw (sL 3) (uL a) (sL 1) ;; .ifDec (sL 3) pGe pLt

/-- Well-formedness of `wIfLtU`. -/
theorem wIfLtU_wf {U : ℕ} (a b : Fin U) {pLt pGe : WProg (U + 12)}
    (hLt : pLt.WF = true) (hGe : pGe.WF = true) : (wIfLtU a b pLt pGe).WF = true := by
  simp [wIfLtU, WProg.WF,
    wCopyRaw_wf (sL_ne_uL 3 b) (sL_ne_sL (by decide)) (uL_ne_sL b 1),
    wSubFromRaw_wf (sL_ne_uL 3 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1), hGe, hLt]

/-- `wIfLtU` preserves `NoHighScratch k` for every `k ≥ 4`. -/
theorem wIfLtU_nhs {U k : ℕ} (hk : 4 ≤ k) (a b : Fin U) {pLt pGe : WProg (U + 12)}
    (hLt : NoHighScratch k pLt) (hGe : NoHighScratch k pGe) : NoHighScratch k (wIfLtU a b pLt pGe) := by
  intro i hi
  have h1 : sL i ≠ (sL 1 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h3 : sL i ≠ (sL 3 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  simp [wIfLtU, WProg.writes, h3.symm, wCopyRaw_writes_ne h3 (sL_ne_uL i b) h1,
    wSubFromRaw_writes_ne h3 (sL_ne_uL i a) h1, hGe i hi, hLt i hi]

/-- Exact specification of `wIfLtU a b pLt pGe`. -/
theorem wIfLtU_runs {U : ℕ} (a b : Fin U) (pLt pGe : WProg (U + 12))
    (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ)
    {ok' : Bool} {ip' : ℕ} {P : (Fin (U + 12) → ℕ) → Prop} {S_br K : ℕ}
    (hK : maxRegVal regs ≤ K)
    (hLt : regs (uL a) < regs (uL b) → ∀ r1, UserPreserved regs r1 → maxRegVal r1 ≤ K →
      WRuns pLt w ip r1 ok' ip' P S_br K)
    (hGe : regs (uL b) ≤ regs (uL a) → ∀ r1, UserPreserved regs r1 → maxRegVal r1 ≤ K →
      WRuns pGe w ip r1 ok' ip' P S_br K) :
    WRuns (wIfLtU a b pLt pGe) w ip regs ok' ip' P
      (8 * (regs (uL a) + regs (uL b)) + S_br + 11) K := by
  have s1 := wCopyRaw_runs_le (sL_ne_uL 3 b) (sL_ne_sL (by decide)) (uL_ne_sL b 1) w ip regs hK
  refine WRuns.seq_sub s1 (by omega) fun r1 hr1 h1K => ?_
  have hr1u : UserPreserved regs r1 := fun u => by rw [hr1]; simp
  have hr1_3 : r1 (sL 3) = regs (uL b) := by rw [hr1]; simp [sL_ne_sL (by decide : (3 : Fin 12) ≠ 1)]
  have s2 := (wSubFromRaw_runs (sL_ne_uL 3 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1) w ip r1).mono
    (fun _ h => h) (by rw [hr1u a]) h1K
  refine WRuns.seq_sub s2 (by omega) fun r2 hr2 h2K => ?_
  have hr2u : UserPreserved regs r2 := fun u => by rw [hr2]; simp [hr1u u]
  have hr2_3 : r2 (sL 3) = regs (uL b) - regs (uL a) := by
    rw [hr2]; simp [hr1_3, hr1u a, sL_ne_sL (by decide : (3 : Fin 12) ≠ 1)]
  refine (wIfDec_runs_le (sL 3) pGe pLt w ip r2 h2K
    (fun hz => hGe (by omega) r2 hr2u h2K)
    (fun hnz => hLt (by omega) _ (fun u => by simp [hr2u u])
      (maxRegVal_update_le_of_le h2K _ (le_trans (Nat.sub_le _ _)
        (le_trans (regs_le_maxRegVal r2 _) h2K))))).mono (fun _ h => h) (by omega) le_rfl

/-- Non-destructive equality branch `if a = b then pEq else pNe` (`NoHighScratch (max 4 k)`). -/
def wIfEqU {U : ℕ} (a b : Fin U) (pEq pNe : WProg (U + 12)) : WProg (U + 12) :=
  wIfLtU a b pNe (wIfLtU b a pNe pEq)

/-- Well-formedness of `wIfEqU`. -/
theorem wIfEqU_wf {U : ℕ} (a b : Fin U) {pEq pNe : WProg (U + 12)}
    (hEq : pEq.WF = true) (hNe : pNe.WF = true) : (wIfEqU a b pEq pNe).WF = true :=
  wIfLtU_wf a b hNe (wIfLtU_wf b a hNe hEq)

/-- `wIfEqU` preserves `NoHighScratch k` for every `k ≥ 4`. -/
theorem wIfEqU_nhs {U k : ℕ} (hk : 4 ≤ k) (a b : Fin U) {pEq pNe : WProg (U + 12)}
    (hEq : NoHighScratch k pEq) (hNe : NoHighScratch k pNe) : NoHighScratch k (wIfEqU a b pEq pNe) :=
  wIfLtU_nhs hk a b hNe (wIfLtU_nhs hk b a hNe hEq)

/-- Exact specification of `wIfEqU a b pEq pNe`. -/
theorem wIfEqU_runs {U : ℕ} (a b : Fin U) (pEq pNe : WProg (U + 12))
    (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ)
    {ok' : Bool} {ip' : ℕ} {P : (Fin (U + 12) → ℕ) → Prop} {S_br K : ℕ}
    (hK : maxRegVal regs ≤ K)
    (hEq : regs (uL a) = regs (uL b) → ∀ r1, UserPreserved regs r1 → maxRegVal r1 ≤ K →
      WRuns pEq w ip r1 ok' ip' P S_br K)
    (hNe : regs (uL a) ≠ regs (uL b) → ∀ r1, UserPreserved regs r1 → maxRegVal r1 ≤ K →
      WRuns pNe w ip r1 ok' ip' P S_br K) :
    WRuns (wIfEqU a b pEq pNe) w ip regs ok' ip' P
      (16 * (regs (uL a) + regs (uL b)) + S_br + 22) K := by
  refine (wIfLtU_runs a b pNe (wIfLtU b a pNe pEq) w ip regs (S_br := 8 * (regs (uL a) + regs (uL b)) + S_br + 11) hK
    (fun hlt r1 hr1 h1K => (hNe (Nat.ne_of_lt hlt) r1 hr1 h1K).mono (fun _ h => h) (by omega) le_rfl)
    (fun hge r1 hr1 h1K => ?_)).mono (fun _ h => h) (by omega) le_rfl
  rw [← hr1 a, ← hr1 b] at hge
  refine (wIfLtU_runs b a pNe pEq w ip r1 h1K
    (fun hlt2 r2 hr2 h2K => hNe (by rw [← hr1 a, ← hr1 b]; omega) r2 (fun u => (hr2 u).trans (hr1 u)) h2K)
    (fun hge2 r2 hr2 h2K => hEq (by rw [← hr1 a, ← hr1 b]; omega) r2 (fun u => (hr2 u).trans (hr1 u)) h2K)).mono
    (fun _ h => h) (by rw [hr1 a, hr1 b]; omega) le_rfl

/-- Scratch-level multiplication `sL 0 := sL 0 * sL 2` using `sL 0 .. sL 3` (`NoHighScratch 4`,
preserving all `uL u` and `sL i` for `4 ≤ i`). -/
private def wMulS {U : ℕ} : WProg (U + 12) :=
  .setZero (sL 3) ;; .loopDec (sL 0) (wAddToRaw (sL 3) (sL 2) (sL 1)) ;; wAddToRaw (sL 0) (sL 3) (sL 1)

private theorem wMulS_wf {U : ℕ} : (wMulS : WProg (U + 12)).WF = true := by
  simp [wMulS, WProg.WF, WProg.writes]

@[simp] private theorem wMulS_writes_ge4 {U : ℕ} {r : Fin (U + 12)}
    (h0 : r ≠ sL 0) (h1 : r ≠ sL 1) (h2 : r ≠ sL 2) (h3 : r ≠ sL 3) :
    (wMulS : WProg (U + 12)).writes r = false := by
  simp [wMulS, WProg.writes, h0.symm, h3.symm,
    wAddToRaw_writes_ne h3 h2 h1, wAddToRaw_writes_ne h0 h3 h1]

private theorem wMulS_runs {U : ℕ} (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ)
    {K : ℕ} (hK : maxRegVal regs ≤ K) (hprod : regs (sL 0) * regs (sL 2) ≤ K) :
    let a := regs (sL 0)
    let b := regs (sL 2)
    WRuns (wMulS : WProg (U + 12)) w ip regs true ip
      (fun r' => r' (sL 0) = a * b ∧ UserPreserved regs r' ∧
        ∀ i : Fin 12, 4 ≤ i.val → r' (sL i) = regs (sL i))
      (14 * (a + 1) * (b + 1)) K := by
  intro a b
  have s1 := wSetZero_runs_le (sL 3) w ip regs hK
  refine WRuns.seq_cut s1 1 le_rfl (by nlinarith) fun r1 hr1 h1K => ?_
  have hr1_0 : r1 (sL 0) = a := by rw [hr1]; simp [a, sL_ne_sL (by decide : (0 : Fin 12) ≠ 3)]
  have hnw : (wAddToRaw (sL 3 : Fin (U + 12)) (sL 2) (sL 1)).writes (sL 0) = false := by simp
  let Inv (i : ℕ) (cur : Fin (U + 12) → ℕ) : Prop :=
    cur (sL 2) = b ∧ cur (sL 3) = i * b ∧ UserPreserved regs cur ∧
    ∀ j : Fin 12, 4 ≤ j.val → cur (sL j) = regs (sL j)
  have hL := WRuns.loopDec_shortCircuit (rCnt := sL 0) (body := wAddToRaw (sL 3) (sL 2) (sL 1)) hnw
    (fun _ => true) (fun _ => ip) Inv (S_body := 7 * b + 4) (K := K) rfl
    ⟨by rw [hr1]; simp [b, sL_ne_sL (by decide : (2 : Fin 12) ≠ 3)],
     by rw [hr1]; simp, fun u => by rw [hr1]; simp,
     fun j hj => by rw [hr1]; simp [sL_ne_sL (by intro h; subst h; omega : j ≠ 3)]⟩ h1K
    (fun i cur hilt _ _ hcurK ⟨hc2, hc3, hcu, hch⟩ => by
      rw [hr1_0] at hilt ⊢
      set c0 := Function.update cur (sL 0) (a - 1 - i)
      have hc0K : maxRegVal c0 ≤ K := maxRegVal_update_le_of_le hcurK (sL 0)
        (le_trans (by omega : a - 1 - i ≤ a) (le_trans (regs_le_maxRegVal regs (sL 0)) hK))
      have hc0_2 : c0 (sL 2) = b := by simp [c0, hc2, sL_ne_sL (by decide : (2 : Fin 12) ≠ 0)]
      have hc0_3 : c0 (sL 3) = i * b := by simp [c0, hc3, sL_ne_sL (by decide : (3 : Fin 12) ≠ 0)]
      have hsum_le : i * b + b ≤ K := le_trans (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right b hilt) hprod
      exact (wAddToRaw_runs (sL_ne 3 2) (sL_ne 3 1) (sL_ne 2 1)
        w ip c0).mono (fun c1 hc1 => by
          rw [hc1]; refine ⟨by simp [hc0_2, sL_ne_sL (by decide : (2 : Fin 12) ≠ 1),
              sL_ne_sL (by decide : (2 : Fin 12) ≠ 3)],
            by simp [hc0_3, hc0_2, sL_ne_sL (by decide : (3 : Fin 12) ≠ 1), Nat.succ_mul],
            fun u => by simp [c0, hcu u], fun j hj => by
              simp [c0, hch j hj, sL_ne_sL (by intro h; subst h; omega : j ≠ 1),
                sL_ne_sL (by intro h; subst h; omega : j ≠ 3),
                sL_ne_sL (by intro h; subst h; omega : j ≠ 0)]⟩)
        (by rw [hc0_2]) (max_le hc0K (by rw [hc0_3, hc0_2]; exact hsum_le)))
  dsimp only at hL
  rw [hr1_0, show (List.range a).all (fun _ => true) = true by simp] at hL
  refine WRuns.seq_cut hL (a * (7 * b + 6) + 1) le_rfl (by apply nat_le_sub; nlinarith)
    fun r2 ⟨⟨_, hr2_3, hr2u, hr2h⟩, hr2_0⟩ h2K => ?_
  exact (wAddToRaw_runs (sL_ne 0 3) (sL_ne 0 1) (sL_ne 3 1)
    w ip r2).mono (fun r3 hr3 => by
      rw [hr3]; refine ⟨by simp [hr2_0, hr2_3, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1)],
        fun u => by simp [hr2u u], fun j hj => by
          simp [hr2h j hj, sL_ne_sL (by intro h; subst h; omega : j ≠ 1),
            sL_ne_sL (by intro h; subst h; omega : j ≠ 0)]⟩)
    (by rw [hr2_3]; (repeat apply nat_le_sub); nlinarith) (max_le h2K (by rw [hr2_0, hr2_3, Nat.zero_add]; exact hprod))

/-- Aliasing-safe user multiplication `dst := a * b` (`NoHighScratch 4`). -/
def wMulU {U : ℕ} (dst a b : Fin U) : WProg (U + 12) :=
  wCopyRaw (sL 0) (uL a) (sL 1) ;; wCopyRaw (sL 2) (uL b) (sL 1) ;;
  wMulS ;; wCopyRaw (uL dst) (sL 0) (sL 1)

/-- `wMulU` is always well-formed. -/
theorem wMulU_wf {U : ℕ} (dst a b : Fin U) : (wMulU dst a b).WF = true := by
  simp [wMulU, WProg.WF, wMulS_wf,
    wCopyRaw_wf (sL_ne_uL 0 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1),
    wCopyRaw_wf (sL_ne_uL 2 b) (sL_ne_sL (by decide)) (uL_ne_sL b 1),
    wCopyRaw_wf (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide))]

/-- `wMulU` satisfies `NoHighScratch 4`. -/
theorem wMulU_nhs {U : ℕ} (dst a b : Fin U) : NoHighScratch 4 (wMulU dst a b) := by
  intro i hi
  have h0 : sL i ≠ (sL 0 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h1 : sL i ≠ (sL 1 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h2 : sL i ≠ (sL 2 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h3 : sL i ≠ (sL 3 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  simp [wMulU, WProg.writes, wCopyRaw_writes_ne h0 (sL_ne_uL i a) h1,
    wCopyRaw_writes_ne h2 (sL_ne_uL i b) h1, wMulS_writes_ge4 h0 h1 h2 h3,
    wCopyRaw_writes_ne (sL_ne_uL i dst) h0 h1]

/-- Exact specification of `wMulU dst a b`. -/
theorem wMulU_runs {U : ℕ} (dst a b : Fin U) (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ) :
    let va := regs (uL a); let vb := regs (uL b)
    WRuns (wMulU dst a b) w ip regs true ip (UserUpd regs dst (va * vb))
      (22 * (va + 1) * (vb + 1) + 16) (max (maxRegVal regs) (va * vb)) := by
  intro va vb; let K := max (maxRegVal regs) (va * vb)
  let Q := (va + 1) * (vb + 1)
  have hQ : va * vb + va + vb + 1 = Q := by dsimp [Q]; ring
  have hTotQ : 22 * Q + 16 = 22 * (va + 1) * (vb + 1) + 16 := by dsimp [Q]; ring
  rw [← hTotQ]
  have s1 := wCopyRaw_runs_le (sL_ne_uL 0 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1) w ip regs (K := K) (le_max_left _ _)
  refine WRuns.seq_cut s1 (7 * va + 5) le_rfl (by omega) fun r1 hr1 h1K => ?_
  have s2 := wCopyRaw_runs_le (sL_ne_uL 2 b) (sL_ne_sL (by decide)) (uL_ne_sL b 1) w ip r1 h1K
  refine WRuns.seq_cut s2 (7 * vb + 5) (by rw [hr1]; simp [vb]) (by omega) fun r2 hr2 h2K => ?_
  have hr2_0 : r2 (sL 0) = va := by
    rw [hr2, hr1]; simp [va, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1), sL_ne_sL (by decide : (0 : Fin 12) ≠ 2)]
  have hr2_2 : r2 (sL 2) = vb := by rw [hr2, hr1]; simp [vb, sL_ne_sL (by decide : (2 : Fin 12) ≠ 1)]
  have s3 := wMulS_runs w ip r2 h2K (by rw [hr2_0, hr2_2]; exact le_max_right _ _)
  refine WRuns.seq_cut s3 (14 * Q) (by rw [hr2_0, hr2_2]; dsimp [Q]; rw [Nat.mul_assoc]) (by omega)
    fun r3 ⟨hr3_0, hr3u, _⟩ h3K => ?_
  rw [hr2_0, hr2_2] at hr3_0
  exact (wCopyRaw_runs_le (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide)) w ip r3 h3K).mono
    (fun r4 hr4 u => by
      rw [hr4, hr3_0]; by_cases hu : u = dst
      · subst hu; simp
      · simp [Function.update, uL_injective.ne hu, hu, hr3u u, hr2, hr1])
    (by rw [hr3_0]; omega) le_rfl

/-- Scratch-level Euclidean division/modulo on `sL 0 = a, sL 2 = b` using `sL 0 .. sL 5`
(`NoHighScratch 6`, preserving all `uL u` and `sL i` for `6 ≤ i`): leaves `sL 0 = a % b` (or
`a / b` when `wantMod = false`). -/
private def wDivModS {U : ℕ} (wantMod : Bool) : WProg (U + 12) :=
  .ifDec (sL 2)
    (if wantMod then .skip else .setZero (sL 0))
    (.inc (sL 2) ;;
     .setZero (sL 3) ;;
     wCopyRaw (sL 4) (sL 0) (sL 1) ;;
     .loopDec (sL 4)
       (wCopyRaw (sL 5) (sL 2) (sL 1) ;;
        wSubFromRaw (sL 5) (sL 0) (sL 1) ;;
        .ifDec (sL 5) (wSubFromRaw (sL 0) (sL 2) (sL 1) ;; .inc (sL 3)) .skip) ;;
     (if wantMod then .skip else wCopyRaw (sL 0) (sL 3) (sL 1)))

private theorem wDivModS_wf {U : ℕ} (wantMod : Bool) : (wDivModS wantMod : WProg (U + 12)).WF = true := by
  cases wantMod <;>
    simp [wDivModS, WProg.WF, WProg.writes,
      sL_ne_sL (by decide : (3 : Fin 12) ≠ 4), sL_ne_sL (by decide : (5 : Fin 12) ≠ 4)]

@[simp] private theorem wDivModS_writes_ge6 {U : ℕ} (wantMod : Bool) {r : Fin (U + 12)}
    (h0 : r ≠ sL 0) (h1 : r ≠ sL 1) (h2 : r ≠ sL 2)
    (h3 : r ≠ sL 3) (h4 : r ≠ sL 4) (h5 : r ≠ sL 5) :
    (wDivModS wantMod : WProg (U + 12)).writes r = false := by
  cases wantMod <;>
    simp [wDivModS, WProg.writes, h0.symm, h2.symm, h3.symm, h4.symm, h5.symm,
      wCopyRaw_writes_ne h4 h0 h1, wCopyRaw_writes_ne h5 h2 h1, wCopyRaw_writes_ne h0 h3 h1,
      wSubFromRaw_writes_ne h5 h0 h1, wSubFromRaw_writes_ne h0 h2 h1]

private theorem wDivModS_runs {U : ℕ} (wantMod : Bool) (w : List Bool) (ip : ℕ)
    (regs : Fin (U + 12) → ℕ) {K : ℕ} (hK : maxRegVal regs ≤ K) :
    let a := regs (sL 0); let b := regs (sL 2)
    let out := if wantMod then a % b else a / b
    WRuns (wDivModS wantMod : WProg (U + 12)) w ip regs true ip
      (fun r' => r' (sL 0) = out ∧ UserPreserved regs r' ∧
        ∀ i : Fin 12, 6 ≤ i.val → r' (sL i) = regs (sL i))
      (26 * (a + 1) * (a + b + 1)) K := by
  intro a b out
  have haK : a ≤ K := le_trans (regs_le_maxRegVal regs (sL 0)) hK
  have hbK : b ≤ K := le_trans (regs_le_maxRegVal regs (sL 2)) hK
  let QD := (a + 1) * (a + b + 1)
  have hQD : 26 * QD = 26 * (a + 1) * (a + b + 1) := by dsimp [QD]; ring
  have hQD1 : 1 ≤ QD := by dsimp [QD]; nlinarith
  have hQD_ab : a + b + 1 ≤ QD := by dsimp [QD]; nlinarith
  rw [← hQD]
  unfold wDivModS
  refine (wIfDec_runs_le (sL 2) _ _ w ip regs (S_Z := 1) (S_P := 26 * QD - 2) hK (fun hb0 => ?_) (fun hbnz => ?_)).mono
    (fun _ h => h) (by omega) le_rfl
  · have hbe : b = 0 := hb0
    cases wantMod
    · exact (wSetZero_runs_le (sL 0) w ip regs hK).mono (fun r' hr' => by
        rw [hr']; exact ⟨by simp [out, hbe], fun u => by simp,
          fun j hj => by simp [sL_ne_sL (by intro h; subst h; omega : j ≠ 0)]⟩) (by omega) le_rfl
    · exact ⟨rfl, fun _ => rfl, fun _ => ⟨by dsimp only [out]; simp [hbe]; rfl, fun _ => rfl, fun _ _ => rfl⟩,
        Nat.zero_le _, hK⟩
  · have hb_pos : 0 < b := Nat.pos_of_ne_zero hbnz
    set c0 := Function.update regs (sL 2) (b - 1)
    have hc0K : maxRegVal c0 ≤ K := maxRegVal_update_le_of_le hK (sL 2) (by omega)
    have s1 := wInc_runs_le (sL 2) w ip c0 hc0K (by simp [c0]; omega)
    refine WRuns.seq_sub s1 (by (repeat apply nat_le_sub); nlinarith) fun r1 hr1 h1K => ?_
    have hr1_0 : r1 (sL 0) = a := by rw [hr1]; simp [c0, a, sL_ne_sL (by decide : (0 : Fin 12) ≠ 2)]
    have hr1_2 : r1 (sL 2) = b := by rw [hr1]; simp [c0]; omega
    have hr1u : UserPreserved regs r1 := fun u => by rw [hr1]; simp [c0]
    have hr1h : ∀ j : Fin 12, 6 ≤ j.val → r1 (sL j) = regs (sL j) := fun j hj => by
      rw [hr1]; simp [c0, sL_ne_sL (by intro h; subst h; omega : j ≠ 2)]
    have s2 := wSetZero_runs_le (sL 3) w ip r1 h1K
    refine WRuns.seq_sub s2 (by omega) fun r2 hr2 h2K => ?_
    have s3 := wCopyRaw_runs_le (sL_ne 4 0) (sL_ne 4 1) (sL_ne 0 1) w ip r2 h2K
    refine WRuns.seq_cut s3 (7 * a + 5)
      (by rw [hr2]; simp [hr1_0, sL_ne_sL (by decide : (0 : Fin 12) ≠ 3)]) (by omega)
      fun r3 hr3 h3K => ?_
    have hr3_0 : r3 (sL 0) = a := by
      rw [hr3, hr2]; simp [hr1_0, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1),
        sL_ne_sL (by decide : (0 : Fin 12) ≠ 3), sL_ne_sL (by decide : (0 : Fin 12) ≠ 4)]
    have hr3_2 : r3 (sL 2) = b := by
      rw [hr3, hr2]; simp [hr1_2, sL_ne_sL (by decide : (2 : Fin 12) ≠ 1),
        sL_ne_sL (by decide : (2 : Fin 12) ≠ 3), sL_ne_sL (by decide : (2 : Fin 12) ≠ 4)]
    have hr3_3 : r3 (sL 3) = 0 := by
      rw [hr3, hr2]; simp [sL_ne_sL (by decide : (3 : Fin 12) ≠ 1), sL_ne_sL (by decide : (3 : Fin 12) ≠ 4)]
    have hr3_4 : r3 (sL 4) = a := by
      rw [hr3, hr2]; simp [hr1_0, sL_ne_sL (by decide : (4 : Fin 12) ≠ 1),
        sL_ne_sL (by decide : (0 : Fin 12) ≠ 3)]
    have hr3u : UserPreserved regs r3 := fun u => by rw [hr3, hr2]; simp [hr1u u]
    have hr3h : ∀ j : Fin 12, 6 ≤ j.val → r3 (sL j) = regs (sL j) := fun j hj => by
      rw [hr3, hr2]; simp [hr1h j hj, sL_ne_sL (by intro h; subst h; omega : j ≠ 1),
        sL_ne_sL (by intro h; subst h; omega : j ≠ 3), sL_ne_sL (by intro h; subst h; omega : j ≠ 4)]
    let body : WProg (U + 12) :=
      wCopyRaw (sL 5) (sL 2) (sL 1) ;; wSubFromRaw (sL 5) (sL 0) (sL 1) ;;
      .ifDec (sL 5) (wSubFromRaw (sL 0) (sL 2) (sL 1) ;; .inc (sL 3)) .skip
    have hnw4 : body.writes (sL 4) = false := by
      simp [body, WProg.writes, sL_ne_sL (by decide : (5 : Fin 12) ≠ 4),
        sL_ne_sL (by decide : (3 : Fin 12) ≠ 4)]
    let Inv (i : ℕ) (cur : Fin (U + 12) → ℕ) : Prop :=
      cur (sL 2) = b ∧ cur (sL 3) * b + cur (sL 0) = a ∧ cur (sL 0) ≤ a ∧
      (cur (sL 0) < b ∨ cur (sL 0) ≤ a - i) ∧ UserPreserved regs cur ∧
      ∀ j : Fin 12, 6 ≤ j.val → cur (sL j) = regs (sL j)
    have hL := WRuns.loopDec_shortCircuit (rCnt := sL 4) (body := body) hnw4
      (fun _ => true) (fun _ => ip) Inv (S_body := 23 * (a + b) + 16) (K := K) rfl
      ⟨hr3_2, by rw [hr3_3, hr3_0]; simp, by rw [hr3_0], Or.inr (by rw [hr3_0]; omega), hr3u, hr3h⟩ h3K
      (fun i cur hilt _ _ hcurK ⟨hc2, hdivEq, hc0_le, hrem, hcu, hch⟩ => by
        rw [hr3_4] at hilt ⊢
        set d0 := Function.update cur (sL 4) (a - 1 - i)
        have hd0K : maxRegVal d0 ≤ K := maxRegVal_update_le_of_le hcurK (sL 4) (by omega)
        have hd0_0 : d0 (sL 0) = cur (sL 0) := by simp [d0, sL_ne_sL (by decide : (0 : Fin 12) ≠ 4)]
        have hd0_2 : d0 (sL 2) = b := by simp [d0, hc2, sL_ne_sL (by decide : (2 : Fin 12) ≠ 4)]
        have hd0_3 : d0 (sL 3) = cur (sL 3) := by simp [d0, sL_ne_sL (by decide : (3 : Fin 12) ≠ 4)]
        dsimp only [body]
        have b1 := wCopyRaw_runs_le (sL_ne 5 2) (sL_ne 5 1) (sL_ne 2 1) w ip d0 hd0K
        refine WRuns.seq_cut b1 (7 * b + 5) (by rw [hd0_2]) (by omega) fun d1 hd1 h1dK => ?_
        have hd1_0 : d1 (sL 0) = cur (sL 0) := by
          rw [hd1]; simp [hd0_0, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1), sL_ne_sL (by decide : (0 : Fin 12) ≠ 5)]
        have hd1_5 : d1 (sL 5) = b := by rw [hd1]; simp [hd0_2, sL_ne_sL (by decide : (5 : Fin 12) ≠ 1)]
        have b2 := (wSubFromRaw_runs (sL_ne 5 0) (sL_ne 5 1) (sL_ne 0 1) w ip d1).mono (fun _ h => h) le_rfl h1dK
        refine WRuns.seq_cut b2 (8 * a + 4) (by rw [hd1_0]; omega) (by omega) fun d2 hd2 h2dK => ?_
        have hd2_0 : d2 (sL 0) = cur (sL 0) := by
          rw [hd2]; simp [hd1_0, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1), sL_ne_sL (by decide : (0 : Fin 12) ≠ 5)]
        have hd2_2 : d2 (sL 2) = b := by
          rw [hd2, hd1]; simp [hd0_2, sL_ne_sL (by decide : (2 : Fin 12) ≠ 1), sL_ne_sL (by decide : (2 : Fin 12) ≠ 5)]
        have hd2_3 : d2 (sL 3) = cur (sL 3) := by
          rw [hd2, hd1]; simp [hd0_3, sL_ne_sL (by decide : (3 : Fin 12) ≠ 1), sL_ne_sL (by decide : (3 : Fin 12) ≠ 5)]
        have hd2_5 : d2 (sL 5) = b - cur (sL 0) := by
          rw [hd2]; simp [hd1_5, hd1_0, sL_ne_sL (by decide : (5 : Fin 12) ≠ 1)]
        have hd2u : UserPreserved regs d2 := fun u => by rw [hd2, hd1]; simp [d0, hcu u]
        have hd2h : ∀ j : Fin 12, 6 ≤ j.val → d2 (sL j) = regs (sL j) := fun j hj => by
          rw [hd2, hd1]; simp [d0, hch j hj, sL_ne_sL (by intro h; subst h; omega : j ≠ 1),
            sL_ne_sL (by intro h; subst h; omega : j ≠ 4), sL_ne_sL (by intro h; subst h; omega : j ≠ 5)]
        refine (wIfDec_runs_le (sL 5) _ _ w ip d2 (S_Z := 8 * b + 5) (S_P := 0) h2dK (fun hge0 => ?_)
          (fun hlt0 => ?_)).mono
          (fun _ h => h) (by omega) le_rfl
        · have hble : b ≤ cur (sL 0) := by omega
          have b3 := (wSubFromRaw_runs (sL_ne 0 2) (sL_ne 0 1) (sL_ne 2 1) w ip d2).mono (fun _ h => h) le_rfl h2dK
          refine WRuns.seq_cut b3 (8 * b + 4) (by rw [hd2_2]) (by omega) fun d3 hd3 h3dK => ?_
          have hq1_le : cur (sL 3) + 1 ≤ a := by
            have : (cur (sL 3) + 1) * 1 ≤ (cur (sL 3) + 1) * b := Nat.mul_le_mul_left _ hb_pos
            have : (cur (sL 3) + 1) * b ≤ cur (sL 3) * b + cur (sL 0) := by rw [Nat.add_mul, Nat.one_mul]; omega
            omega
          exact (wInc_runs_le (sL 3) w ip d3 h3dK (by
            rw [hd3]; simp [hd2_3, sL_ne_sL (by decide : (3 : Fin 12) ≠ 1),
              sL_ne_sL (by decide : (3 : Fin 12) ≠ 0)]; omega)).mono
            (fun d4 hd4 => by
              rw [hd4, hd3]
              refine ⟨by simp [hd2_2, sL_ne_sL (by decide : (2 : Fin 12) ≠ 3),
                  sL_ne_sL (by decide : (2 : Fin 12) ≠ 1), sL_ne_sL (by decide : (2 : Fin 12) ≠ 0)],
                ?_, by simp [hd2_0, hd2_2, sL_ne_sL (by decide : (0 : Fin 12) ≠ 3),
                  sL_ne_sL (by decide : (0 : Fin 12) ≠ 1)]; omega,
                ?_, fun u => by simp [hd2u u], fun j hj => by
                  simp [hd2h j hj, sL_ne_sL (by intro h; subst h; omega : j ≠ 3),
                    sL_ne_sL (by intro h; subst h; omega : j ≠ 1),
                    sL_ne_sL (by intro h; subst h; omega : j ≠ 0)]⟩
              · simp [hd2_3, hd2_0, hd2_2, sL_ne_sL (by decide : (3 : Fin 12) ≠ 1),
                  sL_ne_sL (by decide : (3 : Fin 12) ≠ 0), sL_ne_sL (by decide : (0 : Fin 12) ≠ 3),
                  sL_ne_sL (by decide : (0 : Fin 12) ≠ 1)]
                rw [Nat.add_mul, Nat.one_mul]; omega
              · simp [hd2_0, hd2_2, sL_ne_sL (by decide : (0 : Fin 12) ≠ 3),
                  sL_ne_sL (by decide : (0 : Fin 12) ≠ 1)]
                rcases hrem with h | h <;> [omega; exact Or.inr (by omega)])
            (by omega) le_rfl
        · have hlt : cur (sL 0) < b := by omega
          exact ⟨rfl, fun _ => rfl, fun _ =>
            ⟨by dsimp only [WProg.eval]; simp [hd2_2, sL_ne_sL (by decide : (2 : Fin 12) ≠ 5)],
             by dsimp only [WProg.eval]; simp [hd2_3, hd2_0, hdivEq, sL_ne_sL (by decide : (3 : Fin 12) ≠ 5),
               sL_ne_sL (by decide : (0 : Fin 12) ≠ 5)],
             by dsimp only [WProg.eval]; simp [hd2_0, hc0_le, sL_ne_sL (by decide : (0 : Fin 12) ≠ 5)],
             Or.inl (by dsimp only [WProg.eval]; simp [hd2_0, hlt, sL_ne_sL (by decide : (0 : Fin 12) ≠ 5)]),
             fun u => by dsimp only [WProg.eval]; simp [hd2u u],
             fun j hj => by dsimp only [WProg.eval]; simp [hd2h j hj, sL_ne_sL (by intro h; subst h; omega : j ≠ 5)]⟩,
            Nat.zero_le _, maxRegVal_update_le_of_le h2dK (sL 5) (by omega)⟩)
    dsimp only at hL
    rw [hr3_4, show (List.range a).all (fun _ => true) = true by simp] at hL
    have hL_tot : a * (23 * (a + b) + 16 + 2) + 1 + (7 * a + 5) + (7 * a + 5) + 4 ≤ 26 * QD := by
      dsimp [QD]; nlinarith
    refine WRuns.seq_cut hL (a * (23 * (a + b) + 16 + 2) + 1) le_rfl (by omega)
      fun r4 ⟨⟨_, hdiv4, _, hrem4, hr4u, hr4h⟩, _⟩ h4K => ?_
    have hlt_b : r4 (sL 0) < b := by
      rcases hrem4 with h | h
      · exact h
      · omega
    have hmod_eq : r4 (sL 0) = a % b := by
      rw [← hdiv4, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_b]
    have hdiv_eq : r4 (sL 3) = a / b := by
      rw [← hdiv4, Nat.mul_comm, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt hlt_b, Nat.add_zero]
    cases wantMod
    · exact (wCopyRaw_runs_le (sL_ne 0 3) (sL_ne 0 1) (sL_ne 3 1) w ip r4 h4K).mono
        (fun r5 hr5 => by
          rw [hr5]; exact ⟨by simp [hdiv_eq, out, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1)],
            fun u => by simp [hr4u u], fun j hj => by
              simp [hr4h j hj, sL_ne_sL (by intro h; subst h; omega : j ≠ 1),
                sL_ne_sL (by intro h; subst h; omega : j ≠ 0)]⟩)
        (by rw [hdiv_eq]; have := Nat.div_le_self a b; omega) le_rfl
    · exact ⟨rfl, fun _ => rfl, fun _ =>
        ⟨by simp only [WProg.eval, out, ↓reduceIte]; exact hmod_eq, hr4u, hr4h⟩, Nat.zero_le _, h4K⟩

/-- Aliasing-safe user division (`wantMod = false`) or modulo (`wantMod = true`) (`NoHighScratch 6`). -/
def wDivModU {U : ℕ} (wantMod : Bool) (dst a b : Fin U) : WProg (U + 12) :=
  wCopyRaw (sL 0) (uL a) (sL 1) ;; wCopyRaw (sL 2) (uL b) (sL 1) ;;
  wDivModS wantMod ;; wCopyRaw (uL dst) (sL 0) (sL 1)

/-- Aliasing-safe user Euclidean division `dst := a / b` (`NoHighScratch 6`). -/
abbrev wDivU {U : ℕ} (dst a b : Fin U) : WProg (U + 12) := wDivModU false dst a b

/-- Aliasing-safe user remainder `dst := a % b` (`NoHighScratch 6`). -/
abbrev wModU {U : ℕ} (dst a b : Fin U) : WProg (U + 12) := wDivModU true dst a b

/-- `wDivModU` is always well-formed. -/
theorem wDivModU_wf {U : ℕ} (wantMod : Bool) (dst a b : Fin U) :
    (wDivModU wantMod dst a b).WF = true := by
  simp [wDivModU, WProg.WF, wDivModS_wf,
    wCopyRaw_wf (sL_ne_uL 0 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1),
    wCopyRaw_wf (sL_ne_uL 2 b) (sL_ne_sL (by decide)) (uL_ne_sL b 1),
    wCopyRaw_wf (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide))]

/-- `wDivModU` satisfies `NoHighScratch 6`. -/
theorem wDivModU_nhs {U : ℕ} (wantMod : Bool) (dst a b : Fin U) :
    NoHighScratch 6 (wDivModU wantMod dst a b) := by
  intro i hi
  have h0 : sL i ≠ (sL 0 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h1 : sL i ≠ (sL 1 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h2 : sL i ≠ (sL 2 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h3 : sL i ≠ (sL 3 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h4 : sL i ≠ (sL 4 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h5 : sL i ≠ (sL 5 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  simp [wDivModU, WProg.writes, wCopyRaw_writes_ne h0 (sL_ne_uL i a) h1,
    wCopyRaw_writes_ne h2 (sL_ne_uL i b) h1, wDivModS_writes_ge6 wantMod h0 h1 h2 h3 h4 h5,
    wCopyRaw_writes_ne (sL_ne_uL i dst) h0 h1]

/-- Exact specification of `wDivModU wantMod dst a b`. -/
theorem wDivModU_runs {U : ℕ} (wantMod : Bool) (dst a b : Fin U) (w : List Bool) (ip : ℕ)
    (regs : Fin (U + 12) → ℕ) :
    let va := regs (uL a); let vb := regs (uL b)
    let out := if wantMod then va % vb else va / vb
    WRuns (wDivModU wantMod dst a b) w ip regs true ip (UserUpd regs dst out)
      (40 * (va + 1) * (va + vb + 1) + 20) (maxRegVal regs) := by
  intro va vb out
  let Q := (va + 1) * (va + vb + 1)
  have hQ1 : va + vb + 1 ≤ Q := by dsimp [Q]; nlinarith
  have hQ2 : 26 * (va + 1) * (va + vb + 1) = 26 * Q := by dsimp [Q]; ring
  have hTotQ : 40 * Q + 20 = 40 * (va + 1) * (va + vb + 1) + 20 := by dsimp [Q]; ring
  rw [← hTotQ]
  have s1 := wCopyRaw_runs_le (sL_ne_uL 0 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1) w ip regs le_rfl
  refine WRuns.seq_cut s1 (7 * va + 5) le_rfl (by omega) fun r1 hr1 h1K => ?_
  have s2 := wCopyRaw_runs_le (sL_ne_uL 2 b) (sL_ne_sL (by decide)) (uL_ne_sL b 1) w ip r1 h1K
  refine WRuns.seq_cut s2 (7 * vb + 5) (by rw [hr1]; simp [vb]) (by omega) fun r2 hr2 h2K => ?_
  have hr2_0 : r2 (sL 0) = va := by
    rw [hr2, hr1]; simp [va, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1), sL_ne_sL (by decide : (0 : Fin 12) ≠ 2)]
  have hr2_2 : r2 (sL 2) = vb := by rw [hr2, hr1]; simp [vb, sL_ne_sL (by decide : (2 : Fin 12) ≠ 1)]
  have s3 := wDivModS_runs wantMod w ip r2 h2K
  refine WRuns.seq_cut s3 (26 * Q) (by rw [hr2_0, hr2_2, hQ2]) (by omega) fun r3 ⟨hr3_0, hr3u, _⟩ h3K => ?_
  rw [hr2_0, hr2_2] at hr3_0
  have hout_le : out ≤ va := by cases wantMod; exact Nat.div_le_self _ _; exact Nat.mod_le _ _
  exact (wCopyRaw_runs_le (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide)) w ip r3 h3K).mono
    (fun r4 hr4 u => by
      rw [hr4, hr3_0]; by_cases hu : u = dst
      · subst hu; simp [out]
      · simp [Function.update, uL_injective.ne hu, hu, hr3u u, hr2, hr1])
    (by rw [hr3_0]; change 7 * out + 5 ≤ _; omega) le_rfl

/-- Aliasing-safe modular addition `dst := (a + b) % m` (`NoHighScratch 6`). -/
def wAddModU {U : ℕ} (dst a b m : Fin U) : WProg (U + 12) :=
  wCopyRaw (sL 0) (uL a) (sL 1) ;; wAddToRaw (sL 0) (uL b) (sL 1) ;;
  wCopyRaw (sL 2) (uL m) (sL 1) ;; wDivModS true ;; wCopyRaw (uL dst) (sL 0) (sL 1)

/-- `wAddModU` is always well-formed. -/
theorem wAddModU_wf {U : ℕ} (dst a b m : Fin U) : (wAddModU dst a b m).WF = true := by
  simp [wAddModU, WProg.WF, wDivModS_wf,
    wCopyRaw_wf (sL_ne_uL 0 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1),
    wAddToRaw_wf (sL_ne_uL 0 b) (sL_ne_sL (by decide)) (uL_ne_sL b 1),
    wCopyRaw_wf (sL_ne_uL 2 m) (sL_ne_sL (by decide)) (uL_ne_sL m 1),
    wCopyRaw_wf (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide))]

/-- `wAddModU` satisfies `NoHighScratch 6`. -/
theorem wAddModU_nhs {U : ℕ} (dst a b m : Fin U) : NoHighScratch 6 (wAddModU dst a b m) := by
  intro i hi
  have h0 : sL i ≠ (sL 0 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h1 : sL i ≠ (sL 1 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h2 : sL i ≠ (sL 2 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h3 : sL i ≠ (sL 3 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h4 : sL i ≠ (sL 4 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h5 : sL i ≠ (sL 5 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  simp [wAddModU, WProg.writes, wCopyRaw_writes_ne h0 (sL_ne_uL i a) h1,
    wAddToRaw_writes_ne h0 (sL_ne_uL i b) h1, wCopyRaw_writes_ne h2 (sL_ne_uL i m) h1,
    wDivModS_writes_ge6 true h0 h1 h2 h3 h4 h5, wCopyRaw_writes_ne (sL_ne_uL i dst) h0 h1]

/-- Exact specification of `wAddModU dst a b m`. -/
theorem wAddModU_runs {U : ℕ} (dst a b m : Fin U) (w : List Bool) (ip : ℕ)
    (regs : Fin (U + 12) → ℕ) :
    let va := regs (uL a); let vb := regs (uL b); let vm := regs (uL m)
    WRuns (wAddModU dst a b m) w ip regs true ip (UserUpd regs dst ((va + vb) % vm))
      (45 * (va + vb + vm + 1) ^ 2 + 20) (max (maxRegVal regs) (va + vb)) := by
  intro va vb vm; let K := max (maxRegVal regs) (va + vb)
  let Q := (va + vb + vm + 1) ^ 2
  have hQ1 : va + vb + vm + 1 ≤ Q := by dsimp [Q]; nlinarith
  have hQ2 : 26 * (va + vb + 1) * (va + vb + vm + 1) ≤ 26 * Q := by dsimp [Q]; nlinarith
  have hTotQ : 45 * Q + 20 = 45 * (va + vb + vm + 1) ^ 2 + 20 := rfl
  rw [← hTotQ]
  have s1 := wCopyRaw_runs_le (sL_ne_uL 0 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1) w ip regs (K := K) (le_max_left _ _)
  refine WRuns.seq_cut s1 (7 * va + 5) le_rfl (by omega) fun r1 hr1 h1K => ?_
  have hr1_0 : r1 (sL 0) = va := by rw [hr1]; simp [va, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1)]
  have hr1_b : r1 (uL b) = vb := by rw [hr1]; simp [vb]
  have s2 := (wAddToRaw_runs (sL_ne_uL 0 b) (sL_ne_sL (by decide)) (uL_ne_sL b 1) w ip r1).mono
    (fun _ h => h) (le_of_eq (by rw [hr1_b])) (max_le h1K (by rw [hr1_0, hr1_b]; exact le_max_right _ _))
  refine WRuns.seq_cut s2 (7 * vb + 4) le_rfl (by omega) fun r2 hr2 h2K => ?_
  have hr2_0 : r2 (sL 0) = va + vb := by rw [hr2]; simp [hr1_0, hr1_b, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1)]
  have hr2_m : r2 (uL m) = vm := by rw [hr2, hr1]; simp [vm]
  have s3 := wCopyRaw_runs_le (sL_ne_uL 2 m) (sL_ne_sL (by decide)) (uL_ne_sL m 1) w ip r2 h2K
  refine WRuns.seq_cut s3 (7 * vm + 5) (by rw [hr2_m]) (by omega) fun r3 hr3 h3K => ?_
  have hr3_0 : r3 (sL 0) = va + vb := by
    rw [hr3]; simp [hr2_0, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1), sL_ne_sL (by decide : (0 : Fin 12) ≠ 2)]
  have hr3_2 : r3 (sL 2) = vm := by rw [hr3]; simp [hr2_m, sL_ne_sL (by decide : (2 : Fin 12) ≠ 1)]
  have s4 := wDivModS_runs true w ip r3 h3K
  refine WRuns.seq_cut s4 (26 * Q) (by rw [hr3_0, hr3_2]; omega) (by omega) fun r4 ⟨hr4_0, hr4u, _⟩ h4K => ?_
  rw [hr3_0, hr3_2] at hr4_0; simp only [↓reduceIte] at hr4_0
  have hmod_le : (va + vb) % vm ≤ va + vb := Nat.mod_le _ _
  exact (wCopyRaw_runs_le (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide)) w ip r4 h4K).mono
    (fun r5 hr5 u => by
      rw [hr5, hr4_0]; by_cases hu : u = dst
      · subst hu; simp
      · simp [Function.update, uL_injective.ne hu, hu, hr4u u, hr3, hr2, hr1])
    (by rw [hr4_0]; omega) le_rfl

/-- Aliasing-safe modular multiplication `dst := (a * b) % m` (`NoHighScratch 6`). -/
def wMulModU {U : ℕ} (dst a b m : Fin U) : WProg (U + 12) :=
  wCopyRaw (sL 0) (uL a) (sL 1) ;; wCopyRaw (sL 2) (uL b) (sL 1) ;; wMulS ;;
  wCopyRaw (sL 2) (uL m) (sL 1) ;; wDivModS true ;; wCopyRaw (uL dst) (sL 0) (sL 1)

/-- `wMulModU` is always well-formed. -/
theorem wMulModU_wf {U : ℕ} (dst a b m : Fin U) : (wMulModU dst a b m).WF = true := by
  simp [wMulModU, WProg.WF, wMulS_wf, wDivModS_wf,
    wCopyRaw_wf (sL_ne_uL 0 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1),
    wCopyRaw_wf (sL_ne_uL 2 b) (sL_ne_sL (by decide)) (uL_ne_sL b 1),
    wCopyRaw_wf (sL_ne_uL 2 m) (sL_ne_sL (by decide)) (uL_ne_sL m 1),
    wCopyRaw_wf (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide))]

/-- `wMulModU` satisfies `NoHighScratch 6`. -/
theorem wMulModU_nhs {U : ℕ} (dst a b m : Fin U) : NoHighScratch 6 (wMulModU dst a b m) := by
  intro i hi
  have h0 : sL i ≠ (sL 0 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h1 : sL i ≠ (sL 1 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h2 : sL i ≠ (sL 2 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h3 : sL i ≠ (sL 3 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h4 : sL i ≠ (sL 4 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h5 : sL i ≠ (sL 5 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  simp [wMulModU, WProg.writes, wCopyRaw_writes_ne h0 (sL_ne_uL i a) h1,
    wCopyRaw_writes_ne h2 (sL_ne_uL i b) h1, wMulS_writes_ge4 h0 h1 h2 h3,
    wCopyRaw_writes_ne h2 (sL_ne_uL i m) h1, wDivModS_writes_ge6 true h0 h1 h2 h3 h4 h5,
    wCopyRaw_writes_ne (sL_ne_uL i dst) h0 h1]

/-- Exact specification of `wMulModU dst a b m`. -/
theorem wMulModU_runs {U : ℕ} (dst a b m : Fin U) (w : List Bool) (ip : ℕ)
    (regs : Fin (U + 12) → ℕ) :
    let va := regs (uL a); let vb := regs (uL b); let vm := regs (uL m)
    WRuns (wMulModU dst a b m) w ip regs true ip (UserUpd regs dst ((va * vb) % vm))
      (50 * (va * vb + va + vb + vm + 1) ^ 2 + 25) (max (maxRegVal regs) (va * vb)) := by
  intro va vb vm; let K := max (maxRegVal regs) (va * vb)
  let Q := (va * vb + va + vb + vm + 1) ^ 2
  have hQ1 : va * vb + va + vb + vm + 1 ≤ Q := by dsimp [Q]; nlinarith
  have hQ2 : 14 * (va + 1) * (vb + 1) ≤ 14 * Q := by
    have : 14 * (va + 1) * (vb + 1) = 14 * (va * vb + va + vb + 1) := by ring
    omega
  have hQ3 : 26 * (va * vb + 1) * (va * vb + vm + 1) ≤ 26 * Q := by
    have h1 : va * vb + 1 ≤ va * vb + va + vb + vm + 1 := by omega
    have h2 : va * vb + vm + 1 ≤ va * vb + va + vb + vm + 1 := by omega
    have h3 := Nat.mul_le_mul h1 h2
    rw [← sq] at h3; change _ ≤ Q at h3
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 26 h3
  have hTotQ : 50 * Q + 25 = 50 * (va * vb + va + vb + vm + 1) ^ 2 + 25 := rfl
  rw [← hTotQ]
  have s1 := wCopyRaw_runs_le (sL_ne_uL 0 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1) w ip regs (K := K) (le_max_left _ _)
  refine WRuns.seq_cut s1 (7 * va + 5) le_rfl (by omega) fun r1 hr1 h1K => ?_
  have s2 := wCopyRaw_runs_le (sL_ne_uL 2 b) (sL_ne_sL (by decide)) (uL_ne_sL b 1) w ip r1 h1K
  refine WRuns.seq_cut s2 (7 * vb + 5) (by rw [hr1]; simp [vb]) (by omega) fun r2 hr2 h2K => ?_
  have hr2_0 : r2 (sL 0) = va := by
    rw [hr2, hr1]; simp [va, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1), sL_ne_sL (by decide : (0 : Fin 12) ≠ 2)]
  have hr2_2 : r2 (sL 2) = vb := by rw [hr2, hr1]; simp [vb, sL_ne_sL (by decide : (2 : Fin 12) ≠ 1)]
  have s3 := wMulS_runs w ip r2 h2K (by rw [hr2_0, hr2_2]; exact le_max_right _ _)
  refine WRuns.seq_cut s3 (14 * Q) (by rw [hr2_0, hr2_2]; omega) (by omega) fun r3 ⟨hr3_0, hr3u, _⟩ h3K => ?_
  rw [hr2_0, hr2_2] at hr3_0
  have hr3_m : r3 (uL m) = vm := (hr3u m).trans (by rw [hr2, hr1]; simp [vm])
  have s4 := wCopyRaw_runs_le (sL_ne_uL 2 m) (sL_ne_sL (by decide)) (uL_ne_sL m 1) w ip r3 h3K
  refine WRuns.seq_cut s4 (7 * vm + 5) (by rw [hr3_m]) (by omega) fun r4 hr4 h4K => ?_
  have hr4_0 : r4 (sL 0) = va * vb := by
    rw [hr4]; simp [hr3_0, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1), sL_ne_sL (by decide : (0 : Fin 12) ≠ 2)]
  have hr4_2 : r4 (sL 2) = vm := by rw [hr4]; simp [hr3_m, sL_ne_sL (by decide : (2 : Fin 12) ≠ 1)]
  have s5 := wDivModS_runs true w ip r4 h4K
  refine WRuns.seq_cut s5 (26 * Q) (by rw [hr4_0, hr4_2]; omega) (by omega) fun r5 ⟨hr5_0, hr5u, _⟩ h5K => ?_
  rw [hr4_0, hr4_2] at hr5_0; simp only [↓reduceIte] at hr5_0
  have hmod_le : (va * vb) % vm ≤ va * vb := Nat.mod_le _ _
  exact (wCopyRaw_runs_le (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide)) w ip r5 h5K).mono
    (fun r6 hr6 u => by
      rw [hr6, hr5_0]; by_cases hu : u = dst
      · subst hu; simp
      · simp [Function.update, uL_injective.ne hu, hu, hr5u u, hr4, hr3u u, hr2, hr1])
    (by rw [hr5_0]; omega) le_rfl

/-- Aliasing-safe modular subtraction `dst := ((a % m) + m - (b % m)) % m` (`NoHighScratch 8`). -/
def wSubModU {U : ℕ} (dst a b m : Fin U) : WProg (U + 12) :=
  wCopyRaw (sL 0) (uL a) (sL 1) ;; wCopyRaw (sL 2) (uL m) (sL 1) ;; wDivModS true ;;
  wCopyRaw (sL 6) (sL 0) (sL 1) ;;
  wCopyRaw (sL 0) (uL b) (sL 1) ;; wCopyRaw (sL 2) (uL m) (sL 1) ;; wDivModS true ;;
  wCopyRaw (sL 7) (sL 0) (sL 1) ;;
  wCopyRaw (sL 0) (sL 6) (sL 1) ;; wAddToRaw (sL 0) (uL m) (sL 1) ;;
  wSubFromRaw (sL 0) (sL 7) (sL 1) ;;
  wCopyRaw (sL 2) (uL m) (sL 1) ;; wDivModS true ;; wCopyRaw (uL dst) (sL 0) (sL 1)

/-- `wSubModU` is always well-formed. -/
theorem wSubModU_wf {U : ℕ} (dst a b m : Fin U) : (wSubModU dst a b m).WF = true := by
  simp [wSubModU, WProg.WF, wDivModS_wf,
    wCopyRaw_wf (sL_ne_uL 0 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1),
    wCopyRaw_wf (sL_ne_uL 0 b) (sL_ne_sL (by decide)) (uL_ne_sL b 1),
    wCopyRaw_wf (sL_ne_uL 2 m) (sL_ne_sL (by decide)) (uL_ne_sL m 1),
    wAddToRaw_wf (sL_ne_uL 0 m) (sL_ne_sL (by decide)) (uL_ne_sL m 1),
    wCopyRaw_wf (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide))]

/-- `wSubModU` satisfies `NoHighScratch 8`. -/
theorem wSubModU_nhs {U : ℕ} (dst a b m : Fin U) : NoHighScratch 8 (wSubModU dst a b m) := by
  intro i hi
  have h0 : sL i ≠ (sL 0 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h1 : sL i ≠ (sL 1 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h2 : sL i ≠ (sL 2 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h3 : sL i ≠ (sL 3 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h4 : sL i ≠ (sL 4 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h5 : sL i ≠ (sL 5 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h6 : sL i ≠ (sL 6 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h7 : sL i ≠ (sL 7 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  simp [wSubModU, WProg.writes, wCopyRaw_writes_ne h0 (sL_ne_uL i a) h1,
    wCopyRaw_writes_ne h0 (sL_ne_uL i b) h1, wCopyRaw_writes_ne h2 (sL_ne_uL i m) h1,
    wCopyRaw_writes_ne h6 h0 h1, wCopyRaw_writes_ne h7 h0 h1, wCopyRaw_writes_ne h0 h6 h1,
    wAddToRaw_writes_ne h0 (sL_ne_uL i m) h1, wSubFromRaw_writes_ne h0 h7 h1,
    wDivModS_writes_ge6 true h0 h1 h2 h3 h4 h5, wCopyRaw_writes_ne (sL_ne_uL i dst) h0 h1]

/-- Exact specification of `wSubModU dst a b m`. -/
theorem wSubModU_runs {U : ℕ} (dst a b m : Fin U) (w : List Bool) (ip : ℕ)
    (regs : Fin (U + 12) → ℕ) :
    let va := regs (uL a); let vb := regs (uL b); let vm := regs (uL m)
    let out := ((va % vm) + vm - (vb % vm)) % vm
    WRuns (wSubModU dst a b m) w ip regs true ip (UserUpd regs dst out)
      (120 * (va + vb + 2 * vm + 1) ^ 2 + 80) (max (maxRegVal regs) (va + vm)) := by
  intro va vb vm out; let K := max (maxRegVal regs) (va + vm)
  have hK0 : maxRegVal regs ≤ K := le_max_left _ _
  have hma : va % vm ≤ va := Nat.mod_le _ _; have hmb : vb % vm ≤ vb := Nat.mod_le _ _
  let Q := (va + vb + 2 * vm + 1) ^ 2
  have hQ1 : va + vb + 2 * vm + 1 ≤ Q := by dsimp [Q]; nlinarith
  have hQ2 : 26 * (va + 1) * (va + vm + 1) ≤ 26 * Q := by dsimp [Q]; nlinarith
  have hQ3 : 26 * (vb + 1) * (vb + vm + 1) ≤ 26 * Q := by dsimp [Q]; nlinarith
  have hsub_le : va % vm + vm - vb % vm ≤ va + vm := by omega
  have hQ4 : 26 * (va % vm + vm - vb % vm + 1) * (va % vm + vm - vb % vm + vm + 1) ≤ 26 * Q := by
    have hle1 : va % vm + vm - vb % vm + 1 ≤ va + vb + 2 * vm + 1 := by omega
    have hle2 : va % vm + vm - vb % vm + vm + 1 ≤ va + vb + 2 * vm + 1 := by omega
    have hm1 := Nat.mul_le_mul hle1 hle2
    have hsq : (va + vb + 2 * vm + 1) * (va + vb + 2 * vm + 1) = Q := by dsimp [Q]; ring
    rw [hsq] at hm1; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 26 hm1
  have hTotQ : 120 * Q + 80 = 120 * (va + vb + 2 * vm + 1) ^ 2 + 80 := rfl
  rw [← hTotQ]
  unfold wSubModU
  have s1 := wCopyRaw_runs_le (sL_ne_uL 0 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1) w ip regs hK0
  refine WRuns.seq_cut s1 (7 * va + 5) le_rfl (by omega) fun r1 hr1 h1K => ?_
  have s2 := wCopyRaw_runs_le (sL_ne_uL 2 m) (sL_ne_sL (by decide)) (uL_ne_sL m 1) w ip r1 h1K
  refine WRuns.seq_cut s2 (7 * vm + 5) (by rw [hr1]; simp [vm]) (by omega) fun r2 hr2 h2K => ?_
  have hr2_0 : r2 (sL 0) = va := by
    rw [hr2, hr1]; simp [va, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1), sL_ne_sL (by decide : (0 : Fin 12) ≠ 2)]
  have hr2_2 : r2 (sL 2) = vm := by rw [hr2, hr1]; simp [vm, sL_ne_sL (by decide : (2 : Fin 12) ≠ 1)]
  have s3 := wDivModS_runs true w ip r2 h2K
  refine WRuns.seq_cut s3 (26 * Q) (by rw [hr2_0, hr2_2]; exact hQ2) (by omega) fun r3 ⟨hr3_0, hr3u, _⟩ h3K => ?_
  rw [hr2_0, hr2_2] at hr3_0; simp only [↓reduceIte] at hr3_0
  have hr3u' : UserPreserved regs r3 := fun u => (hr3u u).trans (by rw [hr2, hr1]; simp)
  have s4 := wCopyRaw_runs_le (sL_ne 6 0) (sL_ne 6 1) (sL_ne 0 1) w ip r3 h3K
  refine WRuns.seq_cut s4 (7 * va + 5) (by rw [hr3_0]; omega) (by omega) fun r4 hr4 h4K => ?_
  have hr4_6 : r4 (sL 6) = va % vm := by rw [hr4]; simp [hr3_0, sL_ne_sL (by decide : (6 : Fin 12) ≠ 1)]
  have hr4u : UserPreserved regs r4 := fun u => by rw [hr4]; simp [hr3u' u]
  have s5 := wCopyRaw_runs_le (sL_ne_uL 0 b) (sL_ne_sL (by decide)) (uL_ne_sL b 1) w ip r4 h4K
  refine WRuns.seq_cut s5 (7 * vb + 5) (by rw [hr4u b]) (by omega) fun r5 hr5 h5K => ?_
  have s6 := wCopyRaw_runs_le (sL_ne_uL 2 m) (sL_ne_sL (by decide)) (uL_ne_sL m 1) w ip r5 h5K
  refine WRuns.seq_cut s6 (7 * vm + 5) (by rw [hr5]; simp [hr4u m, vm]) (by omega) fun r6 hr6 h6K => ?_
  have hr6_0 : r6 (sL 0) = vb := by
    rw [hr6, hr5]; simp [hr4u b, vb, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1), sL_ne_sL (by decide : (0 : Fin 12) ≠ 2)]
  have hr6_2 : r6 (sL 2) = vm := by rw [hr6, hr5]; simp [hr4u m, vm, sL_ne_sL (by decide : (2 : Fin 12) ≠ 1)]
  have hr6_6 : r6 (sL 6) = va % vm := by
    rw [hr6, hr5]; simp [hr4_6, sL_ne_sL (by decide : (6 : Fin 12) ≠ 1),
      sL_ne_sL (by decide : (6 : Fin 12) ≠ 2), sL_ne_sL (by decide : (6 : Fin 12) ≠ 0)]
  have hr6u : UserPreserved regs r6 := fun u => by rw [hr6, hr5]; simp [hr4u u]
  have s7 := wDivModS_runs true w ip r6 h6K
  refine WRuns.seq_cut s7 (26 * Q) (by rw [hr6_0, hr6_2]; omega) (by omega) fun r7 ⟨hr7_0, hr7u, hr7h⟩ h7K => ?_
  rw [hr6_0, hr6_2] at hr7_0; simp only [↓reduceIte] at hr7_0
  have hr7_6 : r7 (sL 6) = va % vm := (hr7h 6 (by decide)).trans hr6_6
  have hr7u' : UserPreserved regs r7 := fun u => (hr7u u).trans (hr6u u)
  have s8 := wCopyRaw_runs_le (sL_ne 7 0) (sL_ne 7 1) (sL_ne 0 1) w ip r7 h7K
  refine WRuns.seq_cut s8 (7 * vb + 5) (by rw [hr7_0]; omega) (by omega) fun r8 hr8 h8K => ?_
  have hr8_6 : r8 (sL 6) = va % vm := by
    rw [hr8]; simp [hr7_6, sL_ne_sL (by decide : (6 : Fin 12) ≠ 1), sL_ne_sL (by decide : (6 : Fin 12) ≠ 7)]
  have hr8_7 : r8 (sL 7) = vb % vm := by rw [hr8]; simp [hr7_0, sL_ne_sL (by decide : (7 : Fin 12) ≠ 1)]
  have hr8u : UserPreserved regs r8 := fun u => by rw [hr8]; simp [hr7u' u]
  have s9 := wCopyRaw_runs_le (sL_ne 0 6) (sL_ne 0 1) (sL_ne 6 1) w ip r8 h8K
  refine WRuns.seq_cut s9 (7 * va + 5) (by rw [hr8_6]; omega) (by omega) fun r9 hr9 h9K => ?_
  have hr9_0 : r9 (sL 0) = va % vm := by rw [hr9]; simp [hr8_6, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1)]
  have hr9_7 : r9 (sL 7) = vb % vm := by
    rw [hr9]; simp [hr8_7, sL_ne_sL (by decide : (7 : Fin 12) ≠ 1), sL_ne_sL (by decide : (7 : Fin 12) ≠ 0)]
  have hr9u : UserPreserved regs r9 := fun u => by rw [hr9]; simp [hr8u u]
  have s10 := (wAddToRaw_runs (sL_ne_uL 0 m) (sL_ne_sL (by decide)) (uL_ne_sL m 1) w ip r9).mono
    (fun _ h => h) (le_of_eq (by rw [hr9u m]))
    (max_le h9K (by rw [hr9_0, hr9u m]; exact le_trans (Nat.add_le_add_right hma _) (le_max_right _ _)))
  refine WRuns.seq_cut s10 (7 * vm + 4) le_rfl (by omega) fun r10 hr10 h10K => ?_
  have hr10_0 : r10 (sL 0) = va % vm + vm := by
    rw [hr10]; simp [hr9_0, hr9u m, vm, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1)]
  have hr10_7 : r10 (sL 7) = vb % vm := by
    rw [hr10]; simp [hr9_7, sL_ne_sL (by decide : (7 : Fin 12) ≠ 1), sL_ne_sL (by decide : (7 : Fin 12) ≠ 0)]
  have hr10u : UserPreserved regs r10 := fun u => by rw [hr10]; simp [hr9u u]
  have s11 := (wSubFromRaw_runs (sL_ne 0 7) (sL_ne 0 1) (sL_ne 7 1) w ip r10).mono (fun _ h => h) le_rfl h10K
  refine WRuns.seq_cut s11 (8 * vb + 4) (by rw [hr10_7]; omega) (by omega) fun r11 hr11 h11K => ?_
  have hr11_0 : r11 (sL 0) = va % vm + vm - vb % vm := by
    rw [hr11]; simp [hr10_0, hr10_7, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1)]
  have hr11u : UserPreserved regs r11 := fun u => by rw [hr11]; simp [hr10u u]
  have s12 := wCopyRaw_runs_le (sL_ne_uL 2 m) (sL_ne_sL (by decide)) (uL_ne_sL m 1) w ip r11 h11K
  refine WRuns.seq_cut s12 (7 * vm + 5) (by rw [hr11u m]) (by omega) fun r12 hr12 h12K => ?_
  have hr12_0 : r12 (sL 0) = va % vm + vm - vb % vm := by
    rw [hr12]; simp [hr11_0, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1), sL_ne_sL (by decide : (0 : Fin 12) ≠ 2)]
  have hr12_2 : r12 (sL 2) = vm := by rw [hr12]; simp [hr11u m, vm, sL_ne_sL (by decide : (2 : Fin 12) ≠ 1)]
  have hr12u : UserPreserved regs r12 := fun u => by rw [hr12]; simp [hr11u u]
  have s13 := wDivModS_runs true w ip r12 h12K
  refine WRuns.seq_cut s13 (26 * Q) (by rw [hr12_0, hr12_2]; omega) (by omega) fun r13 ⟨hr13_0, hr13u, _⟩ h13K => ?_
  rw [hr12_0, hr12_2] at hr13_0; simp only [↓reduceIte] at hr13_0
  have hout_le : out ≤ va + vm :=
    le_trans (Nat.mod_le _ _) (le_trans (Nat.sub_le _ _) (Nat.add_le_add_right hma _))
  exact (wCopyRaw_runs_le (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide)) w ip r13 h13K).mono
    (fun r14 hr14 u => by
      rw [hr14, hr13_0]; by_cases hu : u = dst
      · subst hu; simp [out]
      · simp [Function.update, uL_injective.ne hu, hu, hr13u u, hr12u u])
    (by rw [hr13_0]; change 7 * out + 5 ≤ _; omega) le_rfl

/-- Aliasing-safe modular exponentiation `dst := (a ^ e) % m` (`NoHighScratch 9`, `0 < m`). -/
def wPowModU {U : ℕ} (dst a e m : Fin U) : WProg (U + 12) :=
  wCopyRaw (sL 6) (uL a) (sL 1) ;;
  wCopyRaw (sL 7) (uL m) (sL 1) ;;
  wCopyRaw (sL 8) (uL e) (sL 1) ;;
  .setZero (sL 0) ;; .inc (sL 0) ;; wCopyRaw (sL 2) (sL 7) (sL 1) ;; wDivModS true ;;
  .loopDec (sL 8)
    (wCopyRaw (sL 2) (sL 6) (sL 1) ;; wMulS ;;
     wCopyRaw (sL 2) (sL 7) (sL 1) ;; wDivModS true) ;;
  wCopyRaw (uL dst) (sL 0) (sL 1)

/-- `wPowModU` is always well-formed. -/
theorem wPowModU_wf {U : ℕ} (dst a e m : Fin U) : (wPowModU dst a e m).WF = true := by
  simp [wPowModU, WProg.WF, WProg.writes, wMulS_wf, wDivModS_wf,
    wCopyRaw_wf (sL_ne_uL 6 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1),
    wCopyRaw_wf (sL_ne_uL 7 m) (sL_ne_sL (by decide)) (uL_ne_sL m 1),
    wCopyRaw_wf (sL_ne_uL 8 e) (sL_ne_sL (by decide)) (uL_ne_sL e 1),
    wCopyRaw_wf (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide))]

/-- `wPowModU` satisfies `NoHighScratch 9`. -/
theorem wPowModU_nhs {U : ℕ} (dst a e m : Fin U) : NoHighScratch 9 (wPowModU dst a e m) := by
  intro i hi
  have h0 : sL i ≠ (sL 0 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h1 : sL i ≠ (sL 1 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h2 : sL i ≠ (sL 2 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h3 : sL i ≠ (sL 3 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h4 : sL i ≠ (sL 4 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h5 : sL i ≠ (sL 5 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h6 : sL i ≠ (sL 6 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h7 : sL i ≠ (sL 7 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h8 : sL i ≠ (sL 8 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  simp [wPowModU, WProg.writes, h0.symm, h8.symm,
    wCopyRaw_writes_ne h6 (sL_ne_uL i a) h1, wCopyRaw_writes_ne h7 (sL_ne_uL i m) h1,
    wCopyRaw_writes_ne h8 (sL_ne_uL i e) h1, wCopyRaw_writes_ne h2 h7 h1,
    wCopyRaw_writes_ne h2 h6 h1, wMulS_writes_ge4 h0 h1 h2 h3,
    wDivModS_writes_ge6 true h0 h1 h2 h3 h4 h5, wCopyRaw_writes_ne (sL_ne_uL i dst) h0 h1]

/-- Exact specification of `wPowModU dst a e m` for positive modulus `0 < regs (uL m)`. -/
theorem wPowModU_runs {U : ℕ} (dst a e m : Fin U) (w : List Bool) (ip : ℕ)
    (regs : Fin (U + 12) → ℕ) (hm : 0 < regs (uL m)) :
    let va := regs (uL a); let ve := regs (uL e); let vm := regs (uL m)
    WRuns (wPowModU dst a e m) w ip regs true ip (UserUpd regs dst ((va ^ ve) % vm))
      (70 * (ve + 1) * (vm * (va + 1) + vm + 2) ^ 2 + 60)
      (max (maxRegVal regs) (vm * (va + 1) + 1)) := by
  intro va ve vm; let K := max (maxRegVal regs) (vm * (va + 1) + 1)
  have hK0 : maxRegVal regs ≤ K := le_max_left _ _
  let B := (vm * (va + 1) + vm + 2) ^ 2
  have hvm1 : 1 ≤ vm := hm
  have hB1 : vm * (va + 1) + vm + 2 ≤ B := by dsimp [B]; nlinarith
  have hB2 : 4 ≤ B := by
    have h2 : 2 ≤ vm * (va + 1) + vm + 2 := by omega
    have h4 := Nat.mul_le_mul h2 h2
    rw [show (2 : ℕ) * 2 = 4 by rfl, ← sq] at h4; exact h4
  have hB3 : 26 * (1 + 1) * (1 + vm + 1) ≤ 26 * B := by
    have h1 : 1 + 1 ≤ vm * (va + 1) + vm + 2 := by omega
    have h2 : 1 + vm + 1 ≤ vm * (va + 1) + vm + 2 := by omega
    have h3 := Nat.mul_le_mul h1 h2
    rw [← sq] at h3; change _ ≤ B at h3
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 26 h3
  have hTotB : 70 * (ve * B + B) + 60 = 70 * (ve + 1) * (vm * (va + 1) + vm + 2) ^ 2 + 60 := by
    dsimp [B]; ring
  have hveB : ve ≤ ve * B := Nat.le_mul_of_pos_right ve (by omega)
  have hvaB : va ≤ B := by
    have : va ≤ vm * (va + 1) := by nlinarith
    omega
  rw [← hTotB]
  unfold wPowModU
  have s1 := wCopyRaw_runs_le (sL_ne_uL 6 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1) w ip regs hK0
  refine WRuns.seq_cut s1 (7 * B + 5) (by omega) (by omega) fun r1 hr1 h1K => ?_
  have s2 := wCopyRaw_runs_le (sL_ne_uL 7 m) (sL_ne_sL (by decide)) (uL_ne_sL m 1) w ip r1 h1K
  refine WRuns.seq_cut s2 (7 * B + 5) (by rw [hr1]; simp [vm]; omega) (by omega) fun r2 hr2 h2K => ?_
  have s3 := wCopyRaw_runs_le (sL_ne_uL 8 e) (sL_ne_sL (by decide)) (uL_ne_sL e 1) w ip r2 h2K
  refine WRuns.seq_cut s3 (7 * (ve * B) + 5) (by rw [hr2, hr1]; simp [ve]; omega) (by omega) fun r3 hr3 h3K => ?_
  have s4 := wSetZero_runs_le (sL 0) w ip r3 h3K
  refine WRuns.seq_cut s4 1 le_rfl (by omega) fun r4 hr4 h4K => ?_
  have s5 := wInc_runs_le (sL 0) w ip r4 h4K (by
    rw [hr4]; simp only [Function.update_self]; exact le_trans (by omega) (le_max_right _ _))
  refine WRuns.seq_cut s5 1 le_rfl (by omega) fun r5 hr5 h5K => ?_
  have hr5_6 : r5 (sL 6) = va := by
    rw [hr5, hr4, hr3, hr2, hr1]; simp [va, sL_ne_sL (by decide : (6 : Fin 12) ≠ 0),
      sL_ne_sL (by decide : (6 : Fin 12) ≠ 1), sL_ne_sL (by decide : (6 : Fin 12) ≠ 7),
      sL_ne_sL (by decide : (6 : Fin 12) ≠ 8)]
  have hr5_7 : r5 (sL 7) = vm := by
    rw [hr5, hr4, hr3, hr2, hr1]; simp [vm, sL_ne_sL (by decide : (7 : Fin 12) ≠ 0),
      sL_ne_sL (by decide : (7 : Fin 12) ≠ 1), sL_ne_sL (by decide : (7 : Fin 12) ≠ 8)]
  have hr5_8 : r5 (sL 8) = ve := by
    rw [hr5, hr4, hr3, hr2, hr1]; simp [ve, sL_ne_sL (by decide : (8 : Fin 12) ≠ 0),
      sL_ne_sL (by decide : (8 : Fin 12) ≠ 1)]
  have hr5u : UserPreserved regs r5 := fun u => by rw [hr5, hr4, hr3, hr2, hr1]; simp
  have s6 := wCopyRaw_runs_le (sL_ne 2 7) (sL_ne 2 1) (sL_ne 7 1) w ip r5 h5K
  refine WRuns.seq_cut s6 (7 * B + 5) (by rw [hr5_7]; omega) (by omega) fun r6 hr6 h6K => ?_
  have hr6_0 : r6 (sL 0) = 1 := by
    rw [hr6, hr5, hr4]; simp [sL_ne_sL (by decide : (0 : Fin 12) ≠ 1), sL_ne_sL (by decide : (0 : Fin 12) ≠ 2)]
  have hr6_2 : r6 (sL 2) = vm := by rw [hr6]; simp [hr5_7, sL_ne_sL (by decide : (2 : Fin 12) ≠ 1)]
  have hr6_6 : r6 (sL 6) = va := by
    rw [hr6]; simp [hr5_6, sL_ne_sL (by decide : (6 : Fin 12) ≠ 1), sL_ne_sL (by decide : (6 : Fin 12) ≠ 2)]
  have hr6_7 : r6 (sL 7) = vm := by
    rw [hr6]; simp [hr5_7, sL_ne_sL (by decide : (7 : Fin 12) ≠ 1), sL_ne_sL (by decide : (7 : Fin 12) ≠ 2)]
  have hr6_8 : r6 (sL 8) = ve := by
    rw [hr6]; simp [hr5_8, sL_ne_sL (by decide : (8 : Fin 12) ≠ 1), sL_ne_sL (by decide : (8 : Fin 12) ≠ 2)]
  have hr6u : UserPreserved regs r6 := fun u => by rw [hr6]; simp [hr5u u]
  have s7 := wDivModS_runs true w ip r6 h6K
  refine WRuns.seq_cut s7 (26 * B) (by rw [hr6_0, hr6_2]; omega) (by omega) fun r7 ⟨hr7_0, hr7u, hr7h⟩ h7K => ?_
  rw [hr6_0, hr6_2] at hr7_0; simp only [↓reduceIte] at hr7_0
  have hr7_6 : r7 (sL 6) = va := (hr7h 6 (by decide)).trans hr6_6
  have hr7_7 : r7 (sL 7) = vm := (hr7h 7 (by decide)).trans hr6_7
  have hr7_8 : r7 (sL 8) = ve := (hr7h 8 (by decide)).trans hr6_8
  have hr7u' : UserPreserved regs r7 := fun u => (hr7u u).trans (hr6u u)
  let body : WProg (U + 12) :=
    wCopyRaw (sL 2) (sL 6) (sL 1) ;; wMulS ;; wCopyRaw (sL 2) (sL 7) (sL 1) ;; wDivModS true
  have hnw8 : body.writes (sL 8) = false := by
    simp [body, WProg.writes]
  let Inv (i : ℕ) (cur : Fin (U + 12) → ℕ) : Prop :=
    cur (sL 0) = (va ^ i) % vm ∧ cur (sL 6) = va ∧ cur (sL 7) = vm ∧ UserPreserved regs cur
  have hL := WRuns.loopDec_shortCircuit (rCnt := sL 8) (body := body) hnw8
    (fun _ => true) (fun _ => ip) Inv (S_body := 56 * B) (K := K) rfl
    ⟨by simpa using hr7_0, hr7_6, hr7_7, hr7u'⟩ h7K
    (fun i cur hilt _ _ hcurK ⟨hc0, hc6, hc7, hcu⟩ => by
      rw [hr7_8] at hilt ⊢
      set d0 := Function.update cur (sL 8) (ve - 1 - i)
      have hd0K : maxRegVal d0 ≤ K := maxRegVal_update_le_of_le hcurK (sL 8)
        (le_trans (by omega : ve - 1 - i ≤ ve) (le_trans (regs_le_maxRegVal regs (uL e)) hK0))
      have hd0_0 : d0 (sL 0) = (va ^ i) % vm := by simp [d0, hc0, sL_ne_sL (by decide : (0 : Fin 12) ≠ 8)]
      have hd0_6 : d0 (sL 6) = va := by simp [d0, hc6, sL_ne_sL (by decide : (6 : Fin 12) ≠ 8)]
      have hd0_7 : d0 (sL 7) = vm := by simp [d0, hc7, sL_ne_sL (by decide : (7 : Fin 12) ≠ 8)]
      have hd0u : UserPreserved regs d0 := fun u => by simp [d0, hcu u]
      dsimp only [body]
      have b1 := wCopyRaw_runs_le (sL_ne 2 6) (sL_ne 2 1) (sL_ne 6 1) w ip d0 hd0K
      refine WRuns.seq_cut b1 (7 * B + 5) (by rw [hd0_6]; omega) (by omega) fun d1 hd1 h1dK => ?_
      have hd1_0 : d1 (sL 0) = (va ^ i) % vm := by
        rw [hd1]; simp [hd0_0, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1), sL_ne_sL (by decide : (0 : Fin 12) ≠ 2)]
      have hd1_2 : d1 (sL 2) = va := by rw [hd1]; simp [hd0_6, sL_ne_sL (by decide : (2 : Fin 12) ≠ 1)]
      have hd1_6 : d1 (sL 6) = va := by
        rw [hd1]; simp [hd0_6, sL_ne_sL (by decide : (6 : Fin 12) ≠ 1), sL_ne_sL (by decide : (6 : Fin 12) ≠ 2)]
      have hd1_7 : d1 (sL 7) = vm := by
        rw [hd1]; simp [hd0_7, sL_ne_sL (by decide : (7 : Fin 12) ≠ 1), sL_ne_sL (by decide : (7 : Fin 12) ≠ 2)]
      have hd1u : UserPreserved regs d1 := fun u => by rw [hd1]; simp [hd0u u]
      have hprod_le : (va ^ i) % vm * va ≤ vm * va := Nat.mul_le_mul_right va (le_of_lt (Nat.mod_lt _ hm))
      have hmv : vm * va ≤ vm * (va + 1) := Nat.mul_le_mul_left vm (Nat.le_succ va)
      have hva1 : va + 1 ≤ vm * (va + 1) := Nat.le_mul_of_pos_left (va + 1) hm
      have hbm : 14 * (va ^ i % vm + 1) * (va + 1) ≤ 14 * B := by
        have hlt : va ^ i % vm ≤ vm := le_of_lt (Nat.mod_lt _ hm)
        have h1 : va ^ i % vm + 1 ≤ vm * (va + 1) + vm + 2 := by omega
        have h2 : va + 1 ≤ vm * (va + 1) + vm + 2 := by omega
        have h3 := Nat.mul_le_mul h1 h2
        rw [← sq] at h3; change _ ≤ B at h3
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 14 h3
      have hbm2 : 26 * (va ^ i % vm * va + 1) * (va ^ i % vm * va + vm + 1) ≤ 26 * B := by
        have h1 : va ^ i % vm * va + 1 ≤ vm * (va + 1) + vm + 2 := by omega
        have h2 : va ^ i % vm * va + vm + 1 ≤ vm * (va + 1) + vm + 2 := by omega
        have h3 := Nat.mul_le_mul h1 h2
        rw [← sq] at h3; change _ ≤ B at h3
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 26 h3
      have b2 := wMulS_runs w ip d1 h1dK
        (by rw [hd1_0, hd1_2]; exact le_trans hprod_le (le_trans (by omega) (le_max_right _ _)))
      refine WRuns.seq_cut b2 (14 * B) (by rw [hd1_0, hd1_2]; omega) (by omega) fun d2 ⟨hd2_0, hd2u, hd2h⟩ h2dK => ?_
      rw [hd1_0, hd1_2] at hd2_0
      have hd2_6 : d2 (sL 6) = va := (hd2h 6 (by decide)).trans hd1_6
      have hd2_7 : d2 (sL 7) = vm := (hd2h 7 (by decide)).trans hd1_7
      have b3 := wCopyRaw_runs_le (sL_ne 2 7) (sL_ne 2 1) (sL_ne 7 1) w ip d2 h2dK
      refine WRuns.seq_cut b3 (7 * B + 5) (by rw [hd2_7]; omega) (by omega) fun d3 hd3 h3dK => ?_
      have hd3_0 : d3 (sL 0) = (va ^ i) % vm * va := by
        rw [hd3]; simp [hd2_0, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1), sL_ne_sL (by decide : (0 : Fin 12) ≠ 2)]
      have hd3_2 : d3 (sL 2) = vm := by rw [hd3]; simp [hd2_7, sL_ne_sL (by decide : (2 : Fin 12) ≠ 1)]
      have hd3_6 : d3 (sL 6) = va := by
        rw [hd3]; simp [hd2_6, sL_ne_sL (by decide : (6 : Fin 12) ≠ 1), sL_ne_sL (by decide : (6 : Fin 12) ≠ 2)]
      have hd3_7 : d3 (sL 7) = vm := by
        rw [hd3]; simp [hd2_7, sL_ne_sL (by decide : (7 : Fin 12) ≠ 1), sL_ne_sL (by decide : (7 : Fin 12) ≠ 2)]
      have hd3u : UserPreserved regs d3 := fun u => by rw [hd3]; simp [hd2u u, hd1u u]
      exact (wDivModS_runs true w ip d3 h3dK).mono (fun d4 ⟨hd4_0, hd4u, hd4h⟩ =>
        ⟨by simp only [↓reduceIte] at hd4_0; rw [hd4_0, hd3_0, hd3_2, Nat.mod_mul_mod, ← pow_succ],
         (hd4h 6 (by decide)).trans hd3_6, (hd4h 7 (by decide)).trans hd3_7,
         fun u => (hd4u u).trans (hd3u u)⟩)
        (by rw [hd3_0, hd3_2]; omega) le_rfl)
  dsimp only at hL
  rw [hr7_8, show (List.range ve).all (fun _ => true) = true by simp] at hL
  refine WRuns.seq_cut hL (58 * (ve * B) + 1)
    (by have : ve * (56 * B + 2) = 56 * (ve * B) + 2 * ve := (by ring); omega) (by omega)
    fun r8 ⟨⟨hr8_0, _, _, hr8u⟩, _⟩ h8K => ?_
  have hout_le : (va ^ ve) % vm ≤ vm := le_of_lt (Nat.mod_lt _ hm)
  exact (wCopyRaw_runs_le (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide)) w ip r8 h8K).mono
    (fun r9 hr9 u => by
      rw [hr9, hr8_0]; by_cases hu : u = dst
      · subst hu; simp
      · simp [Function.update, uL_injective.ne hu, hu, hr8u u])
    (by rw [hr8_0]; omega) le_rfl

/-- Aliasing-safe ceiling base-2 logarithm `dst := Nat.clog 2 a` (`NoHighScratch 6`). -/
def wClog2U {U : ℕ} (dst a : Fin U) : WProg (U + 12) :=
  wCopyRaw (sL 2) (uL a) (sL 1) ;;
  .setZero (sL 0) ;;
  .setZero (sL 3) ;; .inc (sL 3) ;;
  wCopyRaw (sL 4) (sL 2) (sL 1) ;;
  .loopDec (sL 4)
    (wCopyRaw (sL 5) (sL 2) (sL 1) ;; wSubFromRaw (sL 5) (sL 3) (sL 1) ;;
     .ifDec (sL 5) .skip (wCopyRaw (sL 5) (sL 3) (sL 1) ;; wAddToRaw (sL 3) (sL 5) (sL 1) ;; .inc (sL 0))) ;;
  wCopyRaw (uL dst) (sL 0) (sL 1)

/-- `wClog2U` is always well-formed. -/
theorem wClog2U_wf {U : ℕ} (dst a : Fin U) : (wClog2U dst a).WF = true := by
  simp [wClog2U, WProg.WF, WProg.writes,
    wCopyRaw_wf (sL_ne_uL 2 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1),
    wCopyRaw_wf (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide)),
    sL_ne_sL (by decide : (5 : Fin 12) ≠ 4), sL_ne_sL (by decide : (0 : Fin 12) ≠ 4)]

/-- `wClog2U` satisfies `NoHighScratch 6`. -/
theorem wClog2U_nhs {U : ℕ} (dst a : Fin U) : NoHighScratch 6 (wClog2U dst a) := by
  intro i hi
  have h0 : sL i ≠ (sL 0 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h1 : sL i ≠ (sL 1 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h2 : sL i ≠ (sL 2 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h3 : sL i ≠ (sL 3 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h4 : sL i ≠ (sL 4 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h5 : sL i ≠ (sL 5 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  simp [wClog2U, WProg.writes, h0.symm, h3.symm, h4.symm, h5.symm,
    wCopyRaw_writes_ne h2 (sL_ne_uL i a) h1, wCopyRaw_writes_ne h4 h2 h1,
    wCopyRaw_writes_ne h5 h2 h1, wCopyRaw_writes_ne h5 h3 h1,
    wSubFromRaw_writes_ne h5 h3 h1, wAddToRaw_writes_ne h3 h5 h1,
    wCopyRaw_writes_ne (sL_ne_uL i dst) h0 h1]

/-- Exact specification of `wClog2U dst a`. -/
theorem wClog2U_runs {U : ℕ} (dst a : Fin U) (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ) :
    let va := regs (uL a)
    WRuns (wClog2U dst a) w ip regs true ip (UserUpd regs dst (Nat.clog 2 va))
      (70 * (va + 1) ^ 2 + 30) (max (maxRegVal regs) (2 * va + 1)) := by
  intro va; let K := max (maxRegVal regs) (2 * va + 1)
  have hK0 : maxRegVal regs ≤ K := le_max_left _ _
  let Q := (va + 1) ^ 2
  have hQ1 : va + 1 ≤ Q := by dsimp [Q]; nlinarith
  have hQ2 : 2 * va + 1 ≤ Q := by dsimp [Q]; nlinarith
  have hTotQ : 70 * Q + 30 = 70 * (va + 1) ^ 2 + 30 := rfl
  rw [← hTotQ]
  unfold wClog2U
  have s1 := wCopyRaw_runs_le (sL_ne_uL 2 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1) w ip regs hK0
  refine WRuns.seq_cut s1 (7 * va + 5) le_rfl (by omega) fun r1 hr1 h1K => ?_
  have s2 := wSetZero_runs_le (sL 0) w ip r1 h1K
  refine WRuns.seq_sub s2 (by omega) fun r2 hr2 h2K => ?_
  have s3 := wSetZero_runs_le (sL 3) w ip r2 h2K
  refine WRuns.seq_sub s3 (by omega) fun r3 hr3 h3K => ?_
  have s4 := wInc_runs_le (sL 3) w ip r3 h3K (by
    rw [hr3]; simp only [Function.update_self]; exact le_trans (by omega) (le_max_right _ _))
  refine WRuns.seq_sub s4 (by omega) fun r4 hr4 h4K => ?_
  have hr4_2 : r4 (sL 2) = va := by
    rw [hr4, hr3, hr2, hr1]; simp [va, sL_ne_sL (by decide : (2 : Fin 12) ≠ 3),
      sL_ne_sL (by decide : (2 : Fin 12) ≠ 0), sL_ne_sL (by decide : (2 : Fin 12) ≠ 1)]
  have s5 := wCopyRaw_runs_le (sL_ne 4 2) (sL_ne 4 1) (sL_ne 2 1) w ip r4 h4K
  refine WRuns.seq_cut s5 (7 * va + 5) (by rw [hr4_2]) (by omega) fun r5 hr5 h5K => ?_
  have hr5_0 : r5 (sL 0) = 0 := by
    rw [hr5, hr4, hr3, hr2]; simp [sL_ne_sL (by decide : (0 : Fin 12) ≠ 1),
      sL_ne_sL (by decide : (0 : Fin 12) ≠ 4), sL_ne_sL (by decide : (0 : Fin 12) ≠ 3)]
  have hr5_2 : r5 (sL 2) = va := by
    rw [hr5]; simp [hr4_2, sL_ne_sL (by decide : (2 : Fin 12) ≠ 1), sL_ne_sL (by decide : (2 : Fin 12) ≠ 4)]
  have hr5_3 : r5 (sL 3) = 1 := by
    rw [hr5, hr4, hr3]; simp [sL_ne_sL (by decide : (3 : Fin 12) ≠ 1), sL_ne_sL (by decide : (3 : Fin 12) ≠ 4)]
  have hr5_4 : r5 (sL 4) = va := by rw [hr5]; simp [hr4_2, sL_ne_sL (by decide : (4 : Fin 12) ≠ 1)]
  have hr5u : UserPreserved regs r5 := fun u => by rw [hr5, hr4, hr3, hr2, hr1]; simp
  let body : WProg (U + 12) :=
    wCopyRaw (sL 5) (sL 2) (sL 1) ;; wSubFromRaw (sL 5) (sL 3) (sL 1) ;;
    .ifDec (sL 5) .skip (wCopyRaw (sL 5) (sL 3) (sL 1) ;; wAddToRaw (sL 3) (sL 5) (sL 1) ;; .inc (sL 0))
  have hnw4 : body.writes (sL 4) = false := by
    simp [body, WProg.writes, sL_ne_sL (by decide : (5 : Fin 12) ≠ 4),
      sL_ne_sL (by decide : (0 : Fin 12) ≠ 4)]
  let Inv (i : ℕ) (cur : Fin (U + 12) → ℕ) : Prop :=
    cur (sL 2) = va ∧ cur (sL 3) = 2 ^ (cur (sL 0)) ∧
    (cur (sL 0) = 0 ∨ 2 ^ (cur (sL 0) - 1) < va) ∧
    (va ≤ cur (sL 3) ∨ va ≤ (va - i) + cur (sL 3)) ∧ UserPreserved regs cur
  have hL := WRuns.loopDec_shortCircuit (rCnt := sL 4) (body := body) hnw4
    (fun _ => true) (fun _ => ip) Inv (S_body := 55 * (va + 1) + 25) (K := K) rfl
    ⟨hr5_2, by rw [hr5_3, hr5_0]; simp, Or.inl hr5_0, Or.inr (by rw [hr5_3]; omega), hr5u⟩ h5K
    (fun i cur hilt _ _ hcurK ⟨hc2, hc3, hlow, hprog, hcu⟩ => by
      rw [hr5_4] at hilt ⊢
      have hpw_le : cur (sL 3) ≤ 2 * va + 1 := by
        rcases hlow with h0 | hlt
        · rw [hc3, h0]; simp
        · by_cases h0 : cur (sL 0) = 0
          · rw [hc3, h0]; simp
          · have hpos : 0 < cur (sL 0) := Nat.pos_of_ne_zero h0
            have : 2 ^ (cur (sL 0)) = 2 * 2 ^ (cur (sL 0) - 1) := by
              conv_lhs => rw [show cur (sL 0) = (cur (sL 0) - 1) + 1 by omega, pow_succ']
            rw [hc3, this]; omega
      set d0 := Function.update cur (sL 4) (va - 1 - i)
      have hd0K : maxRegVal d0 ≤ K := maxRegVal_update_le_of_le hcurK (sL 4) (by omega)
      have hd0_2 : d0 (sL 2) = va := by simp [d0, hc2, sL_ne_sL (by decide : (2 : Fin 12) ≠ 4)]
      dsimp only [body]
      have b1 := wCopyRaw_runs_le (sL_ne 5 2) (sL_ne 5 1) (sL_ne 2 1) w ip d0 hd0K
      refine WRuns.seq_cut b1 (7 * va + 5) (by rw [hd0_2]) (by omega) fun d1 hd1 h1dK => ?_
      have hd1_3 : d1 (sL 3) = cur (sL 3) := by
        rw [hd1]; simp [d0, sL_ne_sL (by decide : (3 : Fin 12) ≠ 1),
          sL_ne_sL (by decide : (3 : Fin 12) ≠ 5), sL_ne_sL (by decide : (3 : Fin 12) ≠ 4)]
      have b2 := (wSubFromRaw_runs (sL_ne 5 3) (sL_ne 5 1) (sL_ne 3 1) w ip d1).mono (fun _ h => h) le_rfl h1dK
      refine WRuns.seq_cut b2 (16 * va + 12) (by rw [hd1_3]; omega) (by omega) fun d2 hd2 h2dK => ?_
      have hd2_0 : d2 (sL 0) = cur (sL 0) := by
        rw [hd2, hd1]; simp [d0, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1),
          sL_ne_sL (by decide : (0 : Fin 12) ≠ 5), sL_ne_sL (by decide : (0 : Fin 12) ≠ 4)]
      have hd2_2 : d2 (sL 2) = va := by
        rw [hd2, hd1]; simp [hd0_2, sL_ne_sL (by decide : (2 : Fin 12) ≠ 1), sL_ne_sL (by decide : (2 : Fin 12) ≠ 5)]
      have hd2_3 : d2 (sL 3) = cur (sL 3) := by
        rw [hd2]; simp [hd1_3, sL_ne_sL (by decide : (3 : Fin 12) ≠ 1), sL_ne_sL (by decide : (3 : Fin 12) ≠ 5)]
      have hd1_5 : d1 (sL 5) = va := by
        rw [hd1]; simp [hd0_2, sL_ne_sL (by decide : (5 : Fin 12) ≠ 1)]
      have hd2_5 : d2 (sL 5) = va - cur (sL 3) := by
        rw [hd2]; simp [hd1_5, hd1_3, sL_ne_sL (by decide : (5 : Fin 12) ≠ 1)]
      have hd2u : UserPreserved regs d2 := fun u => by rw [hd2, hd1]; simp [d0, hcu u]
      refine (wIfDec_runs_le (sL 5) _ _ w ip d2 (S_Z := 0) (S_P := 28 * va + 24) h2dK (fun hge => ?_)
        (fun hlt_nz => ?_)).mono
        (fun _ h => h) (by omega) le_rfl
      · exact ⟨rfl, fun _ => rfl, fun _ =>
          ⟨hd2_2, by dsimp only [WProg.eval]; rw [hd2_3, hd2_0, hc3],
           by dsimp only [WProg.eval]; rw [hd2_0]; exact hlow,
           Or.inl (by dsimp only [WProg.eval]; rw [hd2_3]; omega), hd2u⟩, Nat.zero_le _, h2dK⟩
      · have hpw_lt : cur (sL 3) < va := by omega
        have hpw_pos : 1 ≤ cur (sL 3) := by rw [hc3]; exact Nat.one_le_two_pow
        set e0 := Function.update d2 (sL 5) (d2 (sL 5) - 1)
        have he0K : maxRegVal e0 ≤ K := maxRegVal_update_le_of_le h2dK (sL 5) (by omega)
        have c1 := wCopyRaw_runs_le (sL_ne 5 3) (sL_ne 5 1) (sL_ne 3 1) w ip e0 he0K
        refine WRuns.seq_cut c1 (14 * va + 12) (by simp [e0, hd2_3, sL_ne_sL (by decide : (3 : Fin 12) ≠ 5)]; omega)
          (by omega) fun e1 he1 he1K => ?_
        have he1_3 : e1 (sL 3) = cur (sL 3) := by
          rw [he1]; simp [e0, hd2_3, sL_ne_sL (by decide : (3 : Fin 12) ≠ 1), sL_ne_sL (by decide : (3 : Fin 12) ≠ 5)]
        have he1_5 : e1 (sL 5) = cur (sL 3) := by
          rw [he1]; simp [e0, hd2_3, sL_ne_sL (by decide : (5 : Fin 12) ≠ 1), sL_ne_sL (by decide : (3 : Fin 12) ≠ 5)]
        have c2 := (wAddToRaw_runs (sL_ne 3 5) (sL_ne 3 1) (sL_ne 5 1) w ip e1).mono (fun _ h => h) le_rfl
          (max_le he1K (by
            rw [he1_3, he1_5]
            exact le_trans (by omega : cur (sL 3) + cur (sL 3) ≤ 2 * va + 1) (le_max_right _ _)))
        refine WRuns.seq_cut c2 (14 * va + 11) (by rw [he1_5]; omega) (by omega) fun e2 he2 he2K => ?_
        have hc0_lt : cur (sL 0) < va := lt_trans Nat.lt_two_pow_self (hc3 ▸ hpw_lt)
        exact (wInc_runs_le (sL 0) w ip e2 he2K (by
          rw [he2, he1]; simp [e0, hd2_0, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1),
            sL_ne_sL (by decide : (0 : Fin 12) ≠ 3), sL_ne_sL (by decide : (0 : Fin 12) ≠ 5)]
          exact le_trans (by omega : cur (sL 0) + 1 ≤ 2 * va + 1) (le_max_right _ _))).mono
          (fun e3 he3 => by
            rw [he3, he2]
            have he1_0 : e1 (sL 0) = cur (sL 0) := by
              rw [he1]; simp [e0, hd2_0, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1),
                sL_ne_sL (by decide : (0 : Fin 12) ≠ 5)]
            refine ⟨by rw [he1]; simp [e0, hd2_2, sL_ne_sL (by decide : (2 : Fin 12) ≠ 0),
                sL_ne_sL (by decide : (2 : Fin 12) ≠ 1), sL_ne_sL (by decide : (2 : Fin 12) ≠ 3),
                sL_ne_sL (by decide : (2 : Fin 12) ≠ 5)],
              ?_, Or.inr ?_, ?_, fun u => by rw [he1]; simp [e0, hd2u u]⟩
            · simp only [Function.update_self, Function.update_of_ne,
                sL_ne_sL (by decide : (0 : Fin 12) ≠ 1), sL_ne_sL (by decide : (0 : Fin 12) ≠ 3),
                sL_ne_sL (by decide : (3 : Fin 12) ≠ 0), sL_ne_sL (by decide : (3 : Fin 12) ≠ 1),
                ne_eq, not_false_eq_true]
              rw [he1_3, he1_5, he1_0, hc3, pow_succ']; omega
            · simp [he1_0, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1),
                sL_ne_sL (by decide : (0 : Fin 12) ≠ 3)]
              rwa [← hc3]
            · simp [he1_3, he1_5, sL_ne_sL (by decide : (3 : Fin 12) ≠ 0),
                sL_ne_sL (by decide : (3 : Fin 12) ≠ 1)]
              rcases hprog with h | h
              · exact Or.inl (by omega)
              · exact Or.inr (by omega))
          (by omega) le_rfl)
  dsimp only at hL
  rw [hr5_4, show (List.range va).all (fun _ => true) = true by simp] at hL
  have hL_le : va * (55 * (va + 1) + 25 + 2) + 1 ≤ 55 * Q + 1 := by dsimp [Q]; nlinarith
  refine WRuns.seq_cut hL (55 * Q + 1) hL_le (by omega) fun r6 ⟨⟨_, hpow6, hlow6, hprog6, hr6u⟩, _⟩ h6K => ?_
  have hcl_eq : r6 (sL 0) = Nat.clog 2 va := by
    have hale : va ≤ 2 ^ (r6 (sL 0)) := by
      rw [← hpow6]
      rcases hprog6 with h | h
      · exact h
      · omega
    have hle : r6 (sL 0) ≤ Nat.clog 2 va := by
      rcases hlow6 with h0 | hlt
      · omega
      · by_contra hgt
        have h2 := le_trans (Nat.le_pow_clog Nat.one_lt_two va)
          (Nat.pow_le_pow_right (by decide) (show Nat.clog 2 va ≤ r6 (sL 0) - 1 by omega))
        omega
    exact le_antisymm hle (Nat.clog_le_of_le_pow hale)
  exact (wCopyRaw_runs_le (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide)) w ip r6 h6K).mono
    (fun r7 hr7 u => by
      rw [hr7, hcl_eq]; by_cases hu : u = dst
      · subst hu; simp
      · simp [Function.update, uL_injective.ne hu, hu, hr6u u])
    (by rw [hcl_eq]; have := clog_two_le_self va; omega) le_rfl

/-- Canonical least prime at least `max 2 m` (guaranteed in `[max 2 m, 2 * max 2 m]` by Bertrand's
postulate). -/
noncomputable def firstPrimeGe (m : ℕ) : ℕ :=
  have hex : ∃ p, max 2 m ≤ p ∧ Nat.Prime p := by
    obtain ⟨p, hp, hgt, _⟩ := Nat.exists_prime_lt_and_le_two_mul (max 2 m) (by omega)
    exact ⟨p, le_of_lt hgt, hp⟩
  Nat.find hex

/-- Exact Bertrand bounds and minimality of `firstPrimeGe m`. -/
theorem firstPrimeGe_spec (m : ℕ) :
    max 2 m ≤ firstPrimeGe m ∧ Nat.Prime (firstPrimeGe m) ∧ firstPrimeGe m ≤ 2 * max 2 m ∧
    ∀ c, max 2 m ≤ c → c < firstPrimeGe m → ¬ Nat.Prime c := by
  have hex : ∃ p, max 2 m ≤ p ∧ Nat.Prime p := by
    obtain ⟨p, hp, hgt, _⟩ := Nat.exists_prime_lt_and_le_two_mul (max 2 m) (by omega)
    exact ⟨p, le_of_lt hgt, hp⟩
  obtain ⟨pB, hpB, hgtB, hleB⟩ := Nat.exists_prime_lt_and_le_two_mul (max 2 m) (by omega)
  exact ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2,
    le_trans (Nat.find_min' hex ⟨le_of_lt hgtB, hpB⟩) hleB,
    fun c hge hlt hpr => Nat.find_min hex hlt ⟨hge, hpr⟩⟩

private theorem prime_iff_no_mod_zero {c : ℕ} (hc : 2 ≤ c) :
    Nat.Prime c ↔ ∀ d, 2 ≤ d → d < c → c % d ≠ 0 := by
  rw [Nat.prime_def_lt']
  exact ⟨fun ⟨_, h⟩ d h1 h2 hm => h d h1 h2 (Nat.dvd_of_mod_eq_zero hm),
    fun h => ⟨hc, fun d h1 h2 hd => h d h1 h2 (Nat.mod_eq_zero_of_dvd hd)⟩⟩

/-- Aliasing-safe least-prime computation `dst := firstPrimeGe low` via bounded trial division over
`[max 2 low, 2 * max 2 low]` (`sL 6 = isP`, `sL 7 = cand`, `sL 8 = foundRes`, `sL 9 = outCnt`,
`sL 10 = inCnt`, `sL 11 = div`, all untouched by `wDivModS true`). -/
def wFirstPrimeGeU {U : ℕ} (dst low : Fin U) : WProg (U + 12) :=
  wCopyRaw (sL 7) (uL low) (sL 1) ;;
  .ifDec (sL 7) (.setZero (sL 7) ;; .inc (sL 7) ;; .inc (sL 7))
    (.ifDec (sL 7) (.setZero (sL 7) ;; .inc (sL 7) ;; .inc (sL 7)) (.inc (sL 7) ;; .inc (sL 7))) ;;
  .setZero (sL 8) ;;
  wCopyRaw (sL 9) (sL 7) (sL 1) ;; .inc (sL 9) ;;
  .loopDec (sL 9)
    (.ifDec (sL 8)
      (.setZero (sL 6) ;; .inc (sL 6) ;;
       .setZero (sL 11) ;; .inc (sL 11) ;; .inc (sL 11) ;;
       wCopyRaw (sL 10) (sL 7) (sL 1) ;; wPred (sL 10) ;; wPred (sL 10) ;;
       .loopDec (sL 10)
         (wCopyRaw (sL 0) (sL 7) (sL 1) ;; wCopyRaw (sL 2) (sL 11) (sL 1) ;;
          wDivModS true ;; .ifDec (sL 0) (.setZero (sL 6)) .skip ;; .inc (sL 11)) ;;
       .ifDec (sL 6) .skip (wAddToRaw (sL 8) (sL 7) (sL 1)) ;;
       .inc (sL 7))
      (.inc (sL 8) ;; .inc (sL 7))) ;;
  wCopyRaw (uL dst) (sL 8) (sL 1)

/-- `wFirstPrimeGeU` is always well-formed. -/
theorem wFirstPrimeGeU_wf {U : ℕ} (dst low : Fin U) : (wFirstPrimeGeU dst low).WF = true := by
  simp [wFirstPrimeGeU, WProg.WF, WProg.writes, wDivModS_wf, wPred_wf,
    wCopyRaw_wf (sL_ne_uL 7 low) (sL_ne_sL (by decide)) (uL_ne_sL low 1),
    wCopyRaw_wf (uL_ne_sL dst 8) (uL_ne_sL dst 1) (sL_ne_sL (by decide)),
    
    sL_ne_sL (by decide : (0 : Fin 12) ≠ 10), sL_ne_sL (by decide : (6 : Fin 12) ≠ 10),
    sL_ne_sL (by decide : (11 : Fin 12) ≠ 10), sL_ne_sL (by decide : (8 : Fin 12) ≠ 9),
    sL_ne_sL (by decide : (6 : Fin 12) ≠ 9), sL_ne_sL (by decide : (11 : Fin 12) ≠ 9),
    sL_ne_sL (by decide : (10 : Fin 12) ≠ 9), sL_ne_sL (by decide : (0 : Fin 12) ≠ 9),
    sL_ne_sL (by decide : (7 : Fin 12) ≠ 9)]

open Classical in
private theorem wFirstPrimeGeU_trialDiv_runs {U : ℕ} (w : List Bool) (ip N cand K : ℕ)
    (regs u8 : Fin (U + 12) → ℕ)
    (hN2 : 2 ≤ N) (hcand_le : cand ≤ 2 * N) (hcand_ge2 : 2 ≤ cand) (hNK : 2 * N + 2 ≤ K)
    (hu8K : maxRegVal u8 ≤ K)
    (hu8_6 : u8 (sL 6) = 1) (hu8_7 : u8 (sL 7) = cand) (hu8_8 : u8 (sL 8) = 0)
    (hu8_10 : u8 (sL 10) = cand - 2) (hu8_11 : u8 (sL 11) = 2)
    (hu8u : UserPreserved regs u8) :
    let B2 := (2 * N + 3) ^ 2
    let inBody : WProg (U + 12) :=
      wCopyRaw (sL 0) (sL 7) (sL 1) ;; wCopyRaw (sL 2) (sL 11) (sL 1) ;;
      wDivModS true ;; .ifDec (sL 0) (.setZero (sL 6)) .skip ;; .inc (sL 11)
    WRuns (.loopDec (sL 10) inBody) w ip u8 true ip
      (fun u9 => u9 (sL 7) = cand ∧ u9 (sL 8) = 0 ∧ u9 (sL 11) = cand ∧ UserPreserved regs u9 ∧
        u9 (sL 6) = (if Nat.Prime cand then 1 else 0))
      ((cand - 2) * (60 * B2 + 2) + 1) K := by
  intro B2 inBody
  have hB2 : 2 * N + 3 ≤ B2 ∧ 49 ≤ B2 ∧ 28 * N + 20 ≤ 8 * B2 :=
    ⟨by dsimp [B2]; nlinarith, by dsimp [B2]; nlinarith, by dsimp [B2]; nlinarith⟩
  have hnw10 : inBody.writes (sL 10) = false := by
    simp [inBody, WProg.writes,
      sL_ne_sL (by decide : (0 : Fin 12) ≠ 10), sL_ne_sL (by decide : (6 : Fin 12) ≠ 10),
      sL_ne_sL (by decide : (11 : Fin 12) ≠ 10)]
  let InInv (j : ℕ) (v : Fin (U + 12) → ℕ) : Prop :=
    v (sL 7) = cand ∧ v (sL 8) = 0 ∧ v (sL 11) = 2 + j ∧ UserPreserved regs v ∧
    v (sL 6) = (if ∀ d, 2 ≤ d → d < 2 + j → cand % d ≠ 0 then 1 else 0)
  have hIn := WRuns.loopDec_shortCircuit (w := w) (rCnt := sL 10) (body := inBody) hnw10
    (fun _ => true) (fun _ => ip) InInv (S_body := 60 * B2) (K := K) rfl
    ⟨hu8_7, hu8_8, by simpa using hu8_11, hu8u, by rw [hu8_6]; simp; intro _ h1 h2; omega⟩ hu8K
    (fun j v hjlt _ _ hvK ⟨hv7, hv8, hv11, hvu, hv6⟩ => by
      rw [hu8_10] at hjlt ⊢
      set d := 2 + j
      set w0 := Function.update v (sL 10) (cand - 2 - 1 - j)
      have hw0K : maxRegVal w0 ≤ K := maxRegVal_update_le_of_le hvK (sL 10) (by omega)
      have hw0_6 : w0 (sL 6) = v (sL 6) := by simp [w0, sL_ne_sL (by decide : (6 : Fin 12) ≠ 10)]
      have hw0_7 : w0 (sL 7) = cand := by simp [w0, hv7, sL_ne_sL (by decide : (7 : Fin 12) ≠ 10)]
      have hw0_8 : w0 (sL 8) = 0 := by simp [w0, hv8, sL_ne_sL (by decide : (8 : Fin 12) ≠ 10)]
      have hw0_11 : w0 (sL 11) = d := by simp [w0, hv11, d, sL_ne_sL (by decide : (11 : Fin 12) ≠ 10)]
      have hw0u : UserPreserved regs w0 := fun u => by simp [w0, hvu u]
      dsimp only [inBody]
      have q1 := wCopyRaw_runs_le (sL_ne 0 7) (sL_ne 0 1) (sL_ne 7 1) w ip w0 hw0K
      refine WRuns.seq_cut q1 (14 * N + 5) (by rw [hw0_7]; omega) (by omega) fun w1 hw1 hw1K => ?_
      have q2 := wCopyRaw_runs_le (sL_ne 2 11) (sL_ne 2 1) (sL_ne 11 1) w ip w1 hw1K
      refine WRuns.seq_cut q2 (14 * N + 5)
        (by rw [hw1]; simp [hw0_11, sL_ne_sL (by decide : (11 : Fin 12) ≠ 1),
          sL_ne_sL (by decide : (11 : Fin 12) ≠ 0)]; omega) (by omega)
        fun w2 hw2 hw2K => ?_
      have hw2_0 : w2 (sL 0) = cand := by
        rw [hw2, hw1]; simp [hw0_7, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1),
          sL_ne_sL (by decide : (0 : Fin 12) ≠ 2)]
      have hw2_2 : w2 (sL 2) = d := by
        rw [hw2, hw1]; simp [hw0_11, sL_ne_sL (by decide : (2 : Fin 12) ≠ 1),
          sL_ne_sL (by decide : (11 : Fin 12) ≠ 1), sL_ne_sL (by decide : (11 : Fin 12) ≠ 0)]
      have hw2_6 : w2 (sL 6) = v (sL 6) := by
        rw [hw2, hw1]; simp [hw0_6, sL_ne_sL (by decide : (6 : Fin 12) ≠ 1),
          sL_ne_sL (by decide : (6 : Fin 12) ≠ 2), sL_ne_sL (by decide : (6 : Fin 12) ≠ 0)]
      have hw2_7 : w2 (sL 7) = cand := by
        rw [hw2, hw1]; simp [hw0_7, sL_ne_sL (by decide : (7 : Fin 12) ≠ 1),
          sL_ne_sL (by decide : (7 : Fin 12) ≠ 2), sL_ne_sL (by decide : (7 : Fin 12) ≠ 0)]
      have hw2_8 : w2 (sL 8) = 0 := by
        rw [hw2, hw1]; simp [hw0_8, sL_ne_sL (by decide : (8 : Fin 12) ≠ 1),
          sL_ne_sL (by decide : (8 : Fin 12) ≠ 2), sL_ne_sL (by decide : (8 : Fin 12) ≠ 0)]
      have hw2_11 : w2 (sL 11) = d := by
        rw [hw2, hw1]; simp [hw0_11, sL_ne_sL (by decide : (11 : Fin 12) ≠ 1),
          sL_ne_sL (by decide : (11 : Fin 12) ≠ 2), sL_ne_sL (by decide : (11 : Fin 12) ≠ 0)]
      have hw2u : UserPreserved regs w2 := fun u => by rw [hw2, hw1]; simp [hw0u u]
      have hcdB2 : 26 * (cand + 1) * (cand + d + 1) ≤ 52 * B2 := by
        have h1 : cand + 1 ≤ 2 * N + 3 := by omega
        have h2 : cand + d + 1 ≤ 2 * (2 * N + 3) := by omega
        have h3 := Nat.mul_le_mul h1 h2
        have h4 : (2 * N + 3) * (2 * (2 * N + 3)) = 2 * B2 := by dsimp [B2]; ring
        rw [h4] at h3; rw [Nat.mul_assoc]; exact le_trans (Nat.mul_le_mul_left 26 h3) (by omega)
      have q3 := wDivModS_runs true w ip w2 hw2K
      refine WRuns.seq_cut q3 (52 * B2) (by rw [hw2_0, hw2_2]; exact hcdB2) (by omega)
        fun w3 ⟨hw3_0, hw3u, hw3h⟩ hw3K => ?_
      rw [hw2_0, hw2_2] at hw3_0; simp only [↓reduceIte] at hw3_0
      have hw3_6 : w3 (sL 6) = v (sL 6) := (hw3h 6 (by decide)).trans hw2_6
      have hw3_7 : w3 (sL 7) = cand := (hw3h 7 (by decide)).trans hw2_7
      have hw3_8 : w3 (sL 8) = 0 := (hw3h 8 (by decide)).trans hw2_8
      have hw3_11 : w3 (sL 11) = d := (hw3h 11 (by decide)).trans hw2_11
      have hw3u' : UserPreserved regs w3 := fun u => (hw3u u).trans (hw2u u)
      have q4 : WRuns (.ifDec (sL 0) (.setZero (sL 6)) .skip) w ip w3 true ip
          (fun w4 => w4 (sL 7) = cand ∧ w4 (sL 8) = 0 ∧ w4 (sL 11) = d ∧ UserPreserved regs w4 ∧
            w4 (sL 6) = (if ∀ d', 2 ≤ d' → d' < d + 1 → cand % d' ≠ 0 then 1 else 0)) 3 K := by
        refine (wIfDec_runs_le (sL 0) _ _ w ip w3 (S_Z := 1) (S_P := 0) hw3K
          (fun hrem0 => ?_) (fun hrem_nz => ?_)).mono (fun _ h => h) (by omega) le_rfl
        · have hcd0 : cand % d = 0 := hw3_0 ▸ hrem0
          refine (wSetZero_runs_le (sL 6) w ip w3 hw3K).mono (fun w4 hw4 => ?_) le_rfl le_rfl
          rw [hw4]
          have hnot : ¬ ∀ d', 2 ≤ d' → d' < d + 1 → cand % d' ≠ 0 :=
            fun h => h d (by omega) (by omega) hcd0
          exact ⟨by simp [hw3_7, sL_ne_sL (by decide : (7 : Fin 12) ≠ 6)],
            by simp [hw3_8, sL_ne_sL (by decide : (8 : Fin 12) ≠ 6)],
            by simp [hw3_11, sL_ne_sL (by decide : (11 : Fin 12) ≠ 6)],
            fun u => by simp [hw3u' u], by simp only [Function.update_self, hnot, ↓reduceIte]⟩
        · have hcdnz : cand % d ≠ 0 := hw3_0 ▸ hrem_nz
          have hiff : (∀ d', 2 ≤ d' → d' < d + 1 → cand % d' ≠ 0) ↔
              (∀ d', 2 ≤ d' → d' < d → cand % d' ≠ 0) :=
            ⟨fun h d' h1 h2 => h d' h1 (by omega),
             fun h d' h1 h2 => if heq : d' = d then heq ▸ hcdnz else h d' h1 (by omega)⟩
          exact ⟨rfl, fun _ => rfl, fun _ =>
            ⟨by dsimp only [WProg.eval]; simp [hw3_7, sL_ne_sL (by decide : (7 : Fin 12) ≠ 0)],
             by dsimp only [WProg.eval]; simp [hw3_8, sL_ne_sL (by decide : (8 : Fin 12) ≠ 0)],
             by dsimp only [WProg.eval]; simp [hw3_11, sL_ne_sL (by decide : (11 : Fin 12) ≠ 0)],
             fun u => by dsimp only [WProg.eval]; simp [hw3u' u],
             by
               simp only [WProg.eval, Function.update_of_ne (sL_ne 6 0), hw3_6, hv6]
               split_ifs with h1 h2 h2
               · rfl
               · exact absurd (hiff.mpr h1) h2
               · exact absurd (hiff.mp h2) h1
               · rfl⟩,
            Nat.zero_le _,
            maxRegVal_update_le_of_le hw3K (sL 0)
              (le_trans (Nat.sub_le _ _) (le_trans (regs_le_maxRegVal w3 (sL 0)) hw3K))⟩
      refine WRuns.seq_cut q4 3 le_rfl (by omega) fun w4 ⟨hw4_7, hw4_8, hw4_11, hw4u, hw4_6⟩ hw4K => ?_
      exact (wInc_runs_le (sL 11) w ip w4 hw4K (by rw [hw4_11]; omega)).mono (fun w5 hw5 => by
        rw [hw5]
        exact ⟨by simp [hw4_7, sL_ne_sL (by decide : (7 : Fin 12) ≠ 11)],
          by simp [hw4_8, sL_ne_sL (by decide : (8 : Fin 12) ≠ 11)],
          by simp [hw4_11, d]; omega, fun u => by simp [hw4u u],
          by simp [hw4_6, d, show 2 + (j + 1) = 2 + j + 1 by omega,
            sL_ne_sL (by decide : (6 : Fin 12) ≠ 11)]⟩) (by omega) le_rfl)
  dsimp only at hIn
  rw [hu8_10, show (List.range (cand - 2)).all (fun _ => true) = true by simp] at hIn
  refine hIn.mono (fun u9 ⟨⟨h7, h8, h11, hu, h6⟩, _⟩ => ?_) le_rfl le_rfl
  rw [show 2 + (cand - 2) = cand by omega] at h11 h6
  rw [← prime_iff_no_mod_zero hcand_ge2] at h6
  refine ⟨h7, h8, h11, hu, ?_⟩
  by_cases hp : Nat.Prime cand <;> simp [hp] at h6 ⊢ <;> exact h6

private theorem wFirstPrimeGeU_outStep_runs {U : ℕ} (w : List Bool) (ip N P K i : ℕ)
    (regs cur : Fin (U + 12) → ℕ)
    (hN2 : 2 ≤ N) (hNK : 2 * N + 2 ≤ K) (_hp_geN : N ≤ P) (hp_pr : Nat.Prime P)
    (hp_le2N : P ≤ 2 * N) (hp_min : ∀ q, N ≤ q → q < P → ¬ Nat.Prime q)
    (hilt : i < N + 1) (hcurK : maxRegVal cur ≤ K)
    (hc7 : cur (sL 7) = N + i)
    (hc8 : cur (sL 8) = (if N + i ≤ P then 0 else P))
    (hcu : UserPreserved regs cur) :
    let B3 := (2 * N + 3) ^ 3
    let inBody : WProg (U + 12) :=
      wCopyRaw (sL 0) (sL 7) (sL 1) ;; wCopyRaw (sL 2) (sL 11) (sL 1) ;;
      wDivModS true ;; .ifDec (sL 0) (.setZero (sL 6)) .skip ;; .inc (sL 11)
    let outBody : WProg (U + 12) :=
      .ifDec (sL 8)
        (.setZero (sL 6) ;; .inc (sL 6) ;; .setZero (sL 11) ;; .inc (sL 11) ;; .inc (sL 11) ;;
         wCopyRaw (sL 10) (sL 7) (sL 1) ;; wPred (sL 10) ;; wPred (sL 10) ;;
         .loopDec (sL 10) inBody ;;
         .ifDec (sL 6) .skip (wAddToRaw (sL 8) (sL 7) (sL 1)) ;; .inc (sL 7))
        (.inc (sL 8) ;; .inc (sL 7))
    WRuns outBody w ip (Function.update cur (sL 9) (N - i)) true ip
      (fun nxt => nxt (sL 7) = N + (i + 1) ∧
        nxt (sL 8) = (if N + (i + 1) ≤ P then 0 else P) ∧ UserPreserved regs nxt)
      (80 * B3) K := by
  intro B3 inBody outBody
  let B2 := (2 * N + 3) ^ 2
  have hp_pos : 0 < P := hp_pr.pos
  have hB2 : 2 * N + 3 ≤ B2 ∧ 49 ≤ B2 ∧ 28 * N + 20 ≤ 8 * B2 :=
    ⟨by dsimp [B2]; nlinarith, by dsimp [B2]; nlinarith, by dsimp [B2]; nlinarith⟩
  have hB3 : B2 ≤ B3 ∧ (2 * N + 3) * B2 = B3 :=
    ⟨by dsimp [B2, B3]; nlinarith, by dsimp [B2, B3]; ring⟩
  set cand := N + i
  have hcand_le : cand ≤ 2 * N := by omega
  have hcand_ge2 : 2 ≤ cand := by omega
  set c0 := Function.update cur (sL 9) (N - i)
  have hc0K : maxRegVal c0 ≤ K := maxRegVal_update_le_of_le hcurK (sL 9) (by omega)
  have hc0_7 : c0 (sL 7) = cand := by simp [c0, hc7, cand, sL_ne_sL (by decide : (7 : Fin 12) ≠ 9)]
  have hc0_8 : c0 (sL 8) = cur (sL 8) := by simp [c0, sL_ne_sL (by decide : (8 : Fin 12) ≠ 9)]
  have hc0u : UserPreserved regs c0 := fun u => by simp [c0, hcu u]
  dsimp only [outBody]
  refine (wIfDec_runs_le (sL 8) _ _ w ip c0 hc0K (S_Z := 80 * B3 - 2) (S_P := 2) (fun hf0 => ?_)
    (fun hfnz => ?_)).mono (fun _ h => h) (by omega) le_rfl
  · have hle_p : cand ≤ P := by
      by_contra hgt; rw [hc0_8, hc8] at hf0
      simp [show ¬ (cand ≤ P) by omega] at hf0; omega
    have a1 := wSetZero_runs_le (sL 6) w ip c0 hc0K
    refine WRuns.seq_cut a1 1 le_rfl (by omega) fun u1 hu1 hu1K => ?_
    have a2 := wInc_runs_le (sL 6) w ip u1 hu1K (by rw [hu1]; simp only [Function.update_self]; omega)
    refine WRuns.seq_cut a2 1 le_rfl (by omega) fun u2 hu2 hu2K => ?_
    have a3 := wSetZero_runs_le (sL 11) w ip u2 hu2K
    refine WRuns.seq_cut a3 1 le_rfl (by omega) fun u3 hu3 hu3K => ?_
    have a4 := wInc_runs_le (sL 11) w ip u3 hu3K (by rw [hu3]; simp only [Function.update_self]; omega)
    refine WRuns.seq_cut a4 1 le_rfl (by omega) fun u4 hu4 hu4K => ?_
    have a5 := wInc_runs_le (sL 11) w ip u4 hu4K
      (by rw [hu4, hu3]; simp only [Function.update_self]; omega)
    refine WRuns.seq_cut a5 1 le_rfl (by omega) fun u5 hu5 hu5K => ?_
    have hu5_7 : u5 (sL 7) = cand := by
      rw [hu5, hu4, hu3, hu2, hu1]; simp [hc0_7, sL_ne_sL (by decide : (7 : Fin 12) ≠ 11),
        sL_ne_sL (by decide : (7 : Fin 12) ≠ 6)]
    have a6 := wCopyRaw_runs_le (sL_ne 10 7) (sL_ne 10 1) (sL_ne 7 1) w ip u5 hu5K
    refine WRuns.seq_cut a6 (14 * N + 5) (by rw [hu5_7]; omega) (by omega) fun u6 hu6 hu6K => ?_
    have a7 := (wPred_runs (sL 10) w ip u6).mono (fun _ h => h) le_rfl hu6K
    refine WRuns.seq_cut a7 2 le_rfl (by omega) fun u7 hu7 hu7K => ?_
    have a8 := (wPred_runs (sL 10) w ip u7).mono (fun _ h => h) le_rfl hu7K
    refine WRuns.seq_cut a8 2 le_rfl (by omega) fun u8 hu8 hu8K => ?_
    have hu8_6 : u8 (sL 6) = 1 := by
      rw [hu8, hu7, hu6, hu5, hu4, hu3, hu2, hu1]; simp [sL_ne_sL (by decide : (6 : Fin 12) ≠ 10),
        sL_ne_sL (by decide : (6 : Fin 12) ≠ 1), sL_ne_sL (by decide : (6 : Fin 12) ≠ 11)]
    have hu8_7 : u8 (sL 7) = cand := by
      rw [hu8, hu7, hu6]; simp [hu5_7, sL_ne_sL (by decide : (7 : Fin 12) ≠ 10),
        sL_ne_sL (by decide : (7 : Fin 12) ≠ 1)]
    have hu8_8 : u8 (sL 8) = 0 := by
      rw [hu8, hu7, hu6, hu5, hu4, hu3, hu2, hu1]
      simp [hf0, sL_ne_sL (by decide : (8 : Fin 12) ≠ 10), sL_ne_sL (by decide : (8 : Fin 12) ≠ 1),
        sL_ne_sL (by decide : (8 : Fin 12) ≠ 11), sL_ne_sL (by decide : (8 : Fin 12) ≠ 6)]
    have hu8_10 : u8 (sL 10) = cand - 2 := by
      rw [hu8, hu7, hu6]; simp [hu5_7, sL_ne_sL (by decide : (10 : Fin 12) ≠ 1)]; omega
    have hu8_11 : u8 (sL 11) = 2 := by
      rw [hu8, hu7, hu6, hu5, hu4, hu3]; simp [sL_ne_sL (by decide : (11 : Fin 12) ≠ 10),
        sL_ne_sL (by decide : (11 : Fin 12) ≠ 1)]
    have hu8u : UserPreserved regs u8 := fun u => by
      rw [hu8, hu7, hu6, hu5, hu4, hu3, hu2, hu1]; simp [hc0u u]
    have hIn := wFirstPrimeGeU_trialDiv_runs w ip N cand K regs u8 hN2 hcand_le hcand_ge2
      hNK hu8K hu8_6 hu8_7 hu8_8 hu8_10 hu8_11 hu8u
    have hIn_le : (cand - 2) * (60 * B2 + 2) + 1 ≤ 62 * B3 + 1 := by
      have : (cand - 2) * (60 * B2 + 2) ≤ (2 * N + 3) * (62 * B2) := Nat.mul_le_mul (by omega) (by omega)
      have hmul : (2 * N + 3) * (62 * B2) = 62 * B3 := by rw [← hB3.2]; ring
      omega
    refine WRuns.seq_cut hIn (62 * B3 + 1) hIn_le (by omega) fun u9 ⟨hu9_7, hu9_8, _, hu9u, hu9_6⟩ hu9K => ?_
    have hstore : WRuns (.ifDec (sL 6) .skip (wAddToRaw (sL 8) (sL 7) (sL 1))) w ip u9 true ip
        (fun u10 => u10 (sL 7) = cand ∧ UserPreserved regs u10 ∧
          u10 (sL 8) = (if cand + 1 ≤ P then 0 else P))
        (7 * (2 * N) + 8) K := by
      refine (wIfDec_runs_le (sL 6) _ _ w ip u9 (S_Z := 0) (S_P := 7 * (2 * N) + 4) hu9K
        (fun hnp => ?_) (fun hpr => ?_)).mono (fun _ h => h) (by omega) le_rfl
      · have hnotP : ¬ Nat.Prime cand := fun hp => by simp [hp] at hu9_6; omega
        have hlt_p : cand < P := by
          by_contra hge
          have heqCP : cand = P := by omega
          rw [heqCP] at hnotP
          exact hnotP hp_pr
        exact ⟨rfl, fun _ => rfl, fun _ =>
          ⟨by simp only [WProg.eval]; exact hu9_7,
           fun u => by simp only [WProg.eval]; exact hu9u u,
           by simp only [WProg.eval, hu9_8, show cand + 1 ≤ P by omega, ↓reduceIte]⟩,
          Nat.zero_le _, hu9K⟩
      · have hisP : Nat.Prime cand := by by_contra hnp; simp [hnp] at hu9_6; omega
        have heq_p : cand = P := by
          by_contra hne
          exact hp_min cand (by omega) (by omega) hisP
        set z0 := Function.update u9 (sL 6) (u9 (sL 6) - 1)
        have hz0K : maxRegVal z0 ≤ K := maxRegVal_update_le_of_le hu9K (sL 6)
          (le_trans (Nat.sub_le _ _) (le_trans (regs_le_maxRegVal u9 (sL 6)) hu9K))
        exact (wAddToRaw_runs (sL_ne 8 7) (sL_ne 8 1) (sL_ne 7 1) w ip z0).mono
          (fun u10 hu10 => by
            rw [hu10]
            exact ⟨by simp [z0, hu9_7, sL_ne_sL (by decide : (7 : Fin 12) ≠ 1),
                sL_ne_sL (by decide : (7 : Fin 12) ≠ 8), sL_ne_sL (by decide : (7 : Fin 12) ≠ 6)],
              fun u => by simp [z0, hu9u u],
              by simp [z0, hu9_7, hu9_8, heq_p, sL_ne_sL (by decide : (8 : Fin 12) ≠ 1),
                sL_ne_sL (by decide : (8 : Fin 12) ≠ 6), sL_ne_sL (by decide : (7 : Fin 12) ≠ 6)]⟩)
          (by simp [z0, hu9_7, sL_ne_sL (by decide : (7 : Fin 12) ≠ 6)]; omega)
          (max_le hz0K (by simp [z0, hu9_8, hu9_7, sL_ne_sL (by decide : (8 : Fin 12) ≠ 6),
            sL_ne_sL (by decide : (7 : Fin 12) ≠ 6)]; omega))
    refine WRuns.seq_sub hstore (by omega) fun u10 ⟨hu10_7, hu10u, hu10_8⟩ hu10K => ?_
    exact (wInc_runs_le (sL 7) w ip u10 hu10K (by rw [hu10_7]; omega)).mono (fun u11 hu11 => by
      rw [hu11]
      exact ⟨by simp [hu10_7, cand]; omega,
        by simp [hu10_8, cand, show N + (i + 1) = N + i + 1 by omega,
          sL_ne_sL (by decide : (8 : Fin 12) ≠ 7)], fun u => by simp [hu10u u]⟩) (by omega) le_rfl
  · have hgt_p : P < cand := by
      by_contra hle; rw [hc0_8, hc8] at hfnz; simp [show cand ≤ P by omega] at hfnz
    have hc8_eq : cur (sL 8) = P := by
      rw [hc8]; simp [show ¬ (cand ≤ P) by omega]
    set z0 := Function.update c0 (sL 8) (c0 (sL 8) - 1)
    have hz0K : maxRegVal z0 ≤ K := maxRegVal_update_le_of_le hc0K (sL 8) (by rw [hc0_8, hc8_eq]; omega)
    have z1 := wInc_runs_le (sL 8) w ip z0 hz0K (by simp [z0, hc0_8, hc8_eq]; omega)
    refine WRuns.seq_sub z1 (by omega) fun u1 hu1 hu1K => ?_
    exact (wInc_runs_le (sL 7) w ip u1 hu1K (by
      rw [hu1]; simp [z0, hc0_7, sL_ne_sL (by decide : (7 : Fin 12) ≠ 8)]; omega)).mono
      (fun u2 hu2 => by
        rw [hu2, hu1]
        exact ⟨by simp [z0, hc0_7, cand, sL_ne_sL (by decide : (7 : Fin 12) ≠ 8)]; omega,
          by simp [z0, hc0_8, hc8_eq, cand, show ¬ (N + (i + 1) ≤ P) by omega,
            sL_ne_sL (by decide : (8 : Fin 12) ≠ 7)]; omega,
          fun u => by simp [z0, hc0u u]⟩) (by omega) le_rfl

/-- Exact specification of `wFirstPrimeGeU dst low`. -/
theorem wFirstPrimeGeU_runs {U : ℕ} (dst low : Fin U) (w : List Bool) (ip : ℕ)
    (regs : Fin (U + 12) → ℕ) :
    let m := regs (uL low); let N := max 2 m
    WRuns (wFirstPrimeGeU dst low) w ip regs true ip (UserUpd regs dst (firstPrimeGe m))
      (120 * (2 * N + 3) ^ 4) (max (maxRegVal regs) (2 * N + 2)) := by
  intro m N; let K := max (maxRegVal regs) (2 * N + 2)
  have hK0 : maxRegVal regs ≤ K := le_max_left _ _
  have hNK : 2 * N + 2 ≤ K := le_max_right _ _
  obtain ⟨hp_geN, hp_pr, hp_le2N, hp_min⟩ := firstPrimeGe_spec m
  generalize firstPrimeGe m = P at hp_geN hp_pr hp_le2N hp_min ⊢
  have hp_pos : 0 < P := hp_pr.pos
  let B2 := (2 * N + 3) ^ 2
  let B3 := (2 * N + 3) ^ 3
  let B4 := (2 * N + 3) ^ 4
  have hN2 : 2 ≤ N := le_max_left _ _
  have hB2 : 2 * N + 3 ≤ B2 ∧ 49 ≤ B2 ∧ 28 * N + 20 ≤ 8 * B2
    := ⟨by dsimp [B2]; nlinarith, by dsimp [B2]; nlinarith, by dsimp [B2]; nlinarith⟩
  have hB3 : B2 ≤ B3 ∧ (2 * N + 3) * B2 = B3 := ⟨by dsimp [B2, B3]; nlinarith, by dsimp [B2, B3]; ring⟩
  have hB4_eq : (2 * N + 3) * B3 = B4 := by dsimp [B3, B4]; ring
  have hB4 : B3 ≤ B4 ∧ (2 * N + 3) * B3 = B4 :=
    ⟨by rw [← hB4_eq]; exact Nat.le_mul_of_pos_left B3 (by omega), hB4_eq⟩
  have hN4 : 2 * N + 3 ≤ B4 := by omega
  have hTotB4 : 120 * B4 = 120 * (2 * N + 3) ^ 4 := rfl
  rw [← hTotB4]
  unfold wFirstPrimeGeU
  have s1 := wCopyRaw_runs_le (sL_ne_uL 7 low) (sL_ne_sL (by decide)) (uL_ne_sL low 1) w ip regs hK0
  refine WRuns.seq_cut s1 (7 * N + 5) (by omega) (by omega) fun r1 hr1 h1K => ?_
  have hr1_7 : r1 (sL 7) = m := by rw [hr1]; simp [m, sL_ne_sL (by decide : (7 : Fin 12) ≠ 1)]
  have hr1u : UserPreserved regs r1 := fun u => by rw [hr1]; simp
  have hclamp : WRuns
      (.ifDec (sL 7) (.setZero (sL 7) ;; .inc (sL 7) ;; .inc (sL 7))
        (.ifDec (sL 7) (.setZero (sL 7) ;; .inc (sL 7) ;; .inc (sL 7)) (.inc (sL 7) ;; .inc (sL 7))))
      w ip r1 true ip (fun r2 => r2 (sL 7) = N ∧ UserPreserved regs r2) 10 K := by
    refine (wIfDec_runs_le (sL 7) _ _ w ip r1 (S_Z := 3) (S_P := 5) h1K (fun hz => ?_) (fun hnz => ?_)).mono
      (fun _ h => h) (by omega) le_rfl
    · have hm0 : m = 0 := hr1_7 ▸ hz
      have c1 := wSetZero_runs_le (sL 7) w ip r1 h1K
      refine WRuns.seq_sub c1 (by omega) fun a1 ha1 ha1K => ?_
      have c2 := wInc_runs_le (sL 7) w ip a1 ha1K (by rw [ha1]; simp only [Function.update_self]; omega)
      refine WRuns.seq_sub c2 (by omega) fun a2 ha2 ha2K => ?_
      exact (wInc_runs_le (sL 7) w ip a2 ha2K (by rw [ha2, ha1]; simp only [Function.update_self]; omega)).mono
        (fun a3 ha3 => ⟨by rw [ha3, ha2, ha1]; simp [N, hm0], fun u => by rw [ha3, ha2, ha1]; simp [hr1u u]⟩)
        (by omega) le_rfl
    · set b0 := Function.update r1 (sL 7) (m - 1)
      have hb0K : maxRegVal b0 ≤ K := maxRegVal_update_le_of_le h1K (sL 7) (by omega)
      rw [hr1_7]
      refine (wIfDec_runs_le (sL 7) _ _ w ip b0 (S_Z := 3) (S_P := 2) hb0K (fun hz1 => ?_) (fun hnz1 => ?_)).mono
        (fun _ h => h) (by omega) le_rfl
      · have hm1 : m = 1 := by simp [b0] at hz1; omega
        have c1 := wSetZero_runs_le (sL 7) w ip b0 hb0K
        refine WRuns.seq_sub c1 (by omega) fun a1 ha1 ha1K => ?_
        have c2 := wInc_runs_le (sL 7) w ip a1 ha1K (by rw [ha1]; simp only [Function.update_self]; omega)
        refine WRuns.seq_sub c2 (by omega) fun a2 ha2 ha2K => ?_
        exact (wInc_runs_le (sL 7) w ip a2 ha2K (by rw [ha2, ha1]; simp only [Function.update_self]; omega)).mono
          (fun a3 ha3 => ⟨by rw [ha3, ha2, ha1]; simp [N, hm1],
            fun u => by rw [ha3, ha2, ha1]; simp [b0, hr1u u]⟩) (by omega) le_rfl
      · have hm2 : 2 ≤ m := by simp [b0] at hnz1; omega
        set b1 := Function.update b0 (sL 7) (b0 (sL 7) - 1)
        have hb1K : maxRegVal b1 ≤ K := maxRegVal_update_le_of_le hb0K (sL 7) (by simp [b0]; omega)
        have c1 := wInc_runs_le (sL 7) w ip b1 hb1K (by simp [b1, b0]; omega)
        refine WRuns.seq_sub c1 (by omega) fun a1 ha1 ha1K => ?_
        exact (wInc_runs_le (sL 7) w ip a1 ha1K (by rw [ha1]; simp [b1, b0]; omega)).mono
          (fun a2 ha2 => ⟨by rw [ha2, ha1]; simp [b1, b0, N]; omega,
            fun u => by rw [ha2, ha1]; simp [b1, b0, hr1u u]⟩) (by omega) le_rfl
  refine WRuns.seq_cut hclamp 10 le_rfl (by omega) fun r2 ⟨hr2_7, hr2u⟩ h2K => ?_
  have s3 := wSetZero_runs_le (sL 8) w ip r2 h2K
  refine WRuns.seq_cut s3 1 le_rfl (by omega) fun r3 hr3 h3K => ?_
  have s4 := wCopyRaw_runs_le (sL_ne 9 7) (sL_ne 9 1) (sL_ne 7 1) w ip r3 h3K
  refine WRuns.seq_cut s4 (7 * N + 5)
    (by rw [hr3]; simp [hr2_7, sL_ne_sL (by decide : (7 : Fin 12) ≠ 8)]) (by omega) fun r4 hr4 h4K => ?_
  have s5 := wInc_runs_le (sL 9) w ip r4 h4K (by
    rw [hr4, hr3]; simp [hr2_7, sL_ne_sL (by decide : (9 : Fin 12) ≠ 1),
      sL_ne_sL (by decide : (7 : Fin 12) ≠ 8)]; omega)
  refine WRuns.seq_cut s5 1 le_rfl (by omega) fun r5 hr5 h5K => ?_
  have hr5_7 : r5 (sL 7) = N := by
    rw [hr5, hr4, hr3]; simp [hr2_7, sL_ne_sL (by decide : (7 : Fin 12) ≠ 9),
      sL_ne_sL (by decide : (7 : Fin 12) ≠ 1), sL_ne_sL (by decide : (7 : Fin 12) ≠ 8)]
  have hr5_8 : r5 (sL 8) = 0 := by
    rw [hr5, hr4, hr3]; simp [sL_ne_sL (by decide : (8 : Fin 12) ≠ 9), sL_ne_sL (by decide : (8 : Fin 12) ≠ 1)]
  have hr5_9 : r5 (sL 9) = N + 1 := by
    rw [hr5, hr4, hr3]; simp [hr2_7, sL_ne_sL (by decide : (9 : Fin 12) ≠ 1),
      sL_ne_sL (by decide : (7 : Fin 12) ≠ 8)]
  have hr5u : UserPreserved regs r5 := fun u => by rw [hr5, hr4, hr3]; simp [hr2u u]
  let inBody : WProg (U + 12) :=
    wCopyRaw (sL 0) (sL 7) (sL 1) ;; wCopyRaw (sL 2) (sL 11) (sL 1) ;;
    wDivModS true ;; .ifDec (sL 0) (.setZero (sL 6)) .skip ;; .inc (sL 11)
  let outBody : WProg (U + 12) :=
    .ifDec (sL 8)
      (.setZero (sL 6) ;; .inc (sL 6) ;; .setZero (sL 11) ;; .inc (sL 11) ;; .inc (sL 11) ;;
       wCopyRaw (sL 10) (sL 7) (sL 1) ;; wPred (sL 10) ;; wPred (sL 10) ;;
       .loopDec (sL 10) inBody ;;
       .ifDec (sL 6) .skip (wAddToRaw (sL 8) (sL 7) (sL 1)) ;; .inc (sL 7))
      (.inc (sL 8) ;; .inc (sL 7))
  have hnw9 : outBody.writes (sL 9) = false := by
    simp [outBody, inBody, WProg.writes,
      sL_ne_sL (by decide : (8 : Fin 12) ≠ 9), sL_ne_sL (by decide : (6 : Fin 12) ≠ 9),
      sL_ne_sL (by decide : (11 : Fin 12) ≠ 9), sL_ne_sL (by decide : (10 : Fin 12) ≠ 9),
      sL_ne_sL (by decide : (0 : Fin 12) ≠ 9), sL_ne_sL (by decide : (7 : Fin 12) ≠ 9)]
  have hnw10 : inBody.writes (sL 10) = false := by
    simp [inBody, WProg.writes,
      sL_ne_sL (by decide : (0 : Fin 12) ≠ 10), sL_ne_sL (by decide : (6 : Fin 12) ≠ 10),
      sL_ne_sL (by decide : (11 : Fin 12) ≠ 10)]
  let OutInv (i : ℕ) (cur : Fin (U + 12) → ℕ) : Prop :=
    cur (sL 7) = N + i ∧
    cur (sL 8) = (if N + i ≤ P then 0 else P) ∧ UserPreserved regs cur
  have hOut := WRuns.loopDec_shortCircuit (rCnt := sL 9) (body := outBody) hnw9
    (fun _ => true) (fun _ => ip) OutInv (S_body := 80 * B3) (K := K) rfl
    ⟨by simpa using hr5_7, by simp [N, hp_geN, hr5_8], hr5u⟩ h5K
    (fun i cur hilt _ _ hcurK ⟨hc7, hc8, hcu⟩ => by
      rw [hr5_9] at hilt ⊢
      simp only [Nat.add_sub_cancel]
      exact wFirstPrimeGeU_outStep_runs w ip N P K i regs cur hN2 hNK hp_geN hp_pr hp_le2N hp_min
        hilt hcurK hc7 hc8 hcu)
  dsimp only at hOut
  rw [hr5_9, show (List.range (N + 1)).all (fun _ => true) = true by simp] at hOut
  have hOut_le : (N + 1) * (80 * B3 + 2) + 1 ≤ 82 * B4 + 1 := by
    have : (N + 1) * (80 * B3 + 2) ≤ (2 * N + 3) * (82 * B3) := Nat.mul_le_mul (by omega) (by omega)
    have hmul : (2 * N + 3) * (82 * B3) = 82 * B4 := by rw [← hB4.2]; ring
    omega
  refine WRuns.seq_cut hOut (82 * B4 + 1) hOut_le (by omega) fun r6 ⟨⟨_, hr6_8, hr6u⟩, _⟩ h6K => ?_
  have hr6_eq : r6 (sL 8) = P := by
    rw [hr6_8]; simp [show ¬ (N + (N + 1) ≤ P) by omega]
  exact (wCopyRaw_runs_le (uL_ne_sL dst 8) (uL_ne_sL dst 1) (sL_ne_sL (by decide)) w ip r6 h6K).mono
    (fun r7 hr7 u => by
      rw [hr7, hr6_eq]; by_cases hu : u = dst
      · subst hu; simp
      · simp [Function.update, uL_injective.ne hu, hu, hr6u u])
    (by rw [hr6_eq]; omega) le_rfl

/-- Structured upward `for`-loop `for iReg = 0 .. boundReg - 1` using dedicated high scratch slot
`sL (9 + slot)` (`slot : Fin 3`, supporting 3-deep nesting when `body` satisfies
`NoHighScratch (9 + slot.val)`). -/
def wForLoopU {U : ℕ} (iReg boundReg : Fin U) (slot : Fin 3)
    (body : WProg (U + 12)) : WProg (U + 12) :=
  let cnt : Fin (U + 12) := sL ⟨9 + slot.val, by omega⟩
  wCopyRaw cnt (uL boundReg) (sL 1) ;; .setZero (uL iReg) ;; .loopDec cnt (body ;; .inc (uL iReg))

/-- Well-formedness of `wForLoopU` whenever `body.WF = true` and `NoHighScratch (9 + slot.val) body`. -/
theorem wForLoopU_wf {U : ℕ} (iReg boundReg : Fin U) (slot : Fin 3)
    {body : WProg (U + 12)} (hwf : body.WF = true) (hnhs : NoHighScratch (9 + slot.val) body) :
    (wForLoopU iReg boundReg slot body).WF = true := by
  have hne1 : (⟨9 + slot.val, by omega⟩ : Fin 12) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hnw_b : body.writes (sL ⟨9 + slot.val, by omega⟩) = false :=
    hnhs ⟨9 + slot.val, by omega⟩ le_rfl
  dsimp only [wForLoopU]
  simp [WProg.WF, WProg.writes, hwf, hnw_b, hne1, uL_ne_sL, sL_ne_uL]

/-- `wForLoopU` satisfies `NoHighScratch (10 + slot.val)`. -/
theorem wForLoopU_nhs {U : ℕ} (iReg boundReg : Fin U) (slot : Fin 3)
    {body : WProg (U + 12)} (hnhs : NoHighScratch (9 + slot.val) body) :
    NoHighScratch (10 + slot.val) (wForLoopU iReg boundReg slot body) := by
  intro i hi
  have hne_cnt : i ≠ (⟨9 + slot.val, by omega⟩ : Fin 12) := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hne_1 : i ≠ (1 : Fin 12) := by intro h; subst h; omega
  dsimp only [wForLoopU]
  simp [WProg.writes, hne_cnt, hne_cnt.symm, hne_1, hnhs i (by omega), sL_ne_uL]

/-- Upward short-circuit specification of `wForLoopU`: executes `body` for `i = 0, ..., B - 1`
(`B = regs (uL boundReg)`) with `cur (uL iReg) = i`, tracking user-register invariant
`UInv : ℕ → (Fin U → ℕ) → Prop` (assuming `body` does not modify `uL iReg`). -/
theorem wForLoopU_runs {U : ℕ} (iReg boundReg : Fin U) (slot : Fin 3)
    (body : WProg (U + 12))
    (hnhs : NoHighScratch (9 + slot.val) body)
    (hnw_i : body.writes (uL iReg) = false)
    {w : List Bool} {ip : ℕ} {regs : Fin (U + 12) → ℕ}
    (okStep : ℕ → Bool) (ipStep : ℕ → ℕ)
    (UInv : ℕ → (Fin U → ℕ) → Prop) {S_body K : ℕ}
    (hip0 : ipStep 0 = ip) (hK0 : maxRegVal regs ≤ K)
    (hinit : UInv 0 (Function.update (regs ∘ uL) iReg 0))
    (hstep : ∀ (i : ℕ) (cur : Fin (U + 12) → ℕ),
      i < regs (uL boundReg) → (∀ j < i, okStep j = true) → cur (uL iReg) = i →
      maxRegVal cur ≤ K → UInv i (cur ∘ uL) →
      WRuns body w (ipStep i) cur (okStep i) (ipStep (i + 1))
        (fun nxt => UInv (i + 1) (Function.update (nxt ∘ uL) iReg (i + 1))) S_body K) :
    let B := regs (uL boundReg); let allOk := (List.range B).all okStep
    WRuns (wForLoopU iReg boundReg slot body) w ip regs allOk (ipStep B)
      (fun r' => UInv B (r' ∘ uL) ∧ r' (uL iReg) = B) (B * (S_body + 3) + 7 * B + 7) K := by
  intro B allOk
  let idx : Fin 12 := ⟨9 + slot.val, by omega⟩; let cnt : Fin (U + 12) := sL idx
  have hB_K : B ≤ K := le_trans (regs_le_maxRegVal regs (uL boundReg)) hK0
  unfold wForLoopU
  have s1 := wCopyRaw_runs_le (sL_ne_uL idx boundReg)
    (sL_ne_sL (by intro h; have := congrArg Fin.val h; dsimp [idx] at this; omega))
    (uL_ne_sL boundReg 1) w ip regs hK0
  refine WRuns.seq_sub s1 (by omega) fun r1 hr1 h1K => ?_
  have s2 := wSetZero_runs_le (uL iReg) w ip r1 h1K
  refine WRuns.seq_sub s2 (by omega) fun r2 hr2 h2K => ?_
  have hr2_cnt : r2 cnt = B := by
    rw [hr2, hr1]; simp [cnt, B,
      sL_ne_sL (by intro h; have := congrArg Fin.val h; dsimp [idx] at this; omega : idx ≠ 1)]
  have hr2_u : r2 ∘ uL = Function.update (regs ∘ uL) iReg 0 := by
    funext u; rw [hr2, hr1]; by_cases hu : u = iReg
    · subst hu; simp
    · simp [Function.update, uL_injective.ne hu, hu, cnt]
  have hnw_cnt : (body ;; .inc (uL iReg)).writes cnt = false := by
    simp [WProg.writes, cnt, hnhs idx le_rfl, (uL_ne_sL iReg idx).symm]
  let LInv (i : ℕ) (cur : Fin (U + 12) → ℕ) : Prop := UInv i (cur ∘ uL) ∧ cur (uL iReg) = i
  have hL := WRuns.loopDec_shortCircuit (rCnt := cnt) (body := body ;; .inc (uL iReg)) hnw_cnt
    okStep ipStep LInv (S_body := S_body + 1) (K := K) hip0 ⟨hr2_u ▸ hinit, by rw [hr2]; simp⟩ h2K
    (fun i cur hilt hprev _ hcurK ⟨huinv, hcuri⟩ => by
      rw [hr2_cnt] at hilt ⊢
      set c0 := Function.update cur cnt (B - 1 - i)
      have hc0K : maxRegVal c0 ≤ K := maxRegVal_update_le_of_le hcurK cnt (by omega)
      have hc0_u : c0 ∘ uL = cur ∘ uL := by funext u; simp [c0, cnt]
      have hc0_i : c0 (uL iReg) = i := by simp [c0, cnt, hcuri]
      have hB_run := (hstep i c0 hilt hprev hc0_i hc0K (hc0_u ▸ huinv)).preserves_unwritten hnw_i
      cases hoki : okStep i with
      | false =>
        rw [hoki] at hB_run
        exact (WRuns.seq_false hB_run).mono (fun _ h => h) le_rfl (le_of_eq (max_self _))
      | true =>
        rw [hoki] at hB_run
        refine WRuns.seq_sub hB_run (by omega) fun nxt ⟨hu_nxt, hi_nxt⟩ hnxtK => ?_
        rw [hc0_i] at hi_nxt
        exact (wInc_runs_le (uL iReg) w (ipStep (i + 1)) nxt hnxtK (by rw [hi_nxt]; omega)).mono
          (fun nxt' hnxt' => by
            rw [hnxt']
            have hcomp' : Function.update nxt (uL iReg) (nxt (uL iReg) + 1) ∘ uL =
                Function.update (nxt ∘ uL) iReg (i + 1) := by
              funext u; by_cases hu : u = iReg
              · subst hu; simp [hi_nxt]
              · simp [Function.update, uL_injective.ne hu, hu]
            exact ⟨hcomp' ▸ hu_nxt, by simp [hi_nxt]⟩) (by omega) le_rfl)
  dsimp only at hL
  rw [hr2_cnt] at hL
  exact hL.mono (fun _ h => h.1) (by rw [show S_body + 1 + 2 = S_body + 3 by omega]; omega) le_rfl

/-- Static bounded multi-way dispatch helper cascading `.ifDec` on a scratch copy of `a`. -/
private def wSwitchDec {U : ℕ} (f : ℕ → WProg (U + 12)) (dflt : WProg (U + 12)) :
    ℕ → ℕ → WProg (U + 12)
  | _, 0 => dflt
  | idx, n + 1 => .ifDec (sL 7) (f idx) (wSwitchDec f dflt (idx + 1) n)

/-- Static bounded multi-way switch on `regs (uL a) ∈ {0, ..., n - 1}` (`NoHighScratch (max 8 k)`). -/
def wSwitchU {U : ℕ} (a : Fin U) (n : ℕ) (f : ℕ → WProg (U + 12))
    (dflt : WProg (U + 12)) : WProg (U + 12) :=
  wCopyRaw (sL 7) (uL a) (sL 1) ;; wSwitchDec f dflt 0 n

/-- Well-formedness of `wSwitchU`. -/
theorem wSwitchU_wf {U : ℕ} (a : Fin U) (n : ℕ) {f : ℕ → WProg (U + 12)} {dflt : WProg (U + 12)}
    (hf : ∀ i < n, (f i).WF = true) (hd : dflt.WF = true) : (wSwitchU a n f dflt).WF = true := by
  have hdec : ∀ (idx m : ℕ), (∀ i, idx ≤ i → i < idx + m → (f i).WF = true) →
      (wSwitchDec f dflt idx m).WF = true := by
    intro idx m; induction m generalizing idx with
    | zero => intro _; exact hd
    | succ m ih =>
      intro h; simp [wSwitchDec, WProg.WF, h idx le_rfl (by omega),
        ih (idx + 1) (fun i h1 h2 => h i (by omega) (by omega))]
  simp [wSwitchU, WProg.WF,
    wCopyRaw_wf (sL_ne_uL 7 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1),
    hdec 0 n (fun i _ hi => hf i (by simpa using hi))]

/-- `wSwitchU` preserves `NoHighScratch k` for `8 ≤ k`. -/
theorem wSwitchU_nhs {U k : ℕ} (hk : 8 ≤ k) (a : Fin U) (n : ℕ)
    {f : ℕ → WProg (U + 12)} {dflt : WProg (U + 12)}
    (hf : ∀ i < n, NoHighScratch k (f i)) (hd : NoHighScratch k dflt) :
    NoHighScratch k (wSwitchU a n f dflt) := by
  have hdec : ∀ (idx m : ℕ), (∀ i, idx ≤ i → i < idx + m → NoHighScratch k (f i)) →
      NoHighScratch k (wSwitchDec f dflt idx m) := by
    intro idx m; induction m generalizing idx with
    | zero => intro _; exact hd
    | succ m ih =>
      intro h i hi
      have h7 : sL i ≠ (sL 7 : Fin (U + 12)) := sL_ne_sL (by intro h'; subst h'; omega)
      simp [wSwitchDec, WProg.writes, h7.symm, h idx le_rfl (by omega) i hi,
        ih (idx + 1) (fun j h1 h2 => h j (by omega) (by omega)) i hi]
  intro i hi
  have h1 : sL i ≠ (sL 1 : Fin (U + 12)) := sL_ne_sL (by intro h'; subst h'; omega)
  have h7 : sL i ≠ (sL 7 : Fin (U + 12)) := sL_ne_sL (by intro h'; subst h'; omega)
  simp [wSwitchU, WProg.writes, wCopyRaw_writes_ne h7 (sL_ne_uL i a) h1,
    hdec 0 n (fun j _ hj => hf j (by simpa using hj)) i hi]

/-- Exact specification of `wSwitchU a n f dflt`. -/
theorem wSwitchU_runs {U : ℕ} (a : Fin U) (n : ℕ) (f : ℕ → WProg (U + 12))
    (dflt : WProg (U + 12)) (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ)
    {ok' : Bool} {ip' : ℕ} {P : (Fin (U + 12) → ℕ) → Prop} {S_br K : ℕ}
    (hK : maxRegVal regs ≤ K)
    (hbr : ∀ r1, UserPreserved regs r1 → maxRegVal r1 ≤ K →
      WRuns (if regs (uL a) < n then f (regs (uL a)) else dflt) w ip r1 ok' ip' P S_br K) :
    WRuns (wSwitchU a n f dflt) w ip regs ok' ip' P
      (7 * regs (uL a) + 2 * n + S_br + 5) K := by
  have s1 := wCopyRaw_runs_le (sL_ne_uL 7 a) (sL_ne_sL (by decide)) (uL_ne_sL a 1) w ip regs hK
  refine WRuns.seq_sub s1 (by omega) fun r1 hr1 h1K => ?_
  have hdec : ∀ (m idx : ℕ) (r : Fin (U + 12) → ℕ),
      idx + m = n → r (sL 7) + idx = regs (uL a) → UserPreserved regs r → maxRegVal r ≤ K →
      WRuns (wSwitchDec f dflt idx m) w ip r ok' ip' P (2 * m + S_br) K := by
    intro m; induction m with
    | zero =>
      intro idx r hsum heq hru hrK
      have hge : ¬ (regs (uL a) < n) := by omega
      have hb := hbr r hru hrK
      simp only [hge, ↓reduceIte] at hb
      exact hb.mono (fun _ h => h) (by omega) le_rfl
    | succ m ih =>
      intro idx r hsum heq hru hrK
      dsimp only [wSwitchDec]
      refine (wIfDec_runs_le (sL 7) (f idx) (wSwitchDec f dflt (idx + 1) m) w ip r
        (S_Z := S_br) (S_P := 2 * m + S_br) hrK
        (fun hz => ?_) (fun hnz => ?_)).mono (fun _ h => h) (by omega) le_rfl
      · have hval : regs (uL a) = idx := by omega
        have hlt : regs (uL a) < n := by omega
        have hb := hbr r hru hrK
        simp only [hlt, ↓reduceIte] at hb
        rw [hval] at hb; exact hb
      · exact ih (idx + 1) _ (by omega) (by simp; omega) (fun u => by simp [hru u])
          (maxRegVal_update_le_of_le hrK (sL 7) (le_trans (Nat.sub_le _ _)
            (le_trans (regs_le_maxRegVal r (sL 7)) hrK)))
  exact (hdec n 0 r1 (Nat.zero_add n)
    (by rw [hr1]; simp [sL_ne_sL (by decide : (7 : Fin 12) ≠ 1)])
    (fun u => by rw [hr1]; simp) h1K).mono (fun _ h => h) (by omega) le_rfl

/-- Self-delimiting 2-bit-per-symbol prefix encoding of input `x : Word`:
`[false, x₀, false, x₁, ..., false, x_{n-1}, true, true]`, of exact length `2 * x.length + 2`. -/
def encInputPrefix (x : Word) : List Bool :=
  x.flatMap (fun b => [false, b]) ++ [true, true]

/-- Length of `encInputPrefix x` is `2 * x.length + 2`. -/
@[simp] theorem encInputPrefix_length (x : Word) :
    (encInputPrefix x).length = 2 * x.length + 2 := by
  unfold encInputPrefix
  rw [List.length_append]
  have hfm : ∀ l : List Bool, (l.flatMap (fun b => [false, b])).length = 2 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons b bs ih => simp [List.flatMap_cons, ih]; omega
  rw [hfm x]; rfl

private theorem flatMap_pair_getElem (x : Word) (i : ℕ) (hi : i < x.length) :
    GetElem?.getElem? (x.flatMap (fun b => [false, b])) (2 * i) = some false ∧
    GetElem?.getElem? (x.flatMap (fun b => [false, b])) (2 * i + 1) = some (x[i]'hi) := by
  induction x generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => simp [List.flatMap_cons]
    | succ j =>
      have hj : j < bs.length := Nat.lt_of_succ_lt_succ hi
      obtain ⟨h1, h2⟩ := ih j hj
      have e0 : 2 * (j + 1) = (2 * j) + 1 + 1 := by omega
      have e1 : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, e0, e1,
        List.getElem?_cons_succ, List.getElem_cons_succ]
      exact ⟨h1, h2⟩

/-- Exact symbol lookup in `encInputPrefix x ++ rest` across all prefix positions `0 .. 2 * |x| + 1`. -/
theorem encInputPrefix_getElem (x : Word) (rest : List Bool) :
    (∀ i (hi : i < x.length),
      GetElem?.getElem? (encInputPrefix x ++ rest) (2 * i) = some false ∧
      GetElem?.getElem? (encInputPrefix x ++ rest) (2 * i + 1) = some (x[i]'hi)) ∧
    GetElem?.getElem? (encInputPrefix x ++ rest) (2 * x.length) = some true ∧
    GetElem?.getElem? (encInputPrefix x ++ rest) (2 * x.length + 1) = some true := by
  have hfm_len : (x.flatMap (fun b => [false, b])).length = 2 * x.length := by
    have := encInputPrefix_length x; unfold encInputPrefix at this;
      rw [List.length_append] at this; dsimp at this; omega
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := flatMap_pair_getElem x i hi
    have hlt0 : 2 * i < (encInputPrefix x).length := by simp; omega
    have hlt1 : 2 * i + 1 < (encInputPrefix x).length := by simp; omega
    have hlt0' : 2 * i < (x.flatMap (fun b => [false, b])).length := by omega
    have hlt1' : 2 * i + 1 < (x.flatMap (fun b => [false, b])).length := by omega
    rw [List.getElem?_append_left hlt0, List.getElem?_append_left hlt1]
    unfold encInputPrefix
    rw [List.getElem?_append_left hlt0', List.getElem?_append_left hlt1']
    exact ⟨h0, h1⟩
  · have hlt : 2 * x.length < (encInputPrefix x).length := by simp
    rw [List.getElem?_append_left hlt]; unfold encInputPrefix
    rw [List.getElem?_append_right (by omega)]; simp [hfm_len, Nat.sub_self]
  · have hlt : 2 * x.length + 1 < (encInputPrefix x).length := by simp
    rw [List.getElem?_append_left hlt]; unfold encInputPrefix
    rw [List.getElem?_append_right (by omega)]
    have hsub : 2 * x.length + 1 - (x.flatMap (fun b => [false, b])).length = 1 := by omega
    rw [hsub]; rfl

/-- Fixed-width `b`-bit big-endian binary encoding of `v : ℕ` (`v < 2 ^ b`). -/
def encBitsBE : ℕ → ℕ → List Bool
  | 0, _ => []
  | b + 1, v => decide ((v / 2 ^ b) % 2 = 1) :: encBitsBE b (v % 2 ^ b)

/-- `encBitsBE b v` has exact length `b`. -/
@[simp] theorem encBitsBE_length (b v : ℕ) : (encBitsBE b v).length = b := by
  induction b generalizing v with
  | zero => rfl
  | succ b ih => simp [encBitsBE, ih]

/-- Injectivity of `encBitsBE b` on `[0, 2 ^ b)`. -/
theorem encBitsBE_injective (b : ℕ) {u v : ℕ} (hu : u < 2 ^ b) (hv : v < 2 ^ b)
    (heq : encBitsBE b u = encBitsBE b v) : u = v := by
  induction b generalizing u v with
  | zero => simp at hu hv; omega
  | succ b ih =>
    simp only [encBitsBE, List.cons.injEq, decide_eq_decide] at heq
    have huq : u / 2 ^ b < 2 := Nat.div_lt_of_lt_mul (by rwa [pow_succ] at hu)
    have hvq : v / 2 ^ b < 2 := Nat.div_lt_of_lt_mul (by rwa [pow_succ] at hv)
    have hq_eq : u / 2 ^ b = v / 2 ^ b := by
      have hu01 : u / 2 ^ b = 0 ∨ u / 2 ^ b = 1 := by
        cases h : u / 2 ^ b with
        | zero => exact Or.inl rfl
        | succ k => cases k with | zero => exact Or.inr rfl | succ m => omega
      have hv01 : v / 2 ^ b = 0 ∨ v / 2 ^ b = 1 := by
        cases h : v / 2 ^ b with
        | zero => exact Or.inl rfl
        | succ k => cases k with | zero => exact Or.inr rfl | succ m => omega
      rcases hu01 with hu0 | hu1
      · rcases hv01 with hv0 | hv1
        · rw [hu0, hv0]
        · rw [hu0, hv1] at heq; simp at heq
      · rcases hv01 with hv0 | hv1
        · rw [hu1, hv0] at heq; simp at heq
        · rw [hu1, hv1]
    have hr_eq : u % 2 ^ b = v % 2 ^ b :=
      ih (Nat.mod_lt _ (Nat.two_pow_pos b)) (Nat.mod_lt _ (Nat.two_pow_pos b)) heq.2
    have hdu := Nat.div_add_mod u (2 ^ b)
    have hdv := Nat.div_add_mod v (2 ^ b)
    rw [← hdu, ← hdv, hq_eq, hr_eq]

/-- Read a `b`-bit big-endian binary field (`b = regs (uL bReg)`) from the input tape into `uL dst`,
advancing the input head by `b` cells (`NoHighScratch 9`). -/
def wReadBitsU {U : ℕ} (dst bReg : Fin U) : WProg (U + 12) :=
  .setZero (sL 8) ;;
  wAddToRaw (sL 8) (uL bReg) (sL 1) ;;
  .setZero (uL dst) ;;
  .loopDec (sL 8)
    (.setZero (sL 0) ;;
     wAddToRaw (sL 0) (uL dst) (sL 1) ;;
     wAddToRaw (uL dst) (sL 0) (sL 1) ;;
     .ifIn .fail (.moveIn .right) (.inc (uL dst) ;; .moveIn .right) .fail)

/-- `wReadBitsU` is always well-formed. -/
theorem wReadBitsU_wf {U : ℕ} (dst bReg : Fin U) : (wReadBitsU dst bReg).WF = true := by
  simp [wReadBitsU, WProg.WF, WProg.writes,
    wAddToRaw_wf (sL_ne_uL 8 bReg) (sL_ne_sL (by decide)) (uL_ne_sL bReg 1),
    wAddToRaw_wf (sL_ne_uL 0 dst) (sL_ne_sL (by decide)) (uL_ne_sL dst 1),
    wAddToRaw_wf (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide)),
    (uL_ne_sL dst 8)]

/-- `wReadBitsU` satisfies `NoHighScratch 9`. -/
theorem wReadBitsU_nhs {U : ℕ} (dst bReg : Fin U) : NoHighScratch 9 (wReadBitsU dst bReg) := by
  intro i hi
  have h0 : sL i ≠ (sL 0 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h1 : sL i ≠ (sL 1 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h8 : sL i ≠ (sL 8 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  simp [wReadBitsU, WProg.writes, h0.symm, h8.symm, (sL_ne_uL i dst).symm,
    wAddToRaw_writes_ne h8 (sL_ne_uL i bReg) h1,
    wAddToRaw_writes_ne h0 (sL_ne_uL i dst) h1,
    wAddToRaw_writes_ne (sL_ne_uL i dst) h0 h1]

/-- Exact specification of `wReadBitsU dst bReg` when `encBitsBE b v` (`v < 2 ^ b`) appears on `w`
starting at 1-based cell `ip` (`1 ≤ ip`, i.e. 0-based index `ip - 1`). -/
theorem wReadBitsU_runs {U : ℕ} (dst bReg : Fin U) (w : List Bool) (ip v : ℕ)
    (regs : Fin (U + 12) → ℕ)
    (hip1 : 1 ≤ ip)
    (hbv : v < 2 ^ regs (uL bReg))
    (hbits : ∀ j < regs (uL bReg), w[ip - 1 + j]? = GetElem?.getElem? (encBitsBE (regs (uL bReg)) v) j) :
    let b := regs (uL bReg)
    WRuns (wReadBitsU dst bReg) w ip regs true (ip + b) (UserUpd regs dst v)
      (20 * (b + 1) * (v + 2) + 12) (max (maxRegVal regs) v) := by
  intro b
  let K := max (maxRegVal regs) v
  have hK0 : maxRegVal regs ≤ K := le_max_left _ _
  have hbK : b ≤ K := le_trans (regs_le_maxRegVal regs (uL bReg)) hK0
  unfold wReadBitsU
  have s1 := wSetZero_runs_le (sL 8) w ip regs hK0
  refine WRuns.seq_sub s1 (by nlinarith) fun r1 hr1 h1K => ?_
  have s2 := (wAddToRaw_runs (sL_ne_uL 8 bReg) (sL_ne_sL (by decide)) (uL_ne_sL bReg 1) w ip r1).mono
    (fun _ h => h) le_rfl (max_le h1K (by rw [hr1]; simp [b]; omega))
  refine WRuns.seq_cut s2 (7 * b + 4) (by rw [hr1]; simp [b]) (by apply nat_le_sub; nlinarith) fun r2 hr2 h2K => ?_
  have s3 := wSetZero_runs_le (uL dst) w ip r2 h2K
  refine WRuns.seq_sub s3 (by (repeat apply nat_le_sub); nlinarith) fun r3 hr3 h3K => ?_
  have hr3_8 : r3 (sL 8) = b := by
    rw [hr3, hr2, hr1]; simp [b, sL_ne_sL (by decide : (8 : Fin 12) ≠ 1)]
  have hr3_dst : r3 (uL dst) = 0 := by rw [hr3]; simp
  have hr3_u : ∀ u : Fin U, u ≠ dst → r3 (uL u) = regs (uL u) := fun u hu => by
    rw [hr3, hr2, hr1]; simp [Function.update, uL_injective.ne hu]
  let body : WProg (U + 12) :=
    .setZero (sL 0) ;; wAddToRaw (sL 0) (uL dst) (sL 1) ;; wAddToRaw (uL dst) (sL 0) (sL 1) ;;
    .ifIn .fail (.moveIn .right) (.inc (uL dst) ;; .moveIn .right) .fail
  have hnw8 : body.writes (sL 8) = false := by
    simp [body, WProg.writes,
          (uL_ne_sL dst 8)]
  -- Helper: top `i` bits of `v < 2 ^ b` equals `v / 2 ^ (b - i)`, and `encBitsBE b v` at `i` is
  -- `decide (((v / 2 ^ (b - 1 - i)) % 2) = 1)`.
  have hbit_at : ∀ (m val idx : ℕ), idx < m →
      GetElem?.getElem? (encBitsBE m val) idx = some (decide ((val / 2 ^ (m - 1 - idx)) % 2 = 1)) := by
    intro m; induction m with
    | zero => intro _ _ h; omega
    | succ m ih =>
      intro val idx hlt
      cases idx with
      | zero => simp [encBitsBE]
      | succ j =>
        have hj : j < m := Nat.lt_of_succ_lt_succ hlt
        simp only [encBitsBE, List.getElem?_cons_succ, ih (val % 2 ^ m) j hj,
          show m + 1 - 1 - (j + 1) = m - 1 - j by omega]
        congr 2
        set e := m - 1 - j
        have he_lt : e < m := by omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt he_lt
        have hpow : 2 ^ m = 2 ^ e * (2 * 2 ^ d) := by
          rw [hd, Nat.add_assoc, pow_add, pow_add, pow_one]; ring
        have hdiv_mod : (val % 2 ^ m) / 2 ^ e = (val / 2 ^ e) % (2 * 2 ^ d) := by
          conv_rhs => rw [← Nat.div_add_mod val (2 ^ m)]
          have h1 : (2 ^ m * (val / 2 ^ m) + val % 2 ^ m) / 2 ^ e =
              (2 * 2 ^ d) * (val / 2 ^ m) + (val % 2 ^ m) / 2 ^ e := by
            have hpow' : 2 ^ m * (val / 2 ^ m) = 2 ^ e * (2 * 2 ^ d * (val / 2 ^ m)) := by
              rw [hpow]; ring
            rw [hpow', Nat.mul_add_div (Nat.two_pow_pos e)]
          rw [h1, Nat.mul_add_mod]
          exact (Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul
            (by rw [← hpow]; exact Nat.mod_lt _ (Nat.two_pow_pos m)))).symm
        rw [hdiv_mod]
        have h2dvd : 2 ∣ 2 * 2 ^ d := ⟨2 ^ d, rfl⟩
        rw [Nat.mod_mod_of_dvd _ h2dvd]
  let LInv (i : ℕ) (cur : Fin (U + 12) → ℕ) : Prop :=
    cur (uL dst) = v / 2 ^ (b - i) ∧ ∀ u : Fin U, u ≠ dst → cur (uL u) = regs (uL u)
  have hL := WRuns.loopDec_shortCircuit (rCnt := sL 8) (body := body) hnw8
    (fun _ => true) (fun i => ip + i) LInv (S_body := 16 * v + 14) (K := K) rfl
    ⟨by rw [Nat.sub_zero, Nat.div_eq_of_lt hbv, hr3_dst], hr3_u⟩ h3K
    (fun i cur hilt _ _ hcurK ⟨hdst_cur, hoth_cur⟩ => by
      rw [hr3_8] at hilt ⊢
      set c0 := Function.update cur (sL 8) (b - 1 - i)
      have hc0K : maxRegVal c0 ≤ K := maxRegVal_update_le_of_le hcurK (sL 8) (by omega)
      have hc0_dst : c0 (uL dst) = v / 2 ^ (b - i) := by simp [c0, hdst_cur]
      have hc0_oth : ∀ u : Fin U, u ≠ dst → c0 (uL u) = regs (uL u) := fun u hu => by
        simp [c0, hoth_cur u hu]
      have h2dst_le : 2 * (v / 2 ^ (b - i)) + ((v / 2 ^ (b - 1 - i)) % 2) =
          v / 2 ^ (b - (i + 1)) := by
        have hpow_split : 2 ^ (b - i) = 2 ^ (b - 1 - i) * 2 := by
          rw [show b - i = (b - 1 - i) + 1 by omega, pow_succ]
        rw [hpow_split, ← Nat.div_div_eq_div_mul, show b - (i + 1) = b - 1 - i by omega]
        have := Nat.div_add_mod (v / 2 ^ (b - 1 - i)) 2
        omega
      have hnext_le_v : v / 2 ^ (b - (i + 1)) ≤ v := Nat.div_le_self _ _
      dsimp only [body]
      have d1 := wSetZero_runs_le (sL 0) w (ip + i) c0 hc0K
      refine WRuns.seq_sub d1 (by omega) fun e1 he1 he1K => ?_
      have d2 := (wAddToRaw_runs (sL_ne_uL 0 dst) (sL_ne_sL (by decide)) (uL_ne_sL dst 1)
        w (ip + i) e1).mono (fun _ h => h) le_rfl
        (max_le he1K (by rw [he1]; simp [hc0_dst]; exact le_trans (by omega) (le_max_right _ _)))
      refine WRuns.seq_cut d2 (7 * v + 4) (by rw [he1]; simp [hc0_dst]; omega) (by omega) fun e2 he2 he2K => ?_
      have d3 := (wAddToRaw_runs (uL_ne_sL dst 0) (uL_ne_sL dst 1) (sL_ne_sL (by decide))
        w (ip + i) e2).mono (fun _ h => h) le_rfl
        (max_le he2K (by
          rw [he2, he1]; simp [hc0_dst, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1)]
          exact le_trans (by omega) (le_max_right _ _)))
      refine WRuns.seq_cut d3 (7 * v + 4)
        (by rw [he2, he1]; simp [hc0_dst, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1)]; omega) (by omega)
        fun e3 he3 he3K => ?_
      have he3_dst : e3 (uL dst) = 2 * (v / 2 ^ (b - i)) := by
        rw [he3, he2, he1]; simp [hc0_dst, sL_ne_sL (by decide : (0 : Fin 12) ≠ 1)]; omega
      have he3_oth : ∀ u : Fin U, u ≠ dst → e3 (uL u) = regs (uL u) := fun u hu => by
        rw [he3, he2, he1]; simp [Function.update, uL_injective.ne hu, hc0_oth u hu]
      -- Check inputSymAt w (ip + i)
      have hw_at : w[ip - 1 + i]? = some (decide ((v / 2 ^ (b - 1 - i)) % 2 = 1)) :=
        (hbits i hilt).trans (hbit_at b v i hilt)
      have hpos_lt : ip - 1 + i < w.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hw_at; cases hw_at
      have hsym : PNP.SHL65OfflineSpaceTMCore.inputSymAt w (ip + i) =
          .sym (decide ((v / 2 ^ (b - 1 - i)) % 2 = 1)) := by
        unfold PNP.SHL65OfflineSpaceTMCore.inputSymAt
        have hne0 : ip + i ≠ 0 := by omega
        have hlt_w : ip + i - 1 < w.length := by omega
        have hidx : ip + i - 1 = ip - 1 + i := by omega
        have hval : w[ip + i - 1]'hlt_w = decide ((v / 2 ^ (b - 1 - i)) % 2 = 1) := Option.some.inj (by
          rw [← List.getElem?_eq_getElem hlt_w, hidx]; exact hw_at)
        simp only [hne0, ↓reduceIte, hlt_w, ↓reduceDIte, hval]
      have hmov : PNP.SHL65OfflineSpaceTMCore.moveInput w.length (ip + i) .right = ip + (i + 1) := by
        dsimp only [PNP.SHL65OfflineSpaceTMCore.moveInput]; omega
      by_cases hbit1 : (v / 2 ^ (b - 1 - i)) % 2 = 1
      · simp only [hbit1, decide_true] at hsym
        refine ⟨?_, fun _ => ?_, fun _ => ?_, ?_, ?_⟩
        · dsimp only [WProg.eval]; simp [hsym]
        · dsimp only [WProg.eval]; simp [hsym, hmov]
        · dsimp only [WProg.eval]; simp only [hsym, ↓reduceIte]
          refine ⟨?_, fun u hu => by simp [Function.update, uL_injective.ne hu, he3_oth u hu]⟩
          simp only [Function.update_self, he3_dst]; omega
        · dsimp only [WProg.eval]; simp [hsym]; omega
        · dsimp only [WProg.eval]; simp only [hsym, ↓reduceIte]
          refine max_le he3K (max_le (max_le he3K (maxRegVal_update_le_of_le he3K _ ?_))
            (maxRegVal_update_le_of_le he3K _ ?_))
          · rw [he3_dst]; exact le_trans (by omega) (le_max_right _ _)
          · rw [he3_dst]; exact le_trans (by omega) (le_max_right _ _)
      · have hbit0 : (v / 2 ^ (b - 1 - i)) % 2 = 0 := by omega
        have hne1 : ¬ ((v / 2 ^ (b - 1 - i)) % 2 = 1) := hbit1
        simp only [hne1, decide_false] at hsym
        refine ⟨?_, fun _ => ?_, fun _ => ?_, ?_, ?_⟩
        · dsimp only [WProg.eval]; simp [hsym]
        · dsimp only [WProg.eval]; simp [hsym, hmov]
        · dsimp only [WProg.eval]; simp only [hsym]
          exact ⟨by rw [he3_dst]; omega, he3_oth⟩
        · dsimp only [WProg.eval]; simp [hsym]; omega
        · dsimp only [WProg.eval]; simp only [hsym]; exact max_le he3K he3K)
  dsimp only at hL
  rw [hr3_8] at hL
  have hall_true : (List.range b).all (fun _ => true) = true := by simp
  rw [hall_true] at hL
  refine hL.mono (fun r4 ⟨⟨hdst4, hoth4⟩, _⟩ u => ?_)
    (by
      have : b * (16 * v + 14 + 2) + 1 + (7 * b + 4) + 2 ≤ 20 * (b + 1) * (v + 2) + 12 := by nlinarith
      omega)
    le_rfl
  by_cases hu : u = dst
  · subst hu; simpa [Nat.sub_self] using hdst4
  · simp [hu, hoth4 u hu]

/-- Advance the read-only input head right by `regs (uL kReg)` cells (`NoHighScratch 9`). -/
def wSkipRightU {U : ℕ} (kReg : Fin U) : WProg (U + 12) :=
  .setZero (sL 8) ;;
  wAddToRaw (sL 8) (uL kReg) (sL 1) ;;
  .loopDec (sL 8) (.moveIn .right)

/-- `wSkipRightU` is always well-formed. -/
theorem wSkipRightU_wf {U : ℕ} (kReg : Fin U) : (wSkipRightU kReg).WF = true := by
  simp [wSkipRightU, WProg.WF, WProg.writes,
    wAddToRaw_wf (sL_ne_uL 8 kReg) (sL_ne_sL (by decide)) (uL_ne_sL kReg 1)]

/-- `wSkipRightU` satisfies `NoHighScratch 9`. -/
theorem wSkipRightU_nhs {U : ℕ} (kReg : Fin U) : NoHighScratch 9 (wSkipRightU kReg) := by
  intro i hi
  have h1 : sL i ≠ (sL 1 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h8 : sL i ≠ (sL 8 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  simp [wSkipRightU, WProg.writes, h8.symm, wAddToRaw_writes_ne h8 (sL_ne_uL i kReg) h1]

/-- Exact specification of `wSkipRightU kReg` when `ip + regs (uL kReg) ≤ w.length + 1`. -/
theorem wSkipRightU_runs {U : ℕ} (kReg : Fin U) (w : List Bool) (ip : ℕ)
    (regs : Fin (U + 12) → ℕ) (hle : ip + regs (uL kReg) ≤ w.length + 1) :
    let d := regs (uL kReg)
    WRuns (wSkipRightU kReg) w ip regs true (ip + d) (UserPreserved regs)
      (10 * d + 7) (maxRegVal regs) := by
  intro d
  let K := maxRegVal regs
  unfold wSkipRightU
  have s1 := wSetZero_runs_le (sL 8) w ip regs le_rfl
  refine WRuns.seq_sub s1 (by omega) fun r1 hr1 h1K => ?_
  have s2 := (wAddToRaw_runs (sL_ne_uL 8 kReg) (sL_ne_sL (by decide)) (uL_ne_sL kReg 1) w ip r1).mono
    (fun _ h => h) le_rfl
    (max_le h1K (by rw [hr1]; simp [d, regs_le_maxRegVal]))
  refine WRuns.seq_cut s2 (7 * d + 4) (by rw [hr1]; simp [d]) (by omega) fun r2 hr2 h2K => ?_
  have hr2_8 : r2 (sL 8) = d := by
    rw [hr2, hr1]; simp [d, sL_ne_sL (by decide : (8 : Fin 12) ≠ 1)]
  have hr2_u : UserPreserved regs r2 := fun u => by rw [hr2, hr1]; simp
  have hL := WRuns.loopDec_shortCircuit (rCnt := sL 8) (body := .moveIn .right) rfl
    (fun _ => true) (fun i => ip + i) (fun _ cur => UserPreserved regs cur)
    (S_body := 1) (K := K) rfl hr2_u h2K
    (fun i cur hilt _ _ hcurK hu => by
      rw [hr2_8] at hilt ⊢
      have hmov : PNP.SHL65OfflineSpaceTMCore.moveInput w.length (ip + i) .right = ip + (i + 1) := by
        dsimp only [PNP.SHL65OfflineSpaceTMCore.moveInput]; omega
      exact ⟨rfl, fun _ => hmov, fun _ => fun u => by dsimp only [WProg.eval]; simp [hu u], le_rfl,
        maxRegVal_update_le_of_le hcurK (sL 8)
          (le_trans (by omega : d - 1 - i ≤ d) (regs_le_maxRegVal regs (uL kReg)))⟩)
  dsimp only at hL
  rw [hr2_8, show (List.range d).all (fun _ => true) = true by simp] at hL
  exact hL.mono (fun _ h => h.1) (by omega) le_rfl

/-- Rewind the read-only input head to `.leftEnd` (`inPos = 0`) using any upper bound register
`regs (uL boundReg) ≥ ip` (`NoHighScratch 9`). -/
def wRewindLeftU {U : ℕ} (boundReg : Fin U) : WProg (U + 12) :=
  .setZero (sL 8) ;;
  wAddToRaw (sL 8) (uL boundReg) (sL 1) ;;
  .loopDec (sL 8) (.moveIn .left)

/-- `wRewindLeftU` is always well-formed. -/
theorem wRewindLeftU_wf {U : ℕ} (boundReg : Fin U) : (wRewindLeftU boundReg).WF = true := by
  simp [wRewindLeftU, WProg.WF, WProg.writes,
    wAddToRaw_wf (sL_ne_uL 8 boundReg) (sL_ne_sL (by decide)) (uL_ne_sL boundReg 1)]

/-- `wRewindLeftU` satisfies `NoHighScratch 9`. -/
theorem wRewindLeftU_nhs {U : ℕ} (boundReg : Fin U) : NoHighScratch 9 (wRewindLeftU boundReg) := by
  intro i hi
  have h1 : sL i ≠ (sL 1 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  have h8 : sL i ≠ (sL 8 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
  simp [wRewindLeftU, WProg.writes, h8.symm, wAddToRaw_writes_ne h8 (sL_ne_uL i boundReg) h1]

/-- Exact specification of `wRewindLeftU boundReg` when `ip ≤ regs (uL boundReg)`. -/
theorem wRewindLeftU_runs {U : ℕ} (boundReg : Fin U) (w : List Bool) (ip : ℕ)
    (regs : Fin (U + 12) → ℕ) (hle : ip ≤ regs (uL boundReg)) :
    let B := regs (uL boundReg)
    WRuns (wRewindLeftU boundReg) w ip regs true 0 (UserPreserved regs)
      (10 * B + 7) (maxRegVal regs) := by
  intro B
  let K := maxRegVal regs
  unfold wRewindLeftU
  have s1 := wSetZero_runs_le (sL 8) w ip regs le_rfl
  refine WRuns.seq_sub s1 (by omega) fun r1 hr1 h1K => ?_
  have s2 := (wAddToRaw_runs (sL_ne_uL 8 boundReg) (sL_ne_sL (by decide))
    (uL_ne_sL boundReg 1) w ip r1).mono
    (fun _ h => h) le_rfl
    (max_le h1K (by rw [hr1]; simp [B, regs_le_maxRegVal]))
  refine WRuns.seq_cut s2 (7 * B + 4) (by rw [hr1]; simp [B]) (by omega) fun r2 hr2 h2K => ?_
  have hr2_8 : r2 (sL 8) = B := by
    rw [hr2, hr1]; simp [B, sL_ne_sL (by decide : (8 : Fin 12) ≠ 1)]
  have hr2_u : UserPreserved regs r2 := fun u => by rw [hr2, hr1]; simp
  have hL := WRuns.loopDec_shortCircuit (w := w) (rCnt := sL 8) (body := .moveIn .left) rfl
    (fun _ => true) (fun i => ip - i) (fun _ cur => UserPreserved regs cur)
    (S_body := 1) (K := K) (Nat.sub_zero ip) hr2_u h2K
    (fun i cur hilt _ _ hcurK hu => by
      rw [hr2_8] at hilt ⊢
      have hmov : PNP.SHL65OfflineSpaceTMCore.moveInput w.length (ip - i) .left =
          ip - (i + 1) := by
        dsimp only [PNP.SHL65OfflineSpaceTMCore.moveInput]; omega
      exact ⟨rfl, fun _ => hmov, fun _ => fun u => by dsimp only [WProg.eval]; simp [hu u], le_rfl,
        maxRegVal_update_le_of_le hcurK (sL 8)
          (le_trans (by omega : B - 1 - i ≤ B) (regs_le_maxRegVal regs (uL boundReg)))⟩)
  dsimp only at hL
  rw [hr2_8, show (List.range B).all (fun _ => true) = true by simp,
    Nat.sub_eq_zero_of_le hle] at hL
  exact hL.mono (fun _ h => h.1) (by omega) le_rfl

/-- Encode `Option Bool` as `{0, 1, 2}` (`some false ↦ 0`, `some true ↦ 1`, `none ↦ 2`). -/
def optBoolCode : Option Bool → ℕ
  | some false => 0
  | some true => 1
  | none => 2

/-- Random-access input query on `w = encInputPrefix x ++ rest` (`NoHighScratch 9`):
given `regs (uL nReg) = x.length` and `ip = regs (uL savedIpReg)`, loads `optBoolCode x[idx]?`
into `uL dst` and restores `inPos = ip` (requires `dst ≠ savedIpReg`). -/
def wReadInputBitU {U : ℕ} (dst idxReg nReg savedIpReg : Fin U) : WProg (U + 12) :=
  wIfLtU idxReg nReg
    (wRewindLeftU savedIpReg ;;
     .setZero (sL 8) ;;
     wAddToRaw (sL 8) (uL idxReg) (sL 1) ;;
     wAddToRaw (sL 8) (uL idxReg) (sL 1) ;;
     .inc (sL 8) ;; .inc (sL 8) ;;
     .loopDec (sL 8) (.moveIn .right) ;;
     .ifIn .fail (wConstU dst 0) (wConstU dst 1) .fail ;;
     .setZero (sL 8) ;;
     wAddToRaw (sL 8) (uL nReg) (sL 1) ;;
     wAddToRaw (sL 8) (uL nReg) (sL 1) ;;
     .inc (sL 8) ;; .inc (sL 8) ;;
     .loopDec (sL 8) (.moveIn .left) ;;
     wSkipRightU savedIpReg)
    (wConstU dst 2)

/-- `wReadInputBitU` is always well-formed. -/
theorem wReadInputBitU_wf {U : ℕ} (dst idxReg nReg savedIpReg : Fin U) :
    (wReadInputBitU dst idxReg nReg savedIpReg).WF = true := by
  apply wIfLtU_wf
  · simp [WProg.WF, WProg.writes, wRewindLeftU_wf, wSkipRightU_wf, wConstU_wf,
      wAddToRaw_wf (sL_ne_uL 8 idxReg) (sL_ne_sL (by decide)) (uL_ne_sL idxReg 1),
      wAddToRaw_wf (sL_ne_uL 8 nReg) (sL_ne_sL (by decide)) (uL_ne_sL nReg 1)]
  · exact wConstU_wf dst 2

/-- `wReadInputBitU` satisfies `NoHighScratch 9`. -/
theorem wReadInputBitU_nhs {U : ℕ} (dst idxReg nReg savedIpReg : Fin U) :
    NoHighScratch 9 (wReadInputBitU dst idxReg nReg savedIpReg) := by
  apply wIfLtU_nhs (by decide)
  · intro i hi
    have h1 : sL i ≠ (sL 1 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
    have h8 : sL i ≠ (sL 8 : Fin (U + 12)) := sL_ne_sL (by intro h; subst h; omega)
    simp [WProg.writes, h8.symm,
      wRewindLeftU_nhs savedIpReg i hi, wSkipRightU_nhs savedIpReg i hi,
      (wConstU_nhs dst 0).mono (by omega) i hi, (wConstU_nhs dst 1).mono (by omega) i hi,
      wAddToRaw_writes_ne h8 (sL_ne_uL i idxReg) h1,
      wAddToRaw_writes_ne h8 (sL_ne_uL i nReg) h1]
  · exact (wConstU_nhs dst 2).mono (by omega)

/-- Exact specification of `wReadInputBitU dst idxReg nReg savedIpReg` on `encInputPrefix x ++ rest`. -/
theorem wReadInputBitU_runs {U : ℕ} {dst idxReg nReg savedIpReg : Fin U}
    (hd_ip : dst ≠ savedIpReg) (hd_n : dst ≠ nReg)
    (x : Word) (rest : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ)
    (hn : regs (uL nReg) = x.length)
    (hsip : regs (uL savedIpReg) = ip)
    (hip_le : ip ≤ (encInputPrefix x ++ rest).length + 1) :
    let idx := regs (uL idxReg)
    WRuns (wReadInputBitU dst idxReg nReg savedIpReg) (encInputPrefix x ++ rest) ip regs
      true ip (UserUpd regs dst (optBoolCode x[idx]?))
      (80 * (x.length + idx + ip + 2)) (max (maxRegVal regs) (2 * x.length + 2)) := by
  intro idx
  set w := encInputPrefix x ++ rest
  let K := max (maxRegVal regs) (2 * x.length + 2)
  have hK0 : maxRegVal regs ≤ K := le_max_left _ _
  have hw_len : 2 * x.length + 2 ≤ w.length := by
    simp [w, List.length_append]
  unfold wReadInputBitU
  refine (wIfLtU_runs idxReg nReg _ _ w ip regs (S_br := 60 * (x.length + idx + ip + 2)) hK0 (fun hlt r1 hr1 h1K => ?_)
    (fun hge r1 hr1 h1K => ?_)).mono (fun _ h => h) (by rw [hn]; omega) le_rfl
  · rw [hn] at hlt
    have hr1_sip : r1 (uL savedIpReg) = ip := (hr1 savedIpReg).trans hsip
    have hr1_idx : r1 (uL idxReg) = idx := hr1 idxReg
    have hr1_n : r1 (uL nReg) = x.length := (hr1 nReg).trans hn
    -- 1. Rewind to 0
    have s1 := (wRewindLeftU_runs savedIpReg w ip r1 (by omega)).mono
      (fun _ h => h) le_rfl h1K
    refine WRuns.seq_cut s1 (10 * ip + 7) (by rw [hr1_sip]) (by omega) fun r2 hr2 h2K => ?_
    have hr2_u : UserPreserved regs r2 := fun u => (hr2 u).trans (hr1 u)
    -- 2. Move right 2 * idx + 2 cells from 0
    have s2 := wSetZero_runs_le (sL 8) w 0 r2 h2K
    refine WRuns.seq_sub s2 (by omega) fun r3 hr3 h3K => ?_
    have s3 := (wAddToRaw_runs (sL_ne_uL 8 idxReg) (sL_ne_sL (by decide))
      (uL_ne_sL idxReg 1) w 0 r3).mono
      (fun _ h => h) le_rfl
      (max_le h3K (by rw [hr3]; simp [hr2_u idxReg, idx]; exact le_trans (by omega) (le_max_right _ _)))
    refine WRuns.seq_cut s3 (7 * idx + 4) (by rw [hr3]; simp [hr2_u idxReg, idx]) (by omega) fun r4 hr4 h4K => ?_
    have s4 := (wAddToRaw_runs (sL_ne_uL 8 idxReg) (sL_ne_sL (by decide))
      (uL_ne_sL idxReg 1) w 0 r4).mono
      (fun _ h => h) le_rfl
      (max_le h4K (by
        rw [hr4, hr3]; simp [hr2_u idxReg, idx, sL_ne_sL (by decide : (8 : Fin 12) ≠ 1)]
        exact le_trans (by omega) (le_max_right _ _)))
    refine WRuns.seq_cut s4 (7 * idx + 4) (by rw [hr4, hr3]; simp [hr2_u idxReg, idx]) (by omega) fun r5 hr5 h5K => ?_
    have hr5_8 : r5 (sL 8) = 2 * idx := by
      rw [hr5, hr4, hr3]; simp [hr2_u idxReg, idx, sL_ne_sL (by decide : (8 : Fin 12) ≠ 1)]; omega
    have s5 := wInc_runs_le (sL 8) w 0 r5 h5K (by
      rw [hr5_8]; exact le_trans (by omega) (le_max_right _ _))
    refine WRuns.seq_sub s5 (by omega) fun r6 hr6 h6K => ?_
    have hr6_8 : r6 (sL 8) = 2 * idx + 1 := by
      rw [hr6]; simp [hr5_8]
    have s6 := wInc_runs_le (sL 8) w 0 r6 h6K (by
      rw [hr6_8]; exact le_trans (by omega) (le_max_right _ _))
    refine WRuns.seq_sub s6 (by omega) fun r7 hr7 h7K => ?_
    have hr7_8 : r7 (sL 8) = 2 * idx + 2 := by
      rw [hr7, hr6, hr5, hr4, hr3]; simp [hr2_u idxReg, idx, sL_ne_sL (by decide : (8 : Fin 12) ≠ 1)]; omega
    have hr7_u : UserPreserved regs r7 := fun u => by
      rw [hr7, hr6, hr5, hr4, hr3]; simp [hr2_u u]
    have hL1 := WRuns.loopDec_shortCircuit (rCnt := sL 8) (body := .moveIn .right) rfl
      (fun _ => true) (fun j => j) (fun _ cur => UserPreserved regs cur)
      (S_body := 1) (K := K) rfl hr7_u h7K
      (fun j cur hjlt _ _ hcurK hu => by
        rw [hr7_8] at hjlt ⊢
        have hmov : PNP.SHL65OfflineSpaceTMCore.moveInput w.length j .right = j + 1 := by
          dsimp only [PNP.SHL65OfflineSpaceTMCore.moveInput]; omega
        exact ⟨rfl, fun _ => hmov, fun _ => fun u => by dsimp only [WProg.eval]; simp [hu u], le_rfl,
          maxRegVal_update_le_of_le hcurK (sL 8) (le_trans (by omega) (le_max_right _ _))⟩)
    dsimp only at hL1
    rw [hr7_8, show (List.range (2 * idx + 2)).all (fun _ => true) = true by simp] at hL1
    refine WRuns.seq_sub (hL1.mono (fun _ h => h.1) le_rfl le_rfl)
      (by omega) fun r8 hr8 h8K => ?_
    -- 3. Read symbol at cell 2 * idx + 2
    have hget := ((encInputPrefix_getElem x rest).1 idx hlt).2
    have hsym : PNP.SHL65OfflineSpaceTMCore.inputSymAt w (2 * idx + 2) = .sym (x[idx]'hlt) := by
      unfold PNP.SHL65OfflineSpaceTMCore.inputSymAt
      have hne0 : 2 * idx + 2 ≠ 0 := by omega
      have hlt_w : 2 * idx + 2 - 1 < w.length := by omega
      have hsub : 2 * idx + 2 - 1 = 2 * idx + 1 := by omega
      have hval : w[2 * idx + 2 - 1]'hlt_w = x[idx]'hlt := Option.some.inj (by
        rw [← List.getElem?_eq_getElem hlt_w, hsub]; exact hget)
      simp only [hne0, ↓reduceIte, hlt_w, ↓reduceDIte, hval]
    have hx_opt : x[idx]? = some (x[idx]'hlt) := List.getElem?_eq_getElem hlt
    have s7 : WRuns (.ifIn .fail (wConstU dst 0) (wConstU dst 1) .fail) w (2 * idx + 2) r8
        true (2 * idx + 2) (UserUpd regs dst (optBoolCode x[idx]?)) 4 K := by
      rw [hx_opt]
      cases hxb : x[idx]'hlt
      · have h0 : WRuns (wConstU dst 0) w (2 * idx + 2) r8 true (2 * idx + 2)
            (UserUpd regs dst (optBoolCode (some false))) 2 K :=
          (wConstU_runs dst 0 w (2 * idx + 2) r8).mono
            (fun r' hr' u => by
              have hu' := hr' u; by_cases hu : u = dst
              · subst hu; simp [optBoolCode] at hu' ⊢; exact hu'
              · simp [hu, hr8 u] at hu' ⊢; exact hu')
            (by omega) (max_le h8K (Nat.zero_le _))
        exact ⟨by dsimp [WProg.eval]; simp [hsym, hxb, h0.ok_eq],
          fun _ => by dsimp [WProg.eval]; simp [hsym, hxb, h0.inPos_eq rfl],
          fun _ => by dsimp [WProg.eval]; simpa [hsym, hxb] using h0.regs_prop rfl,
          by dsimp [WProg.eval]; simp only [hsym, hxb]; exact Nat.add_le_add_right h0.steps_le 2,
          by dsimp [WProg.eval]; simp only [hsym, hxb]; exact max_le h8K h0.peak_le⟩
      · have h1 : WRuns (wConstU dst 1) w (2 * idx + 2) r8 true (2 * idx + 2)
            (UserUpd regs dst (optBoolCode (some true))) 2 K :=
          (wConstU_runs dst 1 w (2 * idx + 2) r8).mono
            (fun r' hr' u => by
              have hu' := hr' u; by_cases hu : u = dst
              · subst hu; simp [optBoolCode] at hu' ⊢; exact hu'
              · simp [hu, hr8 u] at hu' ⊢; exact hu')
            (by omega) (max_le h8K (le_trans (by omega : 1 ≤ 2 * x.length + 2) (le_max_right _ _)))
        exact ⟨by dsimp [WProg.eval]; simp [hsym, hxb, h1.ok_eq],
          fun _ => by dsimp [WProg.eval]; simp [hsym, hxb, h1.inPos_eq rfl],
          fun _ => by dsimp [WProg.eval]; simpa [hsym, hxb] using h1.regs_prop rfl,
          by dsimp [WProg.eval]; simp only [hsym, hxb]; exact Nat.add_le_add_right h1.steps_le 2,
          by dsimp [WProg.eval]; simp only [hsym, hxb]; exact max_le h8K h1.peak_le⟩
    refine WRuns.seq_sub s7 (by omega) fun r9 hr9 h9K => ?_
    have hr9_n : r9 (uL nReg) = x.length := by
      have := hr9 nReg; simp [hd_n.symm, hn] at this; exact this
    have hr9_sip : r9 (uL savedIpReg) = ip := by
      have := hr9 savedIpReg; simp [hd_ip.symm, hsip] at this; exact this
    -- 4. Rewind 2 * n + 2 cells to 0
    have s8 := wSetZero_runs_le (sL 8) w (2 * idx + 2) r9 h9K
    refine WRuns.seq_sub s8 (by omega) fun r10 hr10 h10K => ?_
    have s9 := (wAddToRaw_runs (sL_ne_uL 8 nReg) (sL_ne_sL (by decide))
      (uL_ne_sL nReg 1) w (2 * idx + 2) r10).mono
      (fun _ h => h) le_rfl
      (max_le h10K (by rw [hr10]; simp [hr9_n]; exact le_trans (by omega) (le_max_right (maxRegVal regs) _)))
    refine WRuns.seq_cut s9 (7 * x.length + 4) (by rw [hr10]; simp [hr9_n]) (by omega) fun r11 hr11 h11K => ?_
    have s10 := (wAddToRaw_runs (sL_ne_uL 8 nReg) (sL_ne_sL (by decide))
      (uL_ne_sL nReg 1) w (2 * idx + 2) r11).mono
      (fun _ h => h) le_rfl
      (max_le h11K (by
        rw [hr11, hr10]; simp [hr9_n, sL_ne_sL (by decide : (8 : Fin 12) ≠ 1)]
        exact le_trans (by omega) (le_max_right (maxRegVal regs) _)))
    refine WRuns.seq_cut s10 (7 * x.length + 4) (by rw [hr11, hr10]; simp [hr9_n]) (by omega) fun r12 hr12 h12K => ?_
    have hr12_8 : r12 (sL 8) = 2 * x.length := by
      rw [hr12, hr11, hr10]; simp [hr9_n, sL_ne_sL (by decide : (8 : Fin 12) ≠ 1)]; omega
    have s11 := wInc_runs_le (sL 8) w (2 * idx + 2) r12 h12K (by
      rw [hr12_8]; exact le_trans (by omega) (le_max_right (maxRegVal regs) _))
    refine WRuns.seq_sub s11 (by omega) fun r13 hr13 h13K => ?_
    have hr13_8 : r13 (sL 8) = 2 * x.length + 1 := by rw [hr13]; simp [hr12_8]
    have s12 := wInc_runs_le (sL 8) w (2 * idx + 2) r13 h13K (by
      rw [hr13_8]; exact le_trans (by omega) (le_max_right (maxRegVal regs) _))
    refine WRuns.seq_sub s12 (by omega) fun r14 hr14 h14K => ?_
    have hr14_8 : r14 (sL 8) = 2 * x.length + 2 := by rw [hr14]; simp [hr13_8]
    have hr14_u : UserUpd regs dst (optBoolCode x[idx]?) r14 := fun u => by
      rw [hr14, hr13, hr12, hr11, hr10]; simp [hr9 u]
    have hL2 := WRuns.loopDec_shortCircuit (w := w) (rCnt := sL 8) (body := .moveIn .left) rfl
      (fun _ => true) (fun j => (2 * idx + 2) - j)
      (fun _ cur => UserUpd regs dst (optBoolCode x[idx]?) cur)
      (S_body := 1) (K := K) (Nat.sub_zero _) hr14_u h14K
      (fun j cur hjlt _ _ hcurK hu => by
        rw [hr14_8] at hjlt ⊢
        have hmov : PNP.SHL65OfflineSpaceTMCore.moveInput w.length ((2 * idx + 2) - j) .left =
            (2 * idx + 2) - (j + 1) := by
          dsimp only [PNP.SHL65OfflineSpaceTMCore.moveInput]; omega
        exact ⟨rfl, fun _ => hmov, fun _ => fun u => by dsimp only [WProg.eval]; simp [hu u], le_rfl,
          maxRegVal_update_le_of_le hcurK (sL 8) (le_trans (by omega) (le_max_right (maxRegVal regs) _))⟩)
    dsimp only at hL2
    rw [hr14_8, show (List.range (2 * x.length + 2)).all (fun _ => true) = true by simp,
      Nat.sub_eq_zero_of_le (by omega)] at hL2
    refine WRuns.seq_sub (hL2.mono (fun _ h => h.1) le_rfl le_rfl)
      (by omega) fun r15 hr15 h15K => ?_
    -- 5. Step right savedIpReg cells back to ip
    have hr15_sip : r15 (uL savedIpReg) = ip := by
      have := hr15 savedIpReg; simp [hd_ip.symm, hsip] at this; exact this
    have hskip := (wSkipRightU_runs savedIpReg w 0 r15
      (by rw [Nat.zero_add, hr15_sip]; exact hip_le)).mono
      (fun r16 hr16 u => (hr16 u).trans (hr15 u))
      (le_of_eq (by rw [hr15_sip])) h15K
    rw [show (0 : ℕ) + r15 (uL savedIpReg) = ip by rw [Nat.zero_add, hr15_sip]] at hskip
    exact hskip.mono (fun _ h => h) (by omega) le_rfl
  · rw [hn] at hge
    have hx_none : x[idx]? = none := List.getElem?_eq_none hge
    rw [hx_none]
    exact (wConstU_runs dst 2 w ip r1).mono
      (fun r2 hr2 u => (hr2 u).trans (by by_cases hu : u = dst <;> simp [hu, hr1 u, optBoolCode]))
      (by omega)
      (max_le h1K (le_trans (by omega : 2 ≤ 2 * x.length + 2) (le_max_right _ _)))

/-- Fixed 9-instruction `SRInstr` prefix-scanning header (`pc = 0 .. 8`, entering main `WProg` at
`pc = 9` and jumping to `rejPC` on malformed prefixes): scans `encInputPrefix x` from `inPos = 0`,
counts `x.length` into `r0`, and positions `inPos = 2 * x.length + 3` right after `[true, true]`. -/
def scanPrefixHeader {R : ℕ} (r0 : Fin R) (rejPC : ℕ) : List (SRInstr R) :=
  [ .moveIn .right 1,
    .branchIn rejPC 2 6 rejPC,
    .moveIn .right 3,
    .branchIn rejPC 4 4 rejPC,
    .inc r0 5,
    .moveIn .right 1,
    .moveIn .right 7,
    .branchIn rejPC rejPC 8 rejPC,
    .moveIn .right 9 ]

/-- Compile `p : WProg R` prefixed by `scanPrefixHeader r0` into a single uniform `Type 0`
`ClockedOfflineSpaceTM`. -/
noncomputable def compileWithPrefixScan {R : ℕ} (r0 : Fin R) (p : WProg R) :
    ClockedOfflineSpaceTM :=
  let body := p.compile 9
  let rejPC := 9 + body.length + 1
  canonicalizeOfflineTM (srToOfflineTM (scanPrefixHeader r0 rejPC ++ body ++ [.accept, .reject]))

/-- **Master Prefix-Scan + `WProg` → `SHL65.OfflineSpaceTM` Compilation Theorem:**
On `w = encInputPrefix x ++ rest`, `compileWithPrefixScan r0 p` scans `encInputPrefix x` to load
`x.length` into register `r0` and advance `inPos` to `2 * x.length + 3`, then executes `p` within
`S + 1` work-tape cells whenever `max x.length res.peak < 2 ^ S`. -/
theorem compileWithPrefixScan_spec {R : ℕ} (r0 : Fin R) (p : WProg R) (hwf : p.WF = true)
    (x : Word) (rest : List Bool) (S T : ℕ)
    (hpk : let res := p.eval (encInputPrefix x ++ rest) (2 * x.length + 3)
             (Function.update (fun _ => 0) r0 x.length)
           max x.length res.peak < 2 ^ S)
    (hT : let res := p.eval (encInputPrefix x ++ rest) (2 * x.length + 3)
            (Function.update (fun _ => 0) r0 x.length)
          (5 * x.length + 5 + res.steps) * (2 * S + 5) + 2 ≤ T) :
    let w := encInputPrefix x ++ rest
    let M := compileWithPrefixScan r0 p
    let res := p.eval w (2 * x.length + 3) (Function.update (fun _ => 0) r0 x.length)
    (PNP.SHL65OfflineSpaceTMCore.runCfg M.tm w T).state =
      (if res.ok then M.tm.accept else M.tm.reject) ∧
    PNP.SHL65OfflineSpaceTMCore.UsesAtMostSpace M.tm w (S + 1) := by
  intro w M res
  let body := p.compile 9
  let rejPC := 9 + body.length + 1
  let full := scanPrefixHeader r0 rejPC ++ body ++ [.accept, .reject]
  have hn_lt : x.length < 2 ^ S := lt_of_le_of_lt (le_max_left _ _) hpk
  have hpk_res : res.peak < 2 ^ S := lt_of_le_of_lt (le_max_right _ _) hpk
  have hw_len : 2 * x.length + 2 ≤ w.length := by simp [w, List.length_append]
  let hdr := scanPrefixHeader r0 rejPC
  have hhdr : ∀ idx < 9, full[idx]? = hdr[idx]? := fun idx hlt => by
    have h1 : hdr.length = 9 := rfl
    dsimp only [full, hdr]
    rw [List.append_assoc, List.getElem?_append_left (by simp [scanPrefixHeader]; omega)]
  obtain ⟨hpair, hdel0, hdel1⟩ := encInputPrefix_getElem x rest
  have hsp_zero : ∀ r, (fun _ : Fin R => 0) r < 2 ^ S := fun _ => Nat.two_pow_pos S
  have hsp_n : ∀ r, Function.update (fun _ : Fin R => 0) r0 x.length r < 2 ^ S := fun r => by
    by_cases h : r = r0
    · subst h; simpa using hn_lt
    · simp [Function.update, h, Nat.two_pow_pos S]
  have h0_1 : SRRunsTo full w S 1 ⟨0, 0, fun _ => 0⟩ ⟨1, 1, fun _ => 0⟩ := by
    have hat : full[0]? = some (.moveIn .right 1) := hhdr 0 (by omega)
    have hmov : PNP.SHL65OfflineSpaceTMCore.moveInput w.length 0 .right = 1 := by
      dsimp only [PNP.SHL65OfflineSpaceTMCore.moveInput]; omega
    exact .step (Nat.zero_le _) hsp_zero (by simp [srStep, hat, hmov])
      (.refl _ (by dsimp only; omega) hsp_zero)
  have hscan : ∀ k ≤ x.length,
      let i := x.length - k
      SRRunsTo full w S (5 * k)
        ⟨1, 2 * i + 1, Function.update (fun _ => 0) r0 i⟩
        ⟨1, 2 * x.length + 1, Function.update (fun _ => 0) r0 x.length⟩ := by
    intro k; induction k with
    | zero =>
      intro _
      dsimp only
      rw [show 5 * 0 = 0 from rfl, show x.length - 0 = x.length from Nat.sub_zero _]
      exact SRRunsTo.refl (prog := full) (w := w) (S := S) ⟨1, 2 * x.length + 1, _⟩ (by dsimp only; omega) hsp_n
    | succ k ih =>
      intro hk
      set i := x.length - (k + 1)
      have hilt : i < x.length := by omega
      have hsp_i : ∀ r, Function.update (fun _ : Fin R => 0) r0 i r < 2 ^ S := fun r => by
        by_cases h : r = r0
        · subst h; simp; omega
        · simp [Function.update, h, Nat.two_pow_pos S]
      have hsp_i1 : ∀ r, Function.update (fun _ : Fin R => 0) r0 (i + 1) r < 2 ^ S := fun r => by
        by_cases h : r = r0
        · subst h; simp; omega
        · simp [Function.update, h, Nat.two_pow_pos S]
      have hsym1 : PNP.SHL65OfflineSpaceTMCore.inputSymAt w (2 * i + 1) = .sym false := by
        unfold PNP.SHL65OfflineSpaceTMCore.inputSymAt
        have hlt1 : 2 * i + 1 - 1 < w.length := by omega
        have hval1 : w[2 * i + 1 - 1]'hlt1 = false := Option.some.inj (by
          rw [← List.getElem?_eq_getElem hlt1, show 2 * i + 1 - 1 = 2 * i by omega]
          exact (hpair i hilt).1)
        simp only [show 2 * i + 1 ≠ 0 by omega, ↓reduceIte, hlt1, ↓reduceDIte, hval1]
      have hsym2 : PNP.SHL65OfflineSpaceTMCore.inputSymAt w (2 * i + 2) = .sym (x[i]'hilt) := by
        unfold PNP.SHL65OfflineSpaceTMCore.inputSymAt
        have hlt2 : 2 * i + 2 - 1 < w.length := by omega
        have hval2 : w[2 * i + 2 - 1]'hlt2 = x[i]'hilt := Option.some.inj (by
          rw [← List.getElem?_eq_getElem hlt2, show 2 * i + 2 - 1 = 2 * i + 1 by omega]
          exact (hpair i hilt).2)
        simp only [show 2 * i + 2 ≠ 0 by omega, ↓reduceIte, hlt2, ↓reduceDIte, hval2]
      have hat1 : full[1]? = some (.branchIn rejPC 2 6 rejPC) := hhdr 1 (by omega)
      have hat2 : full[2]? = some (.moveIn .right 3) := hhdr 2 (by omega)
      have hat3 : full[3]? = some (.branchIn rejPC 4 4 rejPC) := hhdr 3 (by omega)
      have hat4 : full[4]? = some (.inc r0 5) := hhdr 4 (by omega)
      have hat5 : full[5]? = some (.moveIn .right 1) := hhdr 5 (by omega)
      have hmov1 : PNP.SHL65OfflineSpaceTMCore.moveInput w.length (2 * i + 1) .right =
          2 * i + 2 := by
        dsimp only [PNP.SHL65OfflineSpaceTMCore.moveInput]; omega
      have hmov2 : PNP.SHL65OfflineSpaceTMCore.moveInput w.length (2 * i + 2) .right =
          2 * (i + 1) + 1 := by
        dsimp only [PNP.SHL65OfflineSpaceTMCore.moveInput]; omega
      have hupd : Function.update (Function.update (fun _ : Fin R => 0) r0 i) r0
          (Function.update (fun _ : Fin R => 0) r0 i r0 + 1) =
          Function.update (fun _ : Fin R => 0) r0 (i + 1) := by
        simp [Function.update_self, Function.update_idem]
      have st1 : SRRunsTo full w S 5
          ⟨1, 2 * i + 1, Function.update (fun _ : Fin R => 0) r0 i⟩
          ⟨1, 2 * (i + 1) + 1, Function.update (fun _ : Fin R => 0) r0 (i + 1)⟩ := by
        refine .step (by dsimp only; omega) hsp_i (by dsimp only [srStep]; simp [hat1, hsym1]; rfl) ?_
        refine .step (by dsimp only; omega) hsp_i (by dsimp only [srStep]; simp [hat2, hmov1]; rfl) ?_
        refine .step (by dsimp only; omega) hsp_i
          (by cases hxb : x[i]'hilt <;> (dsimp only [srStep]; simp [hat3, hsym2, hxb]; try rfl)) ?_
        refine .step (by dsimp only; omega) hsp_i (by dsimp only [srStep]; simp [hat4, hupd]; rfl) ?_
        exact .step (by dsimp only; omega) hsp_i1 (by dsimp only [srStep]; simp [hat5, hmov2])
          (.refl _ (by dsimp only; omega) hsp_i1)
      have hrest := ih (by omega)
      have hi1 : x.length - k = i + 1 := by omega
      rw [hi1] at hrest
      simpa [show 5 + 5 * k = 5 * (k + 1) by ring] using st1.trans hrest
  have h0_fn : Function.update (fun _ : Fin R => 0) r0 0 = (fun _ => 0) := by
    funext r; by_cases h : r = r0 <;> simp [Function.update, h]
  have hscan_all : SRRunsTo full w S (5 * x.length)
      ⟨1, 1, fun _ => 0⟩ ⟨1, 2 * x.length + 1, Function.update (fun _ => 0) r0 x.length⟩ := by
    have h := hscan x.length le_rfl
    simpa [Nat.sub_self, h0_fn] using h
  have hdel_run : SRRunsTo full w S 4
      ⟨1, 2 * x.length + 1, Function.update (fun _ => 0) r0 x.length⟩
      ⟨9, 2 * x.length + 3, Function.update (fun _ => 0) r0 x.length⟩ := by
    have hsym_d0 : PNP.SHL65OfflineSpaceTMCore.inputSymAt w (2 * x.length + 1) = .sym true := by
      unfold PNP.SHL65OfflineSpaceTMCore.inputSymAt
      have hlt0 : 2 * x.length + 1 - 1 < w.length := by omega
      have hval0 : w[2 * x.length + 1 - 1]'hlt0 = true := Option.some.inj (by
        rw [← List.getElem?_eq_getElem hlt0, show 2 * x.length + 1 - 1 = 2 * x.length by omega]
        exact hdel0)
      simp only [show 2 * x.length + 1 ≠ 0 by omega, ↓reduceIte, hlt0, ↓reduceDIte, hval0]
    have hsym_d1 : PNP.SHL65OfflineSpaceTMCore.inputSymAt w (2 * x.length + 2) = .sym true := by
      unfold PNP.SHL65OfflineSpaceTMCore.inputSymAt
      have hlt1 : 2 * x.length + 2 - 1 < w.length := by omega
      have hval1 : w[2 * x.length + 2 - 1]'hlt1 = true := Option.some.inj (by
        rw [← List.getElem?_eq_getElem hlt1, show 2 * x.length + 2 - 1 = 2 * x.length + 1 by omega]
        exact hdel1)
      simp only [show 2 * x.length + 2 ≠ 0 by omega, ↓reduceIte, hlt1, ↓reduceDIte, hval1]
    have hat1 : full[1]? = some (.branchIn rejPC 2 6 rejPC) := hhdr 1 (by omega)
    have hat6 : full[6]? = some (.moveIn .right 7) := hhdr 6 (by omega)
    have hat7 : full[7]? = some (.branchIn rejPC rejPC 8 rejPC) := hhdr 7 (by omega)
    have hat8 : full[8]? = some (.moveIn .right 9) := hhdr 8 (by omega)
    have hmov6 : PNP.SHL65OfflineSpaceTMCore.moveInput w.length (2 * x.length + 1) .right =
        2 * x.length + 2 := by
      dsimp only [PNP.SHL65OfflineSpaceTMCore.moveInput]; omega
    have hmov8 : PNP.SHL65OfflineSpaceTMCore.moveInput w.length (2 * x.length + 2) .right =
        2 * x.length + 3 := by
      dsimp only [PNP.SHL65OfflineSpaceTMCore.moveInput]; omega
    refine .step (by dsimp only; omega) hsp_n (by dsimp only [srStep]; simp [hat1, hsym_d0]; rfl) ?_
    refine .step (by dsimp only; omega) hsp_n (by dsimp only [srStep]; simp [hat6, hmov6]; rfl) ?_
    refine .step (by dsimp only; omega) hsp_n (by dsimp only [srStep]; simp [hat7, hsym_d1]; rfl) ?_
    exact .step (by dsimp only; omega) hsp_n (by dsimp only [srStep]; simp [hat8, hmov8])
      (.refl _ (by dsimp only; omega) hsp_n)
  have hpre : SRRunsTo full w S (5 * x.length + 5)
      ⟨0, 0, fun _ => 0⟩ ⟨9, 2 * x.length + 3, Function.update (fun _ => 0) r0 x.length⟩ := by
    have h := (h0_1.trans hscan_all).trans hdel_run
    simpa [show 1 + 5 * x.length + 4 = 5 * x.length + 5 by omega] using h
  have hsub : ∀ i (hi : i < body.length), full[9 + i]? = some (body[i]'hi) := fun i hi => by
    have hlen1 : (scanPrefixHeader r0 rejPC).length = 9 := rfl
    have hlt1 : 9 + i < (scanPrefixHeader r0 rejPC ++ body).length := by
      rw [List.length_append, hlen1]; omega
    rw [List.getElem?_append_left hlt1, List.getElem?_append_right (by rw [hlen1]; omega)]
    simp [hlen1, List.getElem?_eq_getElem hi]
  have hruns := WProg.compile_runs full w S p 9 (2 * x.length + 3)
    (Function.update (fun _ => 0) r0 x.length) hwf hsub (by omega) hpk_res
  cases hok : res.ok with
  | true =>
    obtain ⟨tB, htB, hrunB⟩ := hruns.1 hok
    have htot := hpre.trans hrunB
    have hacc : srStep full w ⟨9 + body.length, res.inPos, res.regs⟩ = .acc := by
      have hat : full[9 + body.length]? = some .accept := by
        have hlen1 : (scanPrefixHeader r0 rejPC).length = 9 := rfl
        have hlen2 : (scanPrefixHeader r0 rejPC ++ body).length = 9 + body.length := by
          rw [List.length_append, hlen1]
        rw [List.getElem?_append_right (by rw [hlen2]), hlen2, Nat.sub_self]
        rfl
      simp [srStep, hat]
    obtain ⟨hst_t, hsp⟩ := srToOfflineTM_halts_and_space full w (acc := true) htot hacc
    obtain ⟨hst_c, hsp_c⟩ := canonicalizeOfflineTM_spec (srToOfflineTM full) w
      ((5 * x.length + 5 + tB) * (2 * S + 5) + 2) (S + 1) true hst_t hsp
    have htle : (5 * x.length + 5 + tB) * (2 * S + 5) + 2 ≤ T :=
      le_trans (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.add_le_add_left htB _)) 2) hT
    have hhalt : M.tm.isHalting
        (PNP.SHL65OfflineSpaceTMCore.runCfg M.tm w
          ((5 * x.length + 5 + tB) * (2 * S + 5) + 2)).state :=
      Or.inl hst_c
    rw [PNP.SHL65OfflineSpaceTMCore.runCfg_eq_of_isHalting M.tm w hhalt htle]
    exact ⟨hst_c, hsp_c⟩
  | false =>
    obtain ⟨tB, htB, cEnd, hrunB, hrej⟩ := hruns.2 hok
    have htot := hpre.trans hrunB
    obtain ⟨hst_t, hsp⟩ := srToOfflineTM_halts_and_space full w (acc := false) htot hrej
    obtain ⟨hst_c, hsp_c⟩ := canonicalizeOfflineTM_spec (srToOfflineTM full) w
      ((5 * x.length + 5 + tB) * (2 * S + 5) + 2) (S + 1) false hst_t hsp
    have htle : (5 * x.length + 5 + tB) * (2 * S + 5) + 2 ≤ T :=
      le_trans (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.add_le_add_left htB _)) 2) hT
    have hhalt : M.tm.isHalting
        (PNP.SHL65OfflineSpaceTMCore.runCfg M.tm w
          ((5 * x.length + 5 + tB) * (2 * S + 5) + 2)).state :=
      Or.inr hst_c
    rw [PNP.SHL65OfflineSpaceTMCore.runCfg_eq_of_isHalting M.tm w hhalt htle]
    exact ⟨hst_c, hsp_c⟩

end WProgArithmetic

end PNP.ClockedFL93LogSpaceArithCore
