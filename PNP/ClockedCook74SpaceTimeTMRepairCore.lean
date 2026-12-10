/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import PNP.Cook74PCompletenessAndTradeoffTheorem
import PNP.Hart78LogSpaceTransducerAndPadCore

/-!
# Clocked Space–Time Turing Machines and Non-Vacuous Cook (1974) Completeness

Provides formal soundness refutations of legacy unclocked `Cook74` space–time interfaces
alongside a uniform `Type 0` two-tape space–time Turing machine repair and re-anchored Cook (1974)
`P`-completeness and collapse theorems (`doi:10.1016/s0022-0000(74)80046-2`):

1. **Legacy Refutations of `Cook74PCompletenessAndTradeoffTheorem` (`Section 1`):**
   - `refute_cook74_inP_SpaceTime_universal`: generalizes `packPrefix`/`decodeBits` to place
     EVERY language `L : List Bool → Bool` inside legacy `Cook74.InP_SpaceTime`.
   - `refute_cook74_tally_inL_and_inSC`: places EVERY tally language `fun x => f x.length`
     (for arbitrary `f : Nat → Bool`) inside legacy `Cook74.InL` and `Cook74.InSC` at `c = 0`.
   - `refute_cook74_hLinP_and_hSCinP_false`: falsifies both hypotheses `(∀ L, InL L → InP_TM L)`
     and `(∀ L, InSC L → InP_TM L)` by diagonalizing `BitSpaceMachine` prefix truth tables
     against bounded-clock `PolyTimeTM` transitions.
   - `refute_cook74_logSpaceRed_tally_collapse`: reduces every tally language to every non-constant
     language via non-uniform `LogSpaceBitEval`.

2. **Uniform `Type 0` `ClockedSpaceTimeTM` & Unconditional Inclusions (`Section 2`):**
   - Models an offline read-only two-way delimited input tape (`Hart78.TapeSym`, `HeadMove`,
     `readInput`, `applyMove`) paired with a finite-alphabet work tape bounded by `S(n)` cells and
     `T(n)` steps (`ClockedDTIME_SPACE`, `ClockedDSPACE`, `ClockedInDSPACEPolyLog`,
     `ClockedInL`, `ClockedInSC`, `ClockedInP_SpaceTime`).
   - Proves `clocked_inL_subset_inSC_subset_inP_SpaceTime` unconditionally via constructive
     configuration-space Pigeonhole (`clocked_dspace_time_bound`), turning Cook's unproved/false
     bridge assumptions into proved theorems.
   - Proves `clocked_cook74_anti_collapse`: Cantor diagonal separation of `ClockedInP_SpaceTime`
     from `2^{2^ℕ}`, tally diagonal separation of `ClockedInL` from `2^ℕ`, and `T = 0`
     single-head blindness.

3. **Structured Uniform Multi-Tape Compiler (`Section 3A`):**
   - Compiles uniform `K`-worktape Turing machines (`MultiTapeMachine K g`) into `1`-worktape
     `ClockedSpaceTimeTM` and `ClockedSpaceTimeTransducer` preserving exact `1`-to-`1` work space
     (`compileMultiTape_decides`, `compileMultiTape_computes`), along with modular run
     combinators (`mt_while_run`, `mt_runSteps_seq`, `mt_finish_at_bound`) used downstream in
     `PNP.ClockedCook74PathSystemsCompletenessCore` for Cook's `P`-completeness and log-space
     closures.
-/

set_option autoImplicit false

namespace PNP.ClockedCook74SpaceTimeTMRepairCore

open PNP.Cook74PathSystemCore
open PNP.Cook74PCompletenessAndTradeoffTheorem
open PNP.Hart78LogSpaceTransducerAndPadCore hiding Word LogSpaceFn InLogSpace LogSpaceRed
  pigeonhole_nat

private theorem nat_mul_add_div_mod {k B acc : Nat} (hB : 0 < B) (hacc : acc < B) :
    (k * B + acc) / B = k ∧ (k * B + acc) % B = acc :=
  ⟨by rw [Nat.mul_comm k B, Nat.mul_add_div hB, Nat.div_eq_of_lt hacc, Nat.add_zero],
   by rw [Nat.mul_comm k B, Nat.mul_add_mod, Nat.mod_eq_of_lt hacc]⟩

private theorem nat_pow_two_gt_quad : ∀ m : Nat, 7 ≤ m → 2 * m ^ 2 + 2 < 2 ^ m
  | 7, _ => by decide
  | m + 1, hm => by
      by_cases h7 : 7 ≤ m
      · have ih := nat_pow_two_gt_quad m h7
        have : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
        have : 2 * m + 2 ≤ m ^ 2 := by nlinarith
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      · have hm7 : m = 6 := by omega
        subst hm7; decide

/-! ## Section 1: Formal Refutations of Legacy `Cook74` Carriers -/

section Cook74LegacyRefutations

private theorem packPrefix_lt (x : List Bool) : ∀ k ≤ x.length, packPrefix x k < 2 ^ k
  | 0, _ => by simp [packPrefix]
  | k + 1, hk => by
      have ih := packPrefix_lt x k (by omega)
      dsimp only [packPrefix]; rw [Nat.pow_succ]; split_ifs <;> omega

private theorem cook_testBit_add_two_pow {a k i : Nat} (ha : a < 2 ^ k) :
    Nat.testBit (a + 2 ^ k) i = (if i < k then Nat.testBit a i else decide (i = k)) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hik : i < k
  · simp only [hik, ↓reduceIte]
    have hsplit : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (a + 2 ^ k) / 2 ^ i = a / 2 ^ i + 2 ^ (k - i) := by
      rw [hsplit, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
    have heven : 2 ^ (k - i) % 2 = 0 := by
      rw [show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ]; omega
    rw [hdiv, Nat.and_comm 1 _, Nat.and_comm 1 _, Nat.and_one_is_mod, Nat.and_one_is_mod,
      show (a / 2 ^ i + 2 ^ (k - i)) % 2 = (a / 2 ^ i) % 2 by omega]
  · simp only [hik, ↓reduceIte]
    by_cases heq : i = k
    · subst heq; simp only [decide_true]
      rw [show a + 2 ^ i = 1 * 2 ^ i + a by ring,
        (nat_mul_add_div_mod (Nat.pow_pos (by decide)) ha).1]; rfl
    · have h1 : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at h1
      rw [Nat.div_eq_of_lt (show a + 2 ^ k < 2 ^ i by omega)]; simp [heq]

private theorem packPrefix_testBit (x : List Bool) :
    ∀ k ≤ x.length, ∀ i < k, Nat.testBit (packPrefix x k) i = (x[i]? == some true)
  | 0, _, _, hi => by cases hi
  | k + 1, hk, i, hi => by
      have hprev := packPrefix_lt x k (by omega)
      dsimp only [packPrefix]
      by_cases hb : x[k]? = some true
      · simp only [hb, ↓reduceIte]; rw [cook_testBit_add_two_pow hprev]
        by_cases hik : i < k
        · simp only [hik, ↓reduceIte]; exact packPrefix_testBit x k (by omega) i hik
        · have heq : i = k := by omega
          subst heq; simp [hb]
      · simp only [hb, ↓reduceIte, Nat.add_zero]
        by_cases hik : i < k
        · exact packPrefix_testBit x k (by omega) i hik
        · have heq : i = k := by omega
          subst heq
          have htest : Nat.testBit (packPrefix x i) i = false := by
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hprev]; rfl
          rw [htest]; cases hxi : x[i]? with
          | none => rfl | some b => cases b with | false => rfl | true => exact absurd hxi hb

private noncomputable def bitSpacePrefixMachine (k S : Nat → Nat)
    (_hk : ∀ n, (k n + 1) * 2 ^ k n < 2 ^ S n)
    (out : (n : Nat) → Fin (2 ^ k n) → Bool) :
    BitSpaceMachine (fun n => k n + 1) S where
  init _ := ⟨0, Nat.pow_pos (by decide)⟩
  query n st := st.val / 2 ^ k n
  step n st bit :=
    let K := k n; let pos := st.val / 2 ^ K; let acc := st.val % 2 ^ K
    if _ : pos < K then
      let acc' := match bit with | some true => acc + 2 ^ pos | _ => acc
      if hlt : (pos + 1) * 2 ^ K + acc' < 2 ^ S n then some ⟨(pos + 1) * 2 ^ K + acc', hlt⟩
      else none
    else none
  output n st := out n ⟨st.val % 2 ^ k n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

private theorem bitSpacePrefixMachine_decides (k S : Nat → Nat)
    (hk : ∀ n, (k n + 1) * 2 ^ k n < 2 ^ S n) (hkn : ∀ n, k n ≤ n)
    (out : (n : Nat) → Fin (2 ^ k n) → Bool) :
    (bitSpacePrefixMachine k S hk out).Decides (fun x =>
      out x.length ⟨packPrefix x (k x.length), packPrefix_lt x (k x.length) (hkn x.length)⟩) := by
  let M := bitSpacePrefixMachine k S hk out
  intro x; let n := x.length; let K := k n
  have hloop : ∀ r pos : Nat, pos + r = K →
      ∀ hst : pos * 2 ^ K + packPrefix x pos < 2 ^ S n,
      M.exec x (r + 1) ⟨pos * 2 ^ K + packPrefix x pos, hst⟩ =
        some (out n ⟨packPrefix x K, packPrefix_lt x K (hkn n)⟩) := by
    intro r; induction r with
    | zero =>
        intro pos hp hst; have hpk : pos = K := by omega
        subst hpk; have hpl := packPrefix_lt x K (hkn n)
        obtain ⟨hdiv, hmod⟩ := nat_mul_add_div_mod (Nat.pow_pos (by decide)) hpl (k := K)
        have hnone : M.step n ⟨K * 2 ^ K + packPrefix x K, hst⟩
            x[M.query n ⟨K * 2 ^ K + packPrefix x K, hst⟩]? = none := by
          dsimp only [M, bitSpacePrefixMachine]
          rw [show (K * 2 ^ K + packPrefix x K) / 2 ^ k n = K from hdiv]
          have hnot : ¬ (K < k n) := lt_irrefl _
          simp only [hnot, ↓reduceDIte]
        dsimp only [BitSpaceMachine.exec]; rw [hnone]
        change some (out n ⟨(K * 2 ^ K + packPrefix x K) % 2 ^ K, _⟩) = _
        congr 2; apply Fin.ext; exact hmod
    | succ r ih =>
        intro pos hp hst; have hpk : pos < K := by omega
        have hpl : packPrefix x pos < 2 ^ K :=
          lt_of_lt_of_le (packPrefix_lt x pos (by have := hkn n; omega))
            (Nat.pow_le_pow_right (by decide) (by omega))
        obtain ⟨hdiv, hmod⟩ := nat_mul_add_div_mod (Nat.pow_pos (by decide)) hpl (k := pos)
        have hnext_eq :
            (match x[pos]? with | some true => packPrefix x pos + 2 ^ pos | _ => packPrefix x pos) =
            packPrefix x (pos + 1) := by
          dsimp only [packPrefix]; cases x[pos]? with | none => simp | some b => cases b <;> simp
        have hnext_lt : (pos + 1) * 2 ^ K + packPrefix x (pos + 1) < 2 ^ S n := by
          have hp1 : packPrefix x (pos + 1) < 2 ^ K :=
            lt_of_lt_of_le (packPrefix_lt x (pos + 1) (by have := hkn n; omega))
              (Nat.pow_le_pow_right (by decide) (by omega))
          have h1 : (pos + 1) * 2 ^ K + packPrefix x (pos + 1) < (pos + 1) * 2 ^ K + 2 ^ K :=
            Nat.add_lt_add_left hp1 _
          have h2 : (pos + 1) * 2 ^ K + 2 ^ K = (pos + 2) * 2 ^ K := by ring
          have h3 : (pos + 2) * 2 ^ K ≤ (K + 1) * 2 ^ K := Nat.mul_le_mul_right _ (by omega)
          exact lt_trans (lt_of_lt_of_le (h2 ▸ h1) h3) (hk n)
        have hstep_eq : M.step n ⟨pos * 2 ^ K + packPrefix x pos, hst⟩
            x[M.query n ⟨pos * 2 ^ K + packPrefix x pos, hst⟩]? =
            some ⟨(pos + 1) * 2 ^ K + packPrefix x (pos + 1), hnext_lt⟩ := by
          dsimp only [M, bitSpacePrefixMachine]
          rw [show (pos * 2 ^ K + packPrefix x pos) / 2 ^ k n = pos from hdiv,
            show (pos * 2 ^ K + packPrefix x pos) % 2 ^ k n = packPrefix x pos from hmod]
          have hpk' : pos < k n := hpk
          have hlt' : (pos + 1) * 2 ^ k n +
              (match x[pos]? with | some true => packPrefix x pos + 2 ^ pos | _ => packPrefix x pos) < 2 ^ S n := by
            rw [hnext_eq]; exact hnext_lt
          simp only [hpk', hlt', ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; rw [hnext_eq]
        dsimp only [BitSpaceMachine.exec]; rw [hstep_eq]; exact ih (pos + 1) (by omega) hnext_lt
  have h0_lt : 0 * 2 ^ K + packPrefix x 0 < 2 ^ S n := by
    simp only [Nat.zero_mul, Nat.zero_add, packPrefix]; exact Nat.pow_pos (by decide)
  have hres := hloop K 0 (Nat.zero_add K) h0_lt
  have hhalt : ∀ f₁ f₂ st b, f₁ ≤ f₂ → M.exec x f₁ st = some b → M.exec x f₂ st = some b := by
    intro f₁; induction f₁ with
    | zero => intro _ _ _ _ h; simp [BitSpaceMachine.exec] at h
    | succ f₁ ih =>
        intro f₂ st b hle hrun; cases f₂ with
        | zero => omega
        | succ f₂ =>
            dsimp only [BitSpaceMachine.exec] at hrun ⊢
            cases hst : M.step x.length st x[M.query x.length st]? with
            | none => rw [hst] at hrun; exact hrun
            | some st' => rw [hst] at hrun; exact ih f₂ st' b (by omega) hrun
  change M.exec x (K + 1 + 1) (M.init n) = _
  rw [show M.init n = ⟨0 * 2 ^ K + packPrefix x 0, h0_lt⟩ by apply Fin.ext; simp [M, bitSpacePrefixMachine, packPrefix]]
  exact hhalt (K + 1) (K + 1 + 1) _ _ (by omega) hres

/-- **Legacy Refutation of `Cook74.InP_SpaceTime`:**
generalizing `packPrefix`/`decodeBits` places EVERY Boolean language `L : List Bool → Bool`
inside legacy `Cook74PCompletenessAndTradeoffTheorem.InP_SpaceTime L` at `c = 2, d = 1`. -/
theorem refute_cook74_inP_SpaceTime_universal (L : List Bool → Bool) :
    Cook74PCompletenessAndTradeoffTheorem.InP_SpaceTime L := by
  let S : Nat → Nat := fun n => n + Nat.log 2 (n + 2) + 2
  have hk : ∀ n, (n + 1) * 2 ^ n < 2 ^ S n := fun n => by
    have hlt : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) (n + 2)
    have h1 : (n + 1) * 2 ^ n < 2 ^ (Nat.log 2 (n + 2) + 1) * 2 ^ n :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
    rw [← Nat.pow_add, show Nat.log 2 (n + 2) + 1 + n = n + Nat.log 2 (n + 2) + 1 by omega] at h1
    exact lt_trans h1 (Nat.pow_lt_pow_right (by decide) (by dsimp only [S]; omega))
  let out : (n : Nat) → Fin (2 ^ n) → Bool := fun n idx =>
    L (List.ofFn fun i : Fin n => Nat.testBit idx.val i.val)
  have hdec := bitSpacePrefixMachine_decides (fun n => n) S hk (fun _ => le_rfl) out
  have hL : (fun x => out x.length ⟨packPrefix x x.length, packPrefix_lt x x.length le_rfl⟩) = L := by
    funext x; dsimp only [out]; congr 1
    refine List.ext_getElem (List.length_ofFn) fun i hi1 hi2 => ?_
    rw [List.getElem_ofFn, packPrefix_testBit x x.length le_rfl i hi2, List.getElem?_eq_getElem hi2]
    cases x[i] <;> rfl
  rw [hL] at hdec
  refine ⟨2, 1, dtime_space_mono (fun n => by simp; omega) (fun n => ?_) ⟨_, hdec⟩⟩
  have := Nat.log_lt_self (b := 2) (x := n + 2) (by omega)
  dsimp only [S]; simp only [Nat.pow_one]; omega

/-- **Legacy Refutation of `Cook74.InL` and `Cook74.InSC` on Tally Languages:**
every arbitrary tally language `fun x => f x.length` lies in BOTH `Cook74.InL` and
`Cook74.InSC` at `c = 0, S = 0, T = 0`. -/
theorem refute_cook74_tally_inL_and_inSC (f : Nat → Bool) :
    Cook74PCompletenessAndTradeoffTheorem.InL (fun x => f x.length) ∧
    Cook74PCompletenessAndTradeoffTheorem.InSC (fun x => f x.length) := by
  let M : BitSpaceMachine (fun _ => 0) (fun _ => 0) :=
    { init := fun _ => ⟨0, by decide⟩, query := fun _ _ => 0, step := fun _ _ _ => none, output := fun n _ => f n }
  have hDT : Cook74PCompletenessAndTradeoffTheorem.DTIME_SPACE (fun _ => 0) (fun _ => 0) (fun x => f x.length) :=
    ⟨M, fun _ => rfl⟩
  exact ⟨⟨0, dtime_space_mono (fun _ => by simp) (fun _ => by simp) hDT⟩,
    ⟨0, 0, 0, dtime_space_mono (fun _ => by simp) (fun _ => by simp) hDT⟩⟩

private def encTMDir : TMDir → Nat | .left => 0 | .stay => 1 | .right => 2
private def decTMDir : Nat → TMDir | 0 => .left | 1 => .stay | _ => .right
private theorem decTMDir_encTMDir (d : TMDir) : decTMDir (encTMDir d) = d := by cases d <;> rfl

private def encodePolyTMProtoList (q g : Nat) (M : DetTM q g) (c d : Nat) : List Nat :=
  let hdr := [q, g, M.q_init.val, M.q_acc.val, M.blank.val, M.bit0.val, M.bit1.val, c, d]
  let body := List.ofFn fun idx : Fin (q * g) =>
    have hg : 0 < g := M.blank.pos
    let s : Fin q := ⟨idx.val / g, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm q g))⟩
    let a : Fin g := ⟨idx.val % g, Nat.mod_lt _ hg⟩
    let tr := M.delta s a; Nat.pair tr.1.val (Nat.pair tr.2.1.val (encTMDir tr.2.2))
  hdr ++ body

private def encodePolyTMProto (q g : Nat) (M : DetTM q g) (c d : Nat) : Nat :=
  Encodable.encode (encodePolyTMProtoList q g M c d)

private def decodePolyTMProtoOf (raw : List Nat) : (Σ q g : Nat, DetTM q g) × Nat × Nat :=
  let q := raw.getD 0 0; let g := raw.getD 1 0
  let M : DetTM (q + 1) (g + 1) := {
    q_init := ⟨raw.getD 2 0 % (q + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    q_acc := ⟨raw.getD 3 0 % (q + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    blank := ⟨raw.getD 4 0 % (g + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    bit0 := ⟨raw.getD 5 0 % (g + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    bit1 := ⟨raw.getD 6 0 % (g + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    delta := fun s a =>
      let p1 := Nat.unpair (raw.getD (9 + (s.val * g + a.val)) 0); let p2 := Nat.unpair p1.2
      (⟨p1.1 % (q + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
       ⟨p2.1 % (g + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩, decTMDir p2.2) }
  (⟨q + 1, g + 1, M⟩, raw.getD 7 0, raw.getD 8 0)

private def decodePolyTMProto (e : Nat) : (Σ q g : Nat, DetTM q g) × Nat × Nat :=
  decodePolyTMProtoOf ((Encodable.decode (α := List Nat) e).getD [])

private noncomputable def seqDiagLen : Nat → Nat
  | 0 => let p := decodePolyTMProto 0; 2 ^ max 7 (p.2.1 + p.2.2 + 2) - 2
  | e + 1 => let p := decodePolyTMProto (e + 1); 2 ^ max 7 (p.2.1 + p.2.2 + (seqDiagLen e + 1) + 2) - 2

private theorem seqDiagLen_strictMono {a b : Nat} (hab : a < b) : seqDiagLen a < seqDiagLen b := by
  have hstep : ∀ k : Nat, seqDiagLen k < seqDiagLen (k + 1) := fun k => by
    dsimp only [seqDiagLen]
    let m := max 7 ((decodePolyTMProto (k + 1)).2.1 + (decodePolyTMProto (k + 1)).2.2 + (seqDiagLen k + 1) + 2)
    have hm7 : 7 ≤ m := le_max_left _ _
    have hpow := nat_pow_two_gt_quad m hm7
    have hge : seqDiagLen k + 3 ≤ m := by dsimp only [m]; exact le_trans (by omega) (le_max_right _ _)
    have hm2 : m ≤ 2 * m ^ 2 := by nlinarith
    have h2m : 2 ≤ 2 ^ m := le_trans (by decide : 2 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) hm7)
    change seqDiagLen k < 2 ^ m - 2; omega
  induction b with
  | zero => cases hab
  | succ b ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact hstep a
      · exact lt_trans (ih hlt) (hstep b)

private noncomputable def pickDiagTable (n e : Nat) (heq : seqDiagLen e = n) :
    { g : Fin (2 ^ min n (Nat.log 2 (n + 2))) → Bool //
      ∀ t ≤ (decodePolyTMProto e).2.1 * (n + 2) ^ (decodePolyTMProto e).2.2,
        g ≠ fun idx =>
          let M := (decodePolyTMProto e).1.2.2
          (runConfig M (List.ofFn fun i : Fin n =>
            if i.val < min n (Nat.log 2 (n + 2)) then Nat.testBit idx.val i.val else false) t).state == M.q_acc } := by
  classical
  let p := decodePolyTMProto e; let M := p.1.2.2; let c := p.2.1; let d := p.2.2
  let k := min n (Nat.log 2 (n + 2)); let B := c * (n + 2) ^ d
  let wordOf : Fin (2 ^ k) → List Bool := fun idx =>
    List.ofFn fun i : Fin n => if i.val < k then Nat.testBit idx.val i.val else false
  let imgs : Finset (Fin (2 ^ k) → Bool) :=
    (Finset.range (B + 1)).image fun t idx => (runConfig M (wordOf idx) t).state == M.q_acc
  have hcard_lt : imgs.card < (Finset.univ : Finset (Fin (2 ^ k) → Bool)).card := by
    have hm_pow : ∃ m ≥ 7, n = 2 ^ m - 2 ∧ c ≤ m ∧ d ≤ m := by
      cases he : e with
      | zero =>
          rw [he] at heq; dsimp only [seqDiagLen] at heq; let m := max 7 (c + d + 2)
          exact ⟨m, le_max_left _ _, by dsimp only [m, c, d, p]; rw [he]; exact heq.symm,
            le_trans (by omega) (le_max_right _ _), le_trans (by omega) (le_max_right _ _)⟩
      | succ e' =>
          rw [he] at heq; dsimp only [seqDiagLen] at heq; let m := max 7 (c + d + (seqDiagLen e' + 1) + 2)
          exact ⟨m, le_max_left _ _, by dsimp only [m, c, d, p]; rw [he]; exact heq.symm,
            le_trans (by omega) (le_max_right _ _), le_trans (by omega) (le_max_right _ _)⟩
    obtain ⟨m, hm7, hn_eq, hc_m, hd_m⟩ := hm_pow
    have h128 : 128 ≤ 2 ^ m := le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) hm7)
    have hn2 : n + 2 = 2 ^ m := by omega
    have hlog : Nat.log 2 (n + 2) = m := by rw [hn2, Nat.log_pow (by decide)]
    have hmn : m ≤ n := by
      have h1 := nat_pow_two_gt_quad m hm7
      have h2 : m + 2 ≤ 2 * m ^ 2 + 2 := by nlinarith
      omega
    have hkm : k = m := by dsimp only [k]; rw [hlog, Nat.min_eq_right hmn]
    have hm_pow_lt : m < 2 ^ m := by
      have hpg : ∀ u : Nat, u < 2 ^ u := fun u => by
        induction u with | zero => decide | succ u ih => rw [Nat.pow_succ]; omega
      exact hpg m
    have hmul : c * (2 ^ m) ^ d < 2 ^ m * 2 ^ (m * d) := by
      rw [← Nat.pow_mul]; exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hc_m hm_pow_lt) (Nat.pow_pos (by decide))
    have hmd : m + m * d ≤ 2 * m ^ 2 := by
      have h1 : m * d ≤ m ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_left m hd_m
      have h2 : m ≤ m ^ 2 := by nlinarith
      omega
    have h22 : 2 ^ (2 * m ^ 2 + 2) = 4 * 2 ^ (2 * m ^ 2) := by
      rw [Nat.pow_add, show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_comm]
    have hB_pow : B + 1 ≤ 2 ^ (2 * m ^ 2 + 2) := by
      have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) hmd
      have h2 := (Nat.pow_add 2 m (m * d)).symm
      have h3 : 1 ≤ 2 ^ (2 * m ^ 2) := Nat.pow_pos (by decide)
      dsimp only [B]; rw [hn2]; omega
    have hfin : B + 1 < 2 ^ (2 ^ m) :=
      lt_of_le_of_lt hB_pow (Nat.pow_lt_pow_right (by decide) (nat_pow_two_gt_quad m hm7))
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact lt_of_le_of_lt (le_trans Finset.card_image_le (by rw [Finset.card_range])) (by rw [hkm]; exact hfin)
  have hex : ∃ g : Fin (2 ^ k) → Bool, ∀ t ≤ B, g ≠ fun idx => (runConfig M (wordOf idx) t).state == M.q_acc := by
    obtain ⟨g, _, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    exact ⟨g, fun t ht hEq => hg (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), hEq.symm⟩)⟩
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

private noncomputable def diagPolyTMTable (n : Nat) :
    Fin (2 ^ min n (Nat.log 2 (n + 2))) → Bool := by
  classical
  exact if h : ∃ e : Nat, seqDiagLen e = n then (pickDiagTable n (Classical.choose h) (Classical.choose_spec h)).1
  else fun _ => false

/-- **Refutation of `Cook74` Hypotheses `(∀ L, InL L → InP_TM L)` and `(∀ L, InSC L → InP_TM L)`:**
even though legacy `InP_TM` admits arbitrary bounded `T : Nat → Nat`, a `O(log n)`-space
`BitSpaceMachine` reading `k = min n (log₂(n+2))` bits has `2^(2^k)` distinct length-`n` truth
tables while every `(q, g, M, c, d)` `PolyTimeTM` has at most `c*(n+2)^d + 1` choices of `T n`.
Hence `∃ L, Cook74.InL L ∧ Cook74.InSC L ∧ ¬ InP_TM L`. -/
theorem refute_cook74_hLinP_and_hSCinP_false :
    (¬ ∀ L : List Bool → Bool, Cook74PCompletenessAndTradeoffTheorem.InL L → InP_TM L) ∧
    (¬ ∀ L : List Bool → Bool, Cook74PCompletenessAndTradeoffTheorem.InSC L → InP_TM L) := by
  let L : List Bool → Bool := fun x =>
    let k := min x.length (Nat.log 2 (x.length + 2))
    diagPolyTMTable x.length ⟨packPrefix x k, packPrefix_lt x k (Nat.min_le_left _ _)⟩
  let S : Nat → Nat := fun n => 2 * (Nat.log 2 (n + 2) + 1) + 2
  have h2pow : ∀ n, (min n (Nat.log 2 (n + 2)) + 1) * 2 ^ min n (Nat.log 2 (n + 2)) < 2 ^ S n := fun n => by
    let k := min n (Nat.log 2 (n + 2))
    have hk_le : k ≤ Nat.log 2 (n + 2) := Nat.min_le_right _ _
    have hn_pow := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
    have hmul : (k + 1) * 2 ^ k < 2 ^ (Nat.log 2 (n + 2) + 1) * 2 ^ (Nat.log 2 (n + 2) + 1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by have := Nat.min_le_left n (Nat.log 2 (n + 2)); omega))
        (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) (by omega)) (Nat.pow_pos (by decide)))
    rw [← Nat.pow_add, ← Nat.two_mul] at hmul
    exact lt_trans hmul (Nat.pow_lt_pow_right (by decide) (by dsimp only [S]; omega))
  have hdec := bitSpacePrefixMachine_decides _ S h2pow (fun _ => Nat.min_le_left _ _) diagPolyTMTable
  have hInL : Cook74PCompletenessAndTradeoffTheorem.InL L :=
    ⟨4, dtime_space_mono (T₂ := fun n => 2 ^ (4 * (Nat.log 2 (n + 2) + 1) ^ 1))
      (S₂ := fun n => 4 * (Nat.log 2 (n + 2) + 1) ^ 1) (fun n => by
        have := Nat.lt_pow_succ_log_self (b := 2) (by decide) (n + 2)
        have : 2 ^ (Nat.log 2 (n + 2) + 1) ≤ 2 ^ (4 * (Nat.log 2 (n + 2) + 1) ^ 1) :=
          Nat.pow_le_pow_right (by decide) (by simp only [Nat.pow_one]; omega)
        have : min n (Nat.log 2 (n + 2)) + 1 ≤ n + 2 := by omega
        omega) (fun n => by dsimp only [S]; simp only [Nat.pow_one]; omega) ⟨_, hdec⟩⟩
  have hInSC : Cook74PCompletenessAndTradeoffTheorem.InSC L :=
    ⟨4, 1, 1, dtime_space_mono (T₂ := fun n => 4 * (n + 2) ^ 1)
      (S₂ := fun n => 4 * (Nat.log 2 (n + 2) + 1) ^ 1) (fun _ => by simp only [Nat.pow_one]; omega)
      (fun n => by dsimp only [S]; simp only [Nat.pow_one]; omega) ⟨_, hdec⟩⟩
  have hNotP : ¬ InP_TM L := by
    rintro ⟨P, hP⟩; obtain ⟨c, d, hbound⟩ := P.polyBound
    let e := encodePolyTMProto P.q P.g P.M c d
    let q := P.q; let g := P.g; have hq_pos : 0 < q := P.M.q_init.pos; have hg_pos : 0 < g := P.M.blank.pos
    let n := seqDiagLen e; let k := min n (Nat.log 2 (n + 2))
    let wordOf : Fin (2 ^ k) → List Bool := fun idx =>
      List.ofFn fun i : Fin n => if i.val < k then Nat.testBit idx.val i.val else false
    have hpref_word : ∀ idx : Fin (2 ^ k), packPrefix (wordOf idx) k = idx.val := fun idx => by
      have hk_n : k ≤ n := Nat.min_le_left _ _; have hlen_w : (wordOf idx).length = n := List.length_ofFn
      have hpl := packPrefix_lt (wordOf idx) k (by omega)
      apply Nat.eq_of_testBit_eq; intro i; by_cases hik : i < k
      · rw [packPrefix_testBit (wordOf idx) k (by omega) i hik, List.getElem?_eq_getElem (by omega)]
        dsimp only [wordOf]; rw [List.getElem_ofFn]; simp only [hik, ↓reduceIte]
        cases Nat.testBit idx.val i <;> rfl
      · have h1 : packPrefix (wordOf idx) k < 2 ^ i := lt_of_lt_of_le hpl (Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : idx.val < 2 ^ i := lt_of_lt_of_le idx.isLt (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]
    let raw := encodePolyTMProtoList P.q P.g P.M c d
    have hdec_e : decodePolyTMProto e = decodePolyTMProtoOf raw := by
      dsimp only [decodePolyTMProto, e, encodePolyTMProto]; simp [raw]
    let M' := (decodePolyTMProtoOf raw).1.2.2
    let hdr := [q, g, P.M.q_init.val, P.M.q_acc.val, P.M.blank.val, P.M.bit0.val, P.M.bit1.val, c, d]
    have hget : ∀ m < 9, raw.getD m 0 = hdr.getD m 0 := fun m hm => by
      dsimp only [raw, encodePolyTMProtoList]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp only [List.length_cons, List.length_nil]; omega)]; rfl
    have hM_eq : raw.getD 0 0 = q ∧ raw.getD 1 0 = g := ⟨hget 0 (by decide), hget 1 (by decide)⟩
    have hM_sim : ∀ idx : Fin (2 ^ k), ∀ t : Nat,
        P.M.acceptsAt t (wordOf idx) ↔ (decodePolyTMProto e).1.2.2.acceptsAt t (wordOf idx) := fun idx t => by
      let w := wordOf idx
      change P.M.acceptsAt t w ↔ _; rw [hdec_e]
      have hrun_inv : ∀ s : Nat,
          (runConfig P.M w s).state.val = (runConfig M' w s).state.val ∧
          (runConfig P.M w s).head = (runConfig M' w s).head ∧
          ∀ j : Nat, ((runConfig P.M w s).tape j).val = ((runConfig M' w s).tape j).val := fun s => by
        induction s with
        | zero =>
            refine ⟨?_, rfl, fun j => ?_⟩
            · dsimp only [runConfig, initConfig, M', decodePolyTMProtoOf]; rw [hget 2 (by decide), hM_eq.1]
              exact (Nat.mod_eq_of_lt (by omega : P.M.q_init.val < q + 1)).symm
            · dsimp only [runConfig, initConfig, initTapeSym, M', decodePolyTMProtoOf]
              cases w[j]? with
              | none =>
                  change P.M.blank.val = raw.getD 4 0 % (raw.getD 1 0 + 1); rw [hget 4 (by decide), hM_eq.2]
                  exact (Nat.mod_eq_of_lt (by omega : P.M.blank.val < g + 1)).symm
              | some b =>
                  cases b with
                  | false =>
                      change P.M.bit0.val = raw.getD 5 0 % (raw.getD 1 0 + 1); rw [hget 5 (by decide), hM_eq.2]
                      exact (Nat.mod_eq_of_lt (by omega : P.M.bit0.val < g + 1)).symm
                  | true =>
                      change P.M.bit1.val = raw.getD 6 0 % (raw.getD 1 0 + 1); rw [hget 6 (by decide), hM_eq.2]
                      exact (Nat.mod_eq_of_lt (by omega : P.M.bit1.val < g + 1)).symm
        | succ s ih =>
            rcases ih with ⟨hs, hh, ht⟩; dsimp only [runConfig, stepConfig]
            let s0 := (runConfig P.M w s).state; let a0 := (runConfig P.M w s).tape (runConfig P.M w s).head
            have hidx_lt : s0.val * g + a0.val < q * g := by
              have := s0.isLt; have := a0.isLt; nlinarith
            have hcode : raw.getD (9 + ((runConfig M' w s).state.val * raw.getD 1 0 +
                ((runConfig M' w s).tape (runConfig M' w s).head).val)) 0 =
                Nat.pair (P.M.delta s0 a0).1.val
                  (Nat.pair (P.M.delta s0 a0).2.1.val (encTMDir (P.M.delta s0 a0).2.2)) := by
              rw [hM_eq.2, ← hs, ← hh, ← ht (runConfig P.M w s).head]
              dsimp only [raw, encodePolyTMProtoList]; rw [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
              simp only [List.length_cons, List.length_nil]
              rw [show 9 + (s0.val * g + a0.val) - 9 = s0.val * g + a0.val by omega]
              let fnBody := List.ofFn fun idx : Fin (q * g) =>
                have hg_pos : 0 < g := P.M.blank.pos
                let s1 : Fin q := ⟨idx.val / g, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm q g))⟩
                let a1 : Fin g := ⟨idx.val % g, Nat.mod_lt _ hg_pos⟩
                let tr := P.M.delta s1 a1; Nat.pair tr.1.val (Nat.pair tr.2.1.val (encTMDir tr.2.2))
              change (fnBody[s0.val * g + a0.val]?).getD 0 = _; dsimp only [fnBody]
              simp only [List.getElem?_ofFn, hidx_lt, ↓reduceDIte, Option.getD_some]
              have hsf : (⟨(s0.val * g + a0.val) / g,
                  Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hidx_lt (Nat.mul_comm q g))⟩ : Fin q) = s0 :=
                Fin.ext (nat_mul_add_div_mod hg_pos a0.isLt).1
              have haf : (⟨(s0.val * g + a0.val) % g, Nat.mod_lt _ hg_pos⟩ : Fin g) = a0 :=
                Fin.ext (nat_mul_add_div_mod hg_pos a0.isLt).2
              rw [hsf, haf]
            have hδ : (M'.delta (runConfig M' w s).state ((runConfig M' w s).tape
                  (runConfig M' w s).head)).1.val = (P.M.delta s0 a0).1.val ∧
                (M'.delta (runConfig M' w s).state ((runConfig M' w s).tape
                  (runConfig M' w s).head)).2.1.val = (P.M.delta s0 a0).2.1.val ∧
                (M'.delta (runConfig M' w s).state ((runConfig M' w s).tape
                  (runConfig M' w s).head)).2.2 = (P.M.delta s0 a0).2.2 := by
              change (Nat.unpair (raw.getD _ 0)).1 % (raw.getD 0 0 + 1) = _ ∧
                (Nat.unpair (Nat.unpair (raw.getD _ 0)).2).1 % (raw.getD 1 0 + 1) = _ ∧
                decTMDir (Nat.unpair (Nat.unpair (raw.getD _ 0)).2).2 = _
              rw [hcode, Nat.unpair_pair, Nat.unpair_pair, hM_eq.1, hM_eq.2]
              exact ⟨Nat.mod_eq_of_lt (Nat.lt_succ_of_lt (P.M.delta s0 a0).1.isLt),
                Nat.mod_eq_of_lt (Nat.lt_succ_of_lt (P.M.delta s0 a0).2.1.isLt), decTMDir_encTMDir _⟩
            refine ⟨hδ.1.symm, ?_, fun j => ?_⟩
            · change (match (P.M.delta s0 a0).2.2 with | .left => _ | .stay => _ | .right => _) =
                match (M'.delta _ _).2.2 with | .left => _ | .stay => _ | .right => _
              rw [hδ.2.2, hh]
            · rw [apply_ite Fin.val, apply_ite Fin.val]
              by_cases hj : j = (runConfig M' w s).head
              · have hj' : j = (runConfig P.M w s).head := hj.trans hh.symm
                rw [ite_eq_left_of_eq_true _ _ (eq_true hj'), ite_eq_left_of_eq_true _ _ (eq_true hj)]
                exact hδ.2.1.symm
              · have hj' : j ≠ (runConfig P.M w s).head := fun h => hj (h.trans hh)
                rw [ite_eq_right_of_eq_false _ _ (eq_false hj'), ite_eq_right_of_eq_false _ _ (eq_false hj)]
                exact ht j
      obtain ⟨hs, _, _⟩ := hrun_inv t
      change (runConfig P.M w t).state = P.M.q_acc ↔ (runConfig M' w t).state = M'.q_acc
      have hqacc : M'.q_acc.val = P.M.q_acc.val := by
        dsimp only [M', decodePolyTMProtoOf]; rw [hget 3 (by decide), hM_eq.1]
        exact Nat.mod_eq_of_lt (Nat.lt_succ_of_lt P.M.q_acc.isLt)
      rw [Fin.ext_iff, Fin.ext_iff, hs, hqacc]
    have hdiag_diff : diagPolyTMTable n ≠ fun idx => (runConfig P.M (wordOf idx) (P.T n)).state == P.M.q_acc := by
      dsimp only [diagPolyTMTable]
      have hhex : ∃ e' : Nat, seqDiagLen e' = n := ⟨e, rfl⟩
      simp only [hhex, ↓reduceDIte]
      have heq_ch : Classical.choose hhex = e := by
        have hs := Classical.choose_spec hhex; by_contra hne
        rcases lt_trichotomy (Classical.choose hhex) e with hlt | hEq | hgt
        · exact absurd (seqDiagLen_strictMono hlt) (by rw [hs]; exact lt_irrefl n)
        · exact hne hEq
        · exact absurd (seqDiagLen_strictMono hgt) (by rw [hs]; exact lt_irrefl n)
      have hcd : (decodePolyTMProto (Classical.choose hhex)).2.1 = c ∧
          (decodePolyTMProto (Classical.choose hhex)).2.2 = d := by
        rw [heq_ch, hdec_e]; exact ⟨rfl, rfl⟩
      have hspec := (pickDiagTable n (Classical.choose hhex) (Classical.choose_spec hhex)).2 (P.T n)
        (by rw [hcd.1, hcd.2]; exact hbound n)
      intro hEq; apply hspec; funext idx; rw [congrArg (· idx) hEq]
      exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; rw [heq_ch]; exact hM_sim idx (P.T n))
    have hne : ∃ idx : Fin (2 ^ k),
        diagPolyTMTable n idx ≠ ((runConfig P.M (wordOf idx) (P.T n)).state == P.M.q_acc) := by
      by_contra hall; push Not at hall; exact hdiag_diff (funext hall)
    rcases hne with ⟨idx, hidx_ne⟩
    have hlen_w : (wordOf idx).length = n := List.length_ofFn
    have hL_eq : L (wordOf idx) = diagPolyTMTable n idx := by
      have hcong : ∀ (m : Nat) (hm : m = n) (pv : Nat) (hl : pv < 2 ^ min m (Nat.log 2 (m + 2)))
          (hpv : pv = idx.val), diagPolyTMTable m ⟨pv, hl⟩ = diagPolyTMTable n idx := by
        intro m hm pv hl hpv; subst hm; congr 1; exact Fin.ext hpv
      exact hcong (wordOf idx).length hlen_w _ _ (by simpa only [hlen_w] using hpref_word idx)
    have hP_idx := hP (wordOf idx); rw [hlen_w] at hP_idx
    have hP_dec : L (wordOf idx) = ((runConfig P.M (wordOf idx) (P.T n)).state == P.M.q_acc) := by
      cases hLv : L (wordOf idx)
      · exact (beq_false_of_ne fun hacc => by have := hP_idx.mpr hacc; rw [hLv] at this; cases this).symm
      · exact (beq_iff_eq.mpr (hP_idx.mp hLv)).symm
    exact hidx_ne (hL_eq.symm.trans hP_dec)
  exact ⟨fun h => hNotP (h L hInL), fun h => hNotP (h L hInSC)⟩

/-- **Legacy Refutation of `Cook74.LogSpaceRed`:**
non-uniform `LogSpaceBitEval` reduces EVERY tally language `fun x => f x.length` to ANY
non-constant target language `L₂`. -/
theorem refute_cook74_logSpaceRed_tally_collapse (f : Nat → Bool) (L₂ : List Bool → Bool)
    (hY : ∃ y : List Bool, L₂ y = true) (hN : ∃ z : List Bool, L₂ z = false) :
    Cook74PCompletenessAndTradeoffTheorem.LogSpaceRed (fun x => f x.length) L₂ := by
  rcases hY with ⟨y, hy⟩; rcases hN with ⟨z, hz⟩
  refine ⟨fun x => if f x.length then y else z, ⟨{
    outLen := fun n => if f n then y.length else z.length
    len_eq := fun x => by cases f x.length <;> rfl
    polyLen := ⟨max y.length z.length, 0, fun n => by cases f n <;> simp⟩
    inputIdx := fun _ _ => 0
    evalBit := fun n j _ => (if f n then y else z)[j]?
    evalBit_eq := fun _ _ => rfl }⟩, fun x => by cases hfx : f x.length <;> simp [hfx, hy, hz]⟩

end Cook74LegacyRefutations

/-! ## Section 2: Uniform `Type 0` `ClockedSpaceTimeTM`, Inclusions, and Anti-Collapse -/

section ClockedSpaceTimeModel

/-- Move a semi-infinite work-tape head coordinate (`left` clamps at cell `0`). -/
def applyWorkMove (pos : Nat) : HeadMove → Nat
  | .left => pos - 1 | .stay => pos | .right => pos + 1

/-- Configuration of a two-tape offline machine with finite control `Fin q` and work alphabet `Fin g`. -/
structure STCfg (q g : Nat) where
  -- Current control state.
  state : Fin q
  -- Read-only two-way input head coordinate in `[0, |x| + 1]`.
  inHead : Nat
  -- Work-tape head coordinate (`0` at start).
  workHead : Nat
  -- Work-tape contents indexed by cell position (`blankSym` beyond accessed cells).
  workTape : Nat → Fin g

/-- Uniform `Type 0` offline two-tape deterministic Turing machine:
one read-only two-way delimited input tape (`Hart78.TapeSym`) and one finite-alphabet read/write
work tape, with a fixed finite transition table independent of input length. -/
structure ClockedSpaceTimeTM where
  -- Number of finite-control states.
  numStates : Nat
  -- Number of work-tape symbols.
  numWorkSym : Nat
  -- Initial control state.
  initState : Fin numStates
  -- Accepting terminal control state.
  accState : Fin numStates
  -- Rejecting terminal control state.
  rejState : Fin numStates
  -- Distinguished blank work-tape symbol.
  blankSym : Fin numWorkSym
  -- Work symbol representing Boolean `false`.
  zeroSym : Fin numWorkSym
  -- Work symbol representing Boolean `true`.
  oneSym : Fin numWorkSym
  -- Total transition table `(state, inputSym, workSym) ↦ (nextState, inMove, newWorkSym, workMove)`.
  delta : Fin numStates → TapeSym → Fin numWorkSym →
    Fin numStates × HeadMove × Fin numWorkSym × HeadMove

/-- Initial configuration of a `ClockedSpaceTimeTM`. -/
def ClockedSpaceTimeTM.initCfg (M : ClockedSpaceTimeTM) : STCfg M.numStates M.numWorkSym where
  state := M.initState; inHead := 0; workHead := 0; workTape := fun _ => M.blankSym

/-- Terminal-state test (`accState` or `rejState`) for a `ClockedSpaceTimeTM`. -/
def ClockedSpaceTimeTM.haltedState (M : ClockedSpaceTimeTM) (q : Fin M.numStates) : Bool :=
  (q == M.accState) || (q == M.rejState)

/-- Single deterministic step of `M : ClockedSpaceTimeTM` on input `x` (halted states stay fixed). -/
def ClockedSpaceTimeTM.stepCfg (M : ClockedSpaceTimeTM) (x : List Bool)
    (cfg : STCfg M.numStates M.numWorkSym) : STCfg M.numStates M.numWorkSym :=
  if M.haltedState cfg.state then cfg
  else
    let res := M.delta cfg.state (readInput x cfg.inHead) (cfg.workTape cfg.workHead)
    { state := res.1, inHead := applyMove x.length cfg.inHead res.2.1,
      workHead := applyWorkMove cfg.workHead res.2.2.2,
      workTape := fun i => if i = cfg.workHead then res.2.2.1 else cfg.workTape i }

/-- Execute `t` steps of `M` on `x` starting from `cfg`. -/
def ClockedSpaceTimeTM.runSteps (M : ClockedSpaceTimeTM) (x : List Bool) :
    Nat → STCfg M.numStates M.numWorkSym → STCfg M.numStates M.numWorkSym
  | 0, cfg => cfg
  | t + 1, cfg => M.runSteps x t (M.stepCfg x cfg)

/-- Splitting `t₁ + t₂` execution steps of a `ClockedSpaceTimeTM`. -/
theorem st_runSteps_add (M : ClockedSpaceTimeTM) (x : List Bool) (t₁ t₂ : Nat)
    (cfg : STCfg M.numStates M.numWorkSym) :
    M.runSteps x (t₁ + t₂) cfg = M.runSteps x t₂ (M.runSteps x t₁ cfg) := by
  induction t₁ generalizing cfg with
  | zero => simp [ClockedSpaceTimeTM.runSteps]
  | succ t₁ ih => rw [Nat.succ_add]; exact ih (M.stepCfg x cfg)

/-- A halted configuration stays fixed forever under `ClockedSpaceTimeTM.runSteps`. -/
theorem st_runSteps_halted {M : ClockedSpaceTimeTM} {x : List Bool}
    {cfg : STCfg M.numStates M.numWorkSym} (hh : M.haltedState cfg.state = true) :
    ∀ t : Nat, M.runSteps x t cfg = cfg
  | 0 => rfl
  | t + 1 => by
      dsimp only [ClockedSpaceTimeTM.runSteps, ClockedSpaceTimeTM.stepCfg]
      simp only [hh, ↓reduceIte]; exact st_runSteps_halted hh t

/-- Halting is monotone in step budget `t` for `ClockedSpaceTimeTM`. -/
theorem st_halted_mono {M : ClockedSpaceTimeTM} {x : List Bool}
    {cfg : STCfg M.numStates M.numWorkSym} {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    (hh : M.haltedState (M.runSteps x t₁ cfg).state = true) :
    M.runSteps x t₂ cfg = M.runSteps x t₁ cfg := by
  rw [show t₂ = t₁ + (t₂ - t₁) by omega, st_runSteps_add, st_runSteps_halted hh]

/-- Input head stays in `[0, x.length + 1]` at every step from `initCfg`. -/
theorem st_runSteps_inHead_le (M : ClockedSpaceTimeTM) (x : List Bool) (t : Nat)
    {cfg : STCfg M.numStates M.numWorkSym} (hcfg : cfg.inHead ≤ x.length + 1) :
    (M.runSteps x t cfg).inHead ≤ x.length + 1 := by
  induction t generalizing cfg with
  | zero => exact hcfg
  | succ t ih =>
      apply ih; dsimp only [ClockedSpaceTimeTM.stepCfg]
      split_ifs <;> [exact hcfg; exact applyMove_le hcfg _]

/-- Work head moves by at most `1` cell per step: `workHead ≤ cfg.workHead + t`. -/
theorem st_runSteps_workHead_add (M : ClockedSpaceTimeTM) (x : List Bool) (t : Nat)
    (cfg : STCfg M.numStates M.numWorkSym) :
    (M.runSteps x t cfg).workHead ≤ cfg.workHead + t := by
  induction t generalizing cfg with
  | zero => simp [ClockedSpaceTimeTM.runSteps]
  | succ t ih =>
      have hstep : (M.stepCfg x cfg).workHead ≤ cfg.workHead + 1 := by
        dsimp only [ClockedSpaceTimeTM.stepCfg]; split_ifs
        · omega
        · cases (M.delta cfg.state (readInput x cfg.inHead) (cfg.workTape cfg.workHead)).2.2.2 <;>
            (simp [applyWorkMove]; try omega)
      exact le_trans (ih (M.stepCfg x cfg)) (by omega)

/-- Any work cell strictly beyond the maximum head excursion remains `blankSym`. -/
theorem st_runSteps_workTape_blank_above (M : ClockedSpaceTimeTM) (x : List Bool) (B : Nat) :
    ∀ (t : Nat) (cfg : STCfg M.numStates M.numWorkSym),
      (∀ s ≤ t, (M.runSteps x s cfg).workHead ≤ B) →
      (∀ j : Nat, B < j → cfg.workTape j = M.blankSym) →
      ∀ j : Nat, B < j → (M.runSteps x t cfg).workTape j = M.blankSym
  | 0, cfg, _, hblank, j, hj => hblank j hj
  | t + 1, cfg, hbound, hblank, j, hj => by
      apply st_runSteps_workTape_blank_above M x B t (M.stepCfg x cfg)
      · intro s hs; exact hbound (s + 1) (Nat.succ_le_succ hs)
      · intro i hi; dsimp only [ClockedSpaceTimeTM.stepCfg]; split_ifs
        · exact hblank i hi
        · have hw0 : cfg.workHead ≤ B := hbound 0 (Nat.zero_le _)
          have hne : i ≠ cfg.workHead := by omega
          simp [hne, hblank i hi]
      · exact hj

/-- `M.Decides T S L` asserts that for every input `x`, `M` halts within `T |x|` steps with
decision matching `L x` while keeping `workHead ≤ S |x|` at every step up to `T |x|`. -/
def ClockedSpaceTimeTM.Decides (M : ClockedSpaceTimeTM) (T S : Nat → Nat) (L : List Bool → Bool) : Prop :=
  ∀ x : List Bool,
    (∀ t ≤ T x.length, (M.runSteps x t M.initCfg).workHead ≤ S x.length) ∧
    let fin := M.runSteps x (T x.length) M.initCfg
    M.haltedState fin.state = true ∧ ((fin.state == M.accState) = L x)

/-- Uniform simultaneous deterministic time `T` and work-space `S`. -/
def ClockedDTIME_SPACE (T S : Nat → Nat) (L : List Bool → Bool) : Prop :=
  ∃ M : ClockedSpaceTimeTM, M.Decides T S L

/-- Uniform deterministic work-space `S`. -/
def ClockedDSPACE (S : Nat → Nat) (L : List Bool → Bool) : Prop :=
  ∃ M : ClockedSpaceTimeTM, ∀ x : List Bool,
    ∃ t : Nat, (∀ s ≤ t, (M.runSteps x s M.initCfg).workHead ≤ S x.length) ∧
      M.haltedState (M.runSteps x t M.initCfg).state = true ∧
      (((M.runSteps x t M.initCfg).state == M.accState) = L x)

/-- Uniform polylogarithmic space `DSPACE(log^k n)`. -/
def ClockedInDSPACEPolyLog (k : Nat) (L : List Bool → Bool) : Prop :=
  ∃ c : Nat, ClockedDSPACE (fun n => c * (Nat.log 2 (n + 2) + 1) ^ k) L

/-- Uniform deterministic logarithmic space `L = DSPACE(O(log n))`. -/
def ClockedInL (L : List Bool → Bool) : Prop := ClockedInDSPACEPolyLog 1 L

/-- Uniform Steve's Class `SC`: simultaneous polynomial time and polylogarithmic work space. -/
def ClockedInSC (L : List Bool → Bool) : Prop :=
  ∃ c k d : Nat, ClockedDTIME_SPACE (fun n => c * (n + 2) ^ d)
    (fun n => c * (Nat.log 2 (n + 2) + 1) ^ k) L

/-- Uniform polynomial time and polynomial work space (`DTIME_SPACE(poly, poly)`). -/
def ClockedInP_SpaceTime (L : List Bool → Bool) : Prop :=
  ∃ c d : Nat, ClockedDTIME_SPACE (fun n => c * (n + 2) ^ d) (fun n => c * (n + 2) ^ d) L

/-- Monotonicity of `ClockedDTIME_SPACE` in both time and space bounds. -/
theorem clocked_dtime_space_mono {T₁ T₂ S₁ S₂ : Nat → Nat} {L : List Bool → Bool}
    (hT : ∀ n, T₁ n ≤ T₂ n) (hS : ∀ n, S₁ n ≤ S₂ n) (h : ClockedDTIME_SPACE T₁ S₁ L) :
    ClockedDTIME_SPACE T₂ S₂ L := by
  obtain ⟨M, hdec⟩ := h; refine ⟨M, fun x => ?_⟩
  rcases hdec x with ⟨hsp, hhalt, hout⟩
  have hfin := st_halted_mono (hT x.length) hhalt
  refine ⟨fun t ht => ?_, by rw [hfin]; exact hhalt, by rw [hfin]; exact hout⟩
  by_cases ht1 : t ≤ T₁ x.length
  · exact le_trans (hsp t ht1) (hS x.length)
  · rw [st_halted_mono (by omega : T₁ x.length ≤ t) hhalt]; exact le_trans (hsp (T₁ x.length) le_rfl) (hS x.length)

private def encodeWorkPrefix {g : Nat} (k : Nat) (f : Nat → Fin g) : Nat :=
  match k with | 0 => 0 | k + 1 => (f k).val + g * encodeWorkPrefix k f

private theorem encodeWorkPrefix_lt {g : Nat} (hg : 0 < g) :
    ∀ (k : Nat) (f : Nat → Fin g), encodeWorkPrefix k f < g ^ k
  | 0, _ => by simp [encodeWorkPrefix]
  | k + 1, f => by
      have ih := encodeWorkPrefix_lt hg k f; dsimp only [encodeWorkPrefix]; rw [Nat.pow_succ]
      have hf := (f k).isLt
      have : g * encodeWorkPrefix k f + g ≤ g * g ^ k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left g ih
      nlinarith

private theorem encodeWorkPrefix_inj {g : Nat} (hg : 0 < g) :
    ∀ (k : Nat) (f₁ f₂ : Nat → Fin g),
      encodeWorkPrefix k f₁ = encodeWorkPrefix k f₂ → ∀ j < k, f₁ j = f₂ j
  | 0, _, _, _, _, hj => by cases hj
  | k + 1, f₁, f₂, heq, j, hj => by
      dsimp only [encodeWorkPrefix] at heq
      have h1 : (f₁ k).val = (f₂ k).val := by
        have hmod := congrArg (· % g) heq
        rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (f₁ k).isLt, Nat.mod_eq_of_lt (f₂ k).isLt] at hmod
      have h2 : encodeWorkPrefix k f₁ = encodeWorkPrefix k f₂ := by
        have hdiv := congrArg (· / g) heq
        rwa [Nat.add_mul_div_left _ _ hg, Nat.add_mul_div_left _ _ hg,
          Nat.div_eq_of_lt (f₁ k).isLt, Nat.div_eq_of_lt (f₂ k).isLt, Nat.zero_add, Nat.zero_add] at hdiv
      by_cases hjk : j = k
      · subst hjk; exact Fin.ext h1
      · exact encodeWorkPrefix_inj hg k f₁ f₂ h2 j (by omega)

private theorem st_cfg_pigeonhole {Q G : Nat} (hG : 0 < G) (n S N : Nat)
    (hN : N = Q * (n + 2) * (S + 1) * G ^ (S + 1))
    (f : Nat → STCfg Q G)
    (hf : ∀ s ≤ N, (f s).inHead ≤ n + 1 ∧ (f s).workHead ≤ S)
    (hblank : ∀ s₁ s₂ j, S + 1 ≤ j → (f s₁).workTape j = (f s₂).workTape j) :
    ∃ i j : Nat, i < j ∧ j ≤ N ∧ f i = f j := by
  let baseW := G ^ (S + 1)
  let code : Nat → Nat := fun s =>
    let c := f s
    ((c.state.val * (n + 2) + c.inHead) * (S + 1) + c.workHead) * baseW + encodeWorkPrefix (S + 1) c.workTape
  have hcode_lt : ∀ s ≤ N, code s < N := fun s hs => by
    let c := f s; have h1 := c.state.isLt; have h2 := (hf s hs).1; have h3 := (hf s hs).2
    have h4 := encodeWorkPrefix_lt hG (S + 1) c.workTape
    have h5 : c.state.val * (n + 2) + c.inHead < Q * (n + 2) := by
      have : c.state.val * (n + 2) + (n + 2) ≤ Q * (n + 2) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
      nlinarith
    have h6 : (c.state.val * (n + 2) + c.inHead) * (S + 1) + c.workHead < Q * (n + 2) * (S + 1) := by
      have : (c.state.val * (n + 2) + c.inHead) * (S + 1) + (S + 1) ≤ Q * (n + 2) * (S + 1) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h5
      nlinarith
    have h7 : ((c.state.val * (n + 2) + c.inHead) * (S + 1) + c.workHead) * baseW + baseW ≤ N := by
      rw [hN, ← Nat.succ_mul]; exact Nat.mul_le_mul_right baseW h6
    dsimp only [code, baseW] at h7 ⊢; nlinarith
  rcases PNP.Hart78LogSpaceTransducerAndPadCore.pigeonhole_nat N code hcode_lt with ⟨i, j, hij, hjN, hceq⟩
  let ci := f i; let cj := f j
  have hiN : i ≤ N := by omega
  have hpre_i := encodeWorkPrefix_lt hG (S + 1) ci.workTape
  have hpre_j := encodeWorkPrefix_lt hG (S + 1) cj.workTape
  have hpre_eq : encodeWorkPrefix (S + 1) ci.workTape = encodeWorkPrefix (S + 1) cj.workTape := by
    have hm := congrArg (· % baseW) hceq; dsimp only [code] at hm
    rwa [(nat_mul_add_div_mod (Nat.pow_pos hG) hpre_i).2,
      (nat_mul_add_div_mod (Nat.pow_pos hG) hpre_j).2] at hm
  have htop_eq : (ci.state.val * (n + 2) + ci.inHead) * (S + 1) + ci.workHead =
      (cj.state.val * (n + 2) + cj.inHead) * (S + 1) + cj.workHead := by
    have hd := congrArg (· / baseW) hceq; dsimp only [code] at hd
    rwa [(nat_mul_add_div_mod (Nat.pow_pos hG) hpre_i).1,
      (nat_mul_add_div_mod (Nat.pow_pos hG) hpre_j).1] at hd
  have hwh_i : ci.workHead < S + 1 := Nat.lt_succ_of_le (hf i hiN).2
  have hwh_j : cj.workHead < S + 1 := Nat.lt_succ_of_le (hf j hjN).2
  have hwh_eq : ci.workHead = cj.workHead := by
    have hm := congrArg (· % (S + 1)) htop_eq
    rwa [(nat_mul_add_div_mod (Nat.succ_pos S) hwh_i).2,
      (nat_mul_add_div_mod (Nat.succ_pos S) hwh_j).2] at hm
  have hsh_eq : ci.state.val * (n + 2) + ci.inHead = cj.state.val * (n + 2) + cj.inHead := by
    have hd := congrArg (· / (S + 1)) htop_eq
    rwa [(nat_mul_add_div_mod (Nat.succ_pos S) hwh_i).1,
      (nat_mul_add_div_mod (Nat.succ_pos S) hwh_j).1] at hd
  have hih_i : ci.inHead < n + 2 := Nat.lt_succ_of_le (hf i hiN).1
  have hih_j : cj.inHead < n + 2 := Nat.lt_succ_of_le (hf j hjN).1
  have hih_eq : ci.inHead = cj.inHead := by
    have hm := congrArg (· % (n + 2)) hsh_eq
    rwa [(nat_mul_add_div_mod (Nat.succ_pos _) hih_i).2,
      (nat_mul_add_div_mod (Nat.succ_pos _) hih_j).2] at hm
  have hst_eq : ci.state = cj.state := Fin.ext (by
    have hd := congrArg (· / (n + 2)) hsh_eq
    rwa [(nat_mul_add_div_mod (Nat.succ_pos _) hih_i).1,
      (nat_mul_add_div_mod (Nat.succ_pos _) hih_j).1] at hd)
  have hwt_eq : ci.workTape = cj.workTape := funext fun m => by
    by_cases hm : m < S + 1
    · exact encodeWorkPrefix_inj hG (S + 1) _ _ hpre_eq m hm
    · exact hblank i j m (by omega)
  have hstcfg_ext : ∀ (c₁ c₂ : STCfg Q G), c₁.state = c₂.state → c₁.inHead = c₂.inHead →
      c₁.workHead = c₂.workHead → c₁.workTape = c₂.workTape → c₁ = c₂ := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl rfl rfl; rfl
  exact ⟨i, j, hij, hjN, hstcfg_ext _ _ hst_eq hih_eq hwh_eq hwt_eq⟩

private theorem st_runSteps_periodic {M : ClockedSpaceTimeTM} {x : List Bool}
    {cfg : STCfg M.numStates M.numWorkSym} {i p : Nat}
    (hrep : M.runSteps x (i + p) cfg = M.runSteps x i cfg) :
    ∀ q r : Nat, M.runSteps x (i + q * p + r) cfg = M.runSteps x (i + r) cfg := fun q => by
  induction q with
  | zero => intro r; simp
  | succ q ih =>
      intro r; rw [show i + (q + 1) * p + r = (i + q * p + p) + r by rw [Nat.succ_mul]; omega, st_runSteps_add,
        ih p, hrep, ← st_runSteps_add]

/-- **Constructive Space-to-Time Pigeonhole Bound:**
any `ClockedSpaceTimeTM` halting in finite time within work-space `S` necessarily halts within
`M.numStates * (x.length + 2) * (S + 1) * M.numWorkSym ^ (S + 1)` transitions. -/
theorem clocked_dspace_time_bound {M : ClockedSpaceTimeTM} {S : Nat → Nat} {L : List Bool → Bool}
    (hdec : ∀ x : List Bool, ∃ t : Nat,
      (∀ s ≤ t, (M.runSteps x s M.initCfg).workHead ≤ S x.length) ∧
      M.haltedState (M.runSteps x t M.initCfg).state = true ∧
      (((M.runSteps x t M.initCfg).state == M.accState) = L x)) :
    M.Decides (fun n => M.numStates * (n + 2) * (S n + 1) * M.numWorkSym ^ (S n + 1)) S L := by
  intro x; rcases hdec x with ⟨t₀, hsp₀, hhalt₀, hout₀⟩
  let Sx := S x.length; let N := M.numStates * (x.length + 2) * (Sx + 1) * M.numWorkSym ^ (Sx + 1)
  have hsp_all : ∀ s : Nat, (M.runSteps x s M.initCfg).workHead ≤ Sx := fun s => by
    by_cases hs : s ≤ t₀
    · exact hsp₀ s hs
    · rw [st_halted_mono (by omega : t₀ ≤ s) hhalt₀]; exact hsp₀ t₀ le_rfl
  have hNhalt : M.haltedState (M.runSteps x N M.initCfg).state = true := by
    by_cases hN : M.haltedState (M.runSteps x N M.initCfg).state = true
    · exact hN
    · exfalso
      have hfalseLe : ∀ s ≤ N, M.haltedState (M.runSteps x s M.initCfg).state = false := fun s hs => by
        by_cases hb : M.haltedState (M.runSteps x s M.initCfg).state = true
        · exfalso; exact hN (by rw [st_halted_mono hs hb]; exact hb)
        · exact Bool.eq_false_iff.mpr hb
      obtain ⟨i, j, hij, hjN, hceq⟩ := st_cfg_pigeonhole M.blankSym.pos x.length Sx N rfl
        (fun s => M.runSteps x s M.initCfg)
        (fun s _ => ⟨st_runSteps_inHead_le M x s (Nat.zero_le _), hsp_all s⟩)
        (fun s₁ s₂ m hm => by
          have hb₁ := st_runSteps_workTape_blank_above M x Sx s₁ M.initCfg
            (fun s _ => hsp_all s) (fun _ _ => rfl) m (by omega)
          have hb₂ := st_runSteps_workTape_blank_above M x Sx s₂ M.initCfg
            (fun s _ => hsp_all s) (fun _ _ => rfl) m (by omega)
          exact hb₁.trans hb₂.symm)
      let p := j - i; have hp_pos : 0 < p := by omega
      have hrep : M.runSteps x (i + p) M.initCfg = M.runSteps x i M.initCfg := by
        rw [show i + p = j by omega]; exact hceq.symm
      have hnever : M.haltedState (M.runSteps x t₀ M.initCfg).state = false := by
        by_cases hTi : t₀ ≤ i
        · exact hfalseLe t₀ (by omega)
        · let q := (t₀ - i) / p; let r := (t₀ - i) % p
          have hdm := Nat.div_add_mod (t₀ - i) p; rw [Nat.mul_comm] at hdm
          rw [show t₀ = i + q * p + r by dsimp only [q, r]; omega, st_runSteps_periodic hrep q r]
          exact hfalseLe (i + r) (by have := Nat.mod_lt (t₀ - i) hp_pos; omega)
      rw [hhalt₀] at hnever; cases hnever
  have hagree : (M.runSteps x N M.initCfg).state = (M.runSteps x t₀ M.initCfg).state := by
    by_cases hle : N ≤ t₀
    · rw [st_halted_mono hle hNhalt]
    · rw [st_halted_mono (by omega : t₀ ≤ N) hhalt₀]
  refine ⟨fun s _ => hsp_all s, hNhalt, ?_⟩; rw [hagree]; exact hout₀

private theorem log_capacity_poly_bound (Q G c n : Nat) (hG : 0 < G) :
    Q * (n + 2) * (c * (Nat.log 2 (n + 2) + 1) ^ 1 + 1) * G ^ (c * (Nat.log 2 (n + 2) + 1) ^ 1 + 1) ≤
      max c (Q * G * 2 ^ (G * (c + 1)) * (c + 2)) * (n + 2) ^ (G * c + 2) := by
  let C := max c (Q * G * 2 ^ (G * (c + 1)) * (c + 2)); let D := G * c + 2
  have hbase_log : Nat.log 2 (n + 2) + 1 ≤ n + 2 := by have := Nat.log_lt_self (b := 2) (x := n + 2) (by omega); omega
  have hpow2 : 2 ^ (Nat.log 2 (n + 2) + 1) ≤ 2 * (n + 2) := by
    have := Nat.pow_log_le_self 2 (show n + 2 ≠ 0 by omega); rw [Nat.pow_succ, Nat.mul_comm]; omega
  have hg_pow : G ≤ 2 ^ G := by
    have hpg : ∀ u : Nat, u ≤ 2 ^ u := fun u => by
      induction u with | zero => decide | succ u ih => have : 1 ≤ 2 ^ u := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
    exact hpg G
  have hws : G ^ (c * (Nat.log 2 (n + 2) + 1) ^ 1 + 1) ≤ 2 ^ G * 2 ^ (G * c) * (n + 2) ^ (G * c) := by
    rw [Nat.pow_one]
    have h1 := le_trans (Nat.pow_le_pow_left hg_pow _) (Nat.pow_mul 2 G (c * (Nat.log 2 (n + 2) + 1) + 1)).symm.le
    refine le_trans h1 ?_
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ (G * (c * _))), Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [← Nat.mul_assoc, Nat.mul_comm (G * c) (Nat.log 2 (n + 2) + 1), Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hpow2 (G * c)
  have hSlin : c * (Nat.log 2 (n + 2) + 1) ^ 1 + 1 ≤ (c + 1) * (n + 2) := by
    simp only [Nat.pow_one]; have := Nat.mul_le_mul_left c hbase_log; nlinarith
  have hm1 : Q * (n + 2) * (c * (Nat.log 2 (n + 2) + 1) ^ 1 + 1) ≤ Q * ((c + 1) * (n + 2) ^ 2) := by
    refine le_trans (Nat.mul_le_mul_left _ hSlin) (le_of_eq (by ring))
  have hcoeff_le : Q * (c + 1) * (2 ^ G * 2 ^ (G * c)) ≤ C := by
    have hbd : 2 ^ G * 2 ^ (G * c) = 2 ^ (G * (c + 1)) := by rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have hc2 : c + 1 ≤ G * (c + 2) := by nlinarith
    have hp1 : Q * (c + 1) * 2 ^ (G * (c + 1)) ≤ Q * G * 2 ^ (G * (c + 1)) * (c + 2) :=
      le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left Q hc2)) (le_of_eq (by ring))
    rw [hbd]; exact le_trans hp1 (le_max_right _ _)
  have hexp_eq : Q * ((c + 1) * (n + 2) ^ 2) * (2 ^ G * 2 ^ (G * c) * (n + 2) ^ (G * c)) =
      (Q * (c + 1) * (2 ^ G * 2 ^ (G * c))) * (n + 2) ^ D := by
    rw [show D = 2 + G * c by dsimp only [D]; omega, Nat.pow_add]; ring
  calc _ ≤ Q * ((c + 1) * (n + 2) ^ 2) * (2 ^ G * 2 ^ (G * c) * (n + 2) ^ (G * c)) := Nat.mul_le_mul hm1 hws
    _ = _ := hexp_eq
    _ ≤ C * (n + 2) ^ D := Nat.mul_le_mul_right _ hcoeff_le

/-- **Unconditional Classical Space-Time Inclusions (`ClockedInL ⊆ ClockedInSC ⊆ ClockedInP_SpaceTime`):**
proves `ClockedInL L → ClockedInSC L` and `ClockedInSC L → ClockedInP_SpaceTime L` cleanly via
`clocked_dspace_time_bound`, turning legacy Cook74's false bridge hypotheses into proved theorems. -/
theorem clocked_inL_subset_inSC_subset_inP_SpaceTime :
    (∀ L : List Bool → Bool, ClockedInL L → ClockedInSC L) ∧
    (∀ L : List Bool → Bool, ClockedInSC L → ClockedInP_SpaceTime L) ∧
    (∀ L : List Bool → Bool, ClockedInL L → ClockedInP_SpaceTime L) := by
  have h1 : ∀ L : List Bool → Bool, ClockedInL L → ClockedInSC L := by
    intro L ⟨c, M, hdec⟩
    let C := max c (M.numStates * M.numWorkSym * 2 ^ (M.numWorkSym * (c + 1)) * (c + 2))
    let D := M.numWorkSym * c + 2
    refine ⟨C, 1, D, clocked_dtime_space_mono (T₂ := fun n => C * (n + 2) ^ D)
      (S₂ := fun n => C * (Nat.log 2 (n + 2) + 1) ^ 1)
      (fun n => log_capacity_poly_bound M.numStates M.numWorkSym c n M.blankSym.pos)
      (fun _ => Nat.mul_le_mul_right _ (le_max_left _ _))
      ⟨M, @clocked_dspace_time_bound M (fun n => c * (Nat.log 2 (n + 2) + 1) ^ 1) L hdec⟩⟩
  have h2 : ∀ L : List Bool → Bool, ClockedInSC L → ClockedInP_SpaceTime L := by
    intro L ⟨c, k, d, hdt⟩; refine ⟨c, max k d, clocked_dtime_space_mono (fun n => ?_) (fun n => ?_) hdt⟩
    · exact Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) (le_max_right k d))
    · have := Nat.log_lt_self (b := 2) (x := n + 2) (by omega)
      exact Nat.mul_le_mul_left c (le_trans (Nat.pow_le_pow_left (by omega) k)
        (Nat.pow_le_pow_right (by omega) (le_max_left k d)))
  exact ⟨h1, h2, fun L hL => h2 L (h1 L hL)⟩

private def encTapeSym : TapeSym → Fin 4
  | .leftEnd => ⟨0, by decide⟩ | .bit false => ⟨1, by decide⟩
  | .bit true => ⟨2, by decide⟩ | .rightEnd => ⟨3, by decide⟩
private def decTapeSym : Fin 4 → TapeSym
  | ⟨0, _⟩ => .leftEnd | ⟨1, _⟩ => .bit false | ⟨2, _⟩ => .bit true | ⟨3, _⟩ => .rightEnd
private theorem decTapeSym_encTapeSym (s : TapeSym) : decTapeSym (encTapeSym s) = s := by
  cases s with | leftEnd => rfl | rightEnd => rfl | bit b => cases b <;> rfl

private def encHeadMove : HeadMove → Nat | .left => 0 | .stay => 1 | .right => 2
private def decHeadMove : Nat → HeadMove | 0 => .left | 1 => .stay | _ => .right
private theorem decHeadMove_encHeadMove (m : HeadMove) : decHeadMove (encHeadMove m) = m := by cases m <;> rfl

private def encodeClockedTMList (M : ClockedSpaceTimeTM) : List Nat :=
  let hdr := [M.numStates, M.numWorkSym, M.initState.val, M.accState.val,
    M.rejState.val, M.blankSym.val, M.zeroSym.val, M.oneSym.val]
  let body := List.ofFn fun idx : Fin (M.numStates * 4 * M.numWorkSym) =>
    have hg := M.blankSym.pos
    let a : Fin M.numWorkSym := ⟨idx.val % M.numWorkSym, Nat.mod_lt _ hg⟩
    let qk := idx.val / M.numWorkSym
    have hqk : qk < M.numStates * 4 := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
    let tr := M.delta ⟨qk / 4, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hqk (Nat.mul_comm _ 4))⟩
      (decTapeSym ⟨qk % 4, Nat.mod_lt _ (by decide)⟩) a
    Nat.pair tr.1.val (Nat.pair (encHeadMove tr.2.1) (Nat.pair tr.2.2.1.val (encHeadMove tr.2.2.2)))
  hdr ++ body

private def encodeClockedTM (M : ClockedSpaceTimeTM) : Nat :=
  Encodable.encode (encodeClockedTMList M)

private def decodeClockedTMOf (raw : List Nat) : ClockedSpaceTimeTM :=
  let q := raw.getD 0 0; let g := raw.getD 1 0
  { numStates := q + 1, numWorkSym := g + 1,
    initState := ⟨raw.getD 2 0 % (q + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
    accState := ⟨raw.getD 3 0 % (q + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
    rejState := ⟨raw.getD 4 0 % (q + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
    blankSym := ⟨raw.getD 5 0 % (g + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
    zeroSym := ⟨raw.getD 6 0 % (g + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
    oneSym := ⟨raw.getD 7 0 % (g + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
    delta := fun st sym a =>
      let p1 := Nat.unpair (raw.getD (8 + ((st.val * 4 + (encTapeSym sym).val) * g + a.val)) 0)
      let p2 := Nat.unpair p1.2; let p3 := Nat.unpair p2.2
      (⟨p1.1 % (q + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩, decHeadMove p2.1,
       ⟨p3.1 % (g + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩, decHeadMove p3.2) }

private def decodeClockedTM (e : Nat) : ClockedSpaceTimeTM :=
  decodeClockedTMOf ((Encodable.decode (α := List Nat) e).getD [])

private theorem decodeClockedTM_sim (M : ClockedSpaceTimeTM) (x : List Bool) (t : Nat) :
    let M' := decodeClockedTM (encodeClockedTM M)
    ((M.runSteps x t M.initCfg).state == M.accState) = ((M'.runSteps x t M'.initCfg).state == M'.accState) := by
  let q := M.numStates; let g := M.numWorkSym; have hq := M.initState.pos; have hg := M.blankSym.pos
  let hdr := [q, g, M.initState.val, M.accState.val, M.rejState.val, M.blankSym.val, M.zeroSym.val, M.oneSym.val]
  let raw := encodeClockedTMList M; let M' := decodeClockedTMOf raw
  have hM'_eq : decodeClockedTM (encodeClockedTM M) = M' := by
    dsimp only [decodeClockedTM, encodeClockedTM]; rw [Encodable.encodek]; rfl
  rw [hM'_eq]
  have hget : ∀ m < 8, raw.getD m 0 = hdr.getD m 0 := fun m hm => by
    dsimp only [raw, encodeClockedTMList, hdr]; rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp only [List.length_cons, List.length_nil]; omega)]; rfl
  have hraw0 : raw.getD 0 0 = q := hget 0 (by decide)
  have hraw1 : raw.getD 1 0 = g := hget 1 (by decide)
  have hacc_val : M'.accState.val = M.accState.val := by
    change raw.getD 3 0 % (raw.getD 0 0 + 1) = M.accState.val; rw [hget 3 (by decide), hraw0]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_lt M.accState.isLt)
  have hrej_val : M'.rejState.val = M.rejState.val := by
    change raw.getD 4 0 % (raw.getD 0 0 + 1) = M.rejState.val; rw [hget 4 (by decide), hraw0]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_lt M.rejState.isLt)
  have hinv : ∀ (s : Nat) (c : STCfg M.numStates M.numWorkSym) (c' : STCfg M'.numStates M'.numWorkSym),
      c.state.val = c'.state.val → c.inHead = c'.inHead → c.workHead = c'.workHead →
      (∀ j, (c.workTape j).val = (c'.workTape j).val) →
      (M.runSteps x s c).state.val = (M'.runSteps x s c').state.val := by
    have hfull : ∀ (s : Nat) (c : STCfg M.numStates M.numWorkSym) (c' : STCfg M'.numStates M'.numWorkSym),
        c.state.val = c'.state.val → c.inHead = c'.inHead → c.workHead = c'.workHead →
        (∀ j, (c.workTape j).val = (c'.workTape j).val) →
        (M.runSteps x s c).state.val = (M'.runSteps x s c').state.val ∧
        (M.runSteps x s c).inHead = (M'.runSteps x s c').inHead ∧
        (M.runSteps x s c).workHead = (M'.runSteps x s c').workHead ∧
        ∀ j, ((M.runSteps x s c).workTape j).val = ((M'.runSteps x s c').workTape j).val := fun s => by
      induction s with
      | zero => intro c c' hs hi hw ht; exact ⟨hs, hi, hw, ht⟩
      | succ s ih =>
          intro c c' hs hi hw ht
          have hh_eq : M.haltedState c.state = M'.haltedState c'.state := Bool.eq_iff_iff.mpr (by
            simp only [ClockedSpaceTimeTM.haltedState, Bool.or_eq_true, beq_iff_eq, Fin.ext_iff]
            rw [hs, hacc_val, hrej_val])
          have hδ_eq : let tr := M.delta c.state (readInput x c.inHead) (c.workTape c.workHead)
              let tr' := M'.delta c'.state (readInput x c'.inHead) (c'.workTape c'.workHead)
              tr.1.val = tr'.1.val ∧ tr.2.1 = tr'.2.1 ∧ tr.2.2.1.val = tr'.2.2.1.val ∧ tr.2.2.2 = tr'.2.2.2 := by
            let sym := readInput x c.inHead
            have hidx_lt : (c.state.val * 4 + (encTapeSym sym).val) * g +
                (c.workTape c.workHead).val < q * 4 * g := by
              have : c.state.val * 4 + (encTapeSym sym).val < q * 4 := by
                have := c.state.isLt; have := (encTapeSym sym).isLt; nlinarith
              have := (c.workTape c.workHead).isLt; nlinarith
            have hcode : raw.getD (8 + ((c'.state.val * 4 + (encTapeSym (readInput x c'.inHead)).val) *
                raw.getD 1 0 + (c'.workTape c'.workHead).val)) 0 =
                Nat.pair (M.delta c.state sym (c.workTape c.workHead)).1.val
                  (Nat.pair (encHeadMove (M.delta c.state sym (c.workTape c.workHead)).2.1)
                    (Nat.pair (M.delta c.state sym (c.workTape c.workHead)).2.2.1.val
                      (encHeadMove (M.delta c.state sym (c.workTape c.workHead)).2.2.2))) := by
              rw [hraw1, show readInput x c'.inHead = sym by rw [← hi], ← hs, ← hw, ← ht c.workHead]
              dsimp only [raw, encodeClockedTMList]; rw [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
              simp only [List.length_cons, List.length_nil]
              rw [show 8 + ((c.state.val * 4 + (encTapeSym sym).val) * g + (c.workTape c.workHead).val) - 8 =
                (c.state.val * 4 + (encTapeSym sym).val) * g + (c.workTape c.workHead).val by omega]
              let fnBody := List.ofFn fun idx : Fin (q * 4 * g) =>
                have hg := M.blankSym.pos
                let a : Fin g := ⟨idx.val % g, Nat.mod_lt _ hg⟩; let qk := idx.val / g
                have hqk : qk < q * 4 := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
                let tr := M.delta ⟨qk / 4, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hqk (Nat.mul_comm _ 4))⟩
                  (decTapeSym ⟨qk % 4, Nat.mod_lt _ (by decide)⟩) a
                Nat.pair tr.1.val (Nat.pair (encHeadMove tr.2.1) (Nat.pair tr.2.2.1.val (encHeadMove tr.2.2.2)))
              change (fnBody[_]?).getD 0 = _; dsimp only [fnBody]
              have hidx_lt' : (c.state.val * 4 + (encTapeSym sym).val) * g +
                  (c.workTape c.workHead).val < q * 4 * g := hidx_lt
              simp only [List.getElem?_ofFn, hidx_lt', ↓reduceDIte, Option.getD_some]
              have hp1 := nat_mul_add_div_mod hg (c.workTape c.workHead).isLt
                (k := c.state.val * 4 + (encTapeSym sym).val)
              have hp2 := nat_mul_add_div_mod (by decide : 0 < 4) (encTapeSym sym).isLt (k := c.state.val)
              have haf : (⟨((c.state.val * 4 + (encTapeSym sym).val) * g + (c.workTape c.workHead).val) % g,
                  Nat.mod_lt _ hg⟩ : Fin g) = c.workTape c.workHead := Fin.ext hp1.2
              have hsf : (⟨((c.state.val * 4 + (encTapeSym sym).val) * g + (c.workTape c.workHead).val) / g % 4,
                  Nat.mod_lt _ (by decide)⟩ : Fin 4) = encTapeSym sym := Fin.ext (by dsimp only; rw [hp1.1, hp2.2])
              have hstf : (⟨((c.state.val * 4 + (encTapeSym sym).val) * g + (c.workTape c.workHead).val) / g / 4,
                  Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (Nat.div_lt_of_lt_mul
                    (lt_of_lt_of_eq hidx_lt' (Nat.mul_comm _ _))) (Nat.mul_comm _ 4))⟩ : Fin q) = c.state :=
                Fin.ext (by dsimp only; rw [hp1.1, hp2.1])
              rw [haf, hsf, hstf, decTapeSym_encTapeSym]
            dsimp only [M', decodeClockedTMOf]
            rw [hcode, Nat.unpair_pair, Nat.unpair_pair, Nat.unpair_pair, hraw0, hraw1]
            exact ⟨(Nat.mod_eq_of_lt (Nat.lt_succ_of_lt (M.delta _ _ _).1.isLt)).symm, (decHeadMove_encHeadMove _).symm,
              (Nat.mod_eq_of_lt (Nat.lt_succ_of_lt (M.delta _ _ _).2.2.1.isLt)).symm, (decHeadMove_encHeadMove _).symm⟩
          have hd1 := hδ_eq.1; have hd2 := hδ_eq.2.1; have hd3 := hδ_eq.2.2.1; have hd4 := hδ_eq.2.2.2
          by_cases hh : M.haltedState c.state = true
          · apply ih <;> dsimp only [ClockedSpaceTimeTM.stepCfg] <;> simp [hh, hh_eq ▸ hh, hs, hi, hw, ht]
          · have hhf : M'.haltedState c'.state = false := by rw [← hh_eq]; exact Bool.eq_false_iff.mpr hh
            apply ih <;> dsimp only [ClockedSpaceTimeTM.stepCfg] <;> simp only [hh, hhf, Bool.false_eq_true, ↓reduceIte]
            · exact hd1
            · rw [← hd2, hi]
            · rw [← hd4, hw]
            · intro j; rw [apply_ite Fin.val, apply_ite Fin.val]
              by_cases hj : j = c'.workHead
              · subst hj; rw [← hw] at hd3 ⊢; simp [hd3]
              · have hj' : j ≠ c.workHead := fun h => hj (h.trans hw)
                simp only [hj, hj', ↓reduceIte]; exact ht j
    exact fun s c c' hs hi hw ht => (hfull s c c' hs hi hw ht).1
  have hs := hinv t M.initCfg M'.initCfg
    (by change M.initState.val = raw.getD 2 0 % (raw.getD 0 0 + 1); rw [hget 2 (by decide), hraw0]
        exact (Nat.mod_eq_of_lt (Nat.lt_succ_of_lt M.initState.isLt)).symm)
    rfl rfl
    (fun _ => by change M.blankSym.val = raw.getD 5 0 % (raw.getD 1 0 + 1); rw [hget 5 (by decide), hraw1]
                 exact (Nat.mod_eq_of_lt (Nat.lt_succ_of_lt M.blankSym.isLt)).symm)
  exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, Fin.ext_iff]; rw [hs, hacc_val])

private def diagTallyStepFn (n : Nat) : Bool :=
  let (eM, cd) := n.unpair; let (c, d) := cd.unpair; let M := decodeClockedTM eM
  !((M.runSteps (List.replicate n false) (c * (n + 2) ^ d) M.initCfg).state == M.accState)

/-- **Unconditional Anti-Collapse for Uniform `ClockedSpaceTimeTM` Classes (`clocked_cook74_anti_collapse`):**
1. Cantor diagonalization yields an explicit tally language `fun x => diagTallyStepFn x.length`
   outside `ClockedInP_SpaceTime` (and hence outside `ClockedInSC` and `ClockedInL`), refuting
   both arbitrary-language collapse and tally-language collapse.
2. `T = 0` single-step blindness: no zero-step `ClockedSpaceTimeTM` can decide any non-constant
   language (`∃ x y, L x ≠ L y`). -/
theorem clocked_cook74_anti_collapse :
    (∃ f : Nat → Bool, ¬ ClockedInP_SpaceTime (fun x => f x.length) ∧
      ¬ ClockedInSC (fun x => f x.length) ∧ ¬ ClockedInL (fun x => f x.length)) ∧
    (∃ L : List Bool → Bool, ¬ ClockedInP_SpaceTime L) ∧
    (∀ (S : Nat → Nat) (L : List Bool → Bool),
      (∃ x y : List Bool, L x ≠ L y) → ¬ ClockedDTIME_SPACE (fun _ => 0) S L) := by
  let Ldiag : List Bool → Bool := fun x => diagTallyStepFn x.length
  have hNotP : ¬ ClockedInP_SpaceTime Ldiag := by
    rintro ⟨c, d, M, hdec⟩; let n := Nat.pair (encodeClockedTM M) (Nat.pair c d)
    let x := List.replicate n false; have hx : x.length = n := List.length_replicate
    obtain ⟨_, _, hout⟩ := hdec x
    have hL_eq : Ldiag x = !((M.runSteps x (c * (n + 2) ^ d) M.initCfg).state == M.accState) := by
      change diagTallyStepFn x.length = _; rw [hx]; dsimp only [diagTallyStepFn, n]
      rw [Nat.unpair_pair, Nat.unpair_pair, ← decodeClockedTM_sim]
    rw [hx, hL_eq] at hout
    cases hb : ((M.runSteps x (c * (n + 2) ^ d) M.initCfg).state == M.accState) <;>
      simp [hb] at hout
  exact ⟨⟨diagTallyStepFn, hNotP,
      fun h => hNotP (clocked_inL_subset_inSC_subset_inP_SpaceTime.2.1 Ldiag h),
      fun h => hNotP (clocked_inL_subset_inSC_subset_inP_SpaceTime.2.2 Ldiag h)⟩,
    ⟨Ldiag, hNotP⟩, fun S L ⟨x, y, hxy⟩ ⟨M, hdec⟩ => by
      have hx := (hdec x).2.2; have hy := (hdec y).2.2
      dsimp only [ClockedSpaceTimeTM.runSteps] at hx hy; rw [← hx, ← hy] at hxy; exact hxy rfl⟩

/-- Uniform `Type 0` streaming two-tape transducer: identical to `ClockedSpaceTimeTM` except
transitions also emit an optional output bit `emit : Option Bool` on the write-only streaming
output tape. -/
structure ClockedSpaceTimeTransducer where
  -- Number of finite-control states.
  numStates : Nat
  -- Number of work-tape symbols.
  numWorkSym : Nat
  -- Initial control state.
  initState : Fin numStates
  -- Halting control state.
  haltState : Fin numStates
  -- Distinguished blank work-tape symbol.
  blankSym : Fin numWorkSym
  -- Work symbol representing Boolean `false`.
  zeroSym : Fin numWorkSym
  -- Work symbol representing Boolean `true`.
  oneSym : Fin numWorkSym
  -- Total transition table `(state, inputSym, workSym) ↦ (nextState, inMove, newWorkSym, workMove, emit)`.
  delta : Fin numStates → TapeSym → Fin numWorkSym →
    Fin numStates × HeadMove × Fin numWorkSym × HeadMove × Option Bool

/-- Initial configuration of a `ClockedSpaceTimeTransducer`. -/
def ClockedSpaceTimeTransducer.initCfg (F : ClockedSpaceTimeTransducer) : STCfg F.numStates F.numWorkSym where
  state := F.initState; inHead := 0; workHead := 0; workTape := fun _ => F.blankSym

/-- Single step of `F : ClockedSpaceTimeTransducer` on `x` returning `(nextCfg, emittedBit)`. -/
def ClockedSpaceTimeTransducer.stepCfg (F : ClockedSpaceTimeTransducer) (x : List Bool)
    (cfg : STCfg F.numStates F.numWorkSym) : STCfg F.numStates F.numWorkSym × Option Bool :=
  if cfg.state = F.haltState then (cfg, none)
  else
    let res := F.delta cfg.state (readInput x cfg.inHead) (cfg.workTape cfg.workHead)
    ({ state := res.1, inHead := applyMove x.length cfg.inHead res.2.1,
       workHead := applyWorkMove cfg.workHead res.2.2.2.1,
       workTape := fun i => if i = cfg.workHead then res.2.2.1 else cfg.workTape i }, res.2.2.2.2)

/-- Execute `t` steps of `F` on `x` from `cfg`, returning `(finalCfg, emittedWord)`. -/
def ClockedSpaceTimeTransducer.runSteps (F : ClockedSpaceTimeTransducer) (x : List Bool) :
    Nat → STCfg F.numStates F.numWorkSym → STCfg F.numStates F.numWorkSym × List Bool
  | 0, cfg => (cfg, [])
  | t + 1, cfg =>
      let (cfg₁, ob) := F.stepCfg x cfg; let (cfg₂, rest) := F.runSteps x t cfg₁
      match ob with | none => (cfg₂, rest) | some b => (cfg₂, b :: rest)

/-- Splitting `t₁ + t₂` steps of `ClockedSpaceTimeTransducer.runSteps`. -/
theorem st_trans_runSteps_add (F : ClockedSpaceTimeTransducer) (x : List Bool) (t₁ t₂ : Nat)
    (cfg : STCfg F.numStates F.numWorkSym) :
    F.runSteps x (t₁ + t₂) cfg =
      let r₁ := F.runSteps x t₁ cfg; let r₂ := F.runSteps x t₂ r₁.1; (r₂.1, r₁.2 ++ r₂.2) := by
  induction t₁ generalizing cfg with
  | zero => simp [ClockedSpaceTimeTransducer.runSteps]
  | succ t₁ ih =>
      rw [Nat.succ_add]; dsimp only [ClockedSpaceTimeTransducer.runSteps]
      rcases h1 : F.stepCfg x cfg with ⟨cfg₁, ob⟩; rw [ih cfg₁]; cases ob <;> simp

/-- Halted transducer stays fixed and emits no further bits. -/
theorem st_trans_runSteps_halted {F : ClockedSpaceTimeTransducer} {x : List Bool}
    {cfg : STCfg F.numStates F.numWorkSym} (hh : cfg.state = F.haltState) :
    ∀ t : Nat, F.runSteps x t cfg = (cfg, [])
  | 0 => rfl
  | t + 1 => by
      dsimp only [ClockedSpaceTimeTransducer.runSteps, ClockedSpaceTimeTransducer.stepCfg]
      simp only [hh, ↓reduceIte, st_trans_runSteps_halted hh t]

/-- Halting is monotone for `ClockedSpaceTimeTransducer`. -/
theorem st_trans_halted_mono {F : ClockedSpaceTimeTransducer} {x : List Bool}
    {cfg : STCfg F.numStates F.numWorkSym} {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    (hh : (F.runSteps x t₁ cfg).1.state = F.haltState) : F.runSteps x t₂ cfg = F.runSteps x t₁ cfg := by
  rw [show t₂ = t₁ + (t₂ - t₁) by omega, st_trans_runSteps_add]; dsimp only
  rw [st_trans_runSteps_halted hh (t₂ - t₁)]; simp

/-- Emitted output length after `t` transducer steps is at most `t`. -/
theorem st_trans_runSteps_length_le (F : ClockedSpaceTimeTransducer) (x : List Bool)
    (t : Nat) (cfg : STCfg F.numStates F.numWorkSym) : (F.runSteps x t cfg).2.length ≤ t := by
  induction t generalizing cfg with
  | zero => simp [ClockedSpaceTimeTransducer.runSteps]
  | succ t ih =>
      dsimp only [ClockedSpaceTimeTransducer.runSteps]
      rcases F.stepCfg x cfg with ⟨cfg₁, ob⟩; have hrec := ih cfg₁; cases ob <;> simp <;> omega

private theorem st_trans_inHead_le (F : ClockedSpaceTimeTransducer) (x : List Bool) (t : Nat)
    {cfg : STCfg F.numStates F.numWorkSym} (hcfg : cfg.inHead ≤ x.length + 1) :
    (F.runSteps x t cfg).1.inHead ≤ x.length + 1 := by
  induction t generalizing cfg with
  | zero => exact hcfg
  | succ t ih =>
      dsimp only [ClockedSpaceTimeTransducer.runSteps]
      have h1 : (F.stepCfg x cfg).1.inHead ≤ x.length + 1 := by
        dsimp only [ClockedSpaceTimeTransducer.stepCfg]; split_ifs
        · exact hcfg
        · exact applyMove_le hcfg _
      rcases h : F.stepCfg x cfg with ⟨c1, ob⟩; rw [h] at h1; cases ob <;> exact ih h1

private theorem st_trans_workTape_blank_above (F : ClockedSpaceTimeTransducer) (x : List Bool) (B : Nat) :
    ∀ (t : Nat) (cfg : STCfg F.numStates F.numWorkSym),
      (∀ s ≤ t, (F.runSteps x s cfg).1.workHead ≤ B) →
      (∀ j : Nat, B < j → cfg.workTape j = F.blankSym) →
      ∀ j : Nat, B < j → (F.runSteps x t cfg).1.workTape j = F.blankSym
  | 0, cfg, _, hblank, j, hj => hblank j hj
  | t + 1, cfg, hbound, hblank, j, hj => by
      dsimp only [ClockedSpaceTimeTransducer.runSteps]
      have hb' : ∀ s ≤ t, (F.runSteps x s (F.stepCfg x cfg).1).1.workHead ≤ B := fun s hs => by
        have := hbound (s + 1) (Nat.succ_le_succ hs)
        dsimp only [ClockedSpaceTimeTransducer.runSteps] at this
        rcases hst : F.stepCfg x cfg with ⟨c1, ob⟩; rw [hst] at this; dsimp only at this ⊢; cases ob <;> exact this
      have hbl' : ∀ i : Nat, B < i → (F.stepCfg x cfg).1.workTape i = F.blankSym := fun i hi => by
        dsimp only [ClockedSpaceTimeTransducer.stepCfg]; split_ifs
        · exact hblank i hi
        · have hw0 : cfg.workHead ≤ B := hbound 0 (Nat.zero_le _)
          simp [show i ≠ cfg.workHead by omega, hblank i hi]
      have hrec := st_trans_workTape_blank_above F x B t (F.stepCfg x cfg).1 hb' hbl' j hj
      rcases hst : F.stepCfg x cfg with ⟨c1, ob⟩; rw [hst] at hrec; cases ob <;> exact hrec

private theorem st_trans_runSteps_periodic {F : ClockedSpaceTimeTransducer} {x : List Bool}
    {cfg : STCfg F.numStates F.numWorkSym} {i p : Nat}
    (hrep : (F.runSteps x (i + p) cfg).1 = (F.runSteps x i cfg).1) :
    ∀ q r : Nat, (F.runSteps x (i + q * p + r) cfg).1 = (F.runSteps x (i + r) cfg).1 := fun q => by
  induction q with
  | zero => intro r; simp
  | succ q ih =>
      intro r; rw [show i + (q + 1) * p + r = (i + q * p + p) + r by rw [Nat.succ_mul]; omega,
        st_trans_runSteps_add]; dsimp only
      rw [ih p, hrep, ← (congrArg Prod.fst (st_trans_runSteps_add F x i r cfg))]

/-- Constructive space-to-time Pigeonhole bound for `ClockedSpaceTimeTransducer`:
every transducer halting on `x` within work space `S |x|` halts within at most
`F.numStates * (|x| + 2) * (S |x| + 1) * F.numWorkSym ^ (S |x| + 1)` transitions. -/
theorem st_trans_space_time_bound {F : ClockedSpaceTimeTransducer} {S : Nat → Nat}
    {f : List Bool → List Bool}
    (hcomp : ∀ x : List Bool, ∃ t : Nat,
      (∀ s ≤ t, (F.runSteps x s F.initCfg).1.workHead ≤ S x.length) ∧
      (F.runSteps x t F.initCfg).1.state = F.haltState ∧
      (F.runSteps x t F.initCfg).2 = f x) :
    ∀ x : List Bool, ∃ t ≤ F.numStates * (x.length + 2) * (S x.length + 1) * F.numWorkSym ^ (S x.length + 1),
      (∀ s ≤ t, (F.runSteps x s F.initCfg).1.workHead ≤ S x.length) ∧
      (F.runSteps x t F.initCfg).1.state = F.haltState ∧
      (F.runSteps x t F.initCfg).2 = f x := by
  intro x; rcases hcomp x with ⟨t₀, hsp₀, hhalt₀, hout₀⟩
  let Sx := S x.length; let N := F.numStates * (x.length + 2) * (Sx + 1) * F.numWorkSym ^ (Sx + 1)
  have hsp_all : ∀ s : Nat, (F.runSteps x s F.initCfg).1.workHead ≤ Sx := fun s => by
    by_cases hs : s ≤ t₀
    · exact hsp₀ s hs
    · rw [st_trans_halted_mono (by omega : t₀ ≤ s) hhalt₀]; exact hsp₀ t₀ le_rfl
  by_cases htN : t₀ ≤ N
  · exact ⟨t₀, htN, hsp₀, hhalt₀, hout₀⟩
  · have hNhalt : (F.runSteps x N F.initCfg).1.state = F.haltState := by
      by_cases hN : (F.runSteps x N F.initCfg).1.state = F.haltState
      · exact hN
      · exfalso
        have hfalseLe : ∀ s ≤ N, (F.runSteps x s F.initCfg).1.state ≠ F.haltState := fun s hs hb =>
          hN (by rw [st_trans_halted_mono hs hb]; exact hb)
        obtain ⟨i, j, hij, _, hceq⟩ := st_cfg_pigeonhole F.blankSym.pos x.length Sx N rfl
          (fun s => (F.runSteps x s F.initCfg).1)
          (fun s _ => ⟨st_trans_inHead_le F x s (Nat.zero_le _), hsp_all s⟩)
          (fun s₁ s₂ m hm => by
            have hb₁ := st_trans_workTape_blank_above F x Sx s₁ F.initCfg
              (fun s _ => hsp_all s) (fun _ _ => rfl) m (by omega)
            have hb₂ := st_trans_workTape_blank_above F x Sx s₂ F.initCfg
              (fun s _ => hsp_all s) (fun _ _ => rfl) m (by omega)
            exact hb₁.trans hb₂.symm)
        let p := j - i; have hp_pos : 0 < p := by omega
        have hrep : (F.runSteps x (i + p) F.initCfg).1 = (F.runSteps x i F.initCfg).1 := by
          rw [show i + p = j by omega]; exact hceq.symm
        let q := (t₀ - i) / p; let r := (t₀ - i) % p
        have hdm := Nat.div_add_mod (t₀ - i) p; rw [Nat.mul_comm] at hdm
        have hper := congrArg (·.state) (st_trans_runSteps_periodic hrep q r)
        rw [← show t₀ = i + q * p + r by dsimp only [q, r]; omega, hhalt₀] at hper
        exact hfalseLe (i + r) (by have := Nat.mod_lt (t₀ - i) hp_pos; omega) hper.symm
    have heq_fin := st_trans_halted_mono (by omega : N ≤ t₀) hNhalt
    exact ⟨N, le_rfl, fun s _ => hsp_all s, hNhalt, by rw [← heq_fin]; exact hout₀⟩

/-- Uniform computation of `f : List Bool → List Bool` by `F` within work-space `S`. -/
def ClockedSpaceTimeTransducer.Computes (F : ClockedSpaceTimeTransducer) (S : Nat → Nat)
    (f : List Bool → List Bool) : Prop :=
  ∀ x : List Bool, ∃ t : Nat,
    (∀ s ≤ t, (F.runSteps x s F.initCfg).1.workHead ≤ S x.length) ∧
    (F.runSteps x t F.initCfg).1.state = F.haltState ∧ (F.runSteps x t F.initCfg).2 = f x

/-- Uniform deterministic log-space computable functions `FL`. -/
def ClockedLogSpaceFn (f : List Bool → List Bool) : Prop :=
  ∃ (F : ClockedSpaceTimeTransducer) (c : Nat), F.Computes (fun n => c * (Nat.log 2 (n + 2) + 1)) f

/-- Polynomial output-length bound for every `ClockedLogSpaceFn`. -/
theorem clockedLogSpaceFn_poly_length {f : List Bool → List Bool} (hf : ClockedLogSpaceFn f) :
    ∃ C D : Nat, 1 ≤ C ∧ ∀ x : List Bool, (f x).length ≤ C * (x.length + 2) ^ D := by
  obtain ⟨F, c, hF⟩ := hf
  let C := max c (F.numStates * F.numWorkSym * 2 ^ (F.numWorkSym * (c + 1)) * (c + 2)) + 1
  let D := F.numWorkSym * c + 2
  refine ⟨C, D, by omega, fun x => ?_⟩
  obtain ⟨t, ht_le, _, _, hout⟩ := @st_trans_space_time_bound F (fun n => c * (Nat.log 2 (n + 2) + 1)) f hF x
  have h1 := st_trans_runSteps_length_le F x t F.initCfg
  rw [hout] at h1
  have h2 := log_capacity_poly_bound F.numStates F.numWorkSym c x.length F.blankSym.pos
  simp only [Nat.pow_one] at h2
  have hC : max c (F.numStates * F.numWorkSym * 2 ^ (F.numWorkSym * (c + 1)) * (c + 2)) ≤ C := by omega
  exact le_trans (le_trans h1 (le_trans ht_le h2)) (Nat.mul_le_mul_right _ hC)

/-- Uniform deterministic log-space many-one reducibility `L₁ ≤_m^{log} L₂`. -/
def ClockedLogSpaceRed (L₁ L₂ : List Bool → Bool) : Prop :=
  ∃ f : List Bool → List Bool, ClockedLogSpaceFn f ∧ ∀ x : List Bool, L₁ x = L₂ (f x)

/-! ## Section 3A: Uniform Multi-Tape Compiler and Structured `MTP` Combinators -/

section MultiTapeCompiler

private def pack2 {A B : Nat} (a : Fin A) (b : Fin B) : Fin (A * B) :=
  ⟨a.val * B + b.val, by have ha := a.isLt; have hb := b.isLt; nlinarith⟩

private def unpack2L {A B : Nat} (x : Fin (A * B)) : Fin A :=
  ⟨x.val / B, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.isLt (Nat.mul_comm A B))⟩

private def unpack2R {A B : Nat} (hB : 0 < B) (x : Fin (A * B)) : Fin B :=
  ⟨x.val % B, Nat.mod_lt _ hB⟩

private theorem unpack2L_pack2 {A B : Nat} (hB : 0 < B) (a : Fin A) (b : Fin B) :
    unpack2L (pack2 a b) = a := Fin.ext (nat_mul_add_div_mod hB b.isLt).1

private theorem unpack2R_pack2 {A B : Nat} (hB : 0 < B) (a : Fin A) (b : Fin B) :
    unpack2R hB (pack2 a b) = b := Fin.ext (nat_mul_add_div_mod hB b.isLt).2

private def vecEncode {B : Nat} (hB : 0 < B) : ∀ (k : Nat), (Fin k → Fin B) → Fin (B ^ k)
  | 0, _ => ⟨0, Nat.pow_pos hB⟩
  | k + 1, f =>
      let tl := vecEncode hB k (fun i => f i.succ)
      ⟨tl.val * B + (f 0).val, by have h0 := (f 0).isLt; have htl := tl.isLt; rw [Nat.pow_succ]; nlinarith⟩

private def vecDecode {B : Nat} (hB : 0 < B) : ∀ (k : Nat), Fin (B ^ k) → (Fin k → Fin B)
  | 0, _ => Fin.elim0
  | k + 1, n => fun i =>
      Fin.cases ⟨n.val % B, Nat.mod_lt _ hB⟩
        (vecDecode hB k ⟨n.val / B, Nat.div_lt_of_lt_mul (by
          calc n.val < B ^ (k + 1) := n.isLt
            _ = B ^ k * B := Nat.pow_succ _ _
            _ = B * B ^ k := Nat.mul_comm _ _)⟩) i

private theorem vecDecode_vecEncode {B : Nat} (hB : 0 < B) :
    ∀ (k : Nat) (f : Fin k → Fin B), vecDecode hB k (vecEncode hB k f) = f
  | 0, f => funext fun i => Fin.elim0 i
  | k + 1, f => funext fun i => by
      refine Fin.cases ?_ ?_ i
      · apply Fin.ext
        change ((vecEncode hB k fun i => f i.succ).val * B + (f 0).val) % B = (f 0).val
        exact (nat_mul_add_div_mod hB (f 0).isLt).2
      · intro j
        have hfin : (⟨((vecEncode hB k fun i => f i.succ).val * B + (f 0).val) / B,
            Nat.div_lt_of_lt_mul (by
              calc (vecEncode hB k fun i => f i.succ).val * B + (f 0).val < B ^ (k + 1) := by
                    have h0 := (f 0).isLt; have htl := (vecEncode hB k fun i => f i.succ).isLt
                    rw [Nat.pow_succ]; nlinarith
                _ = B ^ k * B := Nat.pow_succ _ _
                _ = B * B ^ k := Nat.mul_comm _ _)⟩ : Fin (B ^ k)) = vecEncode hB k (fun i => f i.succ) :=
          Fin.ext (nat_mul_add_div_mod hB (f 0).isLt).1
        change vecDecode hB k ⟨((vecEncode hB k fun i => f i.succ).val * B + (f 0).val) / B, _⟩ j = f j.succ
        rw [hfin, vecDecode_vecEncode hB k]

private theorem vecEncode_zero {B : Nat} (hB : 0 < B) :
    ∀ (k : Nat), (vecEncode hB k (fun _ => ⟨0, hB⟩)).val = 0
  | 0 => rfl
  | k + 1 => by simp [vecEncode, vecEncode_zero hB k]

/-- Instantaneous configuration of a `K`-worktape machine over alphabet `Fin g`. -/
structure MultiTapeConfig (K g : Nat) where
  -- Current control state index (`0` = initial, `1` = accept/halt, `2` = reject).
  state : Nat
  -- Read-only input head coordinate.
  inHead : Nat
  -- Work-tape head coordinates across all `K` work tapes.
  workHeads : Fin K → Nat
  -- Work-tape contents across all `K` work tapes.
  workTapes : Fin K → Nat → Fin g

/-- Uniform `Type 0` clocked `K`-worktape offline Turing machine/transducer (`0` = init,
`1` = accept/halt, `2` = reject). -/
structure MultiTapeMachine (K g : Nat) where
  -- Positivity of work-tape count `K`.
  hK : 0 < K
  -- Positivity of work-tape alphabet `g`.
  hg : 0 < g
  -- Number of finite-control states (`≥ 3`).
  numStates : Nat
  -- Reserved states `0`, `1`, `2`.
  hQ : 3 ≤ numStates
  -- Transition table `(state, inSym, workSyms) ↦ (nextState, inMove, workWrites, emit)`.
  delta : Fin numStates → TapeSym → (Fin K → Fin g) →
    Fin numStates × HeadMove × (Fin K → Fin g × HeadMove) × Option Bool

/-- Initial configuration of `M : MultiTapeMachine K g`. -/
def MultiTapeMachine.initCfg {K g : Nat} (M : MultiTapeMachine K g) : MultiTapeConfig K g where
  state := 0; inHead := 0; workHeads := fun _ => 0; workTapes := fun _ _ => ⟨0, M.hg⟩

/-- Single deterministic step of `M : MultiTapeMachine K g` on input `x`. -/
def MultiTapeMachine.stepCfg {K g : Nat} (M : MultiTapeMachine K g) (x : List Bool)
    (cfg : MultiTapeConfig K g) : MultiTapeConfig K g × Option Bool :=
  if hlt : cfg.state < M.numStates ∧ ¬ (cfg.state = 1 ∨ cfg.state = 2) then
    let res := M.delta ⟨cfg.state, hlt.1⟩ (readInput x cfg.inHead) (fun i => cfg.workTapes i (cfg.workHeads i))
    ({ state := res.1.val, inHead := applyMove x.length cfg.inHead res.2.1,
       workHeads := fun i => applyWorkMove (cfg.workHeads i) (res.2.2.1 i).2,
       workTapes := fun i j => if j = cfg.workHeads i then (res.2.2.1 i).1 else cfg.workTapes i j }, res.2.2.2)
  else (cfg, none)

/-- Iterated `t`-step execution of `M : MultiTapeMachine K g` on input `x`. -/
def MultiTapeMachine.runSteps {K g : Nat} (M : MultiTapeMachine K g) (x : List Bool) :
    Nat → MultiTapeConfig K g → MultiTapeConfig K g × List Bool
  | 0, cfg => (cfg, [])
  | t + 1, cfg =>
      let (cfg₁, ob) := M.stepCfg x cfg; let (cfg₂, rest) := M.runSteps x t cfg₁
      match ob with | none => (cfg₂, rest) | some b => (cfg₂, b :: rest)

/-- Composition law for multi-tape `runSteps`. -/
theorem mt_runSteps_add {K g : Nat} (M : MultiTapeMachine K g) (x : List Bool)
    (t₁ t₂ : Nat) (cfg : MultiTapeConfig K g) :
    M.runSteps x (t₁ + t₂) cfg =
      let r₁ := M.runSteps x t₁ cfg; let r₂ := M.runSteps x t₂ r₁.1; (r₂.1, r₁.2 ++ r₂.2) := by
  induction t₁ generalizing cfg with
  | zero => simp [MultiTapeMachine.runSteps]
  | succ t₁ ih =>
      rw [Nat.succ_add]; dsimp only [MultiTapeMachine.runSteps]
      rcases M.stepCfg x cfg with ⟨cfg₁, ob⟩; rw [ih cfg₁]; cases ob <;> simp

/-- Once a `MultiTapeMachine` enters state `1` or `2`, further steps are no-ops. -/
theorem mt_runSteps_halted {K g : Nat} {M : MultiTapeMachine K g} {x : List Bool}
    {cfg : MultiTapeConfig K g} (hh : cfg.state = 1 ∨ cfg.state = 2) :
    ∀ t : Nat, M.runSteps x t cfg = (cfg, []) := by
  intro t; induction t with
  | zero => rfl
  | succ t ih =>
      have hfalse : ¬ (cfg.state < M.numStates ∧ ¬ (cfg.state = 1 ∨ cfg.state = 2)) := fun h => h.2 hh
      dsimp only [MultiTapeMachine.runSteps, MultiTapeMachine.stepCfg]
      simp only [hfalse, ↓reduceDIte, ih]

/-- Decision correctness of `M : MultiTapeMachine K g` within time `T` and work-space `S`. -/
def MultiTapeMachine.Decides {K g : Nat} (M : MultiTapeMachine K g)
    (T S : Nat → Nat) (L : List Bool → Bool) : Prop :=
  ∀ x : List Bool,
    (∀ s ≤ T x.length, ∀ i : Fin K, (M.runSteps x s M.initCfg).1.workHeads i ≤ S x.length) ∧
    let cfg := (M.runSteps x (T x.length) M.initCfg).1
    (cfg.state = 1 ∨ cfg.state = 2) ∧ ((cfg.state == 1) = L x)

/-- Transducer correctness of `M : MultiTapeMachine K g` within work-space `S`. -/
def MultiTapeMachine.Computes {K g : Nat} (M : MultiTapeMachine K g)
    (S : Nat → Nat) (f : List Bool → List Bool) : Prop :=
  ∀ x : List Bool, ∃ t : Nat,
    (∀ s ≤ t, ∀ i : Fin K, (M.runSteps x s M.initCfg).1.workHeads i ≤ S x.length) ∧
    (M.runSteps x t M.initCfg).1.state = 1 ∧ (M.runSteps x t M.initCfg).2 = f x

private def encMove3 : HeadMove → Fin 3
  | .left => ⟨0, by decide⟩ | .stay => ⟨1, by decide⟩ | .right => ⟨2, by decide⟩
private def decMove3 : Fin 3 → HeadMove | ⟨0, _⟩ => .left | ⟨1, _⟩ => .stay | ⟨2, _⟩ => .right
private theorem decMove3_encMove3 (m : HeadMove) : decMove3 (encMove3 m) = m := by cases m <;> rfl

private def encOptBool : Option Bool → Fin 3
  | none => ⟨0, by decide⟩ | some false => ⟨1, by decide⟩ | some true => ⟨2, by decide⟩
private def decOptBool : Fin 3 → Option Bool | ⟨0, _⟩ => none | ⟨1, _⟩ => some false | ⟨2, _⟩ => some true
private theorem decOptBool_encOptBool (ob : Option Bool) : decOptBool (encOptBool ob) = ob := by
  cases ob with | none => rfl | some b => cases b <;> rfl

private def mtWorkSymNum (K g : Nat) : Nat := 2 * (2 * g) ^ K

private theorem mtWorkSymNum_pos (K : Nat) {g : Nat} (hg : 0 < g) : 0 < mtWorkSymNum K g :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by omega))

private def mkMTCell {K g : Nat} (hg : 0 < g) (isZ : Bool)
    (tracks : Fin K → Fin g × Bool) : Fin (mtWorkSymNum K g) :=
  let v := vecEncode (by omega : 0 < 2 * g) K fun i =>
    pack2 ⟨if (tracks i).2 then 1 else 0, by cases (tracks i).2 <;> decide⟩ (tracks i).1
  pack2 ⟨if isZ then 1 else 0, by cases isZ <;> decide⟩ v

private def mtCellIsZero {K g : Nat} (c : Fin (mtWorkSymNum K g)) : Bool :=
  decide ((unpack2L (A := 2) (B := (2 * g) ^ K) c).val = 1)

private def mtCellTracks {K g : Nat} (hg : 0 < g) (c : Fin (mtWorkSymNum K g)) : Fin K → Fin g × Bool :=
  let v := vecDecode (by omega : 0 < 2 * g) K (unpack2R (Nat.pow_pos (by omega : 0 < 2 * g)) c)
  fun i => (unpack2R hg (v i), decide ((unpack2L (A := 2) (B := g) (v i)).val = 1))

private theorem mtCellIsZero_mk {K g : Nat} (hg : 0 < g) (isZ : Bool) (tracks : Fin K → Fin g × Bool) :
    mtCellIsZero (mkMTCell hg isZ tracks) = isZ := by
  dsimp only [mtCellIsZero, mkMTCell]
  rw [unpack2L_pack2 (Nat.pow_pos (by omega : 0 < 2 * g))]; cases isZ <;> decide

private theorem unpack2R_mkMTCell {K g : Nat} (hg : 0 < g) (isZ : Bool)
    (tracks : Fin K → Fin g × Bool) :
    unpack2R (Nat.pow_pos (by omega : 0 < 2 * g)) (mkMTCell hg isZ tracks) =
      vecEncode (by omega : 0 < 2 * g) K fun i =>
        pack2 ⟨if (tracks i).2 then 1 else 0, by cases (tracks i).2 <;> decide⟩ (tracks i).1 :=
  unpack2R_pack2 (Nat.pow_pos (by omega : 0 < 2 * g)) _ _

private theorem mtCellTracks_mk {K g : Nat} (hg : 0 < g) (isZ : Bool) (tracks : Fin K → Fin g × Bool) :
    mtCellTracks hg (mkMTCell hg isZ tracks) = tracks := by
  funext i; dsimp only [mtCellTracks]
  rw [unpack2R_mkMTCell, vecDecode_vecEncode, unpack2R_pack2 hg, unpack2L_pack2 hg]
  cases hb : (tracks i).2 <;> exact Prod.ext rfl (by simp [hb])

private theorem mkMTCell_blank_zero (K : Nat) {g : Nat} (hg : 0 < g) :
    (mkMTCell hg false (fun _ : Fin K => (⟨0, hg⟩, false))).val = 0 := by
  dsimp only [mkMTCell, pack2]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
  exact vecEncode_zero (by omega : 0 < 2 * g) K

private def mtPayNum (K g Q : Nat) : Nat := Q * 9 * (3 * g) ^ K * 4 ^ K

private theorem mtPayNum_pos (K : Nat) {g Q : Nat} (hg : 0 < g) (hQ : 0 < Q) : 0 < mtPayNum K g Q :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hQ (by decide)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by decide))

private def encPay {K g Q : Nat} (hg : 0 < g) (q : Fin Q) (mv : HeadMove) (em : Option Bool)
    (v1 : Fin K → Fin (3 * g)) (v2 : Fin K → Fin 4) : Fin (mtPayNum K g Q) :=
  pack2 (pack2 (pack2 q (pack2 (encMove3 mv) (encOptBool em)))
    (vecEncode (by omega : 0 < 3 * g) K v1)) (vecEncode (by decide : 0 < 4) K v2)

private def decPay {K g Q : Nat} (hg : 0 < g) (p : Fin (mtPayNum K g Q)) :
    Fin Q × HeadMove × Option Bool × (Fin K → Fin (3 * g)) × (Fin K → Fin 4) :=
  let qbc1 := unpack2L (B := 4 ^ K) p; let qb := unpack2L (B := (3 * g) ^ K) qbc1
  let b9 := unpack2R (by decide : 0 < 9) qb
  (unpack2L (B := 9) qb, decMove3 (unpack2L (A := 3) (B := 3) b9),
   decOptBool (unpack2R (A := 3) (by decide : 0 < 3) b9),
   vecDecode (by omega : 0 < 3 * g) K (unpack2R (Nat.pow_pos (by omega : 0 < 3 * g)) qbc1),
   vecDecode (by decide : 0 < 4) K (unpack2R (Nat.pow_pos (by decide)) p))

private theorem decPay_encPay {K g Q : Nat} (hg : 0 < g) (q : Fin Q) (mv : HeadMove)
    (em : Option Bool) (v1 : Fin K → Fin (3 * g)) (v2 : Fin K → Fin 4) :
    decPay hg (encPay hg q mv em v1 v2) = (q, mv, em, v1, v2) := by
  dsimp only [decPay, encPay]
  rw [unpack2R_pack2 (Nat.pow_pos (by decide)), unpack2L_pack2 (Nat.pow_pos (by decide)),
    unpack2R_pack2 (Nat.pow_pos (by omega : 0 < 3 * g)),
    unpack2L_pack2 (Nat.pow_pos (by omega : 0 < 3 * g)),
    unpack2R_pack2 (by decide), unpack2L_pack2 (by decide),
    unpack2R_pack2 (by decide), unpack2L_pack2 (by decide),
    decMove3_encMove3, decOptBool_encOptBool, vecDecode_vecEncode, vecDecode_vecEncode]

private def compileMTState {K g Q : Nat} (hg : 0 < g) (hQ : 0 < Q)
    (mode : Fin 5) (pay : Fin (mtPayNum K g Q)) : Fin (5 * mtPayNum K g Q + 2) :=
  have hp := mtPayNum_pos K hg hQ
  ⟨mode.val * mtPayNum K g Q + pay.val, by have := mode.isLt; have := pay.isLt; nlinarith⟩

private def mtPass1Obs {K g : Nat} (hg : 0 < g) (trks : Fin K → Fin g × Bool)
    (v1 : Fin K → Fin (3 * g)) : Fin K → Fin (3 * g) := fun i =>
  if (trks i).2 then ⟨(trks i).1.val + 1, by have := (trks i).1.isLt; omega⟩ else v1 i

private def mtPass2Tracks {K g : Nat} (hg : 0 < g) (isZ : Bool) (trks : Fin K → Fin g × Bool)
    (v1 : Fin K → Fin (3 * g)) (v2 : Fin K → Fin 4) : (Fin K → Fin g × Bool) × (Fin K → Fin 4) :=
  (fun i =>
    let sym := if v2 i = ⟨0, by decide⟩ ∧ (trks i).2 then unpack2R hg (v1 i) else (trks i).1
    let hd :=
      if v2 i = ⟨0, by decide⟩ ∧ (trks i).2 then
        match decMove3 (unpack2L (B := g) (v1 i)) with | .left => isZ | _ => true
      else if v2 i = ⟨1, by decide⟩ then true else (trks i).2
    (sym, hd),
   fun i =>
    if v2 i = ⟨0, by decide⟩ ∧ (trks i).2 then
      match decMove3 (unpack2L (B := g) (v1 i)) with
      | .stay => ⟨3, by decide⟩ | .left => if isZ then ⟨3, by decide⟩ else ⟨1, by decide⟩ | .right => ⟨2, by decide⟩
    else if v2 i = ⟨1, by decide⟩ then ⟨3, by decide⟩ else v2 i)

private def mtPass3Tracks {K g : Nat} (trks : Fin K → Fin g × Bool)
    (v2 : Fin K → Fin 4) : (Fin K → Fin g × Bool) × (Fin K → Fin 4) :=
  (fun i =>
    let toMv := v2 i = ⟨1, by decide⟩ ∨ v2 i = ⟨3, by decide⟩
    let putH := v2 i = ⟨2, by decide⟩ ∨ v2 i = ⟨3, by decide⟩
    ((trks i).1, if toMv ∧ (trks i).2 then false else if putH then true else (trks i).2),
   fun i =>
    let toMv := v2 i = ⟨1, by decide⟩ ∨ v2 i = ⟨3, by decide⟩
    let putH := v2 i = ⟨2, by decide⟩ ∨ v2 i = ⟨3, by decide⟩
    if toMv ∧ (trks i).2 then ⟨2, by decide⟩ else if putH then ⟨0, by decide⟩
    else if toMv then ⟨1, by decide⟩ else ⟨0, by decide⟩)

private def compiledMTDelta {K g : Nat} (M : MultiTapeMachine K g) :
    Fin (5 * mtPayNum K g M.numStates + 2) → TapeSym → Fin (mtWorkSymNum K g) →
      Fin (5 * mtPayNum K g M.numStates + 2) × HeadMove × Fin (mtWorkSymNum K g) × HeadMove × Option Bool :=
  fun st inSym cell =>
  let P := mtPayNum K g M.numStates; have hp := mtPayNum_pos K M.hg (by have := M.hQ; omega)
  have hq : 0 < M.numStates := by have := M.hQ; omega
  let stFin : Nat → Fin (5 * P + 2) := fun q =>
    if q = 1 then ⟨5 * P, by omega⟩ else if q = 2 then ⟨5 * P + 1, by omega⟩
    else compileMTState M.hg hq ⟨1, by decide⟩
      (encPay M.hg ⟨q % M.numStates, Nat.mod_lt _ hq⟩ .stay none
        (fun _ => ⟨0, Nat.mul_pos (by decide) M.hg⟩) (fun _ => ⟨0, by decide⟩))
  if hlt : st.val < 5 * P then
    let mode := st.val / P; let pay : Fin P := ⟨st.val % P, Nat.mod_lt _ hp⟩
    let isZ := mtCellIsZero cell; let trks := mtCellTracks M.hg cell; let dp := decPay M.hg pay
    let q := dp.1; let inMv := dp.2.1; let emit := dp.2.2.1; let v1 := dp.2.2.2.1; let v2 := dp.2.2.2.2
    if mode = 0 then
      (compileMTState M.hg hq ⟨1, by decide⟩ (encPay M.hg ⟨0, hq⟩ .stay none
        (fun _ => ⟨0, Nat.mul_pos (by decide) M.hg⟩) (fun _ => ⟨0, by decide⟩)),
       .stay, mkMTCell M.hg true (fun _ => (⟨0, M.hg⟩, true)), .stay, none)
    else if mode = 1 then
      let obs' := mtPass1Obs M.hg trks v1
      if (List.finRange K).all (fun i => (obs' i).val != 0) then
        let tr := M.delta q inSym (fun i => ⟨((obs' i).val - 1) % g, Nat.mod_lt _ M.hg⟩)
        let opsVec : Fin K → Fin (3 * g) := fun i => pack2 (encMove3 (tr.2.2.1 i).2) (tr.2.2.1 i).1
        (compileMTState M.hg hq ⟨2, by decide⟩ (encPay M.hg tr.1 tr.2.1 tr.2.2.2 opsVec (fun _ => ⟨0, by decide⟩)),
         .stay, cell, .stay, none)
      else (compileMTState M.hg hq ⟨1, by decide⟩ (encPay M.hg q .stay none obs' (fun _ => ⟨0, by decide⟩)),
            .stay, cell, .right, none)
    else if mode = 2 then
      let p2 := mtPass2Tracks M.hg isZ trks v1 v2; let c' := mkMTCell M.hg isZ p2.1
      if isZ then
        if (List.finRange K).any (fun i => (p2.2 i).val == 2) then
          (compileMTState M.hg hq ⟨3, by decide⟩
            (encPay M.hg q inMv emit v1 fun i => if (p2.2 i).val == 2 then ⟨1, by decide⟩ else ⟨0, by decide⟩),
           .stay, c', .stay, none)
        else (stFin q.val, inMv, c', .stay, emit)
      else (compileMTState M.hg hq ⟨2, by decide⟩ (encPay M.hg q inMv emit v1 p2.2), .stay, c', .left, none)
    else if mode = 3 then
      let p3 := mtPass3Tracks trks v2; let c' := mkMTCell M.hg isZ p3.1
      if (List.finRange K).all (fun i => (p3.2 i).val == 0) then
        if isZ then (stFin q.val, inMv, c', .stay, emit)
        else (compileMTState M.hg hq ⟨4, by decide⟩ (encPay M.hg q inMv emit v1 (fun _ => ⟨0, by decide⟩)),
              .stay, c', .left, none)
      else (compileMTState M.hg hq ⟨3, by decide⟩ (encPay M.hg q inMv emit v1 p3.2), .stay, c', .right, none)
    else
      if isZ then (stFin q.val, inMv, cell, .stay, emit)
      else (compileMTState M.hg hq ⟨4, by decide⟩ pay, .stay, cell, .left, none)
  else (st, .stay, cell, .stay, none)

/-- Compile a `MultiTapeMachine K g` into a single-worktape `ClockedSpaceTimeTM`. -/
def compileMultiTapeToClockedTM {K g : Nat} (M : MultiTapeMachine K g) : ClockedSpaceTimeTM :=
  have hq : 0 < M.numStates := by have := M.hQ; omega
  have hp := mtPayNum_pos K M.hg hq; have hws := mtWorkSymNum_pos K M.hg
  { numStates := 5 * mtPayNum K g M.numStates + 2, numWorkSym := mtWorkSymNum K g,
    initState := ⟨0, by omega⟩, accState := ⟨5 * mtPayNum K g M.numStates, by omega⟩,
    rejState := ⟨5 * mtPayNum K g M.numStates + 1, by omega⟩,
    blankSym := ⟨0, hws⟩, zeroSym := ⟨0, hws⟩, oneSym := ⟨0, hws⟩,
    delta := fun st sym a => let r := compiledMTDelta M st sym a; (r.1, r.2.1, r.2.2.1, r.2.2.2.1) }

/-- Compile a `MultiTapeMachine K g` into a single-worktape `ClockedSpaceTimeTransducer`. -/
def compileMultiTapeToClockedTransducer {K g : Nat} (M : MultiTapeMachine K g) :
    ClockedSpaceTimeTransducer :=
  have hq : 0 < M.numStates := by have := M.hQ; omega
  have hp := mtPayNum_pos K M.hg hq; have hws := mtWorkSymNum_pos K M.hg
  { numStates := 5 * mtPayNum K g M.numStates + 2, numWorkSym := mtWorkSymNum K g,
    initState := ⟨0, by omega⟩, haltState := ⟨5 * mtPayNum K g M.numStates, by omega⟩,
    blankSym := ⟨0, hws⟩, zeroSym := ⟨0, hws⟩, oneSym := ⟨0, hws⟩, delta := compiledMTDelta M }

private def mtEncTape {K g : Nat} (M : MultiTapeMachine K g) (cfg : MultiTapeConfig K g)
    (j : Nat) : Fin (mtWorkSymNum K g) :=
  mkMTCell M.hg (decide (j = 0)) fun i => (cfg.workTapes i j, decide (j = cfg.workHeads i))

private def mtReadySt {K g : Nat} (M : MultiTapeMachine K g) (q : Nat) :
    Fin (5 * mtPayNum K g M.numStates + 2) :=
  let P := mtPayNum K g M.numStates
  have hq : 0 < M.numStates := by have := M.hQ; omega
  have hp := mtPayNum_pos K M.hg hq
  if q = 1 then ⟨5 * P, by omega⟩ else if q = 2 then ⟨5 * P + 1, by omega⟩
  else compileMTState M.hg hq ⟨1, by decide⟩ (encPay M.hg ⟨q % M.numStates, Nat.mod_lt _ hq⟩ .stay none
    (fun _ => ⟨0, Nat.mul_pos (by decide) M.hg⟩) (fun _ => ⟨0, by decide⟩))

private theorem compileMT_mode_unpack {K g Q : Nat} (hg : 0 < g) (hQ : 0 < Q)
    (m : Fin 5) (pay : Fin (mtPayNum K g Q)) :
    (compileMTState hg hQ m pay).val < 5 * mtPayNum K g Q ∧
    (compileMTState hg hQ m pay).val / mtPayNum K g Q = m.val ∧
    (⟨(compileMTState hg hQ m pay).val % mtPayNum K g Q, Nat.mod_lt _ (mtPayNum_pos K hg hQ)⟩ :
      Fin (mtPayNum K g Q)) = pay := by
  have hp := mtPayNum_pos K hg hQ; dsimp only [compileMTState]
  have h1 : m.val * mtPayNum K g Q + pay.val < 5 * mtPayNum K g Q := by
    have := m.isLt; have := pay.isLt; nlinarith
  exact ⟨h1, (nat_mul_add_div_mod hp pay.isLt).1, Fin.ext (nat_mul_add_div_mod hp pay.isLt).2⟩

private theorem compileMT_tr_step {K g : Nat} (M : MultiTapeMachine K g) (x : List Bool)
    (st : Fin (5 * mtPayNum K g M.numStates + 2)) (inH wH : Nat) (wt : Nat → Fin (mtWorkSymNum K g))
    (hactive : st.val < 5 * mtPayNum K g M.numStates) :
    let res := compiledMTDelta M st (readInput x inH) (wt wH)
    (compileMultiTapeToClockedTransducer M).stepCfg x ⟨st, inH, wH, wt⟩ =
      (⟨res.1, applyMove x.length inH res.2.1, applyWorkMove wH res.2.2.2.1,
        fun j => if j = wH then res.2.2.1 else wt j⟩, res.2.2.2.2) := by
  dsimp only [ClockedSpaceTimeTransducer.stepCfg, compileMultiTapeToClockedTransducer]
  have hq : 0 < M.numStates := by have := M.hQ; omega
  have hp := mtPayNum_pos K M.hg hq
  have hne : st ≠ ⟨5 * mtPayNum K g M.numStates, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  simp only [hne, ↓reduceIte]

private theorem compileMT_tr_step_eq {K g : Nat} (M : MultiTapeMachine K g) (x : List Bool)
    {st st' : Fin (5 * mtPayNum K g M.numStates + 2)} {inH wH wH' : Nat}
    {wt wt' : Nat → Fin (mtWorkSymNum K g)} {inMv wMv : HeadMove} {em : Option Bool}
    (hact : st.val < 5 * mtPayNum K g M.numStates)
    (hdelta : compiledMTDelta M st (readInput x inH) (wt wH) = (st', inMv, wt' wH, wMv, em))
    (hwt : ∀ m, m ≠ wH → wt m = wt' m) (hw : applyWorkMove wH wMv = wH') :
    (compileMultiTapeToClockedTransducer M).stepCfg x ⟨st, inH, wH, wt⟩ =
      (⟨st', applyMove x.length inH inMv, wH', wt'⟩, em) := by
  have hs := compileMT_tr_step M x st inH wH wt hact
  dsimp only at hs; rw [hdelta] at hs; dsimp only at hs
  have htp : (fun j => if j = wH then wt' wH else wt j) = wt' := funext fun m => by
    by_cases hm : m = wH
    · subst hm; simp
    · simp [hm, hwt m hm]
  have hcfg : STCfg.mk st' (applyMove x.length inH inMv) wH' (fun j => if j = wH then wt' wH else wt j) =
      STCfg.mk st' (applyMove x.length inH inMv) wH' wt' :=
    congrArg (STCfg.mk st' (applyMove x.length inH inMv) wH') htp
  rw [hs, hw]; exact congrArg (fun c => (c, em)) hcfg

private theorem compiledMTDelta_mode0 {K g : Nat} (M : MultiTapeMachine K g) (hQ : 0 < M.numStates)
    (pay : Fin (mtPayNum K g M.numStates)) (inSym : TapeSym) (cell : Fin (mtWorkSymNum K g)) :
    compiledMTDelta M (compileMTState M.hg hQ ⟨0, by decide⟩ pay) inSym cell =
      (compileMTState M.hg hQ ⟨1, by decide⟩ (encPay M.hg ⟨0, hQ⟩ .stay none
        (fun _ => ⟨0, Nat.mul_pos (by decide) M.hg⟩) (fun _ => ⟨0, by decide⟩)),
       .stay, mkMTCell M.hg true (fun _ => (⟨0, M.hg⟩, true)), .stay, none) := by
  have ⟨h1, h2, _⟩ := compileMT_mode_unpack (K := K) M.hg hQ ⟨0, by decide⟩ pay
  dsimp only [compiledMTDelta]; simp only [h1, ↓reduceDIte, h2, ↓reduceIte]

private theorem compiledMTDelta_mode1 {K g : Nat} (M : MultiTapeMachine K g) (hQ : 0 < M.numStates)
    (q : Fin M.numStates) (v1 : Fin K → Fin (3 * g)) (v2 : Fin K → Fin 4)
    (inSym : TapeSym) (cell : Fin (mtWorkSymNum K g)) :
    let obs' := mtPass1Obs M.hg (mtCellTracks M.hg cell) v1
    compiledMTDelta M (compileMTState M.hg hQ ⟨1, by decide⟩ (encPay M.hg q .stay none v1 v2)) inSym cell =
      if (List.finRange K).all (fun i => (obs' i).val != 0) then
        let tr := M.delta q inSym (fun i => ⟨((obs' i).val - 1) % g, Nat.mod_lt _ M.hg⟩)
        (compileMTState M.hg hQ ⟨2, by decide⟩ (encPay M.hg tr.1 tr.2.1 tr.2.2.2
          (fun i => pack2 (encMove3 (tr.2.2.1 i).2) (tr.2.2.1 i).1) (fun _ => ⟨0, by decide⟩)),
         .stay, cell, .stay, none)
      else
        (compileMTState M.hg hQ ⟨1, by decide⟩ (encPay M.hg q .stay none obs' (fun _ => ⟨0, by decide⟩)),
         .stay, cell, .right, none) := by
  have ⟨h1, h2, h3⟩ := compileMT_mode_unpack (K := K) M.hg hQ ⟨1, by decide⟩ (encPay M.hg q .stay none v1 v2)
  dsimp only [compiledMTDelta]
  simp only [h1, ↓reduceDIte, h2, h3, decPay_encPay, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]

private theorem compiledMTDelta_postCollect {K g : Nat} (M : MultiTapeMachine K g) (hQ : 0 < M.numStates)
    (q : Fin M.numStates) (inMv : HeadMove) (emit : Option Bool) (v1 : Fin K → Fin (3 * g))
    (v2 : Fin K → Fin 4) (inSym : TapeSym) (cell : Fin (mtWorkSymNum K g)) :
    (let isZ := mtCellIsZero cell
     let p2 := mtPass2Tracks M.hg isZ (mtCellTracks M.hg cell) v1 v2
     let c' := mkMTCell M.hg isZ p2.1
     compiledMTDelta M (compileMTState M.hg hQ ⟨2, by decide⟩ (encPay M.hg q inMv emit v1 v2)) inSym cell =
       if isZ then
         if (List.finRange K).any (fun i => (p2.2 i).val == 2) then
           (compileMTState M.hg hQ ⟨3, by decide⟩ (encPay M.hg q inMv emit v1
             fun i => if (p2.2 i).val == 2 then ⟨1, by decide⟩ else ⟨0, by decide⟩), .stay, c', .stay, none)
         else (mtReadySt M q.val, inMv, c', .stay, emit)
       else (compileMTState M.hg hQ ⟨2, by decide⟩ (encPay M.hg q inMv emit v1 p2.2), .stay, c', .left, none)) ∧
    (let isZ := mtCellIsZero cell
     let p3 := mtPass3Tracks (mtCellTracks M.hg cell) v2
     let c' := mkMTCell M.hg isZ p3.1
     compiledMTDelta M (compileMTState M.hg hQ ⟨3, by decide⟩ (encPay M.hg q inMv emit v1 v2)) inSym cell =
       if (List.finRange K).all (fun i => (p3.2 i).val == 0) then
         if isZ then (mtReadySt M q.val, inMv, c', .stay, emit)
         else (compileMTState M.hg hQ ⟨4, by decide⟩ (encPay M.hg q inMv emit v1 (fun _ => ⟨0, by decide⟩)),
               .stay, c', .left, none)
       else (compileMTState M.hg hQ ⟨3, by decide⟩ (encPay M.hg q inMv emit v1 p3.2), .stay, c', .right, none)) ∧
    (compiledMTDelta M (compileMTState M.hg hQ ⟨4, by decide⟩ (encPay M.hg q inMv emit v1 v2)) inSym cell =
       if mtCellIsZero cell then (mtReadySt M q.val, inMv, cell, .stay, emit)
       else (compileMTState M.hg hQ ⟨4, by decide⟩ (encPay M.hg q inMv emit v1 v2), .stay, cell, .left, none)) := by
  refine ⟨?_, ?_, ?_⟩
  · have ⟨h1, h2, h3⟩ := compileMT_mode_unpack (K := K) M.hg hQ ⟨2, by decide⟩ (encPay M.hg q inMv emit v1 v2)
    dsimp only [compiledMTDelta, mtReadySt]
    simp only [h1, ↓reduceDIte, h2, h3, decPay_encPay, show (2 : Nat) ≠ 0 by decide,
      show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
  · have ⟨h1, h2, h3⟩ := compileMT_mode_unpack (K := K) M.hg hQ ⟨3, by decide⟩ (encPay M.hg q inMv emit v1 v2)
    dsimp only [compiledMTDelta, mtReadySt]
    simp only [h1, ↓reduceDIte, h2, h3, decPay_encPay, show (3 : Nat) ≠ 0 by decide,
      show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
  · have ⟨h1, h2, h3⟩ := compileMT_mode_unpack (K := K) M.hg hQ ⟨4, by decide⟩ (encPay M.hg q inMv emit v1 v2)
    dsimp only [compiledMTDelta, mtReadySt]
    simp only [h1, ↓reduceDIte, h2, h3, decPay_encPay, show (4 : Nat) ≠ 0 by decide,
      show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, ↓reduceIte]

private theorem compileMT_tm_eq_tr_step {K g : Nat} (M : MultiTapeMachine K g) (x : List Bool)
    (c : STCfg (5 * mtPayNum K g M.numStates + 2) (mtWorkSymNum K g))
    (hactive : c.state.val < 5 * mtPayNum K g M.numStates) :
    (compileMultiTapeToClockedTM M).stepCfg x c =
      ((compileMultiTapeToClockedTransducer M).stepCfg x c).1 := by
  dsimp only [ClockedSpaceTimeTM.stepCfg, ClockedSpaceTimeTM.haltedState,
    ClockedSpaceTimeTransducer.stepCfg, compileMultiTapeToClockedTM, compileMultiTapeToClockedTransducer]
  have hq : 0 < M.numStates := by have := M.hQ; omega
  have hp := mtPayNum_pos K M.hg hq
  have h1 : (c.state == ⟨5 * mtPayNum K g M.numStates, by omega⟩ ||
      c.state == ⟨5 * mtPayNum K g M.numStates + 1, by omega⟩) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    constructor <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  have h2 : c.state ≠ ⟨5 * mtPayNum K g M.numStates, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

private theorem tm_runSteps_eq_trans {K g : Nat} (M : MultiTapeMachine K g) (x : List Bool) :
    ∀ (t : Nat) (c : STCfg (5 * mtPayNum K g M.numStates + 2) (mtWorkSymNum K g)),
      (∀ s < t, ((compileMultiTapeToClockedTransducer M).runSteps x s c).1.state.val <
        5 * mtPayNum K g M.numStates) →
      (compileMultiTapeToClockedTM M).runSteps x t c =
        ((compileMultiTapeToClockedTransducer M).runSteps x t c).1
  | 0, _, _ => rfl
  | t + 1, c, hnh => by
      have h0 : c.state.val < 5 * mtPayNum K g M.numStates := hnh 0 (Nat.zero_lt_succ _)
      dsimp only [ClockedSpaceTimeTM.runSteps, ClockedSpaceTimeTransducer.runSteps]
      rw [compileMT_tm_eq_tr_step M x c h0]
      have ih := tm_runSteps_eq_trans M x t ((compileMultiTapeToClockedTransducer M).stepCfg x c).1
        (fun s hs => by
          have := hnh (s + 1) (Nat.succ_lt_succ hs)
          dsimp only [ClockedSpaceTimeTransducer.runSteps] at this
          rcases hst : (compileMultiTapeToClockedTransducer M).stepCfg x c with ⟨c1, ob⟩
          rw [hst] at this; cases ob <;> exact this)
      rw [ih]; rcases (compileMultiTapeToClockedTransducer M).stepCfg x c with ⟨c1, ob⟩; cases ob <;> rfl

private theorem mtPass2Tracks_walk {K g : Nat} (hg : 0 < g) (cfg : MultiTapeConfig K g)
    (writes : Fin K → Fin g × HeadMove) (j : Nat) :
    let opsVec : Fin K → Fin (3 * g) := fun i => pack2 (encMove3 (writes i).2) (writes i).1
    let trks : Fin K → Fin g × Bool := fun i => (cfg.workTapes i (j + 1), decide (j + 1 = cfg.workHeads i))
    let v2 : Fin K → Fin 4 := fun i =>
      if cfg.workHeads i ≤ j + 1 then ⟨0, by decide⟩
      else match (writes i).2 with
        | .stay => ⟨3, by decide⟩
        | .left => if cfg.workHeads i = j + 2 then ⟨1, by decide⟩ else ⟨3, by decide⟩
        | .right => ⟨2, by decide⟩
    mtPass2Tracks hg false trks opsVec v2 =
      (fun i => (if j + 1 = cfg.workHeads i then (writes i).1 else cfg.workTapes i (j + 1),
        decide (j + 1 = match (writes i).2 with | .left => cfg.workHeads i - 1 | _ => cfg.workHeads i)),
       fun i => if cfg.workHeads i ≤ j then ⟨0, by decide⟩
        else match (writes i).2 with
          | .stay => ⟨3, by decide⟩
          | .left => if cfg.workHeads i = j + 1 then ⟨1, by decide⟩ else ⟨3, by decide⟩
          | .right => ⟨2, by decide⟩) := by
  dsimp only [mtPass2Tracks]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · dsimp only
    have hL : decMove3 (unpack2L (B := g) (pack2 (encMove3 (writes i).2) (writes i).1)) = (writes i).2 := by
      rw [unpack2L_pack2 hg]; exact decMove3_encMove3 _
    have hR : unpack2R hg (pack2 (encMove3 (writes i).2) (writes i).1) = (writes i).1 := unpack2R_pack2 hg _ _
    rw [hL, hR]
    rcases Nat.lt_trichotomy (cfg.workHeads i) (j + 1) with hlt | heq | hgt
    · simp only [show cfg.workHeads i ≤ j + 1 by omega, show j + 1 ≠ cfg.workHeads i by omega, decide_false,
        ↓reduceIte]
      cases (writes i).2 with
      | left => simp; omega
      | stay => simp; omega
      | right => simp; omega
    · rw [← heq]; simp only [le_refl, decide_true, and_true, ↓reduceIte]
      cases (writes i).2 <;> (simp; try omega)
    · simp only [show ¬ (cfg.workHeads i ≤ j + 1) by omega, show j + 1 ≠ cfg.workHeads i by omega, decide_false,
        ↓reduceIte]
      cases (writes i).2 with
      | left => by_cases h2 : cfg.workHeads i = j + 2 <;> (simp [h2]; try omega)
      | stay => simp; omega
      | right => simp; omega
  · dsimp only
    have hL : decMove3 (unpack2L (B := g) (pack2 (encMove3 (writes i).2) (writes i).1)) = (writes i).2 := by
      rw [unpack2L_pack2 hg]; exact decMove3_encMove3 _
    rw [hL]
    rcases Nat.lt_trichotomy (cfg.workHeads i) (j + 1) with hlt | heq | hgt
    · simp [show cfg.workHeads i ≤ j + 1 by omega, show cfg.workHeads i ≤ j by omega,
        show j + 1 ≠ cfg.workHeads i by omega]
    · rw [← heq]; simp only [le_refl, decide_true, and_true, ↓reduceIte]
      cases (writes i).2 <;> (simp; try omega)
    · simp only [show ¬ (cfg.workHeads i ≤ j + 1) by omega, show ¬ (cfg.workHeads i ≤ j) by omega,
        show j + 1 ≠ cfg.workHeads i by omega, decide_false, ↓reduceIte]
      cases (writes i).2 with
      | left => by_cases h2 : cfg.workHeads i = j + 2 <;> simp [h2, show cfg.workHeads i ≠ j + 1 by omega]
      | stay => simp
      | right => simp

private theorem mtPass2Tracks_zero {K g : Nat} (hg : 0 < g) (cfg : MultiTapeConfig K g)
    (writes : Fin K → Fin g × HeadMove) :
    let opsVec : Fin K → Fin (3 * g) := fun i => pack2 (encMove3 (writes i).2) (writes i).1
    let trks : Fin K → Fin g × Bool := fun i => (cfg.workTapes i 0, decide (0 = cfg.workHeads i))
    let v2 : Fin K → Fin 4 := fun i =>
      if cfg.workHeads i ≤ 0 then ⟨0, by decide⟩
      else match (writes i).2 with
        | .stay => ⟨3, by decide⟩
        | .left => if cfg.workHeads i = 1 then ⟨1, by decide⟩ else ⟨3, by decide⟩
        | .right => ⟨2, by decide⟩
    let midH : Fin K → Nat := fun i => match (writes i).2 with
      | .left => cfg.workHeads i - 1 | _ => cfg.workHeads i
    mtPass2Tracks hg true trks opsVec v2 =
      (fun i => (if 0 = cfg.workHeads i then (writes i).1 else cfg.workTapes i 0, decide (0 = midH i)),
       fun i => if (writes i).2 = .right then ⟨2, by decide⟩ else ⟨3, by decide⟩) := by
  dsimp only [mtPass2Tracks]
  have hm_cases : ∀ d : HeadMove, d = .left ∨ d = .stay ∨ d = .right := fun d => by cases d <;> simp
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · dsimp only
    have hL : decMove3 (unpack2L (B := g) (pack2 (encMove3 (writes i).2) (writes i).1)) = (writes i).2 := by
      rw [unpack2L_pack2 hg]; exact decMove3_encMove3 _
    have hR : unpack2R hg (pack2 (encMove3 (writes i).2) (writes i).1) = (writes i).1 := unpack2R_pack2 hg _ _
    rw [hL, hR]
    by_cases hw0 : cfg.workHeads i = 0
    · simp only [hw0, Nat.le_refl, decide_true, and_true, ↓reduceIte]
      rcases hm_cases (writes i).2 with hm | hm | hm <;> simp [hm]
    · have hnz : ¬ (cfg.workHeads i ≤ 0) := by omega
      have hne : (0 : Nat) ≠ cfg.workHeads i := by omega
      simp only [hnz, hne, decide_false, ↓reduceIte]
      rcases hm_cases (writes i).2 with hm | hm | hm
      · by_cases hk1 : cfg.workHeads i = 1 <;> (simp [hm, hk1]; try omega)
      · simp [hm, hne]
      · simp [hm, hne]
  · dsimp only
    have hL : decMove3 (unpack2L (B := g) (pack2 (encMove3 (writes i).2) (writes i).1)) = (writes i).2 := by
      rw [unpack2L_pack2 hg]; exact decMove3_encMove3 _
    rw [hL]
    by_cases hw0 : cfg.workHeads i = 0
    · simp only [hw0, Nat.le_refl, decide_true, and_true, ↓reduceIte]
      rcases hm_cases (writes i).2 with hm | hm | hm <;> simp [hm]
    · simp only [show ¬ (cfg.workHeads i ≤ 0) by omega, show (0 : Nat) ≠ cfg.workHeads i by omega,
        decide_false, ↓reduceIte]
      rcases hm_cases (writes i).2 with hm | hm | hm
      · by_cases hk1 : cfg.workHeads i = 1 <;> simp [hm, hk1]
      · simp [hm]
      · simp [hm]

private theorem mtPass3Tracks_step {K g : Nat} (cfg : MultiTapeConfig K g)
    (writes : Fin K → Fin g × HeadMove) (j : Nat) :
    let midH : Fin K → Nat := fun i => match (writes i).2 with | .left => cfg.workHeads i - 1 | _ => cfg.workHeads i
    let trks : Fin K → Fin g × Bool := fun i =>
      (if j = cfg.workHeads i then (writes i).1 else cfg.workTapes i j,
       if (writes i).2 = .right then
         if j ≤ cfg.workHeads i then decide (j = cfg.workHeads i)
         else if j = cfg.workHeads i + 1 then false else decide (j = cfg.workHeads i + 1)
       else decide (j = midH i))
    let v2 : Fin K → Fin 4 := fun i =>
      if (writes i).2 = .right then
        if j ≤ cfg.workHeads i then ⟨1, by decide⟩
        else if j = cfg.workHeads i + 1 then ⟨2, by decide⟩ else ⟨0, by decide⟩
      else ⟨0, by decide⟩
    mtPass3Tracks trks v2 =
      (fun i => (if j = cfg.workHeads i then (writes i).1 else cfg.workTapes i j,
        if (writes i).2 = .right then
          if j + 1 ≤ cfg.workHeads i then decide (j = cfg.workHeads i)
          else if j + 1 = cfg.workHeads i + 1 then false else decide (j = cfg.workHeads i + 1)
        else decide (j = midH i)),
       fun i => if (writes i).2 = .right then
          if j + 1 ≤ cfg.workHeads i then ⟨1, by decide⟩
          else if j + 1 = cfg.workHeads i + 1 then ⟨2, by decide⟩ else ⟨0, by decide⟩
        else ⟨0, by decide⟩) := by
  dsimp only [mtPass3Tracks]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  all_goals
    dsimp only; by_cases hr : (writes i).2 = .right
    · simp only [hr, ↓reduceIte]
      rcases Nat.lt_trichotomy j (cfg.workHeads i) with hlt | heq | hgt
      · simp [show j ≤ cfg.workHeads i by omega, show j + 1 ≤ cfg.workHeads i by omega,
          show j ≠ cfg.workHeads i by omega]
      · subst heq; simp
      · by_cases h4 : j = cfg.workHeads i + 1
        · subst h4; simp [show ¬ (cfg.workHeads i + 1 ≤ cfg.workHeads i) by omega,
            show ¬ (cfg.workHeads i + 2 ≤ cfg.workHeads i) by omega]
        · simp [show ¬ (j ≤ cfg.workHeads i) by omega, show ¬ (j + 1 ≤ cfg.workHeads i) by omega,
            show j ≠ cfg.workHeads i by omega, h4]
    · simp [hr]

private def optBoolList : Option Bool → List Bool
  | none => []
  | some b => [b]

private theorem compileMT_macro_step {K g : Nat} (M : MultiTapeMachine K g) (x : List Bool)
    (cfg : MultiTapeConfig K g) (hst_lt : cfg.state < M.numStates) (hnotH : ¬ (cfg.state = 1 ∨ cfg.state = 2)) :
    let stepRes := M.stepCfg x cfg; let cfg' := stepRes.1; let ob := stepRes.2
    let H := max (Finset.univ.sup cfg.workHeads) (Finset.univ.sup cfg'.workHeads)
    let F := compileMultiTapeToClockedTransducer M
    ∃ δ : Nat, 1 ≤ δ ∧ δ ≤ 4 * H + 4 ∧
      (∀ s ≤ δ, (F.runSteps x s ⟨mtReadySt M cfg.state, cfg.inHead, 0, mtEncTape M cfg⟩).1.workHead ≤ H) ∧
      (∀ s < δ, (F.runSteps x s ⟨mtReadySt M cfg.state, cfg.inHead, 0, mtEncTape M cfg⟩).1.state.val <
        5 * mtPayNum K g M.numStates) ∧
      (F.runSteps x δ ⟨mtReadySt M cfg.state, cfg.inHead, 0, mtEncTape M cfg⟩ =
        (⟨mtReadySt M cfg'.state, cfg'.inHead, 0, mtEncTape M cfg'⟩, match ob with | none => [] | some b => [b])) := by
  let P := mtPayNum K g M.numStates; have hQ : 0 < M.numStates := by have := M.hQ; omega
  have hp := mtPayNum_pos K M.hg hQ; let F := compileMultiTapeToClockedTransducer M
  let st0 : Fin M.numStates := ⟨cfg.state, hst_lt⟩
  let tr := M.delta st0 (readInput x cfg.inHead) (fun i => cfg.workTapes i (cfg.workHeads i))
  let cfg' := (M.stepCfg x cfg).1; let ob := (M.stepCfg x cfg).2
  have hstep_eq : M.stepCfg x cfg =
      ({ state := tr.1.val, inHead := applyMove x.length cfg.inHead tr.2.1,
         workHeads := fun i => applyWorkMove (cfg.workHeads i) (tr.2.2.1 i).2,
         workTapes := fun i j => if j = cfg.workHeads i then (tr.2.2.1 i).1 else cfg.workTapes i j }, tr.2.2.2) := by
    dsimp only [MultiTapeMachine.stepCfg]; simp only [hst_lt, hnotH, not_false_eq_true, and_self, ↓reduceDIte]; rfl
  let H₀ := Finset.univ.sup cfg.workHeads
  have hH₀ : ∀ i : Fin K, cfg.workHeads i ≤ H₀ := fun i => Finset.le_sup (Finset.mem_univ i)
  have hexH₀ : ∃ i₀ : Fin K, cfg.workHeads i₀ = H₀ := by
    obtain ⟨i, hi⟩ := Finset.exists_mem_eq_sup (s := Finset.univ) ⟨⟨0, M.hK⟩, Finset.mem_univ _⟩ cfg.workHeads
    exact ⟨i, hi.2.symm⟩
  let opsVec : Fin K → Fin (3 * g) := fun i => pack2 (encMove3 (tr.2.2.1 i).2) (tr.2.2.1 i).1
  let tape0 := mtEncTape M cfg
  let collectSt : Nat → Fin (5 * P + 2) := fun j =>
    compileMTState M.hg hQ ⟨1, by decide⟩ (encPay M.hg st0 .stay none
      (fun i => if cfg.workHeads i < j then ⟨(cfg.workTapes i (cfg.workHeads i)).val + 1, by
        have := (cfg.workTapes i (cfg.workHeads i)).isLt; omega⟩ else ⟨0, Nat.mul_pos (by decide) M.hg⟩)
      (fun _ => ⟨0, by decide⟩))
  let swLeftSt : Nat → Fin (5 * P + 2) := fun j =>
    compileMTState M.hg hQ ⟨2, by decide⟩ (encPay M.hg tr.1 tr.2.1 tr.2.2.2 opsVec fun i =>
      if cfg.workHeads i ≤ j then ⟨0, by decide⟩
      else match (tr.2.2.1 i).2 with
        | .stay => ⟨3, by decide⟩
        | .left => if cfg.workHeads i = j + 1 then ⟨1, by decide⟩ else ⟨3, by decide⟩
        | .right => ⟨2, by decide⟩)
  let midHeads : Fin K → Nat := fun i => match (tr.2.2.1 i).2 with | .left => cfg.workHeads i - 1 | _ => cfg.workHeads i
  let swLeftTape : Nat → Nat → Fin (mtWorkSymNum K g) := fun j m =>
    mkMTCell M.hg (decide (m = 0)) fun i =>
      if j < m then (if m = cfg.workHeads i then (tr.2.2.1 i).1 else cfg.workTapes i m, decide (m = midHeads i))
      else (cfg.workTapes i m, decide (m = cfg.workHeads i))
  have hcol0 : collectSt 0 = mtReadySt M cfg.state := by
    dsimp only [collectSt, mtReadySt]
    simp only [show cfg.state ≠ 1 by intro h; exact hnotH (Or.inl h),
      show cfg.state ≠ 2 by intro h; exact hnotH (Or.inr h), ↓reduceIte, Nat.not_lt_zero]
    congr 2; apply Fin.ext; simp [st0, Nat.mod_eq_of_lt hst_lt]
  have hm_cases : ∀ d : HeadMove, d = .left ∨ d = .stay ∨ d = .right := fun d => by cases d <;> simp
  have hswL_eq : swLeftTape H₀ = tape0 := by
    funext m; dsimp only [swLeftTape, tape0, mtEncTape]; congr 1; funext i
    by_cases hm : H₀ < m
    · have := hH₀ i; dsimp only [midHeads]
      rcases hm_cases (tr.2.2.1 i).2 with hmv | hmv | hmv <;>
        simp [hmv, hm, show m ≠ cfg.workHeads i by omega, show m ≠ cfg.workHeads i - 1 by omega]
    · simp [hm]
  have hmv_s : applyMove x.length cfg.inHead .stay = cfg.inHead := by cases x <;> rfl
  have hp1_run : ∀ r j : Nat, j + r = H₀ →
      (∀ s ≤ r, F.runSteps x s ⟨collectSt j, cfg.inHead, j, tape0⟩ =
        (⟨collectSt (j + s), cfg.inHead, j + s, tape0⟩, [])) := by
    intro r; induction r with
    | zero => intro j _ s hs; rw [Nat.le_zero.mp hs]; rfl
    | succ r ih =>
        intro j hj; obtain ⟨i₀, hi₀⟩ := hexH₀
        have hs_tr : F.stepCfg x ⟨collectSt j, cfg.inHead, j, tape0⟩ =
            (⟨collectSt (j + 1), cfg.inHead, j + 1, tape0⟩, none) := by
          have hst := compileMT_tr_step_eq (st := collectSt j) (st' := collectSt (j + 1))
            (inH := cfg.inHead) (inMv := .stay) (wH := j) (wH' := j + 1)
            (wt := tape0) (wt' := tape0) (wMv := .right) (em := none) M x
            (compileMT_mode_unpack (K := K) M.hg hQ ⟨1, by decide⟩ _).1 ?_ (fun _ _ => rfl) rfl
          · rwa [hmv_s] at hst
          · have hobs_fn : mtPass1Obs M.hg (mtCellTracks M.hg (tape0 j))
                (fun i => if cfg.workHeads i < j then ⟨(cfg.workTapes i (cfg.workHeads i)).val + 1, by
                  have := (cfg.workTapes i (cfg.workHeads i)).isLt; omega⟩ else ⟨0, Nat.mul_pos (by decide) M.hg⟩) =
                fun i => if cfg.workHeads i < j + 1 then ⟨(cfg.workTapes i (cfg.workHeads i)).val + 1, by
                  have := (cfg.workTapes i (cfg.workHeads i)).isLt; omega⟩ else ⟨0, Nat.mul_pos (by decide) M.hg⟩ := by
              funext i; apply Fin.ext; dsimp only [mtPass1Obs, tape0, mtEncTape]; simp only [mtCellTracks_mk]
              by_cases hje : j = cfg.workHeads i
              · subst hje; simp
              · by_cases hjl : cfg.workHeads i < j <;> simp [hje, hjl,
                  show (cfg.workHeads i < j + 1) ↔ (cfg.workHeads i < j) by omega]
            have hnot_all : (List.finRange K).all (fun i =>
                ((if cfg.workHeads i < j + 1 then ⟨(cfg.workTapes i (cfg.workHeads i)).val + 1, by
                    have := (cfg.workTapes i (cfg.workHeads i)).isLt; omega⟩
                  else ⟨0, Nat.mul_pos (by decide) M.hg⟩ : Fin (3 * g)).val != 0)) = false := by
              simp only [List.all_eq_false, List.mem_finRange, true_and, bne_iff_ne, ne_eq, not_not]
              exact ⟨i₀, by simp [show ¬ (cfg.workHeads i₀ < j + 1) by omega]⟩
            dsimp only [collectSt]; rw [compiledMTDelta_mode1]; dsimp only
            rw [hobs_fn, hnot_all]; simp only [Bool.false_eq_true, ↓reduceIte]
        intro s hs; cases s with
        | zero => rfl
        | succ s =>
            dsimp only [F, ClockedSpaceTimeTransducer.runSteps] at hs_tr ⊢; rw [hs_tr]
            simpa only [show j + 1 + s = j + (s + 1) by omega] using ih (j + 1) (by omega) s (by omega)
  have hcol_switch : compiledMTDelta M (collectSt H₀) (readInput x cfg.inHead) (tape0 H₀) =
      (swLeftSt H₀, .stay, tape0 H₀, .stay, none) := by
    have hobs_fn : mtPass1Obs M.hg (mtCellTracks M.hg (tape0 H₀))
        (fun i => if cfg.workHeads i < H₀ then
          ⟨(cfg.workTapes i (cfg.workHeads i)).val + 1, by have := (cfg.workTapes i (cfg.workHeads i)).isLt; omega⟩
        else ⟨0, Nat.mul_pos (by decide) M.hg⟩) =
        fun i => ⟨(cfg.workTapes i (cfg.workHeads i)).val + 1, by
          have := (cfg.workTapes i (cfg.workHeads i)).isLt; omega⟩ := by
      funext i; apply Fin.ext; dsimp only [mtPass1Obs, tape0, mtEncTape]; simp only [mtCellTracks_mk]
      rcases Nat.lt_or_eq_of_le (hH₀ i) with hlt | heq
      · simp [show H₀ ≠ cfg.workHeads i by omega, hlt]
      · simp [← heq]
    have hall : (List.finRange K).all (fun i =>
        ((⟨(cfg.workTapes i (cfg.workHeads i)).val + 1, by
          have := (cfg.workTapes i (cfg.workHeads i)).isLt; omega⟩ : Fin (3 * g)).val != 0)) = true := by
      rw [List.all_eq_true]; intro i _; simp
    dsimp only [collectSt]; rw [compiledMTDelta_mode1]; dsimp only
    rw [hobs_fn, hall]; simp only [↓reduceIte]
    have hobs_eq : (fun i : Fin K => ⟨((⟨(cfg.workTapes i (cfg.workHeads i)).val + 1, by
        have := (cfg.workTapes i (cfg.workHeads i)).isLt; omega⟩ : Fin (3 * g)).val - 1) % g, Nat.mod_lt _ M.hg⟩) =
        fun i => cfg.workTapes i (cfg.workHeads i) := by
      funext i; exact Fin.ext (by simp [Nat.mod_eq_of_lt (cfg.workTapes i (cfg.workHeads i)).isLt])
    rw [hobs_eq]
    have hv2 : (fun _ : Fin K => (⟨0, by decide⟩ : Fin 4)) = fun i =>
        if cfg.workHeads i ≤ H₀ then ⟨0, by decide⟩
        else match (tr.2.2.1 i).2 with
          | .stay => ⟨3, by decide⟩
          | .left => if cfg.workHeads i = H₀ + 1 then ⟨1, by decide⟩ else ⟨3, by decide⟩
          | .right => ⟨2, by decide⟩ :=
      funext fun i => by simp [hH₀ i]
    refine Prod.ext ?_ rfl; dsimp only [swLeftSt]; rw [hv2]
  let anyRight : Bool := (List.finRange K).any fun i => (tr.2.2.1 i).2 == .right
  let midTape : Nat → Fin (mtWorkSymNum K g) := fun m => mkMTCell M.hg (decide (m = 0)) fun i =>
    (if m = cfg.workHeads i then (tr.2.2.1 i).1 else cfg.workTapes i m, decide (m = midHeads i))
  have hp2_walk : ∀ j : Nat, j ≤ H₀ →
      ∀ s ≤ j, F.runSteps x s ⟨swLeftSt j, cfg.inHead, j, swLeftTape j⟩ =
        (⟨swLeftSt (j - s), cfg.inHead, j - s, swLeftTape (j - s)⟩, []) := by
    intro j; induction j with
    | zero => intro _ s hs; rw [Nat.le_zero.mp hs]; rfl
    | succ j ih =>
        intro hj1
        have hs_tr : F.stepCfg x ⟨swLeftSt (j + 1), cfg.inHead, j + 1, swLeftTape (j + 1)⟩ =
            (⟨swLeftSt j, cfg.inHead, j, swLeftTape j⟩, none) := by
          have hst := compileMT_tr_step_eq (st := swLeftSt (j + 1)) (st' := swLeftSt j)
            (inH := cfg.inHead) (inMv := .stay) (wH := j + 1) (wH' := j)
            (wt := swLeftTape (j + 1)) (wt' := swLeftTape j) (wMv := .left) (em := none) M x
            (compileMT_mode_unpack (K := K) M.hg hQ ⟨2, by decide⟩ _).1 ?_ (fun m hm => ?_) rfl
          · rwa [hmv_s] at hst
          · dsimp only [swLeftSt]; rw [(compiledMTDelta_postCollect ..).1]; dsimp only [swLeftTape]
            simp only [mtCellIsZero_mk, mtCellTracks_mk, show decide (j + 1 = 0) = false by simp,
              Nat.lt_irrefl, Bool.false_eq_true, ↓reduceIte]
            have hp2 := mtPass2Tracks_walk M.hg cfg tr.2.2.1 j; dsimp only at hp2; rw [hp2]
            simp only [show j < j + 1 by omega, ↓reduceIte, midHeads]
          · dsimp only [swLeftTape]; congr 1; funext i; by_cases hj : j < m
            · simp [hj, show j + 1 < m by omega]
            · simp [hj, show ¬ (j + 1 < m) by omega]
        intro s hs; cases s with
        | zero => rfl
        | succ s =>
            dsimp only [F, ClockedSpaceTimeTransducer.runSteps] at hs_tr ⊢; rw [hs_tr]
            simpa only [show j - s = j + 1 - (s + 1) by omega] using ih (by omega) s (by omega)
  have hsw0_upd : (fun m => if m = 0 then midTape 0 else swLeftTape 0 m) = midTape := by
    funext m; by_cases hm : m = 0
    · subst hm; simp
    · simp [hm, show 0 < m by omega, swLeftTape, midTape, midHeads]
  let swRightSt : (Fin K → Fin 4) → Fin (5 * P + 2) := fun v2 =>
    compileMTState M.hg hQ ⟨3, by decide⟩ (encPay M.hg tr.1 tr.2.1 tr.2.2.2 opsVec v2)
  have hlt_colH := compileMT_mode_unpack (K := K) M.hg hQ ⟨1, by decide⟩
    (encPay M.hg st0 .stay none (fun i => if cfg.workHeads i < H₀ then
      ⟨(cfg.workTapes i (cfg.workHeads i)).val + 1, by have := (cfg.workTapes i (cfg.workHeads i)).isLt; omega⟩
      else ⟨0, Nat.mul_pos (by decide) M.hg⟩) (fun _ => ⟨0, by decide⟩))
  have hlt_sw0 := compileMT_mode_unpack (K := K) M.hg hQ ⟨2, by decide⟩
    (encPay M.hg tr.1 tr.2.1 tr.2.2.2 opsVec fun i =>
      if cfg.workHeads i ≤ 0 then ⟨0, by decide⟩
      else match (tr.2.2.1 i).2 with
        | .stay => ⟨3, by decide⟩ | .left => if cfg.workHeads i = 1 then ⟨1, by decide⟩ else ⟨3, by decide⟩
        | .right => ⟨2, by decide⟩)
  have hp1_done : ∀ s ≤ H₀, F.runSteps x s ⟨collectSt 0, cfg.inHead, 0, tape0⟩ =
      (⟨collectSt s, cfg.inHead, s, tape0⟩, []) := fun s hs => by
    simpa only [Nat.zero_add] using hp1_run H₀ 0 (Nat.zero_add H₀) s hs
  have hp2_done := hp2_walk H₀ le_rfl
  have hcol_tr : F.stepCfg x ⟨collectSt H₀, cfg.inHead, H₀, tape0⟩ =
      (⟨swLeftSt H₀, cfg.inHead, H₀, swLeftTape H₀⟩, none) := by
    have hst := compileMT_tr_step_eq (wt' := swLeftTape H₀) (wMv := .stay) M x hlt_colH.1
      (by rw [hcol_switch, hswL_eq]) (fun _ _ => by rw [hswL_eq]) rfl
    rwa [hmv_s] at hst
  have h1_tr : ∀ s ≤ H₀ + 1, F.runSteps x s ⟨collectSt 0, cfg.inHead, 0, tape0⟩ =
      (if s ≤ H₀ then ⟨collectSt s, cfg.inHead, s, tape0⟩ else ⟨swLeftSt H₀, cfg.inHead, H₀, swLeftTape H₀⟩, []) := by
    intro s hs; by_cases hs0 : s ≤ H₀
    · simp only [hs0, ↓reduceIte]; exact hp1_done s hs0
    · have hs' : s = H₀ + 1 := by omega
      subst hs'; simp only [show ¬ (H₀ + 1 ≤ H₀) by omega, ↓reduceIte]
      rw [st_trans_runSteps_add, hp1_done H₀ le_rfl]; dsimp only [F, ClockedSpaceTimeTransducer.runSteps]
      rw [hcol_tr]; simp
  have h1_fin := h1_tr (H₀ + 1) le_rfl; simp only [show ¬ (H₀ + 1 ≤ H₀) by omega, ↓reduceIte] at h1_fin
  by_cases hR : anyRight = true
  · have hexR : ∃ i : Fin K, (tr.2.2.1 i).2 = .right := by
      dsimp only [anyRight] at hR; rw [List.any_eq_true] at hR; rcases hR with ⟨i, _, hi⟩; exact ⟨i, beq_iff_eq.mp hi⟩
    let H' := Finset.univ.sup cfg'.workHeads; let S_R := Finset.univ.filter fun i => (tr.2.2.1 i).2 = .right
    let H_R := S_R.sup fun i => cfg.workHeads i + 1
    have hHR_le : ∀ i : Fin K, (tr.2.2.1 i).2 = .right → cfg.workHeads i + 1 ≤ H' := fun i hi => by
      have hwh : cfg'.workHeads i = cfg.workHeads i + 1 := by
        dsimp only [cfg']; rw [hstep_eq]; dsimp only [applyWorkMove]; rw [hi]
      rw [← hwh]; exact Finset.le_sup (Finset.mem_univ i)
    have hHR_pos : 0 < H_R := by
      rcases hexR with ⟨i₀, hi₀⟩
      have hmem : i₀ ∈ S_R := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
      have hle : cfg.workHeads i₀ + 1 ≤ H_R := Finset.le_sup (f := fun i => cfg.workHeads i + 1) hmem
      omega
    have hHR_bound : H_R ≤ H' := Finset.sup_le fun i hi => hHR_le i (Finset.mem_filter.mp hi).2
    have hex_HR : ∃ iR : Fin K, (tr.2.2.1 iR).2 = .right ∧ cfg.workHeads iR + 1 = H_R := by
      rcases hexR with ⟨i₀, hi₀⟩
      obtain ⟨i₁, hi₁, hmx⟩ := S_R.exists_mem_eq_sup
        ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩ (fun i => cfg.workHeads i + 1)
      exact ⟨i₁, (Finset.mem_filter.mp hi₁).2, hmx.symm⟩
    have hHR_mem : ∀ i : Fin K, (tr.2.2.1 i).2 = .right → cfg.workHeads i + 1 ≤ H_R := fun i hi =>
      Finset.le_sup (f := fun k => cfg.workHeads k + 1) (s := S_R) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hsw0_step : compiledMTDelta M (swLeftSt 0) (readInput x cfg.inHead) (swLeftTape 0 0) =
        (swRightSt (fun i => if (tr.2.2.1 i).2 = .right then ⟨1, by decide⟩ else ⟨0, by decide⟩),
         .stay, midTape 0, .stay, none) := by
      dsimp only [swLeftSt]; rw [(compiledMTDelta_postCollect ..).1]; dsimp only [swLeftTape]
      simp only [mtCellIsZero_mk, mtCellTracks_mk, decide_true, Nat.not_lt_zero, ↓reduceIte]
      have hp0 := mtPass2Tracks_zero M.hg cfg tr.2.2.1; dsimp only at hp0; rw [hp0]
      have hany : (List.finRange K).any (fun i =>
          ((if (tr.2.2.1 i).2 = .right then ⟨2, by decide⟩ else (⟨3, by decide⟩ : Fin 4)).val == 2)) = true := by
        rw [List.any_eq_true]; rcases hexR with ⟨i₀, hi₀⟩; exact ⟨i₀, List.mem_finRange i₀, by simp [hi₀]⟩
      dsimp only; rw [hany]; simp only [↓reduceIte]
      have hv : (fun i : Fin K =>
          if ((if (tr.2.2.1 i).2 = .right then (⟨2, by decide⟩ : Fin 4) else ⟨3, by decide⟩).val == 2) then
            (⟨1, by decide⟩ : Fin 4) else ⟨0, by decide⟩) =
          fun i => if (tr.2.2.1 i).2 = .right then ⟨1, by decide⟩ else ⟨0, by decide⟩ :=
        funext fun i => by by_cases hri : (tr.2.2.1 i).2 = .right <;> simp [hri]
      refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl rfl))
      dsimp only [swRightSt]; rw [hv]
    let rState : Nat → Fin (5 * P + 2) := fun j => swRightSt fun i =>
      if (tr.2.2.1 i).2 = .right then
        if j ≤ cfg.workHeads i then ⟨1, by decide⟩
        else if j = cfg.workHeads i + 1 then ⟨2, by decide⟩ else ⟨0, by decide⟩
      else ⟨0, by decide⟩
    let rTape : Nat → Nat → Fin (mtWorkSymNum K g) := fun j m => mkMTCell M.hg (decide (m = 0)) fun i =>
      (if m = cfg.workHeads i then (tr.2.2.1 i).1 else cfg.workTapes i m,
       if (tr.2.2.1 i).2 = .right then
         if j ≤ cfg.workHeads i then decide (m = cfg.workHeads i)
         else if j = cfg.workHeads i + 1 then false else decide (m = cfg.workHeads i + 1)
       else decide (m = midHeads i))
    let rewindSt : Fin (5 * P + 2) :=
      compileMTState M.hg hQ ⟨4, by decide⟩ (encPay M.hg tr.1 tr.2.1 tr.2.2.2 opsVec (fun _ => ⟨0, by decide⟩))
    have hr0_st : rState 0 = swRightSt (fun i => if (tr.2.2.1 i).2 = .right then ⟨1, by decide⟩ else ⟨0, by decide⟩) :=
      congrArg swRightSt (funext fun i => by by_cases hr : (tr.2.2.1 i).2 = .right <;> simp [hr])
    have hr0_tp : rTape 0 = midTape := by
      funext m; dsimp only [rTape, midTape]; congr 1; funext i
      by_cases hr : (tr.2.2.1 i).2 = .right <;> simp [hr, midHeads]
    have hp3_run : ∀ u j : Nat, j + u = H_R →
        (∀ s ≤ u, F.runSteps x s ⟨rState j, cfg.inHead, j, rTape j⟩ =
          (⟨rState (j + s), cfg.inHead, j + s, rTape (j + s)⟩, [])) ∧
        (F.runSteps x (u + 1) ⟨rState j, cfg.inHead, j, rTape j⟩ =
          (⟨rewindSt, cfg.inHead, H_R - 1, mtEncTape M cfg'⟩, [])) := by
      intro u; induction u with
      | zero =>
          intro j hj
          have hje : j = H_R := by omega
          subst hje
          have hs_tr : F.stepCfg x ⟨rState H_R, cfg.inHead, H_R, rTape H_R⟩ =
              (⟨rewindSt, cfg.inHead, H_R - 1, mtEncTape M cfg'⟩, none) := by
            have hst := compileMT_tr_step_eq (st := rState H_R) (st' := rewindSt)
              (inH := cfg.inHead) (inMv := .stay) (wH := H_R) (wH' := H_R - 1)
              (wt := rTape H_R) (wt' := mtEncTape M cfg') (wMv := .left) (em := none) M x
              (compileMT_mode_unpack (K := K) M.hg hQ ⟨3, by decide⟩ _).1 ?_ (fun m hm => ?_) rfl
            · rwa [hmv_s] at hst
            · dsimp only [rState, swRightSt]; rw [(compiledMTDelta_postCollect ..).2.1]; dsimp only [rTape]
              simp only [mtCellIsZero_mk, mtCellTracks_mk]
              have hnz : decide (H_R = 0) = false := by simp; omega
              have hp3 := mtPass3Tracks_step cfg tr.2.2.1 H_R; dsimp only at hp3; rw [hp3]
              have hall0 : (List.finRange K).all (fun i => ((if (tr.2.2.1 i).2 = .right then
                  if H_R + 1 ≤ cfg.workHeads i then ⟨1, by decide⟩
                  else if H_R + 1 = cfg.workHeads i + 1 then ⟨2, by decide⟩ else ⟨0, by decide⟩
                else (⟨0, by decide⟩ : Fin 4)).val == 0)) = true := by
                rw [List.all_eq_true]; intro i _; by_cases hr : (tr.2.2.1 i).2 = .right
                · have := hHR_mem i hr
                  simp [hr, show ¬ (H_R + 1 ≤ cfg.workHeads i) by omega,
                    show H_R ≠ cfg.workHeads i by omega]
                · simp [hr]
              dsimp only; rw [hall0, hnz]; simp only [↓reduceIte, Bool.false_eq_true]
              refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
              dsimp only [mtEncTape, cfg']; rw [hstep_eq, hnz]; congr 1; funext i
              by_cases hr : (tr.2.2.1 i).2 = .right
              · have := hHR_mem i hr
                simp [hr, show ¬ (H_R + 1 ≤ cfg.workHeads i) by omega,
                  show H_R ≠ cfg.workHeads i by omega, applyWorkMove]
              · simp only [hr, ↓reduceIte, applyWorkMove]
                rcases hm_cases (tr.2.2.1 i).2 with hmv | hmv | hmv
                · simp [hmv]
                · simp [hmv]
                · exact absurd hmv hr
            · dsimp only [rTape, mtEncTape, cfg']; rw [hstep_eq]; congr 1; funext i
              by_cases hr : (tr.2.2.1 i).2 = .right
              · have := hHR_mem i hr
                simp only [hr, show ¬ (H_R ≤ cfg.workHeads i) by omega, ↓reduceIte, applyWorkMove]
                by_cases h4 : H_R = cfg.workHeads i + 1
                · simp [h4, show m ≠ cfg.workHeads i + 1 by omega]
                · simp [h4]
              · simp only [hr, ↓reduceIte, applyWorkMove]
                rcases hm_cases (tr.2.2.1 i).2 with hmv | hmv | hmv
                · simp [hmv, midHeads]
                · simp [hmv, midHeads]
                · exact absurd hmv hr
          refine ⟨fun s hs => by rw [Nat.le_zero.mp hs]; rfl, ?_⟩
          dsimp only [ClockedSpaceTimeTransducer.runSteps]; rw [hs_tr]
      | succ u ih =>
          intro j hj; have hjlt : j < H_R := by omega
          have hs_tr : F.stepCfg x ⟨rState j, cfg.inHead, j, rTape j⟩ =
              (⟨rState (j + 1), cfg.inHead, j + 1, rTape (j + 1)⟩, none) := by
            have hst := compileMT_tr_step_eq (st := rState j) (st' := rState (j + 1))
              (inH := cfg.inHead) (inMv := .stay) (wH := j) (wH' := j + 1)
              (wt := rTape j) (wt' := rTape (j + 1)) (wMv := .right) (em := none) M x
              (compileMT_mode_unpack (K := K) M.hg hQ ⟨3, by decide⟩ _).1 ?_ (fun m hm => ?_) rfl
            · rwa [hmv_s] at hst
            · dsimp only [rState, swRightSt]; rw [(compiledMTDelta_postCollect ..).2.1]; dsimp only [rTape]
              simp only [mtCellIsZero_mk, mtCellTracks_mk]
              have hp3 := mtPass3Tracks_step cfg tr.2.2.1 j; dsimp only at hp3; rw [hp3]
              rcases hex_HR with ⟨iR, hiR, hHR_iR⟩
              have hnot0 : (List.finRange K).all (fun i => ((if (tr.2.2.1 i).2 = .right then
                  if j + 1 ≤ cfg.workHeads i then ⟨1, by decide⟩
                  else if j + 1 = cfg.workHeads i + 1 then ⟨2, by decide⟩ else ⟨0, by decide⟩
                else (⟨0, by decide⟩ : Fin 4)).val == 0)) = false := by
                simp only [List.all_eq_false, List.mem_finRange, true_and]
                refine ⟨iR, ?_⟩
                have hsplit : j < cfg.workHeads iR ∨ j = cfg.workHeads iR := by
                  rw [← hHR_iR] at hjlt; omega
                rcases hsplit with hlt | heq
                · simp [hiR, show j + 1 ≤ cfg.workHeads iR by omega]
                · rw [heq]; simp [hiR, show ¬ (cfg.workHeads iR + 1 ≤ cfg.workHeads iR) by omega]
              dsimp only; rw [hnot0]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
            · dsimp only [rTape]; congr 1; funext i; by_cases hr : (tr.2.2.1 i).2 = .right
              · rcases Nat.lt_trichotomy j (cfg.workHeads i) with hlt | heq | hgt
                · simp [hr, show j ≤ cfg.workHeads i by omega, show j + 1 ≤ cfg.workHeads i by omega]
                · rw [← heq]; simp [hr, hm, show ¬ (j + 1 ≤ j) by omega]
                · by_cases h4 : j = cfg.workHeads i + 1
                  · subst h4; simp [hr, hm, show ¬ (cfg.workHeads i + 1 ≤ cfg.workHeads i) by omega,
                      show ¬ (cfg.workHeads i + 1 + 1 ≤ cfg.workHeads i) by omega]
                  · simp [hr, show ¬ (j ≤ cfg.workHeads i) by omega, show ¬ (j + 1 ≤ cfg.workHeads i) by omega,
                      show j ≠ cfg.workHeads i by omega, h4]
              · simp [hr]
          obtain ⟨ih1, ih2⟩ := ih (j + 1) (by omega)
          refine ⟨fun s hs => ?_, by dsimp only [F, ClockedSpaceTimeTransducer.runSteps]; rw [hs_tr]; exact ih2⟩
          cases s with
          | zero => rfl
          | succ s =>
              dsimp only [F, ClockedSpaceTimeTransducer.runSteps] at hs_tr ⊢; rw [hs_tr]
              simpa only [show j + 1 + s = j + (s + 1) by omega] using ih1 s (by omega)
    have hp4_walk : ∀ j : Nat,
        (∀ s ≤ j, F.runSteps x s ⟨rewindSt, cfg.inHead, j, mtEncTape M cfg'⟩ =
          (⟨rewindSt, cfg.inHead, j - s, mtEncTape M cfg'⟩, [])) ∧
        (F.runSteps x (j + 1) ⟨rewindSt, cfg.inHead, j, mtEncTape M cfg'⟩ =
          (⟨mtReadySt M cfg'.state, cfg'.inHead, 0, mtEncTape M cfg'⟩, optBoolList ob)) := by
      intro j; induction j with
      | zero =>
          have hs_tr : F.stepCfg x ⟨rewindSt, cfg.inHead, 0, mtEncTape M cfg'⟩ =
              (⟨mtReadySt M cfg'.state, cfg'.inHead, 0, mtEncTape M cfg'⟩, ob) := by
            have hin_eq : applyMove x.length cfg.inHead tr.2.1 = cfg'.inHead := by dsimp only [cfg']; rw [hstep_eq]
            have hob_eq : tr.2.2.2 = ob := by dsimp only [ob]; rw [hstep_eq]
            have hst_eq : tr.1.val = cfg'.state := by dsimp only [cfg']; rw [hstep_eq]
            rw [← hin_eq, ← hob_eq]
            refine compileMT_tr_step_eq (wMv := .stay) M x (compileMT_mode_unpack (K := K) M.hg hQ ⟨4, by decide⟩ _).1
              ?_ (fun _ _ => rfl) rfl
            dsimp only [rewindSt]; rw [(compiledMTDelta_postCollect ..).2.2]; dsimp only [mtEncTape]
            simp only [mtCellIsZero_mk, decide_true, ↓reduceIte]
            exact congrArg (fun q => (mtReadySt M q, tr.2.1, mtEncTape M cfg' 0, HeadMove.stay, tr.2.2.2)) hst_eq
          refine ⟨fun s hs => by rw [Nat.le_zero.mp hs]; rfl, ?_⟩
          dsimp only [F, ClockedSpaceTimeTransducer.runSteps]; rw [hs_tr]; cases ob <;> rfl
      | succ j ih =>
          have hs_tr : F.stepCfg x ⟨rewindSt, cfg.inHead, j + 1, mtEncTape M cfg'⟩ =
              (⟨rewindSt, cfg.inHead, j, mtEncTape M cfg'⟩, none) := by
            have hst := compileMT_tr_step_eq (st := rewindSt) (st' := rewindSt)
              (inH := cfg.inHead) (inMv := .stay) (wH := j + 1) (wH' := j)
              (wt := mtEncTape M cfg') (wt' := mtEncTape M cfg') (wMv := .left) (em := none) M x
              (compileMT_mode_unpack (K := K) M.hg hQ ⟨4, by decide⟩ _).1 ?_ (fun _ _ => rfl) rfl
            · rwa [hmv_s] at hst
            · dsimp only [rewindSt]; rw [(compiledMTDelta_postCollect ..).2.2]; dsimp only [mtEncTape]
              simp only [mtCellIsZero_mk, show decide (j + 1 = 0) = false by simp, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨ih1, ih2⟩ := ih
          refine ⟨fun s hs => ?_, by dsimp only [F, ClockedSpaceTimeTransducer.runSteps]; rw [hs_tr]; exact ih2⟩
          cases s with
          | zero => rfl
          | succ s =>
              dsimp only [F, ClockedSpaceTimeTransducer.runSteps] at hs_tr ⊢; rw [hs_tr]
              simpa only [show j - s = j + 1 - (s + 1) by omega] using ih1 s (by omega)
    have hsw0_tr : F.stepCfg x ⟨swLeftSt 0, cfg.inHead, 0, swLeftTape 0⟩ =
        (⟨rState 0, cfg.inHead, 0, rTape 0⟩, none) := by
      have hst := compileMT_tr_step_eq (st := swLeftSt 0) (st' := rState 0)
        (inH := cfg.inHead) (inMv := .stay) (wH := 0) (wH' := 0)
        (wt := swLeftTape 0) (wt' := rTape 0) (wMv := .stay) (em := none)
        M x hlt_sw0.1 ?_ (fun m hm => ?_) rfl
      · rwa [hmv_s] at hst
      · rw [hr0_st, hr0_tp]; exact hsw0_step
      · have := congrFun hsw0_upd m; simp only [hm, ↓reduceIte] at this; rw [hr0_tp, this]
    obtain ⟨hp3_mid, hp3_fin⟩ := hp3_run H_R 0 (Nat.zero_add H_R)
    obtain ⟨hp4_mid, hp4_fin⟩ := hp4_walk (H_R - 1)
    let d1 := H₀ + 1; let d2 := H₀ + 1; let d3 := H_R + 1; let d4 := H_R; let δ := d1 + d2 + d3 + d4
    have h12_tr : F.runSteps x (d1 + d2) ⟨collectSt 0, cfg.inHead, 0, tape0⟩ =
        (⟨rState 0, cfg.inHead, 0, rTape 0⟩, []) := by
      rw [show d1 + d2 = (H₀ + 1) + (H₀ + 1) from rfl, st_trans_runSteps_add, h1_fin]
      dsimp only; rw [st_trans_runSteps_add, hp2_done H₀ le_rfl]
      dsimp only [ClockedSpaceTimeTransducer.runSteps]; rw [Nat.sub_self, hsw0_tr]; rfl
    have h123_tr : F.runSteps x (d1 + d2 + d3) ⟨collectSt 0, cfg.inHead, 0, tape0⟩ =
        (⟨rewindSt, cfg.inHead, H_R - 1, mtEncTape M cfg'⟩, []) := by
      rw [st_trans_runSteps_add, h12_tr]; dsimp only; rw [hp3_fin]; rfl
    have hH_le : H₀ ≤ max H₀ H' ∧ H_R ≤ max H₀ H' := ⟨le_max_left _ _, le_trans hHR_bound (le_max_right _ _)⟩
    have h_st_step : ∀ s < δ, (F.runSteps x s ⟨collectSt 0, cfg.inHead, 0, tape0⟩).1.workHead ≤ max H₀ H' ∧
        (F.runSteps x s ⟨collectSt 0, cfg.inHead, 0, tape0⟩).1.state.val < 5 * P := by
      intro s hs; by_cases hs1 : s ≤ H₀
      · rw [h1_tr s (by omega)]; simp only [hs1, ↓reduceIte]
        exact ⟨le_trans (by omega) hH_le.1, (compileMT_mode_unpack (K := K) M.hg hQ ⟨1, by decide⟩ _).1⟩
      · by_cases hs2 : s ≤ d1 + H₀
        · rw [show s = d1 + (s - d1) by omega, st_trans_runSteps_add, h1_fin]
          dsimp only; rw [hp2_done (s - d1) (by omega)]
          exact ⟨le_trans (by dsimp only; omega) hH_le.1, (compileMT_mode_unpack (K := K) M.hg hQ ⟨2, by decide⟩ _).1⟩
        · by_cases hs3 : s ≤ d1 + d2 + H_R
          · rw [show s = (d1 + d2) + (s - (d1 + d2)) by omega, st_trans_runSteps_add, h12_tr]
            dsimp only; rw [hp3_mid (s - (d1 + d2)) (by omega)]
            exact ⟨le_trans (by dsimp only; omega) hH_le.2, (compileMT_mode_unpack (K := K) M.hg hQ ⟨3, by decide⟩ _).1⟩
          · rw [show s = (d1 + d2 + d3) + (s - (d1 + d2 + d3)) by omega, st_trans_runSteps_add, h123_tr]
            dsimp only; rw [hp4_mid (s - (d1 + d2 + d3)) (by omega)]
            have hHR_le' : H_R ≤ max H₀ H' := hH_le.2
            exact ⟨le_trans (by dsimp only; omega) hHR_le', (compileMT_mode_unpack (K := K) M.hg hQ ⟨4, by decide⟩ _).1⟩
    have hfin_tr : F.runSteps x δ ⟨collectSt 0, cfg.inHead, 0, tape0⟩ =
        (⟨mtReadySt M cfg'.state, cfg'.inHead, 0, mtEncTape M cfg'⟩, optBoolList ob) := by
      rw [show δ = (d1 + d2 + d3) + d4 from rfl, st_trans_runSteps_add, h123_tr]
      dsimp only; rw [show d4 = (H_R - 1) + 1 by omega, hp4_fin]; simp only [List.nil_append]
    have hδ_le : δ ≤ 4 * max H₀ H' + 4 := by
      dsimp only [δ, d1, d2, d3, d4]; have := hH_le.1; have := hH_le.2; omega
    refine ⟨δ, by dsimp only [δ, d1, d2, d3, d4]; omega, by simpa only [H', cfg'] using hδ_le, ?_, ?_, ?_⟩
    · intro s hs; rw [← hcol0]; by_cases hlt : s < δ
      · exact (h_st_step s hlt).1
      · have heq : s = δ := by omega
        subst heq; rw [hfin_tr]; exact Nat.zero_le _
    · intro s hs; rw [← hcol0]; exact (h_st_step s hs).2
    · dsimp only [F, cfg', ob, tape0] at hfin_tr
      rw [show (match (M.stepCfg x cfg).2 with | none => [] | some b => [b]) = optBoolList (M.stepCfg x cfg).2 by
        cases (M.stepCfg x cfg).2 <;> rfl]
      rw [← hcol0]; exact hfin_tr
  · have hnoR : ∀ i : Fin K, (tr.2.2.1 i).2 ≠ .right := fun i hi =>
      hR (List.any_eq_true.mpr ⟨i, List.mem_finRange i, beq_iff_eq.mpr hi⟩)
    have hmid_eq : midTape = mtEncTape M cfg' := by
      funext m; dsimp only [midTape, mtEncTape, cfg']; rw [hstep_eq]; congr 1; funext i
      have hi := hnoR i; dsimp only [midHeads, applyWorkMove]
      rcases hm_cases (tr.2.2.1 i).2 with hmv | hmv | hmv
      · simp [hmv]
      · simp [hmv]
      · exact absurd hmv hi
    have hsw0_tr : F.stepCfg x ⟨swLeftSt 0, cfg.inHead, 0, swLeftTape 0⟩ =
        (⟨mtReadySt M cfg'.state, cfg'.inHead, 0, mtEncTape M cfg'⟩, ob) := by
      have hin_eq : applyMove x.length cfg.inHead tr.2.1 = cfg'.inHead := by dsimp only [cfg']; rw [hstep_eq]
      have hob_eq : tr.2.2.2 = ob := by dsimp only [ob]; rw [hstep_eq]
      rw [← hin_eq, ← hob_eq]; refine compileMT_tr_step_eq (wMv := .stay) M x hlt_sw0.1 ?_ (fun m hm => ?_) rfl
      · dsimp only [swLeftSt]; rw [(compiledMTDelta_postCollect ..).1]; dsimp only [swLeftTape]
        simp only [mtCellIsZero_mk, mtCellTracks_mk, decide_true, Nat.not_lt_zero, ↓reduceIte]
        have hp0 := mtPass2Tracks_zero M.hg cfg tr.2.2.1; dsimp only at hp0; rw [hp0]
        have hany_f : (List.finRange K).any (fun i =>
            ((if (tr.2.2.1 i).2 = .right then ⟨2, by decide⟩ else (⟨3, by decide⟩ : Fin 4)).val == 2)) = false := by
          rw [List.any_eq_false]; intro i _; simp [hnoR i]
        dsimp only; rw [hany_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine Prod.ext ?_ (Prod.ext rfl (Prod.ext (by rw [← hmid_eq]; rfl) rfl))
        dsimp only [mtReadySt, cfg']; rw [hstep_eq]
      · have := congrFun hsw0_upd m; simp only [hm, ↓reduceIte] at this; rw [← hmid_eq, this]
    let δ := (H₀ + 1) + (H₀ + 1)
    have hfin_tr : F.runSteps x δ ⟨collectSt 0, cfg.inHead, 0, tape0⟩ =
        (⟨mtReadySt M cfg'.state, cfg'.inHead, 0, mtEncTape M cfg'⟩, optBoolList ob) := by
      rw [show δ = (H₀ + 1) + (H₀ + 1) from rfl, st_trans_runSteps_add, h1_fin]
      dsimp only; rw [st_trans_runSteps_add, hp2_done H₀ le_rfl]
      dsimp only [ClockedSpaceTimeTransducer.runSteps]; rw [Nat.sub_self, hsw0_tr]
      cases ob <;> rfl
    have h_st_step : ∀ s < δ,
        (F.runSteps x s ⟨collectSt 0, cfg.inHead, 0, tape0⟩).1.workHead ≤ max H₀ (Finset.univ.sup cfg'.workHeads) ∧
        (F.runSteps x s ⟨collectSt 0, cfg.inHead, 0, tape0⟩).1.state.val < 5 * P := by
      intro s hs; by_cases hs1 : s ≤ H₀
      · rw [h1_tr s (by omega)]; simp only [hs1, ↓reduceIte]
        exact ⟨le_trans (by omega) (le_max_left _ _), (compileMT_mode_unpack (K := K) M.hg hQ ⟨1, by decide⟩ _).1⟩
      · rw [show s = (H₀ + 1) + (s - (H₀ + 1)) by omega, st_trans_runSteps_add, h1_fin]
        dsimp only; rw [hp2_done (s - (H₀ + 1)) (by omega)]
        exact ⟨le_trans (by dsimp only; omega) (le_max_left _ _),
          (compileMT_mode_unpack (K := K) M.hg hQ ⟨2, by decide⟩ _).1⟩
    refine ⟨δ, by omega, by dsimp only [δ]; omega, ?_, ?_, ?_⟩
    · intro s hs; rw [← hcol0]; by_cases hlt : s < δ
      · exact (h_st_step s hlt).1
      · have heq : s = δ := by omega
        subst heq; rw [hfin_tr]; exact Nat.zero_le _
    · intro s hs; rw [← hcol0]; exact (h_st_step s hs).2
    · dsimp only [F, cfg', ob, tape0] at hfin_tr
      rw [show (match (M.stepCfg x cfg).2 with | none => [] | some b => [b]) = optBoolList (M.stepCfg x cfg).2 by
        cases (M.stepCfg x cfg).2 <;> rfl]
      rw [← hcol0]; exact hfin_tr

private theorem compileMT_prep {K g : Nat} (M : MultiTapeMachine K g) (x : List Bool) :
    (compileMultiTapeToClockedTransducer M).stepCfg x (compileMultiTapeToClockedTransducer M).initCfg =
      (⟨mtReadySt M 0, 0, 0, mtEncTape M M.initCfg⟩, none) := by
  have hQ : 0 < M.numStates := by have := M.hQ; omega
  have hp := mtPayNum_pos K M.hg hQ
  have h0_lt : (compileMultiTapeToClockedTransducer M).initCfg.state.val < 5 * mtPayNum K g M.numStates :=
    Nat.mul_pos (by decide) hp
  have hst0 : (compileMultiTapeToClockedTransducer M).initCfg.state = compileMTState M.hg hQ ⟨0, by decide⟩ ⟨0, hp⟩ :=
    Fin.ext (by dsimp [compileMultiTapeToClockedTransducer, ClockedSpaceTimeTransducer.initCfg, compileMTState]; simp)
  have hmv0 : applyMove x.length 0 .stay = 0 := by cases x <;> rfl
  have hz : (⟨0 % M.numStates, Nat.mod_lt 0 hQ⟩ : Fin M.numStates) = ⟨0, hQ⟩ := Fin.ext (Nat.zero_mod _)
  have hst_ready : compileMTState M.hg hQ ⟨1, by decide⟩ (encPay M.hg ⟨0, hQ⟩ .stay none
      (fun _ => ⟨0, Nat.mul_pos (by decide) M.hg⟩) (fun _ => ⟨0, by decide⟩)) = mtReadySt M 0 := by
    dsimp only [mtReadySt]; exact congrArg (fun q => compileMTState M.hg hQ ⟨1, by decide⟩
      (encPay M.hg q .stay none (fun _ => ⟨0, Nat.mul_pos (by decide) M.hg⟩) (fun _ => ⟨0, by decide⟩))) hz.symm
  have hdelta0 : compiledMTDelta M (compileMultiTapeToClockedTransducer M).initCfg.state
      (readInput x 0) ((compileMultiTapeToClockedTransducer M).initCfg.workTape 0) =
      (mtReadySt M 0, .stay, mtEncTape M M.initCfg 0, .stay, none) := by
    rw [hst0]; dsimp only [compileMultiTapeToClockedTransducer, ClockedSpaceTimeTransducer.initCfg]
    rw [compiledMTDelta_mode0]
    exact congrArg (fun st => (st, HeadMove.stay, mtEncTape M M.initCfg 0, HeadMove.stay, none)) hst_ready
  have hwt0 : ∀ m, m ≠ 0 → (compileMultiTapeToClockedTransducer M).initCfg.workTape m = mtEncTape M M.initCfg m :=
    fun m hm => Fin.ext (by
      dsimp only [compileMultiTapeToClockedTransducer, ClockedSpaceTimeTransducer.initCfg,
        mtEncTape, MultiTapeMachine.initCfg]
      simp only [hm, decide_false]; exact (mkMTCell_blank_zero K M.hg).symm)
  have hfin := compileMT_tr_step_eq (st := (compileMultiTapeToClockedTransducer M).initCfg.state)
    (st' := mtReadySt M 0) (inH := 0) (inMv := .stay) (wH := 0) (wH' := 0)
    (wt := (compileMultiTapeToClockedTransducer M).initCfg.workTape)
    (wt' := mtEncTape M M.initCfg) (wMv := .stay) (em := none)
    M x h0_lt hdelta0 hwt0 rfl
  rwa [hmv0] at hfin

private theorem st_trans_runSteps_one_add (F : ClockedSpaceTimeTransducer) (x : List Bool)
    (t : Nat) {cfg cfg1 : STCfg F.numStates F.numWorkSym} (h1 : F.stepCfg x cfg = (cfg1, none)) :
    F.runSteps x (1 + t) cfg = F.runSteps x t cfg1 := by
  rw [st_trans_runSteps_add]
  have hr1 : F.runSteps x 1 cfg = (cfg1, []) := by
    dsimp only [ClockedSpaceTimeTransducer.runSteps]; rw [h1]
  change let r₁ := F.runSteps x 1 cfg; _
  rw [hr1]; simp

private theorem compileMultiTape_simulates {K g : Nat} (M : MultiTapeMachine K g) (x : List Bool) :
    ∀ (t : Nat) (cfg : MultiTapeConfig K g) (S : Nat),
      cfg.state < M.numStates →
      (∀ s ≤ t, ∀ i : Fin K, (M.runSteps x s cfg).1.workHeads i ≤ S) →
      let F := compileMultiTapeToClockedTransducer M
      ∃ T_step : Nat, T_step ≤ t * (4 * S + 4) ∧
        (∀ s ≤ T_step, (F.runSteps x s ⟨mtReadySt M cfg.state, cfg.inHead, 0, mtEncTape M cfg⟩).1.workHead ≤ S) ∧
        (∀ s < T_step, (F.runSteps x s ⟨mtReadySt M cfg.state, cfg.inHead, 0, mtEncTape M cfg⟩).1.state.val <
          5 * mtPayNum K g M.numStates) ∧
        (F.runSteps x T_step ⟨mtReadySt M cfg.state, cfg.inHead, 0, mtEncTape M cfg⟩ =
          (⟨mtReadySt M (M.runSteps x t cfg).1.state, (M.runSteps x t cfg).1.inHead, 0,
            mtEncTape M (M.runSteps x t cfg).1⟩, (M.runSteps x t cfg).2)) := by
  intro t; induction t with
  | zero =>
      intro cfg S _ _; exact ⟨0, Nat.zero_le _, fun s hs => by rw [Nat.le_zero.mp hs]; exact Nat.zero_le _,
        fun _ hs => absurd hs (Nat.not_lt_zero _), rfl⟩
  | succ t ih =>
      intro cfg S hq hS; by_cases hH : cfg.state = 1 ∨ cfg.state = 2
      · have hrun := mt_runSteps_halted hH (t + 1) (M := M) (x := x)
        exact ⟨0, Nat.zero_le _, fun s hs => by rw [Nat.le_zero.mp hs]; exact Nat.zero_le _,
          fun _ hs => absurd hs (Nat.not_lt_zero _), by rw [hrun]; rfl⟩
      · obtain ⟨δ, _, hδ_le, hsp1, hnh1, heq1⟩ := compileMT_macro_step M x cfg hq hH
        let cfg1 := (M.stepCfg x cfg).1; let ob1 := (M.stepCfg x cfg).2
        have hS0 : Finset.univ.sup cfg.workHeads ≤ S := Finset.sup_le fun i _ => hS 0 (Nat.zero_le _) i
        have hS1 : Finset.univ.sup cfg1.workHeads ≤ S := Finset.sup_le fun i _ => by
          have := hS 1 (by omega) i; dsimp only [MultiTapeMachine.runSteps] at this
          rcases hst : M.stepCfg x cfg with ⟨c1, o1⟩; dsimp only [cfg1]; rw [hst] at this ⊢; cases o1 <;> exact this
        have hq1 : cfg1.state < M.numStates := by
          dsimp only [cfg1, MultiTapeMachine.stepCfg]; simp only [hq, hH, not_false_eq_true, and_self, ↓reduceDIte]
          exact (M.delta ⟨cfg.state, hq⟩ _ _).1.isLt
        have hS_rem : ∀ s ≤ t, ∀ i : Fin K, (M.runSteps x s cfg1).1.workHeads i ≤ S := fun s hs i => by
          have := hS (s + 1) (by omega) i; dsimp only [MultiTapeMachine.runSteps] at this
          rcases hst : M.stepCfg x cfg with ⟨c1, o1⟩; dsimp only [cfg1]; rw [hst] at this ⊢; cases o1 <;> exact this
        obtain ⟨T2, hT2_le, hsp2, hnh2, heq2⟩ := ih cfg1 S hq1 hS_rem
        have hrun_split : M.runSteps x (t + 1) cfg =
            ((M.runSteps x t cfg1).1, (match ob1 with | none => [] | some b => [b]) ++ (M.runSteps x t cfg1).2) := by
          dsimp only [MultiTapeMachine.runSteps, cfg1, ob1]; rcases M.stepCfg x cfg with ⟨c1, o1⟩; cases o1 <;> simp
        have hbd : δ + T2 ≤ (t + 1) * (4 * S + 4) := by
          have h1 : (t + 1) * (4 * S + 4) = t * (4 * S + 4) + (4 * S + 4) := Nat.succ_mul t (4 * S + 4)
          have h2 : max (Finset.univ.sup cfg.workHeads) (Finset.univ.sup cfg1.workHeads) ≤ S := max_le hS0 hS1
          dsimp only [cfg1] at h2; omega
        refine ⟨δ + T2, hbd, ?_, ?_, ?_⟩
        · intro s hs; by_cases hs1 : s ≤ δ
          · exact le_trans (hsp1 s hs1) (max_le hS0 hS1)
          · rw [show s = δ + (s - δ) by omega, st_trans_runSteps_add]; dsimp only
            rw [show (compileMultiTapeToClockedTransducer M).runSteps x δ _ = _ from heq1]
            exact hsp2 (s - δ) (by omega)
        · intro s hs; by_cases hs1 : s < δ
          · exact hnh1 s hs1
          · rw [show s = δ + (s - δ) by omega, st_trans_runSteps_add]; dsimp only
            rw [show (compileMultiTapeToClockedTransducer M).runSteps x δ _ = _ from heq1]
            exact hnh2 (s - δ) (by omega)
        · rw [st_trans_runSteps_add]; dsimp only
          rw [show (compileMultiTapeToClockedTransducer M).runSteps x δ _ = _ from heq1]
          dsimp only; rw [heq2, hrun_split]

/-- Every `MultiTapeMachine` deciding `L` in time `T` and space `S` compiles to a
`ClockedSpaceTimeTM` deciding `L` in `1`-to-`1` space `S` and time `1 + T(n) * (4 * S(n) + 4)`. -/
theorem compileMultiTape_decides {K g : Nat} {M : MultiTapeMachine K g}
    {T S : Nat → Nat} {L : List Bool → Bool} (hM : M.Decides T S L) :
    ClockedDTIME_SPACE (fun n => 1 + T n * (4 * S n + 4)) S L := by
  refine ⟨compileMultiTapeToClockedTM M, fun x => ?_⟩
  rcases hM x with ⟨hsp, hhalt, hacc⟩
  obtain ⟨T_step, hT_le, hsp1, hnh1, heq1⟩ :=
    compileMultiTape_simulates M x (T x.length) M.initCfg (S x.length)
      (by have := M.hQ; dsimp only [MultiTapeMachine.initCfg]; omega) hsp
  have hprep := compileMT_prep M x
  have hnh_full : ∀ s < 1 + T_step, ((compileMultiTapeToClockedTransducer M).runSteps x s
      (compileMultiTapeToClockedTransducer M).initCfg).1.state.val < 5 * mtPayNum K g M.numStates := fun s hs => by
    cases s with
    | zero => exact Nat.mul_pos (by decide) (mtPayNum_pos K M.hg (by have := M.hQ; omega))
    | succ s => dsimp only [ClockedSpaceTimeTransducer.runSteps]; rw [hprep]; exact hnh1 s (by omega)
  have hfull_tr : (compileMultiTapeToClockedTransducer M).runSteps x (1 + T_step)
      (compileMultiTapeToClockedTransducer M).initCfg =
      (⟨mtReadySt M (M.runSteps x (T x.length) M.initCfg).1.state,
        (M.runSteps x (T x.length) M.initCfg).1.inHead, 0,
        mtEncTape M (M.runSteps x (T x.length) M.initCfg).1⟩, (M.runSteps x (T x.length) M.initCfg).2) := by
    rw [st_trans_runSteps_one_add _ x T_step hprep]; exact heq1
  have hfull_tm : (compileMultiTapeToClockedTM M).runSteps x (1 + T_step)
      (compileMultiTapeToClockedTM M).initCfg = (⟨mtReadySt M (M.runSteps x (T x.length) M.initCfg).1.state,
        (M.runSteps x (T x.length) M.initCfg).1.inHead, 0,
        mtEncTape M (M.runSteps x (T x.length) M.initCfg).1⟩) := by
    change (compileMultiTapeToClockedTM M).runSteps x (1 + T_step) (compileMultiTapeToClockedTransducer M).initCfg = _
    rw [tm_runSteps_eq_trans M x (1 + T_step) _ hnh_full]; exact congrArg Prod.fst hfull_tr
  have hfin_st : (compileMultiTapeToClockedTM M).haltedState
      (mtReadySt M (M.runSteps x (T x.length) M.initCfg).1.state) = true := by
    dsimp only [mtReadySt, ClockedSpaceTimeTM.haltedState, compileMultiTapeToClockedTM]
    rcases hhalt with h1 | h1 <;> simp [h1]
  have hfin_acc : ((mtReadySt M (M.runSteps x (T x.length) M.initCfg).1.state) ==
      (compileMultiTapeToClockedTM M).accState) = L x := by
    rw [← hacc]; dsimp only [mtReadySt, compileMultiTapeToClockedTM]
    rcases hhalt with h1 | h1 <;> simp [h1, Fin.ext_iff]
  have hmono := st_halted_mono (by omega : 1 + T_step ≤ 1 + T x.length * (4 * S x.length + 4))
    (by rw [hfull_tm]; exact hfin_st)
  refine ⟨fun s hs => ?_, by rw [hmono, hfull_tm]; exact hfin_st, by rw [hmono, hfull_tm]; exact hfin_acc⟩
  by_cases hs0 : s = 0
  · subst hs0; exact Nat.zero_le _
  · by_cases hs1 : s < 1 + T_step
    · change ((compileMultiTapeToClockedTM M).runSteps x s
        (compileMultiTapeToClockedTransducer M).initCfg).workHead ≤ S x.length
      rw [tm_runSteps_eq_trans M x s _ fun u hu => hnh_full u (by omega)]
      cases s with | zero => omega | succ s =>
        dsimp only [ClockedSpaceTimeTransducer.runSteps]; rw [hprep]; exact hsp1 s (by omega)
    · rw [st_halted_mono (by omega : 1 + T_step ≤ s) (by rw [hfull_tm]; exact hfin_st), hfull_tm]
      exact Nat.zero_le _

/-- Every `MultiTapeMachine` computing `f` in space `S` compiles to a
`ClockedSpaceTimeTransducer` computing `f` in `1`-to-`1` space `S`. -/
theorem compileMultiTape_computes {K g : Nat} {M : MultiTapeMachine K g}
    {S : Nat → Nat} {f : List Bool → List Bool} (hM : M.Computes S f) :
    (compileMultiTapeToClockedTransducer M).Computes S f := by
  intro x; rcases hM x with ⟨t, hsp, hh1, hout⟩
  obtain ⟨T_step, _, hsp1, _, heq1⟩ :=
    compileMultiTape_simulates M x t M.initCfg (S x.length)
      (by have := M.hQ; dsimp only [MultiTapeMachine.initCfg]; omega) hsp
  have hprep := compileMT_prep M x
  have hres : (compileMultiTapeToClockedTransducer M).runSteps x (1 + T_step)
      (compileMultiTapeToClockedTransducer M).initCfg =
      (⟨mtReadySt M (M.runSteps x t M.initCfg).1.state, (M.runSteps x t M.initCfg).1.inHead, 0,
        mtEncTape M (M.runSteps x t M.initCfg).1⟩, (M.runSteps x t M.initCfg).2) := by
    rw [st_trans_runSteps_one_add _ x T_step hprep]; exact heq1
  refine ⟨1 + T_step, fun s hs => ?_,
    by rw [hres]; dsimp only [mtReadySt, compileMultiTapeToClockedTransducer]; simp [hh1],
    by rw [hres]; exact hout⟩
  cases s with | zero => exact Nat.zero_le _ | succ s =>
    dsimp only [ClockedSpaceTimeTransducer.runSteps]; rw [hprep]; exact hsp1 s (by omega)

/-- Staying on the input tape leaves any head position unchanged. -/
theorem applyMove_stay_eq (x : List Bool) (pos : Nat) : applyMove x.length pos .stay = pos := by
  cases x <;> rfl

/-- Single-step execution lemma for `MultiTapeMachine` tracking head bounds across `[0, 1]`. -/
theorem mt_step_one {K g : Nat} (M : MultiTapeMachine K g) (x : List Bool)
    {c c' : MultiTapeConfig K g} {ob : Option Bool} (h : M.stepCfg x c = (c', ob)) :
    (M.runSteps x 1 c).1 = c' ∧
    (∀ s ≤ 1, ∀ i, (M.runSteps x s c).1.workHeads i ≤ max (c.workHeads i) (c'.workHeads i)) := by
  refine ⟨by dsimp only [MultiTapeMachine.runSteps]; rw [h]; cases ob <;> rfl, fun s hs i => ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
  · exact le_max_left _ _
  · dsimp only [MultiTapeMachine.runSteps]; rw [h]; cases ob <;> exact le_max_right _ _

/-- Computes `M.stepCfg x c` cleanly from `M.delta` on non-halted valid states. -/
theorem mt_step_of {K g : Nat} (M : MultiTapeMachine K g) (x : List Bool)
    (c : MultiTapeConfig K g) (q' : Fin M.numStates) (inMv : HeadMove)
    (wOps : Fin K → Fin g × HeadMove) (em : Option Bool)
    (hq : c.state < M.numStates) (hnh : ¬ (c.state = 1 ∨ c.state = 2))
    (hd : M.delta ⟨c.state, hq⟩ (readInput x c.inHead) (fun i => c.workTapes i (c.workHeads i)) =
      (q', inMv, wOps, em)) :
    M.stepCfg x c =
      ({ state := q'.val, inHead := applyMove x.length c.inHead inMv,
         workHeads := fun i => applyWorkMove (c.workHeads i) (wOps i).2,
         workTapes := fun i j => if j = c.workHeads i then (wOps i).1 else c.workTapes i j }, em) := by
  dsimp only [MultiTapeMachine.stepCfg]
  simp only [hq, hnh, not_false_eq_true, and_self, ↓reduceDIte, hd]

/-- Combines `mt_step_of`, `mt_step_one`, and head bounds into one single-step assertion. -/
theorem mt_step_run {K g : Nat} (M : MultiTapeMachine K g) (x : List Bool)
    (c c' : MultiTapeConfig K g) (maxH : Nat) (q' : Fin M.numStates) (inMv : HeadMove)
    (wOps : Fin K → Fin g × HeadMove) (em : Option Bool)
    (hq : c.state < M.numStates) (hnh : ¬ (c.state = 1 ∨ c.state = 2))
    (hd : M.delta ⟨c.state, hq⟩ (readInput x c.inHead) (fun i => c.workTapes i (c.workHeads i)) =
      (q', inMv, wOps, em))
    (hm : ∀ i, c.workHeads i ≤ maxH) (hm' : ∀ i, c'.workHeads i ≤ maxH)
    (hc' : MultiTapeConfig.mk q'.val (applyMove x.length c.inHead inMv)
      (fun i => applyWorkMove (c.workHeads i) (wOps i).2)
      (fun i j => if j = c.workHeads i then (wOps i).1 else c.workTapes i j) = c') :
    (∀ s ≤ 1, ∀ i, (M.runSteps x s c).1.workHeads i ≤ maxH) ∧ (M.runSteps x 1 c).1 = c' := by
  have h1 := mt_step_one M x (mt_step_of M x c q' inMv wOps em hq hnh hd)
  rw [hc'] at h1
  exact ⟨fun s hs i => le_trans (h1.2 s hs i) (max_le (hm i) (hm' i)), h1.1⟩

/-- Bounded-iteration loop induction for `MultiTapeMachine` with early exit support. -/
theorem mt_while_run {K g : Nat} (M : MultiTapeMachine K g) (x : List Bool) (maxH stepBd : Nat)
    (inv : Nat → MultiTapeConfig K g → Prop) (done : MultiTapeConfig K g → Prop)
    (hbd : ∀ k c, inv k c → ∀ i, c.workHeads i ≤ maxH)
    (h0 : ∀ c, inv 0 c → done c)
    (hs : ∀ k c, inv (k + 1) c → done c ∨
      ∃ c' t, t ≤ stepBd ∧ (∀ s ≤ t, ∀ i, (M.runSteps x s c).1.workHeads i ≤ maxH) ∧
        (M.runSteps x t c).1 = c' ∧ (inv k c' ∨ done c')) :
    ∀ k c, inv k c → ∃ c' t, t ≤ k * stepBd ∧
      (∀ s ≤ t, ∀ i, (M.runSteps x s c).1.workHeads i ≤ maxH) ∧
      (M.runSteps x t c).1 = c' ∧ done c' := by
  intro k; induction k with
  | zero =>
      intro c hc; refine ⟨c, 0, Nat.zero_le _, fun s hs' i => ?_, rfl, h0 c hc⟩
      rw [Nat.le_zero.mp hs']; exact hbd 0 c hc i
  | succ k ih =>
      intro c hc; rcases hs k c hc with hd | ⟨c₁, t₁, ht₁, hsp₁, heq₁, hnext⟩
      · refine ⟨c, 0, Nat.zero_le _, fun s hs' i => ?_, rfl, hd⟩
        rw [Nat.le_zero.mp hs']; exact hbd (k + 1) c hc i
      · rcases hnext with hinv' | hd₁
        · obtain ⟨c₂, t₂, ht₂, hsp₂, heq₂, hd₂⟩ := ih c₁ hinv'
          refine ⟨c₂, t₁ + t₂, by rw [Nat.succ_mul]; omega, fun s hs' i => ?_, ?_, hd₂⟩
          · by_cases hs1 : s ≤ t₁
            · exact hsp₁ s hs1 i
            · rw [show s = t₁ + (s - t₁) by omega, mt_runSteps_add]; dsimp only
              rw [heq₁]; exact hsp₂ (s - t₁) (by omega) i
          · rw [mt_runSteps_add]; dsimp only; rw [heq₁]; exact heq₂
        · exact ⟨c₁, t₁, by rw [Nat.succ_mul]; omega, hsp₁, heq₁, hd₁⟩

/-- Sequential composition of space-bounded `MultiTapeMachine` runs. -/
theorem mt_runSteps_seq {K g : Nat} {M : MultiTapeMachine K g} {x : List Bool}
    {c₀ c₁ c₂ : MultiTapeConfig K g} {t₁ t₂ maxH : Nat}
    (h1 : (∀ s ≤ t₁, ∀ i, (M.runSteps x s c₀).1.workHeads i ≤ maxH) ∧ (M.runSteps x t₁ c₀).1 = c₁)
    (h2 : (∀ s ≤ t₂, ∀ i, (M.runSteps x s c₁).1.workHeads i ≤ maxH) ∧ (M.runSteps x t₂ c₁).1 = c₂) :
    (∀ s ≤ t₁ + t₂, ∀ i, (M.runSteps x s c₀).1.workHeads i ≤ maxH) ∧
      (M.runSteps x (t₁ + t₂) c₀).1 = c₂ := by
  refine ⟨fun s hs i => ?_, by rw [mt_runSteps_add]; dsimp only; rw [h1.2]; exact h2.2⟩
  by_cases hs1 : s ≤ t₁
  · exact h1.1 s hs1 i
  · rw [show s = t₁ + (s - t₁) by omega, mt_runSteps_add]; dsimp only
    rw [h1.2]; exact h2.1 (s - t₁) (by omega) i

/-- Extends a halting `MultiTapeMachine` run at `t ≤ T` to exact clock time `T`. -/
theorem mt_finish_at_bound {K g : Nat} (M : MultiTapeMachine K g) (x : List Bool)
    (T S : Nat) {t : Nat} (ht : t ≤ T)
    (hsp : ∀ s ≤ t, ∀ i, (M.runSteps x s M.initCfg).1.workHeads i ≤ S)
    (hh : (M.runSteps x t M.initCfg).1.state = 1 ∨ (M.runSteps x t M.initCfg).1.state = 2) :
    (∀ s ≤ T, ∀ i, (M.runSteps x s M.initCfg).1.workHeads i ≤ S) ∧
    ((M.runSteps x T M.initCfg).1.state = 1 ∨ (M.runSteps x T M.initCfg).1.state = 2) ∧
    ((M.runSteps x T M.initCfg).1 = (M.runSteps x t M.initCfg).1) := by
  have hfin : (M.runSteps x T M.initCfg).1 = (M.runSteps x t M.initCfg).1 := by
    rw [show T = t + (T - t) by omega, mt_runSteps_add]
    dsimp only; rw [mt_runSteps_halted hh (T - t)]
  refine ⟨fun s hs i => ?_, hfin ▸ hh, hfin⟩
  by_cases hst : s ≤ t
  · exact hsp s hst i
  · rw [show s = t + (s - t) by omega, mt_runSteps_add]
    dsimp only; rw [mt_runSteps_halted hh (s - t)]
    exact hsp t le_rfl i


end MultiTapeCompiler

end ClockedSpaceTimeModel

end PNP.ClockedCook74SpaceTimeTMRepairCore
