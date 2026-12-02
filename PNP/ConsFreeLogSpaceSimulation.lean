/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ConsFreeProgramsCore
import PNP.ConsFreePointerMachine

/-!
# Logarithmic-Space Completeness for Tail-Recursive `CONS`-Free Programs

This module completes the bidirectional characterization of deterministic logarithmic space by
tail-recursive `CONS`-free programs (`InConsFreeTailRec L ↔ InBM_L L`) from Neil D. Jones
(*Journal of Functional Programming* 11(1):55–94, January 2001,
`doi:10.1017/S0956796800003889`).

## Main Results

1. **Suffix-Pointer Register Machine (`SPProg`, `spProg_computes_implies_tailCF`):**
   - Compiles multi-register, multi-flag state machines manipulating suffix pointers (`w`, `w.tl`,
     `[]`, `.hd`, `.isEmpty`) directly into tail-recursive `TailCFProg` programs, handling inputs
     of length `< 4` via `smallWordEval`.
2. **Logarithmic-Space Simulation (`inBM_L_implies_tailCF`, `tailCF_iff_inBM_L`):**
   - Simulates any `LogSpaceProg` running in space `S(n) ≤ c * (log2 (n + 1) + 1) + d + 1` on
     inputs of length `n ≥ 4` using fixed tuples of suffix pointers representing base-`n` digits
     of base-4 work-tape encodings (`4 ^ S(n) ≤ n ^ (4 * c + d + 1)`), proving
     `InBM_L L → InConsFreeTailRec L` and `tailCF_iff_inBM_L`.
-/

set_option autoImplicit false

namespace PNP.ConsFreePrograms

open PNP.ClockedAlternationCore hiding Word
open PNP.LeivantMarionTieredPSpace hiding Word

/-! ## Section 5: Completeness (`InBM_L → InConsFreeTailRec`) and Equivalence -/

private theorem base4_space_bound_le_pow {n c d : Nat} (hn : 4 ≤ n) :
    4 ^ (c * (Nat.log2 (n + 1) + 1) + (d + 1)) ≤ n ^ (4 * c + d + 1) := by
  have hlog : 2 ^ Nat.log2 (n + 1) ≤ n + 1 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 (by omega)
  have h2 : 2 ^ (Nat.log2 (n + 1) + 1) ≤ n ^ 2 := by
    rw [Nat.pow_succ]
    have h4n : 2 * (n + 1) ≤ n * n := by nlinarith
    calc 2 ^ Nat.log2 (n + 1) * 2 = 2 * 2 ^ Nat.log2 (n + 1) := Nat.mul_comm _ _
      _ ≤ 2 * (n + 1) := Nat.mul_le_mul_left 2 hlog
      _ ≤ n * n := h4n
      _ = n ^ 2 := (Nat.pow_two n).symm
  have h4 : 4 ^ (Nat.log2 (n + 1) + 1) ≤ n ^ 4 := by
    have h4eq : (4 : Nat) = 2 ^ 2 := rfl
    calc 4 ^ (Nat.log2 (n + 1) + 1)
        = (2 ^ (Nat.log2 (n + 1) + 1)) ^ 2 := by
            rw [h4eq, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 2 _]
      _ ≤ (n ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = n ^ 4 := by rw [← Nat.pow_mul]
  calc 4 ^ (c * (Nat.log2 (n + 1) + 1) + (d + 1))
      = 4 ^ (c * (Nat.log2 (n + 1) + 1)) * 4 ^ (d + 1) := Nat.pow_add _ _ _
    _ = (4 ^ (Nat.log2 (n + 1) + 1)) ^ c * 4 ^ (d + 1) := by rw [Nat.mul_comm c _, Nat.pow_mul]
    _ ≤ (n ^ 4) ^ c * n ^ (d + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h4 c) (Nat.pow_le_pow_left hn (d + 1))
    _ = n ^ (4 * c + d + 1) := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.add_assoc]

private def cfSymCode : BinaryMachine.Symbol → Nat
  | none => 0
  | some false => 1
  | some true => 2

private theorem cfSymCode_lt (s : BinaryMachine.Symbol) : cfSymCode s < 3 := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

private theorem encodeSymsBase4_cons (s : BinaryMachine.Symbol) (tl : List BinaryMachine.Symbol) :
    encodeSymsBase4 (s :: tl) = (cfSymCode s + 1) + 4 * encodeSymsBase4 tl := by
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

private theorem encodeSymsBase4_lt (xs : List BinaryMachine.Symbol) :
    encodeSymsBase4 xs < 4 ^ xs.length := by
  induction xs with
  | nil => simp [encodeSymsBase4]
  | cons s tl ih =>
      rw [encodeSymsBase4_cons]
      simp only [List.length_cons, Nat.pow_succ]
      have hs := cfSymCode_lt s
      omega

private theorem encodeSymsBase4_injective :
    ∀ {xs ys : List BinaryMachine.Symbol}, encodeSymsBase4 xs = encodeSymsBase4 ys → xs = ys
  | [], [], _ => rfl
  | [], s :: tl, h => by
      rw [encodeSymsBase4_cons] at h
      simp only [encodeSymsBase4] at h
      omega
  | s :: tl, [], h => by
      rw [encodeSymsBase4_cons] at h
      simp only [encodeSymsBase4] at h
      omega
  | s₁ :: t₁, s₂ :: t₂, h => by
      rw [encodeSymsBase4_cons, encodeSymsBase4_cons] at h
      have hs1 := cfSymCode_lt s₁
      have hs2 := cfSymCode_lt s₂
      have hmod : cfSymCode s₁ = cfSymCode s₂ := by omega
      have hs : s₁ = s₂ := by
        rcases s₁ with _ | (_ | _) <;> rcases s₂ with _ | (_ | _) <;>
          simp_all [cfSymCode]
      subst hs
      congr 1
      exact encodeSymsBase4_injective (by omega)

/-! #### Base-`n` `D`-Digit Encoding and Arithmetic -/

private def evalBaseN (n : Nat) : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, d => d ⟨0, Nat.zero_lt_succ k⟩ + n * evalBaseN n k (fun i => d i.succ)

private theorem evalBaseN_lt (n : Nat) :
    ∀ (k : Nat) (d : Fin k → Nat), (∀ i, d i < n) → evalBaseN n k d < n ^ k
  | 0, _, _ => by simp [evalBaseN]
  | k + 1, d, hd => by
      have ih := evalBaseN_lt n k (fun i => d i.succ) (fun i => hd i.succ)
      have h0 := hd ⟨0, Nat.zero_lt_succ k⟩
      simp only [evalBaseN, Nat.pow_succ]
      nlinarith

private def encodeBaseN (n : Nat) : (k : Nat) → Nat → (Fin k → Nat)
  | 0, _ => Fin.elim0
  | k + 1, N => fun i =>
      Fin.cases (N % n) (fun j => encodeBaseN n k (N / n) j) i

private theorem encodeBaseN_lt {n : Nat} (hn : 0 < n) :
    ∀ (k N : Nat) (i : Fin k), encodeBaseN n k N i < n
  | 0, _, i => Fin.elim0 i
  | _ + 1, N, ⟨0, _⟩ => Nat.mod_lt N hn
  | k + 1, N, ⟨j + 1, hj⟩ => encodeBaseN_lt hn k (N / n) ⟨j, Nat.succ_lt_succ_iff.mp hj⟩

private theorem evalBaseN_encodeBaseN (n : Nat) :
    ∀ (k N : Nat), N < n ^ k → evalBaseN n k (encodeBaseN n k N) = N
  | 0, N, hN => by simp at hN; simp [evalBaseN, hN]
  | k + 1, N, hN => by
      have hdiv : N / n < n ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm] at hN
        exact Nat.div_lt_of_lt_mul hN
      have ih := evalBaseN_encodeBaseN n k (N / n) hdiv
      dsimp only [evalBaseN, encodeBaseN]
      change N % n + n * evalBaseN n k (encodeBaseN n k (N / n)) = N
      rw [ih, Nat.mod_add_div]

private def evalBaseNPrefix (n D : Nat) (d : Fin D → Nat) : (m : Nat) → m ≤ D → Nat
  | 0, _ => 0
  | m + 1, hm => evalBaseNPrefix n D d m (Nat.le_of_succ_le hm) + d ⟨m, hm⟩ * n ^ m

private theorem evalBaseNPrefix_eq_evalBaseN (n : Nat) :
    ∀ (D : Nat) (d : Fin D → Nat), evalBaseNPrefix n D d D le_rfl = evalBaseN n D d
  | 0, _ => rfl
  | D + 1, d => by
      have hshift : ∀ (m : Nat) (hm : m ≤ D),
          evalBaseNPrefix n (D + 1) d (m + 1) (Nat.le_trans (Nat.succ_le_succ hm) le_rfl) =
            d ⟨0, Nat.zero_lt_succ D⟩ + n * evalBaseNPrefix n D (fun i => d i.succ) m hm := by
        intro m hm
        induction m with
        | zero => simp [evalBaseNPrefix]
        | succ m' ih =>
            have h1 := ih (Nat.le_of_succ_le hm)
            simp only [evalBaseNPrefix] at h1 ⊢
            have hfin : (⟨m' + 1, Nat.le_trans (Nat.succ_le_succ hm) le_rfl⟩ : Fin (D + 1)) =
                (⟨m', hm⟩ : Fin D).succ := rfl
            rw [h1, hfin, Nat.pow_succ]
            ring
      rw [hshift D le_rfl, evalBaseNPrefix_eq_evalBaseN n D (fun i => d i.succ)]
      rfl

private theorem evalBaseNPrefix_congr {n D : Nat} {d₁ d₂ : Fin D → Nat} :
    ∀ (m : Nat) (hm : m ≤ D), (∀ j : Fin D, j.1 < m → d₁ j = d₂ j) →
      evalBaseNPrefix n D d₁ m hm = evalBaseNPrefix n D d₂ m hm
  | 0, _, _ => rfl
  | m + 1, hm, h => by
      simp only [evalBaseNPrefix]
      rw [evalBaseNPrefix_congr m (Nat.le_of_succ_le hm) (fun j hj => h j (Nat.lt_succ_of_lt hj)),
        h ⟨m, hm⟩ (Nat.lt_succ_self m)]

private def evalBaseNSuffix (n D : Nat) (d : Fin D → Nat) (k : Nat) : Nat :=
  if hk : k < D then d ⟨k, hk⟩ + n * evalBaseNSuffix n D d (k + 1) else 0
termination_by D - k

private theorem evalBaseNSuffix_step (n D : Nat) (d : Fin D → Nat) {k : Nat} (hk : k < D) :
    evalBaseNSuffix n D d k = d ⟨k, hk⟩ + n * evalBaseNSuffix n D d (k + 1) := by
  conv_lhs => unfold evalBaseNSuffix
  simp only [hk, ↓reduceDIte]

private theorem evalBaseNSuffix_ge (n D : Nat) (d : Fin D → Nat) {k : Nat} (hk : D ≤ k) :
    evalBaseNSuffix n D d k = 0 := by
  have hnot : ¬ k < D := by omega
  conv_lhs => unfold evalBaseNSuffix
  simp only [hnot, ↓reduceDIte]

private theorem evalBaseNSuffix_zero (n D : Nat) (d : Fin D → Nat) :
    evalBaseNSuffix n D d 0 = evalBaseN n D d := by
  have hgen : ∀ (r k : Nat), k ≤ D → D - k = r →
      evalBaseNSuffix n D d k =
        evalBaseN n (D - k) (fun i => d ⟨k + i.1, by have := i.isLt; omega⟩) := by
    intro r
    induction r with
    | zero =>
        intro k hk hr
        rw [evalBaseNSuffix_ge n D d (by omega)]
        have hcast0 : ∀ {a : Nat} (_ : a = 0) (f : Fin a → Nat), 0 = evalBaseN n a f := by
          intro a ha _; subst ha; rfl
        exact hcast0 hr _
    | succ r' ih =>
        intro k hk hr
        have hklt : k < D := by omega
        rw [evalBaseNSuffix_step n D d hklt, ih (k + 1) (by omega) (by omega)]
        have hdk : D - k = (D - (k + 1)) + 1 := by omega
        have hcast : ∀ {a b : Nat} (hab : a = b) (f : Fin a → Nat),
            evalBaseN n a f = evalBaseN n b (fun i => f ⟨i.1, hab ▸ i.isLt⟩) := by
          intro a b hab f; subst hab; rfl
        rw [hcast hdk]
        dsimp only [evalBaseN]
        have h0 : (⟨k + 0,
            by have := (⟨0, Nat.zero_lt_succ (D - (k + 1))⟩ : Fin (D - (k + 1) + 1)).isLt
               omega⟩ : Fin D) = ⟨k, hklt⟩ :=
          Fin.ext (Nat.add_zero k)
        rw [h0]
        have hsub : (fun i : Fin (D - (k + 1)) =>
              d ⟨k + 1 + i.1, by have := i.isLt; omega⟩) =
            (fun i : Fin (D - (k + 1)) =>
              d ⟨k + i.succ.1, by have := i.succ.isLt; omega⟩) := by
          funext i
          have hi := i.isLt
          exact congrArg d (Fin.ext (by dsimp; omega))
        rw [hsub]
  have hz := hgen D 0 (Nat.zero_le D) (Nat.sub_zero D)
  rw [hz]
  have hcast : ∀ {a b : Nat} (hab : a = b) (f : Fin a → Nat),
      evalBaseN n a f = evalBaseN n b (fun i => f ⟨i.1, hab ▸ i.isLt⟩) := by
    intro a b hab f; subst hab; rfl
  rw [hcast (Nat.sub_zero D)]
  congr 1
  funext i
  exact congrArg d (Fin.ext (Nat.zero_add i.1))

private theorem evalBaseNSuffix_congr {n D : Nat} {d₁ d₂ : Fin D → Nat} (k : Nat)
    (h : ∀ j : Fin D, k ≤ j.1 → d₁ j = d₂ j) :
    evalBaseNSuffix n D d₁ k = evalBaseNSuffix n D d₂ k := by
  if hk : k < D then
    rw [evalBaseNSuffix_step n D d₁ hk, evalBaseNSuffix_step n D d₂ hk,
      h ⟨k, hk⟩ le_rfl, evalBaseNSuffix_congr (k + 1) (fun j hj => h j (by omega))]
  else
    have hge : D ≤ k := Nat.le_of_not_lt hk
    rw [evalBaseNSuffix_ge n D d₁ hge, evalBaseNSuffix_ge n D d₂ hge]
termination_by D - k

private theorem evalBaseNPrefix_add_suffix (n D : Nat) (d : Fin D → Nat) :
    ∀ (k : Nat) (hk : k ≤ D),
      evalBaseNPrefix n D d k hk + n ^ k * evalBaseNSuffix n D d k = evalBaseN n D d
  | 0, _ => by simp [evalBaseNPrefix, evalBaseNSuffix_zero]
  | k + 1, hk => by
      have ih := evalBaseNPrefix_add_suffix n D d k (Nat.le_of_succ_le hk)
      have hs := evalBaseNSuffix_step n D d hk
      rw [← ih, hs]
      dsimp only [evalBaseNPrefix]
      rw [Nat.pow_succ]
      ring

private theorem evalBaseNSuffix_lt (n D : Nat) (d : Fin D → Nat) (hd : ∀ i, d i < n) (k : Nat) :
    evalBaseNSuffix n D d k < n ^ (D - k) := by
  if hk : k < D then
    rw [evalBaseNSuffix_step n D d hk]
    have ih := evalBaseNSuffix_lt n D d hd (k + 1)
    have hd0 := hd ⟨k, hk⟩
    have hdk : D - k = (D - (k + 1)) + 1 := by omega
    rw [hdk, Nat.pow_succ]
    nlinarith
  else
    have hge : D ≤ k := Nat.le_of_not_lt hk
    rw [evalBaseNSuffix_ge n D d hge, show D - k = 0 by omega, Nat.pow_zero]
    exact Nat.zero_lt_one
termination_by D - k

private theorem evalBaseN_update_prefix_lt {n D : Nat} (d : Fin D → Nat) (i : Fin D) (v : Nat) :
    evalBaseNPrefix n D (Function.update d i v) i.1 (Nat.le_of_lt i.isLt) =
      evalBaseNPrefix n D d i.1 (Nat.le_of_lt i.isLt) :=
  evalBaseNPrefix_congr i.1 (Nat.le_of_lt i.isLt) fun _ hj =>
    Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt hj)) v d

private theorem evalBaseN_update_suffix_gt {n D : Nat} (d : Fin D → Nat) (i : Fin D) (v : Nat) :
    evalBaseNSuffix n D (Function.update d i v) (i.1 + 1) =
      evalBaseNSuffix n D d (i.1 + 1) :=
  evalBaseNSuffix_congr (i.1 + 1) fun _ hj =>
    Function.update_of_ne (Fin.ne_of_val_ne (by omega)) v d

/-! #### `LSSimState` Bijection and `lsSimMachine` Construction -/

private def pack2 (B a b : Nat) : Nat := a * B + b

private theorem pack2_lt {A B a b : Nat} (ha : a < A) (hb : b < B) :
    pack2 B a b < A * B := by
  dsimp only [pack2]
  have h1 : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right B ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem unpack2_fst {B a b : Nat} (hb : b < B) : (pack2 B a b) / B = a := by
  dsimp only [pack2]
  rw [Nat.add_comm, Nat.mul_comm a B, Nat.add_mul_div_left b a (by omega), Nat.div_eq_of_lt hb]
  exact Nat.zero_add a

private theorem unpack2_snd {B a b : Nat} (hb : b < B) : (pack2 B a b) % B = b := by
  dsimp only [pack2]
  rw [Nat.add_comm, Nat.mul_comm a B, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

private def packQBD (Q D M : Nat) (q : Fin Q) (isR : Bool) (i : Fin D) (m : Fin M) : Nat :=
  pack2 (2 * D * M) q.1 (pack2 (D * M) (if isR then 1 else 0) (pack2 M i.1 m.1))

private theorem packQBD_lt (Q D M : Nat) (q : Fin Q) (isR : Bool) (i : Fin D) (m : Fin M) :
    packQBD Q D M q isR i m < 2 * Q * D * M := by
  have hb : (if isR then 1 else 0) < 2 := by cases isR <;> decide
  have hm := pack2_lt i.isLt m.isLt
  have hbm := pack2_lt hb hm
  have hq := pack2_lt q.isLt hbm
  simpa [packQBD, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hq

private def unpackQBD (Q D M : Nat) (hQ : 0 < Q) (hD : 0 < D) (hM : 0 < M) (x : Nat) :
    Fin Q × Bool × Fin D × Fin M :=
  let q := x / (2 * D * M)
  let r1 := x % (2 * D * M)
  let isR := decide (r1 / (D * M) = 1)
  let r2 := r1 % (D * M)
  let i := r2 / M
  let m := r2 % M
  (⟨min q (Q - 1), by omega⟩, isR, ⟨min i (D - 1), by omega⟩, ⟨m % M, Nat.mod_lt m hM⟩)

private theorem unpackQBD_packQBD (Q D M : Nat) (hQ : 0 < Q) (hD : 0 < D) (hM : 0 < M)
    (q : Fin Q) (isR : Bool) (i : Fin D) (m : Fin M) :
    unpackQBD Q D M hQ hD hM (packQBD Q D M q isR i m) = (q, isR, i, m) := by
  have hb : (if isR then 1 else 0) < 2 := by cases isR <;> decide
  have hm := pack2_lt i.isLt m.isLt
  have hbm : pack2 (D * M) (if isR then 1 else 0) (pack2 M i.1 m.1) < 2 * D * M := by
    rw [Nat.mul_assoc]; exact pack2_lt hb hm
  have hq : q.1 < Q := q.isLt
  have hi : i.1 < D := i.isLt
  have hmm : m.1 < M := m.isLt
  dsimp only [unpackQBD, packQBD]
  simp only [unpack2_fst hbm, unpack2_snd hbm, unpack2_fst hm, unpack2_snd hm,
    unpack2_fst hmm, unpack2_snd hmm]
  refine Prod.ext (Fin.ext (Nat.min_eq_left (Nat.le_pred_of_lt hq))) ?_
  refine Prod.ext (by cases isR <;> simp) ?_
  refine Prod.ext (Fin.ext (Nat.min_eq_left (Nat.le_pred_of_lt hi))) ?_
  exact Fin.ext (Nat.mod_eq_of_lt hmm)

private inductive LSSimState (Q D : Nat) : Type where
  | init
  | dispatch (q : Fin Q)
  | inLeft1 (q' : Fin Q)
  | inLeft2 (q' : Fin Q)
  | afterIn (q' : Fin Q)
  | mul4Step (q' : Fin Q) (isRight : Bool) (i : Fin D) (newCarry : Fin 5) (sub : Fin 5)
  | mul4Compl (q' : Fin Q) (isRight : Bool) (i : Fin D) (newCarry : Fin 5)
  | div4Step (q' : Fin Q) (isRight : Bool) (i : Fin D) (remCtr : Fin 4) (mod4 : Fin 4)
  | div4Compl (q' : Fin Q) (isRight : Bool) (i : Fin D) (mod4 : Fin 4)
  deriving DecidableEq

private def lsNumStates (Q D : Nat) : Nat := 1 + 4 * Q + 100 * (Q * D)

private def lsStateToNat (Q D : Nat) : LSSimState Q D → Nat
  | .init => 0
  | .dispatch q => 1 + q.1
  | .inLeft1 q' => 1 + Q + q'.1
  | .inLeft2 q' => 1 + 2 * Q + q'.1
  | .afterIn q' => 1 + 3 * Q + q'.1
  | .mul4Step q' isR i nc sub =>
      1 + 4 * Q + packQBD Q D 25 q' isR i ⟨pack2 5 nc.1 sub.1, pack2_lt nc.isLt sub.isLt⟩
  | .mul4Compl q' isR i nc =>
      1 + 4 * Q + 50 * (Q * D) + packQBD Q D 5 q' isR i nc
  | .div4Step q' isR i rem mod4 =>
      1 + 4 * Q + 60 * (Q * D) +
        packQBD Q D 16 q' isR i ⟨pack2 4 rem.1 mod4.1, pack2_lt rem.isLt mod4.isLt⟩
  | .div4Compl q' isR i mod4 =>
      1 + 4 * Q + 92 * (Q * D) + packQBD Q D 4 q' isR i mod4

private theorem lsStateToNat_lt (Q D : Nat) (s : LSSimState Q D) :
    lsStateToNat Q D s < lsNumStates Q D := by
  cases s with
  | init => simp [lsStateToNat, lsNumStates]
  | dispatch q => have := q.isLt; simp [lsStateToNat, lsNumStates]; omega
  | inLeft1 q' => have := q'.isLt; simp [lsStateToNat, lsNumStates]; omega
  | inLeft2 q' => have := q'.isLt; simp [lsStateToNat, lsNumStates]; omega
  | afterIn q' => have := q'.isLt; simp [lsStateToNat, lsNumStates]; omega
  | mul4Step q' isR i nc sub =>
      have h : packQBD Q D 25 q' isR i ⟨pack2 5 nc.1 sub.1, pack2_lt nc.isLt sub.isLt⟩ <
          50 * (Q * D) := by
        rw [show 50 * (Q * D) = 2 * Q * D * 25 from by ring]; exact packQBD_lt ..
      simp [lsStateToNat, lsNumStates]; omega
  | mul4Compl q' isR i nc =>
      have h : packQBD Q D 5 q' isR i nc < 10 * (Q * D) := by
        rw [show 10 * (Q * D) = 2 * Q * D * 5 from by ring]; exact packQBD_lt ..
      simp [lsStateToNat, lsNumStates]; omega
  | div4Step q' isR i rem mod4 =>
      have h : packQBD Q D 16 q' isR i ⟨pack2 4 rem.1 mod4.1, pack2_lt rem.isLt mod4.isLt⟩ <
          32 * (Q * D) := by
        rw [show 32 * (Q * D) = 2 * Q * D * 16 from by ring]; exact packQBD_lt ..
      simp [lsStateToNat, lsNumStates]; omega
  | div4Compl q' isR i mod4 =>
      have h : packQBD Q D 4 q' isR i mod4 < 8 * (Q * D) := by
        rw [show 8 * (Q * D) = 2 * Q * D * 4 from by ring]; exact packQBD_lt ..
      simp [lsStateToNat, lsNumStates]; omega

private def lsStateOfNat (Q D : Nat) (hQ : 0 < Q) (hD : 0 < D) (x : Nat) : LSSimState Q D :=
  if x = 0 then .init
  else if x < 1 + Q then .dispatch ⟨min (x - 1) (Q - 1), by omega⟩
  else if x < 1 + 2 * Q then .inLeft1 ⟨min (x - (1 + Q)) (Q - 1), by omega⟩
  else if x < 1 + 3 * Q then .inLeft2 ⟨min (x - (1 + 2 * Q)) (Q - 1), by omega⟩
  else if x < 1 + 4 * Q then .afterIn ⟨min (x - (1 + 3 * Q)) (Q - 1), by omega⟩
  else if x < 1 + 4 * Q + 50 * (Q * D) then
    let p := unpackQBD Q D 25 hQ hD (by decide) (x - (1 + 4 * Q))
    .mul4Step p.1 p.2.1 p.2.2.1 ⟨min (p.2.2.2.1 / 5) 4, by omega⟩ ⟨p.2.2.2.1 % 5, Nat.mod_lt _ (by decide)⟩
  else if x < 1 + 4 * Q + 60 * (Q * D) then
    let p := unpackQBD Q D 5 hQ hD (by decide) (x - (1 + 4 * Q + 50 * (Q * D)))
    .mul4Compl p.1 p.2.1 p.2.2.1 p.2.2.2
  else if x < 1 + 4 * Q + 92 * (Q * D) then
    let p := unpackQBD Q D 16 hQ hD (by decide) (x - (1 + 4 * Q + 60 * (Q * D)))
    .div4Step p.1 p.2.1 p.2.2.1 ⟨min (p.2.2.2.1 / 4) 3, by omega⟩ ⟨p.2.2.2.1 % 4, Nat.mod_lt _ (by decide)⟩
  else
    let p := unpackQBD Q D 4 hQ hD (by decide) (x - (1 + 4 * Q + 92 * (Q * D)))
    .div4Compl p.1 p.2.1 p.2.2.1 p.2.2.2

private theorem lsStateOfNat_toNat (Q D : Nat) (hQ : 0 < Q) (hD : 0 < D) (s : LSSimState Q D) :
    lsStateOfNat Q D hQ hD (lsStateToNat Q D s) = s := by
  cases s with
  | init => rfl
  | dispatch q =>
      have hq := q.isLt
      have h0 : ¬ 1 + q.1 = 0 := by omega
      have h1 : 1 + q.1 < 1 + Q := by omega
      simp only [lsStateOfNat, lsStateToNat, h0, h1, ↓reduceIte]
      exact congrArg LSSimState.dispatch (Fin.ext (by dsimp; omega))
  | inLeft1 q' =>
      have hq := q'.isLt
      have h0 : ¬ 1 + Q + q'.1 = 0 := by omega
      have h1 : ¬ 1 + Q + q'.1 < 1 + Q := by omega
      have h2 : 1 + Q + q'.1 < 1 + 2 * Q := by omega
      simp only [lsStateOfNat, lsStateToNat, h0, h1, h2, ↓reduceIte]
      exact congrArg LSSimState.inLeft1 (Fin.ext (by dsimp; omega))
  | inLeft2 q' =>
      have hq := q'.isLt
      have h0 : ¬ 1 + 2 * Q + q'.1 = 0 := by omega
      have h1 : ¬ 1 + 2 * Q + q'.1 < 1 + Q := by omega
      have h2 : ¬ 1 + 2 * Q + q'.1 < 1 + 2 * Q := by omega
      have h3 : 1 + 2 * Q + q'.1 < 1 + 3 * Q := by omega
      simp only [lsStateOfNat, lsStateToNat, h0, h1, h2, h3, ↓reduceIte]
      exact congrArg LSSimState.inLeft2 (Fin.ext (by dsimp; omega))
  | afterIn q' =>
      have hq := q'.isLt
      have h0 : ¬ 1 + 3 * Q + q'.1 = 0 := by omega
      have h1 : ¬ 1 + 3 * Q + q'.1 < 1 + Q := by omega
      have h2 : ¬ 1 + 3 * Q + q'.1 < 1 + 2 * Q := by omega
      have h3 : ¬ 1 + 3 * Q + q'.1 < 1 + 3 * Q := by omega
      have h4 : 1 + 3 * Q + q'.1 < 1 + 4 * Q := by omega
      simp only [lsStateOfNat, lsStateToNat, h0, h1, h2, h3, h4, ↓reduceIte]
      exact congrArg LSSimState.afterIn (Fin.ext (by dsimp; omega))
  | mul4Step q' isR i nc sub =>
      have hlt : packQBD Q D 25 q' isR i ⟨pack2 5 nc.1 sub.1, pack2_lt nc.isLt sub.isLt⟩ <
          50 * (Q * D) := by
        rw [show 50 * (Q * D) = 2 * Q * D * 25 from by ring]; exact packQBD_lt ..
      let x := 1 + 4 * Q +
          packQBD Q D 25 q' isR i ⟨pack2 5 nc.1 sub.1, pack2_lt nc.isLt sub.isLt⟩
      change lsStateOfNat Q D hQ hD x = _
      have h0 : ¬ x = 0 := by omega
      have h1 : ¬ x < 1 + Q := by omega
      have h2 : ¬ x < 1 + 2 * Q := by omega
      have h3 : ¬ x < 1 + 3 * Q := by omega
      have h4 : ¬ x < 1 + 4 * Q := by omega
      have h5 : x < 1 + 4 * Q + 50 * (Q * D) := by omega
      simp only [lsStateOfNat, h0, h1, h2, h3, h4, h5, ↓reduceIte]
      simp only [x, Nat.add_sub_cancel_left, unpackQBD_packQBD, unpack2_fst sub.isLt,
        unpack2_snd sub.isLt]
      have hnc := nc.isLt
      exact congrArg (fun a => LSSimState.mul4Step q' isR i a sub) (Fin.ext (by dsimp; omega))
  | mul4Compl q' isR i nc =>
      have hlt : packQBD Q D 5 q' isR i nc < 10 * (Q * D) := by
        rw [show 10 * (Q * D) = 2 * Q * D * 5 from by ring]; exact packQBD_lt ..
      let x := 1 + 4 * Q + 50 * (Q * D) + packQBD Q D 5 q' isR i nc
      change lsStateOfNat Q D hQ hD x = _
      have h0 : ¬ x = 0 := by omega
      have h1 : ¬ x < 1 + Q := by omega
      have h2 : ¬ x < 1 + 2 * Q := by omega
      have h3 : ¬ x < 1 + 3 * Q := by omega
      have h4 : ¬ x < 1 + 4 * Q := by omega
      have h5 : ¬ x < 1 + 4 * Q + 50 * (Q * D) := by omega
      have h6 : x < 1 + 4 * Q + 60 * (Q * D) := by omega
      simp only [lsStateOfNat, h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]
      simp only [x, Nat.add_sub_cancel_left, unpackQBD_packQBD]
  | div4Step q' isR i rem mod4 =>
      have hlt : packQBD Q D 16 q' isR i ⟨pack2 4 rem.1 mod4.1, pack2_lt rem.isLt mod4.isLt⟩ <
          32 * (Q * D) := by
        rw [show 32 * (Q * D) = 2 * Q * D * 16 from by ring]; exact packQBD_lt ..
      let x := 1 + 4 * Q + 60 * (Q * D) +
          packQBD Q D 16 q' isR i ⟨pack2 4 rem.1 mod4.1, pack2_lt rem.isLt mod4.isLt⟩
      change lsStateOfNat Q D hQ hD x = _
      have h0 : ¬ x = 0 := by omega
      have h1 : ¬ x < 1 + Q := by omega
      have h2 : ¬ x < 1 + 2 * Q := by omega
      have h3 : ¬ x < 1 + 3 * Q := by omega
      have h4 : ¬ x < 1 + 4 * Q := by omega
      have h5 : ¬ x < 1 + 4 * Q + 50 * (Q * D) := by omega
      have h6 : ¬ x < 1 + 4 * Q + 60 * (Q * D) := by omega
      have h7 : x < 1 + 4 * Q + 92 * (Q * D) := by omega
      simp only [lsStateOfNat, h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
      simp only [x, Nat.add_sub_cancel_left, unpackQBD_packQBD, unpack2_fst mod4.isLt,
        unpack2_snd mod4.isLt]
      have hrem := rem.isLt
      exact congrArg (fun a => LSSimState.div4Step q' isR i a mod4) (Fin.ext (by dsimp; omega))
  | div4Compl q' isR i mod4 =>
      have hlt : packQBD Q D 4 q' isR i mod4 < 8 * (Q * D) := by
        rw [show 8 * (Q * D) = 2 * Q * D * 4 from by ring]; exact packQBD_lt ..
      let x := 1 + 4 * Q + 92 * (Q * D) + packQBD Q D 4 q' isR i mod4
      change lsStateOfNat Q D hQ hD x = _
      have h0 : ¬ x = 0 := by omega
      have h1 : ¬ x < 1 + Q := by omega
      have h2 : ¬ x < 1 + 2 * Q := by omega
      have h3 : ¬ x < 1 + 3 * Q := by omega
      have h4 : ¬ x < 1 + 4 * Q := by omega
      have h5 : ¬ x < 1 + 4 * Q + 50 * (Q * D) := by omega
      have h6 : ¬ x < 1 + 4 * Q + 60 * (Q * D) := by omega
      have h7 : ¬ x < 1 + 4 * Q + 92 * (Q * D) := by omega
      simp only [lsStateOfNat, h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
      simp only [x, Nat.add_sub_cancel_left, unpackQBD_packQBD]

@[reducible] private def lsR (D : Nat) : Nat := 2 * D + 4
@[reducible] private def lsB : Nat := 7

private def rInPtr {D : Nat} : Fin (lsR D) := ⟨0, by dsimp [lsR]; omega⟩
private def rAux {D : Nat} : Fin (lsR D) := ⟨1, by dsimp [lsR]; omega⟩
private def rCompl {D : Nat} : Fin (lsR D) := ⟨2, by dsimp [lsR]; omega⟩
private def rRes {D : Nat} : Fin (lsR D) := ⟨3, by dsimp [lsR]; omega⟩
private def rDig {D : Nat} (isR : Bool) (i : Fin D) : Fin (lsR D) :=
  ⟨4 + (if isR then D else 0) + i.1, by
    have := i.isLt; dsimp [lsR]; cases isR <;> simp <;> omega⟩

private def bAtLeft : Fin lsB := ⟨0, by decide⟩
private def bHSome : Fin lsB := ⟨1, by decide⟩
private def bHBit : Fin lsB := ⟨2, by decide⟩
private def bDoWork : Fin lsB := ⟨3, by decide⟩
private def bDirIsLeft : Fin lsB := ⟨4, by decide⟩
private def bTmpSome : Fin lsB := ⟨5, by decide⟩
private def bTmpBit : Fin lsB := ⟨6, by decide⟩

private def idW {R : Nat} : Fin R → SPWVal R := fun r => .wVar r
private def idB {R B : Nat} : Fin B → SPBVal R B := fun k => .bVar k

private def setW {R : Nat} (r : Fin R) (v : SPWVal R) (f : Fin R → SPWVal R) :
    Fin R → SPWVal R :=
  fun r' => if r' = r then v else f r'

private def setB {R B : Nat} (k : Fin B) (v : SPBVal R B) (f : Fin B → SPBVal R B) :
    Fin B → SPBVal R B :=
  fun k' => if k' = k then v else f k'

private theorem eval_setW {R : Nat} (w : Word) (ws : Fin R → Word) (r : Fin R) (v : SPWVal R)
    (f : Fin R → SPWVal R) :
    (fun r' => evalSPWVal w ws (setW r v f r')) =
      Function.update (fun r' => evalSPWVal w ws (f r')) r (evalSPWVal w ws v) := by
  funext r'
  dsimp only [setW, Function.update]
  split_ifs with h
  · subst h; simp
  · rfl

private theorem eval_setB {R B : Nat} (ws : Fin R → Word) (bs : Fin B → Bool) (k : Fin B)
    (v : SPBVal R B) (f : Fin B → SPBVal R B) :
    (fun k' => evalSPBVal ws bs (setB k v f k')) =
      Function.update (fun k' => evalSPBVal ws bs (f k')) k (evalSPBVal ws bs v) := by
  funext k'
  dsimp only [setB, Function.update]
  split_ifs with h
  · subst h; simp
  · rfl

private theorem eval_idW {R : Nat} (w : Word) (ws : Fin R → Word) :
    (fun r' => evalSPWVal w ws (idW r')) = ws := rfl

private theorem eval_idB {R B : Nat} (ws : Fin R → Word) (bs : Fin B → Bool) :
    (fun k' => evalSPBVal ws bs (idB k')) = bs := rfl

private def symToBoolPair : BinaryMachine.Symbol → Bool × Bool
  | none => (false, false)
  | some false => (true, false)
  | some true => (true, true)

private def boolPairToSym (hSome hBit : Bool) : BinaryMachine.Symbol :=
  if hSome then some hBit else none

private theorem boolPairToSym_symToBoolPair (s : BinaryMachine.Symbol) :
    boolPairToSym (symToBoolPair s).1 (symToBoolPair s).2 = s := by
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

private def mod4ToBoolPair (m : Fin 4) : Bool × Bool :=
  match m.1 with
  | 0 => (false, false)
  | 1 => (false, false)
  | 2 => (true, false)
  | _ => (true, true)

private theorem mod4ToBoolPair_code (s : BinaryMachine.Symbol) :
    mod4ToBoolPair ⟨cfSymCode s + 1, by have := cfSymCode_lt s; omega⟩ = symToBoolPair s := by
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

private def lsBaseB (D : Nat) (wSym : BinaryMachine.Symbol) (wMove : LSMove) :
    Fin lsB → SPBVal (lsR D) lsB :=
  let wp := symToBoolPair wSym
  match wMove with
  | .stay =>
      setB bDoWork (.bLit false)
        (setB bHSome (.bLit wp.1) (setB bHBit (.bLit wp.2) idB))
  | .left =>
      setB bDoWork (.bLit true) (setB bDirIsLeft (.bLit true)
        (setB bTmpSome (.bLit wp.1) (setB bTmpBit (.bLit wp.2) idB)))
  | .right =>
      setB bDoWork (.bLit true) (setB bDirIsLeft (.bLit false)
        (setB bTmpSome (.bLit wp.1) (setB bTmpBit (.bLit wp.2) idB)))

private def lsHandleAction (M : LogSpaceProg) (D : Nat) (act : LSStepAction M.numStates) :
    SPGenNode (lsR D) lsB (LSSimState M.numStates D) :=
  match act with
  | .halt out => .halt out
  | .cont q' inMove wSym wMove =>
      let baseB := lsBaseB D wSym wMove
      match inMove with
      | .stay => .jump idW baseB (.afterIn q')
      | .right =>
          .ifBool bAtLeft
            (.jump (setW rInPtr .wFull idW) (setB bAtLeft (.bLit false) baseB) (.afterIn q'))
            (.jump (setW rInPtr (.wTl rInPtr) idW) baseB (.afterIn q'))
      | .left =>
          .ifBool bAtLeft
            (.jump idW baseB (.afterIn q'))
            (.jump (setW rAux .wFull (setW rCompl (.wVar rInPtr) idW)) baseB (.inLeft1 q'))

private def lsNodeFn (M : LogSpaceProg) (D : Nat) (hD : 0 < D) :
    LSSimState M.numStates D → SPGenNode (lsR D) lsB (LSSimState M.numStates D)
  | .init =>
      .jump (setW rInPtr .wFull (fun _ => .wNil))
        (setB bAtLeft (.bLit true) (fun _ => .bLit false))
        (.dispatch ⟨0, M.numStates_pos⟩)
  | .dispatch q =>
      .ifBool bAtLeft
        (.ifBool bHSome
          (.ifBool bHBit
            (lsHandleAction M D (M.trans q .leftEnd (some true)))
            (lsHandleAction M D (M.trans q .leftEnd (some false))))
          (lsHandleAction M D (M.trans q .leftEnd none)))
        (.ifNil rInPtr
          (.ifBool bHSome
            (.ifBool bHBit
              (lsHandleAction M D (M.trans q .rightEnd (some true)))
              (lsHandleAction M D (M.trans q .rightEnd (some false))))
            (lsHandleAction M D (M.trans q .rightEnd none)))
          (.ifHd rInPtr
            (.ifBool bHSome
              (.ifBool bHBit
                (lsHandleAction M D (M.trans q (.bit true) (some true)))
                (lsHandleAction M D (M.trans q (.bit true) (some false))))
              (lsHandleAction M D (M.trans q (.bit true) none)))
            (.ifBool bHSome
              (.ifBool bHBit
                (lsHandleAction M D (M.trans q (.bit false) (some true)))
                (lsHandleAction M D (M.trans q (.bit false) (some false))))
              (lsHandleAction M D (M.trans q (.bit false) none)))))
  | .inLeft1 q' =>
      .ifNil rCompl
        (.ifNil rAux
          (.jump idW (setB bAtLeft (.bLit true) idB) (.afterIn q'))
          (.jump (setW rCompl (.wTl rAux) (setW rRes .wFull idW)) idB (.inLeft2 q')))
        (.jump (setW rAux (.wTl rAux) (setW rCompl (.wTl rCompl) idW)) idB (.inLeft1 q'))
  | .inLeft2 q' =>
      .ifNil rCompl
        (.jump (setW rInPtr (.wVar rRes) idW) idB (.afterIn q'))
        (.jump (setW rRes (.wTl rRes) (setW rCompl (.wTl rCompl) idW)) idB (.inLeft2 q'))
  | .afterIn q' =>
      .ifBool bDoWork
        (.ifBool bDirIsLeft
          (.ifBool bTmpSome
            (.ifBool bTmpBit
              (.jump (setW rAux (.wVar (rDig true ⟨0, hD⟩)) (setW rCompl .wFull idW)) idB
                (.mul4Step q' true ⟨0, hD⟩ ⟨0, by decide⟩ ⟨3, by decide⟩))
              (.jump (setW rAux (.wVar (rDig true ⟨0, hD⟩)) (setW rCompl .wFull idW)) idB
                (.mul4Step q' true ⟨0, hD⟩ ⟨0, by decide⟩ ⟨2, by decide⟩)))
            (.jump (setW rAux (.wVar (rDig true ⟨0, hD⟩)) (setW rCompl .wFull idW)) idB
              (.mul4Step q' true ⟨0, hD⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)))
          (.ifBool bTmpSome
            (.ifBool bTmpBit
              (.jump (setW rAux (.wVar (rDig false ⟨0, hD⟩)) (setW rCompl .wFull idW)) idB
                (.mul4Step q' false ⟨0, hD⟩ ⟨0, by decide⟩ ⟨3, by decide⟩))
              (.jump (setW rAux (.wVar (rDig false ⟨0, hD⟩)) (setW rCompl .wFull idW)) idB
                (.mul4Step q' false ⟨0, hD⟩ ⟨0, by decide⟩ ⟨2, by decide⟩)))
            (.jump (setW rAux (.wVar (rDig false ⟨0, hD⟩)) (setW rCompl .wFull idW)) idB
              (.mul4Step q' false ⟨0, hD⟩ ⟨0, by decide⟩ ⟨1, by decide⟩))))
        (.jump idW idB (.dispatch q'))
  | .mul4Step q' isR i nc sub =>
      .ifNil rCompl
        (.jump (setW rCompl .wFull idW) idB
          (.mul4Step q' isR i ⟨min (nc.1 + 1) 4, by omega⟩ sub))
        (match sub.1 with
        | k + 1 =>
            .jump (setW rCompl (.wTl rCompl) idW) idB
              (.mul4Step q' isR i nc ⟨min k 4, by omega⟩)
        | 0 =>
            .ifNil rAux
              (.jump (setW rRes .wFull idW) idB (.mul4Compl q' isR i nc))
              (.jump (setW rAux (.wTl rAux) idW) idB
                (.mul4Step q' isR i nc ⟨4, by decide⟩)))
  | .mul4Compl q' isR i nc =>
      .ifNil rCompl
        (let ws1 := setW (rDig isR i) (.wVar rRes) idW
         if hi : i.1 + 1 < D then
           .jump (setW rAux (.wVar (rDig isR ⟨i.1 + 1, hi⟩)) (setW rCompl .wFull ws1)) idB
             (.mul4Step q' isR ⟨i.1 + 1, hi⟩ ⟨0, by decide⟩ nc)
         else
           .jump
             (setW rAux (.wVar (rDig (!isR) ⟨D - 1, Nat.sub_lt hD Nat.zero_lt_one⟩))
               (setW rCompl .wFull (setW rRes .wFull ws1)))
             idB
             (.div4Step q' (!isR) ⟨D - 1, Nat.sub_lt hD Nat.zero_lt_one⟩
               ⟨0, by decide⟩ ⟨0, by decide⟩))
        (.jump (setW rRes (.wTl rRes) (setW rCompl (.wTl rCompl) idW)) idB
          (.mul4Compl q' isR i nc))
  | .div4Step q' isR i remCtr mod4 =>
      match remCtr.1 with
      | k + 1 =>
          .ifNil rRes
            (.jump (setW rRes .wFull idW) idB
              (.div4Step q' isR i ⟨min k 3, by omega⟩ mod4))
            (if hm : mod4.1 = 3 then
              .jump (setW rRes (.wTl rRes) (setW rCompl (.wTl rCompl) idW)) idB
                (.div4Step q' isR i remCtr ⟨0, by decide⟩)
             else
              .jump (setW rRes (.wTl rRes) idW) idB
                (.div4Step q' isR i remCtr ⟨min (mod4.1 + 1) 3, by omega⟩))
      | 0 =>
          .ifNil rAux
            (.jump (setW rRes .wFull idW) idB (.div4Compl q' isR i mod4))
            (if hm : mod4.1 = 3 then
              .jump (setW rAux (.wTl rAux) (setW rCompl (.wTl rCompl) idW)) idB
                (.div4Step q' isR i ⟨0, by decide⟩ ⟨0, by decide⟩)
             else
              .jump (setW rAux (.wTl rAux) idW) idB
                (.div4Step q' isR i ⟨0, by decide⟩ ⟨min (mod4.1 + 1) 3, by omega⟩))
  | .div4Compl q' isR i mod4 =>
      .ifNil rCompl
        (let ws1 := setW (rDig isR i) (.wVar rRes) idW
         if hi : 0 < i.1 then
           .jump
             (setW rAux (.wVar (rDig isR ⟨i.1 - 1, by omega⟩))
               (setW rCompl .wFull (setW rRes .wFull ws1)))
             idB
             (.div4Step q' isR ⟨i.1 - 1, by omega⟩ mod4 ⟨0, by decide⟩)
         else
           let hp := mod4ToBoolPair mod4
           .jump ws1 (setB bHSome (.bLit hp.1) (setB bHBit (.bLit hp.2) idB))
             (.dispatch q'))
        (.jump (setW rRes (.wTl rRes) (setW rCompl (.wTl rCompl) idW)) idB
          (.div4Compl q' isR i mod4))

@[reducible] private def lsSimMachine (M : LogSpaceProg) (c d : Nat) : SPGenMachine where
  numW := lsR (4 * c + d + 1)
  numB := lsB
  State := LSSimState M.numStates (4 * c + d + 1)
  numStates := lsNumStates M.numStates (4 * c + d + 1)
  numStates_pos := by simp [lsNumStates]
  toFin := fun s => ⟨lsStateToNat M.numStates (4 * c + d + 1) s, lsStateToNat_lt _ _ s⟩
  ofFin := fun f => lsStateOfNat M.numStates (4 * c + d + 1) M.numStates_pos (Nat.succ_pos _) f.1
  left_inv := fun s => lsStateOfNat_toNat M.numStates (4 * c + d + 1) M.numStates_pos
    (Nat.succ_pos _) s
  initState := .init
  ofFin_zero := rfl
  nodes := lsNodeFn M (4 * c + d + 1) (Nat.succ_pos _)

/-! #### Modular Run Correctness Lemmas for `lsSimMachine` -/

private theorem rDig_ne_scratch {D : Nat} (isR : Bool) (i : Fin D) :
    rDig isR i ≠ rInPtr ∧ rDig isR i ≠ rAux ∧ rDig isR i ≠ rCompl ∧ rDig isR i ≠ rRes := by
  dsimp [rDig, rInPtr, rAux, rCompl, rRes]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;>
    cases isR <;> simp at this <;> omega

private theorem rDig_inj {D : Nat} {isR₁ isR₂ : Bool} {i₁ i₂ : Fin D}
    (h : rDig isR₁ i₁ = rDig isR₂ i₂) : isR₁ = isR₂ ∧ i₁ = i₂ := by
  have hv := congrArg Fin.val h
  dsimp [rDig] at hv
  have h1 := i₁.isLt; have h2 := i₂.isLt
  cases isR₁ <;> cases isR₂ <;> simp at hv ⊢
  · exact Fin.ext (by omega)
  · omega
  · omega
  · exact Fin.ext (by omega)

private theorem rDig_ne_of_ne {D : Nat} {isR₁ isR₂ : Bool} {i₁ i₂ : Fin D}
    (h : isR₁ ≠ isR₂ ∨ i₁ ≠ i₂) : rDig isR₁ i₁ ≠ rDig isR₂ i₂ := by
  intro heq
  obtain ⟨h1, h2⟩ := rDig_inj heq
  rcases h with hne | hne
  · exact hne h1
  · exact hne h2

private theorem scratch_ne {D : Nat} :
    (rInPtr (D := D) ≠ rAux ∧ rInPtr (D := D) ≠ rCompl ∧ rInPtr (D := D) ≠ rRes) ∧
    (rAux (D := D) ≠ rCompl ∧ rAux (D := D) ≠ rRes) ∧
    (rCompl (D := D) ≠ rRes) := by
  dsimp [rInPtr, rAux, rCompl, rRes]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h <;> cases (congrArg Fin.val h)

private theorem ls_run_compl (M : LogSpaceProg) (c d : Nat) (w : Word) (q' : Fin M.numStates)
    (isR : Bool) (i : Fin (4 * c + d + 1)) (nc : Fin 5) :
    ∀ (k : Nat) (ws : Fin (lsR (4 * c + d + 1)) → Word) (bs : Fin lsB → Bool)
      (a b : Nat),
      ws rCompl = w.drop a →
      ws rRes = w.drop b →
      a ≤ w.length →
      b + (w.length - a) ≤ w.length →
      k = w.length - a →
      ∃ ws' : Fin (lsR (4 * c + d + 1)) → Word,
        runSPGenFrom (lsSimMachine M c d) w k (ws, bs, .mul4Compl q' isR i nc) =
          .inr (ws', bs, .mul4Compl q' isR i nc) ∧
        ws' rCompl = [] ∧
        ws' rRes = w.drop (b + k) ∧
        (∀ r, r ≠ rCompl → r ≠ rRes → ws' r = ws r) := by
  intro k
  induction k with
  | zero =>
      intro ws bs a b hc hr ha hb hk
      have hlen : a = w.length := by omega
      subst hlen
      refine ⟨ws, rfl, by rw [hc, List.drop_length], by simpa using hr, fun _ _ _ => rfl⟩
  | succ k' ih =>
      intro ws bs a b hc hr ha hb hk
      have halt : a < w.length := by omega
      have hne : (ws rCompl).isEmpty = false := by
        rw [hc]; simp only [List.isEmpty_eq_false_iff, ne_eq, List.drop_eq_nil_iff]; omega
      let ws1 := Function.update (Function.update ws rCompl (ws rCompl).tail) rRes (ws rRes).tail
      have hstep : evalSPGenNode w ws bs
          ((lsSimMachine M c d).nodes (.mul4Compl q' isR i nc)) =
          .inr (ws1, bs, .mul4Compl q' isR i nc) := by
        dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode]
        rw [hne, eval_setW, eval_setW, eval_idW]
        rfl
      have hws1C : ws1 rCompl = w.drop (a + 1) := by
        dsimp only [ws1]
        rw [Function.update_of_ne scratch_ne.2.2, Function.update_self, hc, List.tail_drop]
      have hws1R : ws1 rRes = w.drop (b + 1) := by
        dsimp only [ws1]
        rw [Function.update_self, hr, List.tail_drop]
      obtain ⟨ws', hrun, hC, hR, hrest⟩ :=
        ih ws1 bs (a + 1) (b + 1) hws1C hws1R (by omega) (by omega) (by omega)
      refine ⟨ws', ?_, hC, ?_, fun r hrc hrr => ?_⟩
      · rw [Nat.add_comm k' 1, runSPGenFrom_add]
        have h1 : runSPGenFrom (lsSimMachine M c d) w 1 (ws, bs, .mul4Compl q' isR i nc) =
            .inr (ws1, bs, .mul4Compl q' isR i nc) := by
          dsimp only [runSPGenFrom]; rw [hstep]
        rw [h1]; exact hrun
      · simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hR
      · rw [hrest r hrc hrr]
        dsimp only [ws1]
        rw [Function.update_of_ne hrr, Function.update_of_ne hrc]

private theorem ls_run_div4Compl (M : LogSpaceProg) (c d : Nat) (w : Word) (q' : Fin M.numStates)
    (isR : Bool) (i : Fin (4 * c + d + 1)) (mod4 : Fin 4) :
    ∀ (k : Nat) (ws : Fin (lsR (4 * c + d + 1)) → Word) (bs : Fin lsB → Bool)
      (a b : Nat),
      ws rCompl = w.drop a →
      ws rRes = w.drop b →
      a ≤ w.length →
      b + (w.length - a) ≤ w.length →
      k = w.length - a →
      ∃ ws' : Fin (lsR (4 * c + d + 1)) → Word,
        runSPGenFrom (lsSimMachine M c d) w k (ws, bs, .div4Compl q' isR i mod4) =
          .inr (ws', bs, .div4Compl q' isR i mod4) ∧
        ws' rCompl = [] ∧
        ws' rRes = w.drop (b + k) ∧
        (∀ r, r ≠ rCompl → r ≠ rRes → ws' r = ws r) := by
  intro k
  induction k with
  | zero =>
      intro ws bs a b hc hr ha hb hk
      have hlen : a = w.length := by omega
      subst hlen
      refine ⟨ws, rfl, by rw [hc, List.drop_length], by simpa using hr, fun _ _ _ => rfl⟩
  | succ k' ih =>
      intro ws bs a b hc hr ha hb hk
      have halt : a < w.length := by omega
      have hne : (ws rCompl).isEmpty = false := by
        rw [hc]; simp only [List.isEmpty_eq_false_iff, ne_eq, List.drop_eq_nil_iff]; omega
      let ws1 := Function.update (Function.update ws rCompl (ws rCompl).tail) rRes (ws rRes).tail
      have hstep : evalSPGenNode w ws bs
          ((lsSimMachine M c d).nodes (.div4Compl q' isR i mod4)) =
          .inr (ws1, bs, .div4Compl q' isR i mod4) := by
        dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode]
        rw [hne, eval_setW, eval_setW, eval_idW]
        rfl
      have hws1C : ws1 rCompl = w.drop (a + 1) := by
        dsimp only [ws1]
        rw [Function.update_of_ne scratch_ne.2.2, Function.update_self, hc, List.tail_drop]
      have hws1R : ws1 rRes = w.drop (b + 1) := by
        dsimp only [ws1]
        rw [Function.update_self, hr, List.tail_drop]
      obtain ⟨ws', hrun, hC, hR, hrest⟩ :=
        ih ws1 bs (a + 1) (b + 1) hws1C hws1R (by omega) (by omega) (by omega)
      refine ⟨ws', ?_, hC, ?_, fun r hrc hrr => ?_⟩
      · rw [Nat.add_comm k' 1, runSPGenFrom_add]
        have h1 : runSPGenFrom (lsSimMachine M c d) w 1 (ws, bs, .div4Compl q' isR i mod4) =
            .inr (ws1, bs, .div4Compl q' isR i mod4) := by
          dsimp only [runSPGenFrom]; rw [hstep]
        rw [h1]; exact hrun
      · simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hR
      · rw [hrest r hrc hrr]
        dsimp only [ws1]
        rw [Function.update_of_ne hrr, Function.update_of_ne hrc]

private theorem ls_run_inLeft2 (M : LogSpaceProg) (c d : Nat) (w : Word) (q' : Fin M.numStates) :
    ∀ (k : Nat) (ws : Fin (lsR (4 * c + d + 1)) → Word) (bs : Fin lsB → Bool)
      (a b : Nat),
      ws rCompl = w.drop a →
      ws rRes = w.drop b →
      a ≤ w.length →
      b + (w.length - a) ≤ w.length →
      k = w.length - a →
      ∃ (t : Nat) (ws' : Fin (lsR (4 * c + d + 1)) → Word),
        runSPGenFrom (lsSimMachine M c d) w t (ws, bs, .inLeft2 q') =
          .inr (ws', bs, .afterIn q') ∧
        ws' rInPtr = w.drop (b + k) ∧
        (∀ r, r ≠ rInPtr → r ≠ rCompl → r ≠ rRes → ws' r = ws r) := by
  intro k
  induction k with
  | zero =>
      intro ws bs a b hc hr ha hb hk
      have hlen : a = w.length := by omega
      subst hlen
      have hemp : (ws rCompl).isEmpty = true := by rw [hc, List.drop_length]; rfl
      have hstep : evalSPGenNode w ws bs ((lsSimMachine M c d).nodes (.inLeft2 q')) =
          .inr (Function.update ws rInPtr (ws rRes), bs, .afterIn q') := by
        dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode]
        rw [hemp, eval_setW, eval_idW]
        rfl
      refine ⟨1, Function.update ws rInPtr (ws rRes), ?_, ?_, fun r hri _ _ => ?_⟩
      · dsimp only [runSPGenFrom]; rw [hstep]
      · rw [Function.update_self, hr, Nat.add_zero]
      · exact Function.update_of_ne hri _ _
  | succ k' ih =>
      intro ws bs a b hc hr ha hb hk
      have halt : a < w.length := by omega
      have hne : (ws rCompl).isEmpty = false := by
        rw [hc]; simp only [List.isEmpty_eq_false_iff, ne_eq, List.drop_eq_nil_iff]; omega
      let ws1 := Function.update (Function.update ws rCompl (ws rCompl).tail) rRes (ws rRes).tail
      have hstep : evalSPGenNode w ws bs ((lsSimMachine M c d).nodes (.inLeft2 q')) =
          .inr (ws1, bs, .inLeft2 q') := by
        dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode]
        rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [eval_setW, eval_setW, eval_idW]
        rfl
      have hws1C : ws1 rCompl = w.drop (a + 1) := by
        dsimp only [ws1]
        rw [Function.update_of_ne scratch_ne.2.2, Function.update_self, hc, List.tail_drop]
      have hws1R : ws1 rRes = w.drop (b + 1) := by
        dsimp only [ws1]
        rw [Function.update_self, hr, List.tail_drop]
      obtain ⟨t', ws', hrun, hptr, hrest⟩ :=
        ih ws1 bs (a + 1) (b + 1) hws1C hws1R (by omega) (by omega) (by omega)
      refine ⟨t' + 1, ws', ?_, ?_, fun r hri hrc hrr => ?_⟩
      · rw [Nat.add_comm t' 1, runSPGenFrom_add]
        have h1 : runSPGenFrom (lsSimMachine M c d) w 1 (ws, bs, .inLeft2 q') =
            .inr (ws1, bs, .inLeft2 q') := by
          dsimp only [runSPGenFrom]; rw [hstep]
        rw [h1]; exact hrun
      · simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hptr
      · rw [hrest r hri hrc hrr]
        dsimp only [ws1]
        rw [Function.update_of_ne hrr, Function.update_of_ne hrc]

private theorem ls_run_inLeft1 (M : LogSpaceProg) (c d : Nat) (w : Word) (q' : Fin M.numStates) :
    ∀ (k : Nat) (ws : Fin (lsR (4 * c + d + 1)) → Word) (bs : Fin lsB → Bool)
      (pos : Nat),
      bs bAtLeft = false →
      1 ≤ pos → pos ≤ w.length + 1 →
      ws rAux = w.drop (w.length - (pos - 1) - k) →
      ws rCompl = w.drop (w.length - k) →
      k ≤ w.length - (pos - 1) →
      ∃ (t : Nat) (ws' : Fin (lsR (4 * c + d + 1)) → Word) (bs' : Fin lsB → Bool),
        runSPGenFrom (lsSimMachine M c d) w t (ws, bs, .inLeft1 q') =
          .inr (ws', bs', .afterIn q') ∧
        bs' bAtLeft = decide (pos - 1 = 0) ∧
        (∀ kb, kb ≠ bAtLeft → bs' kb = bs kb) ∧
        (1 < pos → ws' rInPtr = w.drop (pos - 2)) ∧
        (∀ isR i, ws' (rDig isR i) = ws (rDig isR i)) := by
  intro k
  induction k with
  | zero =>
      intro ws bs pos hAtL hpos1 hposn ha hc _
      rw [Nat.sub_zero] at hc ha
      have hempC : (ws rCompl).isEmpty = true := by rw [hc, List.drop_length]; rfl
      by_cases h1 : pos = 1
      · subst h1
        have hae : (ws rAux).isEmpty = true := by
          rw [ha]; simp only [Nat.sub_self, Nat.sub_zero, List.drop_length]; rfl
        have hstep : evalSPGenNode w ws bs ((lsSimMachine M c d).nodes (.inLeft1 q')) =
            .inr (ws, Function.update bs bAtLeft true, .afterIn q') := by
          dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode]
          rw [hempC, hae, eval_setB, eval_idW, eval_idB]
          rfl
        refine ⟨1, ws, Function.update bs bAtLeft true, ?_, ?_, fun kb hkb => ?_,
          fun hgt => absurd hgt (by omega), fun _ _ => rfl⟩
        · dsimp only [runSPGenFrom]; rw [hstep]
        · rw [Function.update_self]; rfl
        · exact Function.update_of_ne hkb _ _
      · have hgt : 1 < pos := by omega
        have hneA : (ws rAux).isEmpty = false := by
          rw [ha]; simp only [List.isEmpty_eq_false_iff, ne_eq, List.drop_eq_nil_iff]; omega
        let ws1 := Function.update (Function.update ws rRes w) rCompl (ws rAux).tail
        have hstep : evalSPGenNode w ws bs ((lsSimMachine M c d).nodes (.inLeft1 q')) =
            .inr (ws1, bs, .inLeft2 q') := by
          dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode, ws1]
          rw [hempC, hneA, eval_setW, eval_setW, eval_idW]
          rfl
        have hws1C : ws1 rCompl = w.drop (w.length - (pos - 1) + 1) := by
          dsimp only [ws1]; rw [Function.update_self, ha, List.tail_drop]
        have hws1R : ws1 rRes = w.drop 0 := by
          dsimp only [ws1]
          rw [Function.update_of_ne scratch_ne.2.2.symm, Function.update_self, List.drop_zero]
        obtain ⟨t2, ws', hrun2, hptr, hrest2⟩ :=
          ls_run_inLeft2 M c d w q' (w.length - (w.length - (pos - 1) + 1)) ws1 bs
            (w.length - (pos - 1) + 1) 0 hws1C hws1R (by omega) (by omega) rfl
        refine ⟨t2 + 1, ws', bs, ?_, ?_, fun _ _ => rfl, fun _ => ?_, fun isR i => ?_⟩
        · rw [Nat.add_comm t2 1, runSPGenFrom_add]
          have h1step : runSPGenFrom (lsSimMachine M c d) w 1 (ws, bs, .inLeft1 q') =
              .inr (ws1, bs, .inLeft2 q') := by
            dsimp only [runSPGenFrom]; rw [hstep]
          rw [h1step]; exact hrun2
        · rw [hAtL]; have hne0 : pos - 1 ≠ 0 := by omega
          simp [hne0]
        · rw [hptr]; congr 1; omega
        · have hd := rDig_ne_scratch isR i
          rw [hrest2 (rDig isR i) hd.1 hd.2.2.1 hd.2.2.2]
          dsimp only [ws1]
          rw [Function.update_of_ne hd.2.2.1, Function.update_of_ne hd.2.2.2]
  | succ k' ih =>
      intro ws bs pos hAtL hpos1 hposn ha hc hk
      have hneC : (ws rCompl).isEmpty = false := by
        rw [hc]; simp only [List.isEmpty_eq_false_iff, ne_eq, List.drop_eq_nil_iff]; omega
      let ws1 := Function.update (Function.update ws rCompl (ws rCompl).tail) rAux (ws rAux).tail
      have hstep : evalSPGenNode w ws bs ((lsSimMachine M c d).nodes (.inLeft1 q')) =
          .inr (ws1, bs, .inLeft1 q') := by
        dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode, ws1]
        rw [hneC]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [eval_setW, eval_setW, eval_idW]
        rfl
      have hws1A : ws1 rAux = w.drop (w.length - (pos - 1) - k') := by
        dsimp only [ws1]
        rw [Function.update_self, ha, List.tail_drop]
        congr 1; omega
      have hws1C : ws1 rCompl = w.drop (w.length - k') := by
        dsimp only [ws1]
        rw [Function.update_of_ne scratch_ne.2.1.1.symm, Function.update_self, hc, List.tail_drop]
        congr 1; omega
      obtain ⟨t', ws', bs', hrun, hAtL', hbk, hptr, hdig⟩ :=
        ih ws1 bs pos hAtL hpos1 hposn hws1A hws1C (by omega)
      refine ⟨t' + 1, ws', bs', ?_, hAtL', hbk, hptr, fun isR i => ?_⟩
      · rw [Nat.add_comm t' 1, runSPGenFrom_add]
        have h1step : runSPGenFrom (lsSimMachine M c d) w 1 (ws, bs, .inLeft1 q') =
            .inr (ws1, bs, .inLeft1 q') := by
          dsimp only [runSPGenFrom]; rw [hstep]
        rw [h1step]; exact hrun
      · rw [hdig isR i]
        have hd := rDig_ne_scratch isR i
        dsimp only [ws1]
        rw [Function.update_of_ne hd.2.1, Function.update_of_ne hd.2.2.1]

private def mul4Measure (aux : Word) (sub : Fin 5) (compl : Word) : Nat :=
  2 * (5 * aux.length + sub.1) + (if compl.isEmpty then 1 else 0)

private theorem ls_run_mul4_digit (M : LogSpaceProg) (c d : Nat) (w : Word) (hn : 4 ≤ w.length)
    (q' : Fin M.numStates) (isR : Bool) (i : Fin (4 * c + d + 1)) (target : Nat)
    (htarget : target ≤ 4 * w.length) :
    ∀ (m : Nat) (ws : Fin (lsR (4 * c + d + 1)) → Word) (bs : Fin lsB → Bool)
      (nc sub : Fin 5) (rComplVal : Nat),
      rComplVal ≤ w.length →
      ws rCompl = w.drop rComplVal →
      nc.1 * w.length + rComplVal + (4 * (ws rAux).length + sub.1) = target →
      mul4Measure (ws rAux) sub (ws rCompl) ≤ m →
      ∃ (t : Nat) (ws' : Fin (lsR (4 * c + d + 1)) → Word) (nc' : Fin 5) (rem : Nat),
        runSPGenFrom (lsSimMachine M c d) w t (ws, bs, .mul4Step q' isR i nc sub) =
          .inr (ws', bs, .mul4Compl q' isR i nc') ∧
        rem < w.length ∧
        ws' rCompl = w.drop rem ∧
        ws' rRes = w ∧
        nc'.1 * w.length + rem = target ∧
        nc'.1 ≤ 4 ∧
        (∀ r, r ≠ rAux → r ≠ rCompl → r ≠ rRes → ws' r = ws r) := by
  intro m
  induction m with
  | zero =>
      intro ws bs nc sub rComplVal hrcle hrc heq hm
      have haux0 : (ws rAux).length = 0 := by
        dsimp only [mul4Measure] at hm; split_ifs at hm <;> omega
      have hsub0 : sub.1 = 0 := by
        dsimp only [mul4Measure] at hm; split_ifs at hm <;> omega
      have hneC : (ws rCompl).isEmpty = false := by
        dsimp only [mul4Measure] at hm
        split_ifs at hm with h
        · omega
        · exact Bool.eq_false_iff.mpr h
      have hempA : (ws rAux).isEmpty = true := List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp haux0)
      have hrclt : rComplVal < w.length := by
        rw [hrc] at hneC
        simp only [List.isEmpty_eq_false_iff, ne_eq, List.drop_eq_nil_iff] at hneC
        omega
      let ws1 := Function.update ws rRes w
      have hstep : evalSPGenNode w ws bs
          ((lsSimMachine M c d).nodes (.mul4Step q' isR i nc sub)) =
          .inr (ws1, bs, .mul4Compl q' isR i nc) := by
        dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode]
        rw [hneC]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hsb : sub.1 with
        | succ _ => exfalso; omega
        | zero =>
            dsimp only [evalSPGenNode]
            rw [hempA]
            simp only [↓reduceIte]
            rw [eval_setW, eval_idW]
            rfl
      refine ⟨1, ws1, nc, rComplVal, ?_, hrclt, ?_, ?_, ?_, by have := nc.isLt; omega,
        fun r _ _ hrr => Function.update_of_ne hrr _ _⟩
      · dsimp only [runSPGenFrom]; rw [hstep]
      · dsimp only [ws1]; rw [Function.update_of_ne scratch_ne.2.2, hrc]
      · dsimp only [ws1]; rw [Function.update_self]
      · rw [haux0, hsub0] at heq; simpa using heq
  | succ m' ih =>
      intro ws bs nc sub rComplVal hrcle hrc heq hm
      by_cases hCemp : (ws rCompl).isEmpty = true
      · have hrceq : rComplVal = w.length := by
          rw [hrc, List.isEmpty_iff, List.drop_eq_nil_iff] at hCemp; omega
        have hnc_le : nc.1 + 1 ≤ 4 := by
          have h1 : (nc.1 + 1) * w.length ≤ 4 * w.length := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          exact Nat.le_of_mul_le_mul_right h1 (by omega)
        let nc1 : Fin 5 := ⟨min (nc.1 + 1) 4, by omega⟩
        let ws1 := Function.update ws rCompl w
        have hstep : evalSPGenNode w ws bs
            ((lsSimMachine M c d).nodes (.mul4Step q' isR i nc sub)) =
            .inr (ws1, bs, .mul4Step q' isR i nc1 sub) := by
          dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode]
          rw [hCemp]
          simp only [↓reduceIte]
          rw [eval_setW, eval_idW]
          rfl
        have hm1 : mul4Measure (ws1 rAux) sub (ws1 rCompl) ≤ m' := by
          have hwne : w.isEmpty = false := by
            simp only [List.isEmpty_eq_false_iff, ne_eq, List.eq_nil_iff_length_eq_zero]; omega
          dsimp only [mul4Measure, ws1]
          rw [Function.update_of_ne scratch_ne.2.1.1, Function.update_self, hwne]
          dsimp only [mul4Measure] at hm
          rw [hCemp] at hm
          simp only [↓reduceIte, Bool.false_eq_true] at hm ⊢
          omega
        have hnc1_val : nc1.1 = nc.1 + 1 := Nat.min_eq_left hnc_le
        have heq1 : nc1.1 * w.length + 0 + (4 * (ws1 rAux).length + sub.1) = target := by
          dsimp only [ws1]
          rw [Function.update_of_ne scratch_ne.2.1.1, hnc1_val, Nat.add_mul, Nat.one_mul]
          omega
        obtain ⟨t', ws', nc', rem, hrun, hrlt, hC', hR', heq', hnc', hrest⟩ :=
          ih ws1 bs nc1 sub 0 (Nat.zero_le _)
            (by dsimp only [ws1]; rw [Function.update_self, List.drop_zero]) heq1 hm1
        refine ⟨t' + 1, ws', nc', rem, ?_, hrlt, hC', hR', heq', hnc', fun r hra hrc' hrr => ?_⟩
        · rw [Nat.add_comm t' 1, runSPGenFrom_add]
          have h1 : runSPGenFrom (lsSimMachine M c d) w 1 (ws, bs, .mul4Step q' isR i nc sub) =
              .inr (ws1, bs, .mul4Step q' isR i nc1 sub) := by
            dsimp only [runSPGenFrom]; rw [hstep]
          rw [h1]; exact hrun
        · rw [hrest r hra hrc' hrr]
          exact Function.update_of_ne hrc' _ _
      · have hCne : (ws rCompl).isEmpty = false := Bool.eq_false_iff.mpr hCemp
        have hrclt : rComplVal < w.length := by
          rw [hrc, List.isEmpty_eq_false_iff, ne_eq, List.drop_eq_nil_iff] at hCne; omega
        cases hsub : sub.1 with
        | succ k =>
            have hk4 : k ≤ 4 := by have := sub.isLt; omega
            let sub1 : Fin 5 := ⟨min k 4, by omega⟩
            let ws1 := Function.update ws rCompl (ws rCompl).tail
            have hstep : evalSPGenNode w ws bs
                ((lsSimMachine M c d).nodes (.mul4Step q' isR i nc sub)) =
                .inr (ws1, bs, .mul4Step q' isR i nc sub1) := by
              dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode]
              rw [hCne]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hsub]
              dsimp only [evalSPGenNode]
              rw [eval_setW, eval_idW]
              rfl
            have hm1 : mul4Measure (ws1 rAux) sub1 (ws1 rCompl) ≤ m' := by
              dsimp only [mul4Measure, ws1]
              rw [Function.update_of_ne scratch_ne.2.1.1]
              dsimp only [mul4Measure] at hm
              rw [hCne] at hm
              simp only [Bool.false_eq_true, ↓reduceIte] at hm
              have hs1 : sub1.1 = k := Nat.min_eq_left hk4
              split_ifs <;> omega
            have hws1C : ws1 rCompl = w.drop (rComplVal + 1) := by
              dsimp only [ws1]; rw [Function.update_self, hrc, List.tail_drop]
            have heq1 : nc.1 * w.length + (rComplVal + 1) +
                (4 * (ws1 rAux).length + sub1.1) = target := by
              have hs1 : sub1.1 = k := Nat.min_eq_left hk4
              dsimp only [ws1]
              rw [Function.update_of_ne scratch_ne.2.1.1, hs1]
              omega
            obtain ⟨t', ws', nc', rem, hrun, hrlt, hC', hR', heq', hnc', hrest⟩ :=
              ih ws1 bs nc sub1 (rComplVal + 1) (by omega) hws1C heq1 hm1
            refine ⟨t' + 1, ws', nc', rem, ?_, hrlt, hC', hR', heq', hnc',
              fun r hra hrc' hrr => ?_⟩
            · rw [Nat.add_comm t' 1, runSPGenFrom_add]
              have h1 : runSPGenFrom (lsSimMachine M c d) w 1
                  (ws, bs, .mul4Step q' isR i nc sub) =
                  .inr (ws1, bs, .mul4Step q' isR i nc sub1) := by
                dsimp only [runSPGenFrom]; rw [hstep]
              rw [h1]; exact hrun
            · rw [hrest r hra hrc' hrr]
              exact Function.update_of_ne hrc' _ _
        | zero =>
            by_cases hAemp : (ws rAux).isEmpty = true
            · have haux0 : (ws rAux).length = 0 := List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp hAemp)
              let ws1 := Function.update ws rRes w
              have hstep : evalSPGenNode w ws bs
                  ((lsSimMachine M c d).nodes (.mul4Step q' isR i nc sub)) =
                  .inr (ws1, bs, .mul4Compl q' isR i nc) := by
                dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode]
                rw [hCne]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hsub]
                dsimp only [evalSPGenNode]
                rw [hAemp]
                simp only [↓reduceIte]
                rw [eval_setW, eval_idW]
                rfl
              refine ⟨1, ws1, nc, rComplVal, ?_, hrclt, ?_, ?_, ?_, by have := nc.isLt; omega,
                fun r _ _ hrr => Function.update_of_ne hrr _ _⟩
              · dsimp only [runSPGenFrom]; rw [hstep]
              · dsimp only [ws1]; rw [Function.update_of_ne scratch_ne.2.2, hrc]
              · dsimp only [ws1]; rw [Function.update_self]
              · rw [haux0, hsub] at heq; simpa using heq
            · have hAne : (ws rAux).isEmpty = false := Bool.eq_false_iff.mpr hAemp
              have hAlen : 1 ≤ (ws rAux).length := by
                rw [List.isEmpty_eq_false_iff] at hAne
                exact List.length_pos_of_ne_nil hAne
              let ws1 := Function.update ws rAux (ws rAux).tail
              have hstep : evalSPGenNode w ws bs
                  ((lsSimMachine M c d).nodes (.mul4Step q' isR i nc sub)) =
                  .inr (ws1, bs, .mul4Step q' isR i nc ⟨4, by decide⟩) := by
                dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode]
                rw [hCne]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hsub]
                dsimp only [evalSPGenNode]
                rw [hAne]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [eval_setW, eval_idW]
                rfl
              have hm1 : mul4Measure (ws1 rAux) ⟨4, by decide⟩ (ws1 rCompl) ≤ m' := by
                dsimp only [mul4Measure, ws1]
                rw [Function.update_self, Function.update_of_ne scratch_ne.2.1.1.symm, hCne,
                  List.length_tail]
                dsimp only [mul4Measure] at hm
                rw [hCne, hsub] at hm
                simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
                omega
              have heq1 : nc.1 * w.length + rComplVal +
                  (4 * (ws1 rAux).length + 4) = target := by
                dsimp only [ws1]
                rw [Function.update_self, List.length_tail]
                omega
              obtain ⟨t', ws', nc', rem, hrun, hrlt, hC', hR', heq', hnc', hrest⟩ :=
                ih ws1 bs nc ⟨4, by decide⟩ rComplVal hrcle
                  (by dsimp only [ws1]; rw [Function.update_of_ne scratch_ne.2.1.1.symm, hrc]) heq1 hm1
              refine ⟨t' + 1, ws', nc', rem, ?_, hrlt, hC', hR', heq', hnc',
                fun r hra hrc' hrr => ?_⟩
              · rw [Nat.add_comm t' 1, runSPGenFrom_add]
                have h1 : runSPGenFrom (lsSimMachine M c d) w 1
                    (ws, bs, .mul4Step q' isR i nc sub) =
                    .inr (ws1, bs, .mul4Step q' isR i nc ⟨4, by decide⟩) := by
                  dsimp only [runSPGenFrom]; rw [hstep]
                rw [h1]; exact hrun
              · rw [hrest r hra hrc' hrr]
                exact Function.update_of_ne hra _ _

private theorem ls_run_mul4_loop (M : LogSpaceProg) (c d : Nat) (w : Word) (hn : 4 ≤ w.length)
    (q' : Fin M.numStates) (isR : Bool) (d₀ : Fin (4 * c + d + 1) → Nat) (c₀ : Nat)
    (hbd : 4 * evalBaseN w.length (4 * c + d + 1) d₀ + c₀ < w.length ^ (4 * c + d + 1)) :
    ∀ (rem : Nat) (idx : Nat) (hidx : idx < 4 * c + d + 1),
      rem = (4 * c + d + 1) - idx →
      ∀ (ws : Fin (lsR (4 * c + d + 1)) → Word) (bs : Fin lsB → Bool) (carry : Fin 5),
        ws rAux = ws (rDig isR ⟨idx, hidx⟩) →
        ws rCompl = w →
        (∀ j : Fin (4 * c + d + 1), (ws (rDig isR j)).length < w.length) →
        (∀ j : Fin (4 * c + d + 1), idx ≤ j.1 → (ws (rDig isR j)).length = d₀ j) →
        carry.1 ≤ 4 →
        evalBaseNPrefix w.length (4 * c + d + 1) (fun j => (ws (rDig isR j)).length) idx
            (Nat.le_of_lt hidx) +
          carry.1 * w.length ^ idx +
          4 * w.length ^ idx * evalBaseNSuffix w.length (4 * c + d + 1) d₀ idx =
            4 * evalBaseN w.length (4 * c + d + 1) d₀ + c₀ →
        ∃ (t : Nat) (ws' : Fin (lsR (4 * c + d + 1)) → Word),
          runSPGenFrom (lsSimMachine M c d) w t
              (ws, bs, .mul4Step q' isR ⟨idx, hidx⟩ ⟨0, by decide⟩ carry) =
            .inr (ws', bs, .div4Step q' (!isR) ⟨4 * c + d, Nat.lt_succ_self _⟩
              ⟨0, by decide⟩ ⟨0, by decide⟩) ∧
          ws' rAux = ws' (rDig (!isR) ⟨4 * c + d, Nat.lt_succ_self _⟩) ∧
          ws' rCompl = w ∧
          ws' rRes = w ∧
          ws' rInPtr = ws rInPtr ∧
          (∀ j : Fin (4 * c + d + 1), (ws' (rDig isR j)).length < w.length) ∧
          evalBaseN w.length (4 * c + d + 1) (fun j => (ws' (rDig isR j)).length) =
            4 * evalBaseN w.length (4 * c + d + 1) d₀ + c₀ ∧
          (∀ j : Fin (4 * c + d + 1), ws' (rDig (!isR) j) = ws (rDig (!isR) j)) := by
  intro rem
  induction rem with
  | zero => intro _ hidx hrem; exfalso; omega
  | succ rem' ih =>
      intro idx hidx hrem ws bs carry hA hC hdigLt hdigEq hc4 hinv
      let i : Fin (4 * c + d + 1) := ⟨idx, hidx⟩
      have hAi : (ws rAux).length = d₀ i := by rw [hA]; exact hdigEq i le_rfl
      have hdiLt : (ws rAux).length < w.length := by rw [hA]; exact hdigLt i
      have htarg : 4 * (ws rAux).length + carry.1 ≤ 4 * w.length := by omega
      obtain ⟨t₁, ws1, nc', remVal, hrun1, hremLt, hC1, hR1, heq1, hnc4, hrest1⟩ :=
        ls_run_mul4_digit M c d w hn q' isR i (4 * (ws rAux).length + carry.1) htarg
          (mul4Measure (ws rAux) carry (ws rCompl)) ws bs ⟨0, by decide⟩ carry 0
          (Nat.zero_le _) (by rw [hC, List.drop_zero]) (by simp) le_rfl
      have hc1_drop : ws1 rCompl = w.drop remVal := hC1
      have hr1_drop : ws1 rRes = w.drop 0 := by rw [hR1, List.drop_zero]
      obtain ⟨ws2, hrun2, hC2, hR2, hrest2⟩ :=
        ls_run_compl M c d w q' isR i nc' (w.length - remVal) ws1 bs remVal 0
          hc1_drop hr1_drop (Nat.le_of_lt hremLt) (by omega) rfl
      have hR2_len : (ws2 rRes).length = remVal := by
        rw [hR2, List.length_drop]; omega
      let ws3Base := Function.update ws2 (rDig isR i) (ws2 rRes)
      have hdig2 : ∀ isR' j, ws2 (rDig isR' j) = ws (rDig isR' j) := by
        intro isR' j
        have hd := rDig_ne_scratch isR' j
        rw [hrest2 _ hd.2.2.1 hd.2.2.2, hrest1 _ hd.2.1 hd.2.2.1 hd.2.2.2]
      have hdig3_other : ∀ j, ws3Base (rDig (!isR) j) = ws (rDig (!isR) j) := by
        intro j
        have hne : rDig (!isR) j ≠ rDig isR i := rDig_ne_of_ne (Or.inl (by cases isR <;> decide))
        dsimp only [ws3Base]
        rw [Function.update_of_ne hne, hdig2]
      have hdig3_lt : ∀ j, (ws3Base (rDig isR j)).length < w.length := by
        intro j
        by_cases hj : j = i
        · subst hj; dsimp only [ws3Base]; rw [Function.update_self, hR2_len]; exact hremLt
        · dsimp only [ws3Base]
          rw [Function.update_of_ne (rDig_ne_of_ne (Or.inr hj)), hdig2]
          exact hdigLt j
      have hin3 : ws3Base rInPtr = ws rInPtr := by
        have hdi := (rDig_ne_scratch isR i).1.symm
        have hi := (scratch_ne (D := 4 * c + d + 1)).1
        dsimp only [ws3Base]
        rw [Function.update_of_ne hdi, hrest2 _ hi.2.1 hi.2.2, hrest1 _ hi.1 hi.2.1 hi.2.2]
      have hpref_next : evalBaseNPrefix w.length (4 * c + d + 1)
          (fun j => (ws3Base (rDig isR j)).length) (idx + 1) (by omega) =
          evalBaseNPrefix w.length (4 * c + d + 1) (fun j => (ws (rDig isR j)).length) idx
            (Nat.le_of_lt hidx) + remVal * w.length ^ idx := by
        dsimp only [evalBaseNPrefix]
        have hcongr : evalBaseNPrefix w.length (4 * c + d + 1)
            (fun j => (ws3Base (rDig isR j)).length) idx (Nat.le_of_lt hidx) =
            evalBaseNPrefix w.length (4 * c + d + 1)
              (fun j => (ws (rDig isR j)).length) idx (Nat.le_of_lt hidx) := by
          refine evalBaseNPrefix_congr idx (Nat.le_of_lt hidx) fun j hj => ?_
          have hji : j ≠ i := Fin.ne_of_val_ne (Nat.ne_of_lt hj)
          dsimp only [ws3Base]
          rw [Function.update_of_ne (rDig_ne_of_ne (Or.inr hji)), hdig2]
        rw [hcongr]
        have hself : (ws3Base (rDig isR ⟨idx, hidx⟩)).length = remVal := by
          change (ws3Base (rDig isR i)).length = remVal
          dsimp only [ws3Base]; rw [Function.update_self, hR2_len]
        rw [hself]
      have hsuf_step := evalBaseNSuffix_step w.length (4 * c + d + 1) d₀ hidx
      have hinv_next : evalBaseNPrefix w.length (4 * c + d + 1)
          (fun j => (ws3Base (rDig isR j)).length) (idx + 1) (by omega) +
          nc'.1 * w.length ^ (idx + 1) +
          4 * w.length ^ (idx + 1) * evalBaseNSuffix w.length (4 * c + d + 1) d₀ (idx + 1) =
          4 * evalBaseN w.length (4 * c + d + 1) d₀ + c₀ := by
        rw [hpref_next, ← hinv, hsuf_step, Nat.pow_succ]
        have hrem_eq : nc'.1 * w.length + remVal = 4 * d₀ i + carry.1 := by
          rw [← hAi]; simpa using heq1
        calc evalBaseNPrefix w.length (4 * c + d + 1) (fun j => (ws (rDig isR j)).length) idx
              (Nat.le_of_lt hidx) + remVal * w.length ^ idx +
              nc'.1 * (w.length ^ idx * w.length) +
              4 * (w.length ^ idx * w.length) * evalBaseNSuffix w.length (4 * c + d + 1) d₀ (idx + 1)
            = evalBaseNPrefix w.length (4 * c + d + 1) (fun j => (ws (rDig isR j)).length) idx
                (Nat.le_of_lt hidx) + (nc'.1 * w.length + remVal) * w.length ^ idx +
                4 * w.length ^ idx * (w.length * evalBaseNSuffix w.length (4 * c + d + 1) d₀ (idx + 1)) := by
              ring
          _ = evalBaseNPrefix w.length (4 * c + d + 1) (fun j => (ws (rDig isR j)).length) idx
                (Nat.le_of_lt hidx) + (4 * d₀ i + carry.1) * w.length ^ idx +
                4 * w.length ^ idx * (w.length * evalBaseNSuffix w.length (4 * c + d + 1) d₀ (idx + 1)) := by
              rw [hrem_eq]
          _ = evalBaseNPrefix w.length (4 * c + d + 1) (fun j => (ws (rDig isR j)).length) idx
                (Nat.le_of_lt hidx) + carry.1 * w.length ^ idx +
                4 * w.length ^ idx * (d₀ ⟨idx, hidx⟩ +
                  w.length * evalBaseNSuffix w.length (4 * c + d + 1) d₀ (idx + 1)) := by
              ring
      by_cases hlast : idx + 1 < 4 * c + d + 1
      · let nxtIdx : Fin (4 * c + d + 1) := ⟨idx + 1, hlast⟩
        have hws2_nxt : ws3Base (rDig isR nxtIdx) = ws2 (rDig isR nxtIdx) := by
          have hne : nxtIdx ≠ i := Fin.ne_of_val_ne (by dsimp [i, nxtIdx]; omega)
          dsimp only [ws3Base]
          exact Function.update_of_ne (rDig_ne_of_ne (Or.inr hne)) _ _
        let ws3 := Function.update (Function.update ws3Base rCompl w) rAux (ws2 (rDig isR nxtIdx))
        have hempC : (ws2 rCompl).isEmpty = true := by rw [hC2]; rfl
        have hstep3 : evalSPGenNode w ws2 bs
            ((lsSimMachine M c d).nodes (.mul4Compl q' isR i nc')) =
            .inr (ws3, bs, .mul4Step q' isR nxtIdx ⟨0, by decide⟩ nc') := by
          dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode, i]
          rw [hempC]
          simp only [↓reduceIte, hlast, ↓reduceDIte]
          dsimp only [evalSPGenNode]
          rw [eval_setW, eval_setW, eval_setW, eval_idW]
          rfl
        have hws3A : ws3 rAux = ws3 (rDig isR nxtIdx) := by
          have hne := (rDig_ne_scratch isR nxtIdx).2.1
          dsimp only [ws3]
          rw [Function.update_self, Function.update_of_ne hne,
            Function.update_of_ne (rDig_ne_scratch isR nxtIdx).2.2.1, hws2_nxt]
        have hws3C : ws3 rCompl = w := by
          dsimp only [ws3]
          rw [Function.update_of_ne scratch_ne.2.1.1.symm, Function.update_self]
        have hdig3_eq_fn : ∀ j, ws3 (rDig isR j) = ws3Base (rDig isR j) := by
          intro j
          have hd := rDig_ne_scratch isR j
          dsimp only [ws3]
          rw [Function.update_of_ne hd.2.1, Function.update_of_ne hd.2.2.1]
        have hdig3_other' : ∀ j, ws3 (rDig (!isR) j) = ws (rDig (!isR) j) := by
          intro j
          have hd := rDig_ne_scratch (!isR) j
          dsimp only [ws3]
          rw [Function.update_of_ne hd.2.1, Function.update_of_ne hd.2.2.1, hdig3_other]
        have hdig3_lt' : ∀ j, (ws3 (rDig isR j)).length < w.length := by
          intro j; rw [hdig3_eq_fn]; exact hdig3_lt j
        have hdig3_hi : ∀ j : Fin (4 * c + d + 1), idx + 1 ≤ j.1 → (ws3 (rDig isR j)).length = d₀ j := by
          intro j hj
          have hne : j ≠ i := Fin.ne_of_val_ne (by dsimp [i]; omega)
          rw [hdig3_eq_fn]
          dsimp only [ws3Base]
          rw [Function.update_of_ne (rDig_ne_of_ne (Or.inr hne)), hdig2]
          exact hdigEq j (by omega)
        have hinv3 : evalBaseNPrefix w.length (4 * c + d + 1)
            (fun j => (ws3 (rDig isR j)).length) (idx + 1) (Nat.le_of_lt hlast) +
            nc'.1 * w.length ^ (idx + 1) +
            4 * w.length ^ (idx + 1) * evalBaseNSuffix w.length (4 * c + d + 1) d₀ (idx + 1) =
            4 * evalBaseN w.length (4 * c + d + 1) d₀ + c₀ := by
          have hc : evalBaseNPrefix w.length (4 * c + d + 1) (fun j => (ws3 (rDig isR j)).length)
              (idx + 1) (Nat.le_of_lt hlast) =
              evalBaseNPrefix w.length (4 * c + d + 1) (fun j => (ws3Base (rDig isR j)).length)
                (idx + 1) (by omega) :=
            evalBaseNPrefix_congr _ _ fun j _ => by rw [hdig3_eq_fn]
          rw [hc]; exact hinv_next
        obtain ⟨t₃, ws', hrun3, hA', hC', hR', hIn', hlt', heval', hoth'⟩ :=
          ih (idx + 1) hlast (by omega) ws3 bs nc' hws3A hws3C hdig3_lt' hdig3_hi hnc4 hinv3
        refine ⟨t₁ + (w.length - remVal) + 1 + t₃, ws', ?_, hA', hC', hR', ?_, hlt', heval', ?_⟩
        · rw [Nat.add_assoc (t₁ + (w.length - remVal)) 1 t₃,
            Nat.add_assoc t₁ (w.length - remVal) (1 + t₃), runSPGenFrom_add, hrun1]
          dsimp only
          rw [runSPGenFrom_add, hrun2]
          dsimp only
          rw [runSPGenFrom_add]
          have h1 : runSPGenFrom (lsSimMachine M c d) w 1 (ws2, bs, .mul4Compl q' isR i nc') =
              .inr (ws3, bs, .mul4Step q' isR nxtIdx ⟨0, by decide⟩ nc') := by
            dsimp only [runSPGenFrom]; rw [hstep3]
          rw [h1]; exact hrun3
        · rw [hIn']
          have hi := (scratch_ne (D := 4 * c + d + 1)).1
          dsimp only [ws3]
          rw [Function.update_of_ne hi.1, Function.update_of_ne hi.2.1, hin3]
        · intro j; rw [hoth' j, hdig3_other' j]
      · have hidx_eq : idx + 1 = 4 * c + d + 1 := by omega
        let lastI : Fin (4 * c + d + 1) := ⟨4 * c + d, Nat.lt_succ_self _⟩
        have hws2_last : ws3Base (rDig (!isR) lastI) = ws2 (rDig (!isR) lastI) := by
          have hne : rDig (!isR) lastI ≠ rDig isR i :=
            rDig_ne_of_ne (Or.inl (by cases isR <;> decide))
          dsimp only [ws3Base]
          exact Function.update_of_ne hne _ _
        let ws3 := Function.update (Function.update (Function.update ws3Base rRes w) rCompl w) rAux
          (ws2 (rDig (!isR) lastI))
        have hempC : (ws2 rCompl).isEmpty = true := by rw [hC2]; rfl
        have hnot : ¬ idx + 1 < 4 * c + d + 1 := hlast
        have hstep3 : evalSPGenNode w ws2 bs
            ((lsSimMachine M c d).nodes (.mul4Compl q' isR i nc')) =
            .inr (ws3, bs, .div4Step q' (!isR) lastI ⟨0, by decide⟩ ⟨0, by decide⟩) := by
          dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode, i]
          rw [hempC]
          simp only [↓reduceIte, hnot, ↓reduceDIte]
          dsimp only [evalSPGenNode]
          rw [eval_setW, eval_setW, eval_setW, eval_setW, eval_idW]
          rfl
        have hws3_dig : ∀ isR' j, ws3 (rDig isR' j) = ws3Base (rDig isR' j) := by
          intro isR' j
          have hd := rDig_ne_scratch isR' j
          dsimp only [ws3]
          rw [Function.update_of_ne hd.2.1, Function.update_of_ne hd.2.2.1, Function.update_of_ne hd.2.2.2]
        have heval3 : evalBaseN w.length (4 * c + d + 1) (fun j => (ws3 (rDig isR j)).length) =
            4 * evalBaseN w.length (4 * c + d + 1) d₀ + c₀ := by
          have hsuf0 : evalBaseNSuffix w.length (4 * c + d + 1) d₀ (idx + 1) = 0 :=
            evalBaseNSuffix_ge _ _ _ (by omega)
          have hinv' : evalBaseN w.length (4 * c + d + 1) (fun j => (ws3Base (rDig isR j)).length) +
              nc'.1 * w.length ^ (4 * c + d + 1) =
              4 * evalBaseN w.length (4 * c + d + 1) d₀ + c₀ := by
            have hpeq : evalBaseNPrefix w.length (4 * c + d + 1)
                (fun j => (ws3Base (rDig isR j)).length) (idx + 1) (by omega) =
                evalBaseN w.length (4 * c + d + 1) (fun j => (ws3Base (rDig isR j)).length) := by
              have hcast : ∀ {a b : Nat} (_ : a = b) (ha : a ≤ 4 * c + d + 1)
                  (hb : b ≤ 4 * c + d + 1),
                  evalBaseNPrefix w.length (4 * c + d + 1)
                    (fun j => (ws3Base (rDig isR j)).length) a ha =
                  evalBaseNPrefix w.length (4 * c + d + 1)
                    (fun j => (ws3Base (rDig isR j)).length) b hb := by
                intro a b hab _ _; subst hab; rfl
              rw [hcast hidx_eq (by omega) le_rfl, evalBaseNPrefix_eq_evalBaseN]
            rw [hsuf0, Nat.mul_zero, Nat.add_zero, hpeq] at hinv_next
            rw [hidx_eq] at hinv_next
            exact hinv_next
          have hnc0 : nc'.1 = 0 := by
            by_contra hnz
            have h1 : 1 ≤ nc'.1 := Nat.pos_of_ne_zero hnz
            have hpow : w.length ^ (4 * c + d + 1) ≤ nc'.1 * w.length ^ (4 * c + d + 1) :=
              Nat.le_mul_of_pos_left _ h1
            omega
          rw [hnc0, Nat.zero_mul, Nat.add_zero] at hinv'
          have hc : (fun j => (ws3 (rDig isR j)).length) = (fun j => (ws3Base (rDig isR j)).length) := by
            funext j; rw [hws3_dig]
          rw [hc]; exact hinv'
        refine ⟨t₁ + (w.length - remVal) + 1, ws3, ?_, ?_, ?_, ?_, ?_, ?_, heval3, ?_⟩
        · rw [Nat.add_assoc t₁ (w.length - remVal) 1, runSPGenFrom_add, hrun1]
          dsimp only
          rw [runSPGenFrom_add, hrun2]
          dsimp only [runSPGenFrom]; rw [hstep3]
        · rw [hws3_dig (!isR) ⟨4 * c + d, Nat.lt_succ_self _⟩]
          dsimp only [ws3]
          rw [Function.update_self]
          exact hws2_last.symm
        · dsimp only [ws3]
          rw [Function.update_of_ne scratch_ne.2.1.1.symm, Function.update_self]
        · dsimp only [ws3]
          rw [Function.update_of_ne scratch_ne.2.1.2.symm,
            Function.update_of_ne scratch_ne.2.2.symm, Function.update_self]
        · have hi := (scratch_ne (D := 4 * c + d + 1)).1
          dsimp only [ws3]
          rw [Function.update_of_ne hi.1, Function.update_of_ne hi.2.1,
            Function.update_of_ne hi.2.2, hin3]
        · intro j; rw [hws3_dig]; exact hdig3_lt j
        · intro j; rw [hws3_dig]; exact hdig3_other j

private def div4Measure (n : Nat) (remCtr : Fin 4) (res aux : Word) : Nat :=
  match remCtr.1 with
  | 0 => aux.length
  | k + 1 => k * (n + 1) + res.length + 1 + aux.length

private theorem div4Measure_zero {n : Nat} {remCtr : Fin 4} (h : remCtr.1 = 0)
    (res aux : Word) : div4Measure n remCtr res aux = aux.length := by
  simp [div4Measure, h]

private theorem div4Measure_succ {n k : Nat} {remCtr : Fin 4} (h : remCtr.1 = k + 1)
    (res aux : Word) : div4Measure n remCtr res aux = k * (n + 1) + res.length + 1 + aux.length := by
  simp [div4Measure, h]

private def div4RemVal (n : Nat) (remCtr : Fin 4) (res aux : Word) : Nat :=
  match remCtr.1 with
  | 0 => aux.length
  | k + 1 => k * n + res.length + aux.length

private theorem div4RemVal_zero {n : Nat} {remCtr : Fin 4} (h : remCtr.1 = 0)
    (res aux : Word) : div4RemVal n remCtr res aux = aux.length := by
  simp [div4RemVal, h]

private theorem div4RemVal_succ {n k : Nat} {remCtr : Fin 4} (h : remCtr.1 = k + 1)
    (res aux : Word) : div4RemVal n remCtr res aux = k * n + res.length + aux.length := by
  simp [div4RemVal, h]

private theorem ls_run_div4_digit (M : LogSpaceProg) (c d : Nat) (w : Word)
    (q' : Fin M.numStates) (isR : Bool) (i : Fin (4 * c + d + 1)) (target : Nat)
    (htarget : target < 4 * w.length) :
    ∀ (m : Nat) (ws : Fin (lsR (4 * c + d + 1)) → Word) (bs : Fin lsB → Bool)
      (remCtr mod4 : Fin 4) (rComplVal : Nat),
      rComplVal ≤ w.length →
      ws rCompl = w.drop rComplVal →
      (ws rRes).length ≤ w.length →
      4 * rComplVal + mod4.1 + div4RemVal w.length remCtr (ws rRes) (ws rAux) = target →
      div4Measure w.length remCtr (ws rRes) (ws rAux) ≤ m →
      ∃ (t : Nat) (ws' : Fin (lsR (4 * c + d + 1)) → Word) (mod4' : Fin 4) (qVal : Nat),
        runSPGenFrom (lsSimMachine M c d) w t (ws, bs, .div4Step q' isR i remCtr mod4) =
          .inr (ws', bs, .div4Compl q' isR i mod4') ∧
        qVal < w.length ∧
        ws' rCompl = w.drop qVal ∧
        ws' rRes = w ∧
        4 * qVal + mod4'.1 = target ∧
        (∀ r, r ≠ rAux → r ≠ rCompl → r ≠ rRes → ws' r = ws r) := by
  intro m
  induction m with
  | zero =>
      intro ws bs remCtr mod4 rComplVal hrcle hrc hresle heq hm
      have hrem0 : remCtr.1 = 0 := by
        cases hrv : remCtr.1 with
        | zero => rfl
        | succ k => rw [div4Measure_succ hrv] at hm; omega
      have haux0 : (ws rAux).length = 0 := by
        rw [div4Measure_zero hrem0] at hm; exact Nat.le_zero.mp hm
      have hempA : (ws rAux).isEmpty = true := List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp haux0)
      have hqlt : rComplVal < w.length := by
        rw [div4RemVal_zero hrem0, haux0] at heq; omega
      let ws1 := Function.update ws rRes w
      have hstep : evalSPGenNode w ws bs
          ((lsSimMachine M c d).nodes (.div4Step q' isR i remCtr mod4)) =
          .inr (ws1, bs, .div4Compl q' isR i mod4) := by
        dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode]
        rw [hrem0]
        dsimp only [evalSPGenNode]
        rw [hempA]
        simp only [↓reduceIte]
        rw [eval_setW, eval_idW]
        rfl
      refine ⟨1, ws1, mod4, rComplVal, ?_, hqlt, ?_, ?_, ?_,
        fun r _ _ hrr => Function.update_of_ne hrr _ _⟩
      · dsimp only [runSPGenFrom]; rw [hstep]
      · dsimp only [ws1]; rw [Function.update_of_ne scratch_ne.2.2, hrc]
      · dsimp only [ws1]; rw [Function.update_self]
      · rw [div4RemVal_zero hrem0, haux0] at heq; omega
  | succ m' ih =>
      intro ws bs remCtr mod4 rComplVal hrcle hrc hresle heq hm
      cases hrem : remCtr.1 with
      | succ k =>
          have hk3 : k ≤ 3 := by have := remCtr.isLt; omega
          by_cases hRemp : (ws rRes).isEmpty = true
          · have hres0 : (ws rRes).length = 0 := List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp hRemp)
            let rem1 : Fin 4 := ⟨min k 3, by omega⟩
            let ws1 := Function.update ws rRes w
            have hstep : evalSPGenNode w ws bs
                ((lsSimMachine M c d).nodes (.div4Step q' isR i remCtr mod4)) =
                .inr (ws1, bs, .div4Step q' isR i rem1 mod4) := by
              dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode]
              rw [hrem]
              dsimp only [evalSPGenNode]
              rw [hRemp]
              simp only [↓reduceIte]
              rw [eval_setW, eval_idW]
              rfl
            have hrem1_val : rem1.1 = k := Nat.min_eq_left hk3
            have hm1 : div4Measure w.length rem1 (ws1 rRes) (ws1 rAux) ≤ m' := by
              rw [div4Measure_succ hrem, hres0] at hm
              dsimp only [ws1]
              cases k with
              | zero =>
                  rw [div4Measure_zero hrem1_val, Function.update_of_ne scratch_ne.2.1.2]
                  omega
              | succ k' =>
                  rw [div4Measure_succ hrem1_val, Function.update_self,
                    Function.update_of_ne scratch_ne.2.1.2]
                  simp only [Nat.add_mul, Nat.one_mul] at hm ⊢
                  omega
            have heq1 : 4 * rComplVal + mod4.1 +
                div4RemVal w.length rem1 (ws1 rRes) (ws1 rAux) = target := by
              rw [div4RemVal_succ hrem, hres0] at heq
              dsimp only [ws1]
              cases k with
              | zero =>
                  rw [div4RemVal_zero hrem1_val, Function.update_of_ne scratch_ne.2.1.2]
                  omega
              | succ k' =>
                  rw [div4RemVal_succ hrem1_val, Function.update_self,
                    Function.update_of_ne scratch_ne.2.1.2]
                  simp only [Nat.add_mul, Nat.one_mul] at heq ⊢
                  omega
            obtain ⟨t', ws', mod4', qVal, hrun, hqlt, hC', hR', heq', hrest⟩ :=
              ih ws1 bs rem1 mod4 rComplVal hrcle
                (by dsimp only [ws1]; rw [Function.update_of_ne scratch_ne.2.2, hrc])
                (by dsimp only [ws1]; rw [Function.update_self]) heq1 hm1
            refine ⟨t' + 1, ws', mod4', qVal, ?_, hqlt, hC', hR', heq', fun r hra hrc' hrr => ?_⟩
            · rw [Nat.add_comm t' 1, runSPGenFrom_add]
              have h1 : runSPGenFrom (lsSimMachine M c d) w 1
                  (ws, bs, .div4Step q' isR i remCtr mod4) =
                  .inr (ws1, bs, .div4Step q' isR i rem1 mod4) := by
                dsimp only [runSPGenFrom]; rw [hstep]
              rw [h1]; exact hrun
            · rw [hrest r hra hrc' hrr]; exact Function.update_of_ne hrr _ _
          · have hRne : (ws rRes).isEmpty = false := Bool.eq_false_iff.mpr hRemp
            have hRlen : 1 ≤ (ws rRes).length := by
              rw [List.isEmpty_eq_false_iff] at hRne; exact List.length_pos_of_ne_nil hRne
            by_cases hm3 : mod4.1 = 3
            · have hrc_lt : rComplVal < w.length := by
                rw [div4RemVal_succ hrem, hm3] at heq; omega
              let ws1 := Function.update (Function.update ws rCompl (ws rCompl).tail) rRes (ws rRes).tail
              have hstep : evalSPGenNode w ws bs
                  ((lsSimMachine M c d).nodes (.div4Step q' isR i remCtr mod4)) =
                  .inr (ws1, bs, .div4Step q' isR i remCtr ⟨0, by decide⟩) := by
                dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode, ws1]
                rw [hrem]
                dsimp only [evalSPGenNode]
                rw [hRne]
                simp only [Bool.false_eq_true, ↓reduceIte, hm3, ↓reduceDIte]
                dsimp only [evalSPGenNode]
                rw [eval_setW, eval_setW, eval_idW]
                rfl
              have hm1 : div4Measure w.length remCtr (ws1 rRes) (ws1 rAux) ≤ m' := by
                rw [div4Measure_succ hrem] at hm ⊢
                dsimp only [ws1]
                rw [Function.update_self, Function.update_of_ne scratch_ne.2.1.2,
                  Function.update_of_ne scratch_ne.2.1.1, List.length_tail]
                omega
              have hws1C : ws1 rCompl = w.drop (rComplVal + 1) := by
                dsimp only [ws1]
                rw [Function.update_of_ne scratch_ne.2.2, Function.update_self, hrc, List.tail_drop]
              have heq1 : 4 * (rComplVal + 1) + 0 +
                  div4RemVal w.length remCtr (ws1 rRes) (ws1 rAux) = target := by
                rw [div4RemVal_succ hrem, hm3] at heq
                rw [div4RemVal_succ hrem]
                dsimp only [ws1]
                rw [Function.update_self, Function.update_of_ne scratch_ne.2.1.2,
                  Function.update_of_ne scratch_ne.2.1.1, List.length_tail]
                omega
              have hres1_le : (ws1 rRes).length ≤ w.length := by
                dsimp only [ws1]; rw [Function.update_self, List.length_tail]; omega
              obtain ⟨t', ws', mod4', qVal, hrun, hqlt, hC', hR', heq', hrest⟩ :=
                ih ws1 bs remCtr ⟨0, by decide⟩ (rComplVal + 1) (by omega) hws1C hres1_le heq1 hm1
              refine ⟨t' + 1, ws', mod4', qVal, ?_, hqlt, hC', hR', heq', fun r hra hrc' hrr => ?_⟩
              · rw [Nat.add_comm t' 1, runSPGenFrom_add]
                have h1 : runSPGenFrom (lsSimMachine M c d) w 1
                    (ws, bs, .div4Step q' isR i remCtr mod4) =
                    .inr (ws1, bs, .div4Step q' isR i remCtr ⟨0, by decide⟩) := by
                  dsimp only [runSPGenFrom]; rw [hstep]
                rw [h1]; exact hrun
              · rw [hrest r hra hrc' hrr]
                dsimp only [ws1]; rw [Function.update_of_ne hrr, Function.update_of_ne hrc']
            · have hm2 : mod4.1 + 1 ≤ 3 := by have := mod4.isLt; omega
              let mod1 : Fin 4 := ⟨min (mod4.1 + 1) 3, by omega⟩
              let ws1 := Function.update ws rRes (ws rRes).tail
              have hstep : evalSPGenNode w ws bs
                  ((lsSimMachine M c d).nodes (.div4Step q' isR i remCtr mod4)) =
                  .inr (ws1, bs, .div4Step q' isR i remCtr mod1) := by
                dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode, ws1]
                rw [hrem]
                dsimp only [evalSPGenNode]
                rw [hRne]
                simp only [Bool.false_eq_true, ↓reduceIte, hm3, ↓reduceDIte]
                dsimp only [evalSPGenNode]
                rw [eval_setW, eval_idW]
                rfl
              have hm1 : div4Measure w.length remCtr (ws1 rRes) (ws1 rAux) ≤ m' := by
                rw [div4Measure_succ hrem] at hm ⊢
                dsimp only [ws1]
                rw [Function.update_self, Function.update_of_ne scratch_ne.2.1.2, List.length_tail]
                omega
              have hmod1 : mod1.1 = mod4.1 + 1 := Nat.min_eq_left hm2
              have heq1 : 4 * rComplVal + mod1.1 +
                  div4RemVal w.length remCtr (ws1 rRes) (ws1 rAux) = target := by
                rw [div4RemVal_succ hrem] at heq ⊢
                dsimp only [ws1]
                rw [hmod1, Function.update_self, Function.update_of_ne scratch_ne.2.1.2,
                  List.length_tail]
                omega
              have hres1_le : (ws1 rRes).length ≤ w.length := by
                dsimp only [ws1]; rw [Function.update_self, List.length_tail]; omega
              obtain ⟨t', ws', mod4', qVal, hrun, hqlt, hC', hR', heq', hrest⟩ :=
                ih ws1 bs remCtr mod1 rComplVal hrcle
                  (by dsimp only [ws1]; rw [Function.update_of_ne scratch_ne.2.2, hrc])
                  hres1_le heq1 hm1
              refine ⟨t' + 1, ws', mod4', qVal, ?_, hqlt, hC', hR', heq', fun r hra hrc' hrr => ?_⟩
              · rw [Nat.add_comm t' 1, runSPGenFrom_add]
                have h1 : runSPGenFrom (lsSimMachine M c d) w 1
                    (ws, bs, .div4Step q' isR i remCtr mod4) =
                    .inr (ws1, bs, .div4Step q' isR i remCtr mod1) := by
                  dsimp only [runSPGenFrom]; rw [hstep]
                rw [h1]; exact hrun
              · rw [hrest r hra hrc' hrr]; exact Function.update_of_ne hrr _ _
      | zero =>
          by_cases hAemp : (ws rAux).isEmpty = true
          · have haux0 : (ws rAux).length = 0 := List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp hAemp)
            have hqlt : rComplVal < w.length := by
              rw [div4RemVal_zero hrem, haux0] at heq; omega
            let ws1 := Function.update ws rRes w
            have hstep : evalSPGenNode w ws bs
                ((lsSimMachine M c d).nodes (.div4Step q' isR i remCtr mod4)) =
                .inr (ws1, bs, .div4Compl q' isR i mod4) := by
              dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode]
              rw [hrem]
              dsimp only [evalSPGenNode]
              rw [hAemp]
              simp only [↓reduceIte]
              rw [eval_setW, eval_idW]
              rfl
            refine ⟨1, ws1, mod4, rComplVal, ?_, hqlt, ?_, ?_, ?_,
              fun r _ _ hrr => Function.update_of_ne hrr _ _⟩
            · dsimp only [runSPGenFrom]; rw [hstep]
            · dsimp only [ws1]; rw [Function.update_of_ne scratch_ne.2.2, hrc]
            · dsimp only [ws1]; rw [Function.update_self]
            · rw [div4RemVal_zero hrem, haux0] at heq; omega
          · have hAne : (ws rAux).isEmpty = false := Bool.eq_false_iff.mpr hAemp
            have hAlen : 1 ≤ (ws rAux).length := by
              rw [List.isEmpty_eq_false_iff] at hAne; exact List.length_pos_of_ne_nil hAne
            by_cases hm3 : mod4.1 = 3
            · have hrc_lt : rComplVal < w.length := by
                rw [div4RemVal_zero hrem, hm3] at heq; omega
              let ws1 := Function.update (Function.update ws rCompl (ws rCompl).tail) rAux (ws rAux).tail
              have hstep : evalSPGenNode w ws bs
                  ((lsSimMachine M c d).nodes (.div4Step q' isR i remCtr mod4)) =
                  .inr (ws1, bs, .div4Step q' isR i ⟨0, by decide⟩ ⟨0, by decide⟩) := by
                dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode, ws1]
                rw [hrem]
                dsimp only [evalSPGenNode]
                rw [hAne]
                simp only [Bool.false_eq_true, ↓reduceIte, hm3, ↓reduceDIte]
                dsimp only [evalSPGenNode]
                rw [eval_setW, eval_setW, eval_idW]
                rfl
              have hm1 : div4Measure w.length ⟨0, by decide⟩ (ws1 rRes) (ws1 rAux) ≤ m' := by
                rw [div4Measure_zero hrem] at hm
                rw [div4Measure_zero rfl]
                dsimp only [ws1]
                rw [Function.update_self, List.length_tail]
                omega
              have hws1C : ws1 rCompl = w.drop (rComplVal + 1) := by
                dsimp only [ws1]
                rw [Function.update_of_ne scratch_ne.2.1.1.symm, Function.update_self, hrc,
                  List.tail_drop]
              have heq1 : 4 * (rComplVal + 1) + 0 +
                  div4RemVal w.length ⟨0, by decide⟩ (ws1 rRes) (ws1 rAux) = target := by
                rw [div4RemVal_zero hrem, hm3] at heq
                rw [div4RemVal_zero rfl]
                dsimp only [ws1]
                rw [Function.update_self, List.length_tail]
                omega
              have hres1_le : (ws1 rRes).length ≤ w.length := by
                dsimp only [ws1]
                rw [Function.update_of_ne scratch_ne.2.1.2.symm,
                  Function.update_of_ne scratch_ne.2.2.symm]
                exact hresle
              obtain ⟨t', ws', mod4', qVal, hrun, hqlt, hC', hR', heq', hrest⟩ :=
                ih ws1 bs ⟨0, by decide⟩ ⟨0, by decide⟩ (rComplVal + 1) (by omega) hws1C
                  hres1_le heq1 hm1
              refine ⟨t' + 1, ws', mod4', qVal, ?_, hqlt, hC', hR', heq', fun r hra hrc' hrr => ?_⟩
              · rw [Nat.add_comm t' 1, runSPGenFrom_add]
                have h1 : runSPGenFrom (lsSimMachine M c d) w 1
                    (ws, bs, .div4Step q' isR i remCtr mod4) =
                    .inr (ws1, bs, .div4Step q' isR i ⟨0, by decide⟩ ⟨0, by decide⟩) := by
                  dsimp only [runSPGenFrom]; rw [hstep]
                rw [h1]; exact hrun
              · rw [hrest r hra hrc' hrr]
                dsimp only [ws1]; rw [Function.update_of_ne hra, Function.update_of_ne hrc']
            · have hm2 : mod4.1 + 1 ≤ 3 := by have := mod4.isLt; omega
              let mod1 : Fin 4 := ⟨min (mod4.1 + 1) 3, by omega⟩
              let ws1 := Function.update ws rAux (ws rAux).tail
              have hstep : evalSPGenNode w ws bs
                  ((lsSimMachine M c d).nodes (.div4Step q' isR i remCtr mod4)) =
                  .inr (ws1, bs, .div4Step q' isR i ⟨0, by decide⟩ mod1) := by
                dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode, ws1]
                rw [hrem]
                dsimp only [evalSPGenNode]
                rw [hAne]
                simp only [Bool.false_eq_true, ↓reduceIte, hm3, ↓reduceDIte]
                dsimp only [evalSPGenNode]
                rw [eval_setW, eval_idW]
                rfl
              have hm1 : div4Measure w.length ⟨0, by decide⟩ (ws1 rRes) (ws1 rAux) ≤ m' := by
                rw [div4Measure_zero hrem] at hm
                rw [div4Measure_zero rfl]
                dsimp only [ws1]
                rw [Function.update_self, List.length_tail]
                omega
              have hmod1 : mod1.1 = mod4.1 + 1 := Nat.min_eq_left hm2
              have heq1 : 4 * rComplVal + mod1.1 +
                  div4RemVal w.length ⟨0, by decide⟩ (ws1 rRes) (ws1 rAux) = target := by
                rw [div4RemVal_zero hrem] at heq
                rw [div4RemVal_zero rfl]
                dsimp only [ws1]
                rw [hmod1, Function.update_self, List.length_tail]
                omega
              have hres1_le : (ws1 rRes).length ≤ w.length := by
                dsimp only [ws1]
                rw [Function.update_of_ne scratch_ne.2.1.2.symm]
                exact hresle
              obtain ⟨t', ws', mod4', qVal, hrun, hqlt, hC', hR', heq', hrest⟩ :=
                ih ws1 bs ⟨0, by decide⟩ mod1 rComplVal hrcle
                  (by dsimp only [ws1]; rw [Function.update_of_ne scratch_ne.2.1.1.symm, hrc])
                  hres1_le heq1 hm1
              refine ⟨t' + 1, ws', mod4', qVal, ?_, hqlt, hC', hR', heq', fun r hra hrc' hrr => ?_⟩
              · rw [Nat.add_comm t' 1, runSPGenFrom_add]
                have h1 : runSPGenFrom (lsSimMachine M c d) w 1
                    (ws, bs, .div4Step q' isR i remCtr mod4) =
                    .inr (ws1, bs, .div4Step q' isR i ⟨0, by decide⟩ mod1) := by
                  dsimp only [runSPGenFrom]; rw [hstep]
                rw [h1]; exact hrun
              · rw [hrest r hra hrc' hrr]; exact Function.update_of_ne hra _ _

private theorem ls_run_div4_loop (M : LogSpaceProg) (c d : Nat) (w : Word)
    (q' : Fin M.numStates) (isR : Bool) (d₀ : Fin (4 * c + d + 1) → Nat)
    (hd0Lt : ∀ j : Fin (4 * c + d + 1), d₀ j < w.length) :
    ∀ (idx : Nat) (hidx : idx < 4 * c + d + 1)
      (ws : Fin (lsR (4 * c + d + 1)) → Word) (bs : Fin lsB → Bool) (rem : Fin 4),
      ws rAux = ws (rDig isR ⟨idx, hidx⟩) →
      ws rCompl = w →
      ws rRes = w →
      (∀ j : Fin (4 * c + d + 1), (ws (rDig isR j)).length < w.length) →
      (∀ j : Fin (4 * c + d + 1), j.1 ≤ idx → (ws (rDig isR j)).length = d₀ j) →
      4 * evalBaseNSuffix w.length (4 * c + d + 1) (fun j => (ws (rDig isR j)).length) (idx + 1) +
        rem.1 = evalBaseNSuffix w.length (4 * c + d + 1) d₀ (idx + 1) →
      ∃ (t : Nat) (ws' : Fin (lsR (4 * c + d + 1)) → Word) (bs' : Fin lsB → Bool) (mod4' : Fin 4),
        runSPGenFrom (lsSimMachine M c d) w t
            (ws, bs, .div4Step q' isR ⟨idx, hidx⟩ rem ⟨0, by decide⟩) =
          .inr (ws', bs', .dispatch q') ∧
        bs' bHSome = (mod4ToBoolPair mod4').1 ∧
        bs' bHBit = (mod4ToBoolPair mod4').2 ∧
        (∀ kb, kb ≠ bHSome → kb ≠ bHBit → bs' kb = bs kb) ∧
        ws' rInPtr = ws rInPtr ∧
        (∀ j : Fin (4 * c + d + 1), (ws' (rDig isR j)).length < w.length) ∧
        4 * evalBaseN w.length (4 * c + d + 1) (fun j => (ws' (rDig isR j)).length) + mod4'.1 =
          evalBaseN w.length (4 * c + d + 1) d₀ ∧
        (∀ j : Fin (4 * c + d + 1), ws' (rDig (!isR) j) = ws (rDig (!isR) j)) := by
  intro idx
  induction idx with
  | zero =>
      intro hidx ws bs rem hA hC hR hdigLt hdigEq hinv
      let i0 : Fin (4 * c + d + 1) := ⟨0, hidx⟩
      have hAi : (ws rAux).length = d₀ i0 := by rw [hA]; exact hdigEq i0 le_rfl
      have hdiLt : d₀ i0 < w.length := hd0Lt i0
      have htarg : rem.1 * w.length + (ws rAux).length < 4 * w.length := by
        have := rem.isLt; rw [hAi]; nlinarith
      have hinitEq : 4 * 0 + 0 + div4RemVal w.length rem (ws rRes) (ws rAux) =
          rem.1 * w.length + (ws rAux).length := by
        cases hrv : rem.1 with
        | zero => rw [div4RemVal_zero hrv]; omega
        | succ k => rw [div4RemVal_succ hrv, hR]; simp only [Nat.add_mul, Nat.one_mul]; omega
      obtain ⟨t₁, ws1, mod4', qVal, hrun1, hqlt, hC1, hR1, heq1, hrest1⟩ :=
        ls_run_div4_digit M c d w q' isR i0 (rem.1 * w.length + (ws rAux).length) htarg
          (div4Measure w.length rem (ws rRes) (ws rAux)) ws bs rem ⟨0, by decide⟩ 0
          (Nat.zero_le _) (by rw [hC, List.drop_zero]) (by rw [hR]) hinitEq le_rfl
      obtain ⟨ws2, hrun2, hC2, hR2, hrest2⟩ :=
        ls_run_div4Compl M c d w q' isR i0 mod4' (w.length - qVal) ws1 bs qVal 0
          hC1 (by rw [hR1, List.drop_zero]) (Nat.le_of_lt hqlt) (by omega) rfl
      have hR2_len : (ws2 rRes).length = qVal := by rw [hR2, List.length_drop]; omega
      let ws3 := Function.update ws2 (rDig isR i0) (ws2 rRes)
      let hp := mod4ToBoolPair mod4'
      let bs3 := Function.update (Function.update bs bHBit hp.2) bHSome hp.1
      have hempC : (ws2 rCompl).isEmpty = true := by rw [hC2]; rfl
      have hstep3 : evalSPGenNode w ws2 bs
          ((lsSimMachine M c d).nodes (.div4Compl q' isR i0 mod4')) =
          .inr (ws3, bs3, .dispatch q') := by
        dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode]
        have hzero : ¬ 0 < i0.1 := by dsimp [i0]; omega
        rw [hempC]
        simp only [↓reduceIte, hzero, ↓reduceDIte]
        dsimp only [evalSPGenNode]
        rw [eval_setW, eval_setB, eval_setB, eval_idW, eval_idB]
        rfl
      have hdig2 : ∀ isR' j, ws2 (rDig isR' j) = ws (rDig isR' j) := by
        intro isR' j
        have hd := rDig_ne_scratch isR' j
        rw [hrest2 _ hd.2.2.1 hd.2.2.2, hrest1 _ hd.2.1 hd.2.2.1 hd.2.2.2]
      have hdig3_lt : ∀ j, (ws3 (rDig isR j)).length < w.length := by
        intro j
        by_cases hj : j = i0
        · subst hj; dsimp only [ws3]; rw [Function.update_self, hR2_len]; exact hqlt
        · dsimp only [ws3]
          rw [Function.update_of_ne (rDig_ne_of_ne (Or.inr hj)), hdig2]
          exact hdigLt j
      have hdig3_other : ∀ j, ws3 (rDig (!isR) j) = ws (rDig (!isR) j) := by
        intro j
        have hne : rDig (!isR) j ≠ rDig isR i0 := rDig_ne_of_ne (Or.inl (by cases isR <;> decide))
        dsimp only [ws3]; rw [Function.update_of_ne hne, hdig2]
      have hsuf_eq : evalBaseNSuffix w.length (4 * c + d + 1) (fun j => (ws3 (rDig isR j)).length) 1 =
          evalBaseNSuffix w.length (4 * c + d + 1) (fun j => (ws (rDig isR j)).length) 1 := by
        refine evalBaseNSuffix_congr 1 fun j hj => ?_
        have hne : j ≠ i0 := Fin.ne_of_val_ne (by dsimp [i0]; omega)
        dsimp only [ws3]; rw [Function.update_of_ne (rDig_ne_of_ne (Or.inr hne)), hdig2]
      have heval3 : 4 * evalBaseN w.length (4 * c + d + 1) (fun j => (ws3 (rDig isR j)).length) + mod4'.1 =
          evalBaseN w.length (4 * c + d + 1) d₀ := by
        rw [← evalBaseNSuffix_zero, ← evalBaseNSuffix_zero,
          evalBaseNSuffix_step _ _ _ hidx, evalBaseNSuffix_step _ _ d₀ hidx, hsuf_eq]
        have hself : (ws3 (rDig isR ⟨0, hidx⟩)).length = qVal := by
          change (ws3 (rDig isR i0)).length = qVal
          dsimp only [ws3]; rw [Function.update_self, hR2_len]
        have hq_eq : 4 * qVal + mod4'.1 = rem.1 * w.length + d₀ i0 := by
          rw [← hAi]; exact heq1
        calc 4 * ((ws3 (rDig isR ⟨0, hidx⟩)).length +
              w.length * evalBaseNSuffix w.length (4 * c + d + 1) (fun j => (ws (rDig isR j)).length) 1) +
              mod4'.1
            = 4 * qVal + mod4'.1 + w.length *
                (4 * evalBaseNSuffix w.length (4 * c + d + 1) (fun j => (ws (rDig isR j)).length) 1) := by
              rw [hself]; ring
          _ = rem.1 * w.length + d₀ i0 + w.length *
                (4 * evalBaseNSuffix w.length (4 * c + d + 1) (fun j => (ws (rDig isR j)).length) 1) := by
              rw [hq_eq]
          _ = d₀ ⟨0, hidx⟩ + w.length * (4 * evalBaseNSuffix w.length (4 * c + d + 1)
                (fun j => (ws (rDig isR j)).length) 1 + rem.1) := by
              dsimp only [i0]; ring
          _ = d₀ ⟨0, hidx⟩ + w.length * evalBaseNSuffix w.length (4 * c + d + 1) d₀ 1 := by
              rw [hinv]
      refine ⟨t₁ + (w.length - qVal) + 1, ws3, bs3, mod4', ?_, ?_, ?_, ?_, ?_, hdig3_lt, heval3,
        hdig3_other⟩
      · rw [Nat.add_assoc t₁ (w.length - qVal) 1, runSPGenFrom_add, hrun1]
        dsimp only; rw [runSPGenFrom_add, hrun2]
        dsimp only [runSPGenFrom]; rw [hstep3]
      · dsimp only [bs3]; rw [Function.update_self]
      · have hne : bHBit ≠ bHSome := by intro h; cases (congrArg Fin.val h)
        dsimp only [bs3]; rw [Function.update_of_ne hne, Function.update_self]
      · intro kb hb1 hb2; dsimp only [bs3]; rw [Function.update_of_ne hb1, Function.update_of_ne hb2]
      · have hi := (scratch_ne (D := 4 * c + d + 1)).1
        have hdi := (rDig_ne_scratch isR i0).1.symm
        dsimp only [ws3]
        rw [Function.update_of_ne hdi, hrest2 _ hi.2.1 hi.2.2, hrest1 _ hi.1 hi.2.1 hi.2.2]
  | succ idx' ih =>
      intro hidx ws bs rem hA hC hR hdigLt hdigEq hinv
      let iCur : Fin (4 * c + d + 1) := ⟨idx' + 1, hidx⟩
      let iPrev : Fin (4 * c + d + 1) := ⟨idx', by omega⟩
      have hAi : (ws rAux).length = d₀ iCur := by rw [hA]; exact hdigEq iCur le_rfl
      have hdiLt : d₀ iCur < w.length := hd0Lt iCur
      have htarg : rem.1 * w.length + (ws rAux).length < 4 * w.length := by
        have := rem.isLt; rw [hAi]; nlinarith
      have hinitEq : 4 * 0 + 0 + div4RemVal w.length rem (ws rRes) (ws rAux) =
          rem.1 * w.length + (ws rAux).length := by
        cases hrv : rem.1 with
        | zero => rw [div4RemVal_zero hrv]; omega
        | succ k => rw [div4RemVal_succ hrv, hR]; simp only [Nat.add_mul, Nat.one_mul]; omega
      obtain ⟨t₁, ws1, mod4', qVal, hrun1, hqlt, hC1, hR1, heq1, hrest1⟩ :=
        ls_run_div4_digit M c d w q' isR iCur (rem.1 * w.length + (ws rAux).length) htarg
          (div4Measure w.length rem (ws rRes) (ws rAux)) ws bs rem ⟨0, by decide⟩ 0
          (Nat.zero_le _) (by rw [hC, List.drop_zero]) (by rw [hR]) hinitEq le_rfl
      obtain ⟨ws2, hrun2, hC2, hR2, hrest2⟩ :=
        ls_run_div4Compl M c d w q' isR iCur mod4' (w.length - qVal) ws1 bs qVal 0
          hC1 (by rw [hR1, List.drop_zero]) (Nat.le_of_lt hqlt) (by omega) rfl
      have hR2_len : (ws2 rRes).length = qVal := by rw [hR2, List.length_drop]; omega
      let ws3Base := Function.update ws2 (rDig isR iCur) (ws2 rRes)
      have hdig2 : ∀ isR' j, ws2 (rDig isR' j) = ws (rDig isR' j) := by
        intro isR' j
        have hd := rDig_ne_scratch isR' j
        rw [hrest2 _ hd.2.2.1 hd.2.2.2, hrest1 _ hd.2.1 hd.2.2.1 hd.2.2.2]
      have hprev_eq : ws3Base (rDig isR iPrev) = ws2 (rDig isR iPrev) := by
        have hne : iPrev ≠ iCur := Fin.ne_of_val_ne (by dsimp [iPrev, iCur]; omega)
        dsimp only [ws3Base]; exact Function.update_of_ne (rDig_ne_of_ne (Or.inr hne)) _ _
      let ws3 := Function.update (Function.update (Function.update ws3Base rRes w) rCompl w) rAux
        (ws2 (rDig isR iPrev))
      have hempC : (ws2 rCompl).isEmpty = true := by rw [hC2]; rfl
      have hpos_i : 0 < iCur.1 := by dsimp [iCur]; omega
      have hstep3 : evalSPGenNode w ws2 bs
          ((lsSimMachine M c d).nodes (.div4Compl q' isR iCur mod4')) =
          .inr (ws3, bs, .div4Step q' isR iPrev mod4' ⟨0, by decide⟩) := by
        dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode, iCur]
        rw [hempC]
        simp only [↓reduceIte]
        rw [dite_eq_left_of_eq_true (eq_true hpos_i)]
        dsimp only [evalSPGenNode]
        rw [eval_setW, eval_setW, eval_setW, eval_setW, eval_idW]
        rfl
      have hws3_dig : ∀ isR' j, ws3 (rDig isR' j) = ws3Base (rDig isR' j) := by
        intro isR' j
        have hd := rDig_ne_scratch isR' j
        dsimp only [ws3]
        rw [Function.update_of_ne hd.2.1, Function.update_of_ne hd.2.2.1, Function.update_of_ne hd.2.2.2]
      have hws3A : ws3 rAux = ws3 (rDig isR iPrev) := by
        rw [hws3_dig isR iPrev, hprev_eq]
        dsimp only [ws3]; rw [Function.update_self]
      have hws3C : ws3 rCompl = w := by
        dsimp only [ws3]; rw [Function.update_of_ne scratch_ne.2.1.1.symm, Function.update_self]
      have hws3R : ws3 rRes = w := by
        dsimp only [ws3]
        rw [Function.update_of_ne scratch_ne.2.1.2.symm, Function.update_of_ne scratch_ne.2.2.symm,
          Function.update_self]
      have hws3_lt : ∀ j, (ws3 (rDig isR j)).length < w.length := by
        intro j; rw [hws3_dig]
        by_cases hj : j = iCur
        · subst hj; dsimp only [ws3Base]; rw [Function.update_self, hR2_len]; exact hqlt
        · dsimp only [ws3Base]
          rw [Function.update_of_ne (rDig_ne_of_ne (Or.inr hj)), hdig2]
          exact hdigLt j
      have hws3_lo : ∀ j : Fin (4 * c + d + 1), j.1 ≤ idx' → (ws3 (rDig isR j)).length = d₀ j := by
        intro j hj; rw [hws3_dig]
        have hne : j ≠ iCur := Fin.ne_of_val_ne (by dsimp [iCur]; omega)
        dsimp only [ws3Base]; rw [Function.update_of_ne (rDig_ne_of_ne (Or.inr hne)), hdig2]
        exact hdigEq j (by omega)
      have hsuf_hi : evalBaseNSuffix w.length (4 * c + d + 1)
          (fun j => (ws3 (rDig isR j)).length) (idx' + 2) =
          evalBaseNSuffix w.length (4 * c + d + 1) (fun j => (ws (rDig isR j)).length) (idx' + 2) := by
        refine evalBaseNSuffix_congr (idx' + 2) fun j hj => ?_
        have hne : j ≠ iCur := Fin.ne_of_val_ne (by dsimp [iCur]; omega)
        rw [hws3_dig]; dsimp only [ws3Base]
        rw [Function.update_of_ne (rDig_ne_of_ne (Or.inr hne)), hdig2]
      have hinv3 : 4 * evalBaseNSuffix w.length (4 * c + d + 1)
          (fun j => (ws3 (rDig isR j)).length) (idx' + 1) + mod4'.1 =
          evalBaseNSuffix w.length (4 * c + d + 1) d₀ (idx' + 1) := by
        rw [evalBaseNSuffix_step _ _ _ hidx, evalBaseNSuffix_step _ _ d₀ hidx, hsuf_hi]
        have hself : (ws3 (rDig isR ⟨idx' + 1, hidx⟩)).length = qVal := by
          rw [hws3_dig]; change (ws3Base (rDig isR iCur)).length = qVal
          dsimp only [ws3Base]; rw [Function.update_self, hR2_len]
        have hq_eq : 4 * qVal + mod4'.1 = rem.1 * w.length + d₀ iCur := by
          rw [← hAi]; exact heq1
        calc 4 * ((ws3 (rDig isR ⟨idx' + 1, hidx⟩)).length + w.length *
              evalBaseNSuffix w.length (4 * c + d + 1) (fun j => (ws (rDig isR j)).length) (idx' + 2)) +
              mod4'.1
            = 4 * qVal + mod4'.1 + w.length * (4 * evalBaseNSuffix w.length (4 * c + d + 1)
                (fun j => (ws (rDig isR j)).length) (idx' + 2)) := by
              rw [hself]; ring
          _ = rem.1 * w.length + d₀ iCur + w.length * (4 * evalBaseNSuffix w.length (4 * c + d + 1)
                (fun j => (ws (rDig isR j)).length) (idx' + 2)) := by
              rw [hq_eq]
          _ = d₀ ⟨idx' + 1, hidx⟩ + w.length * (4 * evalBaseNSuffix w.length (4 * c + d + 1)
                (fun j => (ws (rDig isR j)).length) (idx' + 2) + rem.1) := by
              dsimp only [iCur]; ring
          _ = d₀ ⟨idx' + 1, hidx⟩ + w.length * evalBaseNSuffix w.length (4 * c + d + 1) d₀ (idx' + 2) := by
              rw [hinv]
      obtain ⟨t₃, ws', bs', mod4_f, hrun3, hb1, hb2, hb_oth, hIn', hlt', heval', hoth'⟩ :=
        ih (by omega) ws3 bs mod4' hws3A hws3C hws3R hws3_lt hws3_lo hinv3
      refine ⟨t₁ + (w.length - qVal) + 1 + t₃, ws', bs', mod4_f, ?_, hb1, hb2, hb_oth, ?_, hlt',
        heval', ?_⟩
      · rw [Nat.add_assoc (t₁ + (w.length - qVal)) 1 t₃,
          Nat.add_assoc t₁ (w.length - qVal) (1 + t₃), runSPGenFrom_add, hrun1]
        dsimp only; rw [runSPGenFrom_add, hrun2]
        dsimp only; rw [runSPGenFrom_add]
        have h1 : runSPGenFrom (lsSimMachine M c d) w 1 (ws2, bs, .div4Compl q' isR iCur mod4') =
            .inr (ws3, bs, .div4Step q' isR iPrev mod4' ⟨0, by decide⟩) := by
          dsimp only [runSPGenFrom]; rw [hstep3]
        rw [h1]; exact hrun3
      · rw [hIn']
        have hi := (scratch_ne (D := 4 * c + d + 1)).1
        have hdi := (rDig_ne_scratch isR iCur).1.symm
        dsimp only [ws3]
        rw [Function.update_of_ne hi.1, Function.update_of_ne hi.2.1, Function.update_of_ne hi.2.2]
        dsimp only [ws3Base]
        rw [Function.update_of_ne hdi, hrest2 _ hi.2.1 hi.2.2, hrest1 _ hi.1 hi.2.1 hi.2.2]
      · intro j
        rw [hoth' j, hws3_dig]
        have hne : rDig (!isR) j ≠ rDig isR iCur := rDig_ne_of_ne (Or.inl (by cases isR <;> decide))
        dsimp only [ws3Base]; rw [Function.update_of_ne hne, hdig2]

private theorem div4_decode_stack (s : List BinaryMachine.Symbol) (qVal : Nat) (m : Fin 4)
    (h : 4 * qVal + m.1 = encodeSymsBase4 s) :
    qVal = encodeSymsBase4 s.tail ∧ mod4ToBoolPair m = symToBoolPair (s.head?.getD none) := by
  cases s with
  | nil =>
      simp only [encodeSymsBase4, List.tail_nil, List.head?_nil, Option.getD_none] at h ⊢
      have hq : qVal = 0 := by omega
      have hm : m.1 = 0 := by omega
      exact ⟨hq, by dsimp [mod4ToBoolPair]; rw [hm]; rfl⟩
  | cons a tl =>
      rw [encodeSymsBase4_cons] at h
      have ha := cfSymCode_lt a
      have hm4 := m.isLt
      have hq : qVal = encodeSymsBase4 tl := by omega
      have hm : m.1 = cfSymCode a + 1 := by omega
      refine ⟨hq, ?_⟩
      have hm_eq : m = ⟨cfSymCode a + 1, by omega⟩ := Fin.ext hm
      rw [hm_eq, mod4ToBoolPair_code]
      rfl

private structure LSAgree (M : LogSpaceProg) (c d : Nat) (w : Word) (cfg : LogSpaceConfig)
    (ws : Fin (lsR (4 * c + d + 1)) → Word) (bs : Fin lsB → Bool) : Prop where
  state_lt : cfg.state < M.numStates
  inPos_le : cfg.inPos ≤ w.length + 1
  atLeft_eq : bs bAtLeft = decide (cfg.inPos = 0)
  inPtr_eq : 0 < cfg.inPos → ws rInPtr = w.drop (cfg.inPos - 1)
  hSome_eq : bs bHSome = (symToBoolPair cfg.work.2.1).1
  hBit_eq : bs bHBit = (symToBoolPair cfg.work.2.1).2
  digL_lt : ∀ j : Fin (4 * c + d + 1), (ws (rDig false j)).length < w.length
  digR_lt : ∀ j : Fin (4 * c + d + 1), (ws (rDig true j)).length < w.length
  digL_val : evalBaseN w.length (4 * c + d + 1) (fun j => (ws (rDig false j)).length) =
    encodeSymsBase4 cfg.work.1
  digR_val : evalBaseN w.length (4 * c + d + 1) (fun j => (ws (rDig true j)).length) =
    encodeSymsBase4 cfg.work.2.2

private def lsReadIn {D : Nat} (ws : Fin (lsR D) → Word) (bs : Fin lsB → Bool) : LSInputSym :=
  if bs bAtLeft then .leftEnd
  else if (ws rInPtr).isEmpty then .rightEnd
  else .bit ((ws rInPtr).headD false)

private theorem lsReadIn_eq (M : LogSpaceProg) (c d : Nat) (w : Word) (cfg : LogSpaceConfig)
    (ws : Fin (lsR (4 * c + d + 1)) → Word) (bs : Fin lsB → Bool)
    (h : LSAgree M c d w cfg ws bs) :
    lsReadIn ws bs = readLSInput w cfg.inPos := by
  dsimp only [lsReadIn, readLSInput]
  rw [h.atLeft_eq]
  by_cases h0 : cfg.inPos = 0
  · simp [h0]
  · have hpos : 0 < cfg.inPos := Nat.pos_of_ne_zero h0
    have hptr := h.inPtr_eq hpos
    simp only [h0, hptr, ↓reduceIte]
    by_cases hlt : cfg.inPos - 1 < w.length
    · have hne : (w.drop (cfg.inPos - 1)).isEmpty = false := by
        simp [List.isEmpty_eq_false_iff, List.drop_eq_nil_iff]; omega
      simp [hlt, hne]
    · have hge : w.length ≤ cfg.inPos - 1 := Nat.le_of_not_lt hlt
      have hemp : (w.drop (cfg.inPos - 1)).isEmpty = true := by
        simp [List.isEmpty_iff, List.drop_eq_nil_iff, hge]
      simp [hlt, hemp]

private theorem eval_dispatch_node (M : LogSpaceProg) (D : Nat) (hD : 0 < D) (w : Word)
    (ws : Fin (lsR D) → Word) (bs : Fin lsB → Bool) (q : Fin M.numStates) :
    evalSPGenNode w ws bs (lsNodeFn M D hD (.dispatch q)) =
      evalSPGenNode w ws bs
        (lsHandleAction M D (M.trans q (lsReadIn ws bs) (boolPairToSym (bs bHSome) (bs bHBit)))) := by
  simp only [lsNodeFn, lsReadIn, boolPairToSym, evalSPGenNode]
  cases hAt : bs bAtLeft <;> cases hnil : (ws rInPtr).isEmpty <;>
    cases hhd : (ws rInPtr).headD false <;> cases hS : bs bHSome <;>
    cases hB : bs bHBit <;> simp only [Bool.false_eq_true, ↓reduceIte]

private theorem ls_run_afterIn (M : LogSpaceProg) (c d : Nat) (w : Word) (hn : 4 ≤ w.length)
    (q' : Fin M.numStates) (inPos' : Nat) (hinPos : inPos' ≤ w.length + 1)
    (wSym : BinaryMachine.Symbol) (wMove : LSMove)
    (ws : Fin (lsR (4 * c + d + 1)) → Word) (bs : Fin lsB → Bool)
    (L₀ R₀ : List BinaryMachine.Symbol) (h₀ : BinaryMachine.Symbol)
    (hAtL : bs bAtLeft = decide (inPos' = 0))
    (hPtr : 0 < inPos' → ws rInPtr = w.drop (inPos' - 1))
    (hDigL_lt : ∀ j, (ws (rDig false j)).length < w.length)
    (hDigR_lt : ∀ j, (ws (rDig true j)).length < w.length)
    (hDigL_val : evalBaseN w.length (4 * c + d + 1) (fun j => (ws (rDig false j)).length) =
      encodeSymsBase4 L₀)
    (hDigR_val : evalBaseN w.length (4 * c + d + 1) (fun j => (ws (rDig true j)).length) =
      encodeSymsBase4 R₀)
    (hDoWork : bs bDoWork = decide (wMove ≠ .stay))
    (hStayB : wMove = .stay → bs bHSome = (symToBoolPair wSym).1 ∧ bs bHBit = (symToBoolPair wSym).2)
    (hMoveB : wMove ≠ .stay →
      bs bDirIsLeft = decide (wMove = .left) ∧
      bs bTmpSome = (symToBoolPair wSym).1 ∧ bs bTmpBit = (symToBoolPair wSym).2)
    (hSpace : wMove ≠ .stay →
      let work' := wMove.applyWork (BinaryMachine.write wSym (L₀, h₀, R₀))
      work'.1.length + 1 + work'.2.2.length ≤ c * (Nat.log2 (w.length + 1) + 1) + (d + 1)) :
    ∃ (t : Nat) (ws' : Fin (lsR (4 * c + d + 1)) → Word) (bs' : Fin lsB → Bool),
      runSPGenFrom (lsSimMachine M c d) w t (ws, bs, .afterIn q') =
        .inr (ws', bs', .dispatch q') ∧
      LSAgree M c d w
        ⟨q'.1, inPos', wMove.applyWork (BinaryMachine.write wSym (L₀, h₀, R₀))⟩ ws' bs' := by
  let work' := wMove.applyWork (BinaryMachine.write wSym (L₀, h₀, R₀))
  cases wMove with
  | stay =>
      have hdw : bs bDoWork = false := by rw [hDoWork]; decide
      have hstep : evalSPGenNode w ws bs ((lsSimMachine M c d).nodes (.afterIn q')) =
          .inr (ws, bs, .dispatch q') := by
        dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode]; rw [hdw]
        simp only [Bool.false_eq_true, ↓reduceIte, eval_idW, eval_idB]
      obtain ⟨hS, hB⟩ := hStayB rfl
      refine ⟨1, ws, bs, by dsimp only [runSPGenFrom]; rw [hstep],
        ⟨q'.isLt, hinPos, hAtL, hPtr, hS, hB, hDigL_lt, hDigR_lt, hDigL_val, hDigR_val⟩⟩
  | left =>
      have hne : LSMove.left ≠ .stay := by decide
      have hdw : bs bDoWork = true := by rw [hDoWork]; decide
      obtain ⟨hdir, htS, htB⟩ := hMoveB hne
      have hdirT : bs bDirIsLeft = true := by rw [hdir]; decide
      have hsp := hSpace hne
      dsimp only [LSMove.applyWork, BinaryMachine.write, BinaryMachine.left] at hsp
      have hR_bound : encodeSymsBase4 (wSym :: R₀) < w.length ^ (4 * c + d + 1) :=
        Nat.lt_of_lt_of_le (encodeSymsBase4_lt _)
          (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by simp at hsp ⊢; omega))
            (base4_space_bound_le_pow hn))
      have hc0_eq : 4 * encodeSymsBase4 R₀ + (cfSymCode wSym + 1) = encodeSymsBase4 (wSym :: R₀) := by
        rw [encodeSymsBase4_cons]; omega
      let c0Fin : Fin 5 := ⟨cfSymCode wSym + 1, by have := cfSymCode_lt wSym; omega⟩
      let ws1 := Function.update (Function.update ws rCompl w) rAux (ws (rDig true ⟨0, Nat.succ_pos _⟩))
      have hstep1 : evalSPGenNode w ws bs ((lsSimMachine M c d).nodes (.afterIn q')) =
          .inr (ws1, bs, .mul4Step q' true ⟨0, Nat.succ_pos _⟩ ⟨0, by decide⟩ c0Fin) := by
        dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode]
        rw [hdw, hdirT, htS, htB]
        cases wSym with
        | none =>
            have hc : c0Fin = ⟨1, by decide⟩ := Fin.ext rfl
            rw [hc]
            simp only [symToBoolPair, ↓reduceIte, Bool.false_eq_true]
            rw [eval_setW, eval_setW, eval_idW, eval_idB]; rfl
        | some b =>
            cases b
            · have hc : c0Fin = ⟨2, by decide⟩ := Fin.ext rfl
              rw [hc]
              simp only [symToBoolPair, ↓reduceIte, Bool.false_eq_true]
              rw [eval_setW, eval_setW, eval_idW, eval_idB]; rfl
            · have hc : c0Fin = ⟨3, by decide⟩ := Fin.ext rfl
              rw [hc]
              simp only [symToBoolPair, ↓reduceIte]
              rw [eval_setW, eval_setW, eval_idW, eval_idB]; rfl
      let dR : Fin (4 * c + d + 1) → Nat := fun j => (ws (rDig true j)).length
      have hbd' : 4 * evalBaseN w.length (4 * c + d + 1) dR + c0Fin.1 < w.length ^ (4 * c + d + 1) := by
        change 4 * evalBaseN w.length (4 * c + d + 1) (fun j => (ws (rDig true j)).length) +
          (cfSymCode wSym + 1) < _
        rw [hDigR_val, hc0_eq]; exact hR_bound
      have hws1_dig : ∀ isR' j, ws1 (rDig isR' j) = ws (rDig isR' j) := fun isR' j => by
        have hd := rDig_ne_scratch isR' j
        dsimp only [ws1]; rw [Function.update_of_ne hd.2.1, Function.update_of_ne hd.2.2.1]
      have hws1A : ws1 rAux = ws1 (rDig true ⟨0, Nat.succ_pos _⟩) := by
        rw [hws1_dig]; dsimp only [ws1]; rw [Function.update_self]
      have hws1C : ws1 rCompl = w := by
        dsimp only [ws1]; rw [Function.update_of_ne scratch_ne.2.1.1.symm, Function.update_self]
      have hinv1 : evalBaseNPrefix w.length (4 * c + d + 1) (fun j => (ws1 (rDig true j)).length) 0
          (Nat.zero_le _) + c0Fin.1 * w.length ^ 0 +
          4 * w.length ^ 0 * evalBaseNSuffix w.length (4 * c + d + 1) dR 0 =
          4 * evalBaseN w.length (4 * c + d + 1) dR + c0Fin.1 := by
        simp [evalBaseNPrefix, evalBaseNSuffix_zero]; ring
      obtain ⟨t2, ws2, hrun2, hA2, hC2, hR2, hIn2, hRLt2, hREq2, hLOth2⟩ :=
        ls_run_mul4_loop M c d w hn q' true dR c0Fin.1 hbd' (4 * c + d + 1) 0 (Nat.succ_pos _) rfl
          ws1 bs c0Fin hws1A hws1C (fun j => by rw [hws1_dig]; exact hDigR_lt j)
          (fun j _ => by rw [hws1_dig]) (by have := cfSymCode_lt wSym; simp [c0Fin]; omega) hinv1
      let dL : Fin (4 * c + d + 1) → Nat := fun j => (ws (rDig false j)).length
      have hinv2 : 4 * evalBaseNSuffix w.length (4 * c + d + 1) (fun j => (ws2 (rDig false j)).length)
          (4 * c + d + 1) + 0 = evalBaseNSuffix w.length (4 * c + d + 1) dL (4 * c + d + 1) := by
        rw [evalBaseNSuffix_ge _ _ _ le_rfl, evalBaseNSuffix_ge _ _ _ le_rfl]
      obtain ⟨t3, ws3, bs3, mod4', hrun3, hS3, hB3, hothB3, hIn3, hLLt3, hLEq3, hROth3⟩ :=
        ls_run_div4_loop M c d w q' false dL hDigL_lt (4 * c + d) (Nat.lt_succ_self _)
          ws2 bs ⟨0, by decide⟩ hA2 hC2 hR2
          (fun j => by have hj := hLOth2 j; simp only [Bool.not_true] at hj; rw [hj, hws1_dig]; exact hDigL_lt j)
          (fun j _ => by have hj := hLOth2 j; simp only [Bool.not_true] at hj; rw [hj, hws1_dig]) hinv2
      obtain ⟨hqL, hhead⟩ := div4_decode_stack L₀
        (evalBaseN w.length (4 * c + d + 1) (fun j => (ws3 (rDig false j)).length)) mod4'
        (by rw [hLEq3]; exact hDigL_val)
      have hREq3 : evalBaseN w.length (4 * c + d + 1) (fun j => (ws3 (rDig true j)).length) =
          encodeSymsBase4 (wSym :: R₀) := by
        have hc : (fun j => (ws3 (rDig true j)).length) = (fun j => (ws2 (rDig true j)).length) := by
          funext j; have hj := hROth3 j; simp only [Bool.not_false] at hj; rw [hj]
        rw [hc, hREq2, ← hc0_eq]; exact congrArg (· + c0Fin.1) (congrArg (4 * ·) hDigR_val)
      refine ⟨1 + t2 + t3, ws3, bs3, ?_, ⟨q'.isLt, hinPos, ?_, ?_, ?_, ?_, hLLt3, ?_, hqL, hREq3⟩⟩
      · rw [Nat.add_assoc 1 t2 t3, runSPGenFrom_add]
        have h1 : runSPGenFrom (lsSimMachine M c d) w 1 (ws, bs, .afterIn q') =
            .inr (ws1, bs, .mul4Step q' true ⟨0, Nat.succ_pos _⟩ ⟨0, by decide⟩ c0Fin) := by
          dsimp only [runSPGenFrom]; rw [hstep1]
        rw [h1]; dsimp only; rw [runSPGenFrom_add, hrun2]; exact hrun3
      · rw [hothB3 bAtLeft (by decide) (by decide), hAtL]
      · intro hp; rw [hIn3, hIn2]
        have hi := (scratch_ne (D := 4 * c + d + 1)).1
        dsimp only [ws1]; rw [Function.update_of_ne hi.1, Function.update_of_ne hi.2.1]; exact hPtr hp
      · rw [hS3, hhead]; simp [LSMove.applyWork, BinaryMachine.write, BinaryMachine.left]
      · rw [hB3, hhead]; simp [LSMove.applyWork, BinaryMachine.write, BinaryMachine.left]
      · intro j; have hj := hROth3 j; simp only [Bool.not_false] at hj; rw [hj]; exact hRLt2 j
  | right =>
      have hne : LSMove.right ≠ .stay := by decide
      have hdw : bs bDoWork = true := by rw [hDoWork]; decide
      obtain ⟨hdir, htS, htB⟩ := hMoveB hne
      have hdirF : bs bDirIsLeft = false := by rw [hdir]; decide
      have hsp := hSpace hne
      dsimp only [LSMove.applyWork, BinaryMachine.write, BinaryMachine.right] at hsp
      have hL_bound : encodeSymsBase4 (wSym :: L₀) < w.length ^ (4 * c + d + 1) :=
        Nat.lt_of_lt_of_le (encodeSymsBase4_lt _)
          (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by simp at hsp ⊢; omega))
            (base4_space_bound_le_pow hn))
      have hc0_eq : 4 * encodeSymsBase4 L₀ + (cfSymCode wSym + 1) = encodeSymsBase4 (wSym :: L₀) := by
        rw [encodeSymsBase4_cons]; omega
      let c0Fin : Fin 5 := ⟨cfSymCode wSym + 1, by have := cfSymCode_lt wSym; omega⟩
      let ws1 := Function.update (Function.update ws rCompl w) rAux (ws (rDig false ⟨0, Nat.succ_pos _⟩))
      have hstep1 : evalSPGenNode w ws bs ((lsSimMachine M c d).nodes (.afterIn q')) =
          .inr (ws1, bs, .mul4Step q' false ⟨0, Nat.succ_pos _⟩ ⟨0, by decide⟩ c0Fin) := by
        dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode]
        rw [hdw, hdirF, htS, htB]
        cases wSym with
        | none =>
            have hc : c0Fin = ⟨1, by decide⟩ := Fin.ext rfl
            rw [hc]
            simp only [symToBoolPair, ↓reduceIte, Bool.false_eq_true]
            rw [eval_setW, eval_setW, eval_idW, eval_idB]; rfl
        | some b =>
            cases b
            · have hc : c0Fin = ⟨2, by decide⟩ := Fin.ext rfl
              rw [hc]
              simp only [symToBoolPair, ↓reduceIte, Bool.false_eq_true]
              rw [eval_setW, eval_setW, eval_idW, eval_idB]; rfl
            · have hc : c0Fin = ⟨3, by decide⟩ := Fin.ext rfl
              rw [hc]
              simp only [symToBoolPair, ↓reduceIte, Bool.false_eq_true]
              rw [eval_setW, eval_setW, eval_idW, eval_idB]; rfl
      let dL : Fin (4 * c + d + 1) → Nat := fun j => (ws (rDig false j)).length
      have hbd' : 4 * evalBaseN w.length (4 * c + d + 1) dL + c0Fin.1 < w.length ^ (4 * c + d + 1) := by
        change 4 * evalBaseN w.length (4 * c + d + 1) (fun j => (ws (rDig false j)).length) +
          (cfSymCode wSym + 1) < _
        rw [hDigL_val, hc0_eq]; exact hL_bound
      have hws1_dig : ∀ isR' j, ws1 (rDig isR' j) = ws (rDig isR' j) := fun isR' j => by
        have hd := rDig_ne_scratch isR' j
        dsimp only [ws1]; rw [Function.update_of_ne hd.2.1, Function.update_of_ne hd.2.2.1]
      have hws1A : ws1 rAux = ws1 (rDig false ⟨0, Nat.succ_pos _⟩) := by
        rw [hws1_dig]; dsimp only [ws1]; rw [Function.update_self]
      have hws1C : ws1 rCompl = w := by
        dsimp only [ws1]; rw [Function.update_of_ne scratch_ne.2.1.1.symm, Function.update_self]
      have hinv1 : evalBaseNPrefix w.length (4 * c + d + 1) (fun j => (ws1 (rDig false j)).length) 0
          (Nat.zero_le _) + c0Fin.1 * w.length ^ 0 +
          4 * w.length ^ 0 * evalBaseNSuffix w.length (4 * c + d + 1) dL 0 =
          4 * evalBaseN w.length (4 * c + d + 1) dL + c0Fin.1 := by
        simp [evalBaseNPrefix, evalBaseNSuffix_zero]; ring
      obtain ⟨t2, ws2, hrun2, hA2, hC2, hR2, hIn2, hLLt2, hLEq2, hROth2⟩ :=
        ls_run_mul4_loop M c d w hn q' false dL c0Fin.1 hbd' (4 * c + d + 1) 0 (Nat.succ_pos _) rfl
          ws1 bs c0Fin hws1A hws1C (fun j => by rw [hws1_dig]; exact hDigL_lt j)
          (fun j _ => by rw [hws1_dig]) (by have := cfSymCode_lt wSym; simp [c0Fin]; omega) hinv1
      let dR : Fin (4 * c + d + 1) → Nat := fun j => (ws (rDig true j)).length
      have hinv2 : 4 * evalBaseNSuffix w.length (4 * c + d + 1) (fun j => (ws2 (rDig true j)).length)
          (4 * c + d + 1) + 0 = evalBaseNSuffix w.length (4 * c + d + 1) dR (4 * c + d + 1) := by
        rw [evalBaseNSuffix_ge _ _ _ le_rfl, evalBaseNSuffix_ge _ _ _ le_rfl]
      obtain ⟨t3, ws3, bs3, mod4', hrun3, hS3, hB3, hothB3, hIn3, hRLt3, hREq3, hLOth3⟩ :=
        ls_run_div4_loop M c d w q' true dR hDigR_lt (4 * c + d) (Nat.lt_succ_self _)
          ws2 bs ⟨0, by decide⟩ hA2 hC2 hR2
          (fun j => by have hj := hROth2 j; simp only [Bool.not_false] at hj; rw [hj, hws1_dig]; exact hDigR_lt j)
          (fun j _ => by have hj := hROth2 j; simp only [Bool.not_false] at hj; rw [hj, hws1_dig]) hinv2
      obtain ⟨hqR, hhead⟩ := div4_decode_stack R₀
        (evalBaseN w.length (4 * c + d + 1) (fun j => (ws3 (rDig true j)).length)) mod4'
        (by rw [hREq3]; exact hDigR_val)
      have hLEq3 : evalBaseN w.length (4 * c + d + 1) (fun j => (ws3 (rDig false j)).length) =
          encodeSymsBase4 (wSym :: L₀) := by
        have hc : (fun j => (ws3 (rDig false j)).length) = (fun j => (ws2 (rDig false j)).length) := by
          funext j; have hj := hLOth3 j; simp only [Bool.not_true] at hj; rw [hj]
        rw [hc, hLEq2, ← hc0_eq]; exact congrArg (· + c0Fin.1) (congrArg (4 * ·) hDigL_val)
      refine ⟨1 + t2 + t3, ws3, bs3, ?_, ⟨q'.isLt, hinPos, ?_, ?_, ?_, ?_, ?_, hRLt3, hLEq3, hqR⟩⟩
      · rw [Nat.add_assoc 1 t2 t3, runSPGenFrom_add]
        have h1 : runSPGenFrom (lsSimMachine M c d) w 1 (ws, bs, .afterIn q') =
            .inr (ws1, bs, .mul4Step q' false ⟨0, Nat.succ_pos _⟩ ⟨0, by decide⟩ c0Fin) := by
          dsimp only [runSPGenFrom]; rw [hstep1]
        rw [h1]; dsimp only; rw [runSPGenFrom_add, hrun2]; exact hrun3
      · rw [hothB3 bAtLeft (by decide) (by decide), hAtL]
      · intro hp; rw [hIn3, hIn2]
        have hi := (scratch_ne (D := 4 * c + d + 1)).1
        dsimp only [ws1]; rw [Function.update_of_ne hi.1, Function.update_of_ne hi.2.1]; exact hPtr hp
      · rw [hS3, hhead]; simp [LSMove.applyWork, BinaryMachine.write, BinaryMachine.right]
      · rw [hB3, hhead]; simp [LSMove.applyWork, BinaryMachine.write, BinaryMachine.right]
      · intro j; have hj := hLOth3 j; simp only [Bool.not_true] at hj; rw [hj]; exact hLLt2 j

private theorem evalBaseN_zero (n : Nat) : ∀ k : Nat, evalBaseN n k (fun _ => 0) = 0
  | 0 => rfl
  | k + 1 => by simp [evalBaseN, evalBaseN_zero n k]

private theorem rInPtr_ne_rDig {D : Nat} (isR : Bool) (j : Fin D) : rInPtr ≠ rDig isR j :=
  (rDig_ne_scratch isR j).1.symm

private theorem evalSPGenState_eq_run (P : SPGenMachine) (w : Word) :
    ∀ (steps : Nat) (ws : Fin P.numW → Word) (bs : Fin P.numB → Bool) (s : P.State),
      evalSPGenState P w steps ws bs s =
        match runSPGenFrom P w steps (ws, bs, s) with
        | .inl out => some out
        | .inr _ => none
  | 0, _, _, _ => rfl
  | steps + 1, ws, bs, s => by
      dsimp only [evalSPGenState, runSPGenFrom]
      cases evalSPGenNode w ws bs (P.nodes s) with
      | inl out => rfl
      | inr nxt => exact evalSPGenState_eq_run P w steps nxt.1 nxt.2.1 nxt.2.2

private theorem ls_run_step (M : LogSpaceProg) (c d : Nat) (w : Word) (hn : 4 ≤ w.length)
    (cfg : LogSpaceConfig) (ws : Fin (lsR (4 * c + d + 1)) → Word) (bs : Fin lsB → Bool)
    (h : LSAgree M c d w cfg ws bs)
    (hSpace : ∀ q' inMove wSym wMove,
      M.trans ⟨cfg.state, h.state_lt⟩ (readLSInput w cfg.inPos) cfg.work.2.1 =
        .cont q' inMove wSym wMove →
      let work' := wMove.applyWork (BinaryMachine.write wSym cfg.work)
      work'.1.length + 1 + work'.2.2.length ≤ c * (Nat.log2 (w.length + 1) + 1) + (d + 1)) :
    (∀ out, stepLSConfig M w cfg = .inl out →
      runSPGenFrom (lsSimMachine M c d) w 1 (ws, bs, .dispatch ⟨cfg.state, h.state_lt⟩) =
        .inl out) ∧
    (∀ cfg', stepLSConfig M w cfg = .inr cfg' →
      ∃ (t : Nat) (ws' : Fin (lsR (4 * c + d + 1)) → Word) (bs' : Fin lsB → Bool)
        (hq' : cfg'.state < M.numStates),
        0 < t ∧
        runSPGenFrom (lsSimMachine M c d) w t (ws, bs, .dispatch ⟨cfg.state, h.state_lt⟩) =
          .inr (ws', bs', .dispatch ⟨cfg'.state, hq'⟩) ∧
        LSAgree M c d w cfg' ws' bs') := by
  have hdisp : evalSPGenNode w ws bs
      ((lsSimMachine M c d).nodes (.dispatch ⟨cfg.state, h.state_lt⟩)) =
      evalSPGenNode w ws bs (lsHandleAction M (4 * c + d + 1)
        (M.trans ⟨cfg.state, h.state_lt⟩ (readLSInput w cfg.inPos) cfg.work.2.1)) := by
    dsimp only [lsSimMachine]
    rw [eval_dispatch_node, lsReadIn_eq M c d w cfg ws bs h,
      h.hSome_eq, h.hBit_eq, boolPairToSym_symToBoolPair]
  cases hact : M.trans ⟨cfg.state, h.state_lt⟩ (readLSInput w cfg.inPos) cfg.work.2.1 with
  | halt out =>
      have hstepLS : stepLSConfig M w cfg = .inl out := by
        dsimp only [stepLSConfig]
        rw [dite_eq_left_of_eq_true (eq_true h.state_lt), hact]
      refine ⟨fun out' ho => ?_, fun cfg' hc => by rw [hstepLS] at hc; cases hc⟩
      rw [hstepLS] at ho; cases ho
      dsimp only [runSPGenFrom]; rw [hdisp, hact]; rfl
  | cont q' inMove wSym wMove =>
      have hstepLS : stepLSConfig M w cfg =
          .inr ⟨q'.1, inMove.applyInput w.length cfg.inPos,
            wMove.applyWork (BinaryMachine.write wSym cfg.work)⟩ := by
        dsimp only [stepLSConfig]
        rw [dite_eq_left_of_eq_true (eq_true h.state_lt), hact]
      refine ⟨(fun out ho => by rw [hstepLS] at ho; cases ho), (fun cfg' hc => ?_)⟩
      rw [hstepLS] at hc
      have hcfg' : cfg' = ⟨q'.1, inMove.applyInput w.length cfg.inPos,
          wMove.applyWork (BinaryMachine.write wSym cfg.work)⟩ := by
        cases hc; rfl
      subst hcfg'
      have hsp : wMove ≠ .stay →
          let work' := wMove.applyWork (BinaryMachine.write wSym (cfg.work.1, cfg.work.2.1, cfg.work.2.2))
          work'.1.length + 1 + work'.2.2.length ≤ c * (Nat.log2 (w.length + 1) + 1) + (d + 1) :=
        fun _ => hSpace q' inMove wSym wMove hact
      have hsetB_ap : ∀ (k₀ : Fin lsB) (v : SPBVal (lsR (4 * c + d + 1)) lsB)
          (f : Fin lsB → SPBVal (lsR (4 * c + d + 1)) lsB) (k : Fin lsB),
          evalSPBVal ws bs (setB k₀ v f k) =
            if k = k₀ then evalSPBVal ws bs v else evalSPBVal ws bs (f k) := by
        intro k₀ v f k; by_cases hk : k = k₀ <;> simp [setB, hk]
      let bs₁ : Fin lsB → Bool := fun k => evalSPBVal ws bs (lsBaseB (4 * c + d + 1) wSym wMove k)
      have hbs₁_atLeft : bs₁ bAtLeft = bs bAtLeft := by
        have ha : (bAtLeft = bDoWork) = False := eq_false (by decide)
        have hb : (bAtLeft = bHSome) = False := eq_false (by decide)
        have hc' : (bAtLeft = bHBit) = False := eq_false (by decide)
        have hd : (bAtLeft = bDirIsLeft) = False := eq_false (by decide)
        have he : (bAtLeft = bTmpSome) = False := eq_false (by decide)
        have hf : (bAtLeft = bTmpBit) = False := eq_false (by decide)
        cases wMove <;>
        · dsimp only [bs₁, lsBaseB]
          simp only [hsetB_ap]
          simp [ha, hb, hc', hd, he, hf, evalSPBVal, idB]
      have hbs₁_doWork : bs₁ bDoWork = decide (wMove ≠ .stay) := by
        cases wMove <;>
        · dsimp only [bs₁, lsBaseB]
          simp only [hsetB_ap]
          simp [evalSPBVal]
      have hbs₁_stay : wMove = .stay →
          bs₁ bHSome = (symToBoolPair wSym).1 ∧ bs₁ bHBit = (symToBoolPair wSym).2 := by
        intro hm; subst hm
        dsimp only [bs₁, lsBaseB]
        simp only [hsetB_ap]
        have h1 : (bHSome = bDoWork) = False := eq_false (by decide)
        have h2 : (bHBit = bDoWork) = False := eq_false (by decide)
        have h3 : (bHBit = bHSome) = False := eq_false (by decide)
        simp [h1, h2, h3, evalSPBVal]
      have hbs₁_move : wMove ≠ .stay →
          bs₁ bDirIsLeft = decide (wMove = .left) ∧
          bs₁ bTmpSome = (symToBoolPair wSym).1 ∧ bs₁ bTmpBit = (symToBoolPair wSym).2 := by
        intro hne
        have h1 : (bDirIsLeft = bDoWork) = False := eq_false (by decide)
        have h2 : (bTmpSome = bDoWork) = False := eq_false (by decide)
        have h3 : (bTmpSome = bDirIsLeft) = False := eq_false (by decide)
        have h4 : (bTmpBit = bDoWork) = False := eq_false (by decide)
        have h5 : (bTmpBit = bDirIsLeft) = False := eq_false (by decide)
        have h6 : (bTmpBit = bTmpSome) = False := eq_false (by decide)
        cases wMove with
        | stay => exact absurd rfl hne
        | left => dsimp only [bs₁, lsBaseB]; simp only [hsetB_ap]; simp [h1, h2, h3, h4, h5, h6, evalSPBVal]
        | right => dsimp only [bs₁, lsBaseB]; simp only [hsetB_ap]; simp [h1, h2, h3, h4, h5, h6, evalSPBVal]
      have hafter_phase : ∀ (t₁ : Nat) (ws₁ : Fin (lsR (4 * c + d + 1)) → Word) (bs₁' : Fin lsB → Bool),
          0 < t₁ →
          runSPGenFrom (lsSimMachine M c d) w t₁ (ws, bs, .dispatch ⟨cfg.state, h.state_lt⟩) =
            .inr (ws₁, bs₁', .afterIn q') →
          inMove.applyInput w.length cfg.inPos ≤ w.length + 1 →
          bs₁' bAtLeft = decide (inMove.applyInput w.length cfg.inPos = 0) →
          (0 < inMove.applyInput w.length cfg.inPos →
            ws₁ rInPtr = w.drop (inMove.applyInput w.length cfg.inPos - 1)) →
          (∀ j, (ws₁ (rDig false j)).length < w.length) →
          (∀ j, (ws₁ (rDig true j)).length < w.length) →
          evalBaseN w.length (4 * c + d + 1) (fun j => (ws₁ (rDig false j)).length) =
            encodeSymsBase4 cfg.work.1 →
          evalBaseN w.length (4 * c + d + 1) (fun j => (ws₁ (rDig true j)).length) =
            encodeSymsBase4 cfg.work.2.2 →
          bs₁' bDoWork = decide (wMove ≠ .stay) →
          (wMove = .stay → bs₁' bHSome = (symToBoolPair wSym).1 ∧ bs₁' bHBit = (symToBoolPair wSym).2) →
          (wMove ≠ .stay → bs₁' bDirIsLeft = decide (wMove = .left) ∧
            bs₁' bTmpSome = (symToBoolPair wSym).1 ∧ bs₁' bTmpBit = (symToBoolPair wSym).2) →
          ∃ (t : Nat) (ws' : Fin (lsR (4 * c + d + 1)) → Word) (bs' : Fin lsB → Bool)
            (hq' : q'.1 < M.numStates),
            0 < t ∧
            runSPGenFrom (lsSimMachine M c d) w t (ws, bs, .dispatch ⟨cfg.state, h.state_lt⟩) =
              .inr (ws', bs', .dispatch ⟨q'.1, hq'⟩) ∧
            LSAgree M c d w
              ⟨q'.1, inMove.applyInput w.length cfg.inPos,
                wMove.applyWork (BinaryMachine.write wSym cfg.work)⟩ ws' bs' := by
        intro t₁ ws₁ bs₁' ht₁ hrun1 hinPos hbAtL hInPtr hDLt hDRt hDLv hDRv hDW hSt hMv
        obtain ⟨t₂, ws', bs', hrun2, hAg⟩ :=
          ls_run_afterIn M c d w hn q' (inMove.applyInput w.length cfg.inPos) hinPos wSym wMove
            ws₁ bs₁' cfg.work.1 cfg.work.2.2 cfg.work.2.1
            hbAtL hInPtr hDLt hDRt hDLv hDRv hDW hSt hMv hsp
        refine ⟨t₁ + t₂, ws', bs', q'.isLt, by omega, ?_, hAg⟩
        rw [runSPGenFrom_add, hrun1]; exact hrun2
      cases inMove with
      | stay =>
          refine hafter_phase 1 ws bs₁ (Nat.succ_pos 0) ?_ h.inPos_le
            (hbs₁_atLeft.trans h.atLeft_eq) h.inPtr_eq h.digL_lt h.digR_lt
            h.digL_val h.digR_val hbs₁_doWork hbs₁_stay hbs₁_move
          dsimp only [runSPGenFrom]; rw [hdisp, hact]
          dsimp only [lsHandleAction, evalSPGenNode]; rw [eval_idW]
      | right =>
          by_cases h0 : cfg.inPos = 0
          · have hbat : bs bAtLeft = true := by rw [h.atLeft_eq, h0]; rfl
            let bs₁' := Function.update bs₁ bAtLeft false
            let ws₁' := Function.update ws rInPtr w
            have hin_eq : LSMove.right.applyInput w.length cfg.inPos = 1 := by
              simp [LSMove.applyInput, h0]
            refine hafter_phase 1 ws₁' bs₁' (Nat.succ_pos 0) ?_ (by rw [hin_eq]; omega)
              (by rw [hin_eq]; dsimp [bs₁']; simp)
              (fun _ => by rw [hin_eq]; dsimp [ws₁']; simp)
              (fun j => by dsimp [ws₁']; rw [Function.update_of_ne (rInPtr_ne_rDig false j).symm]; exact h.digL_lt j)
              (fun j => by dsimp [ws₁']; rw [Function.update_of_ne (rInPtr_ne_rDig true j).symm]; exact h.digR_lt j)
              (by simpa [ws₁', Function.update_of_ne (rInPtr_ne_rDig false _).symm] using h.digL_val)
              (by simpa [ws₁', Function.update_of_ne (rInPtr_ne_rDig true _).symm] using h.digR_val)
              (by dsimp [bs₁']; rw [Function.update_of_ne (by decide)]; exact hbs₁_doWork)
              (fun hm => by
                dsimp [bs₁']; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
                exact hbs₁_stay hm)
              (fun hne => by
                dsimp [bs₁']
                rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
                  Function.update_of_ne (by decide)]
                exact hbs₁_move hne)
            dsimp only [runSPGenFrom]; rw [hdisp, hact]
            dsimp only [lsHandleAction, evalSPGenNode]; rw [hbat]
            simp only [↓reduceIte]
            rw [eval_setW, eval_setB, eval_idW]; rfl
          · have hbat : bs bAtLeft = false := by rw [h.atLeft_eq]; exact decide_eq_false h0
            have hpos : 0 < cfg.inPos := Nat.pos_of_ne_zero h0
            let ws₁' := Function.update ws rInPtr (ws rInPtr).tail
            have hin_le : LSMove.right.applyInput w.length cfg.inPos ≤ w.length + 1 := by
              dsimp [LSMove.applyInput]; exact Nat.min_le_right _ _
            have hptr' : ws₁' rInPtr = w.drop (LSMove.right.applyInput w.length cfg.inPos - 1) := by
              dsimp [ws₁']; rw [Function.update_self, h.inPtr_eq hpos, List.tail_drop]
              dsimp [LSMove.applyInput]
              by_cases hle : cfg.inPos ≤ w.length
              · have : min (cfg.inPos + 1) (w.length + 1) = cfg.inPos + 1 := Nat.min_eq_left (by omega)
                rw [this]; congr 1; omega
              · have hinEq : cfg.inPos = w.length + 1 := by have := h.inPos_le; omega
                rw [hinEq]; simp [List.drop_eq_nil_iff]
            refine hafter_phase 1 ws₁' bs₁ (Nat.succ_pos 0) ?_ hin_le
              (by
                rw [hbs₁_atLeft, hbat]
                symm; exact decide_eq_false (by dsimp [LSMove.applyInput]; omega))
              (fun _ => hptr')
              (fun j => by dsimp [ws₁']; rw [Function.update_of_ne (rInPtr_ne_rDig false j).symm]; exact h.digL_lt j)
              (fun j => by dsimp [ws₁']; rw [Function.update_of_ne (rInPtr_ne_rDig true j).symm]; exact h.digR_lt j)
              (by simpa [ws₁', Function.update_of_ne (rInPtr_ne_rDig false _).symm] using h.digL_val)
              (by simpa [ws₁', Function.update_of_ne (rInPtr_ne_rDig true _).symm] using h.digR_val)
              hbs₁_doWork hbs₁_stay hbs₁_move
            dsimp only [runSPGenFrom]; rw [hdisp, hact]
            dsimp only [lsHandleAction, evalSPGenNode]; rw [hbat]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [eval_setW, eval_idW]; rfl
      | left =>
          by_cases h0 : cfg.inPos = 0
          · have hbat : bs bAtLeft = true := by rw [h.atLeft_eq, h0]; rfl
            have hin0 : LSMove.left.applyInput w.length cfg.inPos = 0 := by
              simp [LSMove.applyInput, h0]
            refine hafter_phase 1 ws bs₁ (Nat.succ_pos 0) ?_ (by rw [hin0]; omega)
              (by rw [hin0, hbs₁_atLeft, hbat]; rfl)
              (fun hp => by rw [hin0] at hp; exact absurd hp (Nat.lt_irrefl 0))
              h.digL_lt h.digR_lt h.digL_val h.digR_val hbs₁_doWork hbs₁_stay hbs₁_move
            dsimp only [runSPGenFrom]; rw [hdisp, hact]
            dsimp only [lsHandleAction, evalSPGenNode]; rw [hbat]
            simp only [↓reduceIte, eval_idW]; rfl
          · have hbat : bs bAtLeft = false := by rw [h.atLeft_eq]; exact decide_eq_false h0
            have hpos : 0 < cfg.inPos := Nat.pos_of_ne_zero h0
            let k := cfg.inPos - 1
            have hk_le : k ≤ w.length := by have := h.inPos_le; omega
            have hin_eq : LSMove.left.applyInput w.length cfg.inPos = k := by
              dsimp [LSMove.applyInput, k]
            let ws₁ := Function.update (Function.update ws rCompl (ws rInPtr)) rAux w
            have hstep1 : evalSPGenNode w ws bs
                ((lsSimMachine M c d).nodes (.dispatch ⟨cfg.state, h.state_lt⟩)) =
                .inr (ws₁, bs₁, .inLeft1 q') := by
              rw [hdisp, hact]
              dsimp only [lsHandleAction, evalSPGenNode]; rw [hbat]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [eval_setW, eval_setW, eval_idW]; rfl
            let kRem := w.length - k
            have hA1 : ws₁ rAux = w.drop (w.length - (cfg.inPos - 1) - kRem) := by
              have hz : w.length - (cfg.inPos - 1) - kRem = 0 := by dsimp [kRem, k]; omega
              rw [hz, List.drop_zero]; dsimp [ws₁]; rw [Function.update_self]
            have hC1 : ws₁ rCompl = w.drop (w.length - kRem) := by
              have hwk : w.length - kRem = k := by dsimp [kRem, k]; omega
              rw [hwk]; dsimp [ws₁]
              rw [Function.update_of_ne scratch_ne.2.1.1.symm, Function.update_self, h.inPtr_eq hpos]
            obtain ⟨t₁, ws₂, bs₂, hrun1, hbAt2, hotherB2, hIn2, hws2_dig_raw⟩ :=
              ls_run_inLeft1 M c d w q' kRem ws₁ bs₁ cfg.inPos
                (by rw [hbs₁_atLeft, hbat]) hpos h.inPos_le hA1 hC1 (by dsimp [kRem, k]; omega)
            have hrun_full : runSPGenFrom (lsSimMachine M c d) w (1 + t₁)
                (ws, bs, .dispatch ⟨cfg.state, h.state_lt⟩) =
                .inr (ws₂, bs₂, .afterIn q') := by
              rw [runSPGenFrom_add]
              have h1 : runSPGenFrom (lsSimMachine M c d) w 1
                  (ws, bs, .dispatch ⟨cfg.state, h.state_lt⟩) = .inr (ws₁, bs₁, .inLeft1 q') := by
                dsimp only [runSPGenFrom]; rw [hstep1]
              rw [h1]; exact hrun1
            have hws2_dig : ∀ isR j, ws₂ (rDig isR j) = ws (rDig isR j) := fun isR j => by
              have hd := rDig_ne_scratch isR j
              rw [hws2_dig_raw isR j]
              dsimp [ws₁]
              rw [Function.update_of_ne hd.2.1, Function.update_of_ne hd.2.2.1]
            refine hafter_phase (1 + t₁) ws₂ bs₂ (Nat.add_pos_left Nat.zero_lt_one t₁) hrun_full
              (by rw [hin_eq]; omega)
              (by rw [hin_eq, hbAt2])
              (fun hp => by
                have h1 : 1 < cfg.inPos := by rw [hin_eq] at hp; dsimp [k] at hp; omega
                have hpeq : w.drop (cfg.inPos - 2) =
                    w.drop (LSMove.left.applyInput w.length cfg.inPos - 1) := by
                  rw [hin_eq]; dsimp [k]; rfl
                rw [← hpeq]; exact hIn2 h1)
              (fun j => by rw [hws2_dig]; exact h.digL_lt j)
              (fun j => by rw [hws2_dig]; exact h.digR_lt j)
              (by simpa [hws2_dig false] using h.digL_val)
              (by simpa [hws2_dig true] using h.digR_val)
              (by rw [hotherB2 _ (by decide)]; exact hbs₁_doWork)
              (fun hm => by
                rw [hotherB2 _ (by decide), hotherB2 _ (by decide)]; exact hbs₁_stay hm)
              (fun hne => by
                rw [hotherB2 _ (by decide), hotherB2 _ (by decide), hotherB2 _ (by decide)]
                exact hbs₁_move hne)

private theorem ls_run_steps (M : LogSpaceProg) (c d T : Nat) (w : Word) (hn : 4 ≤ w.length)
    (hSpace : ∀ t ≤ T, ∀ cfg, runLSFrom M w t initialLSConfig = .inr cfg →
      cfg.work.1.length + 1 + cfg.work.2.2.length ≤ c * (Nat.log2 (w.length + 1) + 1) + (d + 1)) :
    ∀ (t t₀ : Nat), t₀ + t ≤ T →
    ∀ (cfg : LogSpaceConfig)
      (ws : Fin (lsR (4 * c + d + 1)) → Word) (bs : Fin lsB → Bool),
      runLSFrom M w t₀ initialLSConfig = .inr cfg →
      ∀ (h : LSAgree M c d w cfg ws bs) (out : Bool),
      runLSFrom M w t cfg = .inl out →
      ∃ k : Nat, evalSPGenState (lsSimMachine M c d) w k ws bs (.dispatch ⟨cfg.state, h.state_lt⟩) =
        some out
  | 0, _, _, _, _, _, _, _, _, hres => by simp [runLSFrom] at hres
  | t + 1, t₀, hle, cfg, ws, bs, hreach, h, out, hres => by
      have hSpaceHere : ∀ q' inMove wSym wMove,
          M.trans ⟨cfg.state, h.state_lt⟩ (readLSInput w cfg.inPos) cfg.work.2.1 =
            .cont q' inMove wSym wMove →
          let work' := wMove.applyWork (BinaryMachine.write wSym cfg.work)
          work'.1.length + 1 + work'.2.2.length ≤ c * (Nat.log2 (w.length + 1) + 1) + (d + 1) := by
        intro q' inMove wSym wMove htr
        have hnxt : stepLSConfig M w cfg =
            .inr ⟨q'.1, inMove.applyInput w.length cfg.inPos,
              wMove.applyWork (BinaryMachine.write wSym cfg.work)⟩ := by
          dsimp only [stepLSConfig]; rw [dite_eq_left_of_eq_true (eq_true h.state_lt), htr]
        have hreach1 : runLSFrom M w (t₀ + 1) initialLSConfig =
            .inr ⟨q'.1, inMove.applyInput w.length cfg.inPos,
              wMove.applyWork (BinaryMachine.write wSym cfg.work)⟩ := by
          rw [runLSFrom_add, hreach]; dsimp only [runLSFrom]; rw [hnxt]
        exact hSpace (t₀ + 1) (by omega) _ hreach1
      obtain ⟨hHalt, hStep⟩ := ls_run_step M c d w hn cfg ws bs h hSpaceHere
      dsimp only [runLSFrom] at hres
      cases hst : stepLSConfig M w cfg with
      | inl b =>
          rw [hst] at hres; cases hres
          refine ⟨1, ?_⟩
          rw [evalSPGenState_eq_run, hHalt out hst]
      | inr cfg' =>
          rw [hst] at hres
          obtain ⟨k₁, ws', bs', hq', _, hrun1, h'⟩ := hStep cfg' hst
          have hreach' : runLSFrom M w (t₀ + 1) initialLSConfig = .inr cfg' := by
            rw [runLSFrom_add, hreach]; dsimp only [runLSFrom]; rw [hst]
          obtain ⟨k₂, hk₂⟩ := ls_run_steps M c d T w hn hSpace t (t₀ + 1) (by omega)
            cfg' ws' bs' hreach' h' out hres
          refine ⟨k₁ + k₂, ?_⟩
          rw [evalSPGenState_eq_run, runSPGenFrom_add, hrun1]
          rw [← evalSPGenState_eq_run]; exact hk₂

private theorem ls_run_init (M : LogSpaceProg) (c d : Nat) (w : Word) (hn : 4 ≤ w.length) :
    let ws1 := Function.update (fun _ : Fin (lsR (4 * c + d + 1)) => ([] : Word)) rInPtr w
    let bs1 := Function.update (fun _ : Fin lsB => false) bAtLeft true
    evalSPGenNode w (fun _ => w) (fun _ => false) ((lsSimMachine M c d).nodes .init) =
      .inr (ws1, bs1, .dispatch ⟨0, M.numStates_pos⟩) ∧
    LSAgree M c d w initialLSConfig ws1 bs1 := by
  refine ⟨?_, ?_⟩
  · dsimp only [lsSimMachine, lsNodeFn, evalSPGenNode]
    congr 1; congr 1
    · funext r
      by_cases hr : r = rInPtr <;> simp [setW, evalSPWVal, hr, Function.update]
    · congr 1
      funext k
      by_cases hk : k = bAtLeft <;> simp [setB, evalSPBVal, hk, Function.update]
  · refine ⟨M.numStates_pos, by simp [initialLSConfig], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [initialLSConfig]
    · intro hp; simp [initialLSConfig] at hp
    · rw [Function.update_of_ne (by decide)]; rfl
    · rw [Function.update_of_ne (by decide)]; rfl
    · intro j; rw [Function.update_of_ne (rInPtr_ne_rDig false j).symm]; simp; omega
    · intro j; rw [Function.update_of_ne (rInPtr_ne_rDig true j).symm]; simp; omega
    · simp only [initialLSConfig, encodeSymsBase4]
      rw [show (fun j => (Function.update (fun _ => ([] : Word)) rInPtr w (rDig false j)).length) =
        (fun _ => 0) from funext fun j => by
          rw [Function.update_of_ne (rInPtr_ne_rDig false j).symm]; rfl]
      exact evalBaseN_zero w.length _
    · simp only [initialLSConfig, encodeSymsBase4]
      rw [show (fun j => (Function.update (fun _ => ([] : Word)) rInPtr w (rDig true j)).length) =
        (fun _ => 0) from funext fun j => by
          rw [Function.update_of_ne (rInPtr_ne_rDig true j).symm]; rfl]
      exact evalBaseN_zero w.length _

/-- Any language decided by a logarithmic-space binary machine is computable by a tail-recursive
`CONS`-free program (`InBM_L → InConsFreeTailRec`, Jones 2001, Theorem 5). -/
theorem inBM_L_implies_tailCF {L : Word → Bool} (h : InBM_L L) : InConsFreeTailRec L := by
  obtain ⟨M, c, d, hComp⟩ := h
  refine spGenMachine_computes_implies_tailCF (lsSimMachine M c d) L (fun w hn => ?_)
  obtain ⟨T, heval, hSp⟩ := hComp w
  have ht : runLSFrom M w T initialLSConfig = .inl (L w) := by
    dsimp only [evalLS, runLSOutcome] at heval
    cases hrun : runLSFrom M w T initialLSConfig with
    | inl b => rw [hrun] at heval; cases heval; rfl
    | inr cfg => rw [hrun] at heval; cases heval
  have hSpace : ∀ t ≤ T, ∀ cfg, runLSFrom M w t initialLSConfig = .inr cfg →
      cfg.work.1.length + 1 + cfg.work.2.2.length ≤ c * (Nat.log2 (w.length + 1) + 1) + (d + 1) := by
    intro t ht_le cfg hreach
    have hsp := hSp t ht_le
    dsimp only [runLSOutcome] at hsp
    rw [hreach] at hsp
    exact hsp
  obtain ⟨hstep0, hAg0⟩ := ls_run_init M c d w hn
  obtain ⟨k, hk⟩ := ls_run_steps M c d T w hn hSpace T 0 (by omega)
    initialLSConfig _ _ rfl hAg0 (L w) ht
  refine ⟨1 + k, ?_⟩
  rw [Nat.add_comm 1 k]
  dsimp only [evalSPGenState]
  rw [hstep0]
  exact hk

/-- Characterization of deterministic logarithmic space by tail-recursive `CONS`-free programs:
`InConsFreeTailRec L ↔ InBM_L L` (Neil D. Jones, *J. Funct. Programming* 11(1):55–94, 2001). -/
theorem tailCF_iff_inBM_L (L : Word → Bool) : InConsFreeTailRec L ↔ InBM_L L :=
  ⟨tailCF_implies_inBM_L, inBM_L_implies_tailCF⟩

end PNP.ConsFreePrograms
