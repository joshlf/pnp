/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BvM99BucketCompilerCore

/-!
# Buhrman–van Melkebeek (1999): Guarded Stage Compilers & Uniform Sparse Tower

This module provides the guarded `poly(2 ^ n)` stage-compiler suite and uniform sparse stage tower
for Harry Buhrman and Dieter van Melkebeek, *"Hard Sets Are Hard to Find"*, *Journal of Computer
and System Sciences* **59**(2):327–345, 1999 (`doi:10.1006/jcss.1999.1650`), built on
`PNP.BvM99BucketCompilerCore` and consumed by `PNP.BvM99HardSetsMeasureZeroCore`:

1. **Guarded Bucket, Majority, Truth-Table & Target-Mask Compilers (`Section 1`):**
   Closed oracle-free `WordProg` subroutines `stageParamsProg`, `shortQRawProg`, `findBucketRawProg`,
   `majBitRawProg`, `longTruthBitsRawProg`, `inMajRangeRawProg`, and `findTargetMaskRawProg`, all
   with explicit `poly(2 ^ n)` fuel bounds whenever `bvm99Guard α e n = true`.
2. **Uniform Sparse Stage Tower & Outer Product Loop (`Section 2`):**
   - `stageLen α j` with unconditional disjointness of oracle query windows (`stageLen_hi_le_lo`),
     bit-length-safe capped tower compiler `cappedStageLenProg`,
   - `foldMaskProg` (exact `maskOfBits` compiler), `stageSetupProg` (unified `(params, (bucket, qs_s))`
     compiler), and `stageProdLoopProg` (reusable outer martingale product loop for both `p`- and
     `p₂`-uniform martingale families).
-/

set_option autoImplicit false

namespace PNP.BvM99StageCompilerCore

open PNP.BvM99MeasureAndQueryHardnessCore
open PNP.BvM99ClassMeasureAndBucketCore
open PNP.BvM99BucketCompilerCore

/-! ## Section 1: Guarded Bounds and Polynomial-in-`2 ^ n` Bucket/Majority Compilers -/

/-- Packed parameter tuple `((code_q, (q, fq)), ((code_e, fe), (m, (n, 2 ^ n))))` used by all
guarded stage compilers at reduction code `e` and input length `n`. -/
def stageParamsVal (α : ℚ) (e n : ℕ) : Val :=
  let (code_q, code_e, C, cq, kq, ce, ke) := decodeRed7 e
  let q := qBound α C n
  let B := 2 ^ n
  let fq := cq * cappedPow (n + 1) kq B
  let fe := ce * cappedPow (n + q + 1) ke B
  let m := shortLen α C n
  .pair (.pair (.nat code_q) (.pair (.nat q) (.nat fq)))
    (.pair (.pair (.nat code_e) (.nat fe)) (.pair (.nat m) (.pair (.nat n) (.nat B))))

/-- Exact structural bounds implied by `bvm99Guard α e n = true` relative to `B = 2 ^ n`. -/
theorem bvm99Guard_B_bounds {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) {e n : ℕ}
    (hg : bvm99Guard α e n = true) :
    let (code_q, code_e, C, cq, kq, ce, ke) := decodeRed7 e
    let q := qBound α C n
    let m := shortLen α C n
    let B := 2 ^ n
    let fq := cq * cappedPow (n + 1) kq B
    let fe := ce * cappedPow (n + q + 1) ke B
    1 ≤ B ∧ e ≤ B ∧ code_q ≤ B ∧ code_e ≤ B ∧ C ≤ B ∧ cq ≤ B ∧ kq ≤ B ∧ ce ≤ B ∧ ke ≤ B ∧
    q ≤ n ∧ n ≤ B ∧ 6 * (q + 1) ≤ n ∧ m ≤ n ∧ 2 ^ (q + 1) ≤ B ∧ fq ≤ B ∧ fe ≤ B := by
  have hsp := (bvm99Guard_spec hα0 hα1 e n).1 hg
  have hd := decodeRed7_spec 0 0 0 0 0 0 0 e
  have hg' := hg
  unfold bvm99Guard at hg'
  rcases hdec : decodeRed7 e with ⟨code_q, code_e, C, cq, kq, ce, ke⟩
  rw [hdec] at hsp hd hg'
  dsimp only at hsp hd hg' ⊢
  have hg_and := of_decide_eq_true hg'
  have h1B : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  have hqn : qBound α C n ≤ n := qBound_le α C n
  have hnB : n ≤ 2 ^ n := nat_le_two_pow n
  have hmn : shortLen α C n ≤ n := Nat.div_le_self n _
  have h2q : 2 ^ (qBound α C n + 1) ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨h1B, hsp.1, le_trans hd.2.1 hsp.1, le_trans hd.2.2.1 hsp.1,
    le_trans hd.2.2.2.1 hsp.1, le_trans hd.2.2.2.2.1 hsp.1, le_trans hd.2.2.2.2.2.1 hsp.1,
    le_trans hd.2.2.2.2.2.2.1 hsp.1, le_trans hd.2.2.2.2.2.2.2 hsp.1,
    hqn, hnB, hsp.2.1, hmn, h2q, hg_and.2.2.1, hg_and.2.2.2⟩

/-- Bucket and short-query consequences of `bvm99Guard α e n = true`. -/
theorem bvm99Guard_bucket_spec {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) {e n : ℕ}
    (hg : bvm99Guard α e n = true) :
    let (_, _, C, _, _, _, _) := decodeRed7 e
    let q := qBound α C n
    let m := shortLen α C n
    let bucket := findBucket (simQ α e n) m q n
    let qs_s := shortQueries m (simQ α e n (bucket.getD 0 []))
    bucket.length = q + 1 ∧ bucket.Nodup ∧
    (∀ x ∈ bucket, x.length = n) ∧
    (∀ x ∈ bucket, ∀ y ∈ bucket, shortQueries m (simQ α e n x) = shortQueries m (simQ α e n y)) ∧
    qs_s.length ≤ q ∧ qs_s.length < bucket.length ∧ 2 ^ qs_s.length ≤ 2 ^ n := by
  have hb := bvm99Guard_B_bounds hα0 hα1 hg
  rcases hdec : decodeRed7 e with ⟨code_q, code_e, C, cq, kq, ce, ke⟩
  rw [hdec] at hb
  dsimp only at hb ⊢
  have hC_eq : cantorFst (cantorSnd (cantorSnd e)) = C := by
    have := congrArg (fun t => t.2.2.1) hdec
    simpa [decodeRed7] using this
  have h6q : 6 * (qBound α C n + 1) ≤ n := hb.2.2.2.2.2.2.2.2.2.2.2.1
  have h2q : 2 ^ (qBound α C n + 1) ≤ 2 ^ n := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hQ : ∀ x : Word, x.length = n → (simQ α e n x).length ≤ qBound α C n := fun x _ => by
    have h1 := (simQ_bounds α e n x).1
    rwa [hC_eq] at h1
  have hpig := bvm99_short_query_bucket_pigeonhole (Q := simQ α e n) h6q rfl hQ
  dsimp only at hpig
  have hqs_le : (shortQueries (shortLen α C n)
      (simQ α e n ((findBucket (simQ α e n) (shortLen α C n) (qBound α C n) n).getD 0 []))).length
      ≤ qBound α C n := by
    have h1 := (shortLongQueries_spec (shortLen α C n)
      (simQ α e n ((findBucket (simQ α e n) (shortLen α C n) (qBound α C n) n).getD 0 []))).2.1
    have h2 := (simQ_bounds α e n
      ((findBucket (simQ α e n) (shortLen α C n) (qBound α C n) n).getD 0 [])).1
    rw [hC_eq] at h2
    exact le_trans h1 h2
  have h2s : 2 ^ (shortQueries (shortLen α C n)
      (simQ α e n ((findBucket (simQ α e n) (shortLen α C n) (qBound α C n) n).getD 0 []))).length
      ≤ 2 ^ n :=
    le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ_of_le hqs_le)) h2q
  have hblen := hpig.1
  exact ⟨hpig.1, hpig.2.1, hpig.2.2.1, hpig.2.2.2, hqs_le,
    hblen ▸ Nat.lt_succ_of_le hqs_le, h2s⟩

/-- Bit-size bound for `stageParamsVal α e n` whenever `bvm99Guard α e n = true`. -/
theorem valSize_stageParamsVal {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) {e n : ℕ}
    (hg : bvm99Guard α e n = true) :
    valSize (stageParamsVal α e n) ≤ 10 * (2 ^ n + 1) + 12 := by
  have hb := bvm99Guard_B_bounds hα0 hα1 hg
  rcases hdec : decodeRed7 e with ⟨code_q, code_e, C, cq, kq, ce, ke⟩
  rw [hdec] at hb
  dsimp only [stageParamsVal]
  rw [hdec]; dsimp only
  simp only [valSize_pair]
  have h1 : valSize (.nat code_q) ≤ 2 ^ n + 1 := le_trans (valSize_nat_le _) (by omega)
  have h2 : valSize (.nat (qBound α C n)) ≤ 2 ^ n + 1 := le_trans (valSize_nat_le _) (by omega)
  have h3 : valSize (.nat (cq * cappedPow (n + 1) kq (2 ^ n))) ≤ 2 ^ n + 1 :=
    le_trans (valSize_nat_le _) (by omega)
  have h4 : valSize (.nat code_e) ≤ 2 ^ n + 1 := le_trans (valSize_nat_le _) (by omega)
  have h5 : valSize (.nat (ce * cappedPow (n + qBound α C n + 1) ke (2 ^ n))) ≤ 2 ^ n + 1 :=
    le_trans (valSize_nat_le _) (by omega)
  have h6 : valSize (.nat (shortLen α C n)) ≤ 2 ^ n + 1 := le_trans (valSize_nat_le _) (by omega)
  have h7 : valSize (.nat n) ≤ 2 ^ n + 1 := le_trans (valSize_nat_le _) (by omega)
  have h8 : valSize (.nat (2 ^ n)) = n + 1 := valSize_nat_pow2 n
  omega

/-- Elementary `valSize` upper bound for pairs. -/
theorem valSize_pair_le {a b : Val} {A B : ℕ} (ha : valSize a ≤ A) (hb : valSize b ≤ B) :
    valSize (.pair a b) ≤ A + B + 1 := by
  rw [valSize_pair]; omega

/-- Elementary `valSize` upper bound for natural numbers below a bound. -/
theorem valSize_nat_le_of_le {a B : ℕ} (h : a ≤ B) : valSize (.nat a) ≤ B + 1 :=
  le_trans (valSize_nat_le a) (Nat.succ_le_succ h)

/-- Opaque-constant-safe distribution helper `(a + k * b + c) * P`. -/
theorem nat_mul3_add (a k b c P : ℕ) : (a + k * b + c) * P = a * P + k * (b * P) + c * P := by
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]

/-- Opaque-constant-safe distribution helper `(a + b + k * c + d) * P`. -/
theorem nat_mul4_add (a b k c d P : ℕ) :
    (a + b + k * c + d) * P = a * P + b * P + k * (c * P) + d * P := by
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]

/-- Opaque-constant-safe distribution helper `(k1 * a + b + k2 * c + d) * P`. -/
theorem nat_mul4_add2 (k1 a b k2 c d P : ℕ) :
    (k1 * a + b + k2 * c + d) * P = k1 * (a * P) + b * P + k2 * (c * P) + d * P := by
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]

/-- Opaque-constant-safe distribution helper `(k1 * a + k2 * b + k3 * c + d) * P`. -/
theorem nat_mul4_add2b (k1 a k2 b k3 c d P : ℕ) :
    (k1 * a + k2 * b + k3 * c + d) * P =
      k1 * (a * P) + k2 * (b * P) + k3 * (c * P) + d * P := by
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]

/-- Opaque-constant-safe distribution helper for `polyFuelProg_cost_simple` bounds. -/
theorem nat_polyFuel_split (c a b d P : ℕ) :
    (c * a + b + d) * P = a * (c * P) + (b + d) * P := by
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc c a P, Nat.mul_left_comm c a P,
    Nat.add_assoc, ← Nat.add_mul]

/-- Opaque-constant-safe distribution helper `(a + b + c) * P`. -/
theorem nat_mul3_plain (a b c P : ℕ) : (a + b + c) * P = a * P + b * P + c * P := by
  rw [Nat.add_mul, Nat.add_mul]

/-- Opaque-constant-safe distribution helper `(a + k * b + c + d + e) * P` for `majBitRawConstPack.1`. -/
theorem nat_mul5_maj (a b c d e P : ℕ) :
    (a + 2 * b + c + d + e) * P = a * P + 2 * (b * P) + c * P + d * P + e * P := by
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]

/-- Opaque-constant-safe distribution helper `(a + k * b) * P` for `cappedStageLen`. -/
theorem nat_mul2_scale (a k b P : ℕ) : (a + k * b) * P = a * P + k * (b * P) := by
  rw [Nat.add_mul, Nat.mul_assoc]

/-- Opaque-constant-safe split helper `(a + k * b) * (j + 1) * P`. -/
theorem nat_mul2_succ_split (a k b j P : ℕ) :
    (a + k * b) * (j + 1) * P = j * ((a + k * b) * P) + a * P + k * (b * P) := by
  rw [Nat.mul_succ, Nat.add_mul, Nat.mul_right_comm (a + k * b) j P, Nat.mul_comm ((a + k * b) * P) j,
    Nat.add_mul a (k * b) P, Nat.mul_assoc k b P, Nat.add_assoc]

/-- Opaque-constant-safe distribution helper for `stageSetupConst`. -/
theorem nat_mul7_setup (p1 p2 p3 c1 c2 c3 d P : ℕ) :
    (p1 + p2 + p3 + 40 * (c1 + c2 + c3) + d) * P =
      p1 * P + p2 * P + p3 * P + 40 * (c1 * P) + 40 * (c2 * P) + 40 * (c3 * P) + d * P := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- Opaque-constant-safe `3 * (c * 18 * P) = 54 * (c * P)`. -/
theorem nat_mul_3_18 (c P : ℕ) : 3 * (c * 18 * P) = 54 * (c * P) := by
  rw [Nat.mul_right_comm c 18 P, Nat.mul_comm (c * P) 18, ← Nat.mul_assoc 3 18 (c * P)]

/-- Opaque-constant-safe `(c * 18 * (2 + 1) + b + d) * P = 54 * (c * P) + (b + d) * P`. -/
theorem nat_polyFuel_split_18 (c b d P : ℕ) :
    (c * 18 * (2 + 1) + b + d) * P = 54 * (c * P) + (b + d) * P := by
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc c 18 3, Nat.mul_comm c 54, Nat.mul_assoc 54 c P,
    Nat.add_assoc, ← Nat.add_mul]

/-- Fast step bound `2 * (B + 1) ^ k ≤ (B + 1) ^ (k + 1)` for `1 ≤ B`. -/
theorem two_mul_succ_pow_le {B : ℕ} (h1B : 1 ≤ B) (k : ℕ) :
    2 * (B + 1) ^ k ≤ (B + 1) ^ (k + 1) := by
  rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)

/-- Fast lower bound `2 ^ k ≤ (B + 1) ^ k` for `1 ≤ B`. -/
theorem two_pow_le_succ_pow {B : ℕ} (h1B : 1 ≤ B) (k : ℕ) :
    2 ^ k ≤ (B + 1) ^ k :=
  Nat.pow_le_pow_left (by omega) k

/-- Quadratic `valSize` upper bound for lists of words of bounded length and count. -/
theorem valSize_wordList_le_sq {ws : List Word} {B : ℕ}
    (hlen : ws.length ≤ B) (hw : ∀ w ∈ ws, w.length ≤ B) :
    valSize (.list (ws.map Val.word)) ≤ (B + 1) ^ 2 := by
  have h1 := valSize_wordList_le ws B hw
  have h2 : ws.length * (B + 2) ≤ B * (B + 2) := Nat.mul_le_mul_right _ hlen
  have h3 : B * (B + 2) + 1 = (B + 1) ^ 2 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add]; omega
  omega

private theorem succ_pow_mono {B k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : (B + 1) ^ k₁ ≤ (B + 1) ^ k₂ :=
  Nat.pow_le_pow_right (Nat.le_add_left 1 B) hk

private theorem one_le_succ_pow (B k : ℕ) : 1 ≤ (B + 1) ^ k :=
  Nat.one_le_pow k (B + 1) (Nat.succ_pos B)

private theorem mul_succ_pow_mono {B k₁ k₂ : ℕ} (x : ℕ) (hk : k₁ ≤ k₂) :
    x * (B + 1) ^ k₁ ≤ x * (B + 1) ^ k₂ :=
  Nat.mul_le_mul_left x (succ_pow_mono hk)

private theorem mul_succ_pow_one_le {B k : ℕ} (x : ℕ) (hk : 1 ≤ k) :
    x * (B + 1) ≤ x * (B + 1) ^ k := by
  simpa only [pow_one] using mul_succ_pow_mono x hk

private theorem le_mul_succ_pow (x B k : ℕ) : x ≤ x * (B + 1) ^ k :=
  Nat.le_mul_of_pos_right x (one_le_succ_pow B k)

private theorem runsIn_mono_r {H : Oracle} {p : WordProg} {env : List Val} {v : Val} {c c' : ℕ}
    (h : RunsIn H p env v c) (hc : c ≤ c') : RunsIn H p env v c' := runsIn_mono hc h

private theorem valSize_log_le {x B : ℕ} (hx : Nat.log 2 x ≤ B) : valSize (.nat x) ≤ B + 1 := by
  simp only [valSize]; exact Nat.succ_le_succ hx

private theorem valSize_word_le {w : Word} {B : ℕ} (hw : w.length ≤ B) : valSize (.word w) ≤ B + 1 := by
  simp only [valSize]; exact Nat.succ_le_succ hw

private theorem valSize_bvmParams_le {code_q q fq code_e fe m n B : ℕ}
    (hcq : Nat.log 2 code_q ≤ B) (hq : q ≤ B) (hfq : fq ≤ B)
    (hce : Nat.log 2 code_e ≤ B) (hfe : fe ≤ B) (hm : m ≤ B) (hn : n ≤ B) :
    valSize (.pair (.pair (.nat code_q) (.pair (.nat q) (.nat fq)))
      (.pair (.pair (.nat code_e) (.nat fe)) (.pair (.nat m) (.pair (.nat n) (.nat B))))) ≤
      8 * B + 15 := by
  have h1 := valSize_log_le hcq; have h2 := valSize_nat_le_of_le hq
  have h3 := valSize_nat_le_of_le hfq; have h4 := valSize_log_le hce
  have h5 := valSize_nat_le_of_le hfe; have h6 := valSize_nat_le_of_le hm
  have h7 := valSize_nat_le_of_le hn; have h8 := valSize_nat_le_of_le (le_refl B)
  simp only [valSize_pair]; omega

private theorem runsIn_polyCall_pow {H : Oracle} {env : List Val} {p nExpr argExpr : WordProg}
    {vx out : Val} {B c k cn ca f A K_tot ca_hi C_out : ℕ}
    (hn : RunsIn H nExpr env (.nat B) cn) (ha : RunsIn H argExpr env vx ca)
    (hp : RunsIn (fun _ => false) p [vx] out f) (hf : f ≤ c * (B + 1) ^ k)
    (h1A : 1 ≤ A) (hBP : B + 1 ≤ A * (B + 1) ^ k) (hcn : cn ≤ A * (B + 1) ^ k)
    (hca : ca ≤ ca_hi) (hK : c * (A + 4) + k * (2 * A + 3 * k * A + 10) + 12 ≤ K_tot)
    (h_out : progCodeSize p + K_tot * (B + 1) ^ k + ca_hi + 6 ≤ C_out) :
    RunsIn H (callPureProg p (polyFuelProg c k nExpr) argExpr) env out C_out := by
  have hpow : (B + 1) ^ k ≤ A * (B + 1) ^ k := Nat.le_mul_of_pos_left _ h1A
  have hpf := polyFuelProg_cost_simple (cn := cn) (n := B) (c := c) (k := k) (A := A)
    (P := (B + 1) ^ k) (one_le_succ_pow B k) hBP hcn hpow
  have hcall := runsIn_callPureProg_le (runsIn_polyFuelProg hn c k) ha (runsIn_mono hf hp)
  have h1 : (c * (A + 1) + k * (2 * A + 3 * k * A + 10) + 12) * (B + 1) ^ k +
      3 * (c * (B + 1) ^ k) ≤ K_tot * (B + 1) ^ k := by
    have ha' : c * (A + 1) + 3 * c = c * (A + 4) := by rw [Nat.mul_add, Nat.mul_add]; omega
    have h2 := Nat.mul_le_mul_right ((B + 1) ^ k)
      (by omega : c * (A + 1) + k * (2 * A + 3 * k * A + 10) + 12 + 3 * c ≤ K_tot)
    rwa [Nat.add_mul, Nat.mul_assoc 3 c _] at h2
  exact runsIn_mono (by omega) hcall

private theorem runsIn_polyCall_40 {H : Oracle} {env : List Val} {p nExpr argExpr : WordProg}
    {vx out : Val} {B c k cn ca f A D ca_hi C_out : ℕ}
    (hn : RunsIn H nExpr env (.nat B) cn) (ha : RunsIn H argExpr env vx ca)
    (hp : RunsIn (fun _ => false) p [vx] out f) (hf : f ≤ c * (B + 1) ^ k)
    (hA : A ≤ 36) (h1A : 1 ≤ A) (hBP : B + 1 ≤ A * (B + 1) ^ k) (hcn : cn ≤ A * (B + 1) ^ k)
    (hca : ca ≤ ca_hi) (hD : k * (2 * A + 3 * k * A + 10) + 12 ≤ D)
    (h_out : progCodeSize p + 40 * (c * (B + 1) ^ k) + D * (B + 1) ^ k + ca_hi + 6 ≤ C_out) :
    RunsIn H (callPureProg p (polyFuelProg c k nExpr) argExpr) env out C_out := by
  have hpow : (B + 1) ^ k ≤ A * (B + 1) ^ k := Nat.le_mul_of_pos_left _ h1A
  have hpf := polyFuelProg_cost_simple (cn := cn) (n := B) (c := c) (k := k) (A := A)
    (P := (B + 1) ^ k) (one_le_succ_pow B k) hBP hcn hpow
  have hcall := runsIn_callPureProg_le (runsIn_polyFuelProg hn c k) ha (runsIn_mono hf hp)
  have h40 : (c * (A + 1) + k * (2 * A + 3 * k * A + 10) + 12) * (B + 1) ^ k +
      3 * (c * (B + 1) ^ k) ≤ 40 * (c * (B + 1) ^ k) + D * (B + 1) ^ k := by
    have h1a : c * (A + 1) ≤ 37 * c :=
      (Nat.mul_le_mul_left c (by omega : A + 1 ≤ 37)).trans_eq (Nat.mul_comm c 37)
    have h1 : c * (A + 1) + k * (2 * A + 3 * k * A + 10) + 12 + 3 * c ≤ 40 * c + D := by omega
    have h2 := Nat.mul_le_mul_right ((B + 1) ^ k) h1
    rw [Nat.add_mul _ D, Nat.add_mul _ (3 * c), Nat.mul_assoc 3 c, Nat.mul_assoc 40 c] at h2
    exact h2
  exact runsIn_mono (by omega) hcall

private theorem valSize_mem_list_le {u : Val} {vs : List Val} (hu : u ∈ vs) :
    valSize u ≤ valSize (.list vs) := by
  have hfold : ∀ (xs : List Val) (acc : ℕ),
      ∀ z ∈ xs, valSize z ≤ xs.foldl (fun a z => a + valSize z + 1) acc := by
    intro xs; induction xs with
    | nil => intro _ _ hz; cases hz
    | cons a xs ih =>
      intro acc z hz; rw [List.foldl_cons]
      rcases List.mem_cons.mp hz with rfl | htl
      · have hmono : ∀ (ys : List Val) (s : ℕ), s ≤ ys.foldl (fun a w => a + valSize w + 1) s := by
          intro ys; induction ys with
          | nil => intro s; exact le_refl s
          | cons y ys ihy => intro s; rw [List.foldl_cons]; exact le_trans (by omega) (ihy _)
        exact le_trans (by omega) (hmono xs _)
      · exact ih _ z htl
  simpa [valSize] using hfold vs 1 u hu

private theorem valSize_bvmParams_chain {code_q q fq code_e fe m n B : ℕ}
    (hcq : Nat.log 2 code_q ≤ B) (hce : Nat.log 2 code_e ≤ B)
    (hq : q ≤ B) (hfq : fq ≤ B) (hfe : fe ≤ B) (hm : m ≤ B) (hn : n ≤ B) :
    valSize (.pair (.nat code_q) (.pair (.nat q) (.nat fq))) ≤ 3 * B + 5 ∧
    valSize (.pair (.nat code_e) (.nat fe)) ≤ 2 * B + 3 ∧
    valSize (.pair (.nat n) (.nat B)) ≤ 2 * B + 3 ∧
    valSize (.pair (.nat m) (.pair (.nat n) (.nat B))) ≤ 3 * B + 5 ∧
    valSize (.pair (.pair (.nat code_e) (.nat fe)) (.pair (.nat m) (.pair (.nat n) (.nat B)))) ≤ 5 * B + 9 ∧
    valSize (.pair (.pair (.nat code_q) (.pair (.nat q) (.nat fq)))
      (.pair (.pair (.nat code_e) (.nat fe)) (.pair (.nat m) (.pair (.nat n) (.nat B))))) ≤ 8 * B + 15 := by
  have h1 := valSize_log_le hcq; have h2 := valSize_nat_le_of_le hq
  have h3 := valSize_nat_le_of_le hfq; have h4 := valSize_log_le hce
  have h5 := valSize_nat_le_of_le hfe; have h6 := valSize_nat_le_of_le hm
  have h7 := valSize_nat_le_of_le hn; have h8 := valSize_nat_le_of_le (le_refl B)
  simp only [valSize_pair]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem runsIn_bvmParams_B {env : List Val} {vExpr : WordProg}
    {code_q q fq code_e fe m n B cv c_inp C : ℕ} {tail : Val}
    (hcq : Nat.log 2 code_q ≤ B) (hce : Nat.log 2 code_e ≤ B)
    (hq : q ≤ B) (hfq : fq ≤ B) (hfe : fe ≤ B) (hm : m ≤ B) (hn : n ≤ B)
    (hv : RunsIn (fun _ => false) vExpr env
      (.pair (.pair (.pair (.nat code_q) (.pair (.nat q) (.nat fq)))
        (.pair (.pair (.nat code_e) (.nat fe)) (.pair (.nat m) (.pair (.nat n) (.nat B))))) tail) cv)
    (hcv : cv ≤ c_inp) (hct : c_inp + 19 * B + 38 ≤ C) :
    RunsIn (fun _ => false)
      (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.unop .fst vExpr))))) env (.nat B) C := by
  rcases valSize_bvmParams_chain hcq hce hq hfq hfe hm hn with ⟨_, _, h3, h4, h5, h6⟩
  have hB := valSize_nat_le_of_le (le_refl B)
  exact runsIn_mono (by omega)
    (runsIn_snd (runsIn_snd (runsIn_snd (runsIn_snd (runsIn_fst hv)))))

/-- Tail sub-program of `stageParamsProg α` starting from `[q, d, B, (e, n)]`. -/
def stageParamsTailProg : WordProg :=
  .letIn (.binop .natMul
      (.unop .fst (.unop .snd (.unop .snd (.unop .snd (.var 1)))))
      (callPureProg cappedPowProg
        (polyFuelProg 2048 2 (.var 2))
        (.binop .mkPair
          (.binop .mkPair (.unop .natSucc (.unop .snd (.var 3)))
            (.unop .fst (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.var 1)))))))
          (.var 2))))
    (.letIn (.binop .natMul
        (.unop .fst (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.var 2)))))))
        (callPureProg cappedPowProg
          (polyFuelProg 2048 2 (.var 3))
          (.binop .mkPair
            (.binop .mkPair
              (.unop .natSucc (.binop .natAdd (.unop .snd (.var 4)) (.var 1)))
              (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.var 2))))))))
            (.var 3))))
      (.binop .mkPair
        (.binop .mkPair (.unop .fst (.var 3)) (.binop .mkPair (.var 2) (.var 1)))
        (.binop .mkPair
          (.binop .mkPair (.unop .fst (.unop .snd (.var 3))) (.var 0))
          (.binop .mkPair
            (.binop .natDiv (.unop .snd (.var 5))
              (.binop .natMul (.constNat 4) (.unop .natSucc (.var 2))))
            (.binop .mkPair (.unop .snd (.var 5)) (.var 4))))))

/-- Closed 1-argument `WordProg` computing `stageParamsVal α e n` from `[.pair (.nat e) (.nat n)]`
whenever `bvm99Guard α e n = true`. -/
def stageParamsProg (α : ℚ) : WordProg :=
  .letIn (.unop .natPow2 (.unop .snd (.var 0)))
    (.letIn (callPureProg decodeRed7Prog
        (polyFuelProg decodeRed7Const 2 (.var 0)) (.unop .fst (.var 1)))
      (.letIn (callPureProg (qBoundProg α)
          (polyFuelProg (qBoundConst α * 18) 2 (.var 1))
          (.binop .mkPair (.unop .fst (.unop .snd (.unop .snd (.var 0)))) (.unop .snd (.var 2))))
        stageParamsTailProg))

/-- Helper `RunsIn` bound for calling `cappedPowProg` and multiplying by a coefficient `c ≤ B`. -/
theorem runsIn_cappedMul_step {env : List Val} {cExpr baseExpr expExpr bExpr : WordProg}
    {c base exp B cc cbase cexp cB : ℕ} (h1B : 1 ≤ B) (hbase : base ≤ 2 * B + 1)
    (hexp : exp ≤ B) (hprod : c * cappedPow base exp B ≤ B)
    (hc : RunsIn (fun _ => false) cExpr env (.nat c) cc)
    (hbase_r : RunsIn (fun _ => false) baseExpr env (.nat base) cbase)
    (hexp_r : RunsIn (fun _ => false) expExpr env (.nat exp) cexp)
    (hB_r : RunsIn (fun _ => false) bExpr env (.nat B) cB)
    (hcB : cB ≤ 2 * (B + 1)) (hcosts : cc + cbase + cexp ≤ 128 * (B + 1)) :
    RunsIn (fun _ => false)
      (.binop .natMul cExpr
        (callPureProg cappedPowProg (polyFuelProg 2048 2 bExpr)
          (.binop .mkPair (.binop .mkPair baseExpr expExpr) bExpr)))
      env (.nat (c * cappedPow base exp B))
      ((progCodeSize cappedPowProg + 16000) * (B + 1) ^ 2) := by
  have hB1 : 2 * (B + 1) ≤ (B + 1) ^ 2 := by simpa only [pow_one] using two_mul_succ_pow_le h1B 1
  have hcp_inner : RunsIn (fun _ => false) cappedPowProg
      [.pair (.pair (.nat base) (.nat exp)) (.nat B)] (.nat (cappedPow base exp B))
      (2048 * (B + 1) ^ 2) := by
    refine runsIn_mono ?_ (runsIn_cappedPowProg base exp B)
    have h1 : Nat.log 2 base ≤ 2 * B + 1 := le_trans (log2_le_self _) hbase
    have h2 : Nat.log 2 exp ≤ B := le_trans (log2_le_self _) hexp
    have h3 : Nat.log 2 B ≤ B := log2_le_self B
    have h4 : Nat.log 2 base + Nat.log 2 exp + Nat.log 2 B + 16 ≤ 32 * (B + 1) := by omega
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 64 (by omega : exp + 1 ≤ B + 1)) h4
    exact le_trans hm (by
      rw [Nat.mul_assoc 64 (B + 1), Nat.mul_left_comm (B + 1) 32, ← Nat.mul_assoc 64 32, ← Nat.pow_two])
  have hvs_a : valSize (.pair (.pair (.nat base) (.nat exp)) (.nat B)) ≤ 4 * B + 6 := by
    have hb := valSize_nat_le_of_le hbase
    have he := valSize_nat_le_of_le hexp
    have hB := valSize_nat_le_of_le (le_refl B)
    simp only [valSize_pair]; omega
  have harg_le : RunsIn (fun _ => false) (.binop .mkPair (.binop .mkPair baseExpr expExpr) bExpr) env
      (.pair (.pair (.nat base) (.nat exp)) (.nat B)) (cbase + cexp + cB + 8 * B + 16) := by
    have hvs_a1 := valSize_pair_le (valSize_nat_le_of_le hbase) (valSize_nat_le_of_le hexp)
    have hvs_b := valSize_nat_le_of_le hbase
    have hvs_e := valSize_nat_le_of_le hexp
    have hvs_B := valSize_nat_le_of_le (le_refl B)
    refine runsIn_mono_r (runsIn_mkPair (runsIn_mkPair hbase_r hexp_r) hB_r) ?_
    omega
  have hcall : RunsIn (fun _ => false)
      (callPureProg cappedPowProg (polyFuelProg 2048 2 bExpr)
        (.binop .mkPair (.binop .mkPair baseExpr expExpr) bExpr))
      env (.nat (cappedPow base exp B)) (progCodeSize cappedPowProg + 14800 * (B + 1) ^ 2) := by
    refine runsIn_polyCall_pow (A := 2) (K_tot := 14400) hB_r harg_le hcp_inner (le_refl _)
      (by decide) (by omega) (by omega) (le_refl _) (by decide) ?_
    have hB_sq : 4 ≤ (B + 1) ^ 2 := two_pow_le_succ_pow h1B 2
    have h140 : cbase + cexp + cB + 8 * B + 16 ≤ 144 * (B + 1) := by omega
    have h72 : 144 * (B + 1) ≤ 72 * (B + 1) ^ 2 := by
      rw [show 144 * (B + 1) = 72 * (2 * (B + 1)) from by omega]
      exact Nat.mul_le_mul_left 72 hB1
    omega
  refine runsIn_mono ?_ (runsIn_natMul hc hcall)
  have hvs_p := valSize_nat_le_of_le hprod
  have hpc := le_mul_succ_pow (progCodeSize cappedPowProg) B 2
  have hdist := Nat.add_mul (progCodeSize cappedPowProg) 16000 ((B + 1) ^ 2)
  have hB_sq : 4 ≤ (B + 1) ^ 2 := two_pow_le_succ_pow h1B 2
  rw [hdist]
  generalize progCodeSize cappedPowProg = pC at hpc ⊢
  omega

/-- Uniform cubic fuel constant for `stageParamsProg α`. -/
def stageParamsConstPack (α : ℚ) : { n : ℕ // n =
    progCodeSize decodeRed7Prog + progCodeSize (qBoundProg α) + 2 * progCodeSize cappedPowProg +
      8 * decodeRed7Const + 128 * qBoundConst α + 65536 } :=
  ⟨progCodeSize decodeRed7Prog + progCodeSize (qBoundProg α) + 2 * progCodeSize cappedPowProg +
    8 * decodeRed7Const + 128 * qBoundConst α + 65536, rfl⟩

/-- `stageParamsProg α` is oracle-free. -/
theorem stageParamsProg_isOracleFree (α : ℚ) : (stageParamsProg α).IsOracleFree := by
  simp only [stageParamsProg, stageParamsTailProg, callPureProg, polyFuelProg, powProg,
    WordProg.IsOracleFree, and_self]

/-- Quadratic fuel bound for `stageParamsTailProg` given bounded unpacked parameters. -/
theorem runsIn_stageParamsTailProg {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) {e n : ℕ}
    (hg : bvm99Guard α e n = true) :
    let (_, _, C, _, _, _, _) := decodeRed7 e
    RunsIn (fun _ => false) stageParamsTailProg
      [.nat (qBound α C n), decodeRed7Val e, .nat (2 ^ n), .pair (.nat e) (.nat n)]
      (stageParamsVal α e n)
      ((2 * progCodeSize cappedPowProg + 36000) * (2 ^ n + 1) ^ 2) := by
  have hb := bvm99Guard_B_bounds hα0 hα1 hg
  rcases hdec : decodeRed7 e with ⟨code_q, code_e, C, cq, kq, ce, ke⟩
  rw [hdec] at hb
  dsimp only at hb ⊢
  let B := 2 ^ n
  let q := qBound α C n
  let m := shortLen α C n
  let fq := cq * cappedPow (n + 1) kq B
  let fe := ce * cappedPow (n + q + 1) ke B
  have h1B : 1 ≤ B := hb.1
  have heB : e ≤ B := hb.2.1
  have hcqB : code_q ≤ B := hb.2.2.1
  have hceB : code_e ≤ B := hb.2.2.2.1
  have hCB : C ≤ B := hb.2.2.2.2.1
  have hcq_b : cq ≤ B := hb.2.2.2.2.2.1
  have hkq_b : kq ≤ B := hb.2.2.2.2.2.2.1
  have hce_b : ce ≤ B := hb.2.2.2.2.2.2.2.1
  have hke_b : ke ≤ B := hb.2.2.2.2.2.2.2.2.1
  have hqn : q ≤ n := hb.2.2.2.2.2.2.2.2.2.1
  have hnB : n ≤ B := hb.2.2.2.2.2.2.2.2.2.2.1
  have hmn : m ≤ n := hb.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfqB : fq ≤ B := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfeB : fe ≤ B := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hB1 : 2 * (B + 1) ≤ (B + 1) ^ 2 := by simpa only [pow_one] using two_mul_succ_pow_le h1B 1
  have hB_sq : 4 ≤ (B + 1) ^ 2 := two_pow_le_succ_pow h1B 2
  let inp : Val := .pair (.nat e) (.nat n)
  let env3 : List Val := [.nat q, decodeRed7Val e, .nat B, inp]
  have hvs_e := valSize_nat_le_of_le heB
  have hvs_n := valSize_nat_le_of_le hnB
  have hvs_B : valSize (.nat B) ≤ B + 1 := by dsimp only [B]; rw [valSize_nat_pow2]; omega
  have hvs_inp : valSize inp ≤ 2 * B + 3 := le_trans (valSize_pair_le hvs_e hvs_n) (by omega)
  have hvs_ce_n := valSize_nat_le_of_le hce_b
  have hvs_ke_n := valSize_nat_le_of_le hke_b
  have hvs_cq_n := valSize_nat_le_of_le hcq_b
  have hvs_kq_n := valSize_nat_le_of_le hkq_b
  have hvs_C_n := valSize_nat_le_of_le hCB
  have hvs_codee_n := valSize_nat_le_of_le hceB
  have hvs_codeq_n := valSize_nat_le_of_le hcqB
  have hvs_d5 := valSize_pair_le hvs_ce_n hvs_ke_n
  have hvs_d4 := valSize_pair_le hvs_kq_n hvs_d5
  have hvs_d3 := valSize_pair_le hvs_cq_n hvs_d4
  have hvs_d2 := valSize_pair_le hvs_C_n hvs_d3
  have hvs_d1 := valSize_pair_le hvs_codee_n hvs_d2
  have hvs_d : valSize (decodeRed7Val e) ≤ 7 * B + 14 := by
    simp only [decodeRed7Val, hdec]
    exact le_trans (valSize_pair_le hvs_codeq_n hvs_d1) (by omega)
  have hcB_le : valSize (.nat B) + 1 ≤ 2 * (B + 1) := by omega
  have hvs_n1 : valSize (.nat (n + 1)) ≤ B + 2 := valSize_nat_le_of_le (by omega)
  have hvs_q_n := valSize_nat_le_of_le (le_trans hqn hnB)
  have hvs_nq : valSize (.nat (n + q)) ≤ 2 * B + 1 := valSize_nat_le_of_le (by omega)
  have hvs_nq1 : valSize (.nat (n + q + 1)) ≤ 2 * B + 2 := valSize_nat_le_of_le (by omega)
  have h3v1' : RunsIn (fun _ => false) (.var 1) env3
      (.pair (.nat code_q) (.pair (.nat code_e) (.pair (.nat C) (.pair (.nat cq)
        (.pair (.nat kq) (.pair (.nat ce) (.nat ke)))))))
      (valSize (decodeRed7Val e) + 1) := by
    have h : RunsIn (fun _ => false) (.var 1) env3 (decodeRed7Val e)
        (valSize (decodeRed7Val e) + 1) := runsIn_var_eq rfl
    simpa [decodeRed7Val, hdec] using h
  have h3v2 : RunsIn (fun _ => false) (.var 2) env3 (.nat B) (valSize (.nat B) + 1) := runsIn_var_eq rfl
  have h3v3 : RunsIn (fun _ => false) (.var 3) env3 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hfq_cost := runsIn_cappedMul_step h1B (by omega : n + 1 ≤ 2 * B + 1) hkq_b hfqB
    (runsIn_fst (runsIn_snd (runsIn_snd (runsIn_snd h3v1'))))
    (runsIn_natSucc (runsIn_snd h3v3))
    (runsIn_fst (runsIn_snd (runsIn_snd (runsIn_snd (runsIn_snd h3v1')))))
    h3v2 hcB_le (by clear h3v1' h3v2 h3v3; omega)
  let env4 := Val.nat fq :: env3
  have h4v1 : RunsIn (fun _ => false) (.var 1) env4 (.nat q) (valSize (.nat q) + 1) := runsIn_var_eq rfl
  have h4v2' : RunsIn (fun _ => false) (.var 2) env4
      (.pair (.nat code_q) (.pair (.nat code_e) (.pair (.nat C) (.pair (.nat cq)
        (.pair (.nat kq) (.pair (.nat ce) (.nat ke)))))))
      (valSize (decodeRed7Val e) + 1) := by
    have h : RunsIn (fun _ => false) (.var 2) env4 (decodeRed7Val e)
        (valSize (decodeRed7Val e) + 1) := runsIn_var_eq rfl
    simpa [decodeRed7Val, hdec] using h
  have h4v3 : RunsIn (fun _ => false) (.var 3) env4 (.nat B) (valSize (.nat B) + 1) := runsIn_var_eq rfl
  have h4v4 : RunsIn (fun _ => false) (.var 4) env4 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hfe_cost := runsIn_cappedMul_step h1B (by omega : n + q + 1 ≤ 2 * B + 1) hke_b hfeB
    (runsIn_fst (runsIn_snd (runsIn_snd (runsIn_snd (runsIn_snd (runsIn_snd h4v2'))))))
    (runsIn_natSucc (runsIn_natAdd (runsIn_snd h4v4) h4v1))
    (runsIn_snd (runsIn_snd (runsIn_snd (runsIn_snd (runsIn_snd (runsIn_snd h4v2'))))))
    h4v3 hcB_le (by clear h3v1' h3v2 h3v3 hfq_cost h4v1 h4v2' h4v3 h4v4; omega)
  let env5 := Val.nat fe :: env4
  have h5v0 : RunsIn (fun _ => false) (.var 0) env5 (.nat fe) (valSize (.nat fe) + 1) := runsIn_var_eq rfl
  have h5v1 : RunsIn (fun _ => false) (.var 1) env5 (.nat fq) (valSize (.nat fq) + 1) := runsIn_var_eq rfl
  have h5v2 : RunsIn (fun _ => false) (.var 2) env5 (.nat q) (valSize (.nat q) + 1) := runsIn_var_eq rfl
  have h5v3' : RunsIn (fun _ => false) (.var 3) env5
      (.pair (.nat code_q) (.pair (.nat code_e) (.pair (.nat C) (.pair (.nat cq)
        (.pair (.nat kq) (.pair (.nat ce) (.nat ke)))))))
      (valSize (decodeRed7Val e) + 1) := by
    have h : RunsIn (fun _ => false) (.var 3) env5 (decodeRed7Val e)
        (valSize (decodeRed7Val e) + 1) := runsIn_var_eq rfl
    simpa [decodeRed7Val, hdec] using h
  have h5v4 : RunsIn (fun _ => false) (.var 4) env5 (.nat B) (valSize (.nat B) + 1) := runsIn_var_eq rfl
  have h5v5 : RunsIn (fun _ => false) (.var 5) env5 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hm_run0 := runsIn_natDiv (runsIn_snd h5v5)
    (runsIn_natMul (runsIn_constNat (fun _ => false) env5 4) (runsIn_natSucc h5v2))
  have hm_eq : n / (4 * (q + 1)) = m := rfl
  rw [hm_eq] at hm_run0
  have hm_run : RunsIn (fun _ => false)
      (.binop .natDiv (.unop .snd (.var 5))
        (.binop .natMul (.constNat 4) (.unop .natSucc (.var 2))))
      env5 (.nat m) (20 * B + 34) := by
    refine runsIn_mono_r hm_run0 ?_
    have hvs_q1 : valSize (.nat (q + 1)) ≤ B + 2 := valSize_nat_le_of_le (by omega)
    have hvs_4q1 : valSize (.nat (4 * (q + 1))) ≤ 4 * B + 5 := valSize_nat_le_of_le (by omega)
    have hvs_4 : valSize (.nat 4) ≤ 5 := valSize_nat_le 4
    have hvs_m := valSize_nat_le_of_le (le_trans hmn hnB)
    clear h3v1' h3v2 h3v3 hfq_cost h4v1 h4v2' h4v3 h4v4 hfe_cost h5v0 h5v1 h5v2 h5v3' h5v4 h5v5
      hm_run0 hb hdec
    omega
  have hout := runsIn_mkPair
    (runsIn_mkPair (runsIn_fst h5v3') (runsIn_mkPair h5v2 h5v1))
    (runsIn_mkPair (runsIn_mkPair (runsIn_fst (runsIn_snd h5v3')) h5v0)
      (runsIn_mkPair hm_run (runsIn_mkPair (runsIn_snd h5v5) h5v4)))
  have hout_eq :
      Val.pair (.pair (.nat code_q) (.pair (.nat q) (.nat fq)))
        (.pair (.pair (.nat code_e) (.nat fe)) (.pair (.nat m) (.pair (.nat n) (.nat B)))) =
      stageParamsVal α e n := by simp only [stageParamsVal, hdec]; rfl
  rw [hout_eq] at hout
  have hvs_out : valSize (stageParamsVal α e n) ≤ 10 * (B + 1) + 12 := valSize_stageParamsVal hα0 hα1 hg
  have hvs_fq := valSize_nat_le_of_le hfqB
  have hvs_fe := valSize_nat_le_of_le hfeB
  have hvs_m := valSize_nat_le_of_le (le_trans hmn hnB)
  have h_hout := runsIn_mono_r hout (c' := 100 * B + 200) (by
    clear h3v1' h3v2 h3v3 hfq_cost h4v1 h4v2' h4v3 h4v4 hfe_cost h5v0 h5v1 h5v2 h5v3' h5v4 h5v5
      hm_run hm_run0 hout hb hdec
    simp only [valSize_pair] at *
    omega)
  refine runsIn_mono ?_ (runsIn_letIn hfq_cost (runsIn_letIn hfe_cost h_hout))
  clear h3v1' h3v2 h3v3 hfq_cost h4v1 h4v2' h4v3 h4v4 hfe_cost h5v0 h5v1 h5v2 h5v3' h5v4 h5v5
    hm_run hm_run0 hout h_hout hb hdec
  have hdist1 : (2 * progCodeSize cappedPowProg + 36000) * (B + 1) ^ 2 =
      2 * (progCodeSize cappedPowProg * (B + 1) ^ 2) + 36000 * (B + 1) ^ 2 := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have hdist2 := Nat.add_mul (progCodeSize cappedPowProg) 16000 ((B + 1) ^ 2)
  rw [hdist1, hdist2]
  generalize progCodeSize cappedPowProg = pC
  omega

/-- Cubic-in-`2 ^ n` fuel bound for `stageParamsProg α` when `bvm99Guard α e n = true`. -/
theorem runsIn_stageParamsProg {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) {e n : ℕ}
    (hg : bvm99Guard α e n = true) :
    RunsIn (fun _ => false) (stageParamsProg α) [.pair (.nat e) (.nat n)]
      (stageParamsVal α e n) ((stageParamsConstPack α).1 * (2 ^ n + 1) ^ 3) := by
  have hb := bvm99Guard_B_bounds hα0 hα1 hg
  have htail := runsIn_stageParamsTailProg hα0 hα1 hg
  rcases hdec : decodeRed7 e with ⟨code_q, code_e, C, cq, kq, ce, ke⟩
  rw [hdec] at hb htail
  dsimp only at hb htail
  let B := 2 ^ n
  let q := qBound α C n
  have h1B : 1 ≤ B := hb.1
  have heB : e ≤ B := hb.2.1
  have hCB : C ≤ B := hb.2.2.2.2.1
  have hnB : n ≤ B := hb.2.2.2.2.2.2.2.2.2.2.1
  have hB1 : 2 * (B + 1) ≤ (B + 1) ^ 2 := by simpa only [pow_one] using two_mul_succ_pow_le h1B 1
  have hB2 : 2 * (B + 1) ^ 2 ≤ (B + 1) ^ 3 := two_mul_succ_pow_le h1B 2
  have hB_sq : 4 ≤ (B + 1) ^ 2 := two_pow_le_succ_pow h1B 2
  have hB_cu : 8 ≤ (B + 1) ^ 3 := two_pow_le_succ_pow h1B 3
  let inp : Val := .pair (.nat e) (.nat n)
  have hvs_e := valSize_nat_le_of_le heB
  have hvs_n := valSize_nat_le_of_le hnB
  have hvs_B : valSize (.nat B) ≤ B + 1 := by dsimp only [B]; rw [valSize_nat_pow2]; omega
  have hvs_inp : valSize inp ≤ 2 * B + 3 := le_trans (valSize_pair_le hvs_e hvs_n) (by omega)
  have hvs_d : valSize (decodeRed7Val e) ≤ 7 * B + 14 := by
    simp only [decodeRed7Val, hdec]
    have h1 := valSize_nat_le_of_le hb.2.2.1; have h2 := valSize_nat_le_of_le hb.2.2.2.1
    have h3 := valSize_nat_le_of_le hCB; have h4 := valSize_nat_le_of_le hb.2.2.2.2.2.1
    have h5 := valSize_nat_le_of_le hb.2.2.2.2.2.2.1
    have h6 := valSize_nat_le_of_le hb.2.2.2.2.2.2.2.1
    have h7 := valSize_nat_le_of_le hb.2.2.2.2.2.2.2.2.1
    have := valSize_pair_le h1 (valSize_pair_le h2 (valSize_pair_le h3
      (valSize_pair_le h4 (valSize_pair_le h5 (valSize_pair_le h6 h7)))))
    omega
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have hB_run : RunsIn (fun _ => false) (.unop .natPow2 (.unop .snd (.var 0))) [inp] (.nat B)
      (8 * (B + 1)) := by
    refine runsIn_mono ?_ (runsIn_natPow2 (runsIn_snd hv0))
    have : valSize (.nat (2 ^ n)) ≤ B + 1 := hvs_B
    omega
  let env1 := [Val.nat B, inp]
  have h1v0 : RunsIn (fun _ => false) (.var 0) env1 (.nat B) (valSize (.nat B) + 1) := runsIn_var_eq rfl
  have h1v1 : RunsIn (fun _ => false) (.var 1) env1 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hd_inner : RunsIn (fun _ => false) decodeRed7Prog [.nat e] (decodeRed7Val e)
      (decodeRed7Const * (B + 1) ^ 2) :=
    runsIn_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) (runsIn_decodeRed7Prog e)
  have hdec_run := runsIn_callPureProg_le (runsIn_polyFuelProg h1v0 decodeRed7Const 2)
    (runsIn_fst h1v1) hd_inner
  have hdec_cost : RunsIn (fun _ => false)
      (callPureProg decodeRed7Prog (polyFuelProg decodeRed7Const 2 (.var 0)) (.unop .fst (.var 1)))
      env1 (decodeRed7Val e)
      ((progCodeSize decodeRed7Prog + 7 * decodeRed7Const + 80) * (B + 1) ^ 2) := by
    refine runsIn_mono ?_ hdec_run
    clear hv0 hB_run h1v0 h1v1 hd_inner hdec_run htail
    have hpf := polyFuelProg_cost_simple (cn := valSize (.nat B) + 1) (n := B)
      (c := decodeRed7Const) (k := 2) (A := 2) (P := (B + 1) ^ 2)
      (by omega) (by omega) (by omega) (by omega)
    have hpc : progCodeSize decodeRed7Prog ≤ progCodeSize decodeRed7Prog * (B + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hdist : (progCodeSize decodeRed7Prog + 7 * decodeRed7Const + 80) * (B + 1) ^ 2 =
        progCodeSize decodeRed7Prog * (B + 1) ^ 2 + 7 * (decodeRed7Const * (B + 1) ^ 2) +
        80 * (B + 1) ^ 2 := by rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
    have hpf' := nat_polyFuel_split decodeRed7Const (2 + 1) (2 * (2 * 2 + 3 * 2 * 2 + 10)) 12 ((B + 1) ^ 2)
    rw [hpf'] at hpf; rw [hdist]
    generalize progCodeSize decodeRed7Prog = pD, decodeRed7Const = cD at hpf hpc ⊢
    omega
  let env2 := decodeRed7Val e :: env1
  have h2v0 : RunsIn (fun _ => false) (.var 0) env2 (decodeRed7Val e)
      (valSize (decodeRed7Val e) + 1) := runsIn_var_eq rfl
  have h2v1 : RunsIn (fun _ => false) (.var 1) env2 (.nat B) (valSize (.nat B) + 1) := runsIn_var_eq rfl
  have h2v2 : RunsIn (fun _ => false) (.var 2) env2 inp (valSize inp + 1) := runsIn_var_eq rfl
  have h2v0' : RunsIn (fun _ => false) (.var 0) env2
      (.pair (.nat code_q) (.pair (.nat code_e) (.pair (.nat C) (.pair (.nat cq)
        (.pair (.nat kq) (.pair (.nat ce) (.nat ke)))))))
      (valSize (decodeRed7Val e) + 1) := by simpa [decodeRed7Val, hdec] using h2v0
  have hq_inner : RunsIn (fun _ => false) (qBoundProg α) [.pair (.nat C) (.nat n)] (.nat q)
      ((qBoundConst α * 18) * (B + 1) ^ 2) := by
    refine runsIn_mono ?_ (runsIn_qBoundProg α C n)
    have h1 : Nat.log 2 C ≤ B := le_trans (log2_le_self C) hCB
    have h2 : Nat.log 2 C + n + 16 ≤ 18 * (B + 1) := by omega
    have h3 : (n + 1) * (Nat.log 2 C + n + 16) ≤ 18 * (B + 1) ^ 2 := by
      have hm := Nat.mul_le_mul (by omega : n + 1 ≤ B + 1) h2
      rwa [Nat.mul_left_comm (B + 1) 18 (B + 1), ← Nat.pow_two] at hm
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h3
  have hq_run := runsIn_callPureProg_le (runsIn_polyFuelProg h2v1 (qBoundConst α * 18) 2)
    (runsIn_mkPair (runsIn_fst (runsIn_snd (runsIn_snd h2v0'))) (runsIn_snd h2v2)) hq_inner
  have hq_cost : RunsIn (fun _ => false)
      (callPureProg (qBoundProg α) (polyFuelProg (qBoundConst α * 18) 2 (.var 1))
        (.binop .mkPair (.unop .fst (.unop .snd (.unop .snd (.var 0)))) (.unop .snd (.var 2))))
      env2 (.nat q)
      ((progCodeSize (qBoundProg α) + 108 * qBoundConst α + 128) * (B + 1) ^ 2) := by
    refine runsIn_mono ?_ hq_run
    clear hv0 hB_run h1v0 h1v1 hd_inner hdec_run hdec_cost h2v0 h2v1 h2v2 h2v0' hq_inner hq_run htail
    have hpf := polyFuelProg_cost_simple (cn := valSize (.nat B) + 1) (n := B)
      (c := qBoundConst α * 18) (k := 2) (A := 2) (P := (B + 1) ^ 2)
      (by omega) (by omega) (by omega) (by omega)
    have hpc := le_mul_succ_pow (progCodeSize (qBoundProg α)) B 2
    have hdist : (progCodeSize (qBoundProg α) + 108 * qBoundConst α + 128) * (B + 1) ^ 2 =
        progCodeSize (qBoundProg α) * (B + 1) ^ 2 + 108 * (qBoundConst α * (B + 1) ^ 2) +
        128 * (B + 1) ^ 2 := by rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
    have hpf' := nat_polyFuel_split_18 (qBoundConst α) (2 * (2 * 2 + 3 * 2 * 2 + 10)) 12 ((B + 1) ^ 2)
    have h3q := nat_mul_3_18 (qBoundConst α) ((B + 1) ^ 2)
    rw [hpf'] at hpf; rw [hdist]
    have h2 := valSize_nat_le_of_le hb.2.2.2.1; have h3 := valSize_nat_le_of_le hCB
    have h4 := valSize_nat_le_of_le hb.2.2.2.2.2.1; have h5 := valSize_nat_le_of_le hb.2.2.2.2.2.2.1
    have h6 := valSize_nat_le_of_le hb.2.2.2.2.2.2.2.1
    have h7 := valSize_nat_le_of_le hb.2.2.2.2.2.2.2.2.1
    have hs2 := valSize_pair_le h3 (valSize_pair_le h4 (valSize_pair_le h5 (valSize_pair_le h6 h7)))
    have hs1 := valSize_pair_le h2 hs2
    have hspair := valSize_pair_le h3 hvs_n
    clear hb hdec
    generalize progCodeSize (qBoundProg α) = pQ, qBoundConst α = cQ at hpf hpc h3q ⊢
    omega
  refine runsIn_mono ?_ (runsIn_letIn hB_run (runsIn_letIn hdec_cost (runsIn_letIn hq_cost htail)))
  clear hv0 hB_run h1v0 h1v1 hd_inner hdec_run hdec_cost h2v0 h2v1 h2v2 h2v0' hq_inner hq_run
    hq_cost htail hb hdec
  have htot_dist : (stageParamsConstPack α).1 * (B + 1) ^ 3 =
      progCodeSize decodeRed7Prog * (B + 1) ^ 3 + progCodeSize (qBoundProg α) * (B + 1) ^ 3 +
      2 * (progCodeSize cappedPowProg * (B + 1) ^ 3) + 8 * (decodeRed7Const * (B + 1) ^ 3) +
      128 * (qBoundConst α * (B + 1) ^ 3) + 65536 * (B + 1) ^ 3 := by
    rw [(stageParamsConstPack α).2, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
      Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  have hdist1 : (progCodeSize decodeRed7Prog + 7 * decodeRed7Const + 80) * (B + 1) ^ 2 =
      progCodeSize decodeRed7Prog * (B + 1) ^ 2 + 7 * (decodeRed7Const * (B + 1) ^ 2) +
      80 * (B + 1) ^ 2 := by rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  have hdist2 : (progCodeSize (qBoundProg α) + 108 * qBoundConst α + 128) * (B + 1) ^ 2 =
      progCodeSize (qBoundProg α) * (B + 1) ^ 2 + 108 * (qBoundConst α * (B + 1) ^ 2) +
      128 * (B + 1) ^ 2 := by rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  have hdist3 : (2 * progCodeSize cappedPowProg + 36000) * (B + 1) ^ 2 =
      2 * (progCodeSize cappedPowProg * (B + 1) ^ 2) + 36000 * (B + 1) ^ 2 := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have hm1 := mul_succ_pow_mono (B := B) (progCodeSize decodeRed7Prog) (by decide : 2 ≤ 3)
  have hm2 := mul_succ_pow_mono (B := B) (progCodeSize (qBoundProg α)) (by decide : 2 ≤ 3)
  have hm3 := mul_succ_pow_mono (B := B) (progCodeSize cappedPowProg) (by decide : 2 ≤ 3)
  have hm4 := mul_succ_pow_mono (B := B) decodeRed7Const (by decide : 2 ≤ 3)
  have hm5 := mul_succ_pow_mono (B := B) (qBoundConst α) (by decide : 2 ≤ 3)
  rw [htot_dist, hdist1, hdist2, hdist3]
  generalize progCodeSize decodeRed7Prog = pD, progCodeSize (qBoundProg α) = pQ,
    progCodeSize cappedPowProg = pC, decodeRed7Const = cD, qBoundConst α = cQ
    at hm1 hm2 hm3 hm4 hm5 ⊢
  omega

/-- Closed 1-argument `WordProg` computing `shortQueries m (simQRaw code_q q fq x)` from
`[.pair (.pair (.pair (.nat code_q) (.pair (.nat q) (.nat fq))) (.pair (.nat m) (.nat B))) (.word x)]`. -/
def shortQRawProg : WordProg :=
  .letIn (callPureProg simQRawProg
      (polyFuelProg 96 3 (.unop .snd (.unop .snd (.unop .fst (.var 0)))))
      (.binop .mkPair (.unop .fst (.unop .fst (.var 0))) (.unop .snd (.var 0))))
    -- env: [qs, inp]
    (callPureProg dedupFilterProg
      (polyFuelProg 64 4 (.unop .snd (.unop .snd (.unop .fst (.var 1)))))
      (.binop .mkPair
        (.binop .mkPair (.constBool true) (.unop .fst (.unop .snd (.unop .fst (.var 1)))))
        (.var 0)))

/-- Quartic fuel constant for `shortQRawProg`. -/
def shortQRawConstPack : { n : ℕ // n = progCodeSize simQRawProg + progCodeSize dedupFilterProg + 8192 } :=
  ⟨progCodeSize simQRawProg + progCodeSize dedupFilterProg + 8192, rfl⟩

/-- `shortQRawProg` is oracle-free. -/
theorem shortQRawProg_isOracleFree : shortQRawProg.IsOracleFree := by
  simp only [shortQRawProg, callPureProg, polyFuelProg, powProg, WordProg.IsOracleFree, and_self]

/-- Quartic fuel bound for `shortQRawProg`. -/
theorem runsIn_shortQRawProg (code_q q fq m B : ℕ) (x : Word)
    (h1B : 1 ≤ B) (hcode : Nat.log 2 code_q ≤ B) (hq : q ≤ B) (hfq : fq ≤ B)
    (hm : m ≤ B) (hx : x.length ≤ B) :
    let qs : List Word :=
      match evalProgAux (fun _ => false) fq [.word x] (decodeWordProg code_q) with
      | some ⟨(.list vs, _), _⟩ => (vs.take q).map Val.toWord
      | _ => []
    RunsIn (fun _ => false) shortQRawProg
      [.pair (.pair (.pair (.nat code_q) (.pair (.nat q) (.nat fq))) (.pair (.nat m) (.nat B)))
        (.word x)]
      (.list ((shortQueries m qs).map Val.word)) (shortQRawConstPack.1 * (B + 1) ^ 4) := by
  intro qs
  let qPack : Val := .pair (.nat code_q) (.pair (.nat q) (.nat fq))
  let mB : Val := .pair (.nat m) (.nat B)
  let p1 : Val := .pair qPack mB
  let inp : Val := .pair p1 (.word x)
  have hB1 : 2 * (B + 1) ≤ (B + 1) ^ 2 := by simpa only [pow_one] using two_mul_succ_pow_le h1B 1
  have hvs_cq : valSize (.nat code_q) ≤ B + 1 := by simp only [valSize]; omega
  have hvs_q : valSize (.nat q) ≤ B + 1 := le_trans (valSize_nat_le q) (by omega)
  have hvs_fq : valSize (.nat fq) ≤ B + 1 := le_trans (valSize_nat_le fq) (by omega)
  have hvs_m : valSize (.nat m) ≤ B + 1 := le_trans (valSize_nat_le m) (by omega)
  have hvs_B : valSize (.nat B) ≤ B + 1 := le_trans (valSize_nat_le B) (by omega)
  have hvs_x : valSize (.word x) ≤ B + 1 := by simp only [valSize]; omega
  have hvs_qPack : valSize qPack ≤ 3 * B + 5 := by simp only [qPack, valSize_pair]; omega
  have hvs_mB : valSize mB ≤ 2 * B + 3 := by simp only [mB, valSize_pair]; omega
  have hvs_p1 : valSize p1 ≤ 5 * B + 9 := by simp only [p1, valSize_pair]; omega
  have hvs_inp : valSize inp ≤ 6 * B + 11 := by simp only [inp, valSize_pair]; omega
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have hsq_run : RunsIn (fun _ => false)
      (callPureProg simQRawProg
        (polyFuelProg 96 3 (.unop .snd (.unop .snd (.unop .fst (.var 0)))))
        (.binop .mkPair (.unop .fst (.unop .fst (.var 0))) (.unop .snd (.var 0))))
      [inp] (.list (qs.map Val.word)) (progCodeSize simQRawProg + 3600 * (B + 1) ^ 3) := by
    have h24 : 24 * (B + 1) ≤ 24 * (B + 1) ^ 3 := mul_succ_pow_one_le (B := B) 24 (by decide : 1 ≤ 3)
    have hp1_eq : valSize (qPack.pair mB) = valSize p1 := rfl
    have hmB_eq : valSize ((Val.nat m).pair (Val.nat B)) = valSize mB := rfl
    refine runsIn_polyCall_pow (A := 24) (K_tot := 3530) (ca_hi := 44 * (B + 1))
      (runsIn_snd (runsIn_snd (runsIn_fst hv0)))
      (runsIn_mkPair (runsIn_fst (runsIn_fst hv0)) (runsIn_snd hv0))
      (runsIn_simQRawProg code_q q fq x B h1B hcode hq hfq hx)
      (le_refl _) (by decide) (by omega)
      (by rw [hp1_eq, hmB_eq]; exact le_trans (by omega) h24)
      (by omega) (by decide) ?_
    have h22 : 44 * (B + 1) ≤ 22 * (B + 1) ^ 2 := by
      have := Nat.mul_le_mul_left 22 hB1; omega
    have h22' := le_trans h22 (mul_succ_pow_mono (B := B) 22 (by decide : 2 ≤ 3))
    omega
  -- Bounds on `qs` from `evalProgAux`
  have hqs_len : qs.length ≤ B := by
    dsimp only [qs]
    cases evalProgAux (fun _ => false) fq [.word x] (decodeWordProg code_q) with
    | none => simp
    | some r => rcases r with ⟨⟨v, _⟩, _⟩; cases v <;> simp [List.length_take]; omega
  have hqs_wy : ∀ y ∈ qs, y.length ≤ B := by
    intro y hy; dsimp only [qs] at hy
    cases h : evalProgAux (fun _ => false) fq [.word x] (decodeWordProg code_q) with
    | none => rw [h] at hy; cases hy
    | some r =>
      rw [h] at hy; rcases r with ⟨⟨v, tr⟩, hr⟩
      cases v with
      | list vs =>
        simp only [List.mem_map] at hy; rcases hy with ⟨u, hu, rfl⟩
        have hvs_le : valSize (.list vs) ≤ fq := evalProgAux_valSize_le (fun _ => false) fq [.word x]
          (decodeWordProg code_q) ⟨(.list vs, tr), hr⟩ h
        have hu_le := valSize_mem_list_le (List.mem_of_mem_take hu)
        have hlen_u : u.toWord.length ≤ valSize u := by cases u <;> simp [Val.toWord, valSize]
        omega
      | bool _ => cases hy
      | nat _ => cases hy
      | word _ => cases hy
      | rat _ => cases hy
      | pair _ _ => cases hy
  have hvs_qs : valSize (.list (qs.map Val.word)) ≤ (B + 1) ^ 2 :=
    valSize_wordList_le_sq hqs_len hqs_wy
  let env1 := [Val.list (qs.map Val.word), inp]
  have h1v0 : RunsIn (fun _ => false) (.var 0) env1 (.list (qs.map Val.word))
      (valSize (.list (qs.map Val.word)) + 1) := runsIn_var_eq rfl
  have h1v1 : RunsIn (fun _ => false) (.var 1) env1 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hdf_run : RunsIn (fun _ => false)
      (callPureProg dedupFilterProg
        (polyFuelProg 64 4 (.unop .snd (.unop .snd (.unop .fst (.var 1)))))
        (.binop .mkPair
          (.binop .mkPair (.constBool true) (.unop .fst (.unop .snd (.unop .fst (.var 1)))))
          (.var 0)))
      env1 (.list ((shortQueries m qs).map Val.word))
      (progCodeSize dedupFilterProg + 3300 * (B + 1) ^ 4) := by
    have h24 : 24 * (B + 1) ≤ 24 * (B + 1) ^ 4 := mul_succ_pow_one_le (B := B) 24 (by decide : 1 ≤ 4)
    have hp1_eq : valSize (qPack.pair ((Val.nat m).pair (Val.nat B))) = valSize p1 := rfl
    have hmB_eq : valSize ((Val.nat m).pair (Val.nat B)) = valSize mB := rfl
    have hvs_t := valSize_bool true
    have hvs_tm : valSize ((Val.bool true).pair (Val.nat m)) ≤ B + 3 := by rw [valSize_pair, hvs_t]; omega
    refine runsIn_polyCall_pow (A := 24) (K_tot := 3200) (ca_hi := 16 * (B + 1) ^ 2)
      (runsIn_snd (runsIn_snd (runsIn_fst h1v1)))
      (runsIn_mkPair
        (runsIn_mkPair (runsIn_constBool (fun _ => false) env1 true)
          (runsIn_fst (runsIn_snd (runsIn_fst h1v1))))
        h1v0)
      (by simpa using runsIn_dedupFilterProg true m qs B h1B hm hqs_len hqs_wy)
      (le_refl _) (by decide) (by omega)
      (by rw [hp1_eq, hmB_eq]; exact le_trans (by omega) h24)
      (by rw [hp1_eq, hmB_eq]; have := Nat.mul_le_mul_left 14 hB1; omega) (by decide) ?_
    have h16 := mul_succ_pow_mono (B := B) 16 (by decide : 2 ≤ 4)
    have h16' : 16 * (B + 1) ^ 4 ≤ 100 * (B + 1) ^ 4 := Nat.mul_le_mul_right _ (by decide)
    omega
  refine runsIn_mono ?_ (runsIn_letIn hsq_run hdf_run)
  have hpc1 := le_mul_succ_pow (progCodeSize simQRawProg) B 4
  have hpc2 := le_mul_succ_pow (progCodeSize dedupFilterProg) B 4
  have hm34 := mul_succ_pow_mono (B := B) 3600 (by decide : 3 ≤ 4)
  have hB_4 : 16 ≤ (B + 1) ^ 4 := two_pow_le_succ_pow h1B 4
  have hdist : shortQRawConstPack.1 * (B + 1) ^ 4 =
      progCodeSize simQRawProg * (B + 1) ^ 4 + progCodeSize dedupFilterProg * (B + 1) ^ 4 +
      8192 * (B + 1) ^ 4 := by
    rw [shortQRawConstPack.2]
    exact nat_mul3_plain (progCodeSize simQRawProg) (progCodeSize dedupFilterProg) 8192 ((B + 1) ^ 4)
  rw [hdist]
  clear hv0 hsq_run h1v0 h1v1 hdf_run hqs_wy
  generalize progCodeSize simQRawProg = pQ, progCodeSize dedupFilterProg = pD at hpc1 hpc2 ⊢
  omega

/-- Pure list-fold identity for taking the first `k` elements of a filtered list. -/
theorem take_filter_eq_foldl {α : Type*} (xs : List α) (p : α → Bool) (k : ℕ) :
    (xs.filter p).take k =
      xs.foldl (fun acc x => if acc.length < k && p x then acc ++ [x] else acc) [] := by
  have hgen : ∀ (ys acc : List α), acc.length ≤ k →
      acc ++ (ys.filter p).take (k - acc.length) =
        ys.foldl (fun a x => if a.length < k && p x then a ++ [x] else a) acc := by
    intro ys; induction ys with
    | nil => intro acc _; simp
    | cons x xs ih =>
      intro acc hacc
      simp only [List.filter_cons, List.foldl_cons]
      cases hpx : p x with
      | false =>
        simp only [Bool.and_false, ↓reduceIte, Bool.false_eq_true]
        exact ih acc hacc
      | true =>
        simp only [Bool.and_true, ↓reduceIte]
        by_cases hlt : acc.length < k
        · simp only [hlt, decide_true, ↓reduceIte]
          have hsub : k - acc.length = (k - (acc.length + 1)) + 1 := by omega
          rw [hsub, List.take_succ_cons]
          have h1 := ih (acc ++ [x]) (by simp; omega)
          simp only [List.length_append, List.length_singleton] at h1
          simpa [List.append_assoc] using h1
        · simp only [hlt, decide_false, ↓reduceIte, Bool.false_eq_true]
          have hsub : k - acc.length = 0 := by omega
          rw [hsub]; simp only [List.take_zero, List.append_nil]
          have h1 := ih acc hacc
          rw [hsub] at h1; simpa using h1
  simpa using hgen xs [] (Nat.zero_le k)

/-- Exact two-pass index characterization of `findBucket Q m q n` over `List.range (2 ^ n)`. -/
theorem findBucket_eq_two_pass (Q : Word → List Word) (m q n : ℕ) :
    let B := 2 ^ n
    let wOf : ℕ → Word := fun i => natToWord (B - 1 + i)
    let i0 := ((List.range B).find? fun i =>
      decide (q + 1 ≤ ((List.range B).filter fun j =>
        decide (shortQueries m (Q (wOf j)) = shortQueries m (Q (wOf i)))).length)).getD B
    findBucket Q m q n =
      if i0 < B then
        (List.range B).foldl (fun acc j =>
          if acc.length < q + 1 &&
              decide (shortQueries m (Q (wOf j)) = shortQueries m (Q (wOf i0))) then
            acc ++ [wOf j]
          else acc) []
      else [] := by
  intro B wOf i0
  unfold findBucket
  dsimp only
  have hmatch_len : ∀ i,
      (((List.range B).map wOf).filter
        (fun y => decide (shortQueries m (Q y) = shortQueries m (Q (wOf i))))).length =
      ((List.range B).filter fun j =>
        decide (shortQueries m (Q (wOf j)) = shortQueries m (Q (wOf i)))).length := fun i => by
    rw [List.filter_map, List.length_map]; rfl
  have hpred : (fun w : Word =>
      decide (((((List.range B).map wOf).filter
        (fun y => decide (shortQueries m (Q y) = shortQueries m (Q w)))).take (q + 1)).length =
        q + 1)) ∘ wOf =
      (fun i => decide (q + 1 ≤ ((List.range B).filter fun j =>
        decide (shortQueries m (Q (wOf j)) = shortQueries m (Q (wOf i)))).length)) := by
    funext i
    simp only [Function.comp_apply, List.length_take, hmatch_len i]
    by_cases h : q + 1 ≤ ((List.range B).filter fun j =>
        decide (shortQueries m (Q (wOf j)) = shortQueries m (Q (wOf i)))).length
    · have : min (q + 1) ((List.range B).filter fun j =>
          decide (shortQueries m (Q (wOf j)) = shortQueries m (Q (wOf i)))).length = q + 1 :=
        Nat.min_eq_left h
      simp [h]
    · have : min (q + 1) ((List.range B).filter fun j =>
          decide (shortQueries m (Q (wOf j)) = shortQueries m (Q (wOf i)))).length ≠ q + 1 := by
        omega
      simp [h, this]
  rw [List.find?_map, hpred]
  cases hf : (List.range B).find? (fun i =>
      decide (q + 1 ≤ ((List.range B).filter fun j =>
        decide (shortQueries m (Q (wOf j)) = shortQueries m (Q (wOf i)))).length)) with
  | none =>
    have hi0 : i0 = B := by dsimp only [i0]; rw [hf]; rfl
    simp [hi0]
  | some k =>
    have hk_lt : k < B := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hi0 : i0 = k := by dsimp only [i0]; rw [hf]; rfl
    simp only [Option.map_some, hi0, hk_lt, ↓reduceIte]
    rw [take_filter_eq_foldl, List.foldl_map]

/-- Closed 1-argument `WordProg` computing `findBucket (simQRaw code_q q fq) m q n` from
`[.pair (.pair (.nat code_q) (.pair (.nat q) (.nat fq))) (.pair (.nat m) (.nat (2 ^ n)))]`. -/
def findBucketRawProg : WordProg :=
  let qOf (v : WordProg) : WordProg := .unop .fst (.unop .snd (.unop .fst v))
  let BOf (v : WordProg) : WordProg := .unop .snd (.unop .snd v)
  let wOf (idx v : WordProg) : WordProg :=
    .unop .natToWord (.binop .natAdd (.binop .natSub (BOf v) (.constNat 1)) idx)
  let shortCall (v w : WordProg) : WordProg :=
    callPureProg shortQRawProg (polyFuelProg shortQRawConstPack.1 4 (BOf v)) (.binop .mkPair v w)
  let eqCall (v a b : WordProg) : WordProg :=
    callPureProg wordListEqProg (polyFuelProg 32 3 (BOf v)) (.binop .mkPair a b)
  .letIn (foldFindProg (BOf (.var 0))
      -- envI: [i, B, B, inp]
      (.letIn (shortCall (.var 3) (wOf (.var 0) (.var 3)))
        -- envSi: [si, i, B, B, inp]
        (.binop .natLe (.unop .natSucc (qOf (.var 4)))
          (foldCountProg (BOf (.var 4))
            -- envJ: [j, a, si, i, B, B, inp]
            (eqCall (.var 6) (shortCall (.var 6) (wOf (.var 0) (.var 6))) (.var 2))))))
    -- env1: [i0, inp]
    (.ite (.binop .natLt (.var 0) (BOf (.var 1)))
      (.letIn (shortCall (.var 1) (wOf (.var 0) (.var 1)))
        -- env2: [si0, i0, inp]
        (.foldNat (BOf (.var 2)) .nilList
          -- envJ: [j, acc, si0, i0, inp]
          (.ite (.binop .natLt (.unop .listLen (.var 1)) (.unop .natSucc (qOf (.var 4))))
            (.letIn (wOf (.var 0) (.var 4))
              -- envW: [wj, j, acc, si0, i0, inp]
              (.ite (eqCall (.var 5) (shortCall (.var 5) (.var 0)) (.var 3))
                (.binop .listAppend (.var 2) (.binop .listCons (.var 0) .nilList))
                (.var 2)))
            (.var 1))))
      .nilList)

/-- Degree-6 fuel constant for `findBucketRawProg`. -/
def findBucketRawConstPack : { n : ℕ // n =
    6 * progCodeSize shortQRawProg + 4 * progCodeSize wordListEqProg +
      160 * shortQRawConstPack.1 + 32768 } :=
  ⟨6 * progCodeSize shortQRawProg + 4 * progCodeSize wordListEqProg +
    160 * shortQRawConstPack.1 + 32768, rfl⟩

/-- `findBucketRawProg` is oracle-free. -/
theorem findBucketRawProg_isOracleFree : findBucketRawProg.IsOracleFree := by
  simp only [findBucketRawProg, foldFindProg, foldCountProg, callPureProg, polyFuelProg, powProg,
    WordProg.IsOracleFree, and_self]

/-- Helper `RunsIn` lemma for calling `shortQRawProg` on `natToWord (2 ^ n - 1 + j)`. -/
theorem runsIn_shortQ_natToWord {env : List Val} {vExpr idxExpr : WordProg}
    {code_q q fq m n j cv cidx : ℕ}
    (hcode : Nat.log 2 code_q ≤ 2 ^ n) (hq : q ≤ 2 ^ n) (hfq : fq ≤ 2 ^ n)
    (hm : m ≤ 2 ^ n) (hj : j < 2 ^ n)
    (hv : RunsIn (fun _ => false) vExpr env
      (.pair (.pair (.nat code_q) (.pair (.nat q) (.nat fq))) (.pair (.nat m) (.nat (2 ^ n)))) cv)
    (hidx : RunsIn (fun _ => false) idxExpr env (.nat j) cidx)
    (hcv : cv ≤ 12 * (2 ^ n + 1)) (hcidx : cidx ≤ 2 * (2 ^ n + 1)) :
    let B := 2 ^ n
    let Q : Word → List Word := fun x =>
      match evalProgAux (fun _ => false) fq [.word x] (decodeWordProg code_q) with
      | some ⟨(.list vs, _), _⟩ => (vs.take q).map Val.toWord
      | _ => []
    RunsIn (fun _ => false)
      (callPureProg shortQRawProg (polyFuelProg shortQRawConstPack.1 4 (.unop .snd (.unop .snd vExpr)))
        (.binop .mkPair vExpr
          (.unop .natToWord (.binop .natAdd (.binop .natSub (.unop .snd (.unop .snd vExpr)) (.constNat 1))
            idxExpr))))
      env (.list ((shortQueries m (Q (natToWord (B - 1 + j)))).map Val.word))
      ((progCodeSize shortQRawProg + 40 * shortQRawConstPack.1 + 2048) * (B + 1) ^ 4) := by
  intro B Q
  have h1B : 1 ≤ B := Nat.one_le_pow n 2 (by omega)
  have hnB : n ≤ B := nat_le_two_pow n
  have hB1 : 2 * (B + 1) ≤ (B + 1) ^ 2 := by simpa only [pow_one] using two_mul_succ_pow_le h1B 1
  have hB2 : 2 * (B + 1) ^ 2 ≤ (B + 1) ^ 3 := two_mul_succ_pow_le h1B 2
  have hB3 : 2 * (B + 1) ^ 3 ≤ (B + 1) ^ 4 := two_mul_succ_pow_le h1B 3
  have hB_sq : 4 ≤ (B + 1) ^ 2 := two_pow_le_succ_pow h1B 2
  have hB_cu : 8 ≤ (B + 1) ^ 3 := two_pow_le_succ_pow h1B 3
  have hwlen : (natToWord (B - 1 + j)).length = n := natToWord_len_n n j hj
  have hwB : (natToWord (B - 1 + j)).length ≤ B := hwlen.symm ▸ hnB
  have hinner := runsIn_shortQRawProg code_q q fq m B (natToWord (B - 1 + j))
    h1B hcode hq hfq hm hwB
  have hB_e := runsIn_snd (runsIn_snd hv)
  have hsub := runsIn_natSub hB_e (runsIn_constNat (fun _ => false) env 1)
  have hadd := runsIn_natAdd hsub hidx
  have hw_r := runsIn_natToWord hadd
  have hvs_cq : valSize (.nat code_q) ≤ B + 1 := valSize_log_le hcode
  have hvs_q := valSize_nat_le_of_le hq
  have hvs_fq := valSize_nat_le_of_le hfq
  have hvs_m := valSize_nat_le_of_le hm
  have hvs_B : valSize (.nat B) ≤ B + 1 := by dsimp only [B]; rw [valSize_nat_pow2]; omega
  have hvs_mB := valSize_pair_le hvs_m hvs_B
  have hvs_qPack := valSize_pair_le hvs_cq (valSize_pair_le hvs_q hvs_fq)
  have hvs_v := valSize_pair_le hvs_qPack hvs_mB
  have hvs_1 : valSize (.nat 1) = 1 := by simp [valSize]
  have hvs_sub := valSize_nat_le_of_le (by omega : B - 1 ≤ B)
  have hvs_add := valSize_nat_le_of_le (by omega : B - 1 + j ≤ 2 * B)
  have hvs_w : valSize (.word (natToWord (B - 1 + j))) ≤ B + 1 := valSize_word_le hwB
  have hcn : cv + valSize (.pair (.nat m) (.nat B)) + 1 + valSize (.nat B) + 1 ≤ 24 * (B + 1) := by omega
  have hca : cv + (cv + valSize (.pair (.nat m) (.nat B)) + 1 + valSize (.nat B) + 1 +
      (valSize (.nat 1) + 1) + valSize (.nat (B - 1)) + 1 + cidx +
      valSize (.nat (B - 1 + j)) + 1 + valSize (.word (natToWord (B - 1 + j))) + 1) +
      valSize (.pair (.pair (.nat code_q) (.pair (.nat q) (.nat fq))) (.pair (.nat m) (.nat B))) +
      valSize (.word (natToWord (B - 1 + j))) + 2 ≤ 64 * (B + 1) := by omega
  have h24 : 24 * (B + 1) ≤ 24 * (B + 1) ^ 4 := mul_succ_pow_one_le (B := B) 24 (by decide : 1 ≤ 4)
  refine runsIn_polyCall_40 (A := 24) (D := 1400) hB_e (runsIn_mkPair hv hw_r) hinner (le_refl _)
    (by decide) (by decide) (le_trans (by omega : B + 1 ≤ 24 * (B + 1)) h24) (le_trans hcn h24) hca (by decide) ?_
  have hpc := le_mul_succ_pow (progCodeSize shortQRawProg) B 4
  have hdist := nat_mul3_add (progCodeSize shortQRawProg) 40 shortQRawConstPack.1 2048 ((B + 1) ^ 4)
  have h64 : 64 * (B + 1) ≤ 8 * (B + 1) ^ 4 := by
    have h1 : 8 * (B + 1) ≤ (B + 1) ^ 4 := by
      have := Nat.mul_le_mul_left 4 hB1
      have := Nat.mul_le_mul_left 2 hB2
      have := hB3
      omega
    omega
  have h8_4 : 8 ≤ (B + 1) ^ 4 := le_trans hB_cu (succ_pow_mono (B := B) (by decide : 3 ≤ 4))
  rw [hdist]
  clear hv hidx hinner hB_e hsub hadd hw_r
  dsimp only [B] at hpc h64 h8_4 ⊢
  generalize progCodeSize shortQRawProg = pS, shortQRawConstPack.1 = cS at hpc ⊢
  omega

/-- Helper `RunsIn` lemma for calling `wordListEqProg` inside `findBucketRawProg`. -/
theorem runsIn_wordListEq_step {env : List Val} {vExpr aExpr bExpr : WordProg}
    {code_q q fq m B cv ca cb : ℕ} {xs ys : List Word}
    (h1B : 1 ≤ B) (hm : m ≤ B) (hxl : xs.length ≤ B) (hyl : ys.length ≤ B)
    (hxs : ∀ w ∈ xs, w.length ≤ B) (hys : ∀ w ∈ ys, w.length ≤ B)
    (hv : RunsIn (fun _ => false) vExpr env
      (.pair (.pair (.nat code_q) (.pair (.nat q) (.nat fq))) (.pair (.nat m) (.nat B))) cv)
    (ha : RunsIn (fun _ => false) aExpr env (.list (xs.map Val.word)) ca)
    (hb : RunsIn (fun _ => false) bExpr env (.list (ys.map Val.word)) cb)
    (hcv : cv ≤ 12 * (B + 1)) :
    RunsIn (fun _ => false)
      (callPureProg wordListEqProg (polyFuelProg 32 3 (.unop .snd (.unop .snd vExpr)))
        (.binop .mkPair aExpr bExpr))
      env (.bool (decide (xs = ys)))
      (ca + cb + (progCodeSize wordListEqProg + 2048) * (B + 1) ^ 3) := by
  have hB1 : 2 * (B + 1) ≤ (B + 1) ^ 2 := by simpa only [pow_one] using two_mul_succ_pow_le h1B 1
  have hB2 : 2 * (B + 1) ^ 2 ≤ (B + 1) ^ 3 := two_mul_succ_pow_le h1B 2
  have hB_sq : 4 ≤ (B + 1) ^ 2 := two_pow_le_succ_pow h1B 2
  have hB_cu : 8 ≤ (B + 1) ^ 3 := two_pow_le_succ_pow h1B 3
  have hvs_m := valSize_nat_le_of_le hm
  have hvs_B := valSize_nat_le_of_le (le_refl B)
  have hvs_mB := valSize_pair_le hvs_m hvs_B
  have hvs_x : valSize (.list (xs.map Val.word)) ≤ (B + 1) ^ 2 := valSize_wordList_le_sq hxl hxs
  have hvs_y : valSize (.list (ys.map Val.word)) ≤ (B + 1) ^ 2 := valSize_wordList_le_sq hyl hys
  have hcn : cv + valSize (.pair (.nat m) (.nat B)) + 1 + valSize (.nat B) + 1 ≤ 24 * (B + 1) := by omega
  have h24 : 24 * (B + 1) ≤ 24 * (B + 1) ^ 3 := mul_succ_pow_one_le (B := B) 24 (by decide : 1 ≤ 3)
  refine runsIn_polyCall_pow (A := 24) (K_tot := 1730) (runsIn_snd (runsIn_snd hv))
    (runsIn_mkPair ha hb) (runsIn_wordListEqProg xs ys B h1B hxl hyl hxs hys) (le_refl _)
    (by decide) (by omega) (le_trans hcn h24)
    (by omega : ca + cb + valSize (.list (xs.map Val.word)) + valSize (.list (ys.map Val.word)) + 2 ≤
      ca + cb + 2 * (B + 1) ^ 2 + 2)
    (by decide) ?_
  have hpc := le_mul_succ_pow (progCodeSize wordListEqProg) B 3
  have hdist := Nat.add_mul (progCodeSize wordListEqProg) 2048 ((B + 1) ^ 3)
  have h2sq := mul_succ_pow_mono (B := B) 2 (by decide : 2 ≤ 3)
  rw [hdist]
  generalize progCodeSize wordListEqProg = pW at hpc ⊢
  omega

/-- Degree-6 fuel bound for `findBucketRawProg`. -/
theorem runsIn_findBucketRawProg (code_q q fq m n : ℕ)
    (hcode : Nat.log 2 code_q ≤ 2 ^ n) (hq : q + 1 ≤ 2 ^ n) (hfq : fq ≤ 2 ^ n) (hm : m ≤ 2 ^ n) :
    let B := 2 ^ n
    let Q : Word → List Word := fun x =>
      match evalProgAux (fun _ => false) fq [.word x] (decodeWordProg code_q) with
      | some ⟨(.list vs, _), _⟩ => (vs.take q).map Val.toWord
      | _ => []
    RunsIn (fun _ => false) findBucketRawProg
      [.pair (.pair (.nat code_q) (.pair (.nat q) (.nat fq))) (.pair (.nat m) (.nat B))]
      (.list ((findBucket Q m q n).map Val.word)) (findBucketRawConstPack.1 * (B + 1) ^ 6) := by
  intro B Q
  have h1B : 1 ≤ B := Nat.one_le_pow n 2 (by omega)
  have hnB : n ≤ B := nat_le_two_pow n
  have hqB : q ≤ B := by omega
  have hB1 : 2 * (B + 1) ≤ (B + 1) ^ 2 := by simpa only [pow_one] using two_mul_succ_pow_le h1B 1
  have hB2 : 2 * (B + 1) ^ 2 ≤ (B + 1) ^ 3 := two_mul_succ_pow_le h1B 2
  have hB3 : 2 * (B + 1) ^ 3 ≤ (B + 1) ^ 4 := two_mul_succ_pow_le h1B 3
  have hB4 : 2 * (B + 1) ^ 4 ≤ (B + 1) ^ 5 := two_mul_succ_pow_le h1B 4
  have hB5 : 2 * (B + 1) ^ 5 ≤ (B + 1) ^ 6 := two_mul_succ_pow_le h1B 5
  have hB_sq : 4 ≤ (B + 1) ^ 2 := two_pow_le_succ_pow h1B 2
  have hB_cu : 8 ≤ (B + 1) ^ 3 := two_pow_le_succ_pow h1B 3
  have hB_4 : 16 ≤ (B + 1) ^ 4 := two_pow_le_succ_pow h1B 4
  have hB_5 : 32 ≤ (B + 1) ^ 5 := two_pow_le_succ_pow h1B 5
  let inp : Val := .pair (.pair (.nat code_q) (.pair (.nat q) (.nat fq))) (.pair (.nat m) (.nat B))
  let wOf : ℕ → Word := fun i => natToWord (B - 1 + i)
  let sOf : ℕ → List Word := fun i => shortQueries m (Q (wOf i))
  have hs_props : ∀ i, (sOf i).length ≤ B ∧ ∀ y ∈ sOf i, y.length ≤ B := fun i => by
    have hsp := shortLongQueries_spec m (Q (wOf i))
    have hql : (Q (wOf i)).length ≤ q := by
      dsimp only [Q]
      cases evalProgAux (fun _ => false) fq [.word (wOf i)] (decodeWordProg code_q) with
      | none => simp
      | some r => rcases r with ⟨⟨v, _⟩, _⟩; cases v <;> simp [List.length_take]
    exact ⟨le_trans hsp.2.1 (by omega), fun y hy => le_trans ((hsp.2.2.1 y).mp hy).2 hm⟩
  have hfqB : fq ≤ B := hfq
  have hmB : m ≤ B := hm
  have hvs_cq : valSize (.nat code_q) ≤ B + 1 := by simp only [valSize]; omega
  have hvs_q := valSize_nat_le_of_le hqB
  have hvs_fq := valSize_nat_le_of_le hfqB
  have hvs_m := valSize_nat_le_of_le hmB
  have hvs_B : valSize (.nat B) ≤ B + 1 := by dsimp only [B]; rw [valSize_nat_pow2]; omega
  have hvs_qPack := valSize_pair_le hvs_cq (valSize_pair_le hvs_q hvs_fq)
  have hvs_mB := valSize_pair_le hvs_m hvs_B
  have hvs_inp : valSize inp ≤ 5 * B + 9 := le_trans (valSize_pair_le hvs_qPack hvs_mB) (by omega)
  have hvs_s : ∀ i, valSize (.list ((sOf i).map Val.word)) ≤ (B + 1) ^ 2 := fun i =>
    valSize_wordList_le_sq (hs_props i).1 (hs_props i).2
  let C_find_pack : { n : ℕ // n =
      2 * progCodeSize shortQRawProg + progCodeSize wordListEqProg + 80 * shortQRawConstPack.1 + 8192 } :=
    ⟨2 * progCodeSize shortQRawProg + progCodeSize wordListEqProg + 80 * shortQRawConstPack.1 + 8192, rfl⟩
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  let findPred : ℕ → Bool := fun i =>
    decide (q + 1 ≤ ((List.range B).filter fun j => decide (sOf j = sOf i)).length)
  have hfind := runsIn_foldFindProg
    (predExpr :=
      .letIn (callPureProg shortQRawProg (polyFuelProg shortQRawConstPack.1 4 (.unop .snd (.unop .snd (.var 3))))
          (.binop .mkPair (.var 3)
            (.unop .natToWord (.binop .natAdd (.binop .natSub (.unop .snd (.unop .snd (.var 3))) (.constNat 1))
              (.var 0)))))
        (.binop .natLe (.unop .natSucc (.unop .fst (.unop .snd (.unop .fst (.var 4)))))
          (foldCountProg (.unop .snd (.unop .snd (.var 4)))
            (callPureProg wordListEqProg (polyFuelProg 32 3 (.unop .snd (.unop .snd (.var 6))))
              (.binop .mkPair
                (callPureProg shortQRawProg (polyFuelProg shortQRawConstPack.1 4 (.unop .snd (.unop .snd (.var 6))))
                  (.binop .mkPair (.var 6)
                    (.unop .natToWord (.binop .natAdd (.binop .natSub (.unop .snd (.unop .snd (.var 6)))
                      (.constNat 1)) (.var 0)))))
                (.var 2))))))
    findPred (runsIn_snd (runsIn_snd hv0))
    (cp := C_find_pack.1 * (B + 1) ^ 5)
    (fun i hi => by
      let envI : List Val := [.nat i, .nat B, .nat B, inp]
      have hiv0 : RunsIn (fun _ => false) (.var 0) envI (.nat i) (valSize (.nat i) + 1) := runsIn_var_eq rfl
      have hiv3 : RunsIn (fun _ => false) (.var 3) envI inp (valSize inp + 1) := runsIn_var_eq rfl
      have hsi := runsIn_shortQ_natToWord hcode hqB hfq hm hi hiv3 hiv0 (by omega)
        (by have := valSize_nat_le_of_le (le_of_lt hi); omega)
      let envSi : List Val := .list ((sOf i).map Val.word) :: envI
      have hsiv4 : RunsIn (fun _ => false) (.var 4) envSi inp (valSize inp + 1) := runsIn_var_eq rfl
      have hcnt := runsIn_foldCountProg (fun j => decide (sOf j = sOf i))
        (runsIn_snd (runsIn_snd hsiv4))
        (cp := (progCodeSize shortQRawProg + progCodeSize wordListEqProg +
          40 * shortQRawConstPack.1 + 4160) * (B + 1) ^ 4)
        (fun j hj a _ => by
          let envJ : List Val := .nat j :: .nat a :: envSi
          have hjv0 : RunsIn (fun _ => false) (.var 0) envJ (.nat j) (valSize (.nat j) + 1) :=
            runsIn_var_eq rfl
          have hjv2 : RunsIn (fun _ => false) (.var 2) envJ (.list ((sOf i).map Val.word))
              (valSize (.list ((sOf i).map Val.word)) + 1) := runsIn_var_eq rfl
          have hjv6 : RunsIn (fun _ => false) (.var 6) envJ inp (valSize inp + 1) := runsIn_var_eq rfl
          have hsj := runsIn_shortQ_natToWord hcode hqB hfq hm hj hjv6 hjv0 (by omega)
            (by have := valSize_nat_le_of_le (le_of_lt hj); omega)
          have heq := runsIn_wordListEq_step h1B hm (hs_props j).1 (hs_props i).1
            (hs_props j).2 (hs_props i).2 hjv6 hsj hjv2 (by omega)
          refine runsIn_mono ?_ heq
          clear hv0 hiv0 hiv3 hsi hsiv4 hjv0 hjv2 hjv6 hsj heq
          have hvs_si := hvs_s i
          have hpc2 : progCodeSize wordListEqProg * (B + 1) ^ 3 ≤
              progCodeSize wordListEqProg * (B + 1) ^ 4 := Nat.mul_le_mul_left _ (by omega)
          have hd1 := nat_mul3_add (progCodeSize shortQRawProg) 40 shortQRawConstPack.1 2048 ((B + 1) ^ 4)
          have hd2 := Nat.add_mul (progCodeSize wordListEqProg) 2048 ((B + 1) ^ 3)
          have hd3 := nat_mul4_add (progCodeSize shortQRawProg) (progCodeSize wordListEqProg)
            40 shortQRawConstPack.1 4160 ((B + 1) ^ 4)
          rw [hd1, hd2, hd3]
          generalize progCodeSize shortQRawProg = pS, progCodeSize wordListEqProg = pW,
            shortQRawConstPack.1 = cS at hpc2 ⊢
          omega)
      have hle := runsIn_natLe (runsIn_natSucc (runsIn_fst (runsIn_snd (runsIn_fst hsiv4)))) hcnt
      refine runsIn_mono ?_ (runsIn_letIn hsi hle)
      clear hv0 hiv0 hiv3 hsi hsiv4 hcnt hle
      have hvs_qf := valSize_pair_le hvs_q hvs_fq
      have hvs_q1 : valSize (.nat (q + 1)) ≤ B + 1 := valSize_nat_le_of_le hq
      have hmul : B * ((progCodeSize shortQRawProg + progCodeSize wordListEqProg +
          40 * shortQRawConstPack.1 + 4160) * (B + 1) ^ 4 + 2 * B + 10) ≤
          (progCodeSize shortQRawProg + progCodeSize wordListEqProg +
            40 * shortQRawConstPack.1 + 4200) * (B + 1) ^ 5 := by
        have h1 : (progCodeSize shortQRawProg + progCodeSize wordListEqProg +
            40 * shortQRawConstPack.1 + 4160) * (B + 1) ^ 4 + 2 * B + 10 ≤
            (progCodeSize shortQRawProg + progCodeSize wordListEqProg +
              40 * shortQRawConstPack.1 + 4200) * (B + 1) ^ 4 := by
          rw [Nat.add_mul _ 4160, Nat.add_mul _ 4200]
          generalize (progCodeSize shortQRawProg + progCodeSize wordListEqProg +
            40 * shortQRawConstPack.1) * (B + 1) ^ 4 = X
          omega
        have h1b := Nat.mul_le_mul (by omega : B ≤ B + 1) h1
        rw [Nat.mul_left_comm (B + 1) _ ((B + 1) ^ 4), Nat.mul_comm (B + 1) ((B + 1) ^ 4), ← Nat.pow_succ] at h1b
        exact h1b
      have hd_si := nat_mul3_add (progCodeSize shortQRawProg) 40 shortQRawConstPack.1 2048 ((B + 1) ^ 4)
      have hd_m := nat_mul4_add (progCodeSize shortQRawProg) (progCodeSize wordListEqProg)
        40 shortQRawConstPack.1 4200 ((B + 1) ^ 5)
      have hd_f : C_find_pack.1 * (B + 1) ^ 5 =
          2 * (progCodeSize shortQRawProg * (B + 1) ^ 5) +
          progCodeSize wordListEqProg * (B + 1) ^ 5 +
          80 * (shortQRawConstPack.1 * (B + 1) ^ 5) + 8192 * (B + 1) ^ 5 := by
        rw [C_find_pack.2]
        exact nat_mul4_add2 2 (progCodeSize shortQRawProg) (progCodeSize wordListEqProg)
          80 shortQRawConstPack.1 8192 ((B + 1) ^ 5)
      have hm1 := mul_succ_pow_mono (B := B) (progCodeSize shortQRawProg) (by decide : 4 ≤ 5)
      have hm2 := mul_succ_pow_mono (B := B) shortQRawConstPack.1 (by decide : 4 ≤ 5)
      rw [hd_si, hd_f]; rw [hd_m] at hmul
      clear hd_si hd_m hd_f C_find_pack
      generalize B * ((progCodeSize shortQRawProg + progCodeSize wordListEqProg +
        40 * shortQRawConstPack.1 + 4160) * (B + 1) ^ 4 + 2 * B + 10) = MB at hmul ⊢
      generalize progCodeSize shortQRawProg = pS, progCodeSize wordListEqProg = pW,
        shortQRawConstPack.1 = cS at hmul hm1 hm2 ⊢
      omega)
  let i0 := ((List.range B).find? findPred).getD B
  have hi0_le : i0 ≤ B := by
    dsimp only [i0]
    cases hf : (List.range B).find? findPred with
    | none => simp
    | some k => exact le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some hf))
  let env1 : List Val := [.nat i0, inp]
  have h1v0 : RunsIn (fun _ => false) (.var 0) env1 (.nat i0) (valSize (.nat i0) + 1) := runsIn_var_eq rfl
  have h1v1 : RunsIn (fun _ => false) (.var 1) env1 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hcond := runsIn_natLt h1v0 (runsIn_snd (runsIn_snd h1v1))
  have hite := runsIn_ite hcond
    (fun hlt => by
      have hi0_lt : i0 < B := of_decide_eq_true hlt
      have hsi0 := runsIn_shortQ_natToWord hcode hqB hfq hm hi0_lt h1v1 h1v0 (by omega)
        (by have := valSize_nat_le_of_le hi0_le; omega)
      let env2 : List Val := .list ((sOf i0).map Val.word) :: env1
      have h2v2 : RunsIn (fun _ => false) (.var 2) env2 inp (valSize inp + 1) := runsIn_var_eq rfl
      let acc : ℕ → List Word := fun k =>
        (List.range k).foldl (fun a j =>
          if a.length < q + 1 && decide (sOf j = sOf i0) then a ++ [wOf j] else a) []
      have hacc_props : ∀ k ≤ B, (acc k).length ≤ q + 1 ∧ ∀ w ∈ acc k, w.length ≤ B := by
        intro k hk; induction k with
        | zero => simp [acc]
        | succ k ih =>
          have hih := ih (by omega)
          dsimp only [acc] at hih ⊢
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          split_ifs with h
          · have h1 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
            refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun w hw => ?_⟩
            rcases List.mem_append.mp hw with hmem | hsing
            · exact hih.2 w hmem
            · simp only [List.mem_singleton] at hsing; subst hsing
              have : (wOf k).length = n := natToWord_len_n n k (by omega)
              omega
          · exact hih
      have hfold := runsIn_foldNat_inv (fun k => .list ((acc k).map Val.word))
        (runsIn_snd (runsIn_snd h2v2))
        (by simpa [acc] using runsIn_nilList (fun _ => false) env2)
        (stepCost := (progCodeSize shortQRawProg + progCodeSize wordListEqProg +
          40 * shortQRawConstPack.1 + 4224) * (B + 1) ^ 4)
        (fun j hj => by
          have hacc_j := hacc_props j (le_of_lt hj)
          have hvs_acc : valSize (.list ((acc j).map Val.word)) ≤ (B + 1) ^ 2 :=
            valSize_wordList_le_sq (le_trans hacc_j.1 hq) hacc_j.2
          let envJ : List Val := .nat j :: .list ((acc j).map Val.word) :: env2
          have hjv0 : RunsIn (fun _ => false) (.var 0) envJ (.nat j) (valSize (.nat j) + 1) :=
            runsIn_var_eq rfl
          have hjv1 : RunsIn (fun _ => false) (.var 1) envJ (.list ((acc j).map Val.word))
              (valSize (.list ((acc j).map Val.word)) + 1) := runsIn_var_eq rfl
          have hjv4 : RunsIn (fun _ => false) (.var 4) envJ inp (valSize inp + 1) := runsIn_var_eq rfl
          have hlen_c := runsIn_natLt (runsIn_listLen hjv1)
            (runsIn_natSucc (runsIn_fst (runsIn_snd (runsIn_fst hjv4))))
          have hite_j := runsIn_ite hlen_c
            (fun hlen_lt => by
              have hlen_lt' : (acc j).length < q + 1 := by
                have := of_decide_eq_true hlen_lt; simpa using this
              have hwj := runsIn_natToWord
                (runsIn_natAdd (runsIn_natSub (runsIn_snd (runsIn_snd hjv4))
                  (runsIn_constNat (fun _ => false) envJ 1)) hjv0)
              let envW : List Val := .word (wOf j) :: envJ
              have hwv0 : RunsIn (fun _ => false) (.var 0) envW (.word (wOf j))
                  (valSize (.word (wOf j)) + 1) := runsIn_var_eq rfl
              have hwv2 : RunsIn (fun _ => false) (.var 2) envW (.list ((acc j).map Val.word))
                  (valSize (.list ((acc j).map Val.word)) + 1) := runsIn_var_eq rfl
              have hwv3 : RunsIn (fun _ => false) (.var 3) envW (.list ((sOf i0).map Val.word))
                  (valSize (.list ((sOf i0).map Val.word)) + 1) := runsIn_var_eq rfl
              have hwv5 : RunsIn (fun _ => false) (.var 5) envW inp (valSize inp + 1) := runsIn_var_eq rfl
              have hw_len : (wOf j).length ≤ B := by
                have : (wOf j).length = n := natToWord_len_n n j hj; omega
              have hvs_wj : valSize (.word (wOf j)) ≤ B + 1 := valSize_word_le hw_len
              have hsj := runsIn_polyCall_40 (A := 24) (D := 1400)
                  (C_out := (progCodeSize shortQRawProg + 40 * shortQRawConstPack.1 + 2048) * (B + 1) ^ 4)
                  (runsIn_snd (runsIn_snd hwv5)) (runsIn_mkPair hwv5 hwv0)
                  (runsIn_shortQRawProg code_q q fq m B (wOf j) h1B hcode hqB hfq hm hw_len)
                  (le_refl _) (by decide) (by decide) (by omega) (by
                    have hvs_mB : valSize (.pair (.nat m) (.nat B)) ≤ 2 * B + 3 := by
                      have h1 := valSize_nat_le_of_le hm; have h2 := valSize_nat_le_of_le (le_refl B)
                      simp only [valSize_pair]; omega
                    have hcn : valSize inp + 1 + valSize (.pair (.nat m) (.nat B)) + 1 +
                        valSize (.nat B) + 1 ≤ 24 * (B + 1) := by omega
                    exact le_trans hcn (mul_succ_pow_one_le (B := B) 24 (by decide : 1 ≤ 4)))
                  (by omega : valSize inp + 1 + (valSize (.word (wOf j)) + 1) + valSize inp +
                    valSize (.word (wOf j)) + 2 ≤ 24 * (B + 1)) (by decide) (by
                have hpc := le_mul_succ_pow (progCodeSize shortQRawProg) B 4
                have hdist := nat_mul3_add (progCodeSize shortQRawProg) 40 shortQRawConstPack.1 2048 ((B + 1) ^ 4)
                have h24b : 24 * (B + 1) ≤ 3 * (B + 1) ^ 4 := by
                  have := Nat.mul_le_mul_left 12 hB1
                  have := Nat.mul_le_mul_left 6 hB2
                  have := Nat.mul_le_mul_left 3 hB3
                  omega
                have h8_4 : 8 ≤ (B + 1) ^ 4 := le_trans hB_cu (succ_pow_mono (B := B) (by decide : 3 ≤ 4))
                rw [hdist]
                generalize progCodeSize shortQRawProg = pS, shortQRawConstPack.1 = cS at hpc ⊢
                omega)
              have heq := runsIn_wordListEq_step h1B hm (hs_props j).1 (hs_props i0).1
                (hs_props j).2 (hs_props i0).2 hwv5 hsj hwv3 (by omega)
              have happ := runsIn_listAppend hwv2
                (runsIn_listCons hwv0 (runsIn_nilList (fun _ => false) envW))
              have hvs_sing : valSize (.list [.word (wOf j)]) = valSize (.word (wOf j)) + 2 := by
                rw [valSize_list_cons]; simp [valSize]
              have hvs_app : valSize (.list ((acc j).map Val.word ++ [.word (wOf j)])) ≤
                  (B + 1) ^ 2 + B + 3 := by
                have := valSize_list_append ((acc j).map Val.word) [.word (wOf j)]
                have hvs_nil : valSize (.list []) = 1 := by simp [valSize]
                omega
              have happ_le : RunsIn (fun _ => false)
                  (.binop .listAppend (.var 2) (.binop .listCons (.var 0) .nilList)) envW
                  (.list ((acc j).map Val.word ++ [.word (wOf j)])) (3 * (B + 1) ^ 2 + 2 * B + 12) := by
                have hvs_nil : valSize (.list []) = 1 := by simp [valSize]
                refine runsIn_mono_r happ ?_; omega
              have hite_w := runsIn_ite heq (fun _ => happ_le) (fun _ => hwv2)
              have hstep_eq : (if decide (sOf j = sOf i0) then
                  Val.list ((acc j).map Val.word ++ [.word (wOf j)])
                  else Val.list ((acc j).map Val.word)) = .list ((acc (j + 1)).map Val.word) := by
                have ha_eq : acc (j + 1) =
                    if (acc j).length < q + 1 && decide (sOf j = sOf i0) then
                      acc j ++ [wOf j] else acc j := by
                  dsimp only [acc]
                  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                rw [ha_eq]
                have hlt_t : decide ((acc j).length < q + 1) = true := decide_eq_true hlen_lt'
                rw [hlt_t, Bool.true_and]
                cases decide (sOf j = sOf i0) <;>
                  simp only [↓reduceIte, Bool.false_eq_true, List.map_append, List.map_cons,
                    List.map_nil]
              rw [hstep_eq] at hite_w
              refine runsIn_mono_r
                (c' := (progCodeSize shortQRawProg + 40 * shortQRawConstPack.1 + 2048) * (B + 1) ^ 4 +
                  (progCodeSize wordListEqProg + 2048) * (B + 1) ^ 4 + 16 * (B + 1) ^ 2 + 48 * B + 96)
                (runsIn_letIn hwj hite_w) ?_
              have hvs_1 : valSize (.nat 1) = 1 := by simp [valSize]
              have hvs_j := valSize_nat_le_of_le (le_of_lt hj)
              have hvs_sub := valSize_nat_le_of_le (by omega : B - 1 ≤ B)
              have hvs_add := valSize_nat_le_of_le (by omega : B - 1 + j ≤ 2 * B)
              have hvs_si0 := hvs_s i0
              have hpw2048 := mul_succ_pow_mono (B := B) (progCodeSize wordListEqProg + 2048) (by decide : 3 ≤ 4)
              have h24B1 := Nat.mul_le_mul_left 24 hB1
              dsimp only [wOf] at hvs_wj
              clear hv0 hfind h1v0 h1v1 hcond hsi0 h2v2 hjv0 hjv1 hjv4 hlen_c hwj
                hwv0 hwv2 hwv3 hwv5 hsj heq happ happ_le hite_w
              simp only [valSize_pair] at *
              omega)
            (fun _ => hjv1)
          have hval_eq : (if decide (((acc j).map Val.word).length < q + 1) then
              Val.list ((acc (j + 1)).map Val.word)
              else Val.list ((acc j).map Val.word)) =
              .list ((acc (j + 1)).map Val.word) := by
            by_cases hlt : (acc j).length < q + 1
            · simp [hlt]
            · simp only [List.length_map, hlt, decide_false, ↓reduceIte, Bool.false_eq_true]
              congr 1
              have ha_eq : acc (j + 1) =
                  if (acc j).length < q + 1 && decide (sOf j = sOf i0) then
                    acc j ++ [wOf j] else acc j := by
                dsimp only [acc]
                rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              rw [ha_eq]
              have hlt_f : decide ((acc j).length < q + 1) = false := decide_eq_false hlt
              rw [hlt_f, Bool.false_and]
              rfl
          rw [hval_eq] at hite_j
          refine runsIn_mono ?_ hite_j
          clear hv0 hfind h1v0 h1v1 hcond hsi0 h2v2 hjv0 hjv1 hjv4 hlen_c hite_j
          have hvs_al : valSize (.nat ((acc j).map Val.word).length) ≤ B + 1 := by
            rw [List.length_map]; exact valSize_nat_le_of_le (le_trans hacc_j.1 hq)
          have hvs_q1 : valSize (.nat (q + 1)) ≤ B + 1 := valSize_nat_le_of_le hq
          have hd1 := nat_mul3_add (progCodeSize shortQRawProg) 40 shortQRawConstPack.1 2048 ((B + 1) ^ 4)
          have hd2 := Nat.add_mul (progCodeSize wordListEqProg) 2048 ((B + 1) ^ 4)
          have hd_out := nat_mul4_add (progCodeSize shortQRawProg) (progCodeSize wordListEqProg)
            40 shortQRawConstPack.1 4224 ((B + 1) ^ 4)
          have h2_4 := succ_pow_mono (B := B) (by decide : 2 ≤ 4)
          have hB1_sq := Nat.mul_le_mul_left 24 hB1
          rw [hd1, hd2, hd_out]
          simp only [valSize_pair] at *
          generalize progCodeSize shortQRawProg = pS, progCodeSize wordListEqProg = pW,
            shortQRawConstPack.1 = cS at ⊢
          omega)
      have hfold_le := runsIn_mono_r
          (c' := (progCodeSize shortQRawProg + progCodeSize wordListEqProg +
            40 * shortQRawConstPack.1 + 4228) * (B + 1) ^ 5 + 10 * B + 20) hfold (by
        have h1 : (progCodeSize shortQRawProg + progCodeSize wordListEqProg +
            40 * shortQRawConstPack.1 + 4224) * (B + 1) ^ 4 + 1 ≤
            (progCodeSize shortQRawProg + progCodeSize wordListEqProg +
              40 * shortQRawConstPack.1 + 4228) * (B + 1) ^ 4 := by
          rw [Nat.add_mul _ 4224, Nat.add_mul _ 4228]
          generalize (progCodeSize shortQRawProg + progCodeSize wordListEqProg +
            40 * shortQRawConstPack.1) * (B + 1) ^ 4 = X
          omega
        have hmul := Nat.mul_le_mul (by omega : B ≤ B + 1) h1
        rw [Nat.mul_left_comm (B + 1) _ ((B + 1) ^ 4), Nat.mul_comm (B + 1) ((B + 1) ^ 4),
          ← Nat.pow_succ] at hmul
        clear hv0 hfind h1v0 h1v1 hcond hsi0 h2v2 hfold
        dsimp only [B] at *
        generalize (progCodeSize shortQRawProg + progCodeSize wordListEqProg +
          40 * shortQRawConstPack.1 + 4224) * (2 ^ n + 1) ^ 4 = S at hmul ⊢
        generalize (progCodeSize shortQRawProg + progCodeSize wordListEqProg +
          40 * shortQRawConstPack.1 + 4228) * (2 ^ n + 1) ^ 5 = T at hmul ⊢
        omega)
      refine runsIn_mono_r
          (c' := (progCodeSize shortQRawProg + progCodeSize wordListEqProg +
            40 * shortQRawConstPack.1 + 4228) * (B + 1) ^ 5 +
            (progCodeSize shortQRawProg + 40 * shortQRawConstPack.1 + 2048) * (B + 1) ^ 4 +
            2 * (B + 1) ^ 2 + 24 * B + 48) (runsIn_letIn hsi0 hfold_le) (by
        have hvs_si0 := hvs_s i0
        clear hv0 hfind h1v0 h1v1 hcond hsi0 h2v2 hfold hfold_le
        dsimp only [B] at hvs_mB hvs_B hvs_inp hvs_si0 ⊢
        omega))
    (fun _ => runsIn_nilList (fun _ => false) env1)
  have hres_eq : (if decide (i0 < B) then
      Val.list (((List.range B).foldl (fun a j =>
        if a.length < q + 1 && decide (sOf j = sOf i0) then a ++ [wOf j] else a) []).map Val.word)
      else .list []) = .list ((findBucket Q m q n).map Val.word) := by
    rw [findBucket_eq_two_pass]
    dsimp only
    change (if decide (i0 < B) then _ else _) = Val.list ((if i0 < B then _ else []).map Val.word)
    by_cases h : i0 < B
    · simp only [h, decide_true, ↓reduceIte]; rfl
    · simp only [h, decide_false, ↓reduceIte, Bool.false_eq_true, List.map_nil]
  rw [hres_eq] at hite
  refine runsIn_mono ?_ (runsIn_letIn hfind hite)
  clear hv0 hfind h1v0 h1v1 hcond hite hres_eq hs_props hvs_s
  have hvs_i0 := valSize_nat_le_of_le hi0_le
  have hvs_nil : valSize (.list []) = 1 := by simp [valSize]
  have hmul_find : B * (C_find_pack.1 * (B + 1) ^ 5 + 4 * B + 14) ≤
      C_find_pack.1 * (B + 1) ^ 6 + 4 * (B + 1) ^ 6 := by
    have h1 : C_find_pack.1 * (B + 1) ^ 5 + 4 * B + 14 ≤ (C_find_pack.1 + 4) * (B + 1) ^ 5 := by
      rw [Nat.add_mul C_find_pack.1 4]; generalize C_find_pack.1 * (B + 1) ^ 5 = CF; omega
    have h2 := Nat.mul_le_mul (by omega : B ≤ B + 1) h1
    rw [Nat.mul_left_comm (B + 1) _ ((B + 1) ^ 5), Nat.mul_comm (B + 1) ((B + 1) ^ 5),
      ← Nat.pow_succ, Nat.add_mul C_find_pack.1 4] at h2
    exact h2
  have hd_cf : C_find_pack.1 * (B + 1) ^ 6 =
      2 * (progCodeSize shortQRawProg * (B + 1) ^ 6) + progCodeSize wordListEqProg * (B + 1) ^ 6 +
      80 * (shortQRawConstPack.1 * (B + 1) ^ 6) + 8192 * (B + 1) ^ 6 := by
    rw [C_find_pack.2]
    exact nat_mul4_add2 2 (progCodeSize shortQRawProg) (progCodeSize wordListEqProg)
      80 shortQRawConstPack.1 8192 ((B + 1) ^ 6)
  have hd_si := nat_mul3_add (progCodeSize shortQRawProg) 40 shortQRawConstPack.1 2048 ((B + 1) ^ 4)
  have hd_fl := nat_mul4_add (progCodeSize shortQRawProg) (progCodeSize wordListEqProg)
    40 shortQRawConstPack.1 4228 ((B + 1) ^ 5)
  have hd_tot : findBucketRawConstPack.1 * (B + 1) ^ 6 =
      6 * (progCodeSize shortQRawProg * (B + 1) ^ 6) +
      4 * (progCodeSize wordListEqProg * (B + 1) ^ 6) +
      160 * (shortQRawConstPack.1 * (B + 1) ^ 6) + 32768 * (B + 1) ^ 6 := by
    rw [findBucketRawConstPack.2]
    exact nat_mul4_add2b 6 (progCodeSize shortQRawProg) 4 (progCodeSize wordListEqProg)
      160 shortQRawConstPack.1 32768 ((B + 1) ^ 6)
  have hm1 := mul_succ_pow_mono (B := B) (progCodeSize shortQRawProg) (by decide : 4 ≤ 6)
  have hm2 := mul_succ_pow_mono (B := B) (progCodeSize shortQRawProg) (by decide : 5 ≤ 6)
  have hm3 := mul_succ_pow_mono (B := B) (progCodeSize wordListEqProg) (by decide : 5 ≤ 6)
  have hm4 := mul_succ_pow_mono (B := B) shortQRawConstPack.1 (by decide : 4 ≤ 6)
  have hm5 := mul_succ_pow_mono (B := B) shortQRawConstPack.1 (by decide : 5 ≤ 6)
  have hB2_6 := succ_pow_mono (B := B) (by decide : 2 ≤ 6)
  have hB4_6 := succ_pow_mono (B := B) (by decide : 4 ≤ 6)
  have hB5_6 := succ_pow_mono (B := B) (by decide : 5 ≤ 6)
  rw [hd_cf] at hmul_find; rw [hd_si, hd_fl, hd_tot]
  generalize B * (C_find_pack.1 * (B + 1) ^ 5 + 4 * B + 14) = MF at hmul_find ⊢
  clear hd_cf C_find_pack
  generalize progCodeSize shortQRawProg = pS, progCodeSize wordListEqProg = pW,
    shortQRawConstPack.1 = cS at hmul_find hm1 hm2 hm3 hm4 hm5 ⊢
  omega

/-- Length and element-length bounds for raw simulated query lists `simQRaw`. -/
theorem simQRaw_props (code_q q fq B : ℕ) (x : Word) (hq : q ≤ B) (hfq : fq ≤ B) :
    let qs : List Word :=
      match evalProgAux (fun _ => false) fq [.word x] (decodeWordProg code_q) with
      | some ⟨(.list vs, _), _⟩ => (vs.take q).map Val.toWord
      | _ => []
    qs.length ≤ q ∧ qs.length ≤ B ∧ ∀ y ∈ qs, y.length ≤ B := by
  intro qs
  have h1 : qs.length ≤ q := by
    dsimp only [qs]
    cases evalProgAux (fun _ => false) fq [.word x] (decodeWordProg code_q) with
    | none => simp
    | some r => rcases r with ⟨⟨v, _⟩, _⟩; cases v <;> simp [List.length_take]
  refine ⟨h1, le_trans h1 hq, fun y hy => ?_⟩
  dsimp only [qs] at hy
  cases h : evalProgAux (fun _ => false) fq [.word x] (decodeWordProg code_q) with
  | none => rw [h] at hy; cases hy
  | some r =>
    rw [h] at hy; rcases r with ⟨⟨v, tr⟩, hr⟩
    cases v with
    | list vs =>
      simp only [List.mem_map] at hy; rcases hy with ⟨u, hu, rfl⟩
      have hvs_le : valSize (.list vs) ≤ fq := evalProgAux_valSize_le (fun _ => false) fq [.word x]
        (decodeWordProg code_q) ⟨(.list vs, tr), hr⟩ h
      have hu_le := valSize_mem_list_le (List.mem_of_mem_take hu)
      have hlen_u : u.toWord.length ≤ valSize u := by cases u <;> simp [Val.toWord, valSize]
      omega
    | bool _ => cases hy
    | nat _ => cases hy
    | word _ => cases hy
    | rat _ => cases hy
    | pair _ _ => cases hy

private theorem runsIn_simQ_step_64 {env : List Val} {nExpr argExpr : WordProg}
    {code_q q fq B cn ca : ℕ} {x : Word}
    (h1B : 1 ≤ B) (hcq : Nat.log 2 code_q ≤ B) (hq : q ≤ B) (hfq : fq ≤ B) (hx : x.length ≤ B)
    (hn : RunsIn (fun _ => false) nExpr env (.nat B) cn)
    (ha : RunsIn (fun _ => false) argExpr env
      (.pair (.pair (.nat code_q) (.pair (.nat q) (.nat fq))) (.word x)) ca)
    (hcn : cn ≤ 64 * (B + 1)) (hca : ca ≤ 64 * (B + 1)) :
    RunsIn (fun _ => false) (callPureProg simQRawProg (polyFuelProg 96 3 nExpr) argExpr) env
      (.list ((match evalProgAux (fun _ => false) fq [.word x] (decodeWordProg code_q) with
        | some ⟨(.list vs, _), _⟩ => (vs.take q).map Val.toWord
        | _ => []).map Val.word))
      (progCodeSize simQRawProg + 9000 * (B + 1) ^ 3) := by
  have hB1 : 2 * (B + 1) ≤ (B + 1) ^ 2 := by simpa only [pow_one] using two_mul_succ_pow_le h1B 1
  have h64_3 := mul_succ_pow_one_le (B := B) 64 (by decide : 1 ≤ 3)
  have h8 : 8 ≤ (B + 1) ^ 3 := two_pow_le_succ_pow h1B 3
  refine runsIn_polyCall_pow (A := 64) (K_tot := 8700) hn ha
    (runsIn_simQRawProg code_q q fq x B h1B hcq hq hfq hx) (le_refl _) (by decide)
    (le_trans (by omega) h64_3) (le_trans hcn h64_3) hca (by decide) ?_
  have h64 : 64 * (B + 1) ≤ 32 * (B + 1) ^ 2 := by
    have := Nat.mul_le_mul_left 32 hB1; omega
  have h32 := le_trans h64 (mul_succ_pow_mono (B := B) 32 (by decide : 2 ≤ 3))
  omega

private theorem runsIn_dedup_step_64 {env : List Val} {nExpr argExpr : WordProg}
    {flag : Bool} {m B cn ca : ℕ} {qs : List Word}
    (h1B : 1 ≤ B) (hm : m ≤ B) (hlen : qs.length ≤ B) (hwy : ∀ w ∈ qs, w.length ≤ B)
    (hn : RunsIn (fun _ => false) nExpr env (.nat B) cn)
    (ha : RunsIn (fun _ => false) argExpr env
      (.pair (.pair (.bool flag) (.nat m)) (.list (qs.map Val.word))) ca)
    (hcn : cn ≤ 64 * (B + 1)) (hca : ca ≤ 32 * (B + 1) ^ 2) :
    RunsIn (fun _ => false) (callPureProg dedupFilterProg (polyFuelProg 64 4 nExpr) argExpr) env
      (.list ((if flag then shortQueries m qs else longQueries m qs).map Val.word))
      (progCodeSize dedupFilterProg + 8200 * (B + 1) ^ 4) := by
  have h64_4 := mul_succ_pow_one_le (B := B) 64 (by decide : 1 ≤ 4)
  have h16 : 16 ≤ (B + 1) ^ 4 := two_pow_le_succ_pow h1B 4
  refine runsIn_polyCall_pow (A := 64) (K_tot := 8000) hn ha
    (runsIn_dedupFilterProg flag m qs B h1B hm hlen hwy) (le_refl _) (by decide)
    (le_trans (by omega) h64_4) (le_trans hcn h64_4) hca (by decide) ?_
  have h32 := mul_succ_pow_mono (B := B) 32 (by decide : 2 ≤ 4)
  omega

private theorem runsIn_combine_step_64 {env : List Val} {nExpr argExpr : WordProg}
    {m B zMask uMask cn ca : ℕ} {qs : List Word}
    (h1B : 1 ≤ B) (hm : m ≤ B) (hql : qs.length ≤ B) (hqw : ∀ w ∈ qs, w.length ≤ B)
    (hz : Nat.log 2 zMask ≤ B) (hu : Nat.log 2 uMask ≤ B)
    (hn : RunsIn (fun _ => false) nExpr env (.nat B) cn)
    (ha : RunsIn (fun _ => false) argExpr env
      (.pair (.pair (.nat m) (.list (qs.map Val.word)))
        (.pair (.pair (.list ((shortQueries m qs).map Val.word))
          (.list ((longQueries m qs).map Val.word)))
          (.pair (.nat zMask) (.nat uMask)))) ca)
    (hcn : cn ≤ 64 * (B + 1)) (hca : ca ≤ 64 * (B + 1) ^ 2) :
    RunsIn (fun _ => false) (callPureProg combineAnswersProg (polyFuelProg 128 4 nExpr) argExpr) env
      (.word (combineQueryAnswers m qs zMask uMask))
      (progCodeSize combineAnswersProg + 12600 * (B + 1) ^ 4) := by
  have h64_4 := mul_succ_pow_one_le (B := B) 64 (by decide : 1 ≤ 4)
  have h16 : 16 ≤ (B + 1) ^ 4 := two_pow_le_succ_pow h1B 4
  refine runsIn_polyCall_pow (A := 64) (K_tot := 12350) hn ha
    (runsIn_combineAnswersProg m qs zMask uMask B h1B hm hql hqw hz hu) (le_refl _) (by decide)
    (le_trans (by omega) h64_4) (le_trans hcn h64_4) hca (by decide) ?_
  have h64 := mul_succ_pow_mono (B := B) 64 (by decide : 2 ≤ 4)
  omega
private theorem runsIn_simE_step_64 {env : List Val} {nExpr argExpr : WordProg}
    {code_e fe B cn ca : ℕ} {x bs : Word} {res : Bool}
    (h1B : 1 ≤ B)
    (hsim : RunsIn (fun _ => false) simERawProg
      [.pair (.pair (.nat code_e) (.nat fe)) (.pair (.word x) (.word bs))] (.bool res) (64 * (B + 1)))
    (hn : RunsIn (fun _ => false) nExpr env (.nat B) cn)
    (ha : RunsIn (fun _ => false) argExpr env
      (.pair (.pair (.nat code_e) (.nat fe)) (.pair (.word x) (.word bs))) ca)
    (hcn : cn ≤ 64 * (B + 1))
    (hca : ca ≤ progCodeSize combineAnswersProg + 12600 * (B + 1) ^ 4 + 72 * (B + 1)) :
    RunsIn (fun _ => false) (callPureProg simERawProg (polyFuelProg 64 1 nExpr) argExpr) env (.bool res)
      (progCodeSize simERawProg + progCodeSize combineAnswersProg + 16000 * (B + 1) ^ 4) := by
  have hB1 : 2 * (B + 1) ≤ (B + 1) ^ 2 := by simpa only [pow_one] using two_mul_succ_pow_le h1B 1
  have h16 : 16 ≤ (B + 1) ^ 4 := two_pow_le_succ_pow h1B 4
  refine runsIn_polyCall_pow (A := 64) (K_tot := 4700) (c := 64) (k := 1) hn ha
    (by simpa only [pow_one] using hsim)
    (le_refl _) (by decide) (by rw [pow_one]; omega) (by rw [pow_one]; exact hcn) hca (by decide) ?_
  have h2350 := le_trans (by have := Nat.mul_le_mul_left 2350 hB1; omega : 4700 * (B + 1) ≤ 2350 * (B + 1) ^ 2)
    (mul_succ_pow_mono (B := B) 2350 (by decide : 2 ≤ 4))
  have h36 := le_trans (by have := Nat.mul_le_mul_left 36 hB1; omega : 72 * (B + 1) ≤ 36 * (B + 1) ^ 2)
    (mul_succ_pow_mono (B := B) 36 (by decide : 2 ≤ 4))
  rw [pow_one]; omega
/-- Closed 1-argument `WordProg` computing `majBit` from `[.pair stageParams (.pair (.word x) (.nat zMask))]`. -/
def majBitRawProg : WordProg :=
  let qP (v : WordProg) := .unop .fst (.unop .fst v)
  let eP (v : WordProg) := .unop .fst (.unop .snd (.unop .fst v))
  let mP (v : WordProg) := .unop .fst (.unop .snd (.unop .snd (.unop .fst v)))
  let bP (v : WordProg) := .unop .snd (.unop .snd (.unop .snd (.unop .snd (.unop .fst v))))
  let xP (v : WordProg) := .unop .fst (.unop .snd v)
  let zP (v : WordProg) := .unop .snd (.unop .snd v)
  .letIn (callPureProg simQRawProg (polyFuelProg 96 3 (bP (.var 0))) (.binop .mkPair (qP (.var 0)) (xP (.var 0))))
    -- env1: [qs, inp]
    (.letIn (callPureProg dedupFilterProg (polyFuelProg 64 4 (bP (.var 1)))
        (.binop .mkPair (.binop .mkPair (.constBool true) (mP (.var 1))) (.var 0)))
      -- env2: [qs_s, qs, inp]
      (.letIn (callPureProg dedupFilterProg (polyFuelProg 64 4 (bP (.var 2)))
          (.binop .mkPair (.binop .mkPair (.constBool false) (mP (.var 2))) (.var 1)))
        -- env3: [qs_l, qs_s, qs, inp]
        (.letIn (.unop .natPow2 (.unop .listLen (.var 0)))
          -- env4: [twoQl, qs_l, qs_s, qs, inp]
          (.binop .natLt (.var 0)
            (.binop .natMul (.constNat 2)
              (foldCountProg (.var 0)
                -- envJ: [uMask, cnt, twoQl, qs_l, qs_s, qs, inp]
                (callPureProg simERawProg (polyFuelProg 64 1 (bP (.var 6)))
                  (.binop .mkPair (eP (.var 6))
                    (.binop .mkPair (xP (.var 6))
                      (callPureProg combineAnswersProg (polyFuelProg 128 4 (bP (.var 6)))
                        (.binop .mkPair (.binop .mkPair (mP (.var 6)) (.var 5))
                          (.binop .mkPair (.binop .mkPair (.var 4) (.var 3))
                            (.binop .mkPair (zP (.var 6)) (.var 0))))))))))))))

/-- Degree-5 fuel constant for `majBitRawProg`. -/
def majBitRawConstPack : { n : ℕ // n =
    progCodeSize simQRawProg + 2 * progCodeSize dedupFilterProg +
      progCodeSize simERawProg + progCodeSize combineAnswersProg + 65536 } :=
  ⟨progCodeSize simQRawProg + 2 * progCodeSize dedupFilterProg +
    progCodeSize simERawProg + progCodeSize combineAnswersProg + 65536, rfl⟩

/-- `majBitRawProg` is oracle-free. -/
theorem majBitRawProg_isOracleFree : majBitRawProg.IsOracleFree := by
  simp only [majBitRawProg, foldCountProg, callPureProg, polyFuelProg, powProg,
    WordProg.IsOracleFree, and_self]

/-- Degree-5 fuel bound for `majBitRawProg`. -/
theorem runsIn_majBitRawProg (code_q q fq code_e fe m n B zMask : ℕ) (x : Word)
    (h1B : 1 ≤ B) (hcq : Nat.log 2 code_q ≤ B) (hce : Nat.log 2 code_e ≤ B)
    (hq : q ≤ B) (hfq : fq ≤ B) (hfe : fe ≤ B) (hm : m ≤ B) (hn : n ≤ B)
    (hx : x.length ≤ B) (h2q : 2 ^ q ≤ B) (hz : Nat.log 2 zMask ≤ B) :
    let Q : Word → List Word := fun w =>
      match evalProgAux (fun _ => false) fq [.word w] (decodeWordProg code_q) with
      | some ⟨(.list vs, _), _⟩ => (vs.take q).map Val.toWord
      | _ => []
    let E : Word → List Bool → Bool := fun w bs =>
      match evalProgAux (fun _ => false) fe [.pair (.word w) (.word bs)] (decodeWordProg code_e) with
      | some ⟨(out, _), _⟩ => out.toBool
      | none => false
    let params : Val :=
      .pair (.pair (.nat code_q) (.pair (.nat q) (.nat fq)))
        (.pair (.pair (.nat code_e) (.nat fe)) (.pair (.nat m) (.pair (.nat n) (.nat B))))
    RunsIn (fun _ => false) majBitRawProg [.pair params (.pair (.word x) (.nat zMask))]
      (.bool (majBit Q E m x zMask)) (majBitRawConstPack.1 * (B + 1) ^ 5) := by
  intro Q E params
  have hB1 : 2 * (B + 1) ≤ (B + 1) ^ 2 := by simpa only [pow_one] using two_mul_succ_pow_le h1B 1
  let inp : Val := .pair params (.pair (.word x) (.nat zMask))
  rcases valSize_bvmParams_chain hcq hce hq hfq hfe hm hn with
    ⟨hvs_qPack, hvs_ePack, hvs_nB, hvs_mnB, hvs_p2, hvs_params'⟩
  have hvs_params : valSize params ≤ 8 * B + 15 := hvs_params'
  have hvs_m := valSize_nat_le_of_le hm
  have hvs_x : valSize (.word x) ≤ B + 1 := valSize_word_le hx
  have hvs_z : valSize (.nat zMask) ≤ B + 1 := valSize_log_le hz
  have hvs_xz : valSize (.pair (.word x) (.nat zMask)) ≤ 2 * B + 3 := by rw [valSize_pair]; omega
  have hvs_inp : valSize inp ≤ 10 * B + 19 := by dsimp only [inp]; rw [valSize_pair]; omega
  let qs := Q x
  let qs_s := shortQueries m qs
  let qs_l := longQueries m qs
  have hqs_p := simQRaw_props code_q q fq B x hq hfq
  have hqs_len : qs.length ≤ B := hqs_p.2.1
  have hqs_wy : ∀ y ∈ qs, y.length ≤ B := hqs_p.2.2
  have hsp := shortLongQueries_spec m qs
  have h2ql : 2 ^ qs_l.length ≤ B :=
    le_trans (Nat.pow_le_pow_right (by omega) (le_trans hsp.2.2.2.2.1 hqs_p.1)) h2q
  have hqs_s_len : qs_s.length ≤ B := le_trans hsp.2.1 hqs_len
  have hqs_l_len : qs_l.length ≤ B := le_trans hsp.2.2.2.2.1 hqs_len
  have hvs_qs : valSize (.list (qs.map Val.word)) ≤ (B + 1) ^ 2 :=
    valSize_wordList_le_sq hqs_len hqs_wy
  have hvs_qss : valSize (.list (qs_s.map Val.word)) ≤ (B + 1) ^ 2 :=
    valSize_wordList_le_sq hqs_s_len (fun y hy => hqs_wy y ((hsp.2.2.1 y).mp hy).1)
  have hvs_qsl : valSize (.list (qs_l.map Val.word)) ≤ (B + 1) ^ 2 :=
    valSize_wordList_le_sq hqs_l_len (fun y hy => hqs_wy y ((hsp.2.2.2.2.2 y).mp hy).1)
  have hB64 : valSize inp + 1 + 19 * B + 38 ≤ 64 * (B + 1) := by omega
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have hB_0 := runsIn_bvmParams_B hcq hce hq hfq hfe hm hn hv0 (le_refl _) hB64
  have hqs_run := runsIn_simQ_step_64 h1B hcq hq hfq hx hB_0
    (runsIn_mkPair (runsIn_fst (runsIn_fst hv0)) (runsIn_fst (runsIn_snd hv0)))
    (le_refl _) (by clear hv0 hB_0; omega)
  have hvs_t := valSize_bool true; have hvs_f := valSize_bool false
  have hvs_a1a : valSize (.pair (.bool true) (.nat m)) ≤ B + 3 := by rw [valSize_pair, hvs_t]; omega
  have hvs_a2a : valSize (.pair (.bool false) (.nat m)) ≤ B + 3 := by rw [valSize_pair, hvs_f]; omega
  let env1 := [Val.list (qs.map Val.word), inp]
  have h1v0 : RunsIn (fun _ => false) (.var 0) env1 (.list (qs.map Val.word))
      (valSize (.list (qs.map Val.word)) + 1) := runsIn_var_eq rfl
  have h1v1 : RunsIn (fun _ => false) (.var 1) env1 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hB_1 := runsIn_bvmParams_B hcq hce hq hfq hfe hm hn h1v1 (le_refl _) hB64
  have hqss_run := runsIn_dedup_step_64 h1B hm hqs_len hqs_wy hB_1
    (runsIn_mkPair (runsIn_mkPair (runsIn_constBool _ env1 true)
      (runsIn_fst (runsIn_snd (runsIn_snd (runsIn_fst h1v1))))) h1v0)
    (le_refl _) (by clear hv0 hB_0 hqs_run h1v0 h1v1 hB_1; have := Nat.mul_le_mul_left 20 hB1; omega)
  let env2 := [Val.list (qs_s.map Val.word), Val.list (qs.map Val.word), inp]
  have h2v1 : RunsIn (fun _ => false) (.var 1) env2 (.list (qs.map Val.word))
      (valSize (.list (qs.map Val.word)) + 1) := runsIn_var_eq rfl
  have h2v2 : RunsIn (fun _ => false) (.var 2) env2 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hB_2 := runsIn_bvmParams_B hcq hce hq hfq hfe hm hn h2v2 (le_refl _) hB64
  have hqsl_run := runsIn_dedup_step_64 h1B hm hqs_len hqs_wy hB_2
    (runsIn_mkPair (runsIn_mkPair (runsIn_constBool _ env2 false)
      (runsIn_fst (runsIn_snd (runsIn_snd (runsIn_fst h2v2))))) h2v1)
    (le_refl _) (by
      clear hv0 hB_0 hqs_run h1v0 h1v1 hB_1 hqss_run h2v1 h2v2 hB_2
      have := Nat.mul_le_mul_left 20 hB1; omega)
  -- Step 4: `twoQl`
  let env3 := [Val.list (qs_l.map Val.word), Val.list (qs_s.map Val.word), Val.list (qs.map Val.word), inp]
  have h3v0 : RunsIn (fun _ => false) (.var 0) env3 (.list (qs_l.map Val.word))
      (valSize (.list (qs_l.map Val.word)) + 1) := runsIn_var_eq rfl
  have htwoQl := runsIn_natPow2 (runsIn_listLen h3v0)
  rw [List.length_map] at htwoQl
  -- Step 5: `foldCountProg`
  let env4 := Val.nat (2 ^ qs_l.length) :: env3
  have h4v0 : RunsIn (fun _ => false) (.var 0) env4 (.nat (2 ^ qs_l.length))
      (valSize (.nat (2 ^ qs_l.length)) + 1) := runsIn_var_eq rfl
  let pred : ℕ → Bool := fun uMask => E x (combineQueryAnswers m qs zMask uMask)
  have hcnt := runsIn_foldCountProg pred h4v0
    (cp := (progCodeSize simERawProg + progCodeSize combineAnswersProg + 16384) * (B + 1) ^ 4)
    (fun uMask hu a _ => by
      let envJ : List Val := .nat uMask :: .nat a :: env4
      have hjv0 : RunsIn (fun _ => false) (.var 0) envJ (.nat uMask) (valSize (.nat uMask) + 1) :=
        runsIn_var_eq rfl
      have hjv3 : RunsIn (fun _ => false) (.var 3) envJ (.list (qs_l.map Val.word))
          (valSize (.list (qs_l.map Val.word)) + 1) := runsIn_var_eq rfl
      have hjv4 : RunsIn (fun _ => false) (.var 4) envJ (.list (qs_s.map Val.word))
          (valSize (.list (qs_s.map Val.word)) + 1) := runsIn_var_eq rfl
      have hjv5 : RunsIn (fun _ => false) (.var 5) envJ (.list (qs.map Val.word))
          (valSize (.list (qs.map Val.word)) + 1) := runsIn_var_eq rfl
      have hjv6 : RunsIn (fun _ => false) (.var 6) envJ inp (valSize inp + 1) := runsIn_var_eq rfl
      have hB_j := runsIn_bvmParams_B hcq hce hq hfq hfe hm hn hjv6 (le_refl _) hB64
      have huB : uMask ≤ B := le_trans (le_of_lt hu) h2ql
      have hu_log : Nat.log 2 uMask ≤ B := le_trans (log2_le_self uMask) huB
      have hvs_u := valSize_nat_le_of_le huB
      have hcomb := runsIn_combine_step_64 h1B hm hqs_len hqs_wy hz hu_log hB_j
        (runsIn_mkPair
          (runsIn_mkPair (runsIn_fst (runsIn_snd (runsIn_snd (runsIn_fst hjv6)))) hjv5)
          (runsIn_mkPair (runsIn_mkPair hjv4 hjv3)
            (runsIn_mkPair (runsIn_snd (runsIn_snd hjv6)) hjv0))) (le_refl _) (by
        have hvs_mqs := valSize_pair_le hvs_m hvs_qs
        have hvs_qss' : valSize (.list ((shortQueries m qs).map Val.word)) ≤ (B + 1) ^ 2 := hvs_qss
        have hvs_qsl' : valSize (.list ((longQueries m qs).map Val.word)) ≤ (B + 1) ^ 2 := hvs_qsl
        have hvs_sl := valSize_pair_le hvs_qss' hvs_qsl'
        have hvs_zu := valSize_pair_le hvs_z hvs_u
        have hvs_r := valSize_pair_le hvs_sl hvs_zu
        clear hv0 hB_0 hqs_run h1v0 h1v1 hB_1 hqss_run h2v1 h2v2 hB_2 hqsl_run h3v0 htwoQl h4v0
          hjv0 hjv3 hjv4 hjv5 hjv6 hB_j
        have := Nat.mul_le_mul_left 24 hB1; omega)
      have hbs_len : (combineQueryAnswers m qs zMask uMask).length ≤ B := by
        simp only [combineQueryAnswers, List.length_map]; exact hqs_len
      have hsimE := runsIn_simE_step_64 h1B
        (runsIn_simERawProg code_e fe x (combineQueryAnswers m qs zMask uMask) B h1B hce hfe hx hbs_len)
        hB_j (runsIn_mkPair (runsIn_fst (runsIn_snd (runsIn_fst hjv6)))
          (runsIn_mkPair (runsIn_fst (runsIn_snd hjv6)) hcomb)) (le_refl _) (by
        have hvs_bs := valSize_word_le hbs_len
        have hvs_xbs := valSize_pair_le hvs_x hvs_bs
        clear hv0 hB_0 hqs_run h1v0 h1v1 hB_1 hqss_run h2v1 h2v2 hB_2 hqsl_run h3v0 htwoQl h4v0
          hjv0 hjv3 hjv4 hjv5 hjv6 hB_j hcomb
        omega)
      refine runsIn_mono ?_ hsimE
      have hd := nat_mul3_plain (progCodeSize simERawProg) (progCodeSize combineAnswersProg) 16384 ((B + 1) ^ 4)
      have hpc1 := le_mul_succ_pow (progCodeSize simERawProg) B 4
      have hpc2 := le_mul_succ_pow (progCodeSize combineAnswersProg) B 4
      have h16 : 16 ≤ (B + 1) ^ 4 := two_pow_le_succ_pow h1B 4
      rw [hd]
      clear hv0 hB_0 hqs_run h1v0 h1v1 hB_1 hqss_run h2v1 h2v2 hB_2 hqsl_run h3v0 htwoQl h4v0
        hjv0 hjv3 hjv4 hjv5 hjv6 hB_j hcomb hsimE
      generalize progCodeSize simERawProg = pE, progCodeSize combineAnswersProg = pC at hpc1 hpc2 ⊢
      omega)
  have hlt := runsIn_natLt h4v0 (runsIn_natMul (runsIn_constNat _ env4 2) hcnt)
  have hres : RunsIn (fun _ => false) majBitRawProg [inp] (.bool (majBit Q E m x zMask)) _ :=
    runsIn_letIn hqs_run (runsIn_letIn hqss_run (runsIn_letIn hqsl_run (runsIn_letIn htwoQl hlt)))
  refine runsIn_mono ?_ hres
  clear hv0 hB_0 hqs_run h1v0 h1v1 hB_1 hqss_run h2v1 h2v2 hB_2 hqsl_run h3v0 htwoQl h4v0 hcnt hlt hres
  have hvs_2 : valSize (.nat 2) ≤ 3 := by simp [valSize]; decide
  have hvs_ql : valSize (.nat qs_l.length) ≤ B + 1 := valSize_nat_le_of_le hqs_l_len
  have hvs_2ql : valSize (.nat (2 ^ qs_l.length)) ≤ B + 1 := valSize_nat_le_of_le h2ql
  have hcnt_le : ((List.range (2 ^ qs_l.length)).filter pred).length ≤ B :=
    le_trans (List.length_filter_le _ _) (by simp [h2ql])
  have hvs_cnt := valSize_nat_le_of_le hcnt_le
  have hvs_2cnt : valSize (.nat (2 * ((List.range (2 ^ qs_l.length)).filter pred).length)) ≤ 2 * B + 1 :=
    valSize_nat_le_of_le (by omega)
  have hmul : 2 ^ qs_l.length * ((progCodeSize simERawProg + progCodeSize combineAnswersProg + 16384) *
      (B + 1) ^ 4 + 2 * 2 ^ qs_l.length + 10) ≤
      (progCodeSize simERawProg + progCodeSize combineAnswersProg + 16400) * (B + 1) ^ 5 := by
    have h1 : (progCodeSize simERawProg + progCodeSize combineAnswersProg + 16384) * (B + 1) ^ 4 +
        2 * 2 ^ qs_l.length + 10 ≤
        (progCodeSize simERawProg + progCodeSize combineAnswersProg + 16400) * (B + 1) ^ 4 := by
      have hB1_4 := succ_pow_mono (B := B) (by decide : 1 ≤ 4); rw [pow_one] at hB1_4
      have h16 : 16 ≤ (B + 1) ^ 4 := two_pow_le_succ_pow h1B 4
      rw [Nat.add_mul _ 16384, Nat.add_mul _ 16400]
      generalize (progCodeSize simERawProg + progCodeSize combineAnswersProg) * (B + 1) ^ 4 = X; omega
    have h2 := Nat.mul_le_mul (by omega : 2 ^ qs_l.length ≤ B + 1) h1
    rw [Nat.mul_left_comm (B + 1) _ ((B + 1) ^ 4), Nat.mul_comm (B + 1) ((B + 1) ^ 4),
      ← Nat.pow_succ] at h2
    exact h2
  have hd_m := nat_mul3_add (progCodeSize simERawProg) 1 (progCodeSize combineAnswersProg)
    16400 ((B + 1) ^ 5)
  simp only [one_mul] at hd_m; rw [hd_m] at hmul
  have hd_tot : majBitRawConstPack.1 * (B + 1) ^ 5 =
      progCodeSize simQRawProg * (B + 1) ^ 5 + 2 * (progCodeSize dedupFilterProg * (B + 1) ^ 5) +
      progCodeSize simERawProg * (B + 1) ^ 5 + progCodeSize combineAnswersProg * (B + 1) ^ 5 +
      65536 * (B + 1) ^ 5 := by
    rw [majBitRawConstPack.2]
    exact nat_mul5_maj (progCodeSize simQRawProg) (progCodeSize dedupFilterProg)
      (progCodeSize simERawProg) (progCodeSize combineAnswersProg) 65536 ((B + 1) ^ 5)
  rw [hd_tot]
  have hp1 := le_mul_succ_pow (progCodeSize simQRawProg) B 5
  have hp2 := le_mul_succ_pow (progCodeSize dedupFilterProg) B 5
  have hB1_5 := succ_pow_mono (B := B) (by decide : 1 ≤ 5); rw [pow_one] at hB1_5
  have hB2_5 := succ_pow_mono (B := B) (by decide : 2 ≤ 5); have hB3_5 := succ_pow_mono (B := B) (by decide : 3 ≤ 5)
  have hB4_5 := succ_pow_mono (B := B) (by decide : 4 ≤ 5); have hB_5 := two_pow_le_succ_pow h1B 5
  generalize progCodeSize simQRawProg = p1, progCodeSize dedupFilterProg = p2c,
    progCodeSize simERawProg = p3, progCodeSize combineAnswersProg = p4 at hp1 hp2 hmul ⊢
  generalize 2 ^ qs_l.length * ((p3 + p4 + 16384) * (B + 1) ^ 4 + 2 * 2 ^ qs_l.length + 10) = M at hmul ⊢
  omega

/-- Closed 1-argument `WordProg` computing `(longQueries m (Q x), truthBits)` for the minority event
`u ↦ (E x (combineQueryAnswers m (Q x) zMask u) == b0)` from `[.pair stageParams (.pair (.word x)
(.pair (.nat zMask) (.bool b0)))]`. -/
def longTruthBitsRawProg : WordProg :=
  let qP (v : WordProg) := .unop .fst (.unop .fst v)
  let eP (v : WordProg) := .unop .fst (.unop .snd (.unop .fst v))
  let mP (v : WordProg) := .unop .fst (.unop .snd (.unop .snd (.unop .fst v)))
  let bP (v : WordProg) := .unop .snd (.unop .snd (.unop .snd (.unop .snd (.unop .fst v))))
  let xP (v : WordProg) := .unop .fst (.unop .snd v)
  let zP (v : WordProg) := .unop .fst (.unop .snd (.unop .snd v))
  let b0P (v : WordProg) := .unop .snd (.unop .snd (.unop .snd v))
  .letIn (callPureProg simQRawProg (polyFuelProg 96 3 (bP (.var 0))) (.binop .mkPair (qP (.var 0)) (xP (.var 0))))
    (.letIn (callPureProg dedupFilterProg (polyFuelProg 64 4 (bP (.var 1)))
        (.binop .mkPair (.binop .mkPair (.constBool true) (mP (.var 1))) (.var 0)))
      (.letIn (callPureProg dedupFilterProg (polyFuelProg 64 4 (bP (.var 2)))
          (.binop .mkPair (.binop .mkPair (.constBool false) (mP (.var 2))) (.var 1)))
        (.letIn (.unop .natPow2 (.unop .listLen (.var 0)))
          -- env4: [twoQl, qs_l, qs_s, qs, inp]
          (.binop .mkPair (.var 1)
            (foldWordProg (.var 0)
              -- envJ: [uMask, acc, twoQl, qs_l, qs_s, qs, inp]
              (.binop .boolEq
                (callPureProg simERawProg (polyFuelProg 64 1 (bP (.var 6)))
                  (.binop .mkPair (eP (.var 6))
                    (.binop .mkPair (xP (.var 6))
                      (callPureProg combineAnswersProg (polyFuelProg 128 4 (bP (.var 6)))
                        (.binop .mkPair (.binop .mkPair (mP (.var 6)) (.var 5))
                          (.binop .mkPair (.binop .mkPair (.var 4) (.var 3))
                            (.binop .mkPair (zP (.var 6)) (.var 0))))))))
                (b0P (.var 6))))))))

/-- `longTruthBitsRawProg` is oracle-free. -/
theorem longTruthBitsRawProg_isOracleFree : longTruthBitsRawProg.IsOracleFree := by
  simp only [longTruthBitsRawProg, foldWordProg, callPureProg, polyFuelProg, powProg,
    WordProg.IsOracleFree, and_self]

/-- Degree-5 fuel bound for `longTruthBitsRawProg`. -/
theorem runsIn_longTruthBitsRawProg (code_q q fq code_e fe m n B zMask : ℕ) (x : Word) (b0 : Bool)
    (h1B : 1 ≤ B) (hcq : Nat.log 2 code_q ≤ B) (hce : Nat.log 2 code_e ≤ B)
    (hq : q ≤ B) (hfq : fq ≤ B) (hfe : fe ≤ B) (hm : m ≤ B) (hn : n ≤ B)
    (hx : x.length ≤ B) (h2q : 2 ^ q ≤ B) (hz : Nat.log 2 zMask ≤ B) :
    let Q : Word → List Word := fun w =>
      match evalProgAux (fun _ => false) fq [.word w] (decodeWordProg code_q) with
      | some ⟨(.list vs, _), _⟩ => (vs.take q).map Val.toWord
      | _ => []
    let E : Word → List Bool → Bool := fun w bs =>
      match evalProgAux (fun _ => false) fe [.pair (.word w) (.word bs)] (decodeWordProg code_e) with
      | some ⟨(out, _), _⟩ => out.toBool
      | none => false
    let qs_l := longQueries m (Q x)
    let tb : Word := (List.range (2 ^ qs_l.length)).map fun uMask =>
      E x (combineQueryAnswers m (Q x) zMask uMask) == b0
    let params : Val :=
      .pair (.pair (.nat code_q) (.pair (.nat q) (.nat fq)))
        (.pair (.pair (.nat code_e) (.nat fe)) (.pair (.nat m) (.pair (.nat n) (.nat B))))
    RunsIn (fun _ => false) longTruthBitsRawProg
      [.pair params (.pair (.word x) (.pair (.nat zMask) (.bool b0)))]
      (.pair (.list (qs_l.map Val.word)) (.word tb)) (majBitRawConstPack.1 * (B + 1) ^ 5) := by
  intro Q E qs_l tb params
  have hB1 : 2 * (B + 1) ≤ (B + 1) ^ 2 := by simpa only [pow_one] using two_mul_succ_pow_le h1B 1
  have hB4 : 2 * (B + 1) ^ 4 ≤ (B + 1) ^ 5 := two_mul_succ_pow_le h1B 4
  have hB_4 : 16 ≤ (B + 1) ^ 4 := two_pow_le_succ_pow h1B 4
  let inp : Val := .pair params (.pair (.word x) (.pair (.nat zMask) (.bool b0)))
  rcases valSize_bvmParams_chain hcq hce hq hfq hfe hm hn with
    ⟨hvs_qPack, hvs_ePack, hvs_nB, hvs_mnB, hvs_p2, hvs_params'⟩
  have hvs_params : valSize params ≤ 8 * B + 15 := hvs_params'
  have hvs_m := valSize_nat_le_of_le hm
  have hvs_x : valSize (.word x) ≤ B + 1 := valSize_word_le hx
  have hvs_z : valSize (.nat zMask) ≤ B + 1 := valSize_log_le hz
  have hvs_b0 : valSize (.bool b0) = 1 := valSize_bool b0
  have hvs_zb : valSize (.pair (.nat zMask) (.bool b0)) ≤ B + 3 := by rw [valSize_pair, hvs_b0]; omega
  have hvs_xzb : valSize (.pair (.word x) (.pair (.nat zMask) (.bool b0))) ≤ 2 * B + 5 := by
    rw [valSize_pair]; omega
  have hvs_inp : valSize inp ≤ 10 * B + 21 := by dsimp only [inp]; rw [valSize_pair]; omega
  let qs := Q x
  let qs_s := shortQueries m qs
  have hqs_p := simQRaw_props code_q q fq B x hq hfq
  have hqs_len : qs.length ≤ B := hqs_p.2.1
  have hqs_wy : ∀ y ∈ qs, y.length ≤ B := hqs_p.2.2
  have hsp := shortLongQueries_spec m qs
  have hqsl_q : qs_l.length ≤ q := le_trans hsp.2.2.2.2.1 hqs_p.1
  have h2ql : 2 ^ qs_l.length ≤ B := le_trans (Nat.pow_le_pow_right (by omega) hqsl_q) h2q
  have hqs_s_len : qs_s.length ≤ B := le_trans hsp.2.1 hqs_len
  have hqs_l_len : qs_l.length ≤ B := le_trans hsp.2.2.2.2.1 hqs_len
  have hqs_s_w : ∀ y ∈ qs_s, y.length ≤ B := fun y hy => hqs_wy y ((hsp.2.2.1 y).mp hy).1
  have hqs_l_w : ∀ y ∈ qs_l, y.length ≤ B := fun y hy => hqs_wy y ((hsp.2.2.2.2.2 y).mp hy).1
  have hvs_qs : valSize (.list (qs.map Val.word)) ≤ (B + 1) ^ 2 :=
    valSize_wordList_le_sq hqs_len hqs_wy
  have hvs_qss : valSize (.list (qs_s.map Val.word)) ≤ (B + 1) ^ 2 :=
    valSize_wordList_le_sq hqs_s_len hqs_s_w
  have hvs_qsl : valSize (.list (qs_l.map Val.word)) ≤ (B + 1) ^ 2 :=
    valSize_wordList_le_sq hqs_l_len hqs_l_w
  have hB64 : valSize inp + 1 + 19 * B + 38 ≤ 64 * (B + 1) := by omega
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have hB_0 := runsIn_bvmParams_B hcq hce hq hfq hfe hm hn hv0 (le_refl _) hB64
  have hqs_run := runsIn_simQ_step_64 h1B hcq hq hfq hx hB_0
    (runsIn_mkPair (runsIn_fst (runsIn_fst hv0)) (runsIn_fst (runsIn_snd hv0)))
    (le_refl _) (by clear hv0 hB_0; omega)
  have hvs_t := valSize_bool true; have hvs_f := valSize_bool false
  have hvs_a1a : valSize (.pair (.bool true) (.nat m)) ≤ B + 3 := by rw [valSize_pair, hvs_t]; omega
  have hvs_a2a : valSize (.pair (.bool false) (.nat m)) ≤ B + 3 := by rw [valSize_pair, hvs_f]; omega
  let env1 := [Val.list (qs.map Val.word), inp]
  have h1v0 : RunsIn (fun _ => false) (.var 0) env1 (.list (qs.map Val.word))
      (valSize (.list (qs.map Val.word)) + 1) := runsIn_var_eq rfl
  have h1v1 : RunsIn (fun _ => false) (.var 1) env1 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hB_1 := runsIn_bvmParams_B hcq hce hq hfq hfe hm hn h1v1 (le_refl _) hB64
  have hqss_run := runsIn_dedup_step_64 h1B hm hqs_len hqs_wy hB_1
    (runsIn_mkPair (runsIn_mkPair (runsIn_constBool _ env1 true)
      (runsIn_fst (runsIn_snd (runsIn_snd (runsIn_fst h1v1))))) h1v0)
    (le_refl _) (by clear hv0 hB_0 hqs_run h1v0 h1v1 hB_1; have := Nat.mul_le_mul_left 20 hB1; omega)
  let env2 := [Val.list (qs_s.map Val.word), Val.list (qs.map Val.word), inp]
  have h2v1 : RunsIn (fun _ => false) (.var 1) env2 (.list (qs.map Val.word))
      (valSize (.list (qs.map Val.word)) + 1) := runsIn_var_eq rfl
  have h2v2 : RunsIn (fun _ => false) (.var 2) env2 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hB_2 := runsIn_bvmParams_B hcq hce hq hfq hfe hm hn h2v2 (le_refl _) hB64
  have hqsl_run := runsIn_dedup_step_64 h1B hm hqs_len hqs_wy hB_2
    (runsIn_mkPair (runsIn_mkPair (runsIn_constBool _ env2 false)
      (runsIn_fst (runsIn_snd (runsIn_snd (runsIn_fst h2v2))))) h2v1)
    (le_refl _) (by
      clear hv0 hB_0 hqs_run h1v0 h1v1 hB_1 hqss_run h2v1 h2v2 hB_2
      have := Nat.mul_le_mul_left 20 hB1; omega)
  let env3 := [Val.list (qs_l.map Val.word), Val.list (qs_s.map Val.word), Val.list (qs.map Val.word), inp]
  have h3v0 : RunsIn (fun _ => false) (.var 0) env3 (.list (qs_l.map Val.word))
      (valSize (.list (qs_l.map Val.word)) + 1) := runsIn_var_eq rfl
  have htwoQl := runsIn_natPow2 (runsIn_listLen h3v0)
  rw [List.length_map] at htwoQl
  let env4 := Val.nat (2 ^ qs_l.length) :: env3
  have h4v0 : RunsIn (fun _ => false) (.var 0) env4 (.nat (2 ^ qs_l.length))
      (valSize (.nat (2 ^ qs_l.length)) + 1) := runsIn_var_eq rfl
  have h4v1 : RunsIn (fun _ => false) (.var 1) env4 (.list (qs_l.map Val.word))
      (valSize (.list (qs_l.map Val.word)) + 1) := runsIn_var_eq rfl
  let bitFn : ℕ → Bool := fun uMask => E x (combineQueryAnswers m qs zMask uMask) == b0
  have htb := runsIn_foldWordProg bitFn h4v0
    (cb := (progCodeSize simERawProg + progCodeSize combineAnswersProg + 16384) * (B + 1) ^ 4)
    (fun uMask hu acc _ => by
      let envJ : List Val := .nat uMask :: .word acc :: env4
      have hjv0 : RunsIn (fun _ => false) (.var 0) envJ (.nat uMask) (valSize (.nat uMask) + 1) :=
        runsIn_var_eq rfl
      have hjv3 : RunsIn (fun _ => false) (.var 3) envJ (.list (qs_l.map Val.word))
          (valSize (.list (qs_l.map Val.word)) + 1) := runsIn_var_eq rfl
      have hjv4 : RunsIn (fun _ => false) (.var 4) envJ (.list (qs_s.map Val.word))
          (valSize (.list (qs_s.map Val.word)) + 1) := runsIn_var_eq rfl
      have hjv5 : RunsIn (fun _ => false) (.var 5) envJ (.list (qs.map Val.word))
          (valSize (.list (qs.map Val.word)) + 1) := runsIn_var_eq rfl
      have hjv6 : RunsIn (fun _ => false) (.var 6) envJ inp (valSize inp + 1) := runsIn_var_eq rfl
      have hB_j := runsIn_bvmParams_B hcq hce hq hfq hfe hm hn hjv6 (le_refl _) hB64
      have huB : uMask ≤ B := le_trans (le_of_lt hu) h2ql
      have hu_log : Nat.log 2 uMask ≤ B := le_trans (log2_le_self uMask) huB
      have hvs_u := valSize_nat_le_of_le huB
      have hvs_mqs : valSize (.pair (.nat m) (.list (qs.map Val.word))) ≤ (B + 1) ^ 2 + B + 3 := by
        rw [valSize_pair]; omega
      have hvs_qss' : valSize (.list ((shortQueries m qs).map Val.word)) ≤ (B + 1) ^ 2 := hvs_qss
      have hvs_qsl' : valSize (.list ((longQueries m qs).map Val.word)) ≤ (B + 1) ^ 2 := hvs_qsl
      have hvs_sl : valSize (.pair (.list ((shortQueries m qs).map Val.word))
          (.list ((longQueries m qs).map Val.word))) ≤ 2 * (B + 1) ^ 2 + 2 := by rw [valSize_pair]; omega
      have hvs_zu : valSize (.pair (.nat zMask) (.nat uMask)) ≤ 2 * B + 3 := by
        rw [valSize_pair]; omega
      have hvs_slzu : valSize (.pair (.pair (.list ((shortQueries m qs).map Val.word))
          (.list ((longQueries m qs).map Val.word)))
          (.pair (.nat zMask) (.nat uMask))) ≤ 2 * (B + 1) ^ 2 + 2 * B + 6 := by
        rw [valSize_pair]; omega
      have hcomb := runsIn_combine_step_64 h1B hm hqs_len hqs_wy hz hu_log hB_j
        (runsIn_mkPair
          (runsIn_mkPair (runsIn_fst (runsIn_snd (runsIn_snd (runsIn_fst hjv6)))) hjv5)
          (runsIn_mkPair (runsIn_mkPair hjv4 hjv3)
            (runsIn_mkPair (runsIn_fst (runsIn_snd (runsIn_snd hjv6))) hjv0)))
        (le_refl _) (by
          clear hv0 hB_0 hqs_run h1v0 h1v1 hB_1 hqss_run h2v1 h2v2 hB_2 hqsl_run h3v0 htwoQl h4v0
            h4v1 hjv0 hjv3 hjv4 hjv5 hjv6 hB_j
          have := Nat.mul_le_mul_left 24 hB1; omega)
      have hbs_len : (combineQueryAnswers m qs zMask uMask).length ≤ B := by
        simp only [combineQueryAnswers, List.length_map]; exact hqs_len
      have hvs_bs : valSize (.word (combineQueryAnswers m qs zMask uMask)) ≤ B + 1 :=
        valSize_word_le hbs_len
      have hvs_xbs : valSize (.pair (.word x) (.word (combineQueryAnswers m qs zMask uMask))) ≤
          2 * B + 3 := by rw [valSize_pair]; omega
      have hsimE := runsIn_simE_step_64 h1B
        (runsIn_simERawProg code_e fe x (combineQueryAnswers m qs zMask uMask) B h1B hce hfe hx hbs_len)
        hB_j (runsIn_mkPair (runsIn_fst (runsIn_snd (runsIn_fst hjv6)))
          (runsIn_mkPair (runsIn_fst (runsIn_snd hjv6)) hcomb))
        (le_refl _) (by
          clear hv0 hB_0 hqs_run h1v0 h1v1 hB_1 hqss_run h2v1 h2v2 hB_2 hqsl_run h3v0 htwoQl h4v0
            h4v1 hjv0 hjv3 hjv4 hjv5 hjv6 hB_j hcomb
          omega)
      have heq := runsIn_boolEq hsimE (runsIn_snd (runsIn_snd (runsIn_snd hjv6)))
      refine runsIn_mono ?_ heq
      have hd := nat_mul3_plain (progCodeSize simERawProg) (progCodeSize combineAnswersProg) 16384 ((B + 1) ^ 4)
      have hpc1 := le_mul_succ_pow (progCodeSize simERawProg) B 4
      have hpc2 := le_mul_succ_pow (progCodeSize combineAnswersProg) B 4
      rw [hd]
      clear hv0 hB_0 hqs_run h1v0 h1v1 hB_1 hqss_run h2v1 h2v2 hB_2 hqsl_run h3v0 htwoQl h4v0
        h4v1 hjv0 hjv3 hjv4 hjv5 hjv6 hB_j hcomb hsimE heq
      have h384 : 16000 * (B + 1) ^ 4 + 384 * (B + 1) ^ 4 = 16384 * (B + 1) ^ 4 := by
        rw [← Nat.add_mul]
      have hB1_4 := succ_pow_mono (B := B) (by decide : 1 ≤ 4); rw [pow_one] at hB1_4
      have h60 : 60 ≤ 384 * (B + 1) ^ 4 := by have := hB_4; omega
      generalize progCodeSize simERawProg = pE, progCodeSize combineAnswersProg = pC at hpc1 hpc2 ⊢
      omega)
  have hpair := runsIn_mkPair h4v1 htb
  have hres : RunsIn (fun _ => false) longTruthBitsRawProg [inp]
      (.pair (.list (qs_l.map Val.word)) (.word tb)) _ :=
    runsIn_letIn hqs_run (runsIn_letIn hqss_run (runsIn_letIn hqsl_run (runsIn_letIn htwoQl hpair)))
  refine runsIn_mono ?_ hres
  clear hv0 hB_0 hqs_run h1v0 h1v1 hB_1 hqss_run h2v1 h2v2 hB_2 hqsl_run h3v0 htwoQl h4v0 h4v1
    htb hpair hres
  have hvs_ql : valSize (.nat qs_l.length) ≤ B + 1 := valSize_nat_le_of_le hqs_l_len
  have hvs_2ql : valSize (.nat (2 ^ qs_l.length)) ≤ B + 1 := valSize_nat_le_of_le h2ql
  have hvs_tb : valSize (.word ((List.range (2 ^ qs_l.length)).map bitFn)) ≤ B + 1 := by
    simp [valSize]; omega
  have hvs_out := valSize_pair_le hvs_qsl hvs_tb
  have hmul : 2 ^ qs_l.length * ((progCodeSize simERawProg + progCodeSize combineAnswersProg + 16384) *
      (B + 1) ^ 4 + 2 * 2 ^ qs_l.length + 12) ≤
      (progCodeSize simERawProg + progCodeSize combineAnswersProg + 16400) * (B + 1) ^ 5 := by
    have h1 : (progCodeSize simERawProg + progCodeSize combineAnswersProg + 16384) * (B + 1) ^ 4 +
        2 * 2 ^ qs_l.length + 12 ≤
        (progCodeSize simERawProg + progCodeSize combineAnswersProg + 16400) * (B + 1) ^ 4 := by
      have hB1_4 := succ_pow_mono (B := B) (by decide : 1 ≤ 4); rw [pow_one] at hB1_4
      rw [Nat.add_mul _ 16384, Nat.add_mul _ 16400]
      generalize (progCodeSize simERawProg + progCodeSize combineAnswersProg) * (B + 1) ^ 4 = X; omega
    have h2 := Nat.mul_le_mul (by omega : 2 ^ qs_l.length ≤ B + 1) h1
    rw [Nat.mul_left_comm (B + 1) _ ((B + 1) ^ 4), Nat.mul_comm (B + 1) ((B + 1) ^ 4),
      ← Nat.pow_succ] at h2
    exact h2
  have hd_m := nat_mul3_add (progCodeSize simERawProg) 1 (progCodeSize combineAnswersProg)
    16400 ((B + 1) ^ 5)
  simp only [one_mul] at hd_m; rw [hd_m] at hmul
  have hd_tot : majBitRawConstPack.1 * (B + 1) ^ 5 =
      progCodeSize simQRawProg * (B + 1) ^ 5 + 2 * (progCodeSize dedupFilterProg * (B + 1) ^ 5) +
      progCodeSize simERawProg * (B + 1) ^ 5 + progCodeSize combineAnswersProg * (B + 1) ^ 5 +
      65536 * (B + 1) ^ 5 := by
    rw [majBitRawConstPack.2]
    exact nat_mul5_maj (progCodeSize simQRawProg) (progCodeSize dedupFilterProg)
      (progCodeSize simERawProg) (progCodeSize combineAnswersProg) 65536 ((B + 1) ^ 5)
  rw [hd_tot]
  have hp1 := le_mul_succ_pow (progCodeSize simQRawProg) B 5
  have hp2 := le_mul_succ_pow (progCodeSize dedupFilterProg) B 5
  have hB1_5 := succ_pow_mono (B := B) (by decide : 1 ≤ 5); rw [pow_one] at hB1_5
  have hB2_5 := succ_pow_mono (B := B) (by decide : 2 ≤ 5); have hB3_5 := succ_pow_mono (B := B) (by decide : 3 ≤ 5)
  have hB4_5 := succ_pow_mono (B := B) (by decide : 4 ≤ 5); have hB_5 := two_pow_le_succ_pow h1B 5
  generalize progCodeSize simQRawProg = p1, progCodeSize dedupFilterProg = p2c,
    progCodeSize simERawProg = p3, progCodeSize combineAnswersProg = p4 at hp1 hp2 hmul ⊢
  generalize 2 ^ qs_l.length * ((p3 + p4 + 16384) * (B + 1) ^ 4 + 2 * 2 ^ qs_l.length + 12) = M at hmul ⊢
  omega

/-- Closed 1-argument `WordProg` computing `inMajRange Q E m bucket zLen aMask` from
`[.pair stageParams (.pair (.list (bucket.map Val.word)) (.pair (.nat zLen) (.nat aMask)))]`. -/
def inMajRangeRawProg : WordProg :=
  let bP (v : WordProg) := .unop .snd (.unop .snd (.unop .snd (.unop .snd (.unop .fst v))))
  let bktP (v : WordProg) := .unop .fst (.unop .snd v)
  let zLenP (v : WordProg) := .unop .fst (.unop .snd (.unop .snd v))
  let aMaskP (v : WordProg) := .unop .snd (.unop .snd (.unop .snd v))
  foldAnyProg (.unop .natPow2 (zLenP (.var 0)))
    -- envZ: [zMask, accZ, inp]
    (foldAllProg (.unop .listLen (bktP (.var 2)))
      -- envI: [i, accI, zMask, accZ, inp]
      (.binop .boolEq
        (maskBitExpr (aMaskP (.var 4)) (.var 0))
        (callPureProg majBitRawProg (polyFuelProg majBitRawConstPack.1 5 (bP (.var 4)))
          (.binop .mkPair (.unop .fst (.var 4))
            (.binop .mkPair (.binop .listGet (.var 0) (bktP (.var 4))) (.var 2))))))

/-- Degree-7 fuel constant for `inMajRangeRawProg`. -/
def inMajRangeRawConstPack : { n : ℕ // n = progCodeSize majBitRawProg + 40 * majBitRawConstPack.1 + 4096 } :=
  ⟨progCodeSize majBitRawProg + 40 * majBitRawConstPack.1 + 4096, rfl⟩

/-- `inMajRangeRawProg` is oracle-free. -/
theorem inMajRangeRawProg_isOracleFree : inMajRangeRawProg.IsOracleFree := by
  simp only [inMajRangeRawProg, foldAnyProg, foldAllProg, maskBitExpr, callPureProg,
    polyFuelProg, powProg, WordProg.IsOracleFree, and_self]

/-- Degree-7 fuel bound for `inMajRangeRawProg`. -/
theorem runsIn_inMajRangeRawProg (code_q q fq code_e fe m n B zLen aMask : ℕ) (bucket : List Word)
    (h1B : 1 ≤ B) (hcq : Nat.log 2 code_q ≤ B) (hce : Nat.log 2 code_e ≤ B)
    (hq : q ≤ B) (hfq : fq ≤ B) (hfe : fe ≤ B) (hm : m ≤ B) (hn : n ≤ B)
    (h2q : 2 ^ q ≤ B) (h2z : 2 ^ zLen ≤ B) (hbl : bucket.length ≤ B)
    (hbw : ∀ w ∈ bucket, w.length ≤ B) (ha : Nat.log 2 aMask ≤ B) :
    let Q : Word → List Word := fun w =>
      match evalProgAux (fun _ => false) fq [.word w] (decodeWordProg code_q) with
      | some ⟨(.list vs, _), _⟩ => (vs.take q).map Val.toWord
      | _ => []
    let E : Word → List Bool → Bool := fun w bs =>
      match evalProgAux (fun _ => false) fe [.pair (.word w) (.word bs)] (decodeWordProg code_e) with
      | some ⟨(out, _), _⟩ => out.toBool
      | none => false
    let params : Val :=
      .pair (.pair (.nat code_q) (.pair (.nat q) (.nat fq)))
        (.pair (.pair (.nat code_e) (.nat fe)) (.pair (.nat m) (.pair (.nat n) (.nat B))))
    RunsIn (fun _ => false) inMajRangeRawProg
      [.pair params (.pair (.list (bucket.map Val.word)) (.pair (.nat zLen) (.nat aMask)))]
      (.bool (inMajRange Q E m bucket zLen aMask)) (inMajRangeRawConstPack.1 * (B + 1) ^ 7) := by
  intro Q E params
  have hB1 : 2 * (B + 1) ≤ (B + 1) ^ 2 := by simpa only [pow_one] using two_mul_succ_pow_le h1B 1
  have hB5 : 2 * (B + 1) ^ 5 ≤ (B + 1) ^ 6 := two_mul_succ_pow_le h1B 5
  have hB6 : 2 * (B + 1) ^ 6 ≤ (B + 1) ^ 7 := two_mul_succ_pow_le h1B 6
  have hB_5 : 32 ≤ (B + 1) ^ 5 := two_pow_le_succ_pow h1B 5
  have hB_6 : 64 ≤ (B + 1) ^ 6 := two_pow_le_succ_pow h1B 6
  let inp : Val := .pair params (.pair (.list (bucket.map Val.word)) (.pair (.nat zLen) (.nat aMask)))
  rcases valSize_bvmParams_chain hcq hce hq hfq hfe hm hn with
    ⟨_, _, _, _, _, hvs_params'⟩
  have hvs_params : valSize params ≤ 8 * B + 15 := hvs_params'
  have hvs_B := valSize_nat_le_of_le (le_refl B)
  have hzLen_le : zLen ≤ B := le_trans (nat_le_two_pow zLen) h2z
  have hvs_zLen := valSize_nat_le_of_le hzLen_le
  have hvs_aMask : valSize (.nat aMask) ≤ B + 1 := valSize_log_le ha
  have hvs_bkt : valSize (.list (bucket.map Val.word)) ≤ (B + 1) ^ 2 :=
    valSize_wordList_le_sq hbl hbw
  have hvs_za : valSize (.pair (.nat zLen) (.nat aMask)) ≤ 2 * B + 3 := by rw [valSize_pair]; omega
  have hvs_bza : valSize (.pair (.list (bucket.map Val.word)) (.pair (.nat zLen) (.nat aMask))) ≤
      (B + 1) ^ 2 + 2 * B + 4 := by rw [valSize_pair]; omega
  have hvs_inp : valSize inp ≤ (B + 1) ^ 2 + 10 * B + 20 := by
    dsimp only [inp]; rw [valSize_pair]; omega
  have hB32 : valSize inp + 1 + 19 * B + 38 ≤ 32 * (B + 1) ^ 2 := by
    have h1 : 32 * (B + 1) ≤ 16 * (B + 1) ^ 2 := by
      rw [show 32 * (B + 1) = 16 * (2 * (B + 1)) from by omega]; exact Nat.mul_le_mul_left 16 hB1
    omega
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have hcntZ := runsIn_natPow2 (runsIn_fst (runsIn_snd (runsIn_snd hv0)))
  have hany := runsIn_foldAnyProg
    (fun zMask => (List.range bucket.length).all fun i =>
      maskBit aMask i == majBit Q E m (bucket.getD i []) zMask)
    hcntZ
    (cp := (progCodeSize majBitRawProg + 40 * majBitRawConstPack.1 + 4000) * (B + 1) ^ 6)
    (fun zMask hz accZ => by
      let envZ : List Val := [.nat zMask, .bool accZ, inp]
      have hzv2 : RunsIn (fun _ => false) (.var 2) envZ inp (valSize inp + 1) := runsIn_var_eq rfl
      have hbl_e := runsIn_listLen (runsIn_fst (runsIn_snd hzv2))
      rw [List.length_map] at hbl_e
      have hall := runsIn_foldAllProg
        (fun i => maskBit aMask i == majBit Q E m (bucket.getD i []) zMask)
        hbl_e
        (cp := (progCodeSize majBitRawProg + 40 * majBitRawConstPack.1 + 3800) * (B + 1) ^ 5)
        (fun i hi accI => by
          let envI : List Val := [.nat i, .bool accI, .nat zMask, .bool accZ, inp]
          have hiv0 : RunsIn (fun _ => false) (.var 0) envI (.nat i) (valSize (.nat i) + 1) :=
            runsIn_var_eq rfl
          have hiv2 : RunsIn (fun _ => false) (.var 2) envI (.nat zMask) (valSize (.nat zMask) + 1) :=
            runsIn_var_eq rfl
          have hiv4 : RunsIn (fun _ => false) (.var 4) envI inp (valSize inp + 1) := runsIn_var_eq rfl
          have hmb_e := runsIn_maskBitExpr (runsIn_snd (runsIn_snd (runsIn_snd hiv4))) hiv0
          have hget := runsIn_listGet hiv0 (runsIn_fst (runsIn_snd hiv4))
          have hget_eq : (bucket.map Val.word).getD i (.nat 0) = .word (bucket.getD i []) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          rw [hget_eq] at hget
          have hbi_w : (bucket.getD i []).length ≤ B := by
            have hbi_eq : bucket.getD i [] = bucket[i] := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
            rw [hbi_eq]; exact hbw bucket[i] (List.getElem_mem hi)
          have hzB : zMask ≤ B := le_trans (le_of_lt hz) h2z
          have hz_log : Nat.log 2 zMask ≤ B := le_trans (log2_le_self zMask) hzB
          have hB_i := runsIn_bvmParams_B hcq hce hq hfq hfe hm hn hiv4 (le_refl _) hB32
          have hvs_i := valSize_nat_le_of_le (le_trans (le_of_lt hi) hbl)
          have hvs_zm := valSize_nat_le_of_le hzB
          have hvs_bi : valSize (.word (bucket.getD i [])) ≤ B + 1 := valSize_word_le hbi_w
          have hvs_pbi := valSize_pair_le hvs_bi hvs_zm
          have hvs_arg := valSize_pair_le hvs_params hvs_pbi
          have hmaj := by
            have hca : (valSize inp + 1 + valSize params + 1) +
                ((valSize (.nat i) + 1 + (valSize inp + 1 +
                  valSize (.pair (.list (bucket.map Val.word)) (.pair (.nat zLen) (.nat aMask))) + 1 +
                  valSize (.list (bucket.map Val.word)) + 1) + valSize (.word (bucket.getD i [])) + 1) +
                  (valSize (.nat zMask) + 1) + valSize (.word (bucket.getD i [])) +
                  valSize (.nat zMask) + 2) +
                valSize params + valSize (.pair (.word (bucket.getD i [])) (.nat zMask)) + 2 ≤
                10 * (B + 1) ^ 2 + 80 * (B + 1) := by
              clear hv0 hcntZ hzv2 hbl_e hiv0 hiv2 hiv4 hmb_e hget hB_i
              omega
            have h32_5 := mul_succ_pow_mono (B := B) 32 (by decide : 2 ≤ 5)
            refine runsIn_polyCall_40 (A := 32) (D := 2800)
              (C_out := progCodeSize majBitRawProg + 40 * (majBitRawConstPack.1 * (B + 1) ^ 5) +
                2900 * (B + 1) ^ 5) hB_i
              (runsIn_mkPair (runsIn_fst hiv4) (runsIn_mkPair hget hiv2))
              (runsIn_majBitRawProg code_q q fq code_e fe m n B zMask (bucket.getD i [])
                h1B hcq hce hq hfq hfe hm hn hbi_w h2q hz_log)
              (le_refl _) (by decide) (by decide) (by omega) h32_5 hca (by decide) ?_
            have h10 := mul_succ_pow_mono (B := B) 10 (by decide : 2 ≤ 5)
            have h80 : 80 * (B + 1) ≤ 40 * (B + 1) ^ 2 := by
              rw [show 80 * (B + 1) = 40 * (2 * (B + 1)) from by omega]
              exact Nat.mul_le_mul_left 40 hB1
            have h40 := le_trans h80 (mul_succ_pow_mono (B := B) 40 (by decide : 2 ≤ 5))
            have h32 : 32 ≤ (B + 1) ^ 5 := hB_5
            omega
          have heq := runsIn_boolEq hmb_e hmaj
          refine runsIn_mono ?_ heq
          have hvs_2i : valSize (.nat (2 ^ i)) ≤ B + 1 := by
            rw [valSize_nat_pow2]; exact le_trans (Nat.succ_le_succ (le_trans (le_of_lt hi) hbl)) (by omega)
          have hvs_div : valSize (.nat (aMask / 2 ^ i)) ≤ B + 1 := by
            have : Nat.log 2 (aMask / 2 ^ i) ≤ Nat.log 2 aMask := Nat.log_mono_right (Nat.div_le_self _ _)
            simp [valSize]; omega
          have hvs_mod : valSize (.nat (aMask / 2 ^ i % 2)) ≤ 2 := by
            have : aMask / 2 ^ i % 2 ≤ 1 := by omega
            have := valSize_nat_le (aMask / 2 ^ i % 2); omega
          have hvs_1 : valSize (.nat 1) = 1 := by simp [valSize]
          have hvs_2 : valSize (.nat 2) ≤ 3 := by simp [valSize]; decide
          have hpc := le_mul_succ_pow (progCodeSize majBitRawProg) B 5
          have hd := nat_mul3_add (progCodeSize majBitRawProg) 40 majBitRawConstPack.1 3800 ((B + 1) ^ 5)
          have h2_5 := succ_pow_mono (B := B) (by decide : 2 ≤ 5)
          have h32 : 32 ≤ (B + 1) ^ 5 := hB_5
          rw [hd]
          clear hv0 hcntZ hzv2 hbl_e hiv0 hiv2 hiv4 hmb_e hget hB_i hmaj heq
          generalize progCodeSize majBitRawProg = pM, majBitRawConstPack.1 = cM at hpc ⊢
          omega)
      refine runsIn_mono ?_ hall
      clear hv0 hcntZ hzv2 hbl_e hall
      have hvs_bl := valSize_nat_le_of_le hbl
      have hmul : bucket.length * ((progCodeSize majBitRawProg + 40 * majBitRawConstPack.1 + 3800) *
          (B + 1) ^ 5 + 6) ≤
          (progCodeSize majBitRawProg + 40 * majBitRawConstPack.1 + 3900) * (B + 1) ^ 6 := by
        have h1 : (progCodeSize majBitRawProg + 40 * majBitRawConstPack.1 + 3800) * (B + 1) ^ 5 + 6 ≤
            (progCodeSize majBitRawProg + 40 * majBitRawConstPack.1 + 3900) * (B + 1) ^ 5 := by
          rw [Nat.add_mul _ 3800, Nat.add_mul _ 3900]
          generalize (progCodeSize majBitRawProg + 40 * majBitRawConstPack.1) * (B + 1) ^ 5 = X; omega
        have h2 := Nat.mul_le_mul (by omega : bucket.length ≤ B + 1) h1
        rw [Nat.mul_left_comm (B + 1) _ ((B + 1) ^ 5), Nat.mul_comm (B + 1) ((B + 1) ^ 5),
          ← Nat.pow_succ] at h2
        exact h2
      have hd1 := nat_mul3_add (progCodeSize majBitRawProg) 40 majBitRawConstPack.1 3900 ((B + 1) ^ 6)
      have hd2 := nat_mul3_add (progCodeSize majBitRawProg) 40 majBitRawConstPack.1 4000 ((B + 1) ^ 6)
      rw [hd1] at hmul; rw [hd2]
      have h2_6 := succ_pow_mono (B := B) (by decide : 2 ≤ 6)
      have h64 : 64 ≤ (B + 1) ^ 6 := hB_6
      generalize progCodeSize majBitRawProg = pM, majBitRawConstPack.1 = cM at hmul ⊢
      generalize bucket.length * ((pM + 40 * cM + 3800) * (B + 1) ^ 5 + 6) = M at hmul ⊢
      omega)
  refine runsIn_mono ?_ hany
  clear hv0 hcntZ hany
  have hvs_2z := valSize_nat_le_of_le h2z
  have hmul : 2 ^ zLen * ((progCodeSize majBitRawProg + 40 * majBitRawConstPack.1 + 4000) *
      (B + 1) ^ 6 + 6) ≤
      (progCodeSize majBitRawProg + 40 * majBitRawConstPack.1 + 4050) * (B + 1) ^ 7 := by
    have h1 : (progCodeSize majBitRawProg + 40 * majBitRawConstPack.1 + 4000) * (B + 1) ^ 6 + 6 ≤
        (progCodeSize majBitRawProg + 40 * majBitRawConstPack.1 + 4050) * (B + 1) ^ 6 := by
      rw [Nat.add_mul _ 4000, Nat.add_mul _ 4050]
      generalize (progCodeSize majBitRawProg + 40 * majBitRawConstPack.1) * (B + 1) ^ 6 = X; omega
    have h2 := Nat.mul_le_mul (by omega : 2 ^ zLen ≤ B + 1) h1
    rw [Nat.mul_left_comm (B + 1) _ ((B + 1) ^ 6), Nat.mul_comm (B + 1) ((B + 1) ^ 6),
      ← Nat.pow_succ] at h2
    exact h2
  have hd1 := nat_mul3_add (progCodeSize majBitRawProg) 40 majBitRawConstPack.1 4050 ((B + 1) ^ 7)
  have hd2 : inMajRangeRawConstPack.1 * (B + 1) ^ 7 =
      progCodeSize majBitRawProg * (B + 1) ^ 7 + 40 * (majBitRawConstPack.1 * (B + 1) ^ 7) +
      4096 * (B + 1) ^ 7 := by
    rw [inMajRangeRawConstPack.2]
    exact nat_mul3_add (progCodeSize majBitRawProg) 40 majBitRawConstPack.1 4096 ((B + 1) ^ 7)
  rw [hd1] at hmul; rw [hd2]
  have h2_7 := succ_pow_mono (B := B) (by decide : 2 ≤ 7)
  have h64 : 64 ≤ (B + 1) ^ 7 := le_trans hB_6 (succ_pow_mono (by decide : 6 ≤ 7))
  generalize progCodeSize majBitRawProg = pM, majBitRawConstPack.1 = cM at hmul ⊢
  generalize 2 ^ zLen * ((pM + 40 * cM + 4000) * (B + 1) ^ 6 + 6) = M at hmul ⊢
  omega

/-- Closed 1-argument `WordProg` computing `findTargetMask Q E m bucket zLen` from
`[.pair stageParams (.pair (.list (bucket.map Val.word)) (.nat zLen))]`. -/
def findTargetMaskRawProg : WordProg :=
  let bP (v : WordProg) := .unop .snd (.unop .snd (.unop .snd (.unop .snd (.unop .fst v))))
  let bktP (v : WordProg) := .unop .fst (.unop .snd v)
  let zLenP (v : WordProg) := .unop .snd (.unop .snd v)
  .letIn (.unop .natPow2 (.unop .listLen (bktP (.var 0))))
    -- env1: [lim, inp]
    (.letIn (foldFindProg (.var 0)
        -- envA: [aMask, acc, lim, lim, inp]
        (.unop .boolNot
          (callPureProg inMajRangeRawProg (polyFuelProg inMajRangeRawConstPack.1 7 (bP (.var 4)))
            (.binop .mkPair (.unop .fst (.var 4))
              (.binop .mkPair (bktP (.var 4)) (.binop .mkPair (zLenP (.var 4)) (.var 0)))))))
      -- env2: [idx, lim, inp]
      (.ite (.binop .natLt (.var 0) (.var 1)) (.var 0) (.constNat 0)))

/-- Degree-8 fuel constant for `findTargetMaskRawProg`. -/
def findTargetMaskRawConstPack :
    { n : ℕ // n = progCodeSize inMajRangeRawProg + 40 * inMajRangeRawConstPack.1 + 8192 } :=
  ⟨progCodeSize inMajRangeRawProg + 40 * inMajRangeRawConstPack.1 + 8192, rfl⟩

/-- `findTargetMaskRawProg` is oracle-free. -/
theorem findTargetMaskRawProg_isOracleFree : findTargetMaskRawProg.IsOracleFree := by
  unfold findTargetMaskRawProg foldFindProg
  dsimp only [WordProg.IsOracleFree]
  refine ⟨trivial, ⟨trivial, trivial, trivial, ⟨⟨trivial, trivial⟩, ⟨?_, trivial, trivial⟩, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, trivial, trivial⟩⟩
  exact callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial)
    ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩

/-- Degree-8 fuel bound for `findTargetMaskRawProg`. -/
theorem runsIn_findTargetMaskRawProg (code_q q fq code_e fe m n B zLen : ℕ) (bucket : List Word)
    (h1B : 1 ≤ B) (hcq : Nat.log 2 code_q ≤ B) (hce : Nat.log 2 code_e ≤ B)
    (hq : q ≤ B) (hfq : fq ≤ B) (hfe : fe ≤ B) (hm : m ≤ B) (hn : n ≤ B)
    (h2q : 2 ^ q ≤ B) (h2z : 2 ^ zLen ≤ B) (h2b : 2 ^ bucket.length ≤ B)
    (hbw : ∀ w ∈ bucket, w.length ≤ B) :
    let Q : Word → List Word := fun w =>
      match evalProgAux (fun _ => false) fq [.word w] (decodeWordProg code_q) with
      | some ⟨(.list vs, _), _⟩ => (vs.take q).map Val.toWord
      | _ => []
    let E : Word → List Bool → Bool := fun w bs =>
      match evalProgAux (fun _ => false) fe [.pair (.word w) (.word bs)] (decodeWordProg code_e) with
      | some ⟨(out, _), _⟩ => out.toBool
      | none => false
    let params : Val :=
      .pair (.pair (.nat code_q) (.pair (.nat q) (.nat fq)))
        (.pair (.pair (.nat code_e) (.nat fe)) (.pair (.nat m) (.pair (.nat n) (.nat B))))
    RunsIn (fun _ => false) findTargetMaskRawProg
      [.pair params (.pair (.list (bucket.map Val.word)) (.nat zLen))]
      (.nat (findTargetMask Q E m bucket zLen)) (findTargetMaskRawConstPack.1 * (B + 1) ^ 8) := by
  intro Q E params
  have hbl : bucket.length ≤ B := le_trans (nat_le_two_pow _) h2b
  have hzLen_le : zLen ≤ B := le_trans (nat_le_two_pow _) h2z
  have hB1 : 2 * (B + 1) ≤ (B + 1) ^ 2 := by simpa only [pow_one] using two_mul_succ_pow_le h1B 1
  have hB_6 : 64 ≤ (B + 1) ^ 6 := two_pow_le_succ_pow h1B 6
  have hB_7 : 128 ≤ (B + 1) ^ 7 := two_pow_le_succ_pow h1B 7
  let inp : Val := .pair params (.pair (.list (bucket.map Val.word)) (.nat zLen))
  rcases valSize_bvmParams_chain hcq hce hq hfq hfe hm hn with
    ⟨_, _, _, _, _, hvs_params'⟩
  have hvs_params : valSize params ≤ 8 * B + 15 := hvs_params'
  have hvs_B := valSize_nat_le_of_le (le_refl B)
  have hvs_zLen := valSize_nat_le_of_le hzLen_le
  have hvs_bkt : valSize (.list (bucket.map Val.word)) ≤ (B + 1) ^ 2 :=
    valSize_wordList_le_sq hbl hbw
  have hvs_bz : valSize (.pair (.list (bucket.map Val.word)) (.nat zLen)) ≤ (B + 1) ^ 2 + B + 2 := by
    rw [valSize_pair]; omega
  have hvs_inp : valSize inp ≤ (B + 1) ^ 2 + 9 * B + 18 := by
    dsimp only [inp]; rw [valSize_pair]; omega
  have hB32 : valSize inp + 1 + 19 * B + 38 ≤ 32 * (B + 1) ^ 2 := by
    have h1 : 32 * (B + 1) ≤ 16 * (B + 1) ^ 2 := by
      rw [show 32 * (B + 1) = 16 * (2 * (B + 1)) from by omega]; exact Nat.mul_le_mul_left 16 hB1
    omega
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have hlim := runsIn_natPow2 (runsIn_listLen (runsIn_fst (runsIn_snd hv0)))
  rw [List.length_map] at hlim
  let env1 := [Val.nat (2 ^ bucket.length), inp]
  have h1v0 : RunsIn (fun _ => false) (.var 0) env1 (.nat (2 ^ bucket.length))
      (valSize (.nat (2 ^ bucket.length)) + 1) := runsIn_var_eq rfl
  let fpred : ℕ → Bool := fun aMask => !inMajRange Q E m bucket zLen aMask
  have hfind := runsIn_foldFindProg fpred h1v0
    (cp := (progCodeSize inMajRangeRawProg + 40 * inMajRangeRawConstPack.1 + 8000) * (B + 1) ^ 7)
    (fun aMask ha => by
      let envA : List Val := .nat aMask :: .nat (2 ^ bucket.length) :: .nat (2 ^ bucket.length) :: env1
      have hav0 : RunsIn (fun _ => false) (.var 0) envA (.nat aMask) (valSize (.nat aMask) + 1) :=
        runsIn_var_eq rfl
      have hav4 : RunsIn (fun _ => false) (.var 4) envA inp (valSize inp + 1) := runsIn_var_eq rfl
      have haB : aMask ≤ B := le_trans (le_of_lt ha) h2b
      have ha_log : Nat.log 2 aMask ≤ B := le_trans (log2_le_self aMask) haB
      have hB_a := runsIn_bvmParams_B hcq hce hq hfq hfe hm hn hav4 (le_refl _) hB32
      have hvs_a := valSize_nat_le_of_le haB
      have hvs_za := valSize_pair_le hvs_zLen hvs_a
      have hvs_bza := valSize_pair_le hvs_bkt hvs_za
      have hvs_arg := valSize_pair_le hvs_params hvs_bza
      have hinm := by
        have hca : valSize inp + 1 + valSize params + 1 +
            ((valSize inp + 1 + valSize (.pair (.list (bucket.map Val.word)) (.nat zLen)) + 1 +
                valSize (.list (bucket.map Val.word)) + 1) +
              ((valSize inp + 1 + valSize (.pair (.list (bucket.map Val.word)) (.nat zLen)) + 1 +
                  valSize (.nat zLen) + 1) +
                (valSize (.nat aMask) + 1) + valSize (.nat zLen) + valSize (.nat aMask) + 2) +
              valSize (.list (bucket.map Val.word)) + valSize (.pair (.nat zLen) (.nat aMask)) + 2) +
            valSize params + valSize (.pair (.list (bucket.map Val.word)) (.pair (.nat zLen) (.nat aMask))) + 2 ≤
            12 * (B + 1) ^ 2 + 88 * (B + 1) := by
          clear hv0 hlim h1v0 hav0 hav4 hB_a
          omega
        have h32_7 := mul_succ_pow_mono (B := B) 32 (by decide : 2 ≤ 7)
        refine runsIn_polyCall_40 (A := 32) (D := 5300)
          (C_out := progCodeSize inMajRangeRawProg + 40 * (inMajRangeRawConstPack.1 * (B + 1) ^ 7) +
            5400 * (B + 1) ^ 7) hB_a
          (runsIn_mkPair (runsIn_fst hav4)
            (runsIn_mkPair (runsIn_fst (runsIn_snd hav4))
              (runsIn_mkPair (runsIn_snd (runsIn_snd hav4)) hav0)))
          (runsIn_inMajRangeRawProg code_q q fq code_e fe m n B zLen aMask bucket
            h1B hcq hce hq hfq hfe hm hn h2q h2z hbl hbw ha_log)
          (le_refl _) (by decide) (by decide) (by omega) h32_7 hca (by decide) ?_
        have h12 := mul_succ_pow_mono (B := B) 12 (by decide : 2 ≤ 7)
        have h88 : 88 * (B + 1) ≤ 44 * (B + 1) ^ 2 := by
          rw [show 88 * (B + 1) = 44 * (2 * (B + 1)) from by omega]
          exact Nat.mul_le_mul_left 44 hB1
        have h44 := le_trans h88 (mul_succ_pow_mono (B := B) 44 (by decide : 2 ≤ 7))
        have h64 : 64 ≤ (B + 1) ^ 7 := le_trans hB_6 (succ_pow_mono (by decide : 6 ≤ 7))
        omega
      refine runsIn_mono ?_ (runsIn_boolNot hinm)
      have hpc := le_mul_succ_pow (progCodeSize inMajRangeRawProg) B 7
      have hd := nat_mul3_add (progCodeSize inMajRangeRawProg) 40 inMajRangeRawConstPack.1 8000 ((B + 1) ^ 7)
      have h64 : 64 ≤ (B + 1) ^ 7 := le_trans hB_6 (succ_pow_mono (by decide : 6 ≤ 7))
      rw [hd]
      clear hv0 hlim h1v0 hav0 hav4 hB_a hinm
      generalize progCodeSize inMajRangeRawProg = pI, inMajRangeRawConstPack.1 = cI at hpc ⊢
      omega)
  let idx := ((List.range (2 ^ bucket.length)).find? fpred).getD (2 ^ bucket.length)
  have hidx_le : idx ≤ 2 ^ bucket.length := by
    dsimp only [idx]
    cases hf : (List.range (2 ^ bucket.length)).find? fpred with
    | none => simp
    | some k => exact le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some hf))
  let env2 := [Val.nat idx, Val.nat (2 ^ bucket.length), inp]
  have h2v0 : RunsIn (fun _ => false) (.var 0) env2 (.nat idx) (valSize (.nat idx) + 1) := runsIn_var_eq rfl
  have h2v1 : RunsIn (fun _ => false) (.var 1) env2 (.nat (2 ^ bucket.length))
      (valSize (.nat (2 ^ bucket.length)) + 1) := runsIn_var_eq rfl
  have hite := runsIn_ite (runsIn_natLt h2v0 h2v1) (fun _ => h2v0) (fun _ => runsIn_constNat _ env2 0)
  have hval_eq : (if decide (idx < 2 ^ bucket.length) then Val.nat idx else Val.nat 0) =
      .nat (findTargetMask Q E m bucket zLen) := by
    rcases Option.eq_none_or_eq_some ((List.range (2 ^ bucket.length)).find? fpred) with hnone | ⟨k, hsome⟩
    · have hidx : idx = 2 ^ bucket.length := by dsimp only [idx]; rw [hnone]; rfl
      have hftm : findTargetMask Q E m bucket zLen = 0 := by unfold findTargetMask; rw [hnone]; rfl
      rw [hidx, hftm]; simp
    · have hk : k < 2 ^ bucket.length := List.mem_range.mp (List.mem_of_find?_eq_some hsome)
      have hidx : idx = k := by dsimp only [idx]; rw [hsome]; rfl
      have hftm : findTargetMask Q E m bucket zLen = k := by unfold findTargetMask; rw [hsome]; rfl
      rw [hidx, hftm]; simp [hk]
  rw [hval_eq] at hite
  refine runsIn_mono ?_ (runsIn_letIn hlim (runsIn_letIn hfind hite))
  clear hv0 hlim h1v0 hfind h2v0 h2v1 hite hval_eq
  have hvs_bl := valSize_nat_le_of_le hbl
  have hvs_2b := valSize_nat_le_of_le h2b
  have hvs_idx := valSize_nat_le_of_le (le_trans hidx_le h2b)
  have hvs_0 : valSize (.nat 0) = 1 := by simp [valSize]
  have hmul : 2 ^ bucket.length * ((progCodeSize inMajRangeRawProg + 40 * inMajRangeRawConstPack.1 + 8000) *
      (B + 1) ^ 7 + 4 * 2 ^ bucket.length + 14) ≤
      (progCodeSize inMajRangeRawProg + 40 * inMajRangeRawConstPack.1 + 8100) * (B + 1) ^ 8 := by
    have hB1_7 := succ_pow_mono (B := B) (by decide : 1 ≤ 7)
    rw [pow_one] at hB1_7
    have h1 : (progCodeSize inMajRangeRawProg + 40 * inMajRangeRawConstPack.1 + 8000) * (B + 1) ^ 7 +
        4 * 2 ^ bucket.length + 14 ≤
        (progCodeSize inMajRangeRawProg + 40 * inMajRangeRawConstPack.1 + 8100) * (B + 1) ^ 7 := by
      rw [Nat.add_mul _ 8000, Nat.add_mul _ 8100]
      generalize (progCodeSize inMajRangeRawProg + 40 * inMajRangeRawConstPack.1) * (B + 1) ^ 7 = X; omega
    have h2 := Nat.mul_le_mul (by omega : 2 ^ bucket.length ≤ B + 1) h1
    rw [Nat.mul_left_comm (B + 1) _ ((B + 1) ^ 7), Nat.mul_comm (B + 1) ((B + 1) ^ 7),
      ← Nat.pow_succ] at h2
    exact h2
  have hd1 := nat_mul3_add (progCodeSize inMajRangeRawProg) 40 inMajRangeRawConstPack.1 8100 ((B + 1) ^ 8)
  have hd2 : findTargetMaskRawConstPack.1 * (B + 1) ^ 8 =
      progCodeSize inMajRangeRawProg * (B + 1) ^ 8 + 40 * (inMajRangeRawConstPack.1 * (B + 1) ^ 8) +
      8192 * (B + 1) ^ 8 := by
    rw [findTargetMaskRawConstPack.2]
    exact nat_mul3_add (progCodeSize inMajRangeRawProg) 40 inMajRangeRawConstPack.1 8192 ((B + 1) ^ 8)
  rw [hd1] at hmul; rw [hd2]
  have hB1_8 := succ_pow_mono (B := B) (by decide : 1 ≤ 8); rw [pow_one] at hB1_8
  have h2_8 := succ_pow_mono (B := B) (by decide : 2 ≤ 8)
  have h128 : 128 ≤ (B + 1) ^ 8 := le_trans hB_7 (succ_pow_mono (by decide : 7 ≤ 8))
  generalize progCodeSize inMajRangeRawProg = pI, inMajRangeRawConstPack.1 = cI at hmul ⊢
  generalize 2 ^ bucket.length * ((pI + 40 * cI + 8000) * (B + 1) ^ 7 + 4 * 2 ^ bucket.length + 14) = M at hmul ⊢
  omega

/-! ## Section 2: Uniform Sparse Stage Tower `stageLen` & Capped Tower Compiler -/

/-- Uniform exponential stage-length tower `stageLen α j` depending only on `α.den`, ensuring
strictly disjoint oracle query windows `[2^(m(n_j)+1)-1, 2^(2^n_j+1))` across all active stages
simultaneously for every reduction code `e`. -/
def stageLen (α : ℚ) : ℕ → ℕ
  | 0 => 4
  | j + 1 => 2 ^ ((3 * α.den + 3) * stageLen α j)

/-- Elementary growth and injectivity properties of `stageLen α`. -/
theorem stageLen_props (α : ℚ) (j : ℕ) :
    4 ≤ stageLen α j ∧ stageLen α j < stageLen α (j + 1) ∧ j + 4 ≤ stageLen α j := by
  induction j with
  | zero =>
    refine ⟨by simp [stageLen], ?_, by simp [stageLen]⟩
    have hd : 1 ≤ α.den := α.den_pos
    have h1 : 24 ≤ (3 * α.den + 3) * 4 := by omega
    have h2 : 4 < 2 ^ 24 := by decide
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) h1)
  | succ j ih =>
    have hge4 : 4 ≤ stageLen α (j + 1) := by omega
    have hstep : stageLen α (j + 1) < stageLen α (j + 2) := by
      have hd : 1 ≤ α.den := α.den_pos
      have hmul : stageLen α (j + 1) + 1 ≤ (3 * α.den + 3) * stageLen α (j + 1) := by
        have h1 : 2 * stageLen α (j + 1) ≤ (3 * α.den + 3) * stageLen α (j + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hlt : stageLen α (j + 1) < 2 ^ (stageLen α (j + 1) + 1) := by
        have := nat_le_two_pow (stageLen α (j + 1))
        rw [pow_succ]; have : 1 ≤ 2 ^ stageLen α (j + 1) := Nat.one_le_two_pow; omega
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hmul)
    exact ⟨hge4, hstep, by omega⟩

/-- Strict monotonicity of `stageLen α`. -/
theorem stageLen_strictMono (α : ℚ) : StrictMono (stageLen α) :=
  strictMono_nat_of_lt_succ fun j => (stageLen_props α j).2.1

/-- Disjointness of oracle query windows along `stageLen α`: whenever `bvm99Guard α e (stageLen α j₁)`
holds and `j₁ < j₂`, the upper query endpoint `2 ^ (2 ^ n₁ + 1)` at `j₁` lies below the lower
long-query endpoint `2 ^ (shortLen α C n₂ + 1) - 1` at `j₂`. -/
theorem stageLen_hi_le_lo {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) {e j₁ j₂ : ℕ}
    (hg₁ : bvm99Guard α e (stageLen α j₁) = true) (hjl : j₁ < j₂) :
    let C := (decodeRed7 e).2.2.1
    2 ^ (2 ^ stageLen α j₁ + 1) ≤ 2 ^ (shortLen α C (stageLen α j₂) + 1) - 1 ∧
    j₂ ≤ shortLen α C (stageLen α j₂) := by
  intro C
  set d := α.den
  set n₁ := stageLen α j₁
  set n₂ := stageLen α j₂
  have hd_pos : 1 ≤ d := α.den_pos
  have hn₁_ge : 4 ≤ n₁ := (stageLen_props α j₁).1
  have hC_le : C ≤ 2 ^ n₁ := by
    have hb := bvm99Guard_B_bounds hα0 hα1 hg₁
    rcases hdec : decodeRed7 e with ⟨_, _, C', _, _, _, _⟩
    rw [hdec] at hb
    have hCeq : C = C' := by dsimp only [C]; rw [hdec]
    rw [hCeq]; exact hb.2.2.2.2.1
  have hn₂_ge : 2 ^ ((3 * d + 3) * n₁) ≤ n₂ := by
    have hle : j₁ + 1 ≤ j₂ := hjl
    have hmono := (stageLen_strictMono α).monotone hle
    exact hmono
  have hbound : 16 ^ d * (C + 1) * (2 ^ n₁ + 2) ^ d < n₂ := by
    have h16 : 16 ^ d ≤ 2 ^ (d * n₁) := by
      rw [show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left d (by omega))
    have hC1 : C + 1 ≤ 2 ^ (2 * n₁) := by
      have h1 : 2 ^ n₁ + 1 ≤ 2 ^ (n₁ + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := n₁); omega
      exact le_trans (by omega : C + 1 ≤ 2 ^ n₁ + 1)
        (le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2n : (2 ^ n₁ + 2) ^ d ≤ 2 ^ (2 * d * n₁) := by
      have h1 : 2 ^ n₁ + 2 ≤ 2 ^ (2 * n₁) := by
        have h2 : 2 ≤ 2 ^ n₁ := le_trans (by decide : 2 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) hn₁_ge)
        have h3 : 2 ^ n₁ + 2 ^ n₁ = 2 ^ (n₁ + 1) := by rw [pow_succ]; omega
        exact le_trans (by omega : 2 ^ n₁ + 2 ≤ 2 ^ (n₁ + 1))
          (Nat.pow_le_pow_right (by omega) (by omega))
      refine le_trans (Nat.pow_le_pow_left h1 d) ?_
      rw [← pow_mul, Nat.mul_right_comm 2 n₁ d]
    have hprod : 16 ^ d * (C + 1) * (2 ^ n₁ + 2) ^ d ≤ 2 ^ ((3 * d + 2) * n₁) := by
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul h16 hC1) h2n
      rw [← pow_add, ← pow_add, show d * n₁ + 2 * n₁ + 2 * d * n₁ = (3 * d + 2) * n₁ by
        rw [Nat.add_mul, Nat.mul_assoc 3 d n₁, Nat.mul_assoc 2 d n₁]; omega] at hmul
      exact hmul
    have hlt : 2 ^ ((3 * d + 2) * n₁) < 2 ^ ((3 * d + 3) * n₁) :=
      Nat.pow_lt_pow_right (by omega) (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    exact lt_of_le_of_lt hprod (lt_of_lt_of_le hlt hn₂_ge)
  have hm_ge : 2 ^ n₁ + 2 ≤ shortLen α C n₂ := by
    by_contra hlt
    push Not at hlt
    have hinv := shortLen_poly_inv_bound hα0 hα1 C n₂
    have hpow : (shortLen α C n₂ + 1) ^ d ≤ (2 ^ n₁ + 2) ^ d := Nat.pow_le_pow_left (by omega) d
    have hle : n₂ ≤ 16 ^ d * (C + 1) * (2 ^ n₁ + 2) ^ d :=
      le_trans hinv (Nat.mul_le_mul_left _ hpow)
    omega
  have h1 : 2 ^ (2 ^ n₁ + 1) ≤ 2 ^ (shortLen α C n₂ + 1) - 1 := by
    have hp : 2 ^ (2 ^ n₁ + 2) ≤ 2 ^ (shortLen α C n₂ + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ (2 ^ n₁ + 2) = 2 * 2 ^ (2 ^ n₁ + 1) := by rw [pow_succ']
    have hpos : 1 ≤ 2 ^ (2 ^ n₁ + 1) := Nat.one_le_two_pow
    omega
  have hj2_le : j₂ ≤ shortLen α C n₂ := by
    by_contra hlt
    push Not at hlt
    have hinv := shortLen_poly_inv_bound hα0 hα1 C n₂
    have hj2_n2 : j₂ + 4 ≤ n₂ := (stageLen_props α j₂).2.2
    have hm_le_j : shortLen α C n₂ + 1 ≤ j₂ := by omega
    have hC_lt : C + 1 ≤ 2 ^ n₁ + 1 := by omega
    rcases j₂ with _ | j₂'
    · omega
    · have hj2'_ge : j₁ ≤ j₂' := Nat.lt_succ_iff.mp hjl
      have hn'_ge : n₁ ≤ stageLen α j₂' := (stageLen_strictMono α).monotone hj2'_ge
      have hC_le' : C ≤ 2 ^ stageLen α j₂' := le_trans hC_le (Nat.pow_le_pow_right (by omega) hn'_ge)
      have hj2'_4 : 4 ≤ stageLen α j₂' := (stageLen_props α j₂').1
      have hj_le_n' : j₂' + 1 ≤ 2 ^ stageLen α j₂' := by
        have h1' := (stageLen_props α j₂').2.2
        have h2' := nat_le_two_pow (stageLen α j₂')
        omega
      have h16' : 16 ^ d ≤ 2 ^ (d * stageLen α j₂') := by
        rw [show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left d (by omega))
      have hC1' : C + 1 ≤ 2 ^ (2 * stageLen α j₂') := by
        have h1' : 2 ^ stageLen α j₂' + 1 ≤ 2 ^ (stageLen α j₂' + 1) := by
          rw [pow_succ]; have := Nat.one_le_two_pow (n := stageLen α j₂'); omega
        exact le_trans (by omega) (le_trans h1' (Nat.pow_le_pow_right (by omega) (by omega)))
      have hj_pow : (j₂' + 1) ^ d ≤ 2 ^ (d * stageLen α j₂') := by
        refine le_trans (Nat.pow_le_pow_left hj_le_n' d) ?_
        rw [← pow_mul, Nat.mul_comm (stageLen α j₂') d]
      have hprod' : 16 ^ d * (C + 1) * (j₂' + 1) ^ d ≤ 2 ^ ((2 * d + 2) * stageLen α j₂') := by
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul h16' hC1') hj_pow
        rw [← pow_add, ← pow_add, show d * stageLen α j₂' + 2 * stageLen α j₂' + d * stageLen α j₂' =
          (2 * d + 2) * stageLen α j₂' by
          rw [Nat.add_mul, Nat.mul_assoc 2 d (stageLen α j₂')]; omega] at hmul
        exact hmul
      have hlt' : 2 ^ ((2 * d + 2) * stageLen α j₂') < stageLen α (j₂' + 1) := by
        show 2 ^ ((2 * d + 2) * stageLen α j₂') < 2 ^ ((3 * d + 3) * stageLen α j₂')
        exact Nat.pow_lt_pow_right (by omega) (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
      have hpow_m : (shortLen α C (stageLen α (j₂' + 1)) + 1) ^ d ≤ (j₂' + 1) ^ d :=
        Nat.pow_le_pow_left hm_le_j d
      have hle' : stageLen α (j₂' + 1) ≤ 16 ^ d * (C + 1) * (j₂' + 1) ^ d :=
        le_trans hinv (Nat.mul_le_mul_left _ hpow_m)
      omega
  exact ⟨h1, hj2_le⟩

/-- Capped tower evaluator computing `min (stageLen α j) (cap + 1)` without bit-length blowup. -/
def cappedStageLen (d j cap : ℕ) : ℕ :=
  (List.range j).foldl
    (fun acc _ => if cap < acc then cap + 1 else cappedPow 2 ((3 * d + 3) * acc) cap)
    (if cap < 4 then cap + 1 else 4)

/-- Exact characterization `cappedStageLen α.den j cap = min (stageLen α j) (cap + 1)`. -/
theorem cappedStageLen_spec (α : ℚ) (j cap : ℕ) :
    cappedStageLen α.den j cap = min (stageLen α j) (cap + 1) := by
  induction j with
  | zero =>
    unfold cappedStageLen stageLen
    simp only [List.range_zero, List.foldl_nil]
    split_ifs <;> omega
  | succ j ih =>
    unfold cappedStageLen at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      show stageLen α (j + 1) = 2 ^ ((3 * α.den + 3) * stageLen α j) from rfl]
    by_cases hle : stageLen α j ≤ cap
    · rw [min_eq_left (by omega : stageLen α j ≤ cap + 1)]
      have hnot : ¬ (cap < stageLen α j) := by omega
      simp only [hnot, ↓reduceIte]
      have hcp := cappedPow_spec 2 ((3 * α.den + 3) * stageLen α j) cap
      by_cases hp : 2 ^ ((3 * α.den + 3) * stageLen α j) ≤ cap
      · rw [hcp.2.2 hp]; omega
      · have hgt : cap < cappedPow 2 ((3 * α.den + 3) * stageLen α j) cap := by
          by_contra h1; exact hp (hcp.2.1.mp (by omega))
        omega
    · rw [min_eq_right (by omega : cap + 1 ≤ stageLen α j)]
      have hgt : cap < cap + 1 := by omega
      simp only [hgt, ↓reduceIte]
      have hlt : stageLen α j < 2 ^ ((3 * α.den + 3) * stageLen α j) := (stageLen_props α j).2.1
      omega

/-- Closed 1-argument `WordProg` computing `cappedStageLen d j cap` from `[.pair (.nat j) (.nat cap)]`. -/
def cappedStageLenProg (d : ℕ) : WordProg :=
  .letIn (.unop .snd (.var 0))
    -- env1: [cap, inp]
    (.foldNat (.unop .fst (.var 1))
      (.ite (.binop .natLt (.var 0) (.constNat 4)) (.unop .natSucc (.var 0)) (.constNat 4))
      -- envI: [i, acc, cap, inp]
      (.ite (.binop .natLt (.var 2) (.var 1))
        (.unop .natSucc (.var 2))
        (callPureProg cappedPowProg
          (polyFuelProg 2048 2 (.binop .natAdd (.binop .natMul (.constNat (3 * d + 3)) (.var 1)) (.var 2)))
          (.binop .mkPair
            (.binop .mkPair (.constNat 2) (.binop .natMul (.constNat (3 * d + 3)) (.var 1)))
            (.var 2)))))

/-- `cappedStageLenProg d` is oracle-free. -/
theorem cappedStageLenProg_isOracleFree (d : ℕ) : (cappedStageLenProg d).IsOracleFree := by
  simp only [cappedStageLenProg, callPureProg, polyFuelProg, powProg, WordProg.IsOracleFree, and_self]

/-- Polynomial fuel bound for `cappedStageLenProg d` in `(j + 1)` and `(cap + 1)`. -/
theorem runsIn_cappedStageLenProg (d j cap : ℕ) :
    RunsIn (fun _ => false) (cappedStageLenProg d) [.pair (.nat j) (.nat cap)]
      (.nat (cappedStageLen d j cap))
      ((progCodeSize cappedPowProg + 32768 * (3 * d + 4) ^ 2) * (j + 1) * (cap + 1) ^ 2 +
        4 * valSize (.nat j) + 256) := by
  let inp : Val := .pair (.nat j) (.nat cap)
  have hvs_cap := valSize_nat_le cap
  have hvs_inp : valSize inp = valSize (.nat j) + valSize (.nat cap) + 1 := valSize_pair _ _
  have hC1 : 1 ≤ cap + 1 := by omega
  have hC2 : cap + 1 ≤ (cap + 1) ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hC1 (by omega : 1 ≤ 2)
  have hd_pos : 4 ≤ 3 * d + 4 := by omega
  let step : ℕ → ℕ := fun k => cappedStageLen d k cap
  have hstep_le : ∀ k, step k ≤ cap + 1 := fun k => by
    induction k with
    | zero => unfold step cappedStageLen; simp; split_ifs <;> omega
    | succ k ih =>
      unfold step cappedStageLen at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases h : cap < (List.range k).foldl
        (fun acc _ => if cap < acc then cap + 1 else cappedPow 2 ((3 * d + 3) * acc) cap)
        (if cap < 4 then cap + 1 else 4)
      · simp only [h, ↓reduceIte]; omega
      · simp only [h, ↓reduceIte]; exact (cappedPow_spec _ _ _).1
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have hcap_e := runsIn_snd hv0
  let env1 : List Val := [.nat cap, inp]
  have h1v0 : RunsIn (fun _ => false) (.var 0) env1 (.nat cap) (valSize (.nat cap) + 1) := runsIn_var_eq rfl
  have h1v1 : RunsIn (fun _ => false) (.var 1) env1 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hinit := runsIn_ite (runsIn_natLt h1v0 (runsIn_constNat _ env1 4))
    (fun _ => runsIn_natSucc h1v0) (fun _ => runsIn_constNat _ env1 4)
  have hinit_eq : (if decide (cap < 4) then Val.nat (cap + 1) else Val.nat 4) = .nat (step 0) := by
    unfold step cappedStageLen; simp only [List.range_zero, List.foldl_nil]
    by_cases h : cap < 4 <;> simp [h]
  rw [hinit_eq] at hinit
  have hfold := runsIn_foldNat_inv (fun k => .nat (step k)) (runsIn_fst h1v1) hinit
    (stepCost := (progCodeSize cappedPowProg + 32000 * (3 * d + 4) ^ 2) * (cap + 1) ^ 2)
    (fun i _ => by
      let envI : List Val := [.nat i, .nat (step i), .nat cap, inp]
      have hiv1 : RunsIn (fun _ => false) (.var 1) envI (.nat (step i)) (valSize (.nat (step i)) + 1) :=
        runsIn_var_eq rfl
      have hiv2 : RunsIn (fun _ => false) (.var 2) envI (.nat cap) (valSize (.nat cap) + 1) :=
        runsIn_var_eq rfl
      have hite := runsIn_ite (runsIn_natLt hiv2 hiv1)
        (fun _ => runsIn_natSucc hiv2)
        (fun hnot => by
          have hle : step i ≤ cap := by have := of_decide_eq_false hnot; omega
          have hmul_e := runsIn_natMul (runsIn_constNat _ envI (3 * d + 3)) hiv1
          have hM_e := runsIn_natAdd hmul_e hiv2
          set M := (3 * d + 3) * step i + cap
          have hcp_inner : RunsIn (fun _ => false) cappedPowProg
              [.pair (.pair (.nat 2) (.nat ((3 * d + 3) * step i))) (.nat cap)]
              (.nat (cappedPow 2 ((3 * d + 3) * step i) cap)) (2048 * (M + 1) ^ 2) := by
            refine runsIn_mono ?_ (runsIn_cappedPowProg 2 ((3 * d + 3) * step i) cap)
            have hl2 : Nat.log 2 2 = 1 := by decide
            have hle1 : Nat.log 2 ((3 * d + 3) * step i) ≤ M :=
              le_trans (log2_le_self _) (by dsimp only [M]; omega)
            have hle2 : Nat.log 2 cap ≤ M := le_trans (log2_le_self _) (by dsimp only [M]; omega)
            have h1 : (3 * d + 3) * step i + 1 ≤ M + 1 := by dsimp only [M]; omega
            have h2 : Nat.log 2 2 + Nat.log 2 ((3 * d + 3) * step i) + Nat.log 2 cap + 16 ≤
                32 * (M + 1) := by omega
            have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 64 h1) h2
            exact le_trans hm (by
              rw [Nat.mul_assoc 64 (M + 1), Nat.mul_left_comm (M + 1) 32,
                ← Nat.mul_assoc 64 32, ← Nat.pow_two])
          have hcall := runsIn_callPureProg_le (runsIn_polyFuelProg hM_e 2048 2)
            (runsIn_mkPair (runsIn_mkPair (runsIn_constNat _ envI 2) hmul_e) hiv2)
            hcp_inner
          refine runsIn_mono_r (c' := progCodeSize cappedPowProg + 31000 * ((3 * d + 4) ^ 2 * (cap + 1) ^ 2))
            hcall ?_
          have hM_le : M + 1 ≤ (3 * d + 4) * (cap + 1) := by
            have hsi := hstep_le i
            have h1 : (3 * d + 3) * step i ≤ (3 * d + 3) * (cap + 1) := Nat.mul_le_mul_left _ hsi
            have h2 : (3 * d + 4) * (cap + 1) = (3 * d + 3) * (cap + 1) + (cap + 1) := by
              rw [show 3 * d + 4 = (3 * d + 3) + 1 from rfl, Nat.add_mul, Nat.one_mul]
            dsimp only [M]; omega
          have hvs_si : valSize (.nat (step i)) ≤ cap + 2 :=
            le_trans (valSize_nat_le (step i)) (by have := hstep_le i; omega)
          have hvs_2 : valSize (.nat 2) ≤ 3 := by simp [valSize]; decide
          have hvs_3d : valSize (.nat (3 * d + 3)) ≤ 3 * d + 4 := valSize_nat_le (3 * d + 3)
          have hvs_prod : valSize (.nat ((3 * d + 3) * step i)) ≤ (3 * d + 4) * (cap + 1) := by
            have h1 := valSize_nat_le ((3 * d + 3) * step i)
            have h2 : (3 * d + 3) * step i ≤ (3 * d + 3) * (cap + 1) := Nat.mul_le_mul_left _ (hstep_le i)
            have h3 : (3 * d + 4) * (cap + 1) = (3 * d + 3) * (cap + 1) + (cap + 1) := by
              rw [show 3 * d + 4 = (3 * d + 3) + 1 from rfl, Nat.add_mul, Nat.one_mul]
            omega
          have hvs_M : valSize (.nat M) ≤ (3 * d + 4) * (cap + 1) := le_trans (valSize_nat_le M) hM_le
          have hP_pos : 1 ≤ (3 * d + 4) ^ 2 * (cap + 1) ^ 2 :=
            Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
          have hM_sq : (M + 1) ^ 2 ≤ (3 * d + 4) ^ 2 * (cap + 1) ^ 2 := by
            have h1 := Nat.pow_le_pow_left hM_le 2
            rwa [Nat.mul_pow] at h1
          have h3d_mul : (3 * d + 4) * (cap + 1) ≤ (3 * d + 4) ^ 2 * (cap + 1) ^ 2 := by
            have h1 : 1 ≤ (3 * d + 4) * (cap + 1) := Nat.mul_pos (by omega) hC1
            rw [Nat.pow_two, Nat.pow_two, Nat.mul_mul_mul_comm]
            exact Nat.le_mul_of_pos_right _ h1
          have hcap_sq : cap + 1 ≤ (3 * d + 4) ^ 2 * (cap + 1) ^ 2 :=
            le_trans (Nat.le_mul_of_pos_left _ (by omega)) h3d_mul
          have h3d_le : 3 * d + 4 ≤ (3 * d + 4) ^ 2 * (cap + 1) ^ 2 :=
            le_trans (Nat.le_mul_of_pos_right _ hC1) h3d_mul
          have hcn_le : valSize (.nat (3 * d + 3)) + 1 + (valSize (.nat (step i)) + 1) +
              valSize (.nat ((3 * d + 3) * step i)) + 1 + (valSize (.nat cap) + 1) +
              valSize (.nat M) + 1 ≤ 8 * ((3 * d + 4) ^ 2 * (cap + 1) ^ 2) := by
            have h16 : 16 ≤ (3 * d + 4) ^ 2 * (cap + 1) ^ 2 := by
              rw [show (16 : ℕ) = 4 ^ 2 * 1 ^ 2 from rfl]
              exact Nat.mul_le_mul (Nat.pow_le_pow_left hd_pos 2) (Nat.pow_le_pow_left hC1 2)
            omega
          have hpf := polyFuelProg_cost_simple
            (cn := valSize (.nat (3 * d + 3)) + 1 + (valSize (.nat (step i)) + 1) +
              valSize (.nat ((3 * d + 3) * step i)) + 1 + (valSize (.nat cap) + 1) +
              valSize (.nat M) + 1)
            (n := M) (c := 2048) (k := 2) (A := 8)
            (P := (3 * d + 4) ^ 2 * (cap + 1) ^ 2) hP_pos (by omega) hcn_le (by omega)
          have hpf' : (2048 * (8 + 1) + 2 * (2 * 8 + 3 * 2 * 8 + 10) + 12) *
              ((3 * d + 4) ^ 2 * (cap + 1) ^ 2) = 18592 * ((3 * d + 4) ^ 2 * (cap + 1) ^ 2) :=
            congrArg (· * _) (by decide)
          rw [hpf'] at hpf
          have hvs_f : valSize (.nat (2048 * (M + 1) ^ 2)) ≤ 2048 * (M + 1) ^ 2 + 1 :=
            valSize_nat_le (2048 * (M + 1) ^ 2)
          have h6144 : 3 * (2048 * (M + 1) ^ 2) ≤ 6144 * ((3 * d + 4) ^ 2 * (cap + 1) ^ 2) := by
            have := Nat.mul_le_mul_left 6144 hM_sq; omega
          have h2048 : 2048 * (M + 1) ^ 2 ≤ 2048 * ((3 * d + 4) ^ 2 * (cap + 1) ^ 2) :=
            Nat.mul_le_mul_left 2048 hM_sq
          have h16 : 16 ≤ (3 * d + 4) ^ 2 * (cap + 1) ^ 2 := by
            rw [show (16 : ℕ) = 4 ^ 2 * 1 ^ 2 from rfl]
            exact Nat.mul_le_mul (Nat.pow_le_pow_left hd_pos 2) (Nat.pow_le_pow_left hC1 2)
          have hvs_p2 : valSize (.pair (.nat 2) (.nat ((3 * d + 3) * step i))) ≤
              (3 * d + 4) * (cap + 1) + 4 := by rw [valSize_pair]; omega
          clear hv0 hcap_e h1v0 h1v1 hinit hinit_eq hiv1 hiv2 hmul_e hM_e hcp_inner hcall hP_pos hpf'
          omega)
      have hval_eq : (if decide (cap < step i) then Val.nat (cap + 1) else
          Val.nat (cappedPow 2 ((3 * d + 3) * step i) cap)) = .nat (step (i + 1)) := by
        change (if decide (cap < cappedStageLen d i cap) then Val.nat (cap + 1) else
            Val.nat (cappedPow 2 ((3 * d + 3) * cappedStageLen d i cap) cap)) =
          .nat (cappedStageLen d (i + 1) cap)
        unfold cappedStageLen
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases h : cap < (List.range i).foldl
          (fun acc _ => if cap < acc then cap + 1 else cappedPow 2 ((3 * d + 3) * acc) cap)
          (if cap < 4 then cap + 1 else 4) <;> simp [h]
      rw [hval_eq] at hite
      refine runsIn_mono ?_ hite
      clear hv0 hcap_e h1v0 h1v1 hinit hinit_eq hiv1 hiv2 hite hval_eq
      have hvs_si : valSize (.nat (step i)) ≤ cap + 2 :=
        le_trans (valSize_nat_le (step i)) (by have := hstep_le i; omega)
      have hvs_c1 : valSize (.nat (cap + 1)) ≤ cap + 2 := valSize_nat_le (cap + 1)
      have hpc := le_mul_succ_pow (progCodeSize cappedPowProg) cap 2
      have hdist := nat_mul2_scale (progCodeSize cappedPowProg) 32000 ((3 * d + 4) ^ 2) ((cap + 1) ^ 2)
      have h3d_mul : (3 * d + 4) * (cap + 1) ≤ (3 * d + 4) ^ 2 * (cap + 1) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two, Nat.mul_mul_mul_comm]
        exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) hC1)
      have hcap_sq : cap + 1 ≤ (3 * d + 4) ^ 2 * (cap + 1) ^ 2 :=
        le_trans (Nat.le_mul_of_pos_left _ (by omega)) h3d_mul
      rw [hdist]
      generalize progCodeSize cappedPowProg = pC at hpc ⊢
      generalize (3 * d + 4) ^ 2 * (cap + 1) ^ 2 = Q at hcap_sq ⊢
      omega)
  refine runsIn_mono ?_ (runsIn_letIn hcap_e hfold)
  clear hv0 hcap_e h1v0 h1v1 hinit hinit_eq hfold
  have hvs_4 : valSize (.nat 4) ≤ 3 := by simp [valSize]; decide
  have hvs_c1 : valSize (.nat (cap + 1)) ≤ cap + 2 := valSize_nat_le (cap + 1)
  have h3d_pos : 1 ≤ (3 * d + 4) ^ 2 := Nat.pow_pos (by omega)
  have hcap_sq : cap + 1 ≤ (3 * d + 4) ^ 2 * (cap + 1) ^ 2 :=
    le_trans hC2 (Nat.le_mul_of_pos_left _ h3d_pos)
  have h1_sq : 1 ≤ (3 * d + 4) ^ 2 * (cap + 1) ^ 2 := le_trans hC1 hcap_sq
  have hstep_le' : (progCodeSize cappedPowProg + 32000 * (3 * d + 4) ^ 2) * (cap + 1) ^ 2 + 1 ≤
      (progCodeSize cappedPowProg + 32768 * (3 * d + 4) ^ 2) * (cap + 1) ^ 2 := by
    have h1 := nat_mul2_scale (progCodeSize cappedPowProg) 32000 ((3 * d + 4) ^ 2) ((cap + 1) ^ 2)
    have h2 := nat_mul2_scale (progCodeSize cappedPowProg) 32768 ((3 * d + 4) ^ 2) ((cap + 1) ^ 2)
    generalize progCodeSize cappedPowProg * (cap + 1) ^ 2 = A at h1 h2
    omega
  have hmul : j * ((progCodeSize cappedPowProg + 32000 * (3 * d + 4) ^ 2) * (cap + 1) ^ 2 + 1) ≤
      j * ((progCodeSize cappedPowProg + 32768 * (3 * d + 4) ^ 2) * (cap + 1) ^ 2) :=
    Nat.mul_le_mul_left j hstep_le'
  have hsplit := nat_mul2_succ_split (progCodeSize cappedPowProg) 32768 ((3 * d + 4) ^ 2) j ((cap + 1) ^ 2)
  rw [hsplit]
  generalize j * ((progCodeSize cappedPowProg + 32000 * (3 * d + 4) ^ 2) * (cap + 1) ^ 2 + 1) = L at hmul ⊢
  generalize j * ((progCodeSize cappedPowProg + 32768 * (3 * d + 4) ^ 2) * (cap + 1) ^ 2) = R at hmul ⊢
  generalize progCodeSize cappedPowProg * (cap + 1) ^ 2 = PC
  omega

/-- Degree-3 fuel constant for `cappedStageLenProg d`. -/
def cappedStageLenConstPack (d : ℕ) : { n : ℕ // n = progCodeSize cappedPowProg + 32768 * (3 * d + 4) ^ 2 + 512 } :=
  ⟨progCodeSize cappedPowProg + 32768 * (3 * d + 4) ^ 2 + 512, rfl⟩

/-- Simplified cubic fuel bound for `cappedStageLenProg d` when `j, cap ≤ M`. -/
theorem runsIn_cappedStageLenProg_le (d j cap M : ℕ) (hj : j ≤ M) (hcap : cap ≤ M) :
    RunsIn (fun _ => false) (cappedStageLenProg d) [.pair (.nat j) (.nat cap)]
      (.nat (cappedStageLen d j cap)) ((cappedStageLenConstPack d).1 * (M + 1) ^ 3) := by
  refine runsIn_mono ?_ (runsIn_cappedStageLenProg d j cap)
  have h1 : (j + 1) * (cap + 1) ^ 2 ≤ (M + 1) ^ 3 := by
    have hm := Nat.mul_le_mul (by omega : j + 1 ≤ M + 1) (Nat.pow_le_pow_left (by omega : cap + 1 ≤ M + 1) 2)
    rwa [← pow_succ'] at hm
  have h2 : valSize (.nat j) ≤ M + 1 := valSize_nat_le_of_le hj
  have h3 : 1 ≤ (M + 1) ^ 3 := one_le_succ_pow M 3
  have h4 := succ_pow_mono (B := M) (by decide : 1 ≤ 3)
  rw [pow_one] at h4
  have h5 : (progCodeSize cappedPowProg + 32768 * (3 * d + 4) ^ 2) * (j + 1) * (cap + 1) ^ 2 ≤
      (progCodeSize cappedPowProg + 32768 * (3 * d + 4) ^ 2) * (M + 1) ^ 3 := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h1
  have h6 : (cappedStageLenConstPack d).1 * (M + 1) ^ 3 =
      (progCodeSize cappedPowProg + 32768 * (3 * d + 4) ^ 2) * (M + 1) ^ 3 + 512 * (M + 1) ^ 3 := by
    rw [(cappedStageLenConstPack d).2]
    exact Nat.add_mul (progCodeSize cappedPowProg + 32768 * (3 * d + 4) ^ 2) 512 ((M + 1) ^ 3)
  generalize (progCodeSize cappedPowProg + 32768 * (3 * d + 4) ^ 2) * (j + 1) * (cap + 1) ^ 2 = L at h5 ⊢
  generalize (progCodeSize cappedPowProg + 32768 * (3 * d + 4) ^ 2) * (M + 1) ^ 3 = R at h5 h6 ⊢
  omega

/-- Generic `foldNat` bitmask compiler computing `maskOfBits k f` via `acc + if f i then 2^i else 0`. -/
def foldMaskProg (cntExpr bitExpr : WordProg) : WordProg :=
  .foldNat cntExpr (.constNat 0)
    (.ite bitExpr (.binop .natAdd (.var 1) (.unop .natPow2 (.var 0))) (.var 1))

/-- Exact `RunsIn` bound for `foldMaskProg`. -/
theorem runsIn_foldMaskProg {H : Oracle} {env : List Val} {cntExpr bitExpr : WordProg}
    {k cc cp : ℕ} (f : ℕ → Bool)
    (hc : RunsIn H cntExpr env (.nat k) cc)
    (hf : ∀ i < k, ∀ acc < 2 ^ k, RunsIn H bitExpr (.nat i :: .nat acc :: env) (.bool (f i)) cp) :
    RunsIn H (foldMaskProg cntExpr bitExpr) env (.nat (maskOfBits k (fun j => f j.1)))
      (cc + 2 + k * (cp + 4 * k + 16) + 1) := by
  let acc : ℕ → ℕ := fun m => maskOfBits m (fun j => f j.1)
  have hacc_lt : ∀ m ≤ k, acc m < 2 ^ k := fun m hm =>
    lt_of_lt_of_le (maskOfBits_spec m _).1 (Nat.pow_le_pow_right (by omega) hm)
  have hfold := runsIn_foldNat_inv (fun m => .nat (acc m)) hc
    (by simpa [acc, maskOfBits] using runsIn_constNat H env 0)
    (stepCost := cp + 4 * k + 15)
    (fun i hi => by
      let envI : List Val := .nat i :: .nat (acc i) :: env
      have hv0 : RunsIn H (.var 0) envI (.nat i) (valSize (.nat i) + 1) := runsIn_var_eq rfl
      have hv1 : RunsIn H (.var 1) envI (.nat (acc i)) (valSize (.nat (acc i)) + 1) := runsIn_var_eq rfl
      have hite := runsIn_ite (hf i hi (acc i) (hacc_lt i (le_of_lt hi)))
        (fun _ => runsIn_natAdd hv1 (runsIn_natPow2 hv0)) (fun _ => hv1)
      have heq : (if f i = true then Val.nat (acc i + 2 ^ i) else Val.nat (acc i)) = .nat (acc (i + 1)) := by
        dsimp only [acc]; simp only [maskOfBits, Fin.val_castSucc, Fin.val_last]
        by_cases h : f i = true <;> simp [h]
      rw [heq] at hite
      refine runsIn_mono ?_ hite
      have h1 : valSize (.nat i) ≤ k + 1 := valSize_nat_le_of_le (le_of_lt hi)
      have h2 : valSize (.nat (2 ^ i)) ≤ k + 1 := by rw [valSize_nat_pow2]; omega
      have h3 : valSize (.nat (acc i)) ≤ k + 1 := by
        have hlt := hacc_lt i (le_of_lt hi)
        have : Nat.log 2 (acc i) ≤ k := by
          have := Nat.log_mono_right (b := 2) (le_of_lt hlt); rwa [Nat.log_pow (by omega : 1 < 2)] at this
        simp [valSize]; omega
      have h4 : valSize (.nat (acc i + 2 ^ i)) ≤ k + 2 := by
        have hlt1 := (maskOfBits_spec i (fun j => f j.1)).1
        have hle : acc i + 2 ^ i ≤ 2 ^ (i + 1) := by rw [pow_succ']; dsimp only [acc]; omega
        have hlog : Nat.log 2 (acc i + 2 ^ i) ≤ i + 1 := by
          have := Nat.log_mono_right (b := 2) hle; rwa [Nat.log_pow (by omega : 1 < 2)] at this
        simp [valSize]; omega
      omega)
  refine runsIn_mono ?_ hfold
  have : valSize (.nat 0) = 1 := by simp [valSize]
  have h16 : cp + 4 * k + 15 + 1 = cp + 4 * k + 16 := by omega
  rw [h16]; omega

/-- Closed 1-argument `WordProg` computing `(stageParams, (bucket, qs_s))` from `[.pair (.nat e) (.nat n)]`
whenever `bvm99Guard α e n = true`. -/
def stageSetupProg (α : ℚ) : WordProg :=
  .letIn (callPureProg (stageParamsProg α)
      (polyFuelProg ((stageParamsConstPack α).1) 3 (.unop .natPow2 (.unop .snd (.var 0)))) (.var 0))
    -- env1: [params, (e, n)]
    (.letIn (.binop .mkPair (.unop .fst (.var 0))
        (.binop .mkPair (.unop .fst (.unop .snd (.unop .snd (.var 0))))
          (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.var 0)))))))
      -- env2: [qMB, params, (e, n)]
      (.letIn (callPureProg findBucketRawProg
          (polyFuelProg findBucketRawConstPack.1 6 (.unop .snd (.unop .snd (.var 0)))) (.var 0))
        -- env3: [bucket, qMB, params, (e, n)]
        (.binop .mkPair (.var 2)
          (.binop .mkPair (.var 0)
            (callPureProg shortQRawProg
              (polyFuelProg shortQRawConstPack.1 4 (.unop .snd (.unop .snd (.var 1))))
              (.binop .mkPair (.var 1) (.binop .listGet (.constNat 0) (.var 0))))))))

/-- Degree-6 fuel constant for `stageSetupProg α`. -/
def stageSetupConstPack (α : ℚ) : { n : ℕ // n =
    progCodeSize (stageParamsProg α) + progCodeSize findBucketRawProg + progCodeSize shortQRawProg +
      40 * ((stageParamsConstPack α).1 + findBucketRawConstPack.1 + shortQRawConstPack.1) + 16384 } :=
  ⟨progCodeSize (stageParamsProg α) + progCodeSize findBucketRawProg + progCodeSize shortQRawProg +
    40 * ((stageParamsConstPack α).1 + findBucketRawConstPack.1 + shortQRawConstPack.1) + 16384, rfl⟩

/-- `stageSetupProg α` is oracle-free. -/
theorem stageSetupProg_isOracleFree (α : ℚ) : (stageSetupProg α).IsOracleFree := by
  unfold stageSetupProg
  refine ⟨callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial) trivial,
    ⟨trivial, ⟨trivial, trivial⟩⟩,
    callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial) trivial,
    trivial, trivial,
    callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial) ⟨trivial, ⟨trivial, trivial⟩⟩⟩

/-- Degree-6 fuel bound for `stageSetupProg α` when `bvm99Guard α e n = true`. -/
theorem runsIn_stageSetupProg {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) {e n : ℕ}
    (hg : bvm99Guard α e n = true) :
    let (_, _, C, _, _, _, _) := decodeRed7 e
    let q := qBound α C n
    let m := shortLen α C n
    let bucket := findBucket (simQ α e n) m q n
    let qs_s := shortQueries m (simQ α e n (bucket.getD 0 []))
    RunsIn (fun _ => false) (stageSetupProg α) [.pair (.nat e) (.nat n)]
      (.pair (stageParamsVal α e n) (.pair (.list (bucket.map Val.word)) (.list (qs_s.map Val.word))))
      ((stageSetupConstPack α).1 * (2 ^ n + 1) ^ 6) := by
  have hb := bvm99Guard_B_bounds hα0 hα1 hg
  have hbk := bvm99Guard_bucket_spec hα0 hα1 hg
  have hsp := runsIn_stageParamsProg hα0 hα1 hg
  rcases hdec : decodeRed7 e with ⟨code_q, code_e, C, cq, kq, ce, ke⟩
  rw [hdec] at hb hbk
  dsimp only at hb hbk ⊢
  set B := 2 ^ n; set q := qBound α C n; set m := shortLen α C n
  set fq := cq * cappedPow (n + 1) kq B; set fe := ce * cappedPow (n + q + 1) ke B
  set bucket := findBucket (simQ α e n) m q n
  set qs_s := shortQueries m (simQ α e n (bucket.getD 0 []))
  have h1B : 1 ≤ B := hb.1
  have hB1 : 2 * (B + 1) ≤ (B + 1) ^ 2 := by simpa only [pow_one] using two_mul_succ_pow_le h1B 1
  have hB_6 : 64 ≤ (B + 1) ^ 6 := two_pow_le_succ_pow h1B 6
  let inp : Val := .pair (.nat e) (.nat n)
  let qPack : Val := .pair (.nat code_q) (.pair (.nat q) (.nat fq))
  let mB : Val := .pair (.nat m) (.nat B)
  let qMB : Val := .pair qPack mB
  let params := stageParamsVal α e n
  have hparams_eq : params = .pair qPack (.pair (.pair (.nat code_e) (.nat fe))
      (.pair (.nat m) (.pair (.nat n) (.nat B)))) := by simp [params, stageParamsVal, hdec, qPack, q, m, B, fq, fe]
  have hvs_e := valSize_nat_le_of_le hb.2.1
  have hvs_n := valSize_nat_le_of_le hb.2.2.2.2.2.2.2.2.2.2.1
  have hvs_B : valSize (.nat B) ≤ B + 1 := by dsimp only [B]; rw [valSize_nat_pow2]; omega
  have hvs_inp : valSize inp ≤ 2 * B + 3 := by simp only [inp, valSize_pair]; omega
  have hvs_params : valSize params ≤ 10 * B + 22 := by
    have h := valSize_stageParamsVal hα0 hα1 hg; dsimp only [params, B] at *; omega
  have hcq_log : Nat.log 2 code_q ≤ B := le_trans (log2_le_self code_q) hb.2.2.1
  have hce_log : Nat.log 2 code_e ≤ B := le_trans (log2_le_self code_e) hb.2.2.2.1
  rcases valSize_bvmParams_chain hcq_log hce_log
      (le_trans hb.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.1) hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (le_trans hb.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.1)
      hb.2.2.2.2.2.2.2.2.2.2.1 with ⟨hvs_qPack', _, hvs_nB, hvs_mnB, hvs_p2a, hvs_params'⟩
  have hvs_m := valSize_nat_le_of_le (le_trans hb.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.1)
  have hvs_qPack : valSize qPack ≤ 3 * B + 5 := hvs_qPack'
  have hvs_mB : valSize mB ≤ 2 * B + 3 := by simp only [mB, valSize_pair]; omega
  have hvs_qMB : valSize qMB ≤ 5 * B + 9 := by simp only [qMB, valSize_pair]; omega
  have hvs_bkt : valSize (.list (bucket.map Val.word)) ≤ (B + 1) ^ 2 :=
    valSize_wordList_le_sq (by omega) (fun w hw => by have := hbk.2.2.1 w hw; omega)
  have hvs_qss : valSize (.list (qs_s.map Val.word)) ≤ (B + 1) ^ 2 :=
    valSize_wordList_le_sq (by omega) (fun w hw => by
      have := ((shortLongQueries_spec m _).2.2.1 w).mp hw; omega)
  have hsimQ_eq : ∀ x, simQ α e n x =
      match evalProgAux (fun _ => false) fq [.word x] (decodeWordProg code_q) with
      | some ⟨(.list vs, _), _⟩ => (vs.take q).map Val.toWord
      | _ => [] := fun x => by unfold simQ; rw [hdec]; rfl
  -- Step 1: `stageParamsProg`
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have h1 := by
    have hcn : valSize inp + 1 + valSize (.nat n) + 1 + valSize (.nat B) + 1 ≤ 24 * (B + 1) := by omega
    have hca : valSize inp + 1 ≤ 24 * (B + 1) := by omega
    have h24 := mul_succ_pow_one_le (B := B) 24 (by decide : 1 ≤ 3)
    dsimp only [B] at hcn h24
    refine runsIn_polyCall_40 (A := 24) (D := 840)
      (C_out := progCodeSize (stageParamsProg α) + 40 * ((stageParamsConstPack α).1 * (B + 1) ^ 3) +
        1000 * (B + 1) ^ 3) (runsIn_natPow2 (runsIn_snd hv0))
      hv0 hsp (le_refl _) (by decide) (by decide)
      (by dsimp only [B] at *; exact le_trans (by omega) h24) (le_trans hcn h24) hca (by decide) ?_
    have h8 : 8 ≤ (B + 1) ^ 3 := Nat.pow_le_pow_left (by omega : 2 ≤ B + 1) 3
    dsimp only [B] at h8 ⊢; omega
  -- Step 2: `qMB`
  let env1 := [params, inp]
  have h1v0 : RunsIn (fun _ => false) (.var 0) env1 params (valSize params + 1) := runsIn_var_eq rfl
  have h1v0' : RunsIn (fun _ => false) (.var 0) env1
      (.pair qPack (.pair (.pair (.nat code_e) (.nat fe)) (.pair (.nat m) (.pair (.nat n) (.nat B)))))
      (valSize params + 1) := hparams_eq ▸ h1v0
  have h2 := by
    refine runsIn_mono_r (c' := 100 * (B + 1)) (runsIn_mkPair (runsIn_fst h1v0')
      (runsIn_mkPair (runsIn_fst (runsIn_snd (runsIn_snd h1v0')))
        (runsIn_snd (runsIn_snd (runsIn_snd (runsIn_snd h1v0')))))) ?_
    clear hv0 h1 h1v0 h1v0' hsp hb hbk hdec
    have hvs_params_8 : valSize params ≤ 8 * B + 15 := hparams_eq ▸ hvs_params'
    have hmB_eq : valSize ((Val.nat m).pair (Val.nat B)) = valSize mB := rfl
    rw [hmB_eq]
    omega
  -- Step 3: `findBucketRawProg`
  let env2 := [qMB, params, inp]
  have h2v0 : RunsIn (fun _ => false) (.var 0) env2 qMB (valSize qMB + 1) := runsIn_var_eq rfl
  have hfb_inner := runsIn_findBucketRawProg code_q q fq m n hcq_log (by omega)
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
  dsimp only at hfb_inner
  have hfb_eq : findBucket (fun x => match evalProgAux (fun _ => false) fq [.word x] (decodeWordProg code_q) with
      | some ⟨(.list vs, _), _⟩ => (vs.take q).map Val.toWord | _ => []) m q n = bucket := by
    dsimp only [bucket]; congr 1; funext x; exact (hsimQ_eq x).symm
  rw [hfb_eq] at hfb_inner
  have h3 := by
    have hcn : valSize qMB + 1 + valSize mB + 1 + valSize (.nat B) + 1 ≤ 24 * (B + 1) := by omega
    have hca : valSize qMB + 1 ≤ 24 * (B + 1) := by omega
    have h24 := mul_succ_pow_one_le (B := B) 24 (by decide : 1 ≤ 6)
    refine runsIn_polyCall_40 (A := 24) (D := 2960)
      (C_out := progCodeSize findBucketRawProg + 40 * (findBucketRawConstPack.1 * (B + 1) ^ 6) +
        3200 * (B + 1) ^ 6) (runsIn_snd (runsIn_snd h2v0))
      h2v0 hfb_inner (le_refl _) (by decide) (by decide) (le_trans (by omega) h24) (le_trans hcn h24) hca (by decide) ?_
    have h24_2 : 24 * (B + 1) ≤ 12 * (B + 1) ^ 2 := by have := Nat.mul_le_mul_left 12 hB1; omega
    have h24' := le_trans h24_2 (mul_succ_pow_mono (B := B) 12 (by decide : 2 ≤ 6))
    have h64 := hB_6
    omega
  -- Step 4: `shortQRawProg`
  let env3 := [Val.list (bucket.map Val.word), qMB, params, inp]
  have h3v0 : RunsIn (fun _ => false) (.var 0) env3 (.list (bucket.map Val.word))
      (valSize (.list (bucket.map Val.word)) + 1) := runsIn_var_eq rfl
  have h3v1 : RunsIn (fun _ => false) (.var 1) env3 qMB (valSize qMB + 1) := runsIn_var_eq rfl
  have h3v2 : RunsIn (fun _ => false) (.var 2) env3 params (valSize params + 1) := runsIn_var_eq rfl
  have hget0 := runsIn_listGet (runsIn_constNat _ env3 0) h3v0
  have hb0_pos : 0 < bucket.length := by omega
  have hget0_eq : (bucket.map Val.word).getD 0 (.nat 0) = .word (bucket.getD 0 []) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb0_pos]
  rw [hget0_eq] at hget0
  have hb0_len : (bucket.getD 0 []).length ≤ B := by
    have : bucket.getD 0 [] = bucket[0] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb0_pos]
    rw [this]; have := hbk.2.2.1 bucket[0] (List.getElem_mem hb0_pos); omega
  have hsq_inner := runsIn_shortQRawProg code_q q fq m B (bucket.getD 0 []) h1B hcq_log
    (by omega) hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) hb0_len
  dsimp only at hsq_inner
  have hsq_eq : shortQueries m (match evalProgAux (fun _ => false) fq [.word (bucket.getD 0 [])]
      (decodeWordProg code_q) with | some ⟨(.list vs, _), _⟩ => (vs.take q).map Val.toWord | _ => []) = qs_s := by
    dsimp only [qs_s]; rw [hsimQ_eq]
  rw [hsq_eq] at hsq_inner
  have hvs_0 : valSize (.nat 0) = 1 := by simp [valSize]
  have hvs_b0 : valSize (.word (bucket.getD 0 [])) ≤ B + 1 := valSize_word_le hb0_len
  have h4 := by
    have hvs_sqArg := valSize_pair_le hvs_qMB hvs_b0
    have hcn : valSize qMB + 1 + valSize mB + 1 + valSize (.nat B) + 1 ≤ 24 * (B + 1) := by omega
    have hca : valSize qMB + 1 + (valSize (.nat 0) + 1 + (valSize (.list (bucket.map Val.word)) + 1) +
        valSize (.word (bucket.getD 0 [])) + 1) + valSize qMB +
        valSize (.word (bucket.getD 0 [])) + 2 ≤ 4 * (B + 1) ^ 2 + 24 * (B + 1) := by
      clear hv0 h1 h1v0 h1v0' h2 h2v0 hfb_inner h3 h3v0 h3v1 h3v2 hget0 hsq_inner hsp hb hbk hdec
      omega
    have h24 := mul_succ_pow_one_le (B := B) 24 (by decide : 1 ≤ 4)
    refine runsIn_polyCall_40 (A := 24) (D := 1400)
      (C_out := progCodeSize shortQRawProg + 40 * (shortQRawConstPack.1 * (B + 1) ^ 4) +
        2000 * (B + 1) ^ 4) (runsIn_snd (runsIn_snd h3v1))
      (runsIn_mkPair h3v1 hget0) hsq_inner (le_refl _) (by decide) (by decide)
      (le_trans (by omega) h24) (le_trans hcn h24) hca (by decide) ?_
    have h4sq := mul_succ_pow_mono (B := B) 4 (by decide : 2 ≤ 4)
    have h24_2 : 24 * (B + 1) ≤ 12 * (B + 1) ^ 2 := by have := Nat.mul_le_mul_left 12 hB1; omega
    have h24' := le_trans h24_2 (mul_succ_pow_mono (B := B) 12 (by decide : 2 ≤ 4))
    have h16 : 16 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_left (by omega : 2 ≤ B + 1) 4
    omega
  have hout := runsIn_mkPair h3v2 (runsIn_mkPair h3v0 h4)
  refine runsIn_mono ?_ (runsIn_letIn h1 (runsIn_letIn h2 (runsIn_letIn h3 hout)))
  clear hv0 h1 h1v0 h1v0' h2 h2v0 hfb_inner h3 h3v0 h3v1 h3v2 hget0 hsq_inner h4 hout hsp hb hbk hdec
    hvs_p2a hvs_mnB hvs_nB hparams_eq hsimQ_eq
  have hvs_out1 := valSize_pair_le hvs_bkt hvs_qss
  have hvs_out := valSize_pair_le hvs_params hvs_out1
  have hd_tot : (stageSetupConstPack α).1 * (B + 1) ^ 6 =
      progCodeSize (stageParamsProg α) * (B + 1) ^ 6 + progCodeSize findBucketRawProg * (B + 1) ^ 6 +
      progCodeSize shortQRawProg * (B + 1) ^ 6 + 40 * ((stageParamsConstPack α).1 * (B + 1) ^ 6) +
      40 * (findBucketRawConstPack.1 * (B + 1) ^ 6) + 40 * (shortQRawConstPack.1 * (B + 1) ^ 6) +
      16384 * (B + 1) ^ 6 := by
    rw [(stageSetupConstPack α).2]
    exact nat_mul7_setup (progCodeSize (stageParamsProg α)) (progCodeSize findBucketRawProg)
      (progCodeSize shortQRawProg) (stageParamsConstPack α).1 findBucketRawConstPack.1
      shortQRawConstPack.1 16384 ((B + 1) ^ 6)
  rw [hd_tot]
  have hm1 := mul_succ_pow_mono (B := B) (stageParamsConstPack α).1 (by decide : 3 ≤ 6)
  have hm2 := mul_succ_pow_mono (B := B) shortQRawConstPack.1 (by decide : 4 ≤ 6)
  have hp1 := le_mul_succ_pow (progCodeSize (stageParamsProg α)) B 6
  have hp2 := le_mul_succ_pow (progCodeSize findBucketRawProg) B 6
  have hp3 := le_mul_succ_pow (progCodeSize shortQRawProg) B 6
  have hB1_6 := succ_pow_mono (B := B) (by decide : 1 ≤ 6)
  have hB2_6 := succ_pow_mono (B := B) (by decide : 2 ≤ 6)
  have hB3_6 := succ_pow_mono (B := B) (by decide : 3 ≤ 6)
  have hB4_6 := succ_pow_mono (B := B) (by decide : 4 ≤ 6)
  rw [pow_one] at hB1_6
  simp only [valSize_pair]
  omega

/-- Generic outer product loop compiling `stageProductMartingale stageD (fun m => log₂(m+1)+1)`. -/
def stageProdLoopProg (factorProg fuelExpr : WordProg) : WordProg :=
  .foldNat (.unop .natSucc (.unop .natLog2 (.binop .natAdd (.unop .wordLen (.unop .snd (.var 0))) (.constNat 1))))
    (.unop .ratOfNat (.constNat 1))
    -- env: [j, acc, (idx, w)]
    (.binop .ratMul (.var 1) (callPureProg factorProg fuelExpr (.binop .mkPair (.var 0) (.var 2))))

/-- `stageProdLoopProg` is oracle-free whenever `fuelExpr` is oracle-free. -/
theorem stageProdLoopProg_isOracleFree (factorProg : WordProg) {fuelExpr : WordProg}
    (hf : fuelExpr.IsOracleFree) : (stageProdLoopProg factorProg fuelExpr).IsOracleFree :=
  ⟨⟨trivial, trivial⟩, trivial, trivial, callPureProg_isOracleFree factorProg hf ⟨trivial, trivial⟩⟩

/-- Exact `RunsIn` bound for `stageProdLoopProg`. -/
theorem runsIn_stageProdLoopProg {factorProg fuelExpr : WordProg} {stageD : ℕ → RatMartingale}
    {idx F cf V : ℕ} {w : List Bool}
    (hfac : ∀ j < Nat.log 2 (w.length + 1) + 1,
      RunsIn (fun _ => false) factorProg [.pair (.nat j) (.pair (.nat idx) (.word w))]
        (.rat (stageD j w)) F)
    (hfuel : ∀ j < Nat.log 2 (w.length + 1) + 1, ∀ acc : ℚ,
      valSize (.rat acc) ≤ (j + 1) * (V + 4) →
      RunsIn (fun _ => false) fuelExpr [.nat j, .rat acc, .pair (.nat idx) (.word w)] (.nat F) cf)
    (hV : ∀ j < Nat.log 2 (w.length + 1) + 1, valSize (.rat (stageD j w)) ≤ V) :
    let K := Nat.log 2 (w.length + 1) + 1
    RunsIn (fun _ => false) (stageProdLoopProg factorProg fuelExpr) [.pair (.nat idx) (.word w)]
      (.rat (stageProductMartingale stageD (fun m => Nat.log 2 (m + 1) + 1) w))
      (K * (progCodeSize factorProg + cf + 3 * F + 4 * K * (V + 4) +
        4 * valSize (.nat idx) + 4 * w.length + 32) +
        4 * valSize (.nat idx) + 8 * w.length + 32) := by
  intro K
  let inp : Val := .pair (.nat idx) (.word w)
  have hvs_w : valSize (.word w) = w.length + 1 := by simp [valSize]
  have hvs_inp : valSize inp = valSize (.nat idx) + w.length + 2 := by
    simp only [inp, valSize_pair, hvs_w]; omega
  let prodAcc : ℕ → ℚ := fun k => ∏ j ∈ Finset.range k, stageD j w
  have hacc_vs : ∀ k ≤ K, valSize (.rat (prodAcc k)) ≤ (k + 1) * (V + 4) := by
    intro k hk; induction k with
    | zero =>
      have h1 : valSize (.rat 1) = 2 := by simp [valSize]
      dsimp only [prodAcc]; rw [Finset.range_zero, Finset.prod_empty, h1]; omega
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 := hV k (by omega)
      have hprod : prodAcc (k + 1) = prodAcc k * stageD k w := Finset.prod_range_succ _ k
      rw [hprod]
      have h3 := valSize_ratMul_le (prodAcc k) (stageD k w)
      have h4 : (k + 1 + 1) * (V + 4) = (k + 1) * (V + 4) + (V + 4) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have hadd := runsIn_natAdd (runsIn_wordLen (runsIn_snd hv0)) (runsIn_constNat _ [inp] 1)
  have hlog := runsIn_unop (op := .natLog2) hadd
  simp only [evalUnaryOp] at hlog
  have hK_e := runsIn_natSucc hlog
  have hinit := runsIn_ratOfNat (runsIn_constNat (fun _ => false) [inp] 1)
  have hinit_eq : ((1 : ℕ) : ℚ) = prodAcc 0 := by simp [prodAcc]
  rw [hinit_eq] at hinit
  have hfold := runsIn_foldNat_inv (fun k => .rat (prodAcc k)) hK_e hinit
    (stepCost := progCodeSize factorProg + cf + 3 * F + 4 * K * (V + 4) +
      4 * valSize (.nat idx) + 4 * w.length + 31)
    (fun j hj => by
      let envJ : List Val := [.nat j, .rat (prodAcc j), inp]
      have hjv0 : RunsIn (fun _ => false) (.var 0) envJ (.nat j) (valSize (.nat j) + 1) := runsIn_var_eq rfl
      have hjv1 : RunsIn (fun _ => false) (.var 1) envJ (.rat (prodAcc j))
          (valSize (.rat (prodAcc j)) + 1) := runsIn_var_eq rfl
      have hjv2 : RunsIn (fun _ => false) (.var 2) envJ inp (valSize inp + 1) := runsIn_var_eq rfl
      have hcall := runsIn_callPureProg_le (hfuel j hj (prodAcc j) (hacc_vs j (le_of_lt hj)))
        (runsIn_mkPair hjv0 hjv2) (hfac j hj)
      have hmul := runsIn_ratMul hjv1 hcall
      have hprod_eq : prodAcc j * stageD j w = prodAcc (j + 1) := by
        dsimp only [prodAcc]; rw [Finset.prod_range_succ]
      rw [hprod_eq] at hmul
      refine runsIn_mono ?_ hmul
      have h1 : valSize (.nat j) ≤ K := by
        have := log2_le_self j; simp [valSize]; omega
      have h2 : valSize (.pair (.nat j) inp) ≤ K + valSize (.nat idx) + w.length + 3 := by
        rw [valSize_pair]; omega
      have h3 := hacc_vs j (le_of_lt hj)
      have h4 := hacc_vs (j + 1) hj
      have h5 : (j + 1) * (V + 4) ≤ K * (V + 4) := Nat.mul_le_mul_right _ hj
      have h6 : (j + 1 + 1) * (V + 4) ≤ 2 * (K * (V + 4)) := by
        have hle := Nat.mul_le_mul_right (V + 4) (by omega : j + 1 + 1 ≤ 2 * K)
        rwa [Nat.mul_assoc 2 K (V + 4)] at hle
      have h4KV : 4 * K * (V + 4) = 4 * (K * (V + 4)) := Nat.mul_assoc 4 K (V + 4)
      have h7 : 2 * K ≤ K * (V + 4) := by
        have hle := Nat.mul_le_mul_left K (by omega : 4 ≤ V + 4)
        rw [Nat.mul_comm K 4] at hle; omega
      clear hfac hfuel hV hv0 hadd hlog hK_e hinit hjv0 hjv1 hjv2 hcall hmul
      rw [h4KV]
      omega)
  refine runsIn_mono ?_ hfold
  have h1 : valSize (.nat 1) = 1 := by simp [valSize]
  have h2 : valSize (.rat (prodAcc 0)) = 2 := by rw [← hinit_eq]; simp [valSize]
  have h3 : valSize (.nat w.length) ≤ w.length + 1 := valSize_nat_le _
  have h4 : valSize (.nat (w.length + 1)) ≤ w.length + 2 := valSize_nat_le _
  have h5 : valSize (.nat (Nat.log 2 (w.length + 1))) ≤ w.length + 2 :=
    le_trans (valSize_nat_le _) (by have := log2_le_self (w.length + 1); omega)
  have h6 : valSize (.nat K) ≤ w.length + 3 :=
    le_trans (valSize_nat_le _) (by have := log2_le_self (w.length + 1); dsimp only [K]; omega)
  have hK_def : Nat.log 2 (w.length + 1) + 1 = K := rfl
  have h32 : progCodeSize factorProg + cf + 3 * F + 4 * K * (V + 4) +
      4 * valSize (.nat idx) + 4 * w.length + 31 + 1 =
      progCodeSize factorProg + cf + 3 * F + 4 * K * (V + 4) +
      4 * valSize (.nat idx) + 4 * w.length + 32 := by omega
  clear hfac hfuel hV hv0 hadd hlog hK_e hinit hfold
  rw [hK_def, h32]
  omega

end PNP.BvM99StageCompilerCore
