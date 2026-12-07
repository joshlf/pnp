/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.LY90PhaseDiagonalizerCore

/-!
# Longpré–Young (1990): Conditional `NP` Cook-over-Karp Speedup & Adaptive Prefix-Witness Search

This module formalizes Flagship Theorems 2 and 3 of
Luc Longpré & Paul Young (1990), *"Cook reducibility is faster than Karp reducibility in NP"*,
*Journal of Computer and System Sciences* **41**(3):389–401
(`doi:10.1016/0022-0000(90)90026-h`; preliminary version in *3rd IEEE Structure in Complexity
Theory*, pp. 293–302, 1988, `doi:10.1109/sct.1988.5288`), over the three-phase delayed
diagonalizer from `PNP.LY90PhaseDiagonalizerCore`.

## Main Results

1. **Flagship Theorem 2 (`ly90_cook_faster_than_karp_in_np`, Section 1):**
   Assuming `∃ L, InNP L ∧ ¬ InP L`, for every fixed degree `k ≥ 1`, constructs explicit
   languages `ly90LangA, ly90LangB ∈ InNP` with `¬ InP ly90LangA ∧ ¬ InP ly90LangB`, a uniform
   quadratic-time Cook reduction `∃ C, CookRedIn (fun n => C * (n + 1) ^ 2) A B`, and
   `¬ ManyOneRedIn (fun n => n ^ k + k) A B`.
2. **Flagship Theorem 3 (`ly90_adaptive_prefix_witness_speedup`, Section 2):**
   Explicit adaptive `m`-round binary-search oracle machine `prefixWitnessProg` recovering full
   `NP` witnesses from `ly90PrefixOracle V wLen` in `O(tL n + m · (n + m))` Cook steps,
   contrasted with deterministic time-transfer lower bounds for `NonAdaptiveOneTTRedIn` and
   `ManyOneRedIn`.
-/

namespace PNP.LY90

/-! ### Private Budget-Indexed Evaluation Combinators & Linear/Polynomial Helpers -/

private def EW (p : WordProg) (x y : Word) (B : Nat) : Prop :=
  ∃ t, t ≤ B ∧ evalWordProg B p x = some (y, t)

private theorem ewMono {p : WordProg} {x y : Word} {B B' : Nat} (h : B ≤ B')
    (he : EW p x y B) : EW p x y B' :=
  let ⟨t, ht, hv⟩ := he; ⟨t, le_trans ht h, evalWordProg_mono h p x hv⟩

private theorem ewId (x : Word) : EW .id x x 1 :=
  ⟨1, le_refl _, evalWordProg_id x (le_refl _)⟩

private theorem ewConst (w x : Word) : EW (.const w) x w (w.length + 1) :=
  ⟨w.length + 1, le_refl _, evalWordProg_const w x (le_refl _)⟩

private theorem ewConst0 (x : Word) : EW (.const []) x [] 1 := ewConst [] x
private theorem ewConst1 (b : Bool) (x : Word) : EW (.const [b]) x [b] 2 := ewConst [b] x
private theorem ewConst2 (b1 b2 : Bool) (x : Word) : EW (.const [b1, b2]) x [b1, b2] 3 :=
  ewConst [b1, b2] x

private theorem ewCons {p : WordProg} {x y : Word} {B : Nat} (b : Bool) (h : EW p x y B) :
    EW (.cons b p) x (b :: y) (B + 1) :=
  let ⟨t, ht, hv⟩ := h
  ⟨t + 1, Nat.succ_le_succ ht, evalWordProg_cons b hv (by omega)⟩

private theorem ewTail {p : WordProg} {x y : Word} {B : Nat} (h : EW p x y B) :
    EW (.tail p) x y.tail (B + 1) :=
  let ⟨t, ht, hv⟩ := h
  ⟨t + 1, Nat.succ_le_succ ht, evalWordProg_tail hv (by omega)⟩

private theorem ewTailCons {p : WordProg} {x y : Word} {b : Bool} {B : Nat}
    (h : EW p x (b :: y) B) : EW (.tail p) x y (B + 1) :=
  ewTail h

private theorem ewPairL {p : WordProg} {x a b : Word} {B : Nat}
    (h : EW p x (encPair a b) B) : EW (.pairL p) x a (B + (encPair a b).length + 1) := by
  obtain ⟨t, ht, hv⟩ := h
  have h1 := evalWordProg_pairL (F := B + (encPair a b).length + 1) hv (by omega)
  rw [pairLeft_encPair] at h1
  exact ⟨t + (encPair a b).length + 1, by omega, h1⟩

private theorem ewPairR {p : WordProg} {x a b : Word} {B : Nat}
    (h : EW p x (encPair a b) B) : EW (.pairR p) x b (B + (encPair a b).length + 1) := by
  obtain ⟨t, ht, hv⟩ := h
  have h1 := evalWordProg_pairR (F := B + (encPair a b).length + 1) hv (by omega)
  rw [pairRight_encPair] at h1
  exact ⟨t + (encPair a b).length + 1, by omega, h1⟩

private theorem ewComp {p q : WordProg} {x y z : Word} {B1 B2 : Nat}
    (h1 : EW p x y B1) (h2 : EW q y z B2) : EW (.comp p q) x z (B1 + B2) :=
  let ⟨t1, ht1, hv1⟩ := h1; let ⟨t2, ht2, hv2⟩ := h2
  ⟨t1 + t2, Nat.add_le_add ht1 ht2, evalWordProg_comp hv1 hv2 (by omega)⟩

private theorem ewAppend {p q : WordProg} {x y1 y2 : Word} {B1 B2 : Nat}
    (h1 : EW p x y1 B1) (h2 : EW q x y2 B2) :
    EW (.append p q) x (y1 ++ y2) (B1 + B2 + y1.length + y2.length + 1) :=
  let ⟨t1, ht1, hv1⟩ := h1; let ⟨t2, ht2, hv2⟩ := h2
  ⟨t1 + t2 + y1.length + y2.length + 1, by omega, evalWordProg_append hv1 hv2 (by omega)⟩

private theorem ewMkPair {p q : WordProg} {x y1 y2 : Word} {B1 B2 : Nat}
    (h1 : EW p x y1 B1) (h2 : EW q x y2 B2) :
    EW (mkPairProg p q) x (encPair y1 y2) (2 * B1 + B2 + 5 * y1.length + y2.length + 5) :=
  let ⟨_, ht1, hv1⟩ := h1; let ⟨_, ht2, hv2⟩ := h2
  let ⟨s, hs, hmk⟩ := evalWordProg_mkPairProg hv1 hv2 (le_refl _)
  ⟨s, by omega, hmk⟩

private theorem ewBranchNil {c pN pF pT : WordProg} {x y : Word} {Bc Bn : Nat}
    (hc : EW c x [] Bc) (hn : EW pN x y Bn) : EW (.branch c pN pF pT) x y (Bc + Bn + 1) :=
  let ⟨tc, htc, hvc⟩ := hc; let ⟨tn, htn, hvn⟩ := hn
  ⟨tc + tn + 1, by omega, evalWordProg_branch_nil hvc hvn (by omega)⟩

private theorem ewBranchFalse {c pN pF pT : WordProg} {x y tail : Word} {Bc Bf : Nat}
    (hc : EW c x (false :: tail) Bc) (hf : EW pF x y Bf) :
    EW (.branch c pN pF pT) x y (Bc + Bf + 1) :=
  let ⟨tc, htc, hvc⟩ := hc; let ⟨tf, htf, hvf⟩ := hf
  ⟨tc + tf + 1, by omega, evalWordProg_branch_false hvc hvf (by omega)⟩

private theorem ewBranchTrue {c pN pF pT : WordProg} {x y tail : Word} {Bc Bt : Nat}
    (hc : EW c x (true :: tail) Bc) (ht : EW pT x y Bt) :
    EW (.branch c pN pF pT) x y (Bc + Bt + 1) :=
  let ⟨tc, htc, hvc⟩ := hc; let ⟨tt, htt, hvt⟩ := ht
  ⟨tc + tt + 1, by omega, evalWordProg_branch_true hvc hvt (by omega)⟩

private theorem ewNotBool {p : WordProg} {x y : Word} {B : Nat} (h : EW p x y B) :
    EW (notBoolProg p) x [!toBool y] (B + 3) :=
  let ⟨t, ht, hv⟩ := h
  ⟨t + 3, by omega, evalWordProg_notBoolProg hv (by omega)⟩

private theorem ewSimNone {pC pI pB : WordProg} {x yI : Word} {e bud BC BI BB : Nat}
    (hC : EW pC x (natToUnary e) BC) (hI : EW pI x yI BI) (hB : EW pB x (natToUnary bud) BB)
    (hS : evalWordProg bud (decodeProg e) yI = none) :
    EW (.sim pC pI pB) x [false] (BC + BI + BB + bud + 2) := by
  obtain ⟨tC, htC, hvC⟩ := hC; obtain ⟨tI, htI, hvI⟩ := hI; obtain ⟨tB, htB, hvB⟩ := hB
  have h1 := evalWordProg_sim_none (F := BC + BI + BB + bud + 2) hvC hvI hvB
    (by simpa only [natToUnary_length] using hS) (by simp only [natToUnary_length]; omega)
  exact ⟨_, evalWordProg_steps_le h1, h1⟩

private theorem ewSimSome {pC pI pB : WordProg} {x yI yS : Word} {e bud sS BC BI BB F : Nat}
    (hC : EW pC x (natToUnary e) BC) (hI : EW pI x yI BI) (hB : EW pB x (natToUnary bud) BB)
    (hS : evalWordProg bud (decodeProg e) yI = some (yS, sS))
    (hF : BC + BI + BB + max (bud + 1) (2 * sS + yS.length + 5) ≤ F) :
    EW (.sim pC pI pB) x (true :: encPair (unary sS) yS) F := by
  obtain ⟨tC, htC, hvC⟩ := hC; obtain ⟨tI, htI, hvI⟩ := hI; obtain ⟨tB, htB, hvB⟩ := hB
  have h1 := evalWordProg_sim_some (F := F) hvC hvI hvB
    (by simpa only [natToUnary_length] using hS) (by simp only [natToUnary_length]; omega)
  exact ⟨_, evalWordProg_steps_le h1, h1⟩

private theorem ewIterFalse (step : WordProg) (bs : Word) :
    EW (.iter step) (false :: bs) (false :: bs) 1 :=
  ⟨1, le_refl _, evalWordProg_iter_false step bs (le_refl _)⟩

private theorem ewIterTrue {step : WordProg} {bs y z : Word} {B1 B2 : Nat}
    (h1 : EW step (true :: bs) y B1) (h2 : EW (.iter step) y z B2) :
    EW (.iter step) (true :: bs) z (1 + B1 + B2) :=
  let ⟨t1, ht1, hv1⟩ := h1; let ⟨t2, ht2, hv2⟩ := h2
  ⟨1 + t1 + t2, by omega, evalWordProg_iter_true hv1 hv2 (by omega)⟩

private def EO (O : Word → Bool) (p : OracleWordProg) (x y : Word) (B : Nat) : Prop :=
  ∃ s, s ≤ B ∧ evalOracleProg O B p x = some (y, s)

private theorem eoMono {O : Word → Bool} {p : OracleWordProg} {x y : Word} {B B' : Nat}
    (h : B ≤ B') (he : EO O p x y B) : EO O p x y B' :=
  let ⟨s, hs, hv⟩ := he; ⟨s, le_trans hs h, evalOracleProg_mono O h p x hv⟩

private theorem eoId (O : Word → Bool) (x : Word) : EO O .id x x 1 :=
  ⟨1, le_refl _, by rw [evalOracleProg]; exact guardSteps_eq_some.mpr ⟨le_refl _, rfl, rfl⟩⟩

private theorem eoConst (O : Word → Bool) (w x : Word) : EO O (.const w) x w (w.length + 1) :=
  ⟨w.length + 1, le_refl _, by
    rw [evalOracleProg]; exact guardSteps_eq_some.mpr ⟨le_refl _, rfl, rfl⟩⟩

private theorem eoConst1 (O : Word → Bool) (b : Bool) (x : Word) : EO O (.const [b]) x [b] 2 :=
  eoConst O [b] x

private theorem eoEmbed (O : Word → Bool) {p : WordProg} {x y : Word} {B : Nat}
    (h : EW p x y B) : EO O (embedProg p) x y B :=
  let ⟨s, hs, hv⟩ := h; ⟨s, hs, by rw [evalOracleProg_embedProg]; exact hv⟩

private theorem eoQuery {O : Word → Bool} {p : OracleWordProg} {x y : Word} {B : Nat}
    (h : EO O p x y B) : EO O (.query p) x [O y] (B + y.length + 1) := by
  obtain ⟨s, hs, hv⟩ := h
  refine ⟨s + y.length + 1, by omega, ?_⟩
  rw [evalOracleProg, evalOracleProg_mono O (fuel₂ := B + y.length + 1) (by omega) p x hv]
  dsimp only
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

private theorem eoTailCons {O : Word → Bool} {p : OracleWordProg} {x y : Word} {b : Bool} {B : Nat}
    (h : EO O p x (b :: y) B) : EO O (.tail p) x y (B + 1) := by
  obtain ⟨s, hs, hv⟩ := h
  refine ⟨s + 1, Nat.succ_le_succ hs, ?_⟩
  rw [evalOracleProg, evalOracleProg_mono O (fuel₂ := B + 1) (by omega) p x hv]
  dsimp only
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

private theorem eoComp {O : Word → Bool} {p q : OracleWordProg} {x y z : Word} {B1 B2 : Nat}
    (h1 : EO O p x y B1) (h2 : EO O q y z B2) : EO O (.comp p q) x z (B1 + B2) := by
  obtain ⟨s1, hs1, hv1⟩ := h1; obtain ⟨s2, hs2, hv2⟩ := h2
  refine ⟨s1 + s2, Nat.add_le_add hs1 hs2, ?_⟩
  rw [evalOracleProg, evalOracleProg_mono O (fuel₂ := B1 + B2) (by omega) p x hv1]
  dsimp only
  rw [evalOracleProg_mono O (fuel₂ := B1 + B2 - s1) (by omega) q y hv2]
  dsimp only
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

private theorem eoBranchNil {O : Word → Bool} {c pN pF pT : OracleWordProg} {x y : Word}
    {Bc Bn : Nat} (hc : EO O c x [] Bc) (hn : EO O pN x y Bn) :
    EO O (.branch c pN pF pT) x y (Bc + Bn + 1) := by
  obtain ⟨sc, hsc, hvc⟩ := hc; obtain ⟨sn, hsn, hvn⟩ := hn
  refine ⟨sc + sn + 1, by omega, ?_⟩
  rw [evalOracleProg, evalOracleProg_mono O (fuel₂ := Bc + Bn + 1) (by omega) c x hvc]
  dsimp only
  rw [evalOracleProg_mono O (fuel₂ := Bc + Bn + 1 - sc - 1) (by omega) pN x hvn]
  dsimp only
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

private theorem eoBranchFalse {O : Word → Bool} {c pN pF pT : OracleWordProg} {x y tail : Word}
    {Bc Bf : Nat} (hc : EO O c x (false :: tail) Bc) (hf : EO O pF x y Bf) :
    EO O (.branch c pN pF pT) x y (Bc + Bf + 1) := by
  obtain ⟨sc, hsc, hvc⟩ := hc; obtain ⟨sf, hsf, hvf⟩ := hf
  refine ⟨sc + sf + 1, by omega, ?_⟩
  rw [evalOracleProg, evalOracleProg_mono O (fuel₂ := Bc + Bf + 1) (by omega) c x hvc]
  dsimp only
  rw [evalOracleProg_mono O (fuel₂ := Bc + Bf + 1 - sc - 1) (by omega) pF x hvf]
  dsimp only
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

private theorem eoBranchTrue {O : Word → Bool} {c pN pF pT : OracleWordProg} {x y tail : Word}
    {Bc Bt : Nat} (hc : EO O c x (true :: tail) Bc) (ht : EO O pT x y Bt) :
    EO O (.branch c pN pF pT) x y (Bc + Bt + 1) := by
  obtain ⟨sc, hsc, hvc⟩ := hc; obtain ⟨st, hst, hvt⟩ := ht
  refine ⟨sc + st + 1, by omega, ?_⟩
  rw [evalOracleProg, evalOracleProg_mono O (fuel₂ := Bc + Bt + 1) (by omega) c x hvc]
  dsimp only
  rw [evalOracleProg_mono O (fuel₂ := Bc + Bt + 1 - sc - 1) (by omega) pT x hvt]
  dsimp only
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

private theorem eoIterFalse (O : Word → Bool) (step : OracleWordProg) (bs : Word) :
    EO O (.iter step) (false :: bs) (false :: bs) 1 :=
  ⟨1, le_refl _, by rw [evalOracleProg]; exact guardSteps_eq_some.mpr ⟨le_refl _, rfl, rfl⟩⟩

private theorem eoIterTrue {O : Word → Bool} {step : OracleWordProg} {bs y z : Word} {B1 B2 : Nat}
    (h1 : EO O step (true :: bs) y B1) (h2 : EO O (.iter step) y z B2) :
    EO O (.iter step) (true :: bs) z (1 + B1 + B2) := by
  obtain ⟨s1, hs1, hv1⟩ := h1; obtain ⟨s2, hs2, hv2⟩ := h2
  refine ⟨1 + s1 + s2, by omega, ?_⟩
  have hne : 1 + B1 + B2 ≠ 0 := by omega
  rw [evalOracleProg]; simp only [hne, ↓reduceDIte]
  rw [evalOracleProg_mono O (fuel₂ := 1 + B1 + B2 - 1) (by omega) step (true :: bs) hv1]
  dsimp only
  rw [evalOracleProg_mono O (fuel₂ := 1 + B1 + B2 - 1 - s1) (by omega) (.iter step) y hv2]
  dsimp only
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

private theorem lin_le_sq {a b c n : Nat} (h : a + b ≤ c) : a * n + b ≤ c * (n + 1) ^ 2 := by
  have h1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos n)
  have h2 : n ≤ (n + 1) ^ 2 := le_trans (Nat.le_succ n) (Nat.le_self_pow (by omega : 2 ≠ 0) _)
  calc a * n + b ≤ a * (n + 1) ^ 2 + b * (n + 1) ^ 2 :=
        Nat.add_le_add (Nat.mul_le_mul_left a h2) (Nat.le_mul_of_pos_right b h1)
    _ = (a + b) * (n + 1) ^ 2 := (Nat.add_mul ..).symm
    _ ≤ c * (n + 1) ^ 2 := Nat.mul_le_mul_right _ h

private theorem k4_lin_sq {a b c k : Nat} (h : a + b ≤ 4 * c) :
    a * (k + 4) + b ≤ c * (k + 4) ^ 2 := by
  have h4 : 4 * (k + 4) ≤ (k + 4) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_right (k + 4) (by omega)
  calc a * (k + 4) + b ≤ a * (k + 4) + b * (k + 4) :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_right b (by omega)) _
    _ = (a + b) * (k + 4) := (Nat.add_mul ..).symm
    _ ≤ (4 * c) * (k + 4) := Nat.mul_le_mul_right _ h
    _ = c * (4 * (k + 4)) := by rw [Nat.mul_comm 4 c, Nat.mul_assoc]
    _ ≤ c * (k + 4) ^ 2 := Nat.mul_le_mul_left c h4

private theorem lin_mul_pow_le {x a b c k P Q : Nat}
    (hx : x ≤ a * (k + 4) * P) (hP : P ≤ Q) (h1Q : 1 ≤ Q) (h : a + b ≤ 4 * c) :
    x + b ≤ c * (k + 4) ^ 2 * Q := by
  calc x + b ≤ a * (k + 4) * Q + b * Q :=
        Nat.add_le_add (le_trans hx (Nat.mul_le_mul_left _ hP)) (Nat.le_mul_of_pos_right b h1Q)
    _ = (a * (k + 4) + b) * Q := (Nat.add_mul ..).symm
    _ ≤ (c * (k + 4) ^ 2) * Q := Nat.mul_le_mul_right Q (k4_lin_sq h)

/-! ## Section 1: Flagship Theorem 2 — Longpré–Young Conditional `NP` Speedup -/

/-- Computes `encPair (encPair (natToUnary (s / 3)) (natToUnary (s % 3))) (natToUnary rem)`
where `(s, rem) = phaseOf x.length`, in `O(|x|^2)` steps. -/
def phaseInfoProg (codeP : Nat) : WordProg :=
  .comp toUnaryLenProg
    (.comp (ly90PhaseOfProg codeP)
      (mkPairProg (.comp (.pairL .id) divMod3Prog) (.pairR .id)))

/-- Evaluates `[decide ((phaseOf x.length).1 % 3 = 0)]` in `O(|x|^2)` steps. -/
def isEvenPhaseProg (codeP : Nat) : WordProg :=
  .branch (.pairR (.pairL (phaseInfoProg codeP)))
    (.const [true]) (.const [false]) (.const [false])

/-- Evaluates `[decide (s % 3 = 2 ∧ rem = 0 ∧ x = natToUnary x.length)]` in `O(|x|^2)` steps. -/
def isDiagPointProg (codeP : Nat) : WordProg :=
  .comp (mkPairProg .id (phaseInfoProg codeP))
    (.branch (.pairR (.pairR .id))
      (.branch (.tail (.pairR (.pairL (.pairR .id))))
        (.const [false]) (.const [false]) (.comp (.pairL .id) allTrueProg))
      (.const [false]) (.const [false]))

private theorem evalWordProg_phaseInfoProg {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k codeP : Nat)
    (hcodeP : decodeProg codeP = ly90PhaseProg spec.v spec.cw spec.kw k) (x : Word) :
    let res := phaseOf spec hL_notP k x.length
    EW (phaseInfoProg codeP) x
      (encPair (encPair (natToUnary (res.1 / 3)) (natToUnary (res.1 % 3))) (natToUnary res.2))
      ((codeP + 1200) * (x.length + 1) ^ 2) := by
  intro res
  have hspec := phaseOf_spec spec hL_notP k x.length
  have hs_le : res.1 ≤ x.length := le_trans (le_phaseStart spec hL_notP k res.1) hspec.1
  have hrem_le : res.2 ≤ x.length := by rw [hspec.2.2]; omega
  set ph := encPair (natToUnary res.1) (natToUnary res.2)
  have hph_len : (encPair (natToUnary res.1) (natToUnary res.2)).length = 2 * res.1 + 1 + res.2 := by
    simp
  have htu : EW toUnaryLenProg x (natToUnary x.length) (2 * x.length + 5) :=
    ⟨2 * x.length + 5, le_refl _, evalWordProg_toUnaryLenProg x (le_refl _)⟩
  have hp : EW (ly90PhaseOfProg codeP) (natToUnary x.length) ph ((codeP + 600) * (x.length + 1) ^ 2) :=
    evalWordProg_ly90PhaseOfProg spec hL_notP k codeP hcodeP x.length _ (le_refl _)
  have hdm : EW divMod3Prog (natToUnary res.1)
      (encPair (natToUnary (res.1 / 3)) (natToUnary (res.1 % 3))) (80 * (res.1 + 1) ^ 2 + 120) :=
    evalWordProg_divMod3Prog res.1 (le_refl _)
  have hmk := ewMkPair (ewComp (ewPairL (ewId ph)) hdm) (ewPairR (ewId ph))
  have hdiv_le : res.1 / 3 ≤ x.length := le_trans (Nat.div_le_self _ 3) hs_le
  have hsq : (res.1 + 1) ^ 2 ≤ (x.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hlin := lin_le_sq (a := 22) (b := 275) (c := 440) (n := x.length) (by omega)
  have h160 : 2 * (80 * (res.1 + 1) ^ 2) ≤ 160 * (x.length + 1) ^ 2 := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 160 hsq
  have hinner_len : (encPair (natToUnary (res.1 / 3)) (natToUnary (res.1 % 3))).length ≤
      2 * x.length + 3 := by simp only [encPair_length, natToUnary_length]; omega
  refine ewMono ?_ (ewComp htu (ewComp hp hmk))
  simp only [natToUnary_length, Nat.mul_add, Nat.add_mul] at *
  omega

private theorem evalWordProg_isEvenPhaseProg {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k codeP : Nat)
    (hcodeP : decodeProg codeP = ly90PhaseProg spec.v spec.cw spec.kw k) (x : Word) :
    EW (isEvenPhaseProg codeP) x
      ([decide ((phaseOf spec hL_notP k x.length).1 % 3 = 0)])
      ((codeP + 1250) * (x.length + 1) ^ 2) := by
  set res := phaseOf spec hL_notP k x.length
  have hspec := phaseOf_spec spec hL_notP k x.length
  have hs_le : res.1 ≤ x.length := le_trans (le_phaseStart spec hL_notP k res.1) hspec.1
  have hrem_le : res.2 ≤ x.length := by rw [hspec.2.2]; omega
  set inner := encPair (natToUnary (res.1 / 3)) (natToUnary (res.1 % 3))
  set out := encPair inner (natToUnary res.2)
  have hinner_len : (encPair (natToUnary (res.1 / 3)) (natToUnary (res.1 % 3))).length ≤
      2 * x.length + 4 := by
    simp only [encPair_length, natToUnary_length]; have := Nat.div_le_self res.1 3; omega
  have hout_len : (encPair inner (natToUnary res.2)).length ≤ 5 * x.length + 10 := by
    simp only [inner, encPair_length, natToUnary_length]; omega
  have hcond := ewPairR (ewPairL (evalWordProg_phaseInfoProg spec hL_notP k codeP hcodeP x))
  have hlin := lin_le_sq (a := 7) (b := 20) (c := 50) (n := x.length) (by omega)
  have hdiv : res.1 / 3 ≤ x.length := le_trans (Nat.div_le_self _ 3) hs_le
  have hsplit : (codeP + 1250) * (x.length + 1) ^ 2 =
      (codeP + 1200) * (x.length + 1) ^ 2 + 50 * (x.length + 1) ^ 2 := by
    simp only [Nat.add_mul]; omega
  have hmod : res.1 % 3 = 0 ∨ res.1 % 3 = 1 ∨ res.1 % 3 = 2 := by omega
  rcases hmod with h0 | h1m | h2m
  · rw [h0] at hcond ⊢; simp only [decide_true]
    have hcond0 : EW _ x [] _ := hcond
    refine ewMono ?_ (ewBranchNil hcond0 (ewConst1 true x))
    dsimp only [res] at hs_le hrem_le hdiv; simp only [encPair_length, natToUnary_length]; omega
  · rw [h1m] at hcond ⊢; rw [decide_eq_false (by omega)]
    have hcond1 : EW _ x (true :: []) _ := hcond
    refine ewMono ?_ (ewBranchTrue hcond1 (ewConst1 false x))
    dsimp only [res] at hs_le hrem_le hdiv; simp only [encPair_length, natToUnary_length]; omega
  · rw [h2m] at hcond ⊢; rw [decide_eq_false (by omega)]
    have hcond2 : EW _ x (true :: [true]) _ := hcond
    refine ewMono ?_ (ewBranchTrue hcond2 (ewConst1 false x))
    dsimp only [res] at hs_le hrem_le hdiv; simp only [encPair_length, natToUnary_length]; omega

private theorem evalWordProg_isDiagPointProg {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k codeP : Nat)
    (hcodeP : decodeProg codeP = ly90PhaseProg spec.v spec.cw spec.kw k) (x : Word) :
    let res := phaseOf spec hL_notP k x.length
    EW (isDiagPointProg codeP) x
      ([decide (res.1 % 3 = 2 ∧ res.2 = 0 ∧ x = natToUnary x.length)])
      ((codeP + 1350) * (x.length + 1) ^ 2) := by
  intro res
  have hspec := phaseOf_spec spec hL_notP k x.length
  have hs_le : res.1 ≤ x.length := le_trans (le_phaseStart spec hL_notP k res.1) hspec.1
  have hrem_le : res.2 ≤ x.length := by rw [hspec.2.2]; omega
  have hdiv : res.1 / 3 ≤ x.length := le_trans (Nat.div_le_self _ 3) hs_le
  set inner := encPair (natToUnary (res.1 / 3)) (natToUnary (res.1 % 3))
  set info := encPair inner (natToUnary res.2)
  set st := encPair x info
  have hmk := ewMkPair (ewId x) (evalWordProg_phaseInfoProg spec hL_notP k codeP hcodeP x)
  have hpL := ewPairL (ewId st)
  have hpR := ewPairR (ewId st)
  have hrem := ewPairR hpR
  have hcf := ewConst1 false st
  have hlin := lin_le_sq (a := 44) (b := 80) (c := 150) (n := x.length) (by omega)
  have hsplit : (codeP + 1350) * (x.length + 1) ^ 2 =
      (codeP + 1200) * (x.length + 1) ^ 2 + 150 * (x.length + 1) ^ 2 := by
    simp only [Nat.add_mul]; omega
  cases hrem_c : res.2 with
  | succ r' =>
      rw [decide_eq_false (by omega)]; rw [hrem_c] at hrem
      have hrem1 : EW _ st (true :: natToUnary r') _ := hrem
      refine ewMono ?_ (ewComp hmk (ewBranchTrue hrem1 hcf))
      dsimp only [st, info, inner, res] at hs_le hrem_le hdiv hrem_c ⊢
      simp only [encPair_length, natToUnary_length]; omega
  | zero =>
      rw [hrem_c] at hrem
      have hrem0 : EW _ st [] _ := hrem
      have htrm := ewTail (ewPairR (ewPairL hpR))
      have hmod : res.1 % 3 = 0 ∨ res.1 % 3 = 1 ∨ res.1 % 3 = 2 := by omega
      rcases hmod with h0 | h1m | h2m
      · rw [h0] at htrm ⊢; rw [decide_eq_false (by omega)]
        have htrm0 : EW _ st [] _ := htrm
        refine ewMono ?_ (ewComp hmk (ewBranchNil hrem0 (ewBranchNil htrm0 hcf)))
        dsimp only [st, info, inner, res] at hs_le hrem_le hdiv hrem_c h0 ⊢
        simp only [encPair_length, natToUnary_length]; omega
      · rw [h1m] at htrm ⊢; rw [decide_eq_false (by omega)]
        have htrm0 : EW _ st [] _ := htrm
        refine ewMono ?_ (ewComp hmk (ewBranchNil hrem0 (ewBranchNil htrm0 hcf)))
        dsimp only [st, info, inner, res] at hs_le hrem_le hdiv hrem_c h1m ⊢
        simp only [encPair_length, natToUnary_length]; omega
      · rw [h2m] at htrm ⊢
        have htrm1 : EW _ st (true :: []) _ := htrm
        have ha : EW allTrueProg x [decide (x = natToUnary x.length)] (3 * x.length + 5) :=
          evalWordProg_allTrueProg x (le_refl _)
        have hdec : decide (2 = 2 ∧ 0 = 0 ∧ x = natToUnary x.length) =
            decide (x = natToUnary x.length) := by simp
        rw [hdec]
        refine ewMono ?_ (ewComp hmk (ewBranchNil hrem0 (ewBranchTrue htrm1 (ewComp hpL ha))))
        dsimp only [st, info, inner, res] at hs_le hrem_le hdiv hrem_c h2m ⊢
        simp only [encPair_length, natToUnary_length]; omega

/-- Tail-recursive evaluator for the `true`-branch of `ly90LangB`: at `x = natToUnary n_e`
(`phaseOf x.length = (3*e + 2, 0)`), simulates `decodeProg e` on `true :: x` for
`(x.length + 1)^k + k` steps and mirrors `ly90LangB y` whenever `y ≠ true :: x`. -/
noncomputable def ly90DiagEval {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k : Nat) (x : Word) : Bool :=
  let ph := phaseOf spec hL_notP k x.length
  if ph.1 % 3 = 2 ∧ ph.2 = 0 ∧ x = natToUnary x.length then
    match evalWordProg ((x.length + 1) ^ k + k) (decodeProg (ph.1 / 3)) (true :: x) with
    | none => false
    | some (y, _) =>
        match y with
        | [] => false
        | false :: w' =>
            if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then L w' else false
        | true :: w' =>
            if w'.length < x.length then
              ly90DiagEval spec hL_notP k w'
            else false
  else false
termination_by x.length

/-- Longpré–Young `NP` target language `B`: equals `L` on `false :: x` during EVEN phases and
`ly90DiagEval` on `true :: x`. -/
noncomputable def ly90LangB {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k : Nat) : Word → Bool
  | [] => false
  | false :: x => if (phaseOf spec hL_notP k x.length).1 % 3 = 0 then L x else false
  | true :: x => ly90DiagEval spec hL_notP k x

/-- Longpré–Young `NP` source language `A`: agrees with `ly90LangB` everywhere except
complementing `ly90LangB (true :: natToUnary n_e)` at the degree-`k` diagonal points. -/
noncomputable def ly90LangA {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k : Nat) : Word → Bool
  | [] => false
  | false :: x => ly90LangB spec hL_notP k (false :: x)
  | true :: x =>
      let ph := phaseOf spec hL_notP k x.length
      if ph.1 % 3 = 2 ∧ ph.2 = 0 ∧ x = natToUnary x.length then
        !(ly90DiagEval spec hL_notP k x)
      else false

/-- Uniform `O(n^2)` Cook reduction `OracleWordProg` reducing `ly90LangA` to `ly90LangB` via at
most one oracle query plus conditional negation at diagonal points. -/
def ly90CookProg (codeP : Nat) : OracleWordProg :=
  .branch .id
    (.const [false])
    (.query .id)
    (.branch (embedProg (.comp (.tail .id) (isDiagPointProg codeP)))
      (.const [false])
      (.const [false])
      (.branch (.query .id) (.const [true]) (.const [true]) (.const [false])))

/-- Uniform quadratic-time Cook reduction `ly90LangA ≤_T^{O(n^2)} ly90LangB`. -/
theorem ly90_np_cook_red_quad {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k : Nat) :
    ∃ C : Nat, CookRedIn (fun n => C * (n + 1) ^ 2)
      (ly90LangA spec hL_notP k) (ly90LangB spec hL_notP k) := by
  obtain ⟨codeP, hcodeP⟩ : ∃ codeP : Nat, decodeProg codeP = ly90PhaseProg spec.v spec.cw spec.kw k :=
    ⟨encodeProg _, decodeProg_encodeProg _⟩
  refine ⟨codeP + 1500, ly90CookProg codeP, fun z => ?_⟩
  set B := ly90LangB spec hL_notP k
  set A := ly90LangA spec hL_notP k
  have hlin := lin_le_sq (a := 1) (b := 20) (c := 150) (n := z.length) (by omega)
  have hsplit : (codeP + 1500) * (z.length + 1) ^ 2 =
      (codeP + 1350) * (z.length + 1) ^ 2 + 150 * (z.length + 1) ^ 2 := by
    simp only [Nat.add_mul]; omega
  cases z with
  | nil =>
      obtain ⟨s, _, hs⟩ := eoMono (B' := (codeP + 1500) * (0 + 1) ^ 2) (by omega)
        (eoBranchNil (eoId B []) (eoConst1 B false []))
      exact ⟨[false], s, hs, rfl⟩
  | cons b x =>
      cases b with
      | false =>
          obtain ⟨s, _, hs⟩ := eoMono (B' := (codeP + 1500) * ((false :: x).length + 1) ^ 2) (by omega)
            (eoBranchFalse (eoId B (false :: x)) (eoQuery (eoId B (false :: x))))
          refine ⟨[B (false :: x)], s, hs, ?_⟩
          dsimp only [A, B]; rw [ly90LangA]; cases ly90LangB spec hL_notP k (false :: x) <;> rfl
      | true =>
          have hcond := eoEmbed B (ewComp (ewTailCons (ewId (true :: x)))
            (evalWordProg_isDiagPointProg spec hL_notP k codeP hcodeP x))
          have hsq : (codeP + 1350) * (x.length + 1) ^ 2 ≤
              (codeP + 1350) * ((true :: x).length + 1) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp) 2)
          by_cases hdp : (phaseOf spec hL_notP k x.length).1 % 3 = 2 ∧
              (phaseOf spec hL_notP k x.length).2 = 0 ∧ x = natToUnary x.length
          · rw [decide_eq_true hdp] at hcond
            have hq := eoQuery (eoId B (true :: x))
            have hneg : EO B (.branch (.query .id) (.const [true]) (.const [true]) (.const [false]))
                (true :: x) [!(B (true :: x))] ((1 + (true :: x).length + 1) + 2 + 1) := by
              cases hB : B (true :: x) with
              | false =>
                  rw [hB] at hq
                  exact eoMono (by omega) (eoBranchFalse hq (eoConst1 B true (true :: x)))
              | true =>
                  rw [hB] at hq
                  exact eoMono (by omega) (eoBranchTrue hq (eoConst1 B false (true :: x)))
            obtain ⟨s, _, hs⟩ := eoMono (B' := (codeP + 1500) * ((true :: x).length + 1) ^ 2)
              (by omega) (eoBranchTrue (eoId B (true :: x)) (eoBranchTrue hcond hneg))
            refine ⟨[!(B (true :: x))], s, hs, ?_⟩
            dsimp only [A, B]; rw [ly90LangA, ly90LangB, ite_eq_left_of_eq_true _ _ (eq_true hdp)]
            cases ly90DiagEval spec hL_notP k x <;> rfl
          · rw [decide_eq_false hdp] at hcond
            obtain ⟨s, _, hs⟩ := eoMono (B' := (codeP + 1500) * ((true :: x).length + 1) ^ 2)
              (by omega) (eoBranchTrue (eoId B (true :: x))
                (eoBranchFalse hcond (eoConst1 B false (true :: x))))
            refine ⟨[false], s, hs, ?_⟩
            dsimp only [A]; rw [ly90LangA, ite_eq_right_of_eq_false _ _ (eq_false hdp)]; rfl

/-- Diagonalization against every `n^k + k`-time Karp reduction from `ly90LangA` to `ly90LangB`. -/
theorem ly90_np_no_karp {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k : Nat) :
    ¬ ManyOneRedIn (fun n => n ^ k + k)
      (ly90LangA spec hL_notP k) (ly90LangB spec hL_notP k) := by
  rintro ⟨p, hp⟩
  set e := encodeProg p
  set n_e := phaseStart spec hL_notP k (3 * e + 2)
  set x := natToUnary n_e
  obtain ⟨y, s, hs, hAB⟩ := hp (true :: x)
  have hxlen : x.length = n_e := natToUnary_length n_e
  have hph : phaseOf spec hL_notP k n_e = (3 * e + 2, 0) := by
    have hlt : n_e < phaseStart spec hL_notP k (3 * e + 2 + 1) :=
      phaseStart_strictMono spec hL_notP k (Nat.lt_succ_self _)
    have h := phaseOf_eq_of_bounds spec hL_notP k n_e (3 * e + 2) (le_refl _) hlt
    change phaseOf spec hL_notP k n_e = (3 * e + 2, n_e - n_e) at h
    rwa [Nat.sub_self] at h
  have hdp : (phaseOf spec hL_notP k x.length).1 % 3 = 2 ∧
      (phaseOf spec hL_notP k x.length).2 = 0 ∧ x = natToUnary x.length := by
    rw [hxlen, hph]; exact ⟨by omega, rfl, rfl⟩
  have hA_neg : ly90LangA spec hL_notP k (true :: x) = !(ly90LangB spec hL_notP k (true :: x)) := by
    rw [ly90LangA, ly90LangB, ite_eq_left_of_eq_true _ _ (eq_true hdp)]
  let evalY : Word → Bool
    | [] => false
    | false :: w' => if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then L w' else false
    | true :: w' => if w'.length < n_e then ly90DiagEval spec hL_notP k w' else false
  have hB_eq : ly90LangB spec hL_notP k (true :: x) = evalY y := by
    change ly90DiagEval spec hL_notP k x = evalY y
    rw [ly90DiagEval, ite_eq_left_of_eq_true _ _ (eq_true hdp), hxlen, hph]
    rw [show (3 * e + 2) / 3 = e by omega, decodeProg_encodeProg]
    have hs' : evalWordProg ((n_e + 1) ^ k + k) p (true :: x) = some (y, s) := by
      simpa only [List.length_cons, hxlen] using hs
    rw [hs']
  have hy_len : y.length ≤ (n_e + 1) + ((n_e + 1) ^ k + k) := by
    have h1 := evalWordProg_output_len_le hs
    have hs_le := evalWordProg_steps_le hs
    simp only [List.length_cons, hxlen] at h1 hs_le; omega
  have hgap := oddDiagPhase_gap_ge spec hL_notP k e
  change n_e + ((n_e + 1) ^ k + k) + 10 < phaseStart spec hL_notP k (3 * (e + 1)) at hgap
  have hy_lt : y.length < phaseStart spec hL_notP k (3 * (e + 1)) := by omega
  cases hy : y with
  | nil =>
      rw [hy] at hB_eq hAB; rw [hA_neg, hB_eq] at hAB
      simp [ly90LangB, evalY] at hAB
  | cons b w' =>
      cases b with
      | false =>
          rw [hy] at hB_eq hAB; rw [hA_neg, hB_eq] at hAB
          change (!(if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then L w' else false)) =
            (if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then L w' else false) at hAB
          cases hb : (if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then L w' else false) <;>
            simp [hb] at hAB
      | true =>
          rw [hy] at hB_eq hAB hy_lt
          change ly90LangB spec hL_notP k (true :: x) =
            (if w'.length < n_e then ly90DiagEval spec hL_notP k w' else false) at hB_eq
          by_cases hw_lt : w'.length < n_e
          · simp only [hw_lt, ↓reduceIte] at hB_eq
            rw [hA_neg, hB_eq] at hAB
            change (!(ly90DiagEval spec hL_notP k w')) = ly90DiagEval spec hL_notP k w' at hAB
            cases hb : ly90DiagEval spec hL_notP k w' <;> simp [hb] at hAB
          · by_cases hwx : w' = x
            · subst hwx; rw [hA_neg] at hAB
              cases hb : ly90LangB spec hL_notP k (true :: x) <;> simp [hb] at hAB
            · simp only [hw_lt, ↓reduceIte] at hB_eq
              have hBy_false : ly90LangB spec hL_notP k (true :: w') = false := by
                change ly90DiagEval spec hL_notP k w' = false
                rw [ly90DiagEval]
                split_ifs with hdp'
                · exfalso
                  have hsp := phaseOf_spec spec hL_notP k w'.length
                  have hps_eq : w'.length = phaseStart spec hL_notP k (phaseOf spec hL_notP k w'.length).1 := by
                    omega
                  have hs_lt : (phaseOf spec hL_notP k w'.length).1 < 3 * (e + 1) := by
                    by_contra hge
                    have := (phaseStart_strictMono spec hL_notP k).monotone
                      (show 3 * (e + 1) ≤ (phaseOf spec hL_notP k w'.length).1 by omega)
                    simp only [List.length_cons] at hy_lt; omega
                  have hs_ge : 3 * e + 2 ≤ (phaseOf spec hL_notP k w'.length).1 := by
                    by_contra hlt'
                    have := phaseStart_strictMono spec hL_notP k
                      (show (phaseOf spec hL_notP k w'.length).1 < 3 * e + 2 by omega)
                    change phaseStart spec hL_notP k (phaseOf spec hL_notP k w'.length).1 < n_e at this
                    omega
                  have hs_eq : (phaseOf spec hL_notP k w'.length).1 = 3 * e + 2 := by omega
                  have hw_len_eq : w'.length = n_e := by rw [hps_eq, hs_eq]
                  exact hwx (by rw [hdp'.2.2, hw_len_eq])
                · rfl
              rw [hA_neg, hB_eq, hBy_false] at hAB; cases hAB

/-- Neither `ly90LangA` nor `ly90LangB` lies in `InP` (any language agreeing with `L` on
`false :: z` throughout EVEN phases escapes `InP`). -/
theorem ly90_np_not_inP {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k : Nat) {F : Word → Bool}
    (hF : ∀ z : Word, (phaseOf spec hL_notP k z.length).1 % 3 = 0 → F (false :: z) = L z) :
    ¬ InP F := by
  rintro ⟨c, d, q, hq⟩
  set M := c + 2 * d + 4
  set q' := padIdProg M q
  set e := encodeProg q'
  have hMe : M ≤ e := encodeProg_padIdProg_ge M q
  obtain ⟨z₀, hz₀_ge, hz₀_lt, hz₀_dis⟩ := evenPhase_disagreement_witness spec hL_notP k e
  have hph : phaseOf spec hL_notP k z₀.length = (3 * e, z₀.length - phaseStart spec hL_notP k (3 * e)) :=
    phaseOf_eq_of_bounds spec hL_notP k z₀.length (3 * e) hz₀_ge hz₀_lt
  have heven : (phaseOf spec hL_notP k z₀.length).1 % 3 = 0 := by rw [hph]; omega
  obtain ⟨y, s, hs, htb⟩ := hq (false :: z₀)
  have hpad := evalWordProg_padIdProg M hs
  have hbound : c * ((false :: z₀).length + 1) ^ d + M ≤ (z₀.length + 2) ^ e := by
    simp only [List.length_cons]
    have h2c : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
    have h2d : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    have hlin : c + M ≤ 2 ^ (c + d + 4) := by
      have h1 : c + M ≤ 2 * (c + 1) + 2 * (d + 1) := by dsimp only [M]; omega
      have h2 : 2 * (c + 1) + 2 * (d + 1) ≤ 16 * ((c + 1) * (d + 1)) := by
        have hcp : c + 1 ≤ (c + 1) * (d + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
        have hdp : d + 1 ≤ (c + 1) * (d + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos c)
        omega
      have hpow : 16 * (2 ^ c * 2 ^ d) = 2 ^ (c + d + 4) := by
        rw [Nat.pow_add, Nat.pow_add, Nat.mul_comm (2 ^ c * 2 ^ d) (2 ^ 4)]
      exact le_trans (le_trans h1 h2) (hpow ▸ Nat.mul_le_mul_left 16 (Nat.mul_le_mul h2c h2d))
    have hpow_base : 2 ^ (c + d + 4) ≤ (z₀.length + 2) ^ (c + d + 4) :=
      Nat.pow_le_pow_left (by omega) _
    have hmul : (c + M) * (z₀.length + 2) ^ d ≤ (z₀.length + 2) ^ M := by
      calc (c + M) * (z₀.length + 2) ^ d
          ≤ (z₀.length + 2) ^ (c + d + 4) * (z₀.length + 2) ^ d :=
            Nat.mul_le_mul_right _ (le_trans hlin hpow_base)
        _ = (z₀.length + 2) ^ (c + d + 4 + d) := (Nat.pow_add _ _ _).symm
        _ = (z₀.length + 2) ^ M := by congr 1; dsimp only [M]; omega
    have hMe_pow : (z₀.length + 2) ^ M ≤ (z₀.length + 2) ^ e :=
      Nat.pow_le_pow_right (by omega) hMe
    have hdist : c * (z₀.length + 2) ^ d + M ≤ (c + M) * (z₀.length + 2) ^ d := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right M (Nat.one_le_pow _ _ (by omega))) _
    exact le_trans hdist (le_trans hmul hMe_pow)
  have hev : evalWordProg ((z₀.length + 2) ^ e) (decodeProg e) (false :: z₀) = some (y, s + M) := by
    rw [show decodeProg e = q' from decodeProg_encodeProg q']
    exact evalWordProg_mono hbound q' (false :: z₀) hpad
  exact hz₀_dis ⟨y, s + M, hev, htb.trans (hF z₀ heven)⟩

/-- Dispatch body for `ly90DiagStepProg` after computing `s2 = encPair cur simRes`. -/
def ly90DiagDispatchProg (codeP codeBrute : Nat) : WordProg :=
  .branch (.pairR .id)
    (.const [false, false])
    (.const [false, false])
    (.branch (.pairR (.tail (.pairR .id)))
      (.const [false, false])
      (.branch (.comp (.tail (.pairR (.tail (.pairR .id)))) (isEvenPhaseProg codeP))
        (.const [false, false])
        (.const [false, false])
        (.cons false (.pairR (.tail
          (.sim (.const (natToUnary codeBrute)) (.tail (.pairR (.tail (.pairR .id)))) (.pairL .id))))))
      (.branch (.comp (mkPairProg (.comp (.tail (.pairR (.tail (.pairR .id)))) toUnaryLenProg)
          (.pairL .id)) ltUnaryProg)
        (.const [false, false])
        (.const [false, false])
        (.cons true (.tail (.pairR (.tail (.pairR .id)))))))

/-- One tail-recursive step of `ly90DiagEvalProg`: operates on `true :: cur`, checking whether
`cur` is a diagonal point and either halting with `false :: [b]` or recursing to `true :: w'`
with `w'.length < cur.length`. -/
def ly90DiagStepProg (codeP codeBrute k : Nat) : WordProg :=
  .comp (mkPairProg (.tail .id) (.comp (.tail .id) (phaseInfoProg codeP)))
    (.branch (.pairR (.pairR .id))
      (.branch (.tail (.pairR (.pairL (.pairR .id))))
        (.const [false, false])
        (.const [false, false])
        (.branch (.comp (.pairL .id) allTrueProg)
          (.const [false, false])
          (.const [false, false])
          (.comp (mkPairProg (.pairL .id)
              (.sim (.pairL (.pairL (.pairR .id))) (.cons true (.pairL .id))
                (.append (.comp (.cons true (.pairL .id)) (powUnaryProg k)) (.const (natToUnary k)))))
            (ly90DiagDispatchProg codeP codeBrute))))
      (.const [false, false])
      (.const [false, false]))

/-- Total polynomial-time `WordProg` computing `[ly90DiagEval spec hL_notP k x]` on every `x`. -/
def ly90DiagEvalProg (codeP codeBrute k : Nat) : WordProg :=
  .comp (.cons true .id) (.tail (.iter (ly90DiagStepProg codeP codeBrute k)))

private noncomputable def ly90DiagDispatchOut {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k n_e : Nat) : Word → Word
  | true :: rest =>
      match pairRight rest with
      | [] => [false, false]
      | false :: w' =>
          if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then [false, L w'] else [false, false]
      | true :: w' =>
          if w'.length < n_e then true :: w' else [false, false]
  | _ => [false, false]

private theorem evalWordProg_ly90DiagDispatch {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k codeP codeBrute : Nat) (hk : 1 ≤ k)
    (hcodeP : decodeProg codeP = ly90PhaseProg spec.v spec.cw spec.kw k)
    (hcodeB : decodeProg codeBrute = bruteDecideProg spec.v spec.cw spec.kw) :
    ∃ Cd : Nat, 1 ≤ Cd ∧ ∀ (e : Nat) (simRes : Word),
      let n_e := phaseStart spec hL_notP k (3 * e + 2)
      let cur := natToUnary n_e
      (simRes = [false] ∨ ∃ ts y, ts ≤ (n_e + 1) ^ k + k ∧
        evalWordProg ((n_e + 1) ^ k + k) (decodeProg e) (true :: cur) = some (y, ts) ∧
        simRes = true :: encPair (unary ts) y) →
      EW (ly90DiagDispatchProg codeP codeBrute) (encPair cur simRes)
        (ly90DiagDispatchOut spec hL_notP k n_e simRes)
        (Cd * (n_e + 1) ^ (2 * k + 2)) := by
  set Cd := (codeP + 1400) * (k + 4) ^ 2 + codeBrute + 2000
  refine ⟨Cd, by omega, fun e simRes => ?_⟩
  intro n_e cur hsim
  set s2 := encPair cur simRes
  set P := (n_e + 1) ^ k
  set Q := (n_e + 1) ^ (2 * k + 2)
  have h1P : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have h1Q : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have hne_P : n_e + 1 ≤ P := Nat.le_self_pow (by omega : k ≠ 0) _
  have hPQ : P ≤ Q := Nat.pow_le_pow_right (by omega) (by omega)
  have h2kQ : (n_e + 1) ^ (2 * k) ≤ Q := Nat.pow_le_pow_right (by omega) (by omega)
  have hs2_len : s2.length ≤ 4 * P + 4 * k + 4 * n_e + 12 := by
    have hsim_len : simRes.length ≤ 4 * P + 4 * k + 2 * n_e + 10 := by
      rcases hsim with rfl | ⟨ts, y, hts, hy, rfl⟩
      · simp
      · have hy_len := evalWordProg_output_len_le hy
        simp only [List.length_cons, encPair_length, unary_length, cur, natToUnary_length] at hy_len ⊢
        omega
    simp only [s2, encPair_length, cur, natToUnary_length]; omega
  have hs2_big : s2.length ≤ 10 * (k + 4) * P := by
    have hkP : 4 * k + 12 ≤ 4 * (k + 4) * P :=
      le_trans (by omega : 4 * k + 12 ≤ 4 * (k + 4)) (Nat.le_mul_of_pos_right _ h1P)
    have h10 : 8 * P + 4 * (k + 4) * P ≤ 10 * (k + 4) * P := by
      have : 8 + 4 * (k + 4) ≤ 10 * (k + 4) := by omega
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right P this
    omega
  have hCd_eq : Cd * Q = (codeP + 1400) * (k + 4) ^ 2 * Q + codeBrute * Q + 2000 * Q := by
    dsimp only [Cd]; simp only [Nat.add_mul]
  have hCd_ge : 120 * (k + 4) ^ 2 * Q + 40 * (k + 4) ^ 2 * Q + 15 * (k + 4) ^ 2 * Q ≤ Cd * Q := by
    have h1 : (120 + 40 + 15) * (k + 4) ^ 2 ≤ (codeP + 1400) * (k + 4) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    have := Nat.mul_le_mul_right Q h1; omega
  have hpL := ewPairL (ewId s2)
  have hpR := ewPairR (ewId s2)
  have hcf := ewConst2 false false s2
  have hsmall : ∀ a b : Nat, 10 * a + b ≤ 4 * 120 → a * s2.length + b ≤ 120 * (k + 4) ^ 2 * Q := by
    intro a b hab
    refine lin_mul_pow_le ?_ hPQ h1Q hab
    rw [Nat.mul_comm 10 a, Nat.mul_assoc a 10, Nat.mul_assoc a]
    exact Nat.mul_le_mul_left a hs2_big
  rcases hsim with rfl | ⟨ts, y, hts, hy, rfl⟩
  · have h4 := hsmall 1 10 (by omega)
    dsimp only [s2] at h4
    exact ewMono (by omega) (ewBranchFalse hpR hcf)
  · set rest := encPair (unary ts) y
    have hsr : (encPair cur (true :: rest)).length = s2.length := rfl
    have hrest_len : rest.length ≤ s2.length := by
      simp only [s2, rest, encPair_length, List.length_cons]; omega
    have htl := ewTailCons hpR
    have hy_ev := ewPairR htl
    have hy_len : y.length ≤ (n_e + 1) + (P + k) := by
      have h1 := evalWordProg_output_len_le hy
      simp only [List.length_cons, cur, natToUnary_length] at h1; omega
    cases hyc : y with
    | nil =>
        rw [hyc] at hy_ev
        have hout : ly90DiagDispatchOut spec hL_notP k n_e (true :: rest) = [false, false] := by
          simp only [ly90DiagDispatchOut, rest, pairRight_encPair, hyc]
        rw [hout]
        have h4 := hsmall 3 20 (by omega)
        have hre : (encPair (unary ts) []).length = rest.length := by dsimp only [rest]; rw [hyc]
        exact ewMono (by omega) (ewBranchTrue hpR (ewBranchNil hy_ev hcf))
    | cons b w' =>
        rw [hyc] at hy_ev hy_len
        have hre : (encPair (unary ts) (b :: w')).length = rest.length := by dsimp only [rest]; rw [hyc]
        have hw'_ev := ewTailCons hy_ev
        have hw'_le : w'.length + 1 ≤ (k + 2) * P := by
          simp only [List.length_cons] at hy_len
          have hkP : k ≤ k * P := Nat.le_mul_of_pos_right k h1P
          have h2 : 2 * P + k * P = (k + 2) * P := by rw [← Nat.add_mul, Nat.add_comm]
          omega
        have hw'_sq : (w'.length + 1) ^ 2 ≤ (k + 2) ^ 2 * Q := by
          calc (w'.length + 1) ^ 2 ≤ ((k + 2) * P) ^ 2 := Nat.pow_le_pow_left hw'_le 2
            _ = (k + 2) ^ 2 * P ^ 2 := Nat.mul_pow _ _ 2
            _ = (k + 2) ^ 2 * (n_e + 1) ^ (2 * k) := by
                dsimp only [P]; rw [← Nat.pow_mul, Nat.mul_comm k 2]
            _ ≤ (k + 2) ^ 2 * Q := Nat.mul_le_mul_left _ h2kQ
        have hP_le : (codeP + 1250) * (k + 2) ^ 2 * Q + 150 * (k + 4) ^ 2 * Q ≤
            (codeP + 1400) * (k + 4) ^ 2 * Q := by
          have h1 : (codeP + 1250) * (k + 2) ^ 2 ≤ (codeP + 1250) * (k + 4) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
          have h2 := Nat.mul_le_mul_right Q h1
          have h3 : (codeP + 1400) * (k + 4) ^ 2 * Q =
              (codeP + 1250) * (k + 4) ^ 2 * Q + 150 * (k + 4) ^ 2 * Q := by
            rw [show codeP + 1400 = (codeP + 1250) + 150 by omega, Nat.add_mul, Nat.add_mul]
          omega
        have h120_150 : 120 * (k + 4) ^ 2 * Q ≤ 150 * (k + 4) ^ 2 * Q :=
          Nat.mul_le_mul_right Q (Nat.mul_le_mul_right _ (by omega))
        cases b with
        | false =>
            have hcond := ewComp hw'_ev (evalWordProg_isEvenPhaseProg spec hL_notP k codeP hcodeP w')
            have hcp : (codeP + 1250) * (w'.length + 1) ^ 2 ≤ (codeP + 1250) * (k + 2) ^ 2 * Q := by
              rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hw'_sq
            have hout : ly90DiagDispatchOut spec hL_notP k n_e (true :: rest) =
                (if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then [false, L w'] else [false, false]) := by
              simp only [ly90DiagDispatchOut, rest, pairRight_encPair, hyc]
            rw [hout]
            by_cases hev_w : (phaseOf spec hL_notP k w'.length).1 % 3 = 0
            · rw [decide_eq_true hev_w] at hcond; simp only [hev_w, ↓reduceIte]
              have hgap := oddDiagPhase_gap_ge spec hL_notP k e
              change n_e + (P + k) + 10 < phaseStart spec hL_notP k (3 * (e + 1)) at hgap
              have hw'_gap : w'.length < phaseStart spec hL_notP k (3 * (e + 1)) := by
                simp only [List.length_cons] at hy_len; omega
              have hw'_lt_b : w'.length < phaseStart spec hL_notP k (3 * e + 1) := by
                have hsp := phaseOf_spec spec hL_notP k w'.length
                have hs_lt : (phaseOf spec hL_notP k w'.length).1 < 3 * (e + 1) := by
                  by_contra hge
                  have := (phaseStart_strictMono spec hL_notP k).monotone
                    (show 3 * (e + 1) ≤ (phaseOf spec hL_notP k w'.length).1 by omega)
                  omega
                exact lt_of_lt_of_le hsp.2.1 ((phaseStart_strictMono spec hL_notP k).monotone (by omega))
              obtain ⟨tb, htb⟩ := oddWaitPhase_brute_halts spec hL_notP k e hw'_lt_b
              have htb_le : tb ≤ n_e := evalWordProg_steps_le htb
              have hcB := ewConst (natToUnary codeBrute) s2
              have hsimB := ewSimSome hcB hw'_ev hpL (e := codeBrute) (bud := n_e)
                (by simpa only [hcodeB] using htb)
                (F := (codeBrute + 1) + (s2.length + rest.length + 5) + (s2.length + 2) + 2 * n_e + 10)
                (by dsimp only [s2, rest]; rw [hyc]; simp only [natToUnary_length, List.length_singleton]; omega)
              have hconsB := ewCons false (ewPairR (ewTailCons hsimB))
              have hB_le : codeBrute ≤ codeBrute * Q := Nat.le_mul_of_pos_right _ h1Q
              have hne_s2 : n_e ≤ s2.length := by simp only [s2, cur, encPair_length, natToUnary_length]; omega
              have hsm := hsmall 12 60 (by omega)
              have hlen_p : (encPair (unary tb) [L w']).length = 2 * tb + 4 := by
                simp only [encPair_length, unary_length, List.length_singleton]; omega
              refine ewMono ?_ (ewBranchTrue hpR (ewBranchFalse hy_ev (ewBranchTrue hcond hconsB)))
              simp only [natToUnary_length, hlen_p] at *; omega
            · rw [decide_eq_false hev_w] at hcond; simp only [hev_w, ↓reduceIte]
              have hsm := hsmall 6 30 (by omega)
              exact ewMono (by omega) (ewBranchTrue hpR (ewBranchFalse hy_ev (ewBranchFalse hcond hcf)))
        | true =>
            have htuW : EW toUnaryLenProg w' (natToUnary w'.length) (2 * w'.length + 5) :=
              ⟨2 * w'.length + 5, le_refl _, evalWordProg_toUnaryLenProg w' (le_refl _)⟩
            have hlt : EW ltUnaryProg (encPair (natToUnary w'.length) cur)
                [decide (w'.length < n_e)] (40 * (w'.length + 1) * (w'.length + n_e + 2)) :=
              evalWordProg_ltUnaryProg w'.length n_e (le_refl _)
            have hcond := ewComp (ewMkPair (ewComp hw'_ev htuW) hpL) hlt
            have hlt_le : 40 * (w'.length + 1) * (w'.length + n_e + 2) ≤ 40 * (k + 4) ^ 2 * Q := by
              have h1 : w'.length + n_e + 2 ≤ (k + 3) * P := by
                have : (k + 2) * P + P = (k + 3) * P := (Nat.succ_mul (k + 2) P).symm
                omega
              have h2 := Nat.mul_le_mul hw'_le h1
              have h3 : ((k + 2) * P) * ((k + 3) * P) = (k + 2) * (k + 3) * (n_e + 1) ^ (2 * k) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm P, ← Nat.mul_assoc, ← Nat.pow_two,
                  ← Nat.pow_mul, Nat.mul_comm k 2]
              have h4 : (k + 2) * (k + 3) ≤ (k + 4) ^ 2 := by
                rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
              calc 40 * (w'.length + 1) * (w'.length + n_e + 2)
                  = 40 * ((w'.length + 1) * (w'.length + n_e + 2)) := Nat.mul_assoc ..
                _ ≤ 40 * ((k + 2) * (k + 3) * (n_e + 1) ^ (2 * k)) := h3 ▸ Nat.mul_le_mul_left 40 h2
                _ = 40 * ((k + 2) * (k + 3)) * (n_e + 1) ^ (2 * k) := (Nat.mul_assoc ..).symm
                _ ≤ 40 * (k + 4) ^ 2 * Q := Nat.mul_le_mul (Nat.mul_le_mul_left 40 h4) h2kQ
            have hsm1 := hsmall 14 80 (by omega)
            have hw_q : 9 * w'.length + n_e ≤ 15 * (k + 4) ^ 2 * Q := by
              have : 9 * w'.length + n_e ≤ 10 * (k + 4) * P := by
                have h9 : 9 * ((k + 2) * P) + P ≤ 10 * (k + 4) * P := by
                  rw [← Nat.mul_assoc, ← Nat.succ_mul]
                  exact Nat.mul_le_mul_right P (by omega)
                omega
              exact le_trans (Nat.le_add_right _ 0) (lin_mul_pow_le this hPQ h1Q (by omega))
            have hout : ly90DiagDispatchOut spec hL_notP k n_e (true :: rest) =
                (if w'.length < n_e then true :: w' else [false, false]) := by
              simp only [ly90DiagDispatchOut, rest, pairRight_encPair, hyc]
            rw [hout]
            by_cases hw_lt : w'.length < n_e
            · rw [decide_eq_true hw_lt] at hcond; simp only [hw_lt, ↓reduceIte]
              refine ewMono ?_ (ewBranchTrue hpR (ewBranchTrue hy_ev (ewBranchTrue hcond (ewCons true hw'_ev))))
              simp only [natToUnary_length, cur] at *; omega
            · rw [decide_eq_false hw_lt] at hcond; simp only [hw_lt, ↓reduceIte]
              refine ewMono ?_ (ewBranchTrue hpR (ewBranchTrue hy_ev (ewBranchFalse hcond hcf)))
              simp only [natToUnary_length, cur] at *; omega

private theorem evalWordProg_ly90DiagStep {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k codeP codeBrute : Nat) (hk : 1 ≤ k)
    (hcodeP : decodeProg codeP = ly90PhaseProg spec.v spec.cw spec.kw k)
    (hcodeB : decodeProg codeBrute = bruteDecideProg spec.v spec.cw spec.kw) :
    ∃ Cs : Nat, 1 ≤ Cs ∧ ∀ (cur : Word),
      EW (ly90DiagStepProg codeP codeBrute k) (true :: cur)
        (let ph := phaseOf spec hL_notP k cur.length
          if ph.1 % 3 = 2 ∧ ph.2 = 0 ∧ cur = natToUnary cur.length then
            match evalWordProg ((cur.length + 1) ^ k + k) (decodeProg (ph.1 / 3)) (true :: cur) with
            | none => [false, false]
            | some (y, _) =>
                match y with
                | [] => [false, false]
                | false :: w' =>
                    if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then [false, L w']
                    else [false, false]
                | true :: w' =>
                    if w'.length < cur.length then true :: w' else [false, false]
          else [false, false])
        (Cs * (cur.length + 1) ^ (2 * k + 4)) := by
  obtain ⟨Cp, hCp1, hCp⟩ := evalWordProg_powUnaryProg k
  obtain ⟨Cd, hCd1, hCd⟩ := evalWordProg_ly90DiagDispatch spec hL_notP k codeP codeBrute hk hcodeP hcodeB
  set Cs := codeP + Cp * 2 ^ (k + 2) + Cd + 20 * k + 2200
  refine ⟨Cs, by omega, fun cur => ?_⟩
  set res := phaseOf spec hL_notP k cur.length
  set Q := (cur.length + 1) ^ (2 * k + 4)
  have hspec := phaseOf_spec spec hL_notP k cur.length
  have hs_le : res.1 ≤ cur.length := le_trans (le_phaseStart spec hL_notP k res.1) hspec.1
  have hrem_le : res.2 ≤ cur.length := by rw [hspec.2.2]; omega
  set inner := encPair (natToUnary (res.1 / 3)) (natToUnary (res.1 % 3))
  set info := encPair inner (natToUnary res.2)
  set st := encPair cur info
  have hinner_len : inner.length ≤ 2 * cur.length + 4 := by
    simp only [inner, encPair_length, natToUnary_length]; have := Nat.div_le_self res.1 3; omega
  have hinfo_len : info.length ≤ 5 * cur.length + 10 := by
    simp only [info, encPair_length, natToUnary_length]; omega
  have hst_len : st.length ≤ 7 * cur.length + 12 := by simp only [st, encPair_length]; omega
  have h1Q : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have h2Q : (cur.length + 1) ^ 2 ≤ Q := Nat.pow_le_pow_right (by omega) (by omega)
  have hkQ : (cur.length + 1) ^ k ≤ Q := Nat.pow_le_pow_right (by omega) (by omega)
  have hk2Q : (cur.length + 1) ^ (k + 2) ≤ Q := Nat.pow_le_pow_right (by omega) (by omega)
  have h2k2Q : (cur.length + 1) ^ (2 * k + 2) ≤ Q := Nat.pow_le_pow_right (by omega) (by omega)
  have hCs_eq : Cs * Q =
      codeP * Q + Cp * 2 ^ (k + 2) * Q + Cd * Q + 20 * k * Q + 2200 * Q := by
    dsimp only [Cs]; simp only [Nat.add_mul]
  have htl := ewTailCons (ewId (true :: cur))
  have hpre := ewMkPair htl (ewComp htl (evalWordProg_phaseInfoProg spec hL_notP k codeP hcodeP cur))
  have hpL := ewPairL (ewId st)
  have hpR := ewPairR (ewId st)
  have hrem := ewPairR hpR
  have hcf := ewConst2 false false st
  have hcp_le : (codeP + 1200) * (cur.length + 1) ^ 2 ≤ codeP * Q + 1200 * Q := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_left _ h2Q
  have hdiv : res.1 / 3 ≤ cur.length := le_trans (Nat.div_le_self _ 3) hs_le
  have hst_big : 14 * (7 * cur.length + 12) + 6 * (5 * cur.length + 10) +
      3 * (2 * cur.length + 4) + 25 * cur.length + 150 ≤ 900 * Q :=
    le_trans (by omega) (le_trans (lin_le_sq (a := 160) (b := 400) (c := 900) (n := cur.length) (by omega))
      (Nat.mul_le_mul_left 900 h2Q))
  dsimp only
  cases hrem_c : res.2 with
  | succ r' =>
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; rw [hrem_c] at hrem
      have hrem1 : EW _ st (true :: natToUnary r') _ := hrem
      refine ewMono ?_ (ewComp hpre (ewBranchTrue hrem1 hcf))
      dsimp only [st, info, inner, res] at hs_le hrem_le hdiv hrem_c ⊢
      simp only [encPair_length, natToUnary_length]; omega
  | zero =>
      rw [hrem_c] at hrem
      have hrem0 : EW _ st [] _ := hrem
      have hdm := ewPairL hpR
      have htrm := ewTail (ewPairR hdm)
      have hmod : res.1 % 3 = 0 ∨ res.1 % 3 = 1 ∨ res.1 % 3 = 2 := by omega
      rcases hmod with h0 | h1m | h2m
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; rw [h0] at htrm
        have htrm0 : EW _ st [] _ := htrm
        refine ewMono ?_ (ewComp hpre (ewBranchNil hrem0 (ewBranchNil htrm0 hcf)))
        dsimp only [st, info, inner, res] at hs_le hrem_le hdiv hrem_c h0 ⊢
        simp only [encPair_length, natToUnary_length]; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; rw [h1m] at htrm
        have htrm0 : EW _ st [] _ := htrm
        refine ewMono ?_ (ewComp hpre (ewBranchNil hrem0 (ewBranchNil htrm0 hcf)))
        dsimp only [st, info, inner, res] at hs_le hrem_le hdiv hrem_c h1m ⊢
        simp only [encPair_length, natToUnary_length]; omega
      · rw [h2m] at htrm
        have htrm1 : EW _ st (true :: []) _ := htrm
        have ha : EW allTrueProg cur [decide (cur = natToUnary cur.length)] (3 * cur.length + 5) :=
          evalWordProg_allTrueProg cur (le_refl _)
        have hca := ewComp hpL ha
        by_cases hall : cur = natToUnary cur.length
        · rw [decide_eq_true hall] at hca
          have hdp : res.1 % 3 = 2 ∧ 0 = 0 ∧ cur = natToUnary cur.length := ⟨h2m, rfl, hall⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hdp)]
          set e := res.1 / 3
          have hs_eq : res.1 = 3 * e + 2 := by omega
          have hlen_eq : cur.length = phaseStart spec hL_notP k (3 * e + 2) := by
            have h1 := hspec.1; have h2 := hspec.2.2
            dsimp only [res] at hs_eq hrem_c; rw [hrem_c] at h2; rw [← hs_eq]; omega
          have he_ev := ewPairL hdm
          have hcur1 := ewCons true hpL
          have hcur1_u : true :: cur = natToUnary (cur.length + 1) := by
            conv_lhs => rw [hall]
            rfl
          have hpw : EW (powUnaryProg k) (true :: cur) (natToUnary ((cur.length + 1) ^ k))
              (Cp * (cur.length + 2) ^ (k + 2)) := by
            rw [hcur1_u]; exact hCp (cur.length + 1) _ (le_refl _)
          have hbud := ewAppend (ewComp hcur1 hpw) (ewConst (natToUnary k) st)
          have hrep : natToUnary ((cur.length + 1) ^ k) ++ natToUnary k =
              natToUnary ((cur.length + 1) ^ k + k) := (List.replicate_add _ _ true).symm
          rw [hrep] at hbud
          have hCp_le : Cp * (cur.length + 2) ^ (k + 2) ≤ Cp * 2 ^ (k + 2) * Q := by
            have hpow2k : (cur.length + 2) ^ (k + 2) ≤ 2 ^ (k + 2) * (cur.length + 1) ^ (k + 2) := by
              rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) _
            calc Cp * (cur.length + 2) ^ (k + 2)
                ≤ Cp * (2 ^ (k + 2) * (cur.length + 1) ^ (k + 2)) := Nat.mul_le_mul_left _ hpow2k
              _ = Cp * 2 ^ (k + 2) * (cur.length + 1) ^ (k + 2) := (Nat.mul_assoc ..).symm
              _ ≤ Cp * 2 ^ (k + 2) * Q := Nat.mul_le_mul_left _ hk2Q
          have hCd_le : Cd * (cur.length + 1) ^ (2 * k + 2) ≤ Cd * Q := Nat.mul_le_mul_left Cd h2k2Q
          have hkQ_mul : 10 * k ≤ 20 * k * Q :=
            le_trans (by omega : 10 * k ≤ 20 * k) (Nat.le_mul_of_pos_right _ h1Q)
          set Fsim := (st.length + 2 + info.length + 1 + inner.length + 1) +
            (st.length + 2 + 1) +
            ((st.length + 2 + 1 + Cp * (cur.length + 2) ^ (k + 2)) + ((natToUnary k).length + 1) +
              (natToUnary ((cur.length + 1) ^ k)).length + (natToUnary k).length + 1) +
            4 * (cur.length + 1) ^ k + 4 * k + 2 * cur.length + 10
          have hsim_run : ∃ simRes,
              ((simRes = [false] ∧
                  evalWordProg ((cur.length + 1) ^ k + k) (decodeProg e) (true :: cur) = none) ∨
                ∃ ts y, ts ≤ (cur.length + 1) ^ k + k ∧
                  evalWordProg ((cur.length + 1) ^ k + k) (decodeProg e) (true :: cur) = some (y, ts) ∧
                  simRes = true :: encPair (unary ts) y) ∧
              simRes.length ≤ 4 * (cur.length + 1) ^ k + 4 * k + 2 * cur.length + 10 ∧
              EW (.sim (.pairL (.pairL (.pairR .id))) (.cons true (.pairL .id))
                (.append (.comp (.cons true (.pairL .id)) (powUnaryProg k)) (.const (natToUnary k))))
                st simRes Fsim := by
            cases hs_ev : evalWordProg ((cur.length + 1) ^ k + k) (decodeProg e) (true :: cur) with
            | none =>
                exact ⟨[false], Or.inl ⟨rfl, rfl⟩, by simp,
                  ewMono (by dsimp only [Fsim, st, info, inner]; omega) (ewSimNone he_ev hcur1 hbud hs_ev)⟩
            | some r =>
                rcases r with ⟨y, ts⟩
                have hts_le := evalWordProg_steps_le hs_ev
                have hy_len := evalWordProg_output_len_le hs_ev
                simp only [List.length_cons] at hy_len
                refine ⟨true :: encPair (unary ts) y, Or.inr ⟨ts, y, hts_le, rfl, rfl⟩,
                  by simp only [List.length_cons, encPair_length, unary_length]; omega,
                  ewSimSome he_ev hcur1 hbud hs_ev (by dsimp only [Fsim, st, info, inner]; omega)⟩
          obtain ⟨simRes, hsim_spec, hsim_len, hsim_ev⟩ := hsim_run
          have hsim_spec' : simRes = [false] ∨ ∃ ts y,
              ts ≤ (phaseStart spec hL_notP k (3 * e + 2) + 1) ^ k + k ∧
              evalWordProg ((phaseStart spec hL_notP k (3 * e + 2) + 1) ^ k + k)
                (decodeProg e) (true :: natToUnary (phaseStart spec hL_notP k (3 * e + 2))) =
                some (y, ts) ∧ simRes = true :: encPair (unary ts) y := by
            rw [← hlen_eq, ← hall]; exact hsim_spec.imp (fun h => h.1) id
          have hdisp := hCd e simRes hsim_spec'
          rw [← hlen_eq, ← hall] at hdisp
          have hcomp2 := ewComp (ewMkPair hpL hsim_ev) hdisp
          have hmatch_eq : ly90DiagDispatchOut spec hL_notP k cur.length simRes =
              match evalWordProg ((cur.length + 1) ^ k + k) (decodeProg e) (true :: cur) with
              | none => [false, false]
              | some (y, _) =>
                  match y with
                  | [] => [false, false]
                  | false :: w' =>
                      if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then [false, L w']
                      else [false, false]
                  | true :: w' =>
                      if w'.length < cur.length then true :: w' else [false, false] := by
            rcases hsim_spec with ⟨rfl, hnone⟩ | ⟨ts, y, _, hy, rfl⟩
            · rw [hnone]; rfl
            · rw [hy]; simp only [ly90DiagDispatchOut, pairRight_encPair]
          rw [hmatch_eq] at hcomp2
          refine ewMono ?_ (ewComp hpre (ewBranchNil hrem0 (ewBranchTrue htrm1
            (ewBranchTrue hca hcomp2))))
          dsimp only [Fsim, st, info, inner]
          simp only [encPair_length, natToUnary_length] at *; omega
        · rw [decide_eq_false hall] at hca
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hall h.2.2))]
          refine ewMono ?_ (ewComp hpre (ewBranchNil hrem0 (ewBranchTrue htrm1 (ewBranchFalse hca hcf))))
          dsimp only [st, info, inner, res] at hs_le hrem_le hdiv hrem_c h2m ⊢
          simp only [encPair_length, natToUnary_length]; omega

private theorem evalWordProg_ly90DiagEvalProg {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k codeP codeBrute : Nat) (hk : 1 ≤ k)
    (hcodeP : decodeProg codeP = ly90PhaseProg spec.v spec.cw spec.kw k)
    (hcodeB : decodeProg codeBrute = bruteDecideProg spec.v spec.cw spec.kw) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ (x : Word),
      EW (ly90DiagEvalProg codeP codeBrute k) x
        [ly90DiagEval spec hL_notP k x] (C * (x.length + 1) ^ (2 * k + 5)) := by
  obtain ⟨Cs, hCs1, hstep⟩ := evalWordProg_ly90DiagStep spec hL_notP k codeP codeBrute hk hcodeP hcodeB
  refine ⟨Cs + 20, by omega, fun x => ?_⟩
  have hloop : ∀ (n : Nat) (cur : Word), cur.length ≤ n →
      EW (.iter (ly90DiagStepProg codeP codeBrute k)) (true :: cur)
        [false, ly90DiagEval spec hL_notP k cur]
        ((n + 1) * (Cs * (n + 1) ^ (2 * k + 4) + 4) + 4) := by
    intro n
    induction n with
    | zero =>
        intro cur hlen
        have h1 := hstep cur
        have hcur_eq : (let ph := phaseOf spec hL_notP k cur.length
            if ph.1 % 3 = 2 ∧ ph.2 = 0 ∧ cur = natToUnary cur.length then
              match evalWordProg ((cur.length + 1) ^ k + k) (decodeProg (ph.1 / 3)) (true :: cur) with
              | none => [false, false]
              | some (y, _) =>
                  match y with
                  | [] => [false, false]
                  | false :: w' =>
                      if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then [false, L w']
                      else [false, false]
                  | true :: w' =>
                      if w'.length < cur.length then true :: w' else [false, false]
            else [false, false]) = [false, ly90DiagEval spec hL_notP k cur] := by
          rw [ly90DiagEval]; dsimp only
          split_ifs with hdp
          · cases evalWordProg ((cur.length + 1) ^ k + k)
              (decodeProg ((phaseOf spec hL_notP k cur.length).1 / 3)) (true :: cur) with
            | none => rfl
            | some r =>
                rcases r with ⟨y, _⟩
                cases y with
                | nil => rfl
                | cons b w' =>
                    cases b with
                    | false => dsimp only; split_ifs <;> rfl
                    | true => dsimp only; simp only [show ¬ w'.length < cur.length by omega, ↓reduceIte]
          · rfl
        rw [hcur_eq] at h1
        have hpow : Cs * (cur.length + 1) ^ (2 * k + 4) ≤ Cs * (0 + 1) ^ (2 * k + 4) :=
          Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left (by omega) _)
        rw [Nat.one_mul]
        exact ewMono (by omega) (ewIterTrue h1 (ewIterFalse _ _))
    | succ n' ih =>
        intro cur hlen
        set B := Cs * (n' + 1 + 1) ^ (2 * k + 4) + 4
        have hB_prev : Cs * (n' + 1) ^ (2 * k + 4) + 4 ≤ B :=
          Nat.add_le_add_right (Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left (by omega) _)) 4
        have hmul : (n' + 1 + 1) * B = (n' + 1) * B + B := Nat.succ_mul ..
        have hcur_pow : Cs * (cur.length + 1) ^ (2 * k + 4) ≤ Cs * (n' + 1 + 1) ^ (2 * k + 4) :=
          Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left (by omega) _)
        have h1 := hstep cur
        have hdone : ∀ b : Bool,
            EW (ly90DiagStepProg codeP codeBrute k) (true :: cur) [false, b]
              (Cs * (cur.length + 1) ^ (2 * k + 4)) →
            b = ly90DiagEval spec hL_notP k cur →
            EW (.iter (ly90DiagStepProg codeP codeBrute k)) (true :: cur)
              [false, ly90DiagEval spec hL_notP k cur] ((n' + 1 + 1) * B + 4) := by
          intro b h1b hb_eq; rw [hb_eq] at h1b
          have hgeB : B ≤ (n' + 1 + 1) * B := Nat.le_mul_of_pos_left B (by omega)
          exact ewMono (by dsimp only [B] at *; omega) (ewIterTrue h1b (ewIterFalse _ _))
        dsimp only at h1
        by_cases hdp : (phaseOf spec hL_notP k cur.length).1 % 3 = 2 ∧
            (phaseOf spec hL_notP k cur.length).2 = 0 ∧ cur = natToUnary cur.length
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hdp)] at h1
          cases hsim : evalWordProg ((cur.length + 1) ^ k + k)
              (decodeProg ((phaseOf spec hL_notP k cur.length).1 / 3)) (true :: cur) with
          | none =>
              rw [hsim] at h1
              exact hdone false h1 (by rw [ly90DiagEval, ite_eq_left_of_eq_true _ _ (eq_true hdp), hsim])
          | some r =>
              rcases r with ⟨y, _⟩; rw [hsim] at h1; dsimp only at h1
              cases hy : y with
              | nil =>
                  rw [hy] at h1
                  exact hdone false h1 (by
                    rw [ly90DiagEval, ite_eq_left_of_eq_true _ _ (eq_true hdp), hsim, hy])
              | cons b w' =>
                  rw [hy] at h1
                  cases b with
                  | false =>
                      dsimp only at h1
                      exact hdone (if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then L w' else false)
                        (by split_ifs at h1 ⊢ <;> exact h1)
                        (by rw [ly90DiagEval, ite_eq_left_of_eq_true _ _ (eq_true hdp), hsim, hy])
                  | true =>
                      dsimp only at h1
                      by_cases hwlt : w'.length < cur.length
                      · rw [ite_eq_left_of_eq_true _ _ (eq_true hwlt)] at h1
                        have h2 := ih w' (by omega)
                        have hval : ly90DiagEval spec hL_notP k w' = ly90DiagEval spec hL_notP k cur := by
                          conv_rhs => rw [ly90DiagEval]
                          rw [ite_eq_left_of_eq_true _ _ (eq_true hdp), hsim, hy]
                          simp only [hwlt, ↓reduceIte]
                        rw [hval] at h2
                        have hle2 := Nat.mul_le_mul_left (n' + 1) hB_prev
                        exact ewMono (by rw [hmul]; dsimp only [B] at *; omega) (ewIterTrue h1 h2)
                      · rw [ite_eq_right_of_eq_false _ _ (eq_false hwlt)] at h1
                        exact hdone false h1 (by
                          rw [ly90DiagEval, ite_eq_left_of_eq_true _ _ (eq_true hdp), hsim, hy]
                          simp only [hwlt, ↓reduceIte])
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hdp)] at h1
          exact hdone false h1 (by rw [ly90DiagEval, ite_eq_right_of_eq_false _ _ (eq_false hdp)])
  have hB_tot : 2 + ((x.length + 1) * (Cs * (x.length + 1) ^ (2 * k + 4) + 4) + 4 + 1) ≤
      (Cs + 20) * (x.length + 1) ^ (2 * k + 5) := by
    have hpow : (x.length + 1) * (x.length + 1) ^ (2 * k + 4) = (x.length + 1) ^ (2 * k + 5) :=
      (Nat.pow_succ' ..).symm
    have hlin : 4 * (x.length + 1) + 7 ≤ 20 * (x.length + 1) ^ (2 * k + 5) := by
      have h1 : 1 ≤ (x.length + 1) ^ (2 * k + 5) := Nat.one_le_pow _ _ (by omega)
      have h2 : x.length + 1 ≤ (x.length + 1) ^ (2 * k + 5) := Nat.le_self_pow (by omega) _
      omega
    have h1 : (x.length + 1) * (Cs * (x.length + 1) ^ (2 * k + 4) + 4) =
        Cs * (x.length + 1) ^ (2 * k + 5) + 4 * (x.length + 1) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (x.length + 1) Cs, Nat.mul_assoc, hpow,
        Nat.mul_comm (x.length + 1) 4]
    rw [h1, Nat.add_mul]; omega
  exact ewMono hB_tot (ewComp (ewCons true (ewId x)) (ewTailCons (hloop x.length x (le_refl _))))

/-- Verifier `WordProg` for `ly90LangB`: takes `encPair z w` and runs `spec.v` on EVEN
`false :: x` inputs or `ly90DiagEvalProg` on `true :: x` inputs. -/
def ly90VerifBProg (v : WordProg) (codeP codeBrute k : Nat) : WordProg :=
  .branch (.pairL .id)
    (.const [false])
    (.branch (.comp (.tail (.pairL .id)) (isEvenPhaseProg codeP))
      (.const [false])
      (.const [false])
      (.comp (mkPairProg (.tail (.pairL .id)) (.pairR .id)) v))
    (.comp (.tail (.pairL .id)) (ly90DiagEvalProg codeP codeBrute k))

/-- Verifier `WordProg` for `ly90LangA`: agrees with `ly90VerifBProg` on `false :: x` and
complements `ly90DiagEvalProg` at diagonal points `true :: natToUnary n_e`. -/
def ly90VerifAProg (v : WordProg) (codeP codeBrute k : Nat) : WordProg :=
  .branch (.pairL .id)
    (.const [false])
    (.branch (.comp (.tail (.pairL .id)) (isEvenPhaseProg codeP))
      (.const [false])
      (.const [false])
      (.comp (mkPairProg (.tail (.pairL .id)) (.pairR .id)) v))
    (.branch (.comp (.tail (.pairL .id)) (isDiagPointProg codeP))
      (.const [false])
      (.const [false])
      (notBoolProg (.comp (.tail (.pairL .id)) (ly90DiagEvalProg codeP codeBrute k))))

/-- Both `ly90LangB` and `ly90LangA` belong to `InNP` (realized by total polynomial-time
`WordProg` verifiers with zero oracle gap). -/
theorem ly90_np_membership {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) {k : Nat} (hk : 1 ≤ k) :
    InNP (ly90LangB spec hL_notP k) ∧ InNP (ly90LangA spec hL_notP k) := by
  obtain ⟨codeP, hcodeP⟩ : ∃ codeP : Nat, decodeProg codeP = ly90PhaseProg spec.v spec.cw spec.kw k :=
    ⟨encodeProg _, decodeProg_encodeProg _⟩
  obtain ⟨codeBrute, hcodeB⟩ :
      ∃ codeBrute : Nat, decodeProg codeBrute = bruteDecideProg spec.v spec.cw spec.kw :=
    ⟨encodeProg _, decodeProg_encodeProg _⟩
  obtain ⟨Cd, hCd1, hCd⟩ := evalWordProg_ly90DiagEvalProg spec hL_notP k codeP codeBrute hk hcodeP hcodeB
  set D := max spec.kt (2 * k + 5) + 2
  set C := codeP + Cd + spec.ct + 1500
  have hnil : ∀ w, EW (ly90VerifBProg spec.v codeP codeBrute k) (encPair [] w) [false]
        (C * (0 + w.length + 1) ^ D) ∧
      EW (ly90VerifAProg spec.v codeP codeBrute k) (encPair [] w) [false]
        (C * (0 + w.length + 1) ^ D) := fun w => by
    have hND : 0 + w.length + 1 ≤ (0 + w.length + 1) ^ D := Nat.le_self_pow (by dsimp only [D]; omega) _
    have h1500 : 1500 * (0 + w.length + 1) ^ D ≤ C * (0 + w.length + 1) ^ D :=
      Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
    have hlen : (encPair [] w).length = 1 + w.length := by simp
    have hpL := ewPairL (ewId (encPair [] w)); have hcf := ewConst1 false (encPair [] w)
    exact ⟨ewMono (by omega) (ewBranchNil hpL hcf), ewMono (by omega) (ewBranchNil hpL hcf)⟩
  have hfalse : ∀ x w, let F := C * ((false :: x).length + w.length + 1) ^ D
      ∃ y, EW (ly90VerifBProg spec.v codeP codeBrute k) (encPair (false :: x) w) y F ∧
        EW (ly90VerifAProg spec.v codeP codeBrute k) (encPair (false :: x) w) y F ∧
        (toBool y = true → ly90LangB spec hL_notP k (false :: x) = true) ∧
        ((phaseOf spec hL_notP k x.length).1 % 3 = 0 →
          ∀ yv sv, evalWordProg (spec.ct * (x.length + w.length + 1) ^ spec.kt) spec.v
            (encPair x w) = some (yv, sv) → toBool y = toBool yv) := fun x w => by
    set N := (false :: x).length + w.length + 1
    set inp := encPair (false :: x) w
    have hinp : (encPair (false :: x) w).length = 2 * x.length + 3 + w.length := by
      simp only [encPair_length, List.length_cons]; omega
    have hN1 : 1 ≤ N := by dsimp only [N]; omega
    have hND : N ≤ N ^ D := Nat.le_self_pow (by dsimp only [D]; omega) N
    have hN2 : N ^ 2 ≤ N ^ D := Nat.pow_le_pow_right hN1 (by dsimp only [D]; omega)
    have hNkt : N ^ spec.kt ≤ N ^ D := Nat.pow_le_pow_right hN1 (by dsimp only [D]; omega)
    have hF_split : C * N ^ D = codeP * N ^ D + Cd * N ^ D + spec.ct * N ^ D + 1500 * N ^ D := by
      dsimp only [C]; simp only [Nat.add_mul]
    have hpL := ewPairL (ewId inp); have hpR := ewPairR (ewId inp); have htl := ewTailCons hpL
    have hcf := ewConst1 false inp
    have hce := ewComp htl (evalWordProg_isEvenPhaseProg spec hL_notP k codeP hcodeP x)
    have hce_le : (codeP + 1250) * (x.length + 1) ^ 2 ≤ codeP * N ^ D + 1250 * N ^ D := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left
        (by dsimp only [N]; simp only [List.length_cons]; omega) 2) hN2)
    have hinp_N : (encPair (false :: x) w).length + 20 ≤ 25 * N ^ D :=
      le_trans (by dsimp only [N]; simp only [List.length_cons]; omega) (Nat.mul_le_mul_left 25 hND)
    by_cases hev : (phaseOf spec hL_notP k x.length).1 % 3 = 0
    · rw [decide_eq_true hev] at hce
      obtain ⟨yv, sv, hsv⟩ := spec.total x w
      have hvv : EW spec.v (encPair x w) yv (spec.ct * (x.length + w.length + 1) ^ spec.kt) :=
        ⟨sv, evalWordProg_steps_le hsv, hsv⟩
      have hvt_le : spec.ct * (x.length + w.length + 1) ^ spec.kt ≤ spec.ct * N ^ D :=
        Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left
          (by dsimp only [N]; simp only [List.length_cons]; omega) _) hNkt)
      have hcv := ewComp (ewMkPair htl hpR) hvv
      have hFm : 2 * (1 + (encPair (false :: x) w).length + 1 + 1) +
          (1 + (encPair (false :: x) w).length + 1) + 5 * x.length + w.length + 5 ≤
          40 * N ^ D :=
        le_trans (by dsimp only [N]; simp only [List.length_cons]; omega) (Nat.mul_le_mul_left 40 hND)
      refine ⟨yv, ewMono (by omega) (ewBranchFalse hpL (ewBranchTrue hce hcv)),
        ewMono (by omega) (ewBranchFalse hpL (ewBranchTrue hce hcv)),
        fun htb => by simp only [ly90LangB, hev, ↓reduceIte]; exact spec.sound x w yv sv hsv htb,
        fun _ yv' sv' hsv' => by cases evalWordProg_det hsv hsv'; rfl⟩
    · rw [decide_eq_false hev] at hce
      refine ⟨[false], ewMono (by omega) (ewBranchFalse hpL (ewBranchFalse hce hcf)),
        ewMono (by omega) (ewBranchFalse hpL (ewBranchFalse hce hcf)),
        by simp [toBool], fun h => absurd h hev⟩
  have htrue : ∀ x w, let F := C * ((true :: x).length + w.length + 1) ^ D
      EW (ly90VerifBProg spec.v codeP codeBrute k) (encPair (true :: x) w)
        [ly90DiagEval spec hL_notP k x] F ∧
      ∃ yA, EW (ly90VerifAProg spec.v codeP codeBrute k) (encPair (true :: x) w) yA F ∧
        toBool yA = ly90LangA spec hL_notP k (true :: x) := fun x w => by
    set N := (true :: x).length + w.length + 1
    set inp := encPair (true :: x) w
    have hinp : (encPair (true :: x) w).length = 2 * x.length + 3 + w.length := by
      simp only [encPair_length, List.length_cons]; omega
    have hN1 : 1 ≤ N := by dsimp only [N]; omega
    have hND : N ≤ N ^ D := Nat.le_self_pow (by dsimp only [D]; omega) N
    have hN2 : N ^ 2 ≤ N ^ D := Nat.pow_le_pow_right hN1 (by dsimp only [D]; omega)
    have hN2k5 : N ^ (2 * k + 5) ≤ N ^ D := Nat.pow_le_pow_right hN1 (by dsimp only [D]; omega)
    have hF_split : C * N ^ D = codeP * N ^ D + Cd * N ^ D + spec.ct * N ^ D + 1500 * N ^ D := by
      dsimp only [C]; simp only [Nat.add_mul]
    have hinp_N : (encPair (true :: x) w).length + 20 ≤ 25 * N ^ D :=
      le_trans (by dsimp only [N]; simp only [List.length_cons]; omega) (Nat.mul_le_mul_left 25 hND)
    have hpL := ewPairL (ewId inp); have htl := ewTailCons hpL; have hcf := ewConst1 false inp
    have hcd := ewComp htl (hCd x)
    have hCd_le : Cd * (x.length + 1) ^ (2 * k + 5) ≤ Cd * N ^ D :=
      Nat.mul_le_mul_left Cd (le_trans (Nat.pow_le_pow_left
        (by dsimp only [N]; simp only [List.length_cons]; omega) _) hN2k5)
    have hcdp := ewComp htl (evalWordProg_isDiagPointProg spec hL_notP k codeP hcodeP x)
    have hcdp_le : (codeP + 1350) * (x.length + 1) ^ 2 ≤ codeP * N ^ D + 1350 * N ^ D := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left
        (by dsimp only [N]; simp only [List.length_cons]; omega) 2) hN2)
    refine ⟨ewMono (by omega) (ewBranchTrue hpL hcd), ?_⟩
    by_cases hdp : (phaseOf spec hL_notP k x.length).1 % 3 = 2 ∧
        (phaseOf spec hL_notP k x.length).2 = 0 ∧ x = natToUnary x.length
    · rw [decide_eq_true hdp] at hcdp
      refine ⟨[!toBool [ly90DiagEval spec hL_notP k x]],
        ewMono (by omega) (ewBranchTrue hpL (ewBranchTrue hcdp (ewNotBool hcd))), ?_⟩
      rw [ly90LangA, ite_eq_left_of_eq_true _ _ (eq_true hdp)]
      cases ly90DiagEval spec hL_notP k x <;> rfl
    · rw [decide_eq_false hdp] at hcdp
      refine ⟨[false], ewMono (by omega) (ewBranchTrue hpL (ewBranchFalse hcdp hcf)), ?_⟩
      rw [ly90LangA, ite_eq_right_of_eq_false _ _ (eq_false hdp)]; rfl
  refine ⟨⟨ly90VerifBProg spec.v codeP codeBrute k, spec.cw, spec.kw, C, D, ?_, ?_, ?_⟩,
    ⟨ly90VerifAProg spec.v codeP codeBrute k, spec.cw, spec.kw, C, D, ?_, ?_, ?_⟩⟩
  · intro z w
    cases z with
    | nil => let ⟨s, _, hs⟩ := (hnil w).1; exact ⟨[false], s, hs⟩
    | cons b x =>
        cases b with
        | false => let ⟨y, ⟨s, _, hs⟩, _, _, _⟩ := hfalse x w; exact ⟨y, s, hs⟩
        | true => let ⟨s, _, hs⟩ := (htrue x w).1; exact ⟨_, s, hs⟩
  · intro z hBz
    cases z with
    | nil => simp [ly90LangB] at hBz
    | cons b x =>
        cases b with
        | false =>
            simp only [ly90LangB] at hBz; split_ifs at hBz with hev
            obtain ⟨w, hw_len, yv, sv, hsv, htbv⟩ := spec.complete x hBz
            have hw_le : w.length ≤ spec.cw * ((false :: x).length + 1) ^ spec.kw :=
              le_trans hw_len (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp) _))
            obtain ⟨y, ⟨s, _, hs⟩, _, _, hcmp⟩ := hfalse x w
            exact ⟨w, hw_le, y, s, hs, (hcmp hev yv sv hsv).trans htbv⟩
        | true =>
            obtain ⟨s, _, hs⟩ := (htrue x []).1
            refine ⟨[], Nat.zero_le _, _, s, hs, ?_⟩
            change ly90DiagEval spec hL_notP k x = true at hBz
            rw [hBz]; rfl
  · intro z w y s hs htb
    cases z with
    | nil =>
        obtain ⟨s', _, hs'⟩ := (hnil w).1; cases evalWordProg_det hs' hs; simp [toBool] at htb
    | cons b x =>
        cases b with
        | false =>
            obtain ⟨y', ⟨s', _, hs'⟩, _, hsound, _⟩ := hfalse x w
            cases evalWordProg_det hs' hs; exact hsound htb
        | true =>
            obtain ⟨s', _, hs'⟩ := (htrue x w).1; cases evalWordProg_det hs' hs
            simp only [ly90LangB]
            cases hval : ly90DiagEval spec hL_notP k x <;> simp [hval, toBool] at htb ⊢
  · intro z w
    cases z with
    | nil => let ⟨s, _, hs⟩ := (hnil w).2; exact ⟨[false], s, hs⟩
    | cons b x =>
        cases b with
        | false => let ⟨y, _, ⟨s, _, hs⟩, _, _⟩ := hfalse x w; exact ⟨y, s, hs⟩
        | true => let ⟨yA, ⟨s, _, hs⟩, _⟩ := (htrue x w).2; exact ⟨yA, s, hs⟩
  · intro z hAz
    cases z with
    | nil => simp [ly90LangA] at hAz
    | cons b x =>
        cases b with
        | false =>
            simp only [ly90LangA, ly90LangB] at hAz; split_ifs at hAz with hev
            obtain ⟨w, hw_len, yv, sv, hsv, htbv⟩ := spec.complete x hAz
            have hw_le : w.length ≤ spec.cw * ((false :: x).length + 1) ^ spec.kw :=
              le_trans hw_len (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp) _))
            obtain ⟨y, _, ⟨s, _, hs⟩, _, hcmp⟩ := hfalse x w
            exact ⟨w, hw_le, y, s, hs, (hcmp hev yv sv hsv).trans htbv⟩
        | true =>
            obtain ⟨yA, ⟨s, _, hs⟩, htb⟩ := (htrue x []).2
            exact ⟨[], Nat.zero_le _, yA, s, hs, htb.trans hAz⟩
  · intro z w y s hs htb
    cases z with
    | nil =>
        obtain ⟨s', _, hs'⟩ := (hnil w).2; cases evalWordProg_det hs' hs; simp [toBool] at htb
    | cons b x =>
        cases b with
        | false =>
            obtain ⟨y', _, ⟨s', _, hs'⟩, hsound, _⟩ := hfalse x w
            cases evalWordProg_det hs' hs; exact hsound htb
        | true =>
            obtain ⟨yA, ⟨s', _, hs'⟩, hA⟩ := (htrue x w).2
            cases evalWordProg_det hs' hs; exact hA.symm.trans htb

/-- **Flagship Theorem 2 (Longpré–Young 1990 Conditional `NP` Speedup):**
Assuming `NP ≠ P` (i.e., `∃ L, InNP L ∧ ¬ InP L`), for every polynomial degree `k ≥ 1`, there
exist explicit languages `A, B ∈ InNP` (both with total polynomial-time `WordProg` verifiers and
zero oracle gap) such that:
1. `¬ InP A ∧ ¬ InP B`;
2. `∃ C, CookRedIn (fun n => C * (n + 1) ^ 2) A B` (uniform quadratic-time Cook reduction
   independent of the Karp degree `k`); and
3. `¬ ManyOneRedIn (fun n => n ^ k + k) A B` (no `n^k + k`-time Karp reduction from `A` to `B`). -/
theorem ly90_cook_faster_than_karp_in_np
    (hNP_ne_P : ∃ L : Word → Bool, InNP L ∧ ¬ InP L)
    (k : Nat) (hk : 1 ≤ k) :
    ∃ A B : Word → Bool,
      InNP A ∧ InNP B ∧
      ¬ InP A ∧ ¬ InP B ∧
      (∃ C : Nat, CookRedIn (fun n => C * (n + 1) ^ 2) A B) ∧
      ¬ ManyOneRedIn (fun n => n ^ k + k) A B := by
  obtain ⟨L, ⟨v, cw, kw, ct, kt, htot, hcomp, hsound⟩, hL_notP⟩ := hNP_ne_P
  let spec : NPVerifSpec L := ⟨v, cw, kw, ct, kt, htot, hcomp, hsound⟩
  have hmem := ly90_np_membership spec hL_notP hk
  refine ⟨ly90LangA spec hL_notP k, ly90LangB spec hL_notP k, hmem.2, hmem.1, ?_, ?_,
    ly90_np_cook_red_quad spec hL_notP k, ly90_np_no_karp spec hL_notP k⟩
  · exact ly90_np_not_inP spec hL_notP k (fun z hev => by simp [ly90LangA, ly90LangB, hev])
  · exact ly90_np_not_inP spec hL_notP k (fun z hev => by simp [ly90LangB, hev])

/-! ## Section 2: Adaptive Prefix-Witness Search and Flagship Theorem 3 -/

/-- Pure `WordProg` building the next adaptive prefix-witness loop state
`true :: encPair (encPair x rem') (u ++ [bit])` from `true :: encPair (encPair x (true :: rem')) u`. -/
def prefixWitnessNextWordProg (bit : Bool) : WordProg :=
  .cons true
    (mkPairProg
      (mkPairProg (.pairL (.pairL (.tail .id))) (.tail (.pairR (.pairL (.tail .id)))))
      (.append (.pairR (.tail .id)) (.const [bit])))

/-- Pure `WordProg` building the prefix-extension query `encPair x (u ++ [true])` from loop state
`true :: encPair (encPair x rem) u`. -/
def prefixWitnessQueryWordProg : WordProg :=
  mkPairProg (.pairL (.pairL (.tail .id))) (.append (.pairR (.tail .id)) (.const [true]))

/-- One adaptive round of prefix-witness reconstruction: inspects the unary remaining-length
counter `rem`; halts with `false :: u` when `rem = []`, and otherwise queries the prefix oracle
on `encPair x (u ++ [true])` to extend `u` by `true` or `false`. -/
def prefixWitnessStepProg : OracleWordProg :=
  .branch (embedProg (.pairR (.pairL (.tail .id))))
    (embedProg (.cons false (.pairR (.tail .id))))
    (embedProg (.cons false (.pairR (.tail .id))))
    (.branch (.query (embedProg prefixWitnessQueryWordProg))
      (embedProg (prefixWitnessNextWordProg false))
      (embedProg (prefixWitnessNextWordProg false))
      (embedProg (prefixWitnessNextWordProg true)))

/-- Adaptive `OracleWordProg` reconstructing a length-`wLen |x|` witness for `x` via `wLen |x|`
adaptive prefix queries to `ly90PrefixOracle V wLen`, parameterized by a `WordProg` `wLenProg`
computing `natToUnary (wLen |x|)`. -/
def prefixWitnessProg (wLenProg : WordProg) : OracleWordProg :=
  .tail (.comp
    (embedProg (.cons true (mkPairProg (mkPairProg .id wLenProg) (.const []))))
    (.iter prefixWitnessStepProg))

/-- One-query Cook decision `OracleWordProg` querying `ly90PrefixOracle V wLen` on `encPair x []`
to decide `∃ w, |w| = wLen |x| ∧ V x w = true`. -/
def prefixDecisionProg : OracleWordProg :=
  .query (embedProg (mkPairProg .id (.const [])))

/-- Existential witness language induced by a verifier `V` and witness length `wLen`. -/
noncomputable def prefixExistLang (V : Word → Word → Bool) (wLen : Nat → Nat) (x : Word) : Bool :=
  open Classical in
  decide (∃ w : Word, w.length = wLen x.length ∧ V x w = true)

private theorem evalWordProg_prefixWitnessQuery (x rem u : Word) :
    let st := true :: encPair (encPair x rem) u
    EW prefixWitnessQueryWordProg st (encPair x (u ++ [true])) (14 * st.length + 40) := by
  intro st
  have htl := ewTailCons (ewId st)
  refine ewMono ?_ (ewMkPair (ewPairL (ewPairL htl)) (ewAppend (ewPairR htl) (ewConst1 true st)))
  dsimp only [st]; simp only [List.length_cons, List.length_append, List.length_nil, encPair_length]
  omega

private theorem evalWordProg_prefixWitnessNext (x rem' u : Word) (bit : Bool) :
    let st := true :: encPair (encPair x (true :: rem')) u
    EW (prefixWitnessNextWordProg bit) st (true :: encPair (encPair x rem') (u ++ [bit]))
      (32 * st.length + 80) := by
  intro st
  have htl := ewTailCons (ewId st); have hpL := ewPairL htl
  refine ewMono ?_ (ewCons true (ewMkPair (ewMkPair (ewPairL hpL) (ewTailCons (ewPairR hpL)))
    (ewAppend (ewPairR htl) (ewConst1 bit st))))
  dsimp only [st]; simp only [List.length_cons, List.length_append, List.length_nil, encPair_length]
  omega

/-- Exact operational evaluation and correctness of `prefixWitnessProg`: using `ly90PrefixOracle V wLen`,
reconstructs a length-`wLen |x|` witness in `O(tL(|x|) + wLen(|x|) · (|x| + wLen(|x|)))` adaptive Cook
steps whenever a valid witness exists. -/
theorem evalOracleProg_prefixWitnessProg
    (V : Word → Word → Bool) (wLen : Nat → Nat) (wLenProg : WordProg) (tL : Nat → Nat)
    (hwLen : ∀ x : Word, ∃ s, s ≤ tL x.length ∧
      evalWordProg (tL x.length) wLenProg x = some (natToUnary (wLen x.length), s))
    (x : Word) :
    let O := ly90PrefixOracle V wLen
    let B := 4 * tL x.length + 350 * (wLen x.length + 1) * (x.length + wLen x.length + 2)
    ∃ w s, s ≤ B ∧
      evalOracleProg O B (prefixWitnessProg wLenProg) x = some (w, s) ∧
      w.length = wLen x.length ∧
      ((∃ w₀ : Word, w₀.length = wLen x.length ∧ V x w₀ = true) → V x w = true) := by
  intro O B
  set m := wLen x.length
  set n := x.length
  set stepB := 300 * (n + m + 2)
  have hloop : ∀ (r : Nat) (u : Word), u.length + r = m →
      ∃ w, EO O (.iter prefixWitnessStepProg)
          (true :: encPair (encPair x (natToUnary r)) u) (false :: w) ((r + 1) * stepB + 4) ∧
        w.length = m ∧
        ((∃ v : Word, u.length + v.length = m ∧ V x (u ++ v) = true) → V x w = true) := by
    intro r
    induction r with
    | zero =>
        intro u hur
        set st := true :: encPair (encPair x []) u
        have htl := ewTailCons (ewId st)
        have hbud : 1 + ((1 + 1 + (encPair (encPair x []) u).length + 1 + (encPair x []).length + 1) +
            (1 + 1 + (encPair (encPair x []) u).length + 1 + 1) + 1) + 1 ≤ (0 + 1) * stepB + 4 := by
          simp only [stepB, encPair_length, List.length_nil]; omega
        refine ⟨u, eoMono hbud (eoIterTrue
            (eoBranchNil (eoEmbed O (ewPairR (ewPairL htl))) (eoEmbed O (ewCons false (ewPairR htl))))
            (eoIterFalse O _ _)), by omega, ?_⟩
        rintro ⟨v, hvlen, hVv⟩
        have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hv0; simpa only [List.append_nil] using hVv
    | succ r' ih =>
        intro u hur
        set st := true :: encPair (encPair x (true :: natToUnary r')) u
        set bit := O (encPair x (u ++ [true]))
        have htl := ewTailCons (ewId st)
        have hq : EO O (.query (embedProg prefixWitnessQueryWordProg)) st [bit]
            ((14 * st.length + 40) + (encPair x (u ++ [true])).length + 1) :=
          eoQuery (eoEmbed O (evalWordProg_prefixWitnessQuery x (true :: natToUnary r') u))
        have hbr_q : EO O (.branch (.query (embedProg prefixWitnessQueryWordProg))
            (embedProg (prefixWitnessNextWordProg false))
            (embedProg (prefixWitnessNextWordProg false))
            (embedProg (prefixWitnessNextWordProg true)))
            st (true :: encPair (encPair x (natToUnary r')) (u ++ [bit]))
            (((14 * st.length + 40) + (encPair x (u ++ [true])).length + 1) +
              (32 * st.length + 80) + 1) := by
          cases hbit : bit with
          | true =>
              rw [hbit] at hq
              exact eoBranchTrue hq (eoEmbed O (evalWordProg_prefixWitnessNext x (natToUnary r') u true))
          | false =>
              rw [hbit] at hq
              exact eoBranchFalse hq (eoEmbed O (evalWordProg_prefixWitnessNext x (natToUnary r') u false))
        have hstep : EO O prefixWitnessStepProg st
            (true :: encPair (encPair x (natToUnary r')) (u ++ [bit]))
            ((1 + 1 + (encPair (encPair x (true :: natToUnary r')) u).length + 1 +
              (encPair x (true :: natToUnary r')).length + 1) +
              (((14 * st.length + 40) + (encPair x (u ++ [true])).length + 1) +
                (32 * st.length + 80) + 1) + 1) :=
          eoBranchTrue (eoEmbed O (ewPairR (ewPairL htl))) hbr_q
        obtain ⟨w, hrec, hwlen, hcorr⟩ := ih (u ++ [bit])
          (by simp only [List.length_append, List.length_singleton]; omega)
        have hst_len : st.length ≤ 4 * n + 2 * m + 5 := by
          simp only [st, natToUnary_length, List.length_cons, encPair_length]; omega
        have hstep_bud : 1 + ((1 + 1 + (encPair (encPair x (true :: natToUnary r')) u).length + 1 +
            (encPair x (true :: natToUnary r')).length + 1) +
            (((14 * st.length + 40) + (encPair x (u ++ [true])).length + 1) +
              (32 * st.length + 80) + 1) + 1) ≤ stepB := by
          simp only [stepB, encPair_length, List.length_cons, List.length_append,
            List.length_nil, natToUnary_length]; omega
        have hM_mul : (r' + 1 + 1) * stepB = (r' + 1) * stepB + stepB := Nat.succ_mul ..
        refine ⟨w, eoMono (by rw [hM_mul]; omega) (eoIterTrue hstep hrec), hwlen, ?_⟩
        rintro ⟨v, hvlen, hVv⟩; apply hcorr
        cases hbit : bit with
        | true => exact (ly90PrefixOracle_encPair V wLen x (u ++ [true])).mp hbit
        | false =>
            cases hv : v with
            | nil => simp only [hv, List.length_nil] at hvlen; omega
            | cons b v' =>
                cases b with
                | true =>
                    exfalso
                    have hO := (ly90PrefixOracle_encPair V wLen x (u ++ [true])).mpr
                      ⟨v', by simp only [hv, List.length_cons, List.length_append,
                          List.length_nil] at hvlen ⊢; omega,
                        by simpa only [hv, List.append_assoc, List.singleton_append] using hVv⟩
                    change bit = true at hO; rw [hbit] at hO; cases hO
                | false =>
                    exact ⟨v', by simp only [hv, List.length_cons, List.length_append,
                        List.length_nil] at hvlen ⊢; omega,
                      by simpa only [hv, List.append_assoc, List.singleton_append] using hVv⟩
  have hinit := ewCons true (ewMkPair (ewMkPair (ewId x) (hwLen x)) (ewConst0 x))
  obtain ⟨w, hit, hwlen, hcorr⟩ := hloop m [] (by simp)
  have hB_split : B = 4 * tL n + 50 * (m + 1) * (n + m + 2) + (m + 1) * stepB := by
    have h1 : 50 * (m + 1) * (n + m + 2) + (m + 1) * (300 * (n + m + 2)) =
        350 * (m + 1) * (n + m + 2) := by
      rw [← Nat.mul_assoc (m + 1) 300, Nat.mul_comm (m + 1) 300, ← Nat.add_mul, ← Nat.add_mul]
    change 4 * tL n + 350 * (m + 1) * (n + m + 2) =
      4 * tL n + 50 * (m + 1) * (n + m + 2) + (m + 1) * (300 * (n + m + 2))
    rw [Nat.add_assoc (4 * tL n) (50 * (m + 1) * (n + m + 2)), h1]
  have h50 : 50 * (n + m + 2) ≤ 50 * (m + 1) * (n + m + 2) := by
    rw [Nat.mul_assoc, Nat.mul_comm (m + 1), ← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
  obtain ⟨s, hs, hv⟩ := eoMono (B' := B) (by
    rw [hB_split]; dsimp only [n, m] at h50 ⊢
    simp only [encPair_length, natToUnary_length, List.length_nil]; omega)
    (eoTailCons (eoComp (eoEmbed O hinit) hit))
  refine ⟨w, s, hs, hv, hwlen, ?_⟩
  rintro ⟨w₀, hw₀_len, hVw₀⟩
  exact hcorr ⟨w₀, by simpa only [List.length_nil, Nat.zero_add] using hw₀_len,
    by simpa only [List.nil_append] using hVw₀⟩

/-- Linear-time 1-query Cook reduction from `prefixExistLang V wLen` to `ly90PrefixOracle V wLen`. -/
theorem prefixDecision_cookRedIn (V : Word → Word → Bool) (wLen : Nat → Nat) :
    CookRedIn (fun n => 10 * n + 20) (prefixExistLang V wLen) (ly90PrefixOracle V wLen) := by
  refine ⟨prefixDecisionProg, fun x => ?_⟩
  obtain ⟨s, _, hs⟩ := eoMono (B' := 10 * x.length + 20)
    (by simp only [encPair_length, List.length_nil]; omega)
    (eoQuery (eoEmbed (ly90PrefixOracle V wLen) (ewMkPair (ewId x) (ewConst0 x))))
  refine ⟨[ly90PrefixOracle V wLen (encPair x [])], s, hs, ?_⟩
  have hiff : ly90PrefixOracle V wLen (encPair x []) = true ↔
      prefixExistLang V wLen x = true := by
    rw [ly90PrefixOracle_encPair]
    simp only [prefixExistLang, List.length_nil, Nat.zero_add, List.nil_append, decide_eq_true_eq]
  cases h1 : ly90PrefixOracle V wLen (encPair x []) <;>
    cases h2 : prefixExistLang V wLen x <;>
    simp [h1, h2, toBool] at hiff ⊢

/-- **Flagship Theorem 3 (Adaptive Cook Prefix-Witness Speedup vs. Non-Adaptive `1-tt`):**
Unites four complementary fine-grained results:
1. Adaptive `wLen`-round prefix search (`prefixWitnessProg`) reconstructs a length-`wLen |x|`
   witness for any verifier `V` in `O(tL(|x|) + wLen(|x|) · (|x| + wLen(|x|)))` steps with oracle
   `ly90PrefixOracle V wLen`;
2. `prefixExistLang V wLen ≤_T^{10n + 20} ly90PrefixOracle V wLen` in linear Cook time;
3. Non-adaptive `1-tt` reductions (`NonAdaptiveOneTTRedIn`) transfer deterministic time bounds
   directly (`InDTIME t₂ B → NonAdaptiveOneTTRedIn t₁ A B → InDTIME (2*t₁ + t₂ ∘ (id + t₁) + 12) A`);
4. Unconditionally in `E`, `ly90ELang ≤_T^{2n + 14} ly90EOracle` beats EVERY sub-`2^n` non-adaptive
   `1-tt` reduction (hence every sub-`2^n` Karp reduction). -/
theorem ly90_adaptive_prefix_witness_speedup :
    (∀ (V : Word → Word → Bool) (wLen : Nat → Nat) (wLenProg : WordProg) (tL : Nat → Nat),
      (∀ x : Word, ∃ s, s ≤ tL x.length ∧
        evalWordProg (tL x.length) wLenProg x = some (natToUnary (wLen x.length), s)) →
      ∀ x : Word,
        let B := 4 * tL x.length + 350 * (wLen x.length + 1) * (x.length + wLen x.length + 2)
        ∃ w s, s ≤ B ∧
          evalOracleProg (ly90PrefixOracle V wLen) B (prefixWitnessProg wLenProg) x = some (w, s) ∧
          w.length = wLen x.length ∧
          ((∃ w₀ : Word, w₀.length = wLen x.length ∧ V x w₀ = true) → V x w = true)) ∧
    (∀ (V : Word → Word → Bool) (wLen : Nat → Nat),
      CookRedIn (fun n => 10 * n + 20) (prefixExistLang V wLen) (ly90PrefixOracle V wLen)) ∧
    (∀ {t₁ t₂ : Nat → Nat} {A B : Word → Bool},
      (∀ a b, a ≤ b → t₂ a ≤ t₂ b) →
      NonAdaptiveOneTTRedIn t₁ A B →
      InDTIME t₂ B →
      InDTIME (fun n => 2 * t₁ n + t₂ (n + t₁ n) + 12) A) ∧
    (InE ly90ELang ∧ InE ly90EOracle ∧
      CookRedIn (fun n => 2 * n + 14) ly90ELang ly90EOracle ∧
      ∀ t : Nat → Nat, (∃ N₀ : Nat, ∀ n ≥ N₀, t n ≤ 2 ^ n) →
        ¬ NonAdaptiveOneTTRedIn t ly90ELang ly90EOracle) :=
  ⟨fun V wLen wLenProg tL hwLen x => evalOracleProg_prefixWitnessProg V wLen wLenProg tL hwLen x,
   fun V wLen => prefixDecision_cookRedIn V wLen,
   fun hmono hred hB => nonAdaptiveOneTTRedIn_transfer_dtime hmono hred hB,
   ⟨ly90ELang_inE, ly90EOracle_inE, ly90_e_cook_red_linear, fun _ ht => ly90_e_no_one_tt ht⟩⟩

end PNP.LY90
