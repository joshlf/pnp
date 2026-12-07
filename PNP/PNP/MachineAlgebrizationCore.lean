import PNP.AlgebrizationBarrier
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Finset.Powerset

/-!
# Machine-Grounded Algebrization Core: Prime Fields, Oracle Machines, and Circuits

This module provides the machine-grounded core infrastructure for the
**Aaronson–Wigderson (2009) Algebrization Barrier**, closing the multi-prime
and decision-tree caveats of `PNP.AlgebrizationBarrier`:

1. **Fixed Per-Length Prime Field `ZMod (algPrime n)` & Canonical Multilinear Extension (`mleExtFixed`):**
   - Defines a single canonical prime `algPrime n` per input length `n` via
     computable search backed by Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`),
     satisfying `Nat.Prime (algPrime n)`, `IsPrimeModulus (algPrime n)`, and
     `2 ^ (2 * n + 2) < algPrime n ≤ 2 ^ (2 * n + 3)`.
   - Defines `BooleanOracle`, `AlgOracle`, the Boolean embedding `boolOracleAsAlg`,
     and the unique fixed-field low-degree multilinear extension `mleExtFixed`,
     proving Boolean agreement (`mleExtFixed_agrees_bool`), coordinate multilinearity
     (`mleExtFixed_multilinear`), total degree `≤ n` (`mleExtFixed_totalDeg_le`),
     uniqueness (`mleExtFixed_unique`), pair-oracle linearity (`mleExtFixed_pairOracle`),
     and the exact **Hybrid-Oracle Identity** (`mleExtFixed_hybrid_eq`).
2. **Genuine Clocked Multi-Register Oracle Machine (`AlgOracleMachine`):**
   - Formalizes a finite-program clocked multi-register, work-tape, witness-tape, and
     query-tape oracle machine with arithmetic, modular reduction, `loadPrime`,
     conditional branching, and explicit `queryOracle` instructions querying `Õ : AlgOracle`
     under explicit polynomial step bounds `c * (n + 2) ^ k`.
   - Defines clocked uniform complexity classes `InAlgP`, `InAlgNP`, `InAlgCoNP`,
     `InAlgPSPACE`, and `InAlgIP`, proves closure of `InAlgP` under complement and
     `InAlgP ⊆ InAlgNP`, and constructs a computable program codec
     (`encodeAlgMachine` / `decodeAlgMachine`).
3. **Non-Uniform `Õ`-Oracle Circuits (`AlgOracleCircuit`) & `InAlgPPoly`:**
   - Formalizes well-formed Boolean/field-arithmetic circuits equipped with `Õ`-oracle
     gates of fan-in `m ≤ size`, defines `InAlgPPoly`, proves closure under complement,
     and constructs an explicit prefix-free flat encoding yielding a finite duplicate-free
     enumeration `allCircuitsOfSize n S` of size at most `(n + S + 17) ^ (4 * S + 1)`.
4. **Query-Trace Locality, Transcript Counting & Two-Party Cut-and-Paste:**
   - Proves exact query-count bounds (`≤ T` for `T`-step machines, `≤ S` for `S`-gate
     circuits), oracle-agreement locality, fixed-dimension transcript cardinality bounds
     (`≤ (algPrime m) ^ T` and `≤ (algPrime m) ^ S`), hybrid-oracle trace invariance
     (`algOracleMachine_hybrid_eq`), and Alice–Bob two-party rectangle cut-and-paste
     lemmas for both `AlgOracleMachine` and `AlgOracleCircuit`.
5. **Pure-`Nat` Constant-Error Exponential Corruption Lemma for `DISJ`:**
   - Proves the hypergeometric moment bound (`hypergeom_two_pow_sum_le`), exponential
     heavy-intersection Markov bound (`heavy_inter_card_le`), and pure-`Nat` single-copy
     Set Disjointness corruption lemma (`disj_corruption_lemma`) over `N = 4 * k ^ 2`.

**Scope boundary.** This module builds the fixed-field, machine, circuit, and trace
foundations used by `PNP.MachineAlgebrizationBarrier`; unrelativized `P vs NP` remains
open and is not claimed.
-/

namespace PNP.MachineAlgebrizationCore

open PNP.AlgebrizationBarrier

/-! ## Section 1: Fixed Per-Length Prime Field `ZMod (algPrime n)` and `mleExtFixed` -/

/-- Computable search for the smallest prime `p` in `(L, 2 * L]`, defaulting to `2`. -/
def findPrimeAbove (L : Nat) : Nat :=
  (((List.range L).map (· + (L + 1))).find? fun p => decide (Nat.Prime p)).getD 2

/-- Fixed canonical prime modulus `algPrime n` for slice dimension `n`: the smallest
prime `p` satisfying `2 ^ (2 * n + 2) < p ≤ 2 ^ (2 * n + 3)`. -/
def algPrime (n : Nat) : Nat :=
  findPrimeAbove (2 ^ (2 * n + 2))

private theorem findPrimeAbove_spec {L : Nat} (hL : 0 < L) :
    Nat.Prime (findPrimeAbove L) ∧ L < findPrimeAbove L ∧ findPrimeAbove L ≤ 2 * L := by
  obtain ⟨p₀, hp₀, hgt₀, hle₀⟩ := Nat.exists_prime_lt_and_le_two_mul L (Nat.ne_of_gt hL)
  let cands := (List.range L).map (· + (L + 1))
  have hp₀_mem : p₀ ∈ cands :=
    List.mem_map.mpr ⟨p₀ - (L + 1), List.mem_range.mpr (by omega), by omega⟩
  cases hfind : cands.find? (fun p => decide (Nat.Prime p)) with
  | none =>
      have hno := List.find?_eq_none.mp hfind p₀ hp₀_mem
      simp [hp₀] at hno
  | some q =>
      have hq_mem : q ∈ cands := List.mem_of_find?_eq_some hfind
      have hq_pr : Nat.Prime q :=
        of_decide_eq_true (List.find?_some (p := fun p => decide (Nat.Prime p)) hfind)
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq_mem
      have hk_lt : k < L := List.mem_range.mp hk
      unfold findPrimeAbove
      change Nat.Prime ((cands.find? fun p => decide (Nat.Prime p)).getD 2) ∧
        L < (cands.find? fun p => decide (Nat.Prime p)).getD 2 ∧
        (cands.find? fun p => decide (Nat.Prime p)).getD 2 ≤ 2 * L
      rw [hfind, Option.getD_some]
      exact ⟨hq_pr, by omega, by omega⟩

/-- `algPrime n` is prime for every dimension `n`. -/
theorem algPrime_prime (n : Nat) : Nat.Prime (algPrime n) :=
  (findPrimeAbove_spec (Nat.pow_pos (by decide : 0 < 2))).1

/-- Lower bound `2 ^ (2 * n + 2) < algPrime n` for every dimension `n`. -/
theorem algPrime_gt (n : Nat) : 2 ^ (2 * n + 2) < algPrime n :=
  (findPrimeAbove_spec (Nat.pow_pos (by decide : 0 < 2))).2.1

/-- Upper bound `algPrime n ≤ 2 ^ (2 * n + 3)` for every dimension `n`. -/
theorem algPrime_le (n : Nat) : algPrime n ≤ 2 ^ (2 * n + 3) := by
  have h := (findPrimeAbove_spec (L := 2 ^ (2 * n + 2)) (Nat.pow_pos (by decide : 0 < 2))).2.2
  simpa only [algPrime, Nat.pow_succ', Nat.mul_comm] using h

/-- Lower bound `5 ≤ algPrime n` for every dimension `n`. -/
theorem algPrime_ge_five (n : Nat) : 5 ≤ algPrime n := by
  have h4 : 4 ≤ 2 ^ (2 * n + 2) := by
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ 2 * n + 2)
    simpa using hpow
  have hgt := algPrime_gt n
  omega

/-- Every `algPrime n` is strictly greater than `2` (in particular odd). -/
theorem algPrime_ne_two (n : Nat) : algPrime n ≠ 2 := by
  have := algPrime_ge_five n; omega

/-- Every `algPrime n` satisfies `2 ≤ algPrime n`. -/
theorem algPrime_two_le (n : Nat) : 2 ≤ algPrime n := by
  have := algPrime_ge_five n; omega

/-- Every `algPrime n` satisfies `1 ≤ algPrime n`. -/
theorem algPrime_one_le (n : Nat) : 1 ≤ algPrime n := by
  have := algPrime_ge_five n; omega

/-- Every `algPrime n` is strictly positive. -/
theorem algPrime_pos (n : Nat) : 0 < algPrime n := by
  have := algPrime_ge_five n; omega

/-- Every `Nat.Prime p` satisfies `PNP.AlgebrizationBarrier.IsPrimeModulus p`. -/
theorem isPrimeModulus_of_natPrime {p : Nat} (hp : Nat.Prime p) : IsPrimeModulus p := by
  refine ⟨hp.two_le, fun a b ha hb hmod => ?_⟩
  have hdvd : p ∣ a * b := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.dvd_mul.mp hdvd with hpa | hpb
  · exact Or.inl (Nat.eq_zero_of_dvd_of_lt hpa ha)
  · exact Or.inr (Nat.eq_zero_of_dvd_of_lt hpb hb)

/-- Every `algPrime n` satisfies `PNP.AlgebrizationBarrier.IsPrimeModulus (algPrime n)`. -/
theorem algPrime_isPrimeModulus (n : Nat) : IsPrimeModulus (algPrime n) :=
  isPrimeModulus_of_natPrime (algPrime_prime n)

/-- Length-indexed Boolean oracle `A : (n : Nat) → (Fin n → Bool) → Bool`. -/
abbrev BooleanOracle := (n : Nat) → (Fin n → Bool) → Bool

/-- Fixed-prime algebraic oracle `Õ : (m : Nat) → (Fin m → ZMod (algPrime m)) → ZMod (algPrime m)`. -/
abbrev AlgOracle := (m : Nat) → (Fin m → ZMod (algPrime m)) → ZMod (algPrime m)

/-- Embed a `BooleanOracle` into `AlgOracle` strictly on `{0, 1}^m`, returning `0` on
all non-Boolean field queries so Boolean-oracle machines obtain zero algebraic extension power. -/
def boolOracleAsAlg (A : BooleanOracle) : AlgOracle :=
  fun m pt =>
    if (List.finRange m).all fun i => decide (pt i = 0 ∨ pt i = 1) then
      boolToZMod (algPrime m) (A m fun i => decide (pt i = 1))
    else 0

/-- Canonical fixed-field multilinear extension `mleExtFixed A` over `ZMod (algPrime n)`. -/
def mleExtFixed (A : BooleanOracle) : AlgOracle :=
  fun n x => mleExt (algPrime n) (A n) x

/-- On every Boolean query `boolVec (algPrime m) b`, `boolOracleAsAlg A` equals
`boolToZMod (algPrime m) (A m b)`. -/
theorem boolOracleAsAlg_agrees_bool (A : BooleanOracle) (m : Nat) (b : Fin m → Bool) :
    boolOracleAsAlg A m (boolVec (algPrime m) b) = boolToZMod (algPrime m) (A m b) := by
  have h10 : (1 : ZMod (algPrime m)) ≠ 0 := zmod_one_ne_zero (algPrime_two_le m)
  have hall : ((List.finRange m).all fun i =>
      decide (boolVec (algPrime m) b i = 0 ∨ boolVec (algPrime m) b i = 1)) = true := by
    rw [List.all_eq_true]
    intro i _
    cases hbi : b i <;> simp [boolVec, boolToZMod, hbi]
  have hrec : (fun i : Fin m => decide (boolVec (algPrime m) b i = 1)) = b := by
    funext i
    cases hbi : b i <;> simp [boolVec, boolToZMod, hbi, h10.symm]
  simp only [boolOracleAsAlg, hall, ↓reduceIte, hrec]

/-- `mleExtFixed A` agrees with `A` on every Boolean vector `b : Fin n → Bool`. -/
theorem mleExtFixed_agrees_bool (A : BooleanOracle) (n : Nat) (b : Fin n → Bool) :
    mleExtFixed A n (boolVec (algPrime n) b) = boolToZMod (algPrime n) (A n b) :=
  mleExt_agrees_bool (algPrime n) (A n) b

/-- `mleExtFixed A` agrees with `boolOracleAsAlg A` on every Boolean vector. -/
theorem mleExtFixed_eq_boolOracleAsAlg_bool (A : BooleanOracle) (n : Nat) (b : Fin n → Bool) :
    mleExtFixed A n (boolVec (algPrime n) b) = boolOracleAsAlg A n (boolVec (algPrime n) b) :=
  (mleExtFixed_agrees_bool A n b).trans (boolOracleAsAlg_agrees_bool A n b).symm

/-- `mleExtFixed A n` is coordinate-wise multilinear (individual degree `≤ 1`) and
realized by the structurally multilinear `PolyTower` `mlePoly (algPrime n) (A n)`. -/
theorem mleExtFixed_multilinear (A : BooleanOracle) (n : Nat) :
    IsCoordMultilinear (algPrime n) (mleExtFixed A n) ∧
      (mlePoly (algPrime n) (A n)).IsMultilinear :=
  mleExt_multilinear (algPrime n) (A n)

private theorem polyTower_totalDeg_add_le_aux {p : Nat} :
    ∀ {n : Nat} (P Q : PolyTower p n), (PolyTower.add P Q).totalDeg ≤ max P.totalDeg Q.totalDeg
  | 0, _, _ => Nat.le_refl 0
  | n + 1, Ps, Qs => by
      have h_list : ∀ (j : Nat) (As Bs : List (PolyTower p n)),
          PolyTower.listTotalDeg PolyTower.totalDeg j (PolyTower.addList PolyTower.add As Bs) ≤
            max (PolyTower.listTotalDeg PolyTower.totalDeg j As)
              (PolyTower.listTotalDeg PolyTower.totalDeg j Bs) := by
        intro j As; induction As generalizing j with
        | nil => intro Bs; simp only [PolyTower.addList]; exact Nat.le_max_right _ _
        | cons A₀ As ih =>
            intro Bs; cases Bs with
            | nil => simp only [PolyTower.addList]; exact Nat.le_max_left _ _
            | cons B₀ Bs =>
                simp only [PolyTower.addList, PolyTower.listTotalDeg]
                have htl := ih (j + 1) Bs
                have hadd := polyTower_totalDeg_add_le_aux A₀ B₀
                have hzero : ∀ {m : Nat} (R : PolyTower p m), R.isZero = true → R.totalDeg = 0 := by
                  intro m R; induction m with
                  | zero => intro _; rfl
                  | succ m' _ =>
                      intro hR
                      have hl : ∀ (k : Nat) (Rs : List (PolyTower p m')),
                          Rs.all PolyTower.isZero = true →
                          PolyTower.listTotalDeg PolyTower.totalDeg k Rs = 0 := by
                        intro k Rs; induction Rs generalizing k with
                        | nil => intro _; rfl
                        | cons X Xs ihX =>
                            intro hX; simp only [List.all_cons, Bool.and_eq_true] at hX
                            simp only [PolyTower.listTotalDeg, hX.1, ↓reduceIte]
                            exact ihX (k + 1) hX.2
                      exact hl 0 R hR
                have hadd_zero : ∀ {m : Nat} (R S : PolyTower p m),
                    R.isZero = true → S.isZero = true → (PolyTower.add R S).isZero = true := by
                  intro m; induction m with
                  | zero =>
                      intro R S hR hS
                      simp only [PolyTower.isZero, decide_eq_true_eq] at hR hS ⊢
                      change (R : ZMod p) + (S : ZMod p) = 0; rw [hR, hS, add_zero]
                  | succ m' ihM =>
                      intro Rs Ss hR hS
                      have hl : ∀ (Xs Ys : List (PolyTower p m')),
                          Xs.all PolyTower.isZero = true → Ys.all PolyTower.isZero = true →
                          (PolyTower.addList PolyTower.add Xs Ys).all PolyTower.isZero = true := by
                        intro Xs; induction Xs with
                        | nil => intro Ys _ hY; simpa [PolyTower.addList] using hY
                        | cons X Xs ihX =>
                            intro Ys hX hY; cases Ys with
                            | nil => simpa [PolyTower.addList] using hX
                            | cons Y Ys =>
                                simp only [List.all_cons, Bool.and_eq_true] at hX hY
                                simp only [PolyTower.addList, List.all_cons, Bool.and_eq_true]
                                exact ⟨ihM X Y hX.1 hY.1, ihX Ys hX.2 hY.2⟩
                      exact hl Rs Ss hR hS
                cases hz : (PolyTower.add A₀ B₀).isZero
                · cases hzA : A₀.isZero <;> cases hzB : B₀.isZero <;>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                  · omega
                  · have := hzero B₀ hzB; omega
                  · have := hzero A₀ hzA; omega
                  · exact absurd (hadd_zero A₀ B₀ hzA hzB) (by rw [hz]; decide)
                · simp only [↓reduceIte]; split <;> split <;> omega
      exact h_list 0 Ps Qs

private theorem polyTower_totalDeg_neg_le_aux {p : Nat} :
    ∀ {n : Nat} (P : PolyTower p n), (PolyTower.neg P).totalDeg ≤ P.totalDeg
  | 0, _ => Nat.le_refl 0
  | n + 1, Ps => by
      have hneg_zero : ∀ {m : Nat} (R : PolyTower p m), R.isZero = true → (PolyTower.neg R).isZero = true := by
        intro m; induction m with
        | zero =>
            intro R hR
            simp only [PolyTower.isZero, decide_eq_true_eq] at hR ⊢
            change -(R : ZMod p) = 0; rw [hR, neg_zero]
        | succ m' ihM =>
            intro Rs hR
            change ((Rs : List (PolyTower p m')).map PolyTower.neg).all PolyTower.isZero = true
            rw [List.all_map]
            exact List.all_eq_true.mpr fun Q hQ => ihM Q (List.all_eq_true.mp hR Q hQ)
      have h_list : ∀ (j : Nat) (As : List (PolyTower p n)),
          PolyTower.listTotalDeg PolyTower.totalDeg j (As.map PolyTower.neg) ≤
            PolyTower.listTotalDeg PolyTower.totalDeg j As := by
        intro j As; induction As generalizing j with
        | nil => exact Nat.le_refl 0
        | cons A As ih =>
            simp only [List.map_cons, PolyTower.listTotalDeg]
            have hneg := polyTower_totalDeg_neg_le_aux A
            have htl := ih (j + 1)
            cases hzN : (PolyTower.neg A).isZero <;> cases hzA : A.isZero
            · simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · exact absurd (hneg_zero A hzA) (by rw [hzN]; decide)
            · simp only [↓reduceIte, Bool.false_eq_true]; omega
            · simp only [↓reduceIte]; exact htl
      exact h_list 0 Ps

/-- Every `mlePoly p A` has total degree at most `n`. -/
theorem mlePoly_totalDeg_le (p : Nat) :
    ∀ {n : Nat} (A : (Fin n → Bool) → Bool), (mlePoly p A).totalDeg ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, A => by
      let P₀ := mlePoly p (fun b' => A (consVec false b'))
      let P₁ := mlePoly p (fun b' => A (consVec true b'))
      have h0 : P₀.totalDeg ≤ n := mlePoly_totalDeg_le p _
      have h1 : P₁.totalDeg ≤ n := mlePoly_totalDeg_le p _
      have hsub : (PolyTower.sub P₁ P₀).totalDeg ≤ n := by
        have ha := polyTower_totalDeg_add_le_aux P₁ (PolyTower.neg P₀)
        have hn := polyTower_totalDeg_neg_le_aux P₀
        change (PolyTower.sub P₁ P₀).totalDeg ≤ _ at ha
        omega
      change PolyTower.listTotalDeg PolyTower.totalDeg 0 [P₀, PolyTower.sub P₁ P₀] ≤ n + 1
      simp only [PolyTower.listTotalDeg]
      split <;> split <;> omega

/-- Total degree of the canonical multilinear polynomial `mlePoly (algPrime n) (A n)` is at most `n`. -/
theorem mleExtFixed_totalDeg_le (A : BooleanOracle) (n : Nat) :
    (mlePoly (algPrime n) (A n)).totalDeg ≤ n :=
  mlePoly_totalDeg_le (algPrime n) (A n)

/-- Uniqueness of `mleExtFixed`: any coordinate-wise multilinear function over `ZMod (algPrime n)`
agreeing with `A n` on `{0, 1}^n` equals `mleExtFixed A n` everywhere. -/
theorem mleExtFixed_unique (A : BooleanOracle) (n : Nat)
    (f : (Fin n → ZMod (algPrime n)) → ZMod (algPrime n))
    (hf : IsCoordMultilinear (algPrime n) f)
    (hbool : ∀ b : Fin n → Bool, f (boolVec (algPrime n) b) = boolToZMod (algPrime n) (A n b)) :
    ∀ x : Fin n → ZMod (algPrime n), f x = mleExtFixed A n x :=
  mleExt_unique (algPrime_two_le n) (A n) f hf hbool

/-- Replace slice `m` of a `BooleanOracle` `base` by a single Boolean predicate `S`. -/
def spliceSlice (base : BooleanOracle) (m : Nat) (S : (Fin m → Bool) → Bool) : BooleanOracle :=
  fun d q => if h : d = m then S (h ▸ q) else base d q

/-- At dimension `m`, `spliceSlice base m S` equals `S`. -/
@[simp] theorem spliceSlice_self (base : BooleanOracle) (m : Nat) (S : (Fin m → Bool) → Bool)
    (q : Fin m → Bool) : spliceSlice base m S m q = S q := by
  simp [spliceSlice]

/-- At any dimension `d ≠ m`, `spliceSlice base m S` agrees with `base`. -/
theorem spliceSlice_ne (base : BooleanOracle) {m d : Nat} (h : d ≠ m)
    (S : (Fin m → Bool) → Bool) (q : Fin d → Bool) :
    spliceSlice base m S d q = base d q := by
  simp [spliceSlice, h]

/-- Splice `pairOracle A B` onto `base` at dimension `n + 1`, leaving all other dimensions unchanged. -/
def splicePairOracle (base : BooleanOracle) (n : Nat)
    (A B : (Fin n → Bool) → Bool) : BooleanOracle :=
  spliceSlice base (n + 1) (pairOracle A B)

/-- **Pair-Oracle Linearity Identity (`mleExtFixed_pairOracle`):**
For any `A, B : (Fin n → Bool) → Bool`, `b : ZMod (algPrime (n + 1))`, and `x`,
`mleExtFixed (splicePairOracle base n A B) (n + 1) (consVec b x)` equals
`(1 - b) * mleExt (algPrime (n + 1)) A x + b * mleExt (algPrime (n + 1)) B x`. -/
theorem mleExtFixed_pairOracle (base : BooleanOracle) {n : Nat}
    (A B : (Fin n → Bool) → Bool) (b : ZMod (algPrime (n + 1)))
    (x : Fin n → ZMod (algPrime (n + 1))) :
    mleExtFixed (splicePairOracle base n A B) (n + 1) (consVec b x) =
      (1 - b) * mleExt (algPrime (n + 1)) A x + b * mleExt (algPrime (n + 1)) B x := by
  unfold mleExtFixed splicePairOracle
  have hs : spliceSlice base (n + 1) (pairOracle A B) (n + 1) = pairOracle A B := by
    funext q; exact spliceSlice_self base (n + 1) (pairOracle A B) q
  rw [hs, mleExt_pairOracle, consVec_zero, tail_consVec]

/-- On a diagonal pair oracle `pairOracle A A`, the multilinear extension at `(b, x)` is
independent of `b` and equals `mleExt (algPrime (n + 1)) A x`. -/
theorem mleExtFixed_pairOracle_diag (base : BooleanOracle) {n : Nat}
    (A : (Fin n → Bool) → Bool) (b : ZMod (algPrime (n + 1)))
    (x : Fin n → ZMod (algPrime (n + 1))) :
    mleExtFixed (splicePairOracle base n A A) (n + 1) (consVec b x) =
      mleExt (algPrime (n + 1)) A x := by
  rw [mleExtFixed_pairOracle]; ring

/-- **Hybrid-Oracle Identity (`mleExtFixed_hybrid_eq`):**
Whenever `mleExt (algPrime (n + 1)) A x = mleExt (algPrime (n + 1)) B x`, the hybrid
pair oracle `pairOracle A B` agrees identically with `pairOracle A A` at `(b, x)` for
every `b ∈ ZMod (algPrime (n + 1))`. -/
theorem mleExtFixed_hybrid_eq (base : BooleanOracle) {n : Nat}
    (A B : (Fin n → Bool) → Bool) (b : ZMod (algPrime (n + 1)))
    (x : Fin n → ZMod (algPrime (n + 1)))
    (hEq : mleExt (algPrime (n + 1)) A x = mleExt (algPrime (n + 1)) B x) :
    mleExtFixed (splicePairOracle base n A B) (n + 1) (consVec b x) =
      mleExtFixed (splicePairOracle base n A A) (n + 1) (consVec b x) := by
  rw [mleExtFixed_pairOracle, mleExtFixed_pairOracle_diag, ← hEq]; ring

/-- At any dimension `d ≠ n + 1`, `mleExtFixed (splicePairOracle base n A B) d` agrees
identically with `mleExtFixed base d`. -/
theorem mleExtFixed_splicePairOracle_ne (base : BooleanOracle) {n d : Nat} (hd : d ≠ n + 1)
    (A B : (Fin n → Bool) → Bool) (pt : Fin d → ZMod (algPrime d)) :
    mleExtFixed (splicePairOracle base n A B) d pt = mleExtFixed base d pt := by
  unfold mleExtFixed splicePairOracle
  have hslice : spliceSlice base (n + 1) (pairOracle A B) d = base d := by
    funext q; exact spliceSlice_ne base hd (pairOracle A B) q
  rw [hslice]

/-- Convert a binary word `w : List Bool` into a vector `Fin w.length → Bool`. -/
def wordToVec (w : List Bool) : Fin w.length → Bool :=
  fun i => w[i.1]'i.2

/-- Round-trip identity `vecToWord (wordToVec w) = w`. -/
@[simp] theorem vecToWord_wordToVec : ∀ w : List Bool, vecToWord (wordToVec w) = w
  | [] => rfl
  | b :: bs => by
      change b :: vecToWord (wordToVec bs) = b :: bs
      rw [vecToWord_wordToVec bs]

/-- Indexing into `vecToWord v` recovers `v i`. -/
theorem vecToWord_getElem_eq {n : Nat} (v : Fin n → Bool) (i : Fin n) :
    let w := vecToWord v
    w[i.1]'(by rw [vecToWord_length]; exact i.2) = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      refine Fin.cases rfl (fun j => ?_) i
      exact ih (Fin.tail v) j

/-- Concatenate two vectors `u : Fin n → α` and `v : Fin m → α` into `Fin (n + m) → α`. -/
def appendVec {α : Type} {n m : Nat} (u : Fin n → α) (v : Fin m → α) : Fin (n + m) → α :=
  fun i => if h : i.1 < n then u ⟨i.1, h⟩ else v ⟨i.1 - n, by omega⟩

/-- Extract the prefix `Fin n → α` from `Fin (n + m) → α`. -/
def fstVec {α : Type} {n m : Nat} (z : Fin (n + m) → α) : Fin n → α :=
  fun i => z ⟨i.1, by omega⟩

/-- Extract the suffix `Fin m → α` from `Fin (n + m) → α`. -/
def sndVec {α : Type} {n m : Nat} (z : Fin (n + m) → α) : Fin m → α :=
  fun j => z ⟨n + j.1, by omega⟩

/-- Prefix projection of `appendVec u v` recovers `u`. -/
@[simp] theorem fstVec_appendVec {α : Type} {n m : Nat} (u : Fin n → α) (v : Fin m → α) :
    fstVec (appendVec u v) = u := by
  funext i; simp [fstVec, appendVec, i.2]

/-- Suffix projection of `appendVec u v` recovers `v`. -/
@[simp] theorem sndVec_appendVec {α : Type} {n m : Nat} (u : Fin n → α) (v : Fin m → α) :
    sndVec (appendVec u v) = v := by
  funext j
  have hnot : ¬ (n + j.1 < n) := by omega
  simp [sndVec, appendVec, hnot]

/-- Reassembling `appendVec (fstVec z) (sndVec z)` recovers `z`. -/
@[simp] theorem appendVec_fst_snd {α : Type} {n m : Nat} (z : Fin (n + m) → α) :
    appendVec (fstVec z) (sndVec z) = z := by
  funext i
  by_cases h : i.1 < n
  · simp [appendVec, fstVec, h]
  · simp only [appendVec, sndVec, h, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega

/-! ## Section 2: Clocked Multi-Register Oracle Machine (`AlgOracleMachine`) -/

/-- Finite instruction set for the clocked multi-register, witness-tape, work-tape, and
query-tape oracle machine `AlgOracleMachine`, supporting arithmetic, modular reduction,
`algPrime` lookup, conditional branching, and `Õ`-oracle queries. -/
inductive AlgInstr : Type where
  -- Halt and return Boolean `regs r ≠ 0`.
  | halt (r : Fin 8)
  -- Load immediate constant `c` into register `dst`.
  | loadConst (dst : Fin 8) (c : Nat)
  -- Copy register `src` into register `dst`.
  | mov (dst src : Fin 8)
  -- Load `input.length` into register `dst`.
  | inputLen (dst : Fin 8)
  -- Read `input[regs idx]` (`1` for `true`, `0` for `false` or out-of-bounds) into `dst`.
  | readInput (dst idx : Fin 8)
  -- Load `witness.length` into register `dst`.
  | witnessLen (dst : Fin 8)
  -- Read `witness[regs idx]` (`1` for `true`, `0` for `false` or out-of-bounds) into `dst`.
  | readWitness (dst idx : Fin 8)
  -- Load `work (regs addr)` into `dst`.
  | loadWork (dst addr : Fin 8)
  -- Store `regs val` into `work (regs addr)`.
  | storeWork (addr val : Fin 8)
  -- Register addition `regs dst := regs a + regs b`.
  | add (dst a b : Fin 8)
  -- Truncated subtraction `regs dst := regs a - regs b`.
  | sub (dst a b : Fin 8)
  -- Register multiplication `regs dst := regs a * regs b`.
  | mul (dst a b : Fin 8)
  -- Euclidean division `regs dst := regs a / regs b`.
  | div (dst a b : Fin 8)
  -- Remainder `regs dst := regs a % regs b`.
  | mod (dst a b : Fin 8)
  -- Load canonical prime `algPrime (regs dim)` into `dst`.
  | loadPrime (dst dim : Fin 8)
  -- Jump to `target` if `regs r = 0`, else advance `pc + 1`.
  | jz (r : Fin 8) (target : Nat)
  -- Jump to `target` if `regs a = regs b`, else advance `pc + 1`.
  | jeq (a b : Fin 8) (target : Nat)
  -- Unconditional jump to `target`.
  | jmp (target : Nat)
  -- Reset the query buffer `qbuf := []`.
  | clearQuery
  -- Append `regs r` to the query buffer `qbuf`.
  | pushQuery (r : Fin 8)
  -- Query `Õ` at dimension `m := qbuf.length` and point `qbuf[i] (mod algPrime m)`.
  | queryOracle (dst : Fin 8)
  deriving DecidableEq

/-- A concrete clocked oracle machine specified by a finite instruction list. -/
structure AlgOracleMachine where
  -- Finite instruction sequence indexed by `pc : Nat`.
  code : List AlgInstr
  deriving DecidableEq

/-- Instantaneous configuration of an `AlgOracleMachine`. -/
structure AlgMachState where
  -- Program counter into `M.code`.
  pc : Nat
  -- Eight natural-number registers (`0..7`).
  regs : Fin 8 → Nat
  -- Read-only binary input tape.
  input : List Bool
  -- Read-only binary witness tape (empty `[]` for deterministic machines).
  witness : List Bool
  -- Random-access work tape.
  work : Nat → Nat
  -- Accumulated coordinate buffer for the next `queryOracle` call.
  qbuf : List Nat
  -- Halted Boolean output (`none` while still running).
  halted : Option Bool

/-- Update register `r` of a register file `regs : Fin 8 → Nat` to `v`. -/
def setReg (regs : Fin 8 → Nat) (r : Fin 8) (v : Nat) : Fin 8 → Nat :=
  fun i => if i = r then v else regs i

/-- Reading back the updated register returns `v`. -/
@[simp] theorem setReg_same (regs : Fin 8 → Nat) (r : Fin 8) (v : Nat) :
    setReg regs r v r = v := by simp [setReg]

/-- Reading a distinct register after `setReg` returns its previous value. -/
theorem setReg_ne (regs : Fin 8 → Nat) {r r' : Fin 8} (h : r' ≠ r) (v : Nat) :
    setReg regs r v r' = regs r' := by simp [setReg, h]

/-- Update a work tape `work : Nat → Nat` at address `addr` to `v`. -/
def setWork (work : Nat → Nat) (addr v : Nat) : Nat → Nat :=
  fun k => if k = addr then v else work k

/-- Convert a query buffer `qbuf : List Nat` into a field vector in
`Fin qbuf.length → ZMod (algPrime qbuf.length)`. -/
def qbufToPoint (qbuf : List Nat) : Fin qbuf.length → ZMod (algPrime qbuf.length) :=
  fun i => ((qbuf[i.1]'i.2 : Nat) : ZMod (algPrime qbuf.length))

/-- Initial configuration of an `AlgOracleMachine` on binary input `x`, optional binary
witness `w`, and optional initial work-tape contents `initWork`. -/
def initAlgState (x : List Bool) (w : List Bool := []) (initWork : Nat → Nat := fun _ => 0) :
    AlgMachState where
  pc := 0
  regs := fun _ => 0
  input := x
  witness := w
  work := initWork
  qbuf := []
  halted := none

/-- Single deterministic step of `M : AlgOracleMachine` with algebraic oracle `Õ`. -/
def stepAlgMachine (M : AlgOracleMachine) (Õ : AlgOracle) (st : AlgMachState) : AlgMachState :=
  match st.halted with
  | some _ => st
  | none =>
      match M.code[st.pc]? with
      | none => { st with halted := some false }
      | some instr =>
          match instr with
          | .halt r => { st with halted := some (decide (st.regs r ≠ 0)) }
          | .loadConst dst c => { st with pc := st.pc + 1, regs := setReg st.regs dst c }
          | .mov dst src => { st with pc := st.pc + 1, regs := setReg st.regs dst (st.regs src) }
          | .inputLen dst => { st with pc := st.pc + 1, regs := setReg st.regs dst st.input.length }
          | .readInput dst idx =>
              let bit := match st.input[st.regs idx]? with | some true => 1 | _ => 0
              { st with pc := st.pc + 1, regs := setReg st.regs dst bit }
          | .witnessLen dst =>
              { st with pc := st.pc + 1, regs := setReg st.regs dst st.witness.length }
          | .readWitness dst idx =>
              let bit := match st.witness[st.regs idx]? with | some true => 1 | _ => 0
              { st with pc := st.pc + 1, regs := setReg st.regs dst bit }
          | .loadWork dst addr =>
              { st with pc := st.pc + 1, regs := setReg st.regs dst (st.work (st.regs addr)) }
          | .storeWork addr val =>
              { st with pc := st.pc + 1, work := setWork st.work (st.regs addr) (st.regs val) }
          | .add dst a b =>
              { st with pc := st.pc + 1, regs := setReg st.regs dst (st.regs a + st.regs b) }
          | .sub dst a b =>
              { st with pc := st.pc + 1, regs := setReg st.regs dst (st.regs a - st.regs b) }
          | .mul dst a b =>
              { st with pc := st.pc + 1, regs := setReg st.regs dst (st.regs a * st.regs b) }
          | .div dst a b =>
              { st with pc := st.pc + 1, regs := setReg st.regs dst (st.regs a / st.regs b) }
          | .mod dst a b =>
              { st with pc := st.pc + 1, regs := setReg st.regs dst (st.regs a % st.regs b) }
          | .loadPrime dst dim =>
              { st with pc := st.pc + 1, regs := setReg st.regs dst (algPrime (st.regs dim)) }
          | .jz r target =>
              { st with pc := if st.regs r = 0 then target else st.pc + 1 }
          | .jeq a b target =>
              { st with pc := if st.regs a = st.regs b then target else st.pc + 1 }
          | .jmp target => { st with pc := target }
          | .clearQuery => { st with pc := st.pc + 1, qbuf := [] }
          | .pushQuery r => { st with pc := st.pc + 1, qbuf := st.qbuf ++ [st.regs r] }
          | .queryOracle dst =>
              let ans := (Õ st.qbuf.length (qbufToPoint st.qbuf)).val
              { st with pc := st.pc + 1, regs := setReg st.regs dst ans }

/-- Execute `t` steps of `M` starting from `st`. -/
def runAlgMachineSteps (M : AlgOracleMachine) (Õ : AlgOracle) : Nat → AlgMachState → AlgMachState
  | 0, st => st
  | t + 1, st => runAlgMachineSteps M Õ t (stepAlgMachine M Õ st)

/-- Clocked deterministic evaluation of `M` on binary input `x` for `T` steps. -/
def runAlgMachine (M : AlgOracleMachine) (Õ : AlgOracle) (x : List Bool) (T : Nat) : Option Bool :=
  (runAlgMachineSteps M Õ T (initAlgState x)).halted

/-- Clocked verifier evaluation of `M` on binary input `x` and binary witness `w` for `T` steps. -/
def runAlgMachineWithWitness (M : AlgOracleMachine) (Õ : AlgOracle) (x w : List Bool) (T : Nat) :
    Option Bool :=
  (runAlgMachineSteps M Õ T (initAlgState x w)).halted

/-- Step composition law for `runAlgMachineSteps`. -/
theorem runAlgMachineSteps_add (M : AlgOracleMachine) (Õ : AlgOracle) (t₁ t₂ : Nat)
    (st : AlgMachState) :
    runAlgMachineSteps M Õ (t₁ + t₂) st =
      runAlgMachineSteps M Õ t₂ (runAlgMachineSteps M Õ t₁ st) := by
  induction t₁ generalizing st with
  | zero => simp [runAlgMachineSteps]
  | succ k ih =>
      rw [Nat.succ_add, runAlgMachineSteps, runAlgMachineSteps, ih]

/-- Once halted, `stepAlgMachine` leaves the configuration unchanged. -/
theorem stepAlgMachine_of_halted (M : AlgOracleMachine) (Õ : AlgOracle) {st : AlgMachState}
    {b : Bool} (h : st.halted = some b) : stepAlgMachine M Õ st = st := by
  simp [stepAlgMachine, h]

/-- Once halted, `runAlgMachineSteps` preserves the halted configuration for any additional steps. -/
theorem runAlgMachineSteps_of_halted (M : AlgOracleMachine) (Õ : AlgOracle) :
    ∀ (t : Nat) {st : AlgMachState} {b : Bool}, st.halted = some b →
      runAlgMachineSteps M Õ t st = st
  | 0, _, _, _ => rfl
  | t + 1, st, b, h => by
      rw [runAlgMachineSteps, stepAlgMachine_of_halted M Õ h]
      exact runAlgMachineSteps_of_halted M Õ t h

/-- Halted monotonicity: if `M` halts with `some b` within `T₁ ≤ T₂` steps, it returns `some b`
within `T₂` steps as well. -/
theorem runAlgMachine_mono (M : AlgOracleMachine) (Õ : AlgOracle) (x : List Bool)
    {T₁ T₂ : Nat} (hle : T₁ ≤ T₂) {b : Bool} (h : runAlgMachine M Õ x T₁ = some b) :
    runAlgMachine M Õ x T₂ = some b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  unfold runAlgMachine at h ⊢
  rw [runAlgMachineSteps_add, runAlgMachineSteps_of_halted M Õ d h, h]

/-- Each step increases `qbuf.length` by at most `1`. -/
theorem stepAlgMachine_qbuf_le (M : AlgOracleMachine) (Õ : AlgOracle) (st : AlgMachState) :
    (stepAlgMachine M Õ st).qbuf.length ≤ st.qbuf.length + 1 := by
  unfold stepAlgMachine
  cases hh : st.halted with
  | some _ => simp
  | none =>
      simp only
      cases hm : M.code[st.pc]? with
      | none => simp
      | some instr => cases instr <;> simp

/-- After `t` steps from `st`, `qbuf.length ≤ st.qbuf.length + t`. -/
theorem runAlgMachineSteps_qbuf_le (M : AlgOracleMachine) (Õ : AlgOracle) :
    ∀ (t : Nat) (st : AlgMachState),
      (runAlgMachineSteps M Õ t st).qbuf.length ≤ st.qbuf.length + t
  | 0, _ => Nat.le_refl _
  | t + 1, st => by
      rw [runAlgMachineSteps]
      have h1 := runAlgMachineSteps_qbuf_le M Õ t (stepAlgMachine M Õ st)
      have h2 := stepAlgMachine_qbuf_le M Õ st
      omega

/-- After `t` steps from `initAlgState x w`, the query buffer has length at most `t`. -/
theorem runAlgMachine_qbuf_le (M : AlgOracleMachine) (Õ : AlgOracle)
    (x w : List Bool) (t : Nat) :
    (runAlgMachineSteps M Õ t (initAlgState x w)).qbuf.length ≤ t := by
  simpa [initAlgState] using runAlgMachineSteps_qbuf_le M Õ t (initAlgState x w)

/-- Maximum work-tape address accessed or query-buffer length used during a `t`-step run. -/
def runAlgMachineSpace (M : AlgOracleMachine) (Õ : AlgOracle) : Nat → AlgMachState → Nat
  | 0, st => st.qbuf.length
  | t + 1, st =>
      let here := match st.halted with
        | some _ => st.qbuf.length
        | none => match M.code[st.pc]? with
          | some (.loadWork _ addr) => max st.qbuf.length (st.regs addr + 1)
          | some (.storeWork addr _) => max st.qbuf.length (st.regs addr + 1)
          | _ => st.qbuf.length
      max here (runAlgMachineSpace M Õ t (stepAlgMachine M Õ st))

/-- **Clocked Deterministic Polynomial Time (`InAlgP Õ L`):** `L` is decided by an
`AlgOracleMachine` with algebraic oracle `Õ` in at most `c * (|x| + 2) ^ k` steps. -/
def InAlgP (Õ : AlgOracle) (L : List Bool → Bool) : Prop :=
  ∃ (M : AlgOracleMachine) (c k : Nat), ∀ x : List Bool,
    runAlgMachine M Õ x (c * (x.length + 2) ^ k) = some (L x)

/-- **Clocked Nondeterministic Polynomial Time (`InAlgNP A L`):** `L x = true` iff there exists
a polynomial-length witness `w` accepted by a clocked `AlgOracleMachine` verifier with Boolean
oracle `boolOracleAsAlg A`. -/
def InAlgNP (A : BooleanOracle) (L : List Bool → Bool) : Prop :=
  ∃ (V : AlgOracleMachine) (c_w k_w c_v k_v : Nat), ∀ x : List Bool,
    L x = true ↔ ∃ w : List Bool,
      w.length ≤ c_w * (x.length + 2) ^ k_w ∧
      runAlgMachineWithWitness V (boolOracleAsAlg A) x w (c_v * (x.length + 2) ^ k_v) = some true

/-- **Clocked Co-Nondeterministic Polynomial Time (`InAlgCoNP A L`):** `L` is in `coNP^A` iff
its complement `!L` lies in `InAlgNP A`. -/
def InAlgCoNP (A : BooleanOracle) (L : List Bool → Bool) : Prop :=
  InAlgNP A (fun x => !L x)

/-- **Clocked Polynomial Space (`InAlgPSPACE A L`):** `L` is decided by an `AlgOracleMachine`
with Boolean oracle `boolOracleAsAlg A` using work/query space at most `S = c * (|x| + 2) ^ k`
within `2 ^ S` steps. -/
def InAlgPSPACE (A : BooleanOracle) (L : List Bool → Bool) : Prop :=
  ∃ (M : AlgOracleMachine) (c k : Nat), ∀ x : List Bool,
    let S := c * (x.length + 2) ^ k
    runAlgMachine M (boolOracleAsAlg A) x (2 ^ S) = some (L x) ∧
      runAlgMachineSpace M (boolOracleAsAlg A) (2 ^ S) (initAlgState x) ≤ S

/-- **Clocked Interactive Proofs (`InAlgIP Õ L`):** `L` is verified by a clocked
polynomial-time `AlgOracleMachine` verifier `V` interacting over `n`-round algebraic
transcripts over `ZMod (algPrime (dim x))`, achieving completeness `1` on yes-instances
and soundness error strictly less than `2 ^ (-dim x)` on no-instances. -/
def InAlgIP (Õ : AlgOracle) (L : List Bool → Bool) : Prop :=
  ∃ (V : AlgOracleMachine) (c k : Nat) (dim : List Bool → Nat)
    (Prover : (x : List Bool) → Type)
    (encodeTranscript : (x : List Bool) → Prover x → (Fin (dim x) → ZMod (algPrime (dim x))) →
      Nat → Nat),
    ∀ x : List Bool,
      let n := dim x
      let p := algPrime n
      let run (P : Prover x) (r : Fin n → ZMod p) : Option Bool :=
        (runAlgMachineSteps V Õ (c * (x.length + n + 2) ^ k)
          (initAlgState x [] (encodeTranscript x P r))).halted
      (L x = true → ∃ P : Prover x, ∀ r : Fin n → ZMod p, run P r = some true) ∧
      (L x = false → ∀ P : Prover x,
        2 ^ n * ((allFieldPoints p n).filter fun r => run P r == some true).length < p ^ n)

/-- Every deterministic language in `InAlgP (boolOracleAsAlg A)` belongs to `InAlgNP A`. -/
theorem inAlgP_subseteq_inAlgNP {A : BooleanOracle} {L : List Bool → Bool}
    (h : InAlgP (boolOracleAsAlg A) L) : InAlgNP A L := by
  obtain ⟨M, c, k, hM⟩ := h
  refine ⟨M, 0, 0, c, k, fun x => ⟨fun hL => ⟨[], by simp, ?_⟩, fun ⟨w, hw, hrun⟩ => ?_⟩⟩
  · have := hM x; rw [hL] at this; exact this
  · have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
    subst hw0
    have := hM x
    change runAlgMachine M (boolOracleAsAlg A) x (c * (x.length + 2) ^ k) = some true at hrun
    rw [this] at hrun
    exact Option.some.inj hrun

/-- Transform an `AlgOracleMachine` `M` into `complementMachine M`, which runs identically
to `M` and negates every halting outcome (both explicit `halt r` and out-of-bounds implicit
`false`) using a constant `+ 4`-step epilogue trampoline. -/
def complementMachine (M : AlgOracleMachine) : AlgOracleMachine :=
  let n := M.code.length
  let body := M.code.map fun instr =>
    match instr with
    | .halt r => .jmp (n + 1 + 2 * r.val)
    | .jz r t => .jz r (if t < n then t else n)
    | .jeq a b t => .jeq a b (if t < n then t else n)
    | .jmp t => .jmp (if t < n then t else n)
    | other => other
  let epilogue : List AlgInstr :=
    [.jmp (n + 19)] ++
    (List.finRange 8).flatMap (fun r => [.jz r (n + 19), .jmp (n + 17)]) ++
    [.loadConst 0 0, .halt 0, .loadConst 0 1, .halt 0]
  { code := body ++ epilogue }

private theorem complementMachine_epilogue_get (M : AlgOracleMachine) :
    let C := complementMachine M
    let n := M.code.length
    C.code[n]? = some (.jmp (n + 19)) ∧
    (∀ r : Fin 8,
      C.code[n + 1 + 2 * r.val]? = some (.jz r (n + 19)) ∧
      C.code[n + 1 + 2 * r.val + 1]? = some (.jmp (n + 17))) ∧
    C.code[n + 17]? = some (.loadConst 0 0) ∧
    C.code[n + 18]? = some (.halt 0) ∧
    C.code[n + 19]? = some (.loadConst 0 1) ∧
    C.code[n + 20]? = some (.halt 0) := by
  intro C n
  have hbody : (M.code.map fun instr : AlgInstr =>
      match instr with
      | .halt r => AlgInstr.jmp (n + 1 + 2 * r.val)
      | .jz r t => AlgInstr.jz r (if t < n then t else n)
      | .jeq a b t => AlgInstr.jeq a b (if t < n then t else n)
      | .jmp t => AlgInstr.jmp (if t < n then t else n)
      | other => other).length = n := by simp [n]
  let epi : List AlgInstr :=
    [AlgInstr.jmp (n + 19)] ++
      (List.finRange 8).flatMap (fun r => [AlgInstr.jz r (n + 19), AlgInstr.jmp (n + 17)]) ++
      [AlgInstr.loadConst 0 0, AlgInstr.halt 0, AlgInstr.loadConst 0 1, AlgInstr.halt 0]
  have hepi_at : ∀ k, C.code[n + k]? = epi[k]? := by
    intro k
    dsimp only [C, complementMachine, epi]
    rw [List.getElem?_append_right (by rw [hbody]; omega)]
    rw [hbody, Nat.add_sub_cancel_left]
  refine ⟨by simpa [epi] using hepi_at 0, fun r => ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hepi_at (1 + 2 * r.val)
    have h2 := hepi_at (1 + 2 * r.val + 1)
    rw [show n + (1 + 2 * r.val) = n + 1 + 2 * r.val by omega] at h1
    rw [show n + (1 + 2 * r.val + 1) = n + 1 + 2 * r.val + 1 by omega] at h2
    rw [h1, h2]
    dsimp only [epi]
    fin_cases r <;> exact ⟨rfl, rfl⟩
  · simpa [epi] using hepi_at 17
  · simpa [epi] using hepi_at 18
  · simpa [epi] using hepi_at 19
  · simpa [epi] using hepi_at 20

private theorem complementMachine_sim (M : AlgOracleMachine) (Õ : AlgOracle) :
    ∀ (t : Nat) (st : AlgMachState) (b : Bool),
      st.halted = none →
      (runAlgMachineSteps M Õ t st).halted = some b →
      (runAlgMachineSteps (complementMachine M) Õ (t + 4)
        (if st.pc < M.code.length then st else { st with pc := M.code.length })).halted =
        some (!b)
  | 0, st, _, hnone, hrun => by simp [runAlgMachineSteps, hnone] at hrun
  | t + 1, st, b, hnone, hrun => by
      let C := complementMachine M
      let n := M.code.length
      obtain ⟨he0, her, he17, he18, he19, he20⟩ := complementMachine_epilogue_get M
      have hret_false (s : AlgMachState) (hs : s.halted = none) (hpc : s.pc = n + 17)
          (k : Nat) (hk : 2 ≤ k) :
          (runAlgMachineSteps C Õ k s).halted = some false := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [runAlgMachineSteps_add]
        have hstep1 : stepAlgMachine C Õ s =
            { s with pc := n + 18, regs := setReg s.regs 0 0 } := by
          simp [stepAlgMachine, hs, hpc, C, n, he17]
        have hstep2 : stepAlgMachine C Õ { s with pc := n + 18, regs := setReg s.regs 0 0 } =
            { s with pc := n + 18, regs := setReg s.regs 0 0, halted := some false } := by
          simp [stepAlgMachine, hs, C, n, he18]
        have h2 : (runAlgMachineSteps C Õ 2 s).halted = some false := by
          simp [runAlgMachineSteps, hstep1, hstep2]
        rw [runAlgMachineSteps_of_halted C Õ d h2, h2]
      have hret_true (s : AlgMachState) (hs : s.halted = none) (hpc : s.pc = n + 19)
          (k : Nat) (hk : 2 ≤ k) :
          (runAlgMachineSteps C Õ k s).halted = some true := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [runAlgMachineSteps_add]
        have hstep1 : stepAlgMachine C Õ s =
            { s with pc := n + 20, regs := setReg s.regs 0 1 } := by
          simp [stepAlgMachine, hs, hpc, C, n, he19]
        have hstep2 : stepAlgMachine C Õ { s with pc := n + 20, regs := setReg s.regs 0 1 } =
            { s with pc := n + 20, regs := setReg s.regs 0 1, halted := some true } := by
          simp [stepAlgMachine, hs, C, n, he20]
        have h2 : (runAlgMachineSteps C Õ 2 s).halted = some true := by
          simp [runAlgMachineSteps, hstep1, hstep2]
        rw [runAlgMachineSteps_of_halted C Õ d h2, h2]
      by_cases hpc : st.pc < n
      · simp only [show M.code.length = n from rfl, hpc, ↓reduceIte]
        have hgetC : C.code[st.pc]? =
            some (match M.code[st.pc]'hpc with
              | .halt r => .jmp (n + 1 + 2 * r.val)
              | .jz r tgt => .jz r (if tgt < n then tgt else n)
              | .jeq a' b' tgt => .jeq a' b' (if tgt < n then tgt else n)
              | .jmp tgt => .jmp (if tgt < n then tgt else n)
              | other => other) := by
          dsimp only [C, complementMachine]
          rw [List.getElem?_append_left (by simp [n, hpc]), List.getElem?_map,
            List.getElem?_eq_getElem hpc, Option.map_some]
        cases hinst : M.code[st.pc]'hpc with
        | halt r =>
            have hstepM : stepAlgMachine M Õ st = { st with halted := some (decide (st.regs r ≠ 0)) } := by
              simp [stepAlgMachine, hnone, List.getElem?_eq_getElem hpc, hinst]
            rw [runAlgMachineSteps, hstepM, runAlgMachineSteps_of_halted M Õ t rfl] at hrun
            have hb : b = decide (st.regs r ≠ 0) := (Option.some.inj hrun).symm
            rw [hb]
            have hs1 : stepAlgMachine C Õ st = { st with pc := n + 1 + 2 * r.val } := by
              simp [stepAlgMachine, hnone, hgetC, hinst]
            have hs2 : stepAlgMachine C Õ { st with pc := n + 1 + 2 * r.val } =
                { st with pc := if st.regs r = 0 then n + 19 else n + 1 + 2 * r.val + 1 } := by
              simp [stepAlgMachine, hnone, C, n, (her r).1]
            change (runAlgMachineSteps C Õ (t + 1 + 4) st).halted = _
            rw [show t + 1 + 4 = (t + 4) + 1 by omega, runAlgMachineSteps, hs1,
              show t + 4 = (t + 3) + 1 by omega, runAlgMachineSteps, hs2]
            by_cases hzr : st.regs r = 0
            · simp only [hzr, ↓reduceIte, ne_eq, not_true_eq_false, decide_false, Bool.not_false]
              exact hret_true { st with pc := n + 19 } hnone rfl (t + 3) (by omega)
            · simp only [hzr, ↓reduceIte, ne_eq, not_false_eq_true, decide_true, Bool.not_true]
              have hs3 : stepAlgMachine C Õ { st with pc := n + 1 + 2 * r.val + 1 } =
                  { st with pc := n + 17 } := by
                simp [stepAlgMachine, hnone, C, n, (her r).2]
              rw [show t + 3 = (t + 2) + 1 by omega, runAlgMachineSteps, hs3]
              exact hret_false { st with pc := n + 17 } hnone rfl (t + 2) (by omega)
        | jz r tgt =>
            have hstepM : stepAlgMachine M Õ st =
                { st with pc := if st.regs r = 0 then tgt else st.pc + 1 } := by
              simp [stepAlgMachine, hnone, List.getElem?_eq_getElem hpc, hinst]
            have hstepC : stepAlgMachine C Õ st =
                { st with pc := if st.regs r = 0 then (if tgt < n then tgt else n) else st.pc + 1 } := by
              simp [stepAlgMachine, hnone, hgetC, hinst]
            rw [runAlgMachineSteps, hstepM] at hrun
            have ih := complementMachine_sim M Õ t
              { st with pc := if st.regs r = 0 then tgt else st.pc + 1 } b hnone hrun
            change (runAlgMachineSteps C Õ (t + 1 + 4) st).halted = _
            rw [show t + 1 + 4 = (t + 4) + 1 by omega, runAlgMachineSteps, hstepC]
            by_cases hzr : st.regs r = 0
            · simp only [hzr, ↓reduceIte] at ih ⊢
              by_cases htgt : tgt < n
              · simpa [show M.code.length = n from rfl, htgt] using ih
              · simpa [show M.code.length = n from rfl, htgt] using ih
            · simp only [hzr, ↓reduceIte] at ih ⊢
              by_cases hnext : st.pc + 1 < n
              · simpa [show M.code.length = n from rfl, hnext] using ih
              · have heq : st.pc + 1 = n := by omega
                simpa [show M.code.length = n from rfl, hnext, heq] using ih
        | jeq a' b' tgt =>
            have hstepM : stepAlgMachine M Õ st =
                { st with pc := if st.regs a' = st.regs b' then tgt else st.pc + 1 } := by
              simp [stepAlgMachine, hnone, List.getElem?_eq_getElem hpc, hinst]
            have hstepC : stepAlgMachine C Õ st =
                { st with pc := if st.regs a' = st.regs b' then (if tgt < n then tgt else n) else st.pc + 1 } := by
              simp [stepAlgMachine, hnone, hgetC, hinst]
            rw [runAlgMachineSteps, hstepM] at hrun
            have ih := complementMachine_sim M Õ t
              { st with pc := if st.regs a' = st.regs b' then tgt else st.pc + 1 } b hnone hrun
            change (runAlgMachineSteps C Õ (t + 1 + 4) st).halted = _
            rw [show t + 1 + 4 = (t + 4) + 1 by omega, runAlgMachineSteps, hstepC]
            by_cases hab : st.regs a' = st.regs b'
            · simp only [hab, ↓reduceIte] at ih ⊢
              by_cases htgt : tgt < n
              · simpa [show M.code.length = n from rfl, htgt] using ih
              · simpa [show M.code.length = n from rfl, htgt] using ih
            · simp only [hab, ↓reduceIte] at ih ⊢
              by_cases hnext : st.pc + 1 < n
              · simpa [show M.code.length = n from rfl, hnext] using ih
              · have heq : st.pc + 1 = n := by omega
                simpa [show M.code.length = n from rfl, hnext, heq] using ih
        | jmp tgt =>
            have hstepM : stepAlgMachine M Õ st = { st with pc := tgt } := by
              simp [stepAlgMachine, hnone, List.getElem?_eq_getElem hpc, hinst]
            have hstepC : stepAlgMachine C Õ st = { st with pc := if tgt < n then tgt else n } := by
              simp [stepAlgMachine, hnone, hgetC, hinst]
            rw [runAlgMachineSteps, hstepM] at hrun
            have ih := complementMachine_sim M Õ t { st with pc := tgt } b hnone hrun
            change (runAlgMachineSteps C Õ (t + 1 + 4) st).halted = _
            rw [show t + 1 + 4 = (t + 4) + 1 by omega, runAlgMachineSteps, hstepC]
            by_cases htgt : tgt < n
            · simpa [show M.code.length = n from rfl, htgt] using ih
            · simpa [show M.code.length = n from rfl, htgt] using ih
        | loadConst _ _ | mov _ _ | inputLen _ | readInput _ _ | witnessLen _ | readWitness _ _
        | loadWork _ _ | storeWork _ _ | add _ _ _ | sub _ _ _ | mul _ _ _ | div _ _ _ | mod _ _ _
        | loadPrime _ _ | clearQuery | pushQuery _ | queryOracle _ =>
            have hstep_eq : stepAlgMachine C Õ st = stepAlgMachine M Õ st := by
              simp [stepAlgMachine, hnone, List.getElem?_eq_getElem hpc, hgetC, hinst]
            have hpc_next : (stepAlgMachine M Õ st).pc = st.pc + 1 := by
              simp [stepAlgMachine, hnone, List.getElem?_eq_getElem hpc, hinst]
            have hnone_next : (stepAlgMachine M Õ st).halted = none := by
              simp [stepAlgMachine, hnone, List.getElem?_eq_getElem hpc, hinst]
            rw [runAlgMachineSteps] at hrun
            have ih := complementMachine_sim M Õ t (stepAlgMachine M Õ st) b hnone_next hrun
            change (runAlgMachineSteps C Õ (t + 1 + 4) st).halted = _
            rw [show t + 1 + 4 = (t + 4) + 1 by omega, runAlgMachineSteps, hstep_eq]
            by_cases hnext : st.pc + 1 < n
            · simpa [show M.code.length = n from rfl, hpc_next, hnext] using ih
            · have heq : st.pc + 1 = n := by omega
              have hst_eq : { stepAlgMachine M Õ st with pc := n } = stepAlgMachine M Õ st := by
                cases hsm : stepAlgMachine M Õ st with
                | mk p r i w wk q h =>
                    simp only [hsm] at hpc_next
                    simp [hpc_next, heq]
              simp only [show M.code.length = n from rfl, hpc_next, hnext, ↓reduceIte] at ih
              rwa [hst_eq] at ih
      · simp only [show M.code.length = n from rfl, hpc, ↓reduceIte]
        have hnoneM : M.code[st.pc]? = none := List.getElem?_eq_none (by omega)
        have hstepM : stepAlgMachine M Õ st = { st with halted := some false } := by
          simp [stepAlgMachine, hnone, hnoneM]
        rw [runAlgMachineSteps, hstepM, runAlgMachineSteps_of_halted M Õ t rfl] at hrun
        have hb : b = false := (Option.some.inj hrun).symm
        rw [hb, Bool.not_false]
        have hs1 : stepAlgMachine C Õ { st with pc := n } = { st with pc := n + 19 } := by
          simp [stepAlgMachine, hnone, C, n, he0]
        change (runAlgMachineSteps C Õ (t + 1 + 4) { st with pc := n }).halted = _
        rw [show t + 1 + 4 = (t + 4) + 1 by omega, runAlgMachineSteps, hs1]
        exact hret_true { st with pc := n + 19 } hnone rfl (t + 4) (by omega)

/-- Closure of `InAlgP Õ` under complementation. -/
theorem inAlgP_compl {Õ : AlgOracle} {L : List Bool → Bool} (h : InAlgP Õ L) :
    InAlgP Õ (fun x => !L x) := by
  obtain ⟨M, c, k, hM⟩ := h
  refine ⟨complementMachine M, c + 4, k, fun x => ?_⟩
  have hrun := hM x
  have h1 : 1 ≤ (x.length + 2) ^ k := Nat.one_le_pow k _ (by omega)
  have hle : c * (x.length + 2) ^ k + 4 ≤ (c + 4) * (x.length + 2) ^ k := by
    rw [Nat.add_mul]; omega
  have hsim := complementMachine_sim M Õ (c * (x.length + 2) ^ k) (initAlgState x) (L x) rfl hrun
  by_cases h0 : 0 < M.code.length
  · have hsim' : runAlgMachine (complementMachine M) Õ x (c * (x.length + 2) ^ k + 4) = some (!L x) := by
      simpa [runAlgMachine, initAlgState, h0] using hsim
    exact runAlgMachine_mono (complementMachine M) Õ x hle hsim'
  · have hlen0 : M.code.length = 0 := by omega
    have hsim' : runAlgMachine (complementMachine M) Õ x (c * (x.length + 2) ^ k + 4) = some (!L x) := by
      simpa [runAlgMachine, initAlgState, hlen0] using hsim
    exact runAlgMachine_mono (complementMachine M) Õ x hle hsim'

/-- Convert any natural number `k` into a register index `Fin 8` modulo `8`. -/
def fin8OfNat (k : Nat) : Fin 8 :=
  ⟨k % 8, Nat.mod_lt k (by decide)⟩

/-- `fin8OfNat r.val = r` for every `r : Fin 8`. -/
@[simp] theorem fin8OfNat_val (r : Fin 8) : fin8OfNat r.val = r :=
  Fin.ext (Nat.mod_eq_of_lt r.isLt)

/-- Computable encoding of an `AlgInstr` as a single natural number via Cantor pairing. -/
def encodeAlgInstr : AlgInstr → Nat
  | .halt r => Nat.pair 0 r.val
  | .loadConst dst c => Nat.pair 1 (Nat.pair dst.val c)
  | .mov dst src => Nat.pair 2 (Nat.pair dst.val src.val)
  | .inputLen dst => Nat.pair 3 dst.val
  | .readInput dst idx => Nat.pair 4 (Nat.pair dst.val idx.val)
  | .witnessLen dst => Nat.pair 5 dst.val
  | .readWitness dst idx => Nat.pair 6 (Nat.pair dst.val idx.val)
  | .loadWork dst addr => Nat.pair 7 (Nat.pair dst.val addr.val)
  | .storeWork addr val => Nat.pair 8 (Nat.pair addr.val val.val)
  | .add dst a b => Nat.pair 9 (Nat.pair dst.val (Nat.pair a.val b.val))
  | .sub dst a b => Nat.pair 10 (Nat.pair dst.val (Nat.pair a.val b.val))
  | .mul dst a b => Nat.pair 11 (Nat.pair dst.val (Nat.pair a.val b.val))
  | .div dst a b => Nat.pair 12 (Nat.pair dst.val (Nat.pair a.val b.val))
  | .mod dst a b => Nat.pair 13 (Nat.pair dst.val (Nat.pair a.val b.val))
  | .loadPrime dst dim => Nat.pair 14 (Nat.pair dst.val dim.val)
  | .jz r tgt => Nat.pair 15 (Nat.pair r.val tgt)
  | .jeq a b tgt => Nat.pair 16 (Nat.pair a.val (Nat.pair b.val tgt))
  | .jmp tgt => Nat.pair 17 tgt
  | .clearQuery => Nat.pair 18 0
  | .pushQuery r => Nat.pair 19 r.val
  | .queryOracle dst => Nat.pair 20 dst.val

/-- Computable decoder inverting `encodeAlgInstr`. -/
def decodeAlgInstr (n : Nat) : AlgInstr :=
  let (tag, p) := n.unpair
  match tag with
  | 0 => .halt (fin8OfNat p)
  | 1 => .loadConst (fin8OfNat p.unpair.1) p.unpair.2
  | 2 => .mov (fin8OfNat p.unpair.1) (fin8OfNat p.unpair.2)
  | 3 => .inputLen (fin8OfNat p)
  | 4 => .readInput (fin8OfNat p.unpair.1) (fin8OfNat p.unpair.2)
  | 5 => .witnessLen (fin8OfNat p)
  | 6 => .readWitness (fin8OfNat p.unpair.1) (fin8OfNat p.unpair.2)
  | 7 => .loadWork (fin8OfNat p.unpair.1) (fin8OfNat p.unpair.2)
  | 8 => .storeWork (fin8OfNat p.unpair.1) (fin8OfNat p.unpair.2)
  | 9 => .add (fin8OfNat p.unpair.1) (fin8OfNat p.unpair.2.unpair.1) (fin8OfNat p.unpair.2.unpair.2)
  | 10 => .sub (fin8OfNat p.unpair.1) (fin8OfNat p.unpair.2.unpair.1) (fin8OfNat p.unpair.2.unpair.2)
  | 11 => .mul (fin8OfNat p.unpair.1) (fin8OfNat p.unpair.2.unpair.1) (fin8OfNat p.unpair.2.unpair.2)
  | 12 => .div (fin8OfNat p.unpair.1) (fin8OfNat p.unpair.2.unpair.1) (fin8OfNat p.unpair.2.unpair.2)
  | 13 => .mod (fin8OfNat p.unpair.1) (fin8OfNat p.unpair.2.unpair.1) (fin8OfNat p.unpair.2.unpair.2)
  | 14 => .loadPrime (fin8OfNat p.unpair.1) (fin8OfNat p.unpair.2)
  | 15 => .jz (fin8OfNat p.unpair.1) p.unpair.2
  | 16 => .jeq (fin8OfNat p.unpair.1) (fin8OfNat p.unpair.2.unpair.1) p.unpair.2.unpair.2
  | 17 => .jmp p
  | 18 => .clearQuery
  | 19 => .pushQuery (fin8OfNat p)
  | _ => .queryOracle (fin8OfNat p)

/-- Round-trip law `decodeAlgInstr (encodeAlgInstr instr) = instr`. -/
@[simp] theorem decode_encodeAlgInstr (instr : AlgInstr) :
    decodeAlgInstr (encodeAlgInstr instr) = instr := by
  cases instr <;> simp [encodeAlgInstr, decodeAlgInstr]

/-- Encode a finite list of natural numbers as a single natural number. -/
def encodeNatList : List Nat → Nat
  | [] => 0
  | a :: l => Nat.pair a (encodeNatList l) + 1

/-- Decode a natural number back into a finite list of natural numbers. -/
def decodeNatList : Nat → List Nat
  | 0 => []
  | n + 1 =>
      have : n.unpair.2 < n + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le n)
      n.unpair.1 :: decodeNatList n.unpair.2

/-- Round-trip law `decodeNatList (encodeNatList l) = l`. -/
@[simp] theorem decode_encodeNatList : ∀ l : List Nat, decodeNatList (encodeNatList l) = l
  | [] => by simp [encodeNatList, decodeNatList]
  | a :: l => by
      simp [encodeNatList, decodeNatList, decode_encodeNatList l]

/-- Computable encoding of an `AlgOracleMachine` as a single natural number. -/
def encodeAlgMachine (M : AlgOracleMachine) : Nat :=
  encodeNatList (M.code.map encodeAlgInstr)

/-- Computable decoder of an `AlgOracleMachine` from a natural number. -/
def decodeAlgMachine (e : Nat) : AlgOracleMachine :=
  { code := (decodeNatList e).map decodeAlgInstr }

/-- Round-trip law `decodeAlgMachine (encodeAlgMachine M) = M`. -/
@[simp] theorem decode_encodeAlgMachine (M : AlgOracleMachine) :
    decodeAlgMachine (encodeAlgMachine M) = M := by
  cases M with
  | mk code =>
      simp [encodeAlgMachine, decodeAlgMachine, Function.comp_def]

/-! ## Section 3: Non-Uniform `Õ`-Oracle Circuits (`AlgOracleCircuit`) & `InAlgPPoly` -/

/-- Gates of a non-uniform Boolean and finite-field-arithmetic circuit with `Õ`-oracle gates. -/
inductive AlgGate : Type where
  -- Input wire `i` (`1` if `x i = true`, else `0`).
  | input (i : Nat)
  -- Constant Boolean wire (`false ↦ 0`, `true ↦ 1`).
  | constBit (b : Bool)
  -- Boolean negation (`if v a = 0 then 1 else 0`).
  | notGate (a : Nat)
  -- Boolean conjunction (`if v a ≠ 0 ∧ v b ≠ 0 then 1 else 0`).
  | andGate (a b : Nat)
  -- Boolean disjunction (`if v a ≠ 0 ∨ v b ≠ 0 then 1 else 0`).
  | orGate (a b : Nat)
  -- Modular addition `(v a + v b) % algPrime m`.
  | addMod (m a b : Nat)
  -- Modular subtraction `(v a + algPrime m - v b % algPrime m) % algPrime m`.
  | subMod (m a b : Nat)
  -- Modular multiplication `(v a * v b) % algPrime m`.
  | mulMod (m a b : Nat)
  -- Equality predicate (`if v a = v b then 1 else 0`).
  | eqGate (a b : Nat)
  -- Bit extraction (`if Nat.testBit (v a) k then 1 else 0`).
  | bitGate (a k : Nat)
  -- Algebraic oracle gate querying `Õ m` on `args` (of length `m`).
  | oracle (m : Nat) (args : List Nat)
  deriving DecidableEq

/-- Size contribution of a single `AlgGate` (charging fan-in `m` and modulus/bit parameters
so every wire/parameter index in a well-formed circuit is bounded by the circuit size). -/
def AlgGate.gateCost : AlgGate → Nat
  | .input _ => 1
  | .constBit _ => 1
  | .notGate _ => 1
  | .andGate _ _ => 1
  | .orGate _ _ => 1
  | .addMod m _ _ => 1 + m
  | .subMod m _ _ => 1 + m
  | .mulMod m _ _ => 1 + m
  | .eqGate _ _ => 1
  | .bitGate _ k => 1 + k
  | .oracle m args => 1 + m + args.length

/-- Every gate has strictly positive cost (`1 ≤ g.gateCost`). -/
theorem AlgGate.gateCost_pos (g : AlgGate) : 1 ≤ g.gateCost := by
  cases g <;> dsimp [AlgGate.gateCost] <;> omega

/-- A non-uniform `Õ`-oracle circuit specified by its topological gate list and output wire. -/
structure AlgOracleCircuit where
  -- Topologically ordered gate list.
  gates : List AlgGate
  -- Output wire index (Boolean output is `vals[output] ≠ 0`).
  output : Nat
  deriving DecidableEq

/-- Total size of an `AlgOracleCircuit` (sum of all gate costs). -/
def AlgOracleCircuit.size (C : AlgOracleCircuit) : Nat :=
  (C.gates.map AlgGate.gateCost).sum

/-- Gate count is at most circuit size (`C.gates.length ≤ C.size`). -/
theorem AlgOracleCircuit.gates_length_le_size (C : AlgOracleCircuit) :
    C.gates.length ≤ C.size := by
  unfold AlgOracleCircuit.size
  induction C.gates with
  | nil => simp
  | cons g gs ih =>
      have hg := g.gateCost_pos
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- Structural validity of a gate at index `idx` inside an `n`-input circuit. -/
def AlgGate.WellFormed (n idx : Nat) : AlgGate → Prop
  | .input i => i < n
  | .constBit _ => True
  | .notGate a => a < idx
  | .andGate a b => a < idx ∧ b < idx
  | .orGate a b => a < idx ∧ b < idx
  | .addMod _ a b => a < idx ∧ b < idx
  | .subMod _ a b => a < idx ∧ b < idx
  | .mulMod _ a b => a < idx ∧ b < idx
  | .eqGate a b => a < idx ∧ b < idx
  | .bitGate a _ => a < idx
  | .oracle m args => args.length = m ∧ ∀ a ∈ args, a < idx

/-- Structural validity of an `AlgOracleCircuit` on `n`-bit inputs. -/
def AlgOracleCircuit.WellFormed (n : Nat) (C : AlgOracleCircuit) : Prop :=
  C.output < C.gates.length ∧
    ∀ (idx : Nat) (h : idx < C.gates.length), (C.gates[idx]'h).WellFormed n idx

/-- Evaluate a single `AlgGate` against algebraic oracle `Õ`, input `x : Fin n → Bool`,
and previously computed wire values `vals : List Nat`. -/
def evalAlgGate {n : Nat} (Õ : AlgOracle) (x : Fin n → Bool) (vals : List Nat) : AlgGate → Nat
  | .input i => if h : i < n then (if x ⟨i, h⟩ then 1 else 0) else 0
  | .constBit b => if b then 1 else 0
  | .notGate a => if vals.getD a 0 = 0 then 1 else 0
  | .andGate a b => if vals.getD a 0 ≠ 0 ∧ vals.getD b 0 ≠ 0 then 1 else 0
  | .orGate a b => if vals.getD a 0 ≠ 0 ∨ vals.getD b 0 ≠ 0 then 1 else 0
  | .addMod m a b => (vals.getD a 0 + vals.getD b 0) % algPrime m
  | .subMod m a b => (vals.getD a 0 + algPrime m - vals.getD b 0 % algPrime m) % algPrime m
  | .mulMod m a b => (vals.getD a 0 * vals.getD b 0) % algPrime m
  | .eqGate a b => if vals.getD a 0 = vals.getD b 0 then 1 else 0
  | .bitGate a k => if Nat.testBit (vals.getD a 0) k then 1 else 0
  | .oracle m args =>
      let pt : Fin m → ZMod (algPrime m) := fun j => ((vals.getD (args.getD j.1 0) 0 : Nat) : ZMod (algPrime m))
      (Õ m pt).val

/-- Evaluate a topological list of gates, appending each wire value to `acc`. -/
def evalAlgGates {n : Nat} (Õ : AlgOracle) (x : Fin n → Bool) :
    List AlgGate → List Nat → List Nat
  | [], acc => acc
  | g :: gs, acc => evalAlgGates Õ x gs (acc ++ [evalAlgGate Õ x acc g])

/-- Evaluate an `AlgOracleCircuit` on input `x : Fin n → Bool` with algebraic oracle `Õ`. -/
def evalAlgCircuit {n : Nat} (C : AlgOracleCircuit) (Õ : AlgOracle) (x : Fin n → Bool) : Bool :=
  let vals := evalAlgGates Õ x C.gates []
  decide (vals.getD C.output 0 ≠ 0)

/-- `evalAlgGates` distributes over list append. -/
theorem evalAlgGates_append {n : Nat} (Õ : AlgOracle) (x : Fin n → Bool)
    (gs₁ gs₂ : List AlgGate) (acc : List Nat) :
    evalAlgGates Õ x (gs₁ ++ gs₂) acc = evalAlgGates Õ x gs₂ (evalAlgGates Õ x gs₁ acc) := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g gs ih => simp [evalAlgGates, ih]

/-- Length of `evalAlgGates Õ x gs acc` equals `acc.length + gs.length`. -/
theorem evalAlgGates_length {n : Nat} (Õ : AlgOracle) (x : Fin n → Bool)
    (gs : List AlgGate) (acc : List Nat) :
    (evalAlgGates Õ x gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [evalAlgGates]
  | cons g gs ih => simp [evalAlgGates, ih]; omega

/-- **Non-Uniform Polynomial-Size `Õ`-Oracle Circuits (`InAlgPPoly Õ L`):**
`L` is decided at every input length `n` by a well-formed `AlgOracleCircuit` of size
at most `c * (n + 2) ^ d` with `Õ`-oracle gates. -/
def InAlgPPoly (Õ : AlgOracle) (L : List Bool → Bool) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, ∃ C : AlgOracleCircuit,
    C.WellFormed n ∧ C.size ≤ c * (n + 2) ^ d ∧
      ∀ x : Fin n → Bool, evalAlgCircuit C Õ x = L (vecToWord x)

/-- Negate the output of an `AlgOracleCircuit` by appending one `notGate`. -/
def complementCircuit (C : AlgOracleCircuit) : AlgOracleCircuit where
  gates := C.gates ++ [.notGate C.output]
  output := C.gates.length

/-- `complementCircuit C` preserves well-formedness on `n` inputs. -/
theorem complementCircuit_wellFormed {n : Nat} {C : AlgOracleCircuit} (hC : C.WellFormed n) :
    (complementCircuit C).WellFormed n := by
  refine ⟨by simp [complementCircuit], fun idx hidx => ?_⟩
  simp only [complementCircuit, List.length_append, List.length_singleton] at hidx
  by_cases hlt : idx < C.gates.length
  · have hget : (complementCircuit C).gates[idx]'(by simpa [complementCircuit] using hidx) =
        C.gates[idx]'hlt := by
      simp [complementCircuit, List.getElem_append_left hlt]
    rw [hget]
    exact hC.2 idx hlt
  · have heq : idx = C.gates.length := by omega
    subst heq
    have hget : (complementCircuit C).gates[C.gates.length]'(by simp [complementCircuit]) =
        .notGate C.output := by
      simp [complementCircuit]
    rw [hget]
    exact hC.1

/-- `complementCircuit C` increases circuit size by exactly `1`. -/
theorem complementCircuit_size (C : AlgOracleCircuit) :
    (complementCircuit C).size = C.size + 1 := by
  simp [complementCircuit, AlgOracleCircuit.size, AlgGate.gateCost]

/-- `evalAlgCircuit (complementCircuit C) Õ x = !evalAlgCircuit C Õ x`. -/
theorem evalAlgCircuit_complement {n : Nat} (C : AlgOracleCircuit) (Õ : AlgOracle)
    (x : Fin n → Bool) :
    evalAlgCircuit (complementCircuit C) Õ x = !(evalAlgCircuit C Õ x) := by
  unfold evalAlgCircuit complementCircuit
  rw [evalAlgGates_append]
  simp only [evalAlgGates, evalAlgGate]
  let vals := evalAlgGates Õ x C.gates []
  have hlen : vals.length = C.gates.length := by
    simp [vals, evalAlgGates_length]
  have hget : (vals ++ [if vals.getD C.output 0 = 0 then 1 else 0]).getD C.gates.length 0 =
      if vals.getD C.output 0 = 0 then 1 else 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    simp
  change decide ((vals ++ [if vals.getD C.output 0 = 0 then 1 else 0]).getD C.gates.length 0 ≠ 0) =
    !decide (vals.getD C.output 0 ≠ 0)
  rw [hget]
  cases vals.getD C.output 0 <;> simp

/-- Closure of `InAlgPPoly Õ` under complementation. -/
theorem inAlgPPoly_compl {Õ : AlgOracle} {L : List Bool → Bool} (h : InAlgPPoly Õ L) :
    InAlgPPoly Õ (fun x => !L x) := by
  obtain ⟨c, d, hC⟩ := h
  refine ⟨c + 1, d, fun n => ?_⟩
  obtain ⟨C, hwf, hsz, hev⟩ := hC n
  have h1 : 1 ≤ (n + 2) ^ d := Nat.one_le_pow d _ (by omega)
  refine ⟨complementCircuit C, complementCircuit_wellFormed hwf, ?_, fun x => ?_⟩
  · rw [complementCircuit_size, Nat.add_mul, Nat.one_mul]; omega
  · rw [evalAlgCircuit_complement, hev x]

/-! ### Prefix-Free Flat Encoding and Finite Enumeration of `AlgOracleCircuit`s -/

/-- Prefix-free flat encoding of a single `AlgGate` as a `List Nat`. -/
def encodeGateFlat : AlgGate → List Nat
  | .input i => [0, i]
  | .constBit b => [1, if b then 1 else 0]
  | .notGate a => [2, a]
  | .andGate a b => [3, a, b]
  | .orGate a b => [4, a, b]
  | .addMod m a b => [5, m, a, b]
  | .subMod m a b => [6, m, a, b]
  | .mulMod m a b => [7, m, a, b]
  | .eqGate a b => [8, a, b]
  | .bitGate a k => [9, a, k]
  | .oracle m args => [10, m] ++ args

/-- Prefix-free decoder for a single `AlgGate`, returning the gate and the remaining tail. -/
def decodeGateFlat : List Nat → Option (AlgGate × List Nat)
  | 0 :: i :: rest => some (.input i, rest)
  | 1 :: b :: rest => some (.constBit (decide (b ≠ 0)), rest)
  | 2 :: a :: rest => some (.notGate a, rest)
  | 3 :: a :: b :: rest => some (.andGate a b, rest)
  | 4 :: a :: b :: rest => some (.orGate a b, rest)
  | 5 :: m :: a :: b :: rest => some (.addMod m a b, rest)
  | 6 :: m :: a :: b :: rest => some (.subMod m a b, rest)
  | 7 :: m :: a :: b :: rest => some (.mulMod m a b, rest)
  | 8 :: a :: b :: rest => some (.eqGate a b, rest)
  | 9 :: a :: k :: rest => some (.bitGate a k, rest)
  | 10 :: m :: rest =>
      if m ≤ rest.length then some (.oracle m (rest.take m), rest.drop m) else none
  | _ => none

private theorem decodeGateFlat_encode (g : AlgGate) (rest : List Nat)
    (hor : ∀ m args, g = .oracle m args → args.length = m) :
    decodeGateFlat (encodeGateFlat g ++ rest) = some (g, rest) := by
  cases g with
  | constBit b => cases b <;> rfl
  | oracle m args =>
      have hlen := hor m args rfl
      subst hlen
      simp [encodeGateFlat, decodeGateFlat]
  | _ => rfl

/-- Fuel-bounded decoder for a flat gate list. -/
def decodeGateListFlat : Nat → List Nat → Option (List AlgGate)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, l =>
      match decodeGateFlat l with
      | none => none
      | some (g, rest) =>
          match decodeGateListFlat fuel rest with
          | none => none
          | some gs => some (g :: gs)

private theorem decodeGateListFlat_encode :
    ∀ (gs : List AlgGate) (fuel : Nat),
      gs.length ≤ fuel →
      (∀ g ∈ gs, ∀ m args, g = .oracle m args → args.length = m) →
      decodeGateListFlat fuel (gs.flatMap encodeGateFlat) = some gs
  | [], _, _, _ => by simp [decodeGateListFlat]
  | g :: gs, 0, hlen, _ => by simp at hlen
  | g :: gs, fuel + 1, hlen, hor => by
      have hne : encodeGateFlat g ≠ [] := by cases g <;> simp [encodeGateFlat]
      have hhd : encodeGateFlat g ++ gs.flatMap encodeGateFlat ≠ [] := by
        intro h; exact hne (List.append_eq_nil_iff.mp h).1
      cases hcons : encodeGateFlat g ++ gs.flatMap encodeGateFlat with
      | nil => exact absurd hcons hhd
      | cons x xs =>
          simp only [List.flatMap_cons, hcons, decodeGateListFlat]
          rw [← hcons, decodeGateFlat_encode g (gs.flatMap encodeGateFlat)
            (hor g List.mem_cons_self)]
          dsimp only
          rw [decodeGateListFlat_encode gs fuel (by simp at hlen; omega)
            (fun g' hg' => hor g' (List.mem_cons_of_mem _ hg'))]

/-- Prefix-free flat encoding of an `AlgOracleCircuit` as `C.output :: C.gates.flatMap encodeGateFlat`. -/
def encodeCircuitFlat (C : AlgOracleCircuit) : List Nat :=
  C.output :: C.gates.flatMap encodeGateFlat

/-- Flat decoder inverting `encodeCircuitFlat` on all well-formed circuits. -/
def decodeCircuitFlat (l : List Nat) : Option AlgOracleCircuit :=
  match l with
  | [] => none
  | out :: rest =>
      match decodeGateListFlat rest.length rest with
      | none => none
      | some gs => some { gates := gs, output := out }

private theorem encodeGateFlat_len_bounds (g : AlgGate) :
    1 ≤ (encodeGateFlat g).length ∧ (encodeGateFlat g).length ≤ 4 * g.gateCost := by
  cases g <;> simp [encodeGateFlat, AlgGate.gateCost] <;> omega

private theorem encodeCircuitFlat_len_le (C : AlgOracleCircuit) :
    (encodeCircuitFlat C).length ≤ 4 * C.size + 1 := by
  unfold encodeCircuitFlat AlgOracleCircuit.size
  simp only [List.length_cons]
  suffices h : (C.gates.flatMap encodeGateFlat).length ≤ 4 * (C.gates.map AlgGate.gateCost).sum by omega
  induction C.gates with
  | nil => simp
  | cons g gs ih =>
      have hg := (encodeGateFlat_len_bounds g).2
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, Nat.mul_add]
      omega

private theorem flatMap_encodeGateFlat_len_ge (gs : List AlgGate) :
    gs.length ≤ (gs.flatMap encodeGateFlat).length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
      have hg := (encodeGateFlat_len_bounds g).1
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega

/-- Round-trip law: `decodeCircuitFlat (encodeCircuitFlat C) = some C` for every well-formed `C`. -/
theorem decode_encodeCircuitFlat {n : Nat} {C : AlgOracleCircuit} (hC : C.WellFormed n) :
    decodeCircuitFlat (encodeCircuitFlat C) = some C := by
  unfold decodeCircuitFlat encodeCircuitFlat
  dsimp only
  have hor : ∀ g ∈ C.gates, ∀ m args, g = .oracle m args → args.length = m := by
    intro g hg m args hEq
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hg
    have hwf := hC.2 idx hidx
    rw [hEq] at hwf
    exact hwf.1
  rw [decodeGateListFlat_encode C.gates _ (flatMap_encodeGateFlat_len_ge C.gates) hor]

private theorem encodeCircuitFlat_entries_lt {n S : Nat} {C : AlgOracleCircuit}
    (hC : C.WellFormed n) (hsz : C.size ≤ S) :
    ∀ v ∈ encodeCircuitFlat C, v < n + S + 16 := by
  intro v hv
  have hgl : C.gates.length ≤ S := le_trans C.gates_length_le_size hsz
  simp only [encodeCircuitFlat, List.mem_cons, List.mem_flatMap] at hv
  rcases hv with rfl | ⟨g, hg, hv⟩
  · have := hC.1; omega
  · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hg
    have hwf := hC.2 idx hidx
    have hgc : (C.gates[idx]'hidx).gateCost ≤ C.size := by
      unfold AlgOracleCircuit.size
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem hidx, rfl⟩)
    cases hgt : C.gates[idx]'hidx with
    | input i =>
        rw [hgt] at hwf hv
        simp only [encodeGateFlat, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · omega
        · exact lt_of_lt_of_le hwf (by omega)
    | constBit b =>
        rw [hgt] at hv; cases b <;> simp [encodeGateFlat] at hv <;> omega
    | notGate a =>
        rw [hgt] at hwf hv
        simp only [encodeGateFlat, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · omega
        · exact lt_of_lt_of_le hwf (by omega)
    | andGate a b =>
        rw [hgt] at hwf hv
        simp only [encodeGateFlat, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · omega
        · exact lt_of_lt_of_le hwf.1 (by omega)
        · exact lt_of_lt_of_le hwf.2 (by omega)
    | orGate a b =>
        rw [hgt] at hwf hv
        simp only [encodeGateFlat, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · omega
        · exact lt_of_lt_of_le hwf.1 (by omega)
        · exact lt_of_lt_of_le hwf.2 (by omega)
    | addMod m a b =>
        rw [hgt] at hwf hgc hv
        simp only [encodeGateFlat, List.mem_cons, List.not_mem_nil, or_false] at hv
        simp only [AlgGate.gateCost] at hgc
        rcases hv with rfl | rfl | rfl | rfl
        · omega
        · omega
        · exact lt_of_lt_of_le hwf.1 (by omega)
        · exact lt_of_lt_of_le hwf.2 (by omega)
    | subMod m a b =>
        rw [hgt] at hwf hgc hv
        simp only [encodeGateFlat, List.mem_cons, List.not_mem_nil, or_false] at hv
        simp only [AlgGate.gateCost] at hgc
        rcases hv with rfl | rfl | rfl | rfl
        · omega
        · omega
        · exact lt_of_lt_of_le hwf.1 (by omega)
        · exact lt_of_lt_of_le hwf.2 (by omega)
    | mulMod m a b =>
        rw [hgt] at hwf hgc hv
        simp only [encodeGateFlat, List.mem_cons, List.not_mem_nil, or_false] at hv
        simp only [AlgGate.gateCost] at hgc
        rcases hv with rfl | rfl | rfl | rfl
        · omega
        · omega
        · exact lt_of_lt_of_le hwf.1 (by omega)
        · exact lt_of_lt_of_le hwf.2 (by omega)
    | eqGate a b =>
        rw [hgt] at hwf hv
        simp only [encodeGateFlat, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · omega
        · exact lt_of_lt_of_le hwf.1 (by omega)
        · exact lt_of_lt_of_le hwf.2 (by omega)
    | bitGate a k =>
        rw [hgt] at hwf hgc hv
        simp only [encodeGateFlat, List.mem_cons, List.not_mem_nil, or_false] at hv
        simp only [AlgGate.gateCost] at hgc
        rcases hv with rfl | rfl | rfl
        · omega
        · exact lt_of_lt_of_le hwf (by omega)
        · omega
    | oracle m args =>
        rw [hgt] at hwf hgc hv
        simp only [encodeGateFlat, List.cons_append, List.nil_append, List.mem_cons] at hv
        simp only [AlgGate.gateCost] at hgc
        rcases hv with rfl | rfl | ha
        · omega
        · omega
        · exact lt_of_lt_of_le (hwf.2 v ha) (by omega)

/-- Enumeration of all lists of length `L` with entries in `0, ..., B - 1`. -/
def allFixedLists (B : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | L + 1 => (List.range B).flatMap fun a => (allFixedLists B L).map (a :: ·)

private theorem list_sum_replicate_core (k c : Nat) : (List.replicate k c).sum = k * c := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- Exact length `(allFixedLists B L).length = B ^ L`. -/
theorem allFixedLists_length (B : Nat) : ∀ L : Nat, (allFixedLists B L).length = B ^ L
  | 0 => rfl
  | L + 1 => by
      simp only [allFixedLists, List.length_flatMap, List.length_map, allFixedLists_length B L,
        List.map_const', List.length_range, list_sum_replicate_core, Nat.pow_succ']

/-- Every list of length `L` with entries `< B` belongs to `allFixedLists B L`. -/
theorem mem_allFixedLists {B : Nat} :
    ∀ {L : Nat} (xs : List Nat), xs.length = L → (∀ v ∈ xs, v < B) → xs ∈ allFixedLists B L
  | 0, [], _, _ => List.mem_singleton.mpr rfl
  | 0, _ :: _, hlen, _ => by simp at hlen
  | _ + 1, [], hlen, _ => by simp at hlen
  | L + 1, a :: xs, hlen, hlt => by
      refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (hlt a List.mem_cons_self), ?_⟩
      exact List.mem_map.mpr ⟨xs, mem_allFixedLists xs (by simp at hlen; omega)
        (fun v hv => hlt v (List.mem_cons_of_mem _ hv)), rfl⟩

/-- Finite duplicate-free enumeration of all well-formed `n`-input `AlgOracleCircuit`s
of size at most `S`. -/
def allCircuitsOfSize (n S : Nat) : List AlgOracleCircuit :=
  let M := n + S + 16
  ((allFixedLists (M + 1) (4 * S + 1)).filterMap fun pad =>
    decodeCircuitFlat (pad.takeWhile fun v => decide (v < M))).dedup

/-- `allCircuitsOfSize n S` contains no duplicate circuits. -/
theorem allCircuitsOfSize_nodup (n S : Nat) : (allCircuitsOfSize n S).Nodup :=
  List.nodup_dedup _

/-- Upper bound `(allCircuitsOfSize n S).length ≤ (n + S + 17) ^ (4 * S + 1)`. -/
theorem allCircuitsOfSize_length_le (n S : Nat) :
    (allCircuitsOfSize n S).length ≤ (n + S + 17) ^ (4 * S + 1) := by
  unfold allCircuitsOfSize
  refine le_trans (List.Sublist.length_le (List.dedup_sublist _)) ?_
  refine le_trans (List.length_filterMap_le _ _) ?_
  rw [allFixedLists_length]

private theorem takeWhile_append_sentinel {M : Nat} (xs : List Nat) (k : Nat)
    (hxs : ∀ v ∈ xs, v < M) :
    (xs ++ List.replicate k M).takeWhile (fun v => decide (v < M)) = xs := by
  induction xs with
  | nil =>
      cases k with
      | zero => rfl
      | succ k' => simp [List.replicate_succ]
  | cons a xs ih =>
      have ha : a < M := hxs a List.mem_cons_self
      simp only [List.cons_append, List.takeWhile_cons, ha, decide_true, ↓reduceIte]
      rw [ih (fun v hv => hxs v (List.mem_cons_of_mem _ hv))]

/-- Every well-formed `n`-input `AlgOracleCircuit` of size `≤ S` appears in `allCircuitsOfSize n S`. -/
theorem mem_allCircuitsOfSize {n S : Nat} {C : AlgOracleCircuit}
    (hC : C.WellFormed n) (hsz : C.size ≤ S) : C ∈ allCircuitsOfSize n S := by
  unfold allCircuitsOfSize
  rw [List.mem_dedup, List.mem_filterMap]
  let M := n + S + 16
  let enc := encodeCircuitFlat C
  have hlen : enc.length ≤ 4 * S + 1 := le_trans (encodeCircuitFlat_len_le C) (by omega)
  let pad := enc ++ List.replicate (4 * S + 1 - enc.length) M
  refine ⟨pad, mem_allFixedLists pad (by simp [pad]; omega) (fun v hv => ?_), ?_⟩
  · simp only [pad, List.mem_append, List.mem_replicate] at hv
    rcases hv with hv | ⟨_, rfl⟩
    · exact Nat.lt_succ_of_lt (encodeCircuitFlat_entries_lt hC hsz v hv)
    · exact Nat.lt_succ_self M
  · rw [takeWhile_append_sentinel enc _ (encodeCircuitFlat_entries_lt hC hsz)]
    exact decode_encodeCircuitFlat hC

/-! ## Section 4: Query-Trace Locality, Transcript Counting & Two-Party Cut-and-Paste -/

/-- Query-answer log entry `(dim, point, answer)` recorded during machine or circuit execution. -/
abbrev AlgQueryEntry := Σ m : Nat, (Fin m → ZMod (algPrime m)) × ZMod (algPrime m)

/-- Record the sequence of oracle queries and answers made during `t` steps of `M` from `st`. -/
def algMachineQueryLog (M : AlgOracleMachine) (Õ : AlgOracle) :
    Nat → AlgMachState → List AlgQueryEntry
  | 0, _ => []
  | t + 1, st =>
      let here : List AlgQueryEntry :=
        match st.halted with
        | some _ => []
        | none =>
            match M.code[st.pc]? with
            | some (.queryOracle _) =>
                let m := st.qbuf.length
                let pt := qbufToPoint st.qbuf
                [⟨m, (pt, Õ m pt)⟩]
            | _ => []
      here ++ algMachineQueryLog M Õ t (stepAlgMachine M Õ st)

/-- A `T`-step `AlgOracleMachine` makes at most `T` adaptive oracle queries. -/
theorem algOracleMachine_query_count_le (M : AlgOracleMachine) (Õ : AlgOracle) :
    ∀ (t : Nat) (st : AlgMachState), (algMachineQueryLog M Õ t st).length ≤ t
  | 0, _ => Nat.le_refl 0
  | t + 1, st => by
      simp only [algMachineQueryLog, List.length_append]
      have htail := algOracleMachine_query_count_le M Õ t (stepAlgMachine M Õ st)
      cases st.halted with
      | some _ => simp; omega
      | none =>
          cases M.code[st.pc]? with
          | none => simp; omega
          | some instr => cases instr <;> simp <;> omega

/-- **Machine Oracle-Agreement Locality (`algOracleMachine_agree_on_queries`):**
If `Õ₁` and `Õ₂` agree on every query `(m, pt)` asked during the `t`-step run of `M` on `Õ₁`,
then `M` produces the exact same final state and query log on `Õ₂` as on `Õ₁`. -/
theorem algOracleMachine_agree_on_queries (M : AlgOracleMachine) (Õ₁ Õ₂ : AlgOracle) :
    ∀ (t : Nat) (st : AlgMachState),
      (∀ e ∈ algMachineQueryLog M Õ₁ t st, Õ₂ e.1 e.2.1 = Õ₁ e.1 e.2.1) →
      runAlgMachineSteps M Õ₂ t st = runAlgMachineSteps M Õ₁ t st ∧
        algMachineQueryLog M Õ₂ t st = algMachineQueryLog M Õ₁ t st
  | 0, _, _ => ⟨rfl, rfl⟩
  | t + 1, st, hagree => by
      have hstep : stepAlgMachine M Õ₂ st = stepAlgMachine M Õ₁ st ∧
          ((match st.halted with
            | some _ => []
            | none => match M.code[st.pc]? with
              | some (.queryOracle _) =>
                  [⟨st.qbuf.length, (qbufToPoint st.qbuf, Õ₂ st.qbuf.length (qbufToPoint st.qbuf))⟩]
              | _ => []) : List AlgQueryEntry) =
          (match st.halted with
            | some _ => []
            | none => match M.code[st.pc]? with
              | some (.queryOracle _) =>
                  [⟨st.qbuf.length, (qbufToPoint st.qbuf, Õ₁ st.qbuf.length (qbufToPoint st.qbuf))⟩]
              | _ => []) := by
        unfold stepAlgMachine
        cases hh : st.halted with
        | some _ => exact ⟨rfl, rfl⟩
        | none =>
            cases hm : M.code[st.pc]? with
            | none => exact ⟨rfl, rfl⟩
            | some instr =>
                cases instr with
                | queryOracle dst =>
                    have hmem : (⟨st.qbuf.length, (qbufToPoint st.qbuf,
                        Õ₁ st.qbuf.length (qbufToPoint st.qbuf))⟩ : AlgQueryEntry) ∈
                        algMachineQueryLog M Õ₁ (t + 1) st := by
                      simp [algMachineQueryLog, hh, hm]
                    have heq := hagree _ hmem
                    simp [heq]
                | _ => exact ⟨rfl, rfl⟩
      have htail := algOracleMachine_agree_on_queries M Õ₁ Õ₂ t (stepAlgMachine M Õ₁ st)
        (fun e he => hagree e (by simp only [algMachineQueryLog]; exact List.mem_append_right _ he))
      refine ⟨?_, ?_⟩
      · rw [runAlgMachineSteps, runAlgMachineSteps, hstep.1, htail.1]
      · simp only [algMachineQueryLog, hstep.1, hstep.2, htail.2]

/-- If `Õ₁` and `Õ₂` agree on every dimension `d < T`, then any `T`-step run of `M`
from `initAlgState x w` produces the identical final state and output on `Õ₁` and `Õ₂`. -/
theorem algOracleMachine_agree_lt_dim (M : AlgOracleMachine) (Õ₁ Õ₂ : AlgOracle)
    (x w : List Bool) (T : Nat) (h : ∀ d < T, ∀ pt, Õ₂ d pt = Õ₁ d pt) :
    runAlgMachineSteps M Õ₂ T (initAlgState x w) = runAlgMachineSteps M Õ₁ T (initAlgState x w) := by
  suffices hgen : ∀ (t : Nat) (st : AlgMachState), st.qbuf.length + t ≤ T →
      runAlgMachineSteps M Õ₂ t st = runAlgMachineSteps M Õ₁ t st by
    exact hgen T (initAlgState x w) (by simp [initAlgState])
  intro t
  induction t with
  | zero => intro _ _; rfl
  | succ k ih =>
      intro st hlt
      have hstep : stepAlgMachine M Õ₂ st = stepAlgMachine M Õ₁ st := by
        unfold stepAlgMachine
        cases hh : st.halted with
        | some _ => rfl
        | none =>
            cases hm : M.code[st.pc]? with
            | none => rfl
            | some instr =>
                cases instr with
                | queryOracle dst =>
                    simp only
                    rw [h st.qbuf.length (by omega) (qbufToPoint st.qbuf)]
                | _ => rfl
      rw [runAlgMachineSteps, runAlgMachineSteps, hstep]
      have hq := stepAlgMachine_qbuf_le M Õ₁ st
      exact ih (stepAlgMachine M Õ₁ st) (by omega)

/-- Transport an algebraic query point across a definitional dimension equality `a = b`. -/
def castPoint {a b : Nat} (h : a = b) (pt : Fin a → ZMod (algPrime a)) :
    Fin b → ZMod (algPrime b) := h ▸ pt

/-- Evaluating an algebraic oracle is invariant under `castPoint`. -/
theorem algOracle_castPoint (Õ : AlgOracle) {a b : Nat} (h : a = b)
    (pt : Fin a → ZMod (algPrime a)) :
    (Õ a pt).val = (Õ b (castPoint h pt)).val := by
  cases h; rfl

/-- Fixed-dimension slice transcript of `M` at dimension `m` over `t` steps: coordinate `i`
records `Õ m pt` if step `i` queries dimension `m`, else `0`. -/
def algMachineSliceTrace (M : AlgOracleMachine) (Õ : AlgOracle) (m : Nat) :
    (t : Nat) → AlgMachState → Fin t → ZMod (algPrime m)
  | 0, _ => Fin.elim0
  | t + 1, st =>
      let ans : ZMod (algPrime m) :=
        match st.halted with
        | some _ => 0
        | none =>
            match M.code[st.pc]? with
            | some (.queryOracle _) =>
                if h : st.qbuf.length = m then Õ m (castPoint h (qbufToPoint st.qbuf)) else 0
            | _ => 0
      consVec ans (algMachineSliceTrace M Õ m t (stepAlgMachine M Õ st))

/-- **Machine Transcript Counting Lemma (`algOracleMachine_transcript_card_le`):**
For any `M`, fixed dimension `m`, and step bound `T`, every slice transcript lies in
`allFieldPoints (algPrime m) T`, so any list of oracles generates at most `(algPrime m) ^ T`
distinct transcripts. -/
theorem algOracleMachine_transcript_card_le (M : AlgOracleMachine) (m T : Nat)
    (st : AlgMachState) (oracles : List AlgOracle) :
    (oracles.map fun Õ => algMachineSliceTrace M Õ m T st).dedup.length ≤ (algPrime m) ^ T := by
  have hsub : ∀ τ ∈ (oracles.map fun Õ => algMachineSliceTrace M Õ m T st).dedup,
      τ ∈ allFieldPoints (algPrime m) T := fun τ _ => mem_allFieldPoints (algPrime_one_le m) τ
  have hle : ((oracles.map fun Õ => algMachineSliceTrace M Õ m T st).dedup).length ≤
      (allFieldPoints (algPrime m) T).length := by
    have hnd := List.nodup_dedup (oracles.map fun Õ => algMachineSliceTrace M Õ m T st)
    -- Use `List.Nodup.length_le_card` via Finset cardinality over `allFieldPoints`.
    have h1 := List.toFinset_card_of_nodup hnd
    have h2 := List.toFinset_card_of_nodup (allFieldPoints_nodup (algPrime m) T)
    rw [← h1, ← h2]
    exact Finset.card_le_card fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  rwa [allFieldPoints_length (algPrime_one_le m) T] at hle

/-- **Machine Hybrid-Oracle Trace Invariance (`algOracleMachine_hybrid_eq`):**
If `A₁, A₂ : (Fin n → Bool) → Bool` induce the identical `(n + 1)`-slice transcript of `M`
on the diagonal pair oracles `(A₁, A₁)` and `(A₂, A₂)`, then `M` produces the exact same
final configuration and output on the hybrid oracle `pairOracle A₁ A₂` as on `pairOracle A₁ A₁`. -/
theorem algOracleMachine_hybrid_eq (M : AlgOracleMachine) (base : BooleanOracle) (n : Nat)
    (A₁ A₂ : (Fin n → Bool) → Bool) :
    ∀ (t : Nat) (st : AlgMachState),
      algMachineSliceTrace M (mleExtFixed (splicePairOracle base n A₁ A₁)) (n + 1) t st =
        algMachineSliceTrace M (mleExtFixed (splicePairOracle base n A₂ A₂)) (n + 1) t st →
      runAlgMachineSteps M (mleExtFixed (splicePairOracle base n A₁ A₂)) t st =
        runAlgMachineSteps M (mleExtFixed (splicePairOracle base n A₁ A₁)) t st
  | 0, _, _ => rfl
  | t + 1, st, htr => by
      let Õ₁₁ := mleExtFixed (splicePairOracle base n A₁ A₁)
      let Õ₂₂ := mleExtFixed (splicePairOracle base n A₂ A₂)
      let Õ₁₂ := mleExtFixed (splicePairOracle base n A₁ A₂)
      have h0 : algMachineSliceTrace M Õ₁₁ (n + 1) (t + 1) st 0 =
          algMachineSliceTrace M Õ₂₂ (n + 1) (t + 1) st 0 := congrFun htr 0
      have hstep : stepAlgMachine M Õ₁₂ st = stepAlgMachine M Õ₁₁ st ∧
          stepAlgMachine M Õ₂₂ st = stepAlgMachine M Õ₁₁ st := by
        unfold stepAlgMachine
        cases hh : st.halted with
        | some _ => exact ⟨rfl, rfl⟩
        | none =>
            cases hm : M.code[st.pc]? with
            | none => exact ⟨rfl, rfl⟩
            | some instr =>
                cases instr with
                | queryOracle dst =>
                    dsimp only
                    by_cases hdim : st.qbuf.length = n + 1
                    · let pt : Fin (n + 1) → ZMod (algPrime (n + 1)) :=
                        castPoint hdim (qbufToPoint st.qbuf)
                      have h0' : Õ₁₁ (n + 1) pt = Õ₂₂ (n + 1) pt := by
                        simpa [algMachineSliceTrace, hh, hm, hdim, pt] using h0
                      have hpt_eq : consVec (pt 0) (Fin.tail pt) = pt := consVec_self_tail pt
                      have hA_eq : mleExt (algPrime (n + 1)) A₁ (Fin.tail pt) =
                          mleExt (algPrime (n + 1)) A₂ (Fin.tail pt) := by
                        have h1 := mleExtFixed_pairOracle_diag base A₁ (pt 0) (Fin.tail pt)
                        have h2 := mleExtFixed_pairOracle_diag base A₂ (pt 0) (Fin.tail pt)
                        rw [hpt_eq] at h1 h2
                        exact h1.symm.trans (h0'.trans h2)
                      have h12 : Õ₁₂ (n + 1) pt = Õ₁₁ (n + 1) pt := by
                        dsimp only [Õ₁₂, Õ₁₁]
                        rw [← hpt_eq]
                        exact mleExtFixed_hybrid_eq base A₁ A₂ (pt 0) (Fin.tail pt) hA_eq
                      have hv12 : (Õ₁₂ st.qbuf.length (qbufToPoint st.qbuf)).val =
                          (Õ₁₁ st.qbuf.length (qbufToPoint st.qbuf)).val := by
                        rw [algOracle_castPoint Õ₁₂ hdim, algOracle_castPoint Õ₁₁ hdim, h12]
                      have hv22 : (Õ₂₂ st.qbuf.length (qbufToPoint st.qbuf)).val =
                          (Õ₁₁ st.qbuf.length (qbufToPoint st.qbuf)).val := by
                        rw [algOracle_castPoint Õ₂₂ hdim, algOracle_castPoint Õ₁₁ hdim, h0']
                      rw [hv12, hv22]
                      exact ⟨rfl, rfl⟩
                    · have hne12 := mleExtFixed_splicePairOracle_ne base hdim A₁ A₂ (qbufToPoint st.qbuf)
                      have hne11 := mleExtFixed_splicePairOracle_ne base hdim A₁ A₁ (qbufToPoint st.qbuf)
                      have hne22 := mleExtFixed_splicePairOracle_ne base hdim A₂ A₂ (qbufToPoint st.qbuf)
                      have hv12 : (Õ₁₂ st.qbuf.length (qbufToPoint st.qbuf)).val =
                          (Õ₁₁ st.qbuf.length (qbufToPoint st.qbuf)).val := by
                        dsimp only [Õ₁₂, Õ₁₁]; rw [hne12, hne11]
                      have hv22 : (Õ₂₂ st.qbuf.length (qbufToPoint st.qbuf)).val =
                          (Õ₁₁ st.qbuf.length (qbufToPoint st.qbuf)).val := by
                        dsimp only [Õ₂₂, Õ₁₁]; rw [hne22, hne11]
                      rw [hv12, hv22]
                      exact ⟨rfl, rfl⟩
                | _ => exact ⟨rfl, rfl⟩
      have htail : algMachineSliceTrace M Õ₁₁ (n + 1) t (stepAlgMachine M Õ₁₁ st) =
          algMachineSliceTrace M Õ₂₂ (n + 1) t (stepAlgMachine M Õ₂₂ st) :=
        funext fun j => by
          have hj := congrFun htr j.succ
          simp only [algMachineSliceTrace, consVec_succ] at hj
          exact hj
      rw [hstep.2] at htail
      rw [runAlgMachineSteps, runAlgMachineSteps, hstep.1]
      exact algOracleMachine_hybrid_eq M base n A₁ A₂ t (stepAlgMachine M Õ₁₁ st) htail

/-- Two-party Alice–Bob pair trace of `M` on `splicePairOracle base n X Y`: at each step `t`
querying dimension `n + 1` at `(b, pt')`, records `(mleExt p X pt', mleExt p Y pt')`. -/
def algMachinePairTrace (M : AlgOracleMachine) (base : BooleanOracle) (n : Nat) :
    (t : Nat) → AlgMachState → ((Fin n → Bool) → Bool) → ((Fin n → Bool) → Bool) →
      Fin t → ZMod (algPrime (n + 1)) × ZMod (algPrime (n + 1))
  | 0, _, _, _ => Fin.elim0
  | t + 1, st, X, Y =>
      let Õ := mleExtFixed (splicePairOracle base n X Y)
      let p := algPrime (n + 1)
      let entry : ZMod p × ZMod p :=
        match st.halted with
        | some _ => (0, 0)
        | none =>
            match M.code[st.pc]? with
            | some (.queryOracle _) =>
                if h : st.qbuf.length = n + 1 then
                  let pt : Fin (n + 1) → ZMod p := castPoint h (qbufToPoint st.qbuf)
                  (mleExt p X (Fin.tail pt), mleExt p Y (Fin.tail pt))
                else (0, 0)
            | _ => (0, 0)
      consVec entry (algMachinePairTrace M base n t (stepAlgMachine M Õ st) X Y)

/-- **Machine Two-Party Rectangle Cut-and-Paste Lemma (`algOracleMachine_pairTrace_cut_paste`):**
If `(X₁, Y₁)` and `(X₂, Y₂)` produce the identical Alice–Bob pair trace of `M`, then the
cross-pair `(X₁, Y₂)` produces the exact same pair trace and final configuration as `(X₁, Y₁)`,
and `(X₂, Y₂)` produces the exact same final configuration as `(X₁, Y₁)`. -/
theorem algOracleMachine_pairTrace_cut_paste (M : AlgOracleMachine) (base : BooleanOracle) (n : Nat)
    (X₁ Y₁ X₂ Y₂ : (Fin n → Bool) → Bool) :
    ∀ (t : Nat) (st : AlgMachState),
      algMachinePairTrace M base n t st X₁ Y₁ = algMachinePairTrace M base n t st X₂ Y₂ →
      algMachinePairTrace M base n t st X₁ Y₂ = algMachinePairTrace M base n t st X₁ Y₁ ∧
        runAlgMachineSteps M (mleExtFixed (splicePairOracle base n X₁ Y₂)) t st =
          runAlgMachineSteps M (mleExtFixed (splicePairOracle base n X₁ Y₁)) t st ∧
        runAlgMachineSteps M (mleExtFixed (splicePairOracle base n X₂ Y₂)) t st =
          runAlgMachineSteps M (mleExtFixed (splicePairOracle base n X₁ Y₁)) t st
  | 0, _, _ => ⟨rfl, rfl, rfl⟩
  | t + 1, st, htr => by
      let Õ₁₁ := mleExtFixed (splicePairOracle base n X₁ Y₁)
      let Õ₂₂ := mleExtFixed (splicePairOracle base n X₂ Y₂)
      let Õ₁₂ := mleExtFixed (splicePairOracle base n X₁ Y₂)
      let p := algPrime (n + 1)
      have h0 : algMachinePairTrace M base n (t + 1) st X₁ Y₁ 0 =
          algMachinePairTrace M base n (t + 1) st X₂ Y₂ 0 := congrFun htr 0
      have hstep : stepAlgMachine M Õ₁₂ st = stepAlgMachine M Õ₁₁ st ∧
          stepAlgMachine M Õ₂₂ st = stepAlgMachine M Õ₁₁ st ∧
          algMachinePairTrace M base n (t + 1) st X₁ Y₂ 0 =
            algMachinePairTrace M base n (t + 1) st X₁ Y₁ 0 := by
        unfold stepAlgMachine
        cases hh : st.halted with
        | some _ => simp [algMachinePairTrace, hh]
        | none =>
            cases hm : M.code[st.pc]? with
            | none => simp [algMachinePairTrace, hh, hm]
            | some instr =>
                cases instr with
                | queryOracle dst =>
                    dsimp only
                    by_cases hdim : st.qbuf.length = n + 1
                    · let pt : Fin (n + 1) → ZMod p := castPoint hdim (qbufToPoint st.qbuf)
                      have hpt_eq : consVec (pt 0) (Fin.tail pt) = pt := consVec_self_tail pt
                      have hpair : (mleExt p X₁ (Fin.tail pt), mleExt p Y₁ (Fin.tail pt)) =
                          (mleExt p X₂ (Fin.tail pt), mleExt p Y₂ (Fin.tail pt)) := by
                        simpa [algMachinePairTrace, hh, hm, hdim, pt, p] using h0
                      obtain ⟨hX, hY⟩ := Prod.mk.inj hpair
                      have h12 : Õ₁₂ (n + 1) pt = Õ₁₁ (n + 1) pt := by
                        dsimp only [Õ₁₂, Õ₁₁]
                        rw [← hpt_eq, mleExtFixed_pairOracle, mleExtFixed_pairOracle, hY]
                      have h22 : Õ₂₂ (n + 1) pt = Õ₁₁ (n + 1) pt := by
                        dsimp only [Õ₂₂, Õ₁₁]
                        rw [← hpt_eq, mleExtFixed_pairOracle, mleExtFixed_pairOracle, hX, hY]
                      have hv12 : (Õ₁₂ st.qbuf.length (qbufToPoint st.qbuf)).val =
                          (Õ₁₁ st.qbuf.length (qbufToPoint st.qbuf)).val := by
                        rw [algOracle_castPoint Õ₁₂ hdim, algOracle_castPoint Õ₁₁ hdim, h12]
                      have hv22 : (Õ₂₂ st.qbuf.length (qbufToPoint st.qbuf)).val =
                          (Õ₁₁ st.qbuf.length (qbufToPoint st.qbuf)).val := by
                        rw [algOracle_castPoint Õ₂₂ hdim, algOracle_castPoint Õ₁₁ hdim, h22]
                      refine ⟨?_, ?_, ?_⟩
                      · rw [hv12]
                      · rw [hv22]
                      · simp only [algMachinePairTrace, hh, hm, hdim, ↓reduceDIte, consVec_zero]
                        exact Prod.ext rfl hY.symm
                    · have hne12 := mleExtFixed_splicePairOracle_ne base hdim X₁ Y₂ (qbufToPoint st.qbuf)
                      have hne11 := mleExtFixed_splicePairOracle_ne base hdim X₁ Y₁ (qbufToPoint st.qbuf)
                      have hne22 := mleExtFixed_splicePairOracle_ne base hdim X₂ Y₂ (qbufToPoint st.qbuf)
                      have hv12 : (Õ₁₂ st.qbuf.length (qbufToPoint st.qbuf)).val =
                          (Õ₁₁ st.qbuf.length (qbufToPoint st.qbuf)).val := by
                        dsimp only [Õ₁₂, Õ₁₁]; rw [hne12, hne11]
                      have hv22 : (Õ₂₂ st.qbuf.length (qbufToPoint st.qbuf)).val =
                          (Õ₁₁ st.qbuf.length (qbufToPoint st.qbuf)).val := by
                        dsimp only [Õ₂₂, Õ₁₁]; rw [hne22, hne11]
                      refine ⟨?_, ?_, ?_⟩
                      · rw [hv12]
                      · rw [hv22]
                      · simp [algMachinePairTrace, hh, hm, hdim]
                | _ => simp [algMachinePairTrace, hh, hm]
      have htail : algMachinePairTrace M base n t (stepAlgMachine M Õ₁₁ st) X₁ Y₁ =
          algMachinePairTrace M base n t (stepAlgMachine M Õ₂₂ st) X₂ Y₂ :=
        funext fun j => by
          have hj := congrFun htr j.succ
          simp only [algMachinePairTrace, consVec_succ] at hj
          exact hj
      rw [hstep.2.1] at htail
      obtain ⟨htr_rec, hrun_rec, hrun22_rec⟩ := algOracleMachine_pairTrace_cut_paste M base n
        X₁ Y₁ X₂ Y₂ t (stepAlgMachine M Õ₁₁ st) htail
      refine ⟨?_, ?_, ?_⟩
      · funext i
        refine Fin.cases hstep.2.2 (fun j => ?_) i
        simp only [algMachinePairTrace, consVec_succ]
        rw [hstep.1]
        exact congrFun htr_rec j
      · rw [runAlgMachineSteps, runAlgMachineSteps, hstep.1]
        exact hrun_rec
      · rw [runAlgMachineSteps, runAlgMachineSteps, hstep.2.1]
        exact hrun22_rec

/-! ### Circuit Query Logs, Locality, Transcript Counting & Two-Party Cut-and-Paste -/

private def gateQueryEntry (Õ : AlgOracle) (acc : List Nat) : AlgGate → List AlgQueryEntry
  | .oracle m args =>
      let pt : Fin m → ZMod (algPrime m) :=
        fun j => ((acc.getD (args.getD j.1 0) 0 : Nat) : ZMod (algPrime m))
      [⟨m, (pt, Õ m pt)⟩]
  | _ => []

/-- Record all oracle queries and answers made during topological evaluation of gate list `gs`. -/
def algCircuitQueryLogAux {n : Nat} (Õ : AlgOracle) (x : Fin n → Bool) :
    List AlgGate → List Nat → List AlgQueryEntry
  | [], _ => []
  | g :: gs, acc =>
      gateQueryEntry Õ acc g ++ algCircuitQueryLogAux Õ x gs (acc ++ [evalAlgGate Õ x acc g])

/-- Query-answer log of evaluating `C : AlgOracleCircuit` on input `x` with oracle `Õ`. -/
def algCircuitQueryLog {n : Nat} (C : AlgOracleCircuit) (Õ : AlgOracle) (x : Fin n → Bool) :
    List AlgQueryEntry :=
  algCircuitQueryLogAux Õ x C.gates []

private theorem algCircuitQueryLogAux_length_le {n : Nat} (Õ : AlgOracle) (x : Fin n → Bool) :
    ∀ (gs : List AlgGate) (acc : List Nat), (algCircuitQueryLogAux Õ x gs acc).length ≤ gs.length
  | [], _ => Nat.le_refl 0
  | g :: gs, acc => by
      have ih := algCircuitQueryLogAux_length_le Õ x gs (acc ++ [evalAlgGate Õ x acc g])
      cases g <;> simp [algCircuitQueryLogAux, gateQueryEntry] <;> omega

/-- An `S`-size `AlgOracleCircuit` makes at most `C.size` adaptive oracle queries. -/
theorem algOracleCircuit_query_count_le {n : Nat} (C : AlgOracleCircuit) (Õ : AlgOracle)
    (x : Fin n → Bool) : (algCircuitQueryLog C Õ x).length ≤ C.size :=
  le_trans (algCircuitQueryLogAux_length_le Õ x C.gates []) C.gates_length_le_size

private theorem algCircuit_agree_on_queries_aux {n : Nat} (Õ₁ Õ₂ : AlgOracle) (x : Fin n → Bool) :
    ∀ (gs : List AlgGate) (acc : List Nat),
      (∀ e ∈ algCircuitQueryLogAux Õ₁ x gs acc, Õ₂ e.1 e.2.1 = Õ₁ e.1 e.2.1) →
      evalAlgGates Õ₂ x gs acc = evalAlgGates Õ₁ x gs acc ∧
        algCircuitQueryLogAux Õ₂ x gs acc = algCircuitQueryLogAux Õ₁ x gs acc
  | [], _, _ => ⟨rfl, rfl⟩
  | g :: gs, acc, hagree => by
      have hg : evalAlgGate Õ₂ x acc g = evalAlgGate Õ₁ x acc g ∧
          gateQueryEntry Õ₂ acc g = gateQueryEntry Õ₁ acc g := by
        cases g with
        | oracle m args =>
            let pt : Fin m → ZMod (algPrime m) :=
              fun j => ((acc.getD (args.getD j.1 0) 0 : Nat) : ZMod (algPrime m))
            have hmem : (⟨m, (pt, Õ₁ m pt)⟩ : AlgQueryEntry) ∈
                algCircuitQueryLogAux Õ₁ x (.oracle m args :: gs) acc := by
              simp [algCircuitQueryLogAux, gateQueryEntry, pt]
            have heq := hagree _ hmem
            simp only [evalAlgGate, gateQueryEntry]
            change (Õ₂ m pt).val = (Õ₁ m pt).val ∧
              ([⟨m, (pt, Õ₂ m pt)⟩] : List AlgQueryEntry) = [⟨m, (pt, Õ₁ m pt)⟩]
            rw [heq]
            exact ⟨rfl, rfl⟩
        | _ => exact ⟨rfl, rfl⟩
      have htail := algCircuit_agree_on_queries_aux Õ₁ Õ₂ x gs (acc ++ [evalAlgGate Õ₁ x acc g])
        (fun e he => hagree e (by simp only [algCircuitQueryLogAux]; exact List.mem_append_right _ he))
      refine ⟨?_, ?_⟩
      · rw [evalAlgGates, evalAlgGates, hg.1, htail.1]
      · simp only [algCircuitQueryLogAux, hg.1, hg.2, htail.2]

/-- **Circuit Oracle-Agreement Locality (`algOracleCircuit_agree_on_queries`):**
If `Õ₁` and `Õ₂` agree on every query asked during `C`'s evaluation on `Õ₁`, then `C` produces
the exact same query log and Boolean output on `Õ₂` as on `Õ₁`. -/
theorem algOracleCircuit_agree_on_queries {n : Nat} (C : AlgOracleCircuit) (Õ₁ Õ₂ : AlgOracle)
    (x : Fin n → Bool)
    (hagree : ∀ e ∈ algCircuitQueryLog C Õ₁ x, Õ₂ e.1 e.2.1 = Õ₁ e.1 e.2.1) :
    evalAlgCircuit C Õ₂ x = evalAlgCircuit C Õ₁ x ∧
      algCircuitQueryLog C Õ₂ x = algCircuitQueryLog C Õ₁ x := by
  obtain ⟨hev, hlog⟩ := algCircuit_agree_on_queries_aux Õ₁ Õ₂ x C.gates [] hagree
  exact ⟨by simp [evalAlgCircuit, hev], hlog⟩

/-- Every oracle gate in `C` has fan-in `m ≤ C.size`, so if `Õ₁` and `Õ₂` agree on all
dimensions `d ≤ C.size`, then `evalAlgCircuit C Õ₂ x = evalAlgCircuit C Õ₁ x`. -/
theorem algOracleCircuit_agree_le_size {n : Nat} (C : AlgOracleCircuit) (Õ₁ Õ₂ : AlgOracle)
    (x : Fin n → Bool) (h : ∀ d ≤ C.size, ∀ pt, Õ₂ d pt = Õ₁ d pt) :
    evalAlgCircuit C Õ₂ x = evalAlgCircuit C Õ₁ x := by
  refine (algOracleCircuit_agree_on_queries C Õ₁ Õ₂ x fun e he => ?_).1
  suffices hdim : ∀ (gs : List AlgGate) (acc : List Nat),
      (∀ g ∈ gs, g.gateCost ≤ C.size) →
      ∀ e ∈ algCircuitQueryLogAux Õ₁ x gs acc, e.1 ≤ C.size by
    exact h e.1 (hdim C.gates [] (fun g hg =>
      List.le_sum_of_mem (List.mem_map.mpr ⟨g, hg, rfl⟩)) e he) e.2.1
  intro gs
  induction gs with
  | nil => intro _ _ e he; simp [algCircuitQueryLogAux] at he
  | cons g gs ih =>
      intro acc hcost e he
      simp only [algCircuitQueryLogAux, List.mem_append] at he
      rcases he with hhere | hrest
      · cases g with
        | oracle m args =>
            simp only [gateQueryEntry, List.mem_singleton] at hhere
            subst hhere
            have hgc := hcost (.oracle m args) List.mem_cons_self
            simp only [AlgGate.gateCost] at hgc
            dsimp only
            omega
        | _ => simp [gateQueryEntry] at hhere
      · exact ih _ (fun g' hg' => hcost g' (List.mem_cons_of_mem _ hg')) e hrest

/-- Fixed-dimension slice transcript of gate list `gs` padded to length `S`. -/
def algCircuitSliceTraceAux {n : Nat} (Õ : AlgOracle) (x : Fin n → Bool) (m : Nat) :
    (S : Nat) → List AlgGate → List Nat → Fin S → ZMod (algPrime m)
  | 0, _, _ => Fin.elim0
  | _ + 1, [], _ => fun _ => 0
  | S + 1, g :: gs, acc =>
      let ans : ZMod (algPrime m) :=
        match g with
        | .oracle d args =>
            if d = m then
              let pt : Fin m → ZMod (algPrime m) :=
                fun j => ((acc.getD (args.getD j.1 0) 0 : Nat) : ZMod (algPrime m))
              Õ m pt
            else 0
        | _ => 0
      consVec ans (algCircuitSliceTraceAux Õ x m S gs (acc ++ [evalAlgGate Õ x acc g]))

/-- Fixed-dimension slice transcript of `C` at dimension `m` padded to length `S`. -/
def algCircuitSliceTrace {n : Nat} (C : AlgOracleCircuit) (Õ : AlgOracle) (x : Fin n → Bool)
    (m S : Nat) : Fin S → ZMod (algPrime m) :=
  algCircuitSliceTraceAux Õ x m S C.gates []

/-- **Circuit Transcript Counting Lemma (`algOracleCircuit_transcript_card_le`):**
For any circuit `C`, fixed dimension `m`, and gate bound `S`, any list of oracles generates
at most `(algPrime m) ^ S` distinct slice transcripts. -/
theorem algOracleCircuit_transcript_card_le {n : Nat} (C : AlgOracleCircuit) (x : Fin n → Bool)
    (m S : Nat) (oracles : List AlgOracle) :
    (oracles.map fun Õ => algCircuitSliceTrace C Õ x m S).dedup.length ≤ (algPrime m) ^ S := by
  have hsub : ∀ τ ∈ (oracles.map fun Õ => algCircuitSliceTrace C Õ x m S).dedup,
      τ ∈ allFieldPoints (algPrime m) S := fun τ _ => mem_allFieldPoints (algPrime_one_le m) τ
  have hnd := List.nodup_dedup (oracles.map fun Õ => algCircuitSliceTrace C Õ x m S)
  have h1 := List.toFinset_card_of_nodup hnd
  have h2 := List.toFinset_card_of_nodup (allFieldPoints_nodup (algPrime m) S)
  have hle : ((oracles.map fun Õ => algCircuitSliceTrace C Õ x m S).dedup).length ≤
      (allFieldPoints (algPrime m) S).length := by
    rw [← h1, ← h2]
    exact Finset.card_le_card fun z hz => List.mem_toFinset.mpr (hsub z (List.mem_toFinset.mp hz))
  rwa [allFieldPoints_length (algPrime_one_le m) S] at hle

/-- Two-party Alice–Bob pair trace of gate list `gs` on `splicePairOracle base n X Y`,
padded to length `S`. -/
def algCircuitPairTraceAux {nIn : Nat} (base : BooleanOracle) (n : Nat) (x : Fin nIn → Bool) :
    (S : Nat) → List AlgGate → List Nat → ((Fin n → Bool) → Bool) → ((Fin n → Bool) → Bool) →
      Fin S → ZMod (algPrime (n + 1)) × ZMod (algPrime (n + 1))
  | 0, _, _, _, _ => Fin.elim0
  | _ + 1, [], _, _, _ => fun _ => (0, 0)
  | S + 1, g :: gs, acc, X, Y =>
      let Õ := mleExtFixed (splicePairOracle base n X Y)
      let p := algPrime (n + 1)
      let entry : ZMod p × ZMod p :=
        match g with
        | .oracle d args =>
            if d = n + 1 then
              let pt : Fin (n + 1) → ZMod p :=
                fun j => ((acc.getD (args.getD j.1 0) 0 : Nat) : ZMod p)
              (mleExt p X (Fin.tail pt), mleExt p Y (Fin.tail pt))
            else (0, 0)
        | _ => (0, 0)
      consVec entry (algCircuitPairTraceAux base n x S gs (acc ++ [evalAlgGate Õ x acc g]) X Y)

/-- Two-party Alice–Bob pair trace of `C : AlgOracleCircuit` on `splicePairOracle base n X Y`. -/
def algCircuitPairTrace {nIn : Nat} (C : AlgOracleCircuit) (base : BooleanOracle) (n : Nat)
    (x : Fin nIn → Bool) (S : Nat) (X Y : (Fin n → Bool) → Bool) :
    Fin S → ZMod (algPrime (n + 1)) × ZMod (algPrime (n + 1)) :=
  algCircuitPairTraceAux base n x S C.gates [] X Y

private theorem algCircuitPairTraceAux_cut_paste {nIn : Nat} (base : BooleanOracle) (n : Nat)
    (x : Fin nIn → Bool) (X₁ Y₁ X₂ Y₂ : (Fin n → Bool) → Bool) :
    ∀ (S : Nat) (gs : List AlgGate) (acc : List Nat),
      gs.length ≤ S →
      algCircuitPairTraceAux base n x S gs acc X₁ Y₁ =
        algCircuitPairTraceAux base n x S gs acc X₂ Y₂ →
      algCircuitPairTraceAux base n x S gs acc X₁ Y₂ =
        algCircuitPairTraceAux base n x S gs acc X₁ Y₁ ∧
      evalAlgGates (mleExtFixed (splicePairOracle base n X₁ Y₂)) x gs acc =
        evalAlgGates (mleExtFixed (splicePairOracle base n X₁ Y₁)) x gs acc ∧
      evalAlgGates (mleExtFixed (splicePairOracle base n X₂ Y₂)) x gs acc =
        evalAlgGates (mleExtFixed (splicePairOracle base n X₁ Y₁)) x gs acc
  | 0, [], _, _, _ => ⟨rfl, rfl, rfl⟩
  | _ + 1, [], _, _, _ => ⟨rfl, rfl, rfl⟩
  | 0, _ :: _, _, hlen, _ => by simp at hlen
  | S + 1, g :: gs, acc, hlen, htr => by
      let Õ₁₁ := mleExtFixed (splicePairOracle base n X₁ Y₁)
      let Õ₂₂ := mleExtFixed (splicePairOracle base n X₂ Y₂)
      let Õ₁₂ := mleExtFixed (splicePairOracle base n X₁ Y₂)
      let p := algPrime (n + 1)
      have h0 : algCircuitPairTraceAux base n x (S + 1) (g :: gs) acc X₁ Y₁ 0 =
          algCircuitPairTraceAux base n x (S + 1) (g :: gs) acc X₂ Y₂ 0 := congrFun htr 0
      have hg : evalAlgGate Õ₁₂ x acc g = evalAlgGate Õ₁₁ x acc g ∧
          evalAlgGate Õ₂₂ x acc g = evalAlgGate Õ₁₁ x acc g ∧
          algCircuitPairTraceAux base n x (S + 1) (g :: gs) acc X₁ Y₂ 0 =
            algCircuitPairTraceAux base n x (S + 1) (g :: gs) acc X₁ Y₁ 0 := by
        cases g with
        | oracle d args =>
            by_cases hdim : d = n + 1
            · subst hdim
              let pt : Fin (n + 1) → ZMod p :=
                fun j => ((acc.getD (args.getD j.1 0) 0 : Nat) : ZMod p)
              have hpt_eq : consVec (pt 0) (Fin.tail pt) = pt := consVec_self_tail pt
              have hpair : (mleExt p X₁ (Fin.tail pt), mleExt p Y₁ (Fin.tail pt)) =
                  (mleExt p X₂ (Fin.tail pt), mleExt p Y₂ (Fin.tail pt)) := by
                simpa [algCircuitPairTraceAux, pt, p] using h0
              obtain ⟨hX, hY⟩ := Prod.mk.inj hpair
              have h12 : Õ₁₂ (n + 1) pt = Õ₁₁ (n + 1) pt := by
                dsimp only [Õ₁₂, Õ₁₁]
                rw [← hpt_eq, mleExtFixed_pairOracle, mleExtFixed_pairOracle, hY]
              have h22 : Õ₂₂ (n + 1) pt = Õ₁₁ (n + 1) pt := by
                dsimp only [Õ₂₂, Õ₁₁]
                rw [← hpt_eq, mleExtFixed_pairOracle, mleExtFixed_pairOracle, hX, hY]
              refine ⟨?_, ?_, ?_⟩
              · simp only [evalAlgGate]; exact congrArg ZMod.val h12
              · simp only [evalAlgGate]; exact congrArg ZMod.val h22
              · simp only [algCircuitPairTraceAux, ↓reduceIte, consVec_zero]
                exact Prod.ext rfl hY.symm
            · let pt : Fin d → ZMod (algPrime d) :=
                fun j => ((acc.getD (args.getD j.1 0) 0 : Nat) : ZMod (algPrime d))
              have hne12 := mleExtFixed_splicePairOracle_ne base hdim X₁ Y₂ pt
              have hne11 := mleExtFixed_splicePairOracle_ne base hdim X₁ Y₁ pt
              have hne22 := mleExtFixed_splicePairOracle_ne base hdim X₂ Y₂ pt
              refine ⟨?_, ?_, ?_⟩
              · simp only [evalAlgGate]; exact congrArg ZMod.val (hne12.trans hne11.symm)
              · simp only [evalAlgGate]; exact congrArg ZMod.val (hne22.trans hne11.symm)
              · simp [algCircuitPairTraceAux, hdim]
        | _ => exact ⟨rfl, rfl, rfl⟩
      have htail : algCircuitPairTraceAux base n x S gs (acc ++ [evalAlgGate Õ₁₁ x acc g]) X₁ Y₁ =
          algCircuitPairTraceAux base n x S gs (acc ++ [evalAlgGate Õ₂₂ x acc g]) X₂ Y₂ :=
        funext fun j => by
          have hj := congrFun htr j.succ
          simp only [algCircuitPairTraceAux, consVec_succ] at hj
          exact hj
      rw [hg.2.1] at htail
      obtain ⟨htr_rec, hev_rec, hev22_rec⟩ := algCircuitPairTraceAux_cut_paste base n x
        X₁ Y₁ X₂ Y₂ S gs (acc ++ [evalAlgGate Õ₁₁ x acc g]) (by simp at hlen; omega) htail
      refine ⟨?_, ?_, ?_⟩
      · funext i
        refine Fin.cases hg.2.2 (fun j => ?_) i
        simp only [algCircuitPairTraceAux, consVec_succ]
        rw [hg.1]
        exact congrFun htr_rec j
      · rw [evalAlgGates, evalAlgGates, hg.1]
        exact hev_rec
      · rw [evalAlgGates, evalAlgGates, hg.2.1]
        exact hev22_rec

/-- **Circuit Two-Party Rectangle Cut-and-Paste Lemma (`algOracleCircuit_pairTrace_cut_paste`):**
For any circuit `C` with `C.size ≤ S`, if `(X₁, Y₁)` and `(X₂, Y₂)` produce the identical
Alice–Bob pair trace, then the cross-pair `(X₁, Y₂)` produces the exact same pair trace
and Boolean circuit output as `(X₁, Y₁)`, and `(X₂, Y₂)` produces the exact same output as `(X₁, Y₁)`. -/
theorem algOracleCircuit_pairTrace_cut_paste {nIn : Nat} (C : AlgOracleCircuit)
    (base : BooleanOracle) (n : Nat) (x : Fin nIn → Bool) (S : Nat)
    (hsz : C.size ≤ S) (X₁ Y₁ X₂ Y₂ : (Fin n → Bool) → Bool)
    (htr : algCircuitPairTrace C base n x S X₁ Y₁ = algCircuitPairTrace C base n x S X₂ Y₂) :
    algCircuitPairTrace C base n x S X₁ Y₂ = algCircuitPairTrace C base n x S X₁ Y₁ ∧
      evalAlgCircuit C (mleExtFixed (splicePairOracle base n X₁ Y₂)) x =
        evalAlgCircuit C (mleExtFixed (splicePairOracle base n X₁ Y₁)) x ∧
      evalAlgCircuit C (mleExtFixed (splicePairOracle base n X₂ Y₂)) x =
        evalAlgCircuit C (mleExtFixed (splicePairOracle base n X₁ Y₁)) x := by
  have hgl : C.gates.length ≤ S := le_trans C.gates_length_le_size hsz
  obtain ⟨htr', hev', hev22'⟩ :=
    algCircuitPairTraceAux_cut_paste base n x X₁ Y₁ X₂ Y₂ S C.gates [] hgl htr
  exact ⟨htr', by simp [evalAlgCircuit, hev'], by simp [evalAlgCircuit, hev22']⟩

/-- Finite cardinality bound on the space of `K`-input Alice–Bob pair traces:
`Fintype.card (Fin K → Fin S → ZMod (algPrime m) × ZMod (algPrime m)) = (algPrime m) ^ (2 * K * S)`. -/
theorem multiPairTrace_card (m K S : Nat) :
    letI : NeZero (algPrime m) := ⟨Nat.ne_of_gt (algPrime_pos m)⟩
    Fintype.card (Fin K → Fin S → ZMod (algPrime m) × ZMod (algPrime m)) =
      (algPrime m) ^ (2 * K * S) := by
  let _ : NeZero (algPrime m) := ⟨Nat.ne_of_gt (algPrime_pos m)⟩
  simp only [Fintype.card_pi, Fintype.card_prod, ZMod.card, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_mul]
  congr 1; ring

/-! ## Section 5: Pure-`Nat` Constant-Error Exponential Corruption Lemma for `DISJ` -/

/-- The uniform family of `k`-element subsets of `Fin N`. -/
def kSubsets (N k : Nat) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Fin N)).powersetCard k

/-- Exact cardinality `(kSubsets N k).card = N.choose k`. -/
@[simp] theorem card_kSubsets (N k : Nat) : (kSubsets N k).card = N.choose k := by
  simp [kSubsets]

private theorem descFactorial_ratio_le {a b : Nat} (hab : a ≤ b) :
    ∀ j : Nat, b ^ j * a.descFactorial j ≤ a ^ j * b.descFactorial j
  | 0 => by simp
  | j + 1 => by
      have ih := descFactorial_ratio_le hab j
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.pow_succ', Nat.pow_succ']
      have hstep : b * (a - j) ≤ a * (b - j) := by
        by_cases hja : j ≤ a
        · have hjb : j ≤ b := le_trans hja hab
          rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_comm a b]
          exact Nat.sub_le_sub_left (Nat.mul_le_mul_right j hab) (b * a)
        · have h0 : a - j = 0 := by omega
          rw [h0, Nat.mul_zero]; exact Nat.zero_le _
      calc
        b * b ^ j * ((a - j) * a.descFactorial j)
            = (b * (a - j)) * (b ^ j * a.descFactorial j) := by ring
        _ ≤ (a * (b - j)) * (a ^ j * b.descFactorial j) := Nat.mul_le_mul hstep ih
        _ = a * a ^ j * ((b - j) * b.descFactorial j) := by ring

private theorem choose_mul_descFactorial_eq {N k : Nat} (hkN : k ≤ N) :
    ∀ j : Nat, j ≤ k →
      N.choose k * k.descFactorial j = (N - j).choose (k - j) * N.descFactorial j
  | 0, _ => by simp
  | j + 1, hj => by
      have ih := choose_mul_descFactorial_eq hkN j (by omega)
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      have hstep : (k - j) * (N - j).choose (k - j) =
          (N - j) * (N - (j + 1)).choose (k - (j + 1)) := by
        have h1 : N - j = (N - (j + 1)) + 1 := by omega
        have h2 : k - j = (k - (j + 1)) + 1 := by omega
        rw [h1, h2]
        have hch := Nat.add_one_mul_choose_eq (N - (j + 1)) (k - (j + 1))
        linarith
      calc
        N.choose k * ((k - j) * k.descFactorial j)
            = (k - j) * (N.choose k * k.descFactorial j) := by ring
        _ = (k - j) * ((N - j).choose (k - j) * N.descFactorial j) := by rw [ih]
        _ = ((k - j) * (N - j).choose (k - j)) * N.descFactorial j := by ring
        _ = ((N - j) * (N - (j + 1)).choose (k - (j + 1))) * N.descFactorial j := by rw [hstep]
        _ = (N - (j + 1)).choose (k - (j + 1)) * ((N - j) * N.descFactorial j) := by ring

/-- Partition cardinality identity for `Finset.filter` and its negation. -/
theorem card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  simpa only [Finset.card_eq_sum_ones] using
    Finset.sum_filter_add_sum_filter_not s p (fun _ => 1)

private theorem card_kSubsets_containing {N k : Nat} (T : Finset (Fin N)) (hT : T.card ≤ k) :
    ((kSubsets N k).filter (fun X => T ⊆ X)).card = (N - T.card).choose (k - T.card) := by
  have hbij : ((kSubsets N k).filter (fun X => T ⊆ X)).card =
      ((Finset.univ \ T).powersetCard (k - T.card)).card := by
    refine Finset.card_bij (fun X _ => X \ T) ?_ ?_ ?_
    · intro X hX
      simp only [Finset.mem_filter, kSubsets, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hX ⊢
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ X) (Finset.Subset.refl T), ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hX.2, hX.1]
    · intro X₁ hX₁ X₂ hX₂ heq
      simp only [Finset.mem_filter] at hX₁ hX₂
      rw [← Finset.sdiff_union_of_subset hX₁.2, ← Finset.sdiff_union_of_subset hX₂.2, heq]
    · intro Y hY
      simp only [Finset.mem_powersetCard] at hY
      have hdisj : Disjoint Y T :=
        Disjoint.mono_left hY.1 Finset.sdiff_disjoint
      refine ⟨Y ∪ T, ?_, ?_⟩
      · simp only [Finset.mem_filter, kSubsets, Finset.mem_powersetCard, Finset.subset_univ,
          true_and, Finset.subset_union_right, and_true]
        rw [Finset.card_union_of_disjoint hdisj, hY.2]; omega
      · rw [Finset.union_sdiff_cancel_right hdisj]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin]

/-- **Hypergeometric Moment Bound (`hypergeom_two_pow_sum_le`):**
For any `k ≤ N` and fixed `H ⊆ Fin N`,
`N ^ k * ∑ X ∈ kSubsets N k, 2 ^ (X ∩ H).card ≤ N.choose k * (N + H.card) ^ k`. -/
theorem hypergeom_two_pow_sum_le {N k : Nat} (hkN : k ≤ N) (H : Finset (Fin N)) :
    N ^ k * ∑ X ∈ kSubsets N k, 2 ^ (X ∩ H).card ≤ N.choose k * (N + H.card) ^ k := by
  have hdouble : ∑ X ∈ kSubsets N k, 2 ^ (X ∩ H).card =
      ∑ j ∈ Finset.range (k + 1), H.card.choose j * (N - j).choose (k - j) := by
    have hstep1 : ∑ X ∈ kSubsets N k, 2 ^ (X ∩ H).card =
        ∑ X ∈ kSubsets N k, ∑ T ∈ H.powerset, if T ⊆ X then 1 else 0 := by
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [← Finset.card_powerset, Finset.sum_boole, Nat.cast_id]
      congr 1
      ext T
      simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_inter_iff]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [hstep1, Finset.sum_comm]
    have hpart : ∑ T ∈ H.powerset, ∑ X ∈ kSubsets N k, (if T ⊆ X then 1 else 0) =
        ∑ j ∈ Finset.range (k + 1), ∑ T ∈ H.powersetCard j,
          ((kSubsets N k).filter (fun X => T ⊆ X)).card := by
      have hinner (T : Finset (Fin N)) :
          (∑ X ∈ kSubsets N k, if T ⊆ X then 1 else 0) =
            ((kSubsets N k).filter (fun X => T ⊆ X)).card := by
        rw [Finset.sum_boole, Nat.cast_id]
      simp_rw [hinner]
      have hbi : H.powerset = (Finset.range (H.card + 1)).biUnion (fun j => H.powersetCard j) := by
        ext T
        simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
        exact ⟨fun h => ⟨T.card, Nat.lt_succ_of_le (Finset.card_le_card h), h, rfl⟩,
          fun ⟨_, _, h, _⟩ => h⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range (H.card + 1)) : Set Nat)
          (fun j => H.powersetCard j) := by
        intro i _ j _ hij
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro T hTi hTj
        simp only [Finset.mem_powersetCard] at hTi hTj
        exact hij (hTi.2.symm.trans hTj.2)
      rw [hbi, Finset.sum_biUnion hdisj]
      by_cases hHk : H.card ≤ k
      · refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot => ?_
        simp only [Finset.mem_range] at hj hnot
        have hemp : H.powersetCard j = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
        simp [hemp]
      · refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot => ?_).symm
        simp only [Finset.mem_range] at hj hnot
        refine Finset.sum_eq_zero fun T hT => ?_
        simp only [Finset.mem_powersetCard] at hT
        have hemp : (kSubsets N k).filter (fun X => T ⊆ X) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro X hX hTX
          simp only [kSubsets, Finset.mem_powersetCard] at hX
          have := Finset.card_le_card hTX
          omega
        simp [hemp]
    rw [hpart]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hconst : ∀ T ∈ H.powersetCard j,
        ((kSubsets N k).filter (fun X => T ⊆ X)).card = (N - j).choose (k - j) := fun T hT => by
      have hTc : T.card = j := (Finset.mem_powersetCard.mp hT).2
      rw [card_kSubsets_containing T (by omega), hTc]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  rw [hdouble, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      N ^ k * (H.card.choose j * (N - j).choose (k - j)) ≤
        N.choose k * (H.card ^ j * N ^ (k - j) * k.choose j) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hHN : H.card ≤ N := by
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ H
    have hpos : 0 < j.factorial * N.descFactorial j :=
      Nat.mul_pos (Nat.factorial_pos j) (Nat.descFactorial_pos.mpr (by omega))
    have hstep : N ^ j * (H.card.choose j * (N - j).choose (k - j)) ≤
        N.choose k * k.choose j * H.card ^ j := by
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      have h1 := choose_mul_descFactorial_eq hkN j hjk
      have h2 := descFactorial_ratio_le hHN j
      have h3 : j.factorial * H.card.choose j = H.card.descFactorial j :=
        (Nat.descFactorial_eq_factorial_mul_choose H.card j).symm
      have h4 : j.factorial * k.choose j = k.descFactorial j :=
        (Nat.descFactorial_eq_factorial_mul_choose k j).symm
      calc
        N ^ j * (H.card.choose j * (N - j).choose (k - j)) * (j.factorial * N.descFactorial j)
            = (j.factorial * H.card.choose j) * N ^ j * ((N - j).choose (k - j) * N.descFactorial j) := by
                ring
        _ = H.card.descFactorial j * N ^ j * (N.choose k * k.descFactorial j) := by rw [h3, h1]
        _ = (N ^ j * H.card.descFactorial j) * (N.choose k * (j.factorial * k.choose j)) := by
              rw [h4]; ring
        _ ≤ (H.card ^ j * N.descFactorial j) * (N.choose k * (j.factorial * k.choose j)) :=
              Nat.mul_le_mul_right _ h2
        _ = N.choose k * k.choose j * H.card ^ j * (j.factorial * N.descFactorial j) := by ring
    have hpow : N ^ k = N ^ (k - j) * N ^ j := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hjk]
    calc
      N ^ k * (H.card.choose j * (N - j).choose (k - j))
          = N ^ (k - j) * (N ^ j * (H.card.choose j * (N - j).choose (k - j))) := by rw [hpow]; ring
      _ ≤ N ^ (k - j) * (N.choose k * k.choose j * H.card ^ j) := Nat.mul_le_mul_left _ hstep
      _ = N.choose k * (H.card ^ j * N ^ (k - j) * k.choose j) := by ring
  calc
    ∑ j ∈ Finset.range (k + 1), N ^ k * (H.card.choose j * (N - j).choose (k - j))
        ≤ ∑ j ∈ Finset.range (k + 1), N.choose k * (H.card ^ j * N ^ (k - j) * k.choose j) :=
          Finset.sum_le_sum hterm
    _ = N.choose k * ∑ j ∈ Finset.range (k + 1), H.card ^ j * N ^ (k - j) * k.choose j := by
          rw [← Finset.mul_sum]
    _ = N.choose k * (H.card + N) ^ k := by rw [add_pow]; simp only [Nat.cast_id]
    _ = N.choose k * (N + H.card) ^ k := by rw [Nat.add_comm]

/-- Exponential Markov bound on heavy intersections: if `16 * H.card ≤ 9 * N`, `k = 4 * m`,
and `k ≤ N` with `0 < N`, then at most `(3 / 4) ^ m` of `kSubsets N k` meets `H` in `≥ 3 * m`
elements. -/
theorem heavy_inter_card_le {N m : Nat} (hN : 0 < N) (hkN : 4 * m ≤ N)
    (H : Finset (Fin N)) (hH : 16 * H.card ≤ 9 * N) :
    4 ^ m * ((kSubsets N (4 * m)).filter fun X => 3 * m ≤ (X ∩ H).card).card ≤
      3 ^ m * N.choose (4 * m) := by
  let k := 4 * m
  let Heavy := (kSubsets N k).filter fun X => 3 * m ≤ (X ∩ H).card
  have hmarkov : 2 ^ (3 * m) * Heavy.card ≤ ∑ X ∈ kSubsets N k, 2 ^ (X ∩ H).card := by
    calc
      2 ^ (3 * m) * Heavy.card
          = ∑ _X ∈ Heavy, 2 ^ (3 * m) := by simp [Nat.mul_comm]
      _ ≤ ∑ X ∈ Heavy, 2 ^ (X ∩ H).card :=
            Finset.sum_le_sum fun X hX =>
              Nat.pow_le_pow_right (by decide) (Finset.mem_filter.mp hX).2
      _ ≤ ∑ X ∈ kSubsets N k, 2 ^ (X ∩ H).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hmom := hypergeom_two_pow_sum_le hkN H
  have h16 : 16 * (N + H.card) ≤ 25 * N := by omega
  have h16pow : 16 ^ k * (N + H.card) ^ k ≤ 25 ^ k * N ^ k := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left h16 k
  have hbound : 16 ^ k * 2 ^ (3 * m) * Heavy.card ≤ 25 ^ k * N.choose k := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos hN : 0 < N ^ k)
    calc
      16 ^ k * 2 ^ (3 * m) * Heavy.card * N ^ k
          = 16 ^ k * (N ^ k * (2 ^ (3 * m) * Heavy.card)) := by ring
      _ ≤ 16 ^ k * (N ^ k * ∑ X ∈ kSubsets N k, 2 ^ (X ∩ H).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmarkov)
      _ ≤ 16 ^ k * (N.choose k * (N + H.card) ^ k) := Nat.mul_le_mul_left _ hmom
      _ = N.choose k * (16 ^ k * (N + H.card) ^ k) := by ring
      _ ≤ N.choose k * (25 ^ k * N ^ k) := Nat.mul_le_mul_left _ h16pow
      _ = 25 ^ k * N.choose k * N ^ k := by ring
  have hconst : 4 * 25 ^ 4 ≤ 3 * (16 ^ 4 * 2 ^ 3) := by decide
  have hconstm : 4 ^ m * 25 ^ k ≤ 3 ^ m * (16 ^ k * 2 ^ (3 * m)) := by
    have hpow := Nat.pow_le_pow_left hconst m
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
    simpa [k, Nat.mul_comm] using hpow
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 16))
    (Nat.pow_pos (by decide : 0 < 2)) : 0 < 16 ^ k * 2 ^ (3 * m))
  calc
    4 ^ m * Heavy.card * (16 ^ k * 2 ^ (3 * m))
        = 4 ^ m * (16 ^ k * 2 ^ (3 * m) * Heavy.card) := by ring
    _ ≤ 4 ^ m * (25 ^ k * N.choose k) := Nat.mul_le_mul_left _ hbound
    _ = (4 ^ m * 25 ^ k) * N.choose k := by ring
    _ ≤ (3 ^ m * (16 ^ k * 2 ^ (3 * m))) * N.choose k := Nat.mul_le_mul_right _ hconstm
    _ = 3 ^ m * N.choose k * (16 ^ k * 2 ^ (3 * m)) := by ring

/-- Recursive sum of `f (S ∪ X₁ ∪ ... ∪ Xₜ)` over all `t`-tuples `(X₁, ..., Xₜ) ∈ U ^ t`. -/
def iterUnionSum {α : Type*} [DecidableEq α] (U : Finset (Finset α)) :
    Nat → Finset α → (Finset α → Nat) → Nat
  | 0, S, f => f S
  | t + 1, S, f => ∑ X ∈ U, iterUnionSum U t (S ∪ X) f

private theorem iterUnionSum_mono {α : Type*} [DecidableEq α] (U : Finset (Finset α)) :
    ∀ (t : Nat) (S : Finset α) {f g : Finset α → Nat},
      (∀ T, f T ≤ g T) → iterUnionSum U t S f ≤ iterUnionSum U t S g
  | 0, S, _, _, h => h S
  | t + 1, S, _, _, h => Finset.sum_le_sum fun X _ => iterUnionSum_mono U t (S ∪ X) h

private theorem iterUnionSum_add {α : Type*} [DecidableEq α] (U : Finset (Finset α)) :
    ∀ (t : Nat) (S : Finset α) (f g : Finset α → Nat),
      iterUnionSum U t S (fun T => f T + g T) =
        iterUnionSum U t S f + iterUnionSum U t S g
  | 0, _, _, _ => rfl
  | t + 1, S, f, g => by
      simp only [iterUnionSum, iterUnionSum_add U t _ f g, Finset.sum_add_distrib]

private theorem iterUnionSum_const_mul {α : Type*} [DecidableEq α] (U : Finset (Finset α)) :
    ∀ (t : Nat) (S : Finset α) (c : Nat) (f : Finset α → Nat),
      iterUnionSum U t S (fun T => c * f T) = c * iterUnionSum U t S f
  | 0, _, _, _ => rfl
  | t + 1, S, c, f => by
      simp only [iterUnionSum, iterUnionSum_const_mul U t _ c f, Finset.mul_sum]

private theorem iterUnionSum_const {α : Type*} [DecidableEq α] (U : Finset (Finset α)) :
    ∀ (t : Nat) (S : Finset α) (c : Nat),
      iterUnionSum U t S (fun _ => c) = U.card ^ t * c
  | 0, _, _ => by simp [iterUnionSum]
  | t + 1, S, c => by
      simp only [iterUnionSum, iterUnionSum_const U t _ c, Finset.sum_const, smul_eq_mul,
        Nat.pow_succ', Nat.mul_assoc]

private theorem sum_iterUnionSum {α β : Type*} [DecidableEq α] (U : Finset (Finset α))
    (W : Finset β) :
    ∀ (t : Nat) (S : Finset α) (f : β → Finset α → Nat),
      ∑ y ∈ W, iterUnionSum U t S (f y) = iterUnionSum U t S (fun T => ∑ y ∈ W, f y T)
  | 0, _, _ => rfl
  | t + 1, S, f => by
      simp only [iterUnionSum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun X _ => sum_iterUnionSum U W t (S ∪ X) f

private theorem iterUnionSum_disjoint {α : Type*} [DecidableEq α] (U : Finset (Finset α))
    (Y : Finset α) :
    ∀ (t : Nat) (S : Finset α),
      iterUnionSum U t S (fun T => if Disjoint T Y then 1 else 0) =
        if Disjoint S Y then (U.filter fun X => Disjoint X Y).card ^ t else 0
  | 0, S => by simp [iterUnionSum]
  | t + 1, S => by
      simp only [iterUnionSum, iterUnionSum_disjoint U Y t]
      by_cases hSY : Disjoint S Y
      · have hsimp : ∀ X ∈ U,
            (if Disjoint (S ∪ X) Y then (U.filter fun X => Disjoint X Y).card ^ t else 0) =
            if Disjoint X Y then (U.filter fun X => Disjoint X Y).card ^ t else 0 := fun X _ => by
          simp [Finset.disjoint_union_left, hSY]
        rw [Finset.sum_congr rfl hsimp, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
          Nat.pow_succ']
        simp [hSY]
      · have hzero : ∀ X ∈ U,
            (if Disjoint (S ∪ X) Y then (U.filter fun X => Disjoint X Y).card ^ t else 0) = 0 :=
          fun X _ => by
            have hnot : ¬ Disjoint (S ∪ X) Y := fun h => hSY (Finset.disjoint_union_left.mp h).1
            simp [hnot]
        rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
        simp [hSY]

/-- Potential function driving sequential union growth in `stalled_tuples_card_le`. -/
def unionGrowthPot {N : Nat} (m k : Nat) (S : Finset (Fin N)) : Nat :=
  if S.card < k ^ 2 then 4 ^ (4 * k - min (4 * k) (S.card / m)) else 0

private theorem unionGrowthPot_step {m : Nat} (hm : 4 ≤ m)
    {U : Finset (Finset (Fin (4 * (4 * m) ^ 2)))}
    (hUsub : U ⊆ kSubsets (4 * (4 * m) ^ 2) (4 * m))
    (hUlarge : 2 * 3 ^ m * (4 * (4 * m) ^ 2).choose (4 * m) ≤ 4 ^ m * U.card)
    (S : Finset (Fin (4 * (4 * m) ^ 2))) :
    8 * ∑ X ∈ U, unionGrowthPot m (4 * m) (S ∪ X) ≤
      5 * U.card * unionGrowthPot m (4 * m) S := by
  let k := 4 * m
  let N := 4 * k ^ 2
  by_cases hS : S.card < k ^ 2
  · have hNpos : 0 < N := by dsimp [N, k]; nlinarith
    have hkN : 4 * m ≤ N := by dsimp [N, k]; nlinarith
    have hH : 16 * S.card ≤ 9 * N := by dsimp [N]; omega
    have hheavy := heavy_inter_card_le hNpos hkN S hH
    let Bad := U.filter fun X => 3 * m ≤ (X ∩ S).card
    let Good := U.filter fun X => ¬ (3 * m ≤ (X ∩ S).card)
    have hBad_sub : Bad ⊆ (kSubsets N k).filter fun X => 3 * m ≤ (X ∩ S).card :=
      Finset.filter_subset_filter _ hUsub
    have hBad_le : 2 * Bad.card ≤ U.card := by
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (by decide : 0 < 4) : 0 < 4 ^ m)
      have h1 : 4 ^ m * Bad.card ≤ 3 ^ m * N.choose k :=
        le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hBad_sub)) hheavy
      calc
        4 ^ m * (2 * Bad.card) = 2 * (4 ^ m * Bad.card) := by ring
        _ ≤ 2 * (3 ^ m * N.choose k) := Nat.mul_le_mul_left 2 h1
        _ = 2 * 3 ^ m * N.choose k := by ring
        _ ≤ 4 ^ m * U.card := hUlarge
    have hdiv_lt : S.card / m < 4 * k := by
      have hk2 : k ^ 2 = 4 * k * m := by dsimp [k]; ring
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr (by omega)
    have hpotS : unionGrowthPot m k S = 4 ^ (4 * k - S.card / m) := by
      simp [unionGrowthPot, hS, Nat.min_eq_right (le_of_lt hdiv_lt)]
    have hmono (X : Finset (Fin N)) : unionGrowthPot m k (S ∪ X) ≤ unionGrowthPot m k S := by
      unfold unionGrowthPot
      by_cases hSX : (S ∪ X).card < k ^ 2
      · simp only [hSX, hS, ↓reduceIte]
        have hle : S.card ≤ (S ∪ X).card := Finset.card_le_card Finset.subset_union_left
        have hdle : S.card / m ≤ (S ∪ X).card / m := Nat.div_le_div_right hle
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (min_le_min_left _ hdle) _)
      · simp [hSX]
    have hgood (X : Finset (Fin N)) (hX : X ∈ Good) :
        4 * unionGrowthPot m k (S ∪ X) ≤ unionGrowthPot m k S := by
      have hXmem : X ∈ U := (Finset.mem_filter.mp hX).1
      have hXint : (X ∩ S).card < 3 * m := Nat.lt_of_not_ge (Finset.mem_filter.mp hX).2
      have hXcard : X.card = 4 * m := (Finset.mem_powersetCard.mp (hUsub hXmem)).2
      have hSXcard : S.card + m ≤ (S ∪ X).card := by
        have hu := Finset.card_union_add_card_inter S X
        rw [Finset.inter_comm] at hu
        omega
      unfold unionGrowthPot
      by_cases hSX : (S ∪ X).card < k ^ 2
      · simp only [hSX, hS, ↓reduceIte]
        have hdivSX_lt : (S ∪ X).card / m < 4 * k := by
          have hk2 : k ^ 2 = 4 * k * m := by dsimp [k]; ring
          exact (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr (by omega)
        have hdiv_step : S.card / m + 1 ≤ (S ∪ X).card / m := by
          have h1 : (S.card + m) / m = S.card / m + 1 := Nat.add_div_right S.card (by omega)
          rw [← h1]
          exact Nat.div_le_div_right hSXcard
        rw [Nat.min_eq_right (le_of_lt hdivSX_lt), Nat.min_eq_right (le_of_lt hdiv_lt),
          ← Nat.pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      · simp [hSX]
    have hsplit : ∑ X ∈ U, 4 * unionGrowthPot m k (S ∪ X) =
        ∑ X ∈ Bad, 4 * unionGrowthPot m k (S ∪ X) +
          ∑ X ∈ Good, 4 * unionGrowthPot m k (S ∪ X) :=
      (Finset.sum_filter_add_sum_filter_not U (fun X => 3 * m ≤ (X ∩ S).card) _).symm
    have hcard_split : Bad.card + Good.card = U.card :=
      card_filter_add_not U (fun X => 3 * m ≤ (X ∩ S).card)
    have hsum4 : 4 * ∑ X ∈ U, unionGrowthPot m k (S ∪ X) ≤
        (U.card + 3 * Bad.card) * unionGrowthPot m k S := by
      rw [Finset.mul_sum, hsplit]
      have hb : ∑ X ∈ Bad, 4 * unionGrowthPot m k (S ∪ X) ≤
          Bad.card * (4 * unionGrowthPot m k S) := by
        calc
          ∑ X ∈ Bad, 4 * unionGrowthPot m k (S ∪ X)
              ≤ ∑ _X ∈ Bad, 4 * unionGrowthPot m k S :=
                Finset.sum_le_sum fun X _ => Nat.mul_le_mul_left 4 (hmono X)
          _ = Bad.card * (4 * unionGrowthPot m k S) := by simp
      have hg : ∑ X ∈ Good, 4 * unionGrowthPot m k (S ∪ X) ≤
          Good.card * unionGrowthPot m k S := by
        calc
          ∑ X ∈ Good, 4 * unionGrowthPot m k (S ∪ X)
              ≤ ∑ _X ∈ Good, unionGrowthPot m k S :=
                Finset.sum_le_sum fun X hX => hgood X hX
          _ = Good.card * unionGrowthPot m k S := by simp
      calc
        ∑ X ∈ Bad, 4 * unionGrowthPot m k (S ∪ X) + ∑ X ∈ Good, 4 * unionGrowthPot m k (S ∪ X)
            ≤ Bad.card * (4 * unionGrowthPot m k S) + Good.card * unionGrowthPot m k S :=
              Nat.add_le_add hb hg
        _ = (Bad.card + Good.card + 3 * Bad.card) * unionGrowthPot m k S := by ring
        _ = (U.card + 3 * Bad.card) * unionGrowthPot m k S := by rw [hcard_split]
    calc
      8 * ∑ X ∈ U, unionGrowthPot m k (S ∪ X)
          = 2 * (4 * ∑ X ∈ U, unionGrowthPot m k (S ∪ X)) := by ring
      _ ≤ 2 * ((U.card + 3 * Bad.card) * unionGrowthPot m k S) := Nat.mul_le_mul_left 2 hsum4
      _ = (2 * U.card + 3 * (2 * Bad.card)) * unionGrowthPot m k S := by ring
      _ ≤ (2 * U.card + 3 * U.card) * unionGrowthPot m k S :=
            Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hBad_le) _)
      _ = 5 * U.card * unionGrowthPot m k S := by ring
  · have hzero : ∀ X ∈ U, unionGrowthPot m k (S ∪ X) = 0 := fun X _ => by
      have hle : S.card ≤ (S ∪ X).card := Finset.card_le_card Finset.subset_union_left
      have hnot : ¬ (S ∪ X).card < k ^ 2 := by omega
      simp [unionGrowthPot, hnot]
    have hpot0 : unionGrowthPot m k S = 0 := by simp [unionGrowthPot, hS]
    change 8 * ∑ X ∈ U, unionGrowthPot m k (S ∪ X) ≤ 5 * U.card * unionGrowthPot m k S
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, hpot0]
    simp

private theorem stalled_tuples_card_le {m : Nat} (hm : 4 ≤ m)
    {U : Finset (Finset (Fin (4 * (4 * m) ^ 2)))}
    (hUsub : U ⊆ kSubsets (4 * (4 * m) ^ 2) (4 * m))
    (hUlarge : 2 * 3 ^ m * (4 * (4 * m) ^ 2).choose (4 * m) ≤ 4 ^ m * U.card) :
    4 ^ (4 * m) * iterUnionSum U (16 * (4 * m)) ∅
      (fun T => if T.card < (4 * m) ^ 2 then 1 else 0) ≤ U.card ^ (16 * (4 * m)) := by
  let k := 4 * m
  have hiter : ∀ (t : Nat) (S : Finset (Fin (4 * k ^ 2))),
      8 ^ t * iterUnionSum U t S (unionGrowthPot m k) ≤
        5 ^ t * U.card ^ t * unionGrowthPot m k S := by
    intro t
    induction t with
    | zero => intro S; simp [iterUnionSum]
    | succ t ih =>
        intro S
        simp only [iterUnionSum]
        calc
          8 ^ (t + 1) * ∑ X ∈ U, iterUnionSum U t (S ∪ X) (unionGrowthPot m k)
              = 8 * ∑ X ∈ U, 8 ^ t * iterUnionSum U t (S ∪ X) (unionGrowthPot m k) := by
                  rw [← Finset.mul_sum]; ring
          _ ≤ 8 * ∑ X ∈ U, 5 ^ t * U.card ^ t * unionGrowthPot m k (S ∪ X) :=
                Nat.mul_le_mul_left 8 (Finset.sum_le_sum fun X _ => ih (S ∪ X))
          _ = 5 ^ t * U.card ^ t * (8 * ∑ X ∈ U, unionGrowthPot m k (S ∪ X)) := by
                rw [← Finset.mul_sum]; ring
          _ ≤ 5 ^ t * U.card ^ t * (5 * U.card * unionGrowthPot m k S) :=
                Nat.mul_le_mul_left _ (unionGrowthPot_step hm hUsub hUlarge S)
          _ = 5 ^ (t + 1) * U.card ^ (t + 1) * unionGrowthPot m k S := by ring
  have h1 : iterUnionSum U (16 * k) ∅ (fun T => if T.card < k ^ 2 then 1 else 0) ≤
      iterUnionSum U (16 * k) ∅ (unionGrowthPot m k) :=
    iterUnionSum_mono U (16 * k) ∅ fun T => by
      unfold unionGrowthPot
      by_cases hT : T.card < k ^ 2
      · simp only [hT, ↓reduceIte]; exact Nat.one_le_pow _ 4 (by decide)
      · simp [hT]
  have hpot0 : unionGrowthPot m k (∅ : Finset (Fin (4 * k ^ 2))) = 4 ^ (4 * k) := by
    have hpos : 0 < k ^ 2 := by dsimp [k]; nlinarith
    simp [unionGrowthPot, hpos]
  have hconst : 4 ^ 5 * 5 ^ 16 ≤ 8 ^ 16 := by decide
  have hconstk : 4 ^ k * 5 ^ (16 * k) * 4 ^ (4 * k) ≤ 8 ^ (16 * k) := by
    have hpow := Nat.pow_le_pow_left hconst k
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
    calc
      4 ^ k * 5 ^ (16 * k) * 4 ^ (4 * k)
          = 4 ^ (k + 4 * k) * 5 ^ (16 * k) := by rw [Nat.pow_add]; ring
      _ = 4 ^ (5 * k) * 5 ^ (16 * k) := by rw [show k + 4 * k = 5 * k by omega]
      _ ≤ 8 ^ (16 * k) := hpow
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (by decide : 0 < 8) : 0 < 8 ^ (16 * k))
  calc
    4 ^ k * iterUnionSum U (16 * k) ∅ (fun T => if T.card < k ^ 2 then 1 else 0) * 8 ^ (16 * k)
        = 4 ^ k * (8 ^ (16 * k) * iterUnionSum U (16 * k) ∅
            (fun T => if T.card < k ^ 2 then 1 else 0)) := by ring
    _ ≤ 4 ^ k * (8 ^ (16 * k) * iterUnionSum U (16 * k) ∅ (unionGrowthPot m k)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
    _ ≤ 4 ^ k * (5 ^ (16 * k) * U.card ^ (16 * k) * 4 ^ (4 * k)) := by
          have := hiter (16 * k) ∅; rw [hpot0] at this; exact Nat.mul_le_mul_left _ this
    _ = (4 ^ k * 5 ^ (16 * k) * 4 ^ (4 * k)) * U.card ^ (16 * k) := by ring
    _ ≤ 8 ^ (16 * k) * U.card ^ (16 * k) := Nat.mul_le_mul_right _ hconstk
    _ = U.card ^ (16 * k) * 8 ^ (16 * k) := by ring

private theorem choose_three_quarter_le (k : Nat) (hk : 1 ≤ k) :
    4 ^ k * (3 * k ^ 2).choose k ≤ 3 ^ k * (4 * k ^ 2).choose k := by
  have hdesc : ∀ j : Nat, j ≤ k →
      4 ^ j * (3 * k ^ 2).descFactorial j ≤ 3 ^ j * (4 * k ^ 2).descFactorial j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hj
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
        have hstep : 4 * (3 * k ^ 2 - j) ≤ 3 * (4 * k ^ 2 - j) := by
          have hj3 : j ≤ 3 * k ^ 2 := by nlinarith
          have hj4 : j ≤ 4 * k ^ 2 := by omega
          omega
        calc
          4 ^ (j + 1) * ((3 * k ^ 2 - j) * (3 * k ^ 2).descFactorial j)
              = (4 * (3 * k ^ 2 - j)) * (4 ^ j * (3 * k ^ 2).descFactorial j) := by ring
          _ ≤ (3 * (4 * k ^ 2 - j)) * (3 ^ j * (4 * k ^ 2).descFactorial j) :=
                Nat.mul_le_mul hstep (ih (by omega))
          _ = 3 ^ (j + 1) * ((4 * k ^ 2 - j) * (4 * k ^ 2).descFactorial j) := by ring
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos k)
  calc
    k.factorial * (4 ^ k * (3 * k ^ 2).choose k)
        = 4 ^ k * (k.factorial * (3 * k ^ 2).choose k) := by ring
    _ = 4 ^ k * (3 * k ^ 2).descFactorial k := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ 3 ^ k * (4 * k ^ 2).descFactorial k := hdesc k (Nat.le_refl k)
    _ = 3 ^ k * (k.factorial * (4 * k ^ 2).choose k) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ = k.factorial * (3 ^ k * (4 * k ^ 2).choose k) := by ring

/-- Pure-`Nat` Bernoulli lower bound `(a - r) * a ^ (r - 1) ≤ (a - 1) ^ r` for `1 ≤ r ≤ a`. -/
theorem bernoulli_sub_nat {a : Nat} :
    ∀ (r : Nat), 1 ≤ r → r ≤ a → (a - r) * a ^ (r - 1) ≤ (a - 1) ^ r
  | 0, hr, _ => by omega
  | 1, _, _ => by simp
  | r + 2, _, hra => by
      have ih := bernoulli_sub_nat (a := a) (r + 1) (by omega) (by omega)
      have hstep : (a - (r + 2)) * a ≤ (a - 1) * (a - (r + 1)) := by
        zify [show 1 ≤ a by omega, show r + 1 ≤ a by omega, show r + 2 ≤ a by omega]
        nlinarith
      calc
        (a - (r + 2)) * a ^ (r + 1)
            = ((a - (r + 2)) * a) * a ^ r := by ring
        _ ≤ ((a - 1) * (a - (r + 1))) * a ^ r := Nat.mul_le_mul_right _ hstep
        _ = (a - 1) * ((a - (r + 1)) * a ^ r) := by ring
        _ ≤ (a - 1) * (a - 1) ^ (r + 1) := Nat.mul_le_mul_left _ ih
        _ = (a - 1) ^ (r + 2) := by ring

/-- Pure-`Nat` Bernoulli lower bound `a ^ r + r * a ^ (r - 1) ≤ (a + 1) ^ r` for `1 ≤ r`. -/
theorem bernoulli_add_nat (a : Nat) :
    ∀ r : Nat, 1 ≤ r → a ^ r + r * a ^ (r - 1) ≤ (a + 1) ^ r
  | 0, hr => by omega
  | 1, _ => by simp
  | r + 2, _ => by
      have ih := bernoulli_add_nat a (r + 1) (by omega)
      calc
        a ^ (r + 2) + (r + 2) * a ^ (r + 1)
            ≤ a ^ (r + 2) + (r + 2) * a ^ (r + 1) + (r + 1) * a ^ r := Nat.le_add_right _ _
        _ = (a + 1) * (a ^ (r + 1) + (r + 1) * a ^ r) := by ring
        _ ≤ (a + 1) * (a + 1) ^ (r + 1) := Nat.mul_le_mul_left _ ih
        _ = (a + 1) ^ (r + 2) := by ring

/-- **Pure-`Nat` Constant-Error Exponential Corruption Lemma for `DISJ` (`disj_corruption_lemma`):**
For `m ≥ 4`, `k = 4 * m`, `N = 4 * k ^ 2`, `M = N.choose k`, and any subsets `U, V ⊆ kSubsets N k`,
`1000 * 16 ^ k * |{(X, Y) ∈ U ×ˢ V | Disjoint X Y}| ≤ 999 * 16 ^ k * U.card * V.card + 4000 * 15 ^ k * M ^ 2`. -/
theorem disj_corruption_lemma {m : Nat} (hm : 4 ≤ m)
    {U V : Finset (Finset (Fin (4 * (4 * m) ^ 2)))}
    (hU : U ⊆ kSubsets (4 * (4 * m) ^ 2) (4 * m))
    (hV : V ⊆ kSubsets (4 * (4 * m) ^ 2) (4 * m)) :
    let k := 4 * m
    let M := (4 * k ^ 2).choose k
    1000 * 16 ^ k * ((U ×ˢ V).filter fun p => Disjoint p.1 p.2).card ≤
      999 * 16 ^ k * U.card * V.card + 4000 * 15 ^ k * M ^ 2 := by
  intro k M
  let N := 4 * k ^ 2
  have hkpos : 1 ≤ k := by dsimp [k]; omega
  have hMpos : 0 < M := Nat.choose_pos (by dsimp [k]; nlinarith)
  have hUleM : U.card ≤ M := by simpa [M] using Finset.card_le_card hU
  have hVleM : V.card ≤ M := by simpa [M] using Finset.card_le_card hV
  have hdisj_le : ((U ×ˢ V).filter fun p => Disjoint p.1 p.2).card ≤ U.card * V.card := by
    simpa [Finset.card_product] using Finset.card_filter_le (U ×ˢ V) (fun p => Disjoint p.1 p.2)
  by_cases hUsmall : 4 ^ m * U.card < 2 * 3 ^ m * M
  · -- Case A: `U` is already exponentially small (`|U| ≤ 2 * (15/16)^k * M`).
    have hconst : 3 * 16 ^ 4 ≤ 4 * 15 ^ 4 := by decide
    have hconstm : 3 ^ m * 16 ^ k ≤ 4 ^ m * 15 ^ k := by
      have hpow := Nat.pow_le_pow_left hconst m
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
      simpa [k, Nat.mul_comm] using hpow
    have hUbound : 16 ^ k * U.card ≤ 2 * 15 ^ k * M := by
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (by decide : 0 < 4) : 0 < 4 ^ m)
      calc
        4 ^ m * (16 ^ k * U.card) = 16 ^ k * (4 ^ m * U.card) := by ring
        _ ≤ 16 ^ k * (2 * 3 ^ m * M) := Nat.mul_le_mul_left _ (le_of_lt hUsmall)
        _ = 2 * (3 ^ m * 16 ^ k) * M := by ring
        _ ≤ 2 * (4 ^ m * 15 ^ k) * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2 hconstm)
        _ = 4 ^ m * (2 * 15 ^ k * M) := by ring
    calc
      1000 * 16 ^ k * ((U ×ˢ V).filter fun p => Disjoint p.1 p.2).card
          ≤ 1000 * 16 ^ k * (U.card * V.card) := Nat.mul_le_mul_left _ hdisj_le
      _ = 1000 * (16 ^ k * U.card) * V.card := by ring
      _ ≤ 1000 * (2 * 15 ^ k * M) * M :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 1000 hUbound) hVleM
      _ = 2000 * 15 ^ k * M ^ 2 := by ring
      _ ≤ 4000 * 15 ^ k * M ^ 2 := by
            have : 2000 ≤ 4000 := by decide
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
      _ ≤ 999 * 16 ^ k * U.card * V.card + 4000 * 15 ^ k * M ^ 2 := Nat.le_add_left _ _
  · -- Case B: `U` is large (`2 * 3^m * M ≤ 4^m * U.card`).
    have hUlarge : 2 * 3 ^ m * M ≤ 4 ^ m * U.card := Nat.not_lt.mp hUsmall
    have hUpos : 0 < U.card := by
      have hpos : 0 < 2 * 3 ^ m * M :=
        Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) hMpos
      have : 0 < 4 ^ m * U.card := lt_of_lt_of_le hpos hUlarge
      exact Nat.pos_of_mul_pos_left this
    by_cases hcorrupt : 1000 * ((U ×ˢ V).filter fun p => Disjoint p.1 p.2).card ≤ 999 * U.card * V.card
    · calc
        1000 * 16 ^ k * ((U ×ˢ V).filter fun p => Disjoint p.1 p.2).card
            = 16 ^ k * (1000 * ((U ×ˢ V).filter fun p => Disjoint p.1 p.2).card) := by ring
        _ ≤ 16 ^ k * (999 * U.card * V.card) := Nat.mul_le_mul_left _ hcorrupt
        _ = 999 * 16 ^ k * U.card * V.card := by ring
        _ ≤ 999 * 16 ^ k * U.card * V.card + 4000 * 15 ^ k * M ^ 2 := Nat.le_add_right _ _
    · -- Subcase B2: almost all pairs in `U ×ˢ V` are disjoint; bound `V.card` exponentially.
      have hnotdisj : 1000 * ((U ×ˢ V).filter fun p => ¬ Disjoint p.1 p.2).card < U.card * V.card := by
        have hsum := card_filter_add_not (U ×ˢ V) (fun p => Disjoint p.1 p.2)
        rw [Finset.card_product] at hsum
        have hlt : 999 * (U.card * V.card) < 1000 * ((U ×ˢ V).filter fun p => Disjoint p.1 p.2).card := by
          have := Nat.lt_of_not_ge hcorrupt; linarith
        omega
      let V' := V.filter fun Y => 500 * (U.filter fun X => ¬ Disjoint X Y).card ≤ U.card
      let Vbad := V.filter fun Y => ¬ (500 * (U.filter fun X => ¬ Disjoint X Y).card ≤ U.card)
      have hnotdisj_sum : ((U ×ˢ V).filter fun p => ¬ Disjoint p.1 p.2).card =
          ∑ Y ∈ V, (U.filter fun X => ¬ Disjoint X Y).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
      have hVbad_le : 2 * Vbad.card ≤ V.card := by
        have h1 : U.card * Vbad.card ≤ 500 * ((U ×ˢ V).filter fun p => ¬ Disjoint p.1 p.2).card := by
          rw [hnotdisj_sum, Finset.mul_sum]
          calc
            U.card * Vbad.card
                = ∑ _Y ∈ Vbad, U.card := by simp [Nat.mul_comm]
            _ ≤ ∑ Y ∈ Vbad, 500 * (U.filter fun X => ¬ Disjoint X Y).card :=
                  Finset.sum_le_sum fun Y hY => le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hY).2)
            _ ≤ ∑ Y ∈ V, 500 * (U.filter fun X => ¬ Disjoint X Y).card :=
                  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        refine Nat.le_of_mul_le_mul_left ?_ hUpos
        calc
          U.card * (2 * Vbad.card) = 2 * (U.card * Vbad.card) := by ring
          _ ≤ 2 * (500 * ((U ×ˢ V).filter fun p => ¬ Disjoint p.1 p.2).card) :=
                Nat.mul_le_mul_left 2 h1
          _ = 1000 * ((U ×ˢ V).filter fun p => ¬ Disjoint p.1 p.2).card := by ring
          _ ≤ U.card * V.card := le_of_lt hnotdisj
      have hV_le_2V' : V.card ≤ 2 * V'.card := by
        have hsplit : V'.card + Vbad.card = V.card :=
          card_filter_add_not V (fun Y => 500 * (U.filter fun X => ¬ Disjoint X Y).card ≤ U.card)
        omega
      -- Every `Y ∈ V'` satisfies `499 * U.card ≤ 500 * (U.filter (Disjoint · Y)).card`.
      have hYgood : ∀ Y ∈ V', 499 * U.card ≤ 500 * (U.filter fun X => Disjoint X Y).card := fun Y hY => by
        have hbadY : 500 * (U.filter fun X => ¬ Disjoint X Y).card ≤ U.card :=
          (Finset.mem_filter.mp hY).2
        have hsp := card_filter_add_not U (fun X => Disjoint X Y)
        omega
      -- Apply `iterUnionSum` at `t = 16 * k`.
      let t := 16 * k
      have hlower : 499 ^ t * U.card ^ t * V'.card ≤
          500 ^ t * iterUnionSum U t ∅ (fun T => (V'.filter fun Y => Disjoint T Y).card) := by
        have hsum_eq : iterUnionSum U t ∅ (fun T => (V'.filter fun Y => Disjoint T Y).card) =
            ∑ Y ∈ V', (U.filter fun X => Disjoint X Y).card ^ t := by
          have hfn : (fun T => (V'.filter fun Y => Disjoint T Y).card) =
              fun T => ∑ Y ∈ V', if Disjoint T Y then 1 else 0 := by
            funext T; rw [Finset.sum_boole, Nat.cast_id]
          rw [hfn, ← sum_iterUnionSum U V' t ∅]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [iterUnionSum_disjoint U Y t ∅]
          simp [Finset.disjoint_empty_left Y]
        rw [hsum_eq, Finset.mul_sum]
        calc
          499 ^ t * U.card ^ t * V'.card
              = ∑ _Y ∈ V', (499 * U.card) ^ t := by
                  rw [Finset.sum_const, smul_eq_mul, Nat.mul_pow 499 U.card t]; ring
          _ ≤ ∑ Y ∈ V', (500 * (U.filter fun X => Disjoint X Y).card) ^ t :=
                Finset.sum_le_sum fun Y hY => Nat.pow_le_pow_left (hYgood Y hY) t
          _ = ∑ Y ∈ V', 500 ^ t * (U.filter fun X => Disjoint X Y).card ^ t :=
                Finset.sum_congr rfl fun _ _ => Nat.mul_pow _ _ _
      -- Upper bound `4^k * iterUnionSum U t ∅ (fun T => (V'.filter (Disjoint T ·)).card)`.
      have havoid_large (T : Finset (Fin N)) (hT : k ^ 2 ≤ T.card) :
          4 ^ k * (V'.filter fun Y => Disjoint T Y).card ≤ 3 ^ k * M := by
        have hsub : V'.filter (fun Y => Disjoint T Y) ⊆ (Finset.univ \ T).powersetCard k := by
          intro Y hY
          simp only [Finset.mem_filter, Finset.mem_powersetCard] at hY ⊢
          have hYV : Y ∈ V := (Finset.mem_filter.mp hY.1).1
          have hYk := Finset.mem_powersetCard.mp (hV hYV)
          refine ⟨fun a ha => Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun haT =>
            Finset.disjoint_left.mp hY.2 haT ha⟩, hYk.2⟩
        have hcard : (V'.filter fun Y => Disjoint T Y).card ≤ (3 * k ^ 2).choose k := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
            Finset.card_univ, Fintype.card_fin] at h1
          exact le_trans h1 (Nat.choose_le_choose k (by dsimp [N]; omega))
        exact le_trans (Nat.mul_le_mul_left _ hcard) (choose_three_quarter_le k hkpos)
      have hpt_bound (T : Finset (Fin N)) :
          4 ^ k * (V'.filter fun Y => Disjoint T Y).card ≤
            4 ^ k * V'.card * (if T.card < k ^ 2 then 1 else 0) + 3 ^ k * M := by
        by_cases hT : T.card < k ^ 2
        · simp only [hT, ↓reduceIte, mul_one]
          exact le_trans (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)) (Nat.le_add_right _ _)
        · simp only [hT, ↓reduceIte, mul_zero, zero_add]
          exact havoid_large T (Nat.not_lt.mp hT)
      have hstalled := stalled_tuples_card_le hm hU hUlarge
      have hupper : 4 ^ k * iterUnionSum U t ∅ (fun T => (V'.filter fun Y => Disjoint T Y).card) ≤
          U.card ^ t * (V'.card + 3 ^ k * M) := by
        rw [← iterUnionSum_const_mul]
        calc
          iterUnionSum U t ∅ (fun T => 4 ^ k * (V'.filter fun Y => Disjoint T Y).card)
              ≤ iterUnionSum U t ∅ (fun T =>
                  4 ^ k * V'.card * (if T.card < k ^ 2 then 1 else 0) + 3 ^ k * M) :=
                iterUnionSum_mono U t ∅ hpt_bound
          _ = 4 ^ k * V'.card * iterUnionSum U t ∅ (fun T => if T.card < k ^ 2 then 1 else 0) +
                U.card ^ t * (3 ^ k * M) := by
                rw [iterUnionSum_add, iterUnionSum_const_mul, iterUnionSum_const]
          _ = V'.card * (4 ^ k * iterUnionSum U t ∅ (fun T => if T.card < k ^ 2 then 1 else 0)) +
                U.card ^ t * (3 ^ k * M) := by ring
          _ ≤ V'.card * U.card ^ t + U.card ^ t * (3 ^ k * M) :=
                Nat.add_le_add_right (Nat.mul_le_mul_left _ hstalled) _
          _ = U.card ^ t * (V'.card + 3 ^ k * M) := by ring
      -- Bernoulli bound `9 * 500 ^ 16 ≤ 10 * 499 ^ 16`.
      have hbern16 : 9 * 500 ^ 16 ≤ 10 * 499 ^ 16 := by
        have hb := bernoulli_sub_nat (a := 500) 16 (by decide) (by decide)
        calc
          9 * 500 ^ 16 = 4500 * 500 ^ 15 := by rw [Nat.pow_succ']; ring
          _ ≤ 10 * (484 * 500 ^ 15) := by
                have : 4500 ≤ 4840 := by decide
                calc
                  4500 * 500 ^ 15 ≤ 4840 * 500 ^ 15 := Nat.mul_le_mul_right _ this
                  _ = 10 * (484 * 500 ^ 15) := by ring
          _ ≤ 10 * 499 ^ 16 := Nat.mul_le_mul_left 10 hb
      have hbern_k : 9 ^ k * 500 ^ t ≤ 10 ^ k * 499 ^ t := by
        have hpow := Nat.pow_le_pow_left hbern16 k
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
        simpa [t] using hpow
      -- Combine lower & upper bounds, cancel `U.card ^ t * 500 ^ t > 0`.
      have h36 : 36 ^ k * V'.card ≤ 10 ^ k * V'.card + 30 ^ k * M := by
        have hpos_cancel : 0 < U.card ^ t * 500 ^ t :=
          Nat.mul_pos (Nat.pow_pos hUpos) (Nat.pow_pos (by decide : 0 < 500))
        refine Nat.le_of_mul_le_mul_right ?_ hpos_cancel
        calc
          36 ^ k * V'.card * (U.card ^ t * 500 ^ t)
              = 4 ^ k * (9 ^ k * 500 ^ t) * U.card ^ t * V'.card := by
                  rw [show (36 : Nat) = 4 * 9 by decide, Nat.mul_pow]; ring
          _ ≤ 4 ^ k * (10 ^ k * 499 ^ t) * U.card ^ t * V'.card :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbern_k))
          _ = 10 ^ k * 4 ^ k * (499 ^ t * U.card ^ t * V'.card) := by ring
          _ ≤ 10 ^ k * 4 ^ k * (500 ^ t * iterUnionSum U t ∅
                (fun T => (V'.filter fun Y => Disjoint T Y).card)) :=
                Nat.mul_le_mul_left _ hlower
          _ = 10 ^ k * 500 ^ t * (4 ^ k * iterUnionSum U t ∅
                (fun T => (V'.filter fun Y => Disjoint T Y).card)) := by ring
          _ ≤ 10 ^ k * 500 ^ t * (U.card ^ t * (V'.card + 3 ^ k * M)) :=
                Nat.mul_le_mul_left _ hupper
          _ = (10 ^ k * V'.card + (10 * 3) ^ k * M) * (U.card ^ t * 500 ^ t) := by
                rw [Nat.mul_pow 10 3 k]; ring
      have h20 : 2 * 10 ^ k ≤ 36 ^ k := by
        have hk1 : k = (k - 1) + 1 := by omega
        have h1 : 2 * 10 ≤ 36 := by decide
        have h2 : 10 ^ (k - 1) ≤ 36 ^ (k - 1) := Nat.pow_le_pow_left (by decide) _
        calc
          2 * 10 ^ k = 2 * 10 ^ ((k - 1) + 1) := by rw [← hk1]
          _ = (2 * 10) * 10 ^ (k - 1) := by ring
          _ ≤ 36 * 36 ^ (k - 1) := Nat.mul_le_mul h1 h2
          _ = 36 ^ ((k - 1) + 1) := by ring
          _ = 36 ^ k := by rw [← hk1]
      have h6 : 6 ^ k * V'.card ≤ 2 * 5 ^ k * M := by
        have h36' : 36 ^ k * V'.card ≤ 2 * 30 ^ k * M := by
          have h2 := Nat.mul_le_mul_left 2 h36
          have hsub : 2 * 10 ^ k * V'.card ≤ 36 ^ k * V'.card := Nat.mul_le_mul_right _ h20
          linarith
        refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (by decide : 0 < 6) : 0 < 6 ^ k)
        calc
          6 ^ k * (6 ^ k * V'.card) = (6 * 6) ^ k * V'.card := by rw [Nat.mul_pow 6 6 k]; ring
          _ ≤ 2 * (6 * 5) ^ k * M := h36'
          _ = 6 ^ k * (2 * 5 ^ k * M) := by rw [Nat.mul_pow 6 5 k]; ring
      have h16V : 16 ^ k * V.card ≤ 4 * 15 ^ k * M := by
        have h6V : 6 ^ k * V.card ≤ 4 * 5 ^ k * M := by
          calc
            6 ^ k * V.card ≤ 6 ^ k * (2 * V'.card) := Nat.mul_le_mul_left _ hV_le_2V'
            _ = 2 * (6 ^ k * V'.card) := by ring
            _ ≤ 2 * (2 * 5 ^ k * M) := Nat.mul_le_mul_left 2 h6
            _ = 4 * 5 ^ k * M := by ring
        have hratio : (16 * 5) ^ k ≤ (15 * 6) ^ k := Nat.pow_le_pow_left (by decide) k
        refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (by decide : 0 < 6) : 0 < 6 ^ k)
        calc
          6 ^ k * (16 ^ k * V.card) = 16 ^ k * (6 ^ k * V.card) := by ring
          _ ≤ 16 ^ k * (4 * 5 ^ k * M) := Nat.mul_le_mul_left _ h6V
          _ = 4 * (16 * 5) ^ k * M := by rw [Nat.mul_pow 16 5 k]; ring
          _ ≤ 4 * (15 * 6) ^ k * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 4 hratio)
          _ = 6 ^ k * (4 * 15 ^ k * M) := by rw [Nat.mul_pow 15 6 k]; ring
      calc
        1000 * 16 ^ k * ((U ×ˢ V).filter fun p => Disjoint p.1 p.2).card
            ≤ 1000 * 16 ^ k * (U.card * V.card) := Nat.mul_le_mul_left _ hdisj_le
        _ = 1000 * U.card * (16 ^ k * V.card) := by ring
        _ ≤ 1000 * M * (4 * 15 ^ k * M) := Nat.mul_le_mul (Nat.mul_le_mul_left 1000 hUleM) h16V
        _ = 4000 * 15 ^ k * M ^ 2 := by ring
        _ ≤ 999 * 16 ^ k * U.card * V.card + 4000 * 15 ^ k * M ^ 2 := Nat.le_add_left _ _

/-! ## Section 6: Reusable Clocked Machine Subroutines & Boolean Query Helpers -/

/-- Convert a Boolean bit to `0` (`false`) or `1` (`true`). -/
def boolToNat (b : Bool) : Nat :=
  if b then 1 else 0

/-- `boolToNat` converts a `List Bool` into a query buffer whose `qbufToPoint` equals
`boolVec (algPrime w.length) (wordToVec w)`. -/
theorem qbufToPoint_map_boolToNat (w : List Bool) :
    let qbuf := w.map boolToNat
    ∀ (i : Fin qbuf.length),
      qbufToPoint qbuf i =
        boolVec (algPrime qbuf.length) (wordToVec w) ⟨i.1, by simpa [qbuf] using i.2⟩ := by
  intro qbuf i
  have hi : i.1 < w.length := by simpa [qbuf] using i.2
  simp only [qbufToPoint, boolVec, wordToVec, boolToZMod, qbuf, List.getElem_map, boolToNat]
  by_cases hb : w[i.1]'hi = true <;> simp [hb]

/-- Querying any algebraic oracle agreeing with a Boolean oracle `A` on `w.map boolToNat`
returns `boolToNat (A w.length (wordToVec w))`. -/
theorem algOracle_query_boolWord (A : BooleanOracle) (Õ : AlgOracle)
    (hÕ : ∀ m b, Õ m (boolVec (algPrime m) b) = boolToZMod (algPrime m) (A m b))
    (w : List Bool) :
    (Õ (w.map boolToNat).length (qbufToPoint (w.map boolToNat))).val =
      boolToNat (A w.length (wordToVec w)) := by
  have hlen : (w.map boolToNat).length = w.length := List.length_map _
  have hpt : castPoint hlen (qbufToPoint (w.map boolToNat)) =
      boolVec (algPrime w.length) (wordToVec w) := by
    have hgen : ∀ (a b : Nat) (hab : a = b) (f : Fin a → ZMod (algPrime a))
        (u : Fin b → Bool),
        (∀ i : Fin a, f i = boolVec (algPrime a) u ⟨i.1, hab ▸ i.2⟩) →
        castPoint hab f = boolVec (algPrime b) u := by
      intro a b hab f u hfu
      cases hab
      funext i
      exact hfu i
    exact hgen (w.map boolToNat).length w.length hlen (qbufToPoint (w.map boolToNat))
      (wordToVec w) (qbufToPoint_map_boolToNat w)
  rw [algOracle_castPoint Õ hlen, hpt, hÕ]
  have h2 : 2 ≤ algPrime w.length := algPrime_two_le w.length
  cases A w.length (wordToVec w) with
  | false => simp [boolToZMod, boolToNat]
  | true =>
      simp only [boolToZMod, ↓reduceIte, boolToNat]
      exact ZMod.val_one'' (by omega : algPrime w.length ≠ 1)

/-- Transport a `wordToVec (vecToWord v)` evaluation through a dimension-indexed predicate. -/
theorem wordToVec_vecToWord_apply {α : Type} {n : Nat} (v : Fin n → Bool)
    (F : (m : Nat) → (Fin m → Bool) → α) :
    F (vecToWord v).length (wordToVec (vecToWord v)) = F n v := by
  have haux : ∀ (m : Nat) (w : List Bool) (hm : w.length = m) (u : Fin m → Bool),
      (∀ i : Fin m, w[i.1]'(by omega) = u i) →
      F w.length (wordToVec w) = F m u := by
    intro m w hm u hu
    cases hm
    congr 1
    funext i
    exact hu i
  exact haux n (vecToWord v) (vecToWord_length v) v fun i => vecToWord_getElem_eq v i

/-- Helper alias avoiding `(...)[i]?` parser precedence issues on compound list expressions. -/
@[simp] def listAt? {α : Type} (l : List α) (i : Nat) : Option α :=
  l[i]?

/-- Lookup inside the middle block of a concatenated instruction list `pre ++ blk ++ suf`. -/
theorem getElem?_append_block {α : Type} (pre blk suf : List α) {j : Nat}
    (hj : j < blk.length) :
    listAt? (pre ++ blk ++ suf) (pre.length + j) = listAt? blk j := by
  simp only [listAt?]
  rw [List.getElem?_append_left (by simp; omega)]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- Straight-line instruction sequence computing `r5 := c * (r0 ^ k)` in `k + 1` steps. -/
def emitPolyCode (c k : Nat) : List AlgInstr :=
  [.loadConst 5 c] ++ List.replicate k (.mul 5 5 0)

/-- Exact length of `emitPolyCode c k`. -/
@[simp] theorem emitPolyCode_length (c k : Nat) : (emitPolyCode c k).length = k + 1 := by
  simp [emitPolyCode]

/-- 5-instruction loop block at `base` pushing `unary (regs 5)` onto `qbuf` (using `r1 = 1, r2 = 0`). -/
def emitPushUnaryBlock (base : Nat) : List AlgInstr :=
  [ .jz 5 (base + 4),
    .pushQuery 1,
    .sub 5 5 1,
    .jmp base,
    .pushQuery 2 ]

/-- Exact length of `emitPushUnaryBlock base`. -/
@[simp] theorem emitPushUnaryBlock_length (base : Nat) : (emitPushUnaryBlock base).length = 5 := rfl

/-- 6-instruction loop block at `base` pushing every bit of `input` onto `qbuf`
(using `r1 = 1, r3 = input.length`, clobbering `r4, r6`). -/
def emitPushInputBlock (base : Nat) : List AlgInstr :=
  [ .loadConst 4 0,
    .jeq 4 3 (base + 6),
    .readInput 6 4,
    .pushQuery 6,
    .add 4 4 1,
    .jmp (base + 1) ]

/-- Exact length of `emitPushInputBlock base`. -/
@[simp] theorem emitPushInputBlock_length (base : Nat) : (emitPushInputBlock base).length = 6 := rfl

/-- 6-instruction loop block at `base` pushing every bit of `witness` onto `qbuf`
(using `r1 = 1, r3 = witness.length`, clobbering `r4, r6`). -/
def emitPushWitnessBlock (base : Nat) : List AlgInstr :=
  [ .loadConst 4 0,
    .jeq 4 3 (base + 6),
    .readWitness 6 4,
    .pushQuery 6,
    .add 4 4 1,
    .jmp (base + 1) ]

/-- Exact length of `emitPushWitnessBlock base`. -/
@[simp] theorem emitPushWitnessBlock_length (base : Nat) : (emitPushWitnessBlock base).length = 6 := rfl

/-- Execution lemma for `emitPolyCode`: executes in `k + 1` steps, sets `r5 := c * (r0 ^ k)`,
and preserves all other registers, `qbuf`, `work`, and `halted = none`. -/
theorem run_emitPolyCode (M : AlgOracleMachine) (Õ : AlgOracle) (base c k : Nat)
    (hcode : ∀ j < k + 1, M.code[base + j]? = listAt? (emitPolyCode c k) j)
    (st : AlgMachState) (hnone : st.halted = none) (hpc : st.pc = base) :
    runAlgMachineSteps M Õ (k + 1) st =
      { st with pc := base + k + 1, regs := setReg st.regs 5 (c * st.regs 0 ^ k) } := by
  have hload : stepAlgMachine M Õ st =
      { st with pc := base + 1, regs := setReg st.regs 5 c } := by
    have h0 := hcode 0 (Nat.zero_lt_succ k)
    simp only [Nat.add_zero, listAt?, emitPolyCode, List.singleton_append,
      List.getElem?_cons_zero] at h0
    simp [stepAlgMachine, hnone, hpc, h0]
  have hmul : ∀ (j : Nat), j ≤ k →
      runAlgMachineSteps M Õ j { st with pc := base + 1, regs := setReg st.regs 5 c } =
        { st with pc := base + 1 + j, regs := setReg st.regs 5 (c * st.regs 0 ^ j) } := by
    intro j
    induction j with
    | zero => intro _; simp [runAlgMachineSteps]
    | succ j ih =>
        intro hj
        rw [runAlgMachineSteps_add, ih (by omega)]
        have hjcode := hcode (j + 1) (by omega)
        have hjget : listAt? (emitPolyCode c k) (j + 1) = some (.mul 5 5 0) := by
          simp only [listAt?, emitPolyCode, List.singleton_append, List.getElem?_cons_succ]
          rw [List.getElem?_replicate]
          have hlt : j < k := by omega
          simp [hlt]
        rw [hjget, show base + (j + 1) = base + 1 + j by omega] at hjcode
        have hstep : stepAlgMachine M Õ
            { st with pc := base + 1 + j, regs := setReg st.regs 5 (c * st.regs 0 ^ j) } =
            { st with
              pc := base + 1 + (j + 1),
              regs := setReg (setReg st.regs 5 (c * st.regs 0 ^ j)) 5
                (setReg st.regs 5 (c * st.regs 0 ^ j) 5 * setReg st.regs 5 (c * st.regs 0 ^ j) 0) } := by
          unfold stepAlgMachine; simp only [hnone, hjcode]
          rw [show base + 1 + (j + 1) = base + 1 + j + 1 by omega]
        have hreg : setReg (setReg st.regs 5 (c * st.regs 0 ^ j)) 5
            (setReg st.regs 5 (c * st.regs 0 ^ j) 5 * setReg st.regs 5 (c * st.regs 0 ^ j) 0) =
            setReg st.regs 5 (c * st.regs 0 ^ (j + 1)) := by
          funext r; by_cases hr : r = 5
          · subst hr; simp [setReg, Nat.pow_succ, Nat.mul_assoc]
          · simp [setReg, hr]
        simp only [runAlgMachineSteps, hstep, hreg]
  rw [Nat.add_comm k 1, runAlgMachineSteps_add]
  have h1 : runAlgMachineSteps M Õ 1 st = { st with pc := base + 1, regs := setReg st.regs 5 c } := by
    simp [runAlgMachineSteps, hload]
  rw [h1, hmul k (Nat.le_refl k)]
  simp only [show base + 1 + k = base + k + 1 by omega]

/-- Execution lemma for `emitPushUnaryBlock`: pushes `(PNP.OracleCircuit.unary count).map boolToNat`
onto `qbuf` in `4 * count + 2` steps and lands at `pc = base + 5` with `r5 = 0`. -/
theorem run_emitPushUnaryBlock (M : AlgOracleMachine) (Õ : AlgOracle) (base : Nat)
    (hcode : ∀ j < 5, M.code[base + j]? = listAt? (emitPushUnaryBlock base) j) :
    ∀ (count : Nat) (st : AlgMachState),
      st.halted = none → st.pc = base →
      st.regs 1 = 1 → st.regs 2 = 0 → st.regs 5 = count →
      runAlgMachineSteps M Õ (4 * count + 2) st =
        { st with
          pc := base + 5,
          regs := setReg st.regs 5 0,
          qbuf := st.qbuf ++ (PNP.OracleCircuit.unary count).map boolToNat }
  | 0, st, hnone, hpc, _, hr2, hr5 => by
      have h0 : M.code[base]? = some (.jz 5 (base + 4)) := by
        simpa [emitPushUnaryBlock] using hcode 0 (by decide)
      have h4 : M.code[base + 4]? = some (.pushQuery 2) := by
        simpa [emitPushUnaryBlock] using hcode 4 (by decide)
      have hs1 : stepAlgMachine M Õ st = { st with pc := base + 4 } := by
        simp [stepAlgMachine, hnone, hpc, h0, hr5]
      have hs2 : stepAlgMachine M Õ { st with pc := base + 4 } =
          { st with pc := base + 5, qbuf := st.qbuf ++ [0] } := by
        simp [stepAlgMachine, hnone, h4, hr2]
      have hreg : setReg st.regs 5 0 = st.regs := by
        funext r; by_cases hr : r = 5 <;> simp [setReg, hr, hr5]
      simp [runAlgMachineSteps, hs1, hs2, hreg, PNP.OracleCircuit.unary, boolToNat]
  | count + 1, st, hnone, hpc, hr1, hr2, hr5 => by
      have h0 : M.code[base]? = some (.jz 5 (base + 4)) := by
        simpa [emitPushUnaryBlock] using hcode 0 (by decide)
      have h1 : M.code[base + 1]? = some (.pushQuery 1) := by
        simpa [emitPushUnaryBlock] using hcode 1 (by decide)
      have h2 : M.code[base + 2]? = some (.sub 5 5 1) := by
        simpa [emitPushUnaryBlock] using hcode 2 (by decide)
      have h3 : M.code[base + 3]? = some (.jmp base) := by
        simpa [emitPushUnaryBlock] using hcode 3 (by decide)
      have hs1 : stepAlgMachine M Õ st = { st with pc := base + 1 } := by
        simp [stepAlgMachine, hnone, hpc, h0, hr5]
      have hs2 : stepAlgMachine M Õ { st with pc := base + 1 } =
          { st with pc := base + 2, qbuf := st.qbuf ++ [1] } := by
        simp [stepAlgMachine, hnone, h1, hr1]
      have hs3 : stepAlgMachine M Õ { st with pc := base + 2, qbuf := st.qbuf ++ [1] } =
          { st with pc := base + 3, regs := setReg st.regs 5 count, qbuf := st.qbuf ++ [1] } := by
        simp [stepAlgMachine, hnone, h2, hr5, hr1]
      let st' : AlgMachState :=
        { st with pc := base, regs := setReg st.regs 5 count, qbuf := st.qbuf ++ [1] }
      have hs4 : stepAlgMachine M Õ
          { st with pc := base + 3, regs := setReg st.regs 5 count, qbuf := st.qbuf ++ [1] } = st' := by
        simp [stepAlgMachine, hnone, h3, st']
      rw [show 4 * (count + 1) + 2 = 4 + (4 * count + 2) by omega, runAlgMachineSteps_add]
      have h4steps : runAlgMachineSteps M Õ 4 st = st' := by
        simp [runAlgMachineSteps, hs1, hs2, hs3, hs4]
      rw [h4steps]
      have ih := run_emitPushUnaryBlock M Õ base hcode count st' hnone rfl
        (by simp [st', setReg, hr1]) (by simp [st', setReg, hr2]) (by simp [st', setReg])
      rw [ih]
      have hreg : setReg (setReg st.regs 5 count) 5 0 = setReg st.regs 5 0 := by
        funext r; by_cases hr : r = 5 <;> simp [setReg, hr]
      have hq : st.qbuf ++ [1] ++ (PNP.OracleCircuit.unary count).map boolToNat =
          st.qbuf ++ (PNP.OracleCircuit.unary (count + 1)).map boolToNat := by
        simp [PNP.OracleCircuit.unary, List.replicate_succ, boolToNat, List.append_assoc]
      simp [st', hreg, hq]

private theorem run_emitPushTapeBlock (M : AlgOracleMachine) (Õ : AlgOracle) (base : Nat)
    (tape : AlgMachState → List Bool) (readInstr : AlgInstr)
    (h0 : M.code[base]? = some (.loadConst 4 0))
    (h1 : M.code[base + 1]? = some (.jeq 4 3 (base + 6)))
    (h2 : M.code[base + 2]? = some readInstr)
    (h3 : M.code[base + 3]? = some (.pushQuery 6))
    (h4 : M.code[base + 4]? = some (.add 4 4 1))
    (h5 : M.code[base + 5]? = some (.jmp (base + 1)))
    (hread : ∀ (s : AlgMachState) (hlt : s.regs 4 < (tape s).length),
      s.halted = none → s.pc = base + 2 →
      stepAlgMachine M Õ s =
        { s with pc := base + 3, regs := setReg s.regs 6 (boolToNat ((tape s).get ⟨s.regs 4, hlt⟩)) })
    (htape_pres : ∀ (s : AlgMachState) (pc' : Nat) (regs' : Fin 8 → Nat) (qb' : List Nat),
      tape { s with pc := pc', regs := regs', qbuf := qb' } = tape s)
    (st : AlgMachState) (hnone : st.halted = none) (hpc : st.pc = base)
    (hr1 : st.regs 1 = 1) (hr3 : st.regs 3 = (tape st).length) :
    ∃ regs' : Fin 8 → Nat,
      (∀ r : Fin 8, r ≠ 4 → r ≠ 6 → regs' r = st.regs r) ∧
      runAlgMachineSteps M Õ (5 * (tape st).length + 2) st =
        { st with pc := base + 6, regs := regs', qbuf := st.qbuf ++ (tape st).map boolToNat } := by
  have _ := h2
  have hloop : ∀ (rem : Nat) (s : AlgMachState),
      s.halted = none → s.pc = base + 1 →
      s.regs 1 = 1 → s.regs 3 = (tape s).length →
      s.regs 4 + rem = (tape s).length →
      ∃ regs' : Fin 8 → Nat,
        (∀ r : Fin 8, r ≠ 4 → r ≠ 6 → regs' r = s.regs r) ∧
        runAlgMachineSteps M Õ (5 * rem + 1) s =
          { s with
            pc := base + 6,
            regs := regs',
            qbuf := s.qbuf ++ ((tape s).drop (s.regs 4)).map boolToNat } := by
    intro rem
    induction rem with
    | zero =>
        intro s hsn hspc _ hsr3 hsr4
        have heq : s.regs 4 = s.regs 3 := by omega
        have hdrop : (tape s).drop (s.regs 4) = [] := List.drop_eq_nil_of_le (by omega)
        refine ⟨s.regs, fun _ _ _ => rfl, ?_⟩
        rw [hdrop]; simp [runAlgMachineSteps, stepAlgMachine, hsn, hspc, h1, heq]
    | succ rem ih =>
        intro s hsn hspc hsr1 hsr3 hsr4
        have hlt : s.regs 4 < (tape s).length := by omega
        have hne : s.regs 4 ≠ s.regs 3 := by omega
        let bit := boolToNat ((tape s).get ⟨s.regs 4, hlt⟩)
        have hs1 : stepAlgMachine M Õ s = { s with pc := base + 2 } := by
          simp [stepAlgMachine, hsn, hspc, h1, hne]
        have hs2 : stepAlgMachine M Õ { s with pc := base + 2 } =
            { s with pc := base + 3, regs := setReg s.regs 6 bit } := by
          have ht : tape { s with pc := base + 2 } = tape s := htape_pres s (base + 2) s.regs s.qbuf
          have hlt' : ({ s with pc := base + 2 } : AlgMachState).regs 4 <
              (tape { s with pc := base + 2 }).length := by rw [ht]; exact hlt
          have hr := hread { s with pc := base + 2 } hlt' hsn rfl
          simpa [bit, ht] using hr
        let regs1 := setReg (setReg s.regs 6 bit) 4 (s.regs 4 + 1)
        let s' : AlgMachState := { s with pc := base + 1, regs := regs1, qbuf := s.qbuf ++ [bit] }
        have h5steps : runAlgMachineSteps M Õ 5 s = s' := by
          rw [runAlgMachineSteps, hs1, runAlgMachineSteps, hs2]
          simp [runAlgMachineSteps, stepAlgMachine, hsn, h3, h4, h5, regs1, s', setReg, hsr1]
        have ht' : tape s' = tape s := htape_pres s (base + 1) regs1 (s.qbuf ++ [bit])
        rw [show 5 * (rem + 1) + 1 = 5 + (5 * rem + 1) by omega, runAlgMachineSteps_add, h5steps]
        obtain ⟨regs', hpres, hrun'⟩ := ih s' hsn rfl
          (by simp [s', regs1, setReg, hsr1]) (by simp [s', regs1, setReg, ht', hsr3])
          (by simp [s', regs1, ht']; omega)
        refine ⟨regs', fun r hr4 hr6 => ?_, ?_⟩
        · rw [hpres r hr4 hr6]; simp [s', regs1, setReg, hr4, hr6]
        · rw [hrun']
          let ts := tape s
          have hdrop : ts.drop (s.regs 4) =
              (ts.get ⟨s.regs 4, hlt⟩) :: ts.drop (s.regs 4 + 1) :=
            List.drop_eq_getElem_cons hlt
          have hq : s.qbuf ++ [bit] ++ (ts.drop (s.regs 4 + 1)).map boolToNat =
              s.qbuf ++ (ts.drop (s.regs 4)).map boolToNat := by
            rw [hdrop, List.map_cons, List.append_assoc]; rfl
          dsimp only [s', regs1]; rw [ht', setReg_same, hq]
  have hs0 : stepAlgMachine M Õ st = { st with pc := base + 1, regs := setReg st.regs 4 0 } := by
    simp [stepAlgMachine, hnone, hpc, h0]
  have ht0 : tape { st with pc := base + 1, regs := setReg st.regs 4 0 } = tape st :=
    htape_pres st (base + 1) (setReg st.regs 4 0) st.qbuf
  have h1s : runAlgMachineSteps M Õ 1 st = { st with pc := base + 1, regs := setReg st.regs 4 0 } := by
    rw [runAlgMachineSteps, hs0]; rfl
  rw [show 5 * (tape st).length + 2 = 1 + (5 * (tape st).length + 1) by omega,
    runAlgMachineSteps_add, h1s]
  obtain ⟨regs', hpres, hrun'⟩ := hloop (tape st).length
    { st with pc := base + 1, regs := setReg st.regs 4 0 }
    hnone rfl (by simp [setReg, hr1]) (by simp [setReg, ht0, hr3]) (by simp [setReg, ht0])
  refine ⟨regs', fun r hr4 hr6 => ?_, ?_⟩
  · rw [hpres r hr4 hr6]; simp [setReg, hr4]
  · simpa [setReg, ht0] using hrun'

/-- Execution lemma for `emitPushInputBlock`: pushes `st.input.map boolToNat` onto `qbuf`
in `5 * st.input.length + 2` steps and lands at `pc = base + 6`. -/
theorem run_emitPushInputBlock (M : AlgOracleMachine) (Õ : AlgOracle) (base : Nat)
    (hcode : ∀ j < 6, M.code[base + j]? = listAt? (emitPushInputBlock base) j)
    (st : AlgMachState) (hnone : st.halted = none) (hpc : st.pc = base)
    (hr1 : st.regs 1 = 1) (hr3 : st.regs 3 = st.input.length) :
    ∃ regs' : Fin 8 → Nat,
      (∀ r : Fin 8, r ≠ 4 → r ≠ 6 → regs' r = st.regs r) ∧
      runAlgMachineSteps M Õ (5 * st.input.length + 2) st =
        { st with pc := base + 6, regs := regs', qbuf := st.qbuf ++ st.input.map boolToNat } :=
  run_emitPushTapeBlock M Õ base AlgMachState.input (.readInput 6 4)
    (by simpa [emitPushInputBlock] using hcode 0 (by decide))
    (by simpa [emitPushInputBlock] using hcode 1 (by decide))
    (by simpa [emitPushInputBlock] using hcode 2 (by decide))
    (by simpa [emitPushInputBlock] using hcode 3 (by decide))
    (by simpa [emitPushInputBlock] using hcode 4 (by decide))
    (by simpa [emitPushInputBlock] using hcode 5 (by decide))
    (fun s hlt hsn hspc => by
      have h2 : M.code[base + 2]? = some (.readInput 6 4) := by
        simpa [emitPushInputBlock] using hcode 2 (by decide)
      unfold stepAlgMachine; simp only [hsn, hspc, h2, List.getElem?_eq_getElem hlt, List.get_eq_getElem]
      cases s.input[s.regs 4]'hlt <;> simp [boolToNat])
    (fun _ _ _ _ => rfl) st hnone hpc hr1 hr3

/-- Execution lemma for `emitPushWitnessBlock`: pushes `st.witness.map boolToNat` onto `qbuf`
in `5 * st.witness.length + 2` steps and lands at `pc = base + 6`. -/
theorem run_emitPushWitnessBlock (M : AlgOracleMachine) (Õ : AlgOracle) (base : Nat)
    (hcode : ∀ j < 6, M.code[base + j]? = listAt? (emitPushWitnessBlock base) j)
    (st : AlgMachState) (hnone : st.halted = none) (hpc : st.pc = base)
    (hr1 : st.regs 1 = 1) (hr3 : st.regs 3 = st.witness.length) :
    ∃ regs' : Fin 8 → Nat,
      (∀ r : Fin 8, r ≠ 4 → r ≠ 6 → regs' r = st.regs r) ∧
      runAlgMachineSteps M Õ (5 * st.witness.length + 2) st =
        { st with pc := base + 6, regs := regs', qbuf := st.qbuf ++ st.witness.map boolToNat } :=
  run_emitPushTapeBlock M Õ base AlgMachState.witness (.readWitness 6 4)
    (by simpa [emitPushWitnessBlock] using hcode 0 (by decide))
    (by simpa [emitPushWitnessBlock] using hcode 1 (by decide))
    (by simpa [emitPushWitnessBlock] using hcode 2 (by decide))
    (by simpa [emitPushWitnessBlock] using hcode 3 (by decide))
    (by simpa [emitPushWitnessBlock] using hcode 4 (by decide))
    (by simpa [emitPushWitnessBlock] using hcode 5 (by decide))
    (fun s hlt hsn hspc => by
      have h2 : M.code[base + 2]? = some (.readWitness 6 4) := by
        simpa [emitPushWitnessBlock] using hcode 2 (by decide)
      unfold stepAlgMachine; simp only [hsn, hspc, h2, List.getElem?_eq_getElem hlt, List.get_eq_getElem]
      cases s.witness[s.regs 4]'hlt <;> simp [boolToNat])
    (fun _ _ _ _ => rfl) st hnone hpc hr1 hr3

/-- Chain two consecutive multi-step machine executions. -/
theorem runSteps_chain {M : AlgOracleMachine} {Õ : AlgOracle} {t₁ t₂ : Nat}
    {s₀ s₁ s₂ : AlgMachState}
    (h₁ : runAlgMachineSteps M Õ t₁ s₀ = s₁)
    (h₂ : runAlgMachineSteps M Õ t₂ s₁ = s₂) :
    runAlgMachineSteps M Õ (t₁ + t₂) s₀ = s₂ := by
  rw [runAlgMachineSteps_add, h₁, h₂]

/-- Chain a multi-step machine execution with a halting suffix. -/
theorem runSteps_chain_halted {M : AlgOracleMachine} {Õ : AlgOracle} {t₁ t₂ : Nat}
    {s₀ s₁ : AlgMachState} {b : Bool}
    (h₁ : runAlgMachineSteps M Õ t₁ s₀ = s₁)
    (h₂ : (runAlgMachineSteps M Õ t₂ s₁).halted = some b) :
    (runAlgMachineSteps M Õ (t₁ + t₂) s₀).halted = some b := by
  rw [runAlgMachineSteps_add, h₁, h₂]

/-- Halted monotonicity for `runAlgMachineSteps`: halting within `t ≤ T` steps persists at `T`. -/
theorem runAlgMachineSteps_halted_mono {M : AlgOracleMachine} {Õ : AlgOracle}
    {st : AlgMachState} {t T : Nat} {b : Bool} (hle : t ≤ T)
    (h : (runAlgMachineSteps M Õ t st).halted = some b) :
    (runAlgMachineSteps M Õ T st).halted = some b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [runAlgMachineSteps_add, runAlgMachineSteps_of_halted M Õ d h, h]

/-- Congruence for `castPoint` across equal query-buffer lists. -/
theorem castPoint_qbuf_eq {n : Nat} {l₁ l₂ : List Nat} (hl : l₁ = l₂)
    (h₁ : l₁.length = n) (h₂ : l₂.length = n) :
    castPoint h₁ (qbufToPoint l₁) = castPoint h₂ (qbufToPoint l₂) := by
  subst hl; rfl

/-- Transported round-trip identity `(vecToWord_length v) ▸ wordToVec (vecToWord v) = v`. -/
theorem cast_wordToVec_vecToWord {n : Nat} (v : Fin n → Bool) :
    (vecToWord_length v) ▸ wordToVec (vecToWord v) = v := by
  have haux : ∀ (m : Nat) (w : List Bool) (hm : w.length = m) (u : Fin m → Bool),
      (∀ i : Fin m, w[i.1]'(by omega) = u i) → hm ▸ wordToVec w = u := by
    intro m w hm u hu; cases hm; funext i; exact hu i
  exact haux n (vecToWord v) (vecToWord_length v) v (vecToWord_getElem_eq v)

/-- Elementary strict bound `n < 2 ^ n`. -/
theorem nat_lt_two_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := nat_lt_two_pow n
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      rw [Nat.pow_succ, Nat.mul_two]; omega

/-- Elementary quadratic-vs-exponential bound `m * m ≤ 2 ^ m` for `m ≥ 4`. -/
theorem sq_le_pow_two : ∀ m : Nat, 4 ≤ m → m * m ≤ 2 ^ m
  | 0, hm | 1, hm | 2, hm | 3, hm => by omega
  | 4, _ => by decide
  | m + 5, _ => by
      have ih := sq_le_pow_two (m + 4) (by omega)
      rw [Nat.pow_succ, Nat.mul_two]; nlinarith

/-- Explicit tower dominance bound `B * (2 ^ M + 2) ^ d < 2 ^ (2 ^ M)` for `M = max 4 (max B (2*d+4))`. -/
theorem poly_lt_pow_two_pow_two (B d : Nat) :
    let M := max 4 (max B (2 * d + 4))
    B * (2 ^ M + 2) ^ d < 2 ^ (2 ^ M) := by
  intro M
  have hM4 : 4 ≤ M := le_max_left _ _
  have hMB : B ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMd : 2 * d + 4 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hB_lt : B < 2 ^ M := lt_of_le_of_lt hMB (nat_lt_two_pow M)
  have h2_le : 2 ≤ 2 ^ M := le_trans (by decide : 2 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hM4)
  have hbase : 2 ^ M + 2 ≤ 2 ^ (M + 1) := by rw [Nat.pow_succ, Nat.mul_two]; omega
  have hpow : (2 ^ M + 2) ^ d ≤ 2 ^ ((M + 1) * d) :=
    le_trans (Nat.pow_le_pow_left hbase d) (le_of_eq (Nat.pow_mul 2 (M + 1) d).symm)
  have hexp : M + (M + 1) * d ≤ 2 ^ M := by have := sq_le_pow_two M hM4; nlinarith
  calc
    B * (2 ^ M + 2) ^ d < 2 ^ M * (2 ^ M + 2) ^ d :=
          Nat.mul_lt_mul_of_pos_right hB_lt (Nat.pow_pos (by omega))
    _ ≤ 2 ^ M * 2 ^ ((M + 1) * d) := Nat.mul_le_mul_left _ hpow
    _ = 2 ^ (M + (M + 1) * d) := (Nat.pow_add 2 M _).symm
    _ ≤ 2 ^ (2 ^ M) := Nat.pow_le_pow_right (by decide) hexp

/-- Convert a Boolean vector `Fin n → Bool` to its LSB-first natural number value in `[0, 2 ^ n)`. -/
def vecToNatVal : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, v => (if v 0 then 1 else 0) + 2 * vecToNatVal (Fin.tail v)

/-- Strict upper bound `vecToNatVal v < 2 ^ n`. -/
theorem vecToNatVal_lt : ∀ {n : Nat} (v : Fin n → Bool), vecToNatVal v < 2 ^ n
  | 0, _ => by simp [vecToNatVal]
  | n + 1, v => by
      have ih := vecToNatVal_lt (Fin.tail v)
      simp only [vecToNatVal, Nat.pow_succ']
      cases v 0 <;> simp <;> omega

/-- Convert `Fin n → Bool` to `Fin (2 ^ n)`. -/
def vecToFin {n : Nat} (v : Fin n → Bool) : Fin (2 ^ n) :=
  ⟨vecToNatVal v, vecToNatVal_lt v⟩

/-- Decode a natural number `a` into its LSB-first Boolean vector `Fin n → Bool`. -/
def natToVec : (n : Nat) → Nat → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | n + 1, a => consVec (decide (a % 2 = 1)) (natToVec n (a / 2))

/-- Convert `Fin (2 ^ n)` to `Fin n → Bool`. -/
def finToVec (n : Nat) (a : Fin (2 ^ n)) : Fin n → Bool :=
  natToVec n a.val

/-- Round-trip law `vecToNatVal (natToVec n a) = a` for `a < 2 ^ n`. -/
theorem vecToNatVal_natToVec : ∀ (n a : Nat), a < 2 ^ n → vecToNatVal (natToVec n a) = a
  | 0, a, ha => by simp at ha; simp [vecToNatVal, ha]
  | n + 1, a, ha => by
      have hdiv : a / 2 < 2 ^ n := by rw [Nat.pow_succ'] at ha; omega
      have ih := vecToNatVal_natToVec n (a / 2) hdiv
      change (if decide (a % 2 = 1) then 1 else 0) + 2 * vecToNatVal (natToVec n (a / 2)) = a
      rw [ih]
      by_cases hm : a % 2 = 1 <;> simp [hm] <;> omega

/-- Round-trip law `vecToFin (finToVec n a) = a`. -/
@[simp] theorem vecToFin_finToVec (n : Nat) (a : Fin (2 ^ n)) :
    vecToFin (finToVec n a) = a :=
  Fin.ext (vecToNatVal_natToVec n a.val a.isLt)

end PNP.MachineAlgebrizationCore
