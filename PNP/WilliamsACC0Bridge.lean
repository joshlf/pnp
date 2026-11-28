import PNP.WilliamsPolynomialMethod
import PNP.AC0ParityLowerBound

/-!
# `SYM⁺` / `ACC^0` Modulus-Amplifying Polynomials, Fast Zeta Transform, and the Monomial-Count Frontier

This module formalizes Williams's `SYM⁺` / `ACC^0` polynomial-method bridge (`Classical.choice`-free)
across three layers:

1. **Fast Integer Zeta Transform (`fastZetaNat`) & `SYM⁺` Circuit Model:**
   - Formalizes `SymPlusCircuit n`: a symmetric top gate `symGate : Nat → Bool` applied to a
     nonnegative integer sum of `M` multilinear degree-`d` monomials over `{0, 1}^n` with bounded
     weights `w_j ≤ weightBound`.
   - Implements `fastZetaNat : Nat → List Nat → List Nat` via butterfly recursion and proves
     `fastZetaNat_length` (`= 2 ^ n`), `fastZetaNat_spec`, `fastZetaNat_addCount`
     (`fastZetaNatAddCount n = n * 2 ^ (n - 1)`), and `symPlus_batch_eval_spec`: evaluating a
     `SymPlusCircuit` on all `2 ^ (n - k)` suffix assignments simultaneously by pre-summing the
     `2 ^ k` prefix-substituted degree-`d` monomials into one `2 ^ (n - k)`-entry coefficient
     table (`batchPrefixCoeffTable`) and running a single `fastZetaNat (n - k)` pass.

2. **Toda / Beigel–Tarui Modulus Amplification, `ACC0Circuit m`, & Williams `NEXP` Bridge:**
   - Proves the Toda (1991) / Beigel–Tarui (1994) modulus-amplifying polynomial identities
     (`modAmpInt`, `modAmpUnivar`, `modAmpNat`): `y ≡ 0 (mod m) → P_k(y) ≡ 0 (mod m^k)` and
     `y ≡ 1 (mod m) → P_k(y) ≡ 1 (mod m^k)` in pure `Int`/`Nat` without `Classical.choice`.
   - Formalizes `ACC0Circuit m` (`AND`/`OR`/`NOT`/`MOD_m` gates) and bypasses the exact
     $\mathbb{F}_2$ degree-`n` wall (`andAll_unique_degree_n`, `orAll_unique_degree_n`) by
     proving `andAll_in_symPlus_deg1`, `orAll_in_symPlus_deg1`, and `modM_in_symPlus_deg1` at
     degree `1`, plus explicit deterministic `SYM⁺` compilation for `AND ∘ MOD_2`, `OR ∘ MOD_2`,
     and `SYM ∘ MOD_p ∘ AND_d` via modulus amplification and Fermat's Little Theorem.
   - Proves `symPlus_sat_beats_brute_force` (`< 2^n / poly(n)` time when `M(n) ≤ 2^{n/4}` and
     `2^k · M + (n - k) · 2^{n - k} ≪ 2^n`), discharging `FasterThanBruteForceSAT` and
     instantiating `EasyWitnessWilliamsBridge.williams_nexp_ntime_hierarchy_bridge`
     (`williams_symPlus_implies_nexp_lower_bound`).

3. **Exact Monomial-Count Threshold (`M = 2^n` vs. `2^{n/2}`) for `TC^0` / `P/poly`:**
   - Constructs an explicit linear-size depth-2 threshold circuit `majMajParity n` (`MAJ ∘ MAJ`)
     computing `PARITY`, and proves pure-`Int` Minsky–Papert symmetrization
     (`parity_ptf_requires_degree_n`): any integer-polynomial threshold (`PTF` / `THR ∘ AND_d`)
     computing `majMajParity n` requires degree `≥ n` (up to `∑_{i=0}^n C(n, i) = 2^n` monomials).
   - Proves the bounded-weight `SYM⁺` counting bound and `symPlus_degree_monomial_barrier`,
     isolating the exact threshold `2^k · M(n) ≥ 2^n` (e.g., `M(n) ≥ 2^{n/2}` at `k ≥ n/2`) that
     blocks `williams_symPlus_implies_nexp_lower_bound` from directly yielding `NEXP ⊄ TC^0` or
     `NEXP ⊄ P/poly`.
-/

namespace PNP.WilliamsACC0Bridge

open PNP.OracleCircuit PNP.FiniteSearch PNP.SATCertificate
open PNP.ConstructiveKarpLipton PNP.EasyWitnessWilliamsBridge
open PNP.WilliamsPolynomialMethod PNP.AC0ParityLowerBound

/-- Alias for binary words (`List Bool`) used across `SYM⁺`, `ACC^0`, and threshold circuit definitions. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Shared Choice-Free Arithmetic & List Helpers -/

private theorem two_pow_le_nat {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha; exact Nat.le_refl _
  | succ b ih =>
      if hle : a ≤ b then
        rw [Nat.pow_succ]; exact Nat.le_trans (ih hle) (Nat.le_mul_of_pos_right _ Nat.zero_lt_two)
      else
        have ha : a = b + 1 := by omega
        subst ha; exact Nat.le_refl _

private theorem two_pow_lt_nat {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : 2 ^ (a + 1) ≤ 2 ^ b := two_pow_le_nat h
  have hpos : 0 < 2 ^ a := Nat.one_le_two_pow
  rw [Nat.pow_succ, Nat.mul_two] at h1
  omega

private theorem lt_two_pow_self : ∀ n : Nat, n < 2 ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => by have ih := lt_two_pow_self n; rw [Nat.pow_succ, Nat.mul_two]; omega

private theorem split_two_pow_succ {n m : Nat} (hm : m < 2 ^ (n + 1)) (hge : 2 ^ n ≤ m) :
    m - 2 ^ n < 2 ^ n ∧ m % 2 ^ n = m - 2 ^ n := by
  have hr : m - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two] at hm; omega
  refine ⟨hr, ?_⟩
  conv_lhs => rw [show m = 2 ^ n + (m - 2 ^ n) by omega]
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr]

private theorem getElem?_take_of_lt {α : Type} :
    ∀ (k i : Nat) (xs : List α), i < k → getElem? (xs.take k) i = xs[i]?
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, _, [], _ => rfl
  | _ + 1, 0, _ :: _, _ => rfl
  | k + 1, i + 1, _ :: xs, hi => by
      simpa only [List.take_succ_cons, List.getElem?_cons_succ] using
        getElem?_take_of_lt k i xs (Nat.lt_of_succ_lt_succ hi)

private theorem getElem?_drop_eq {α : Type} :
    ∀ (k i : Nat) (xs : List α), getElem? (xs.drop k) i = xs[k + i]?
  | 0, i, xs => by simp only [List.drop_zero, Nat.zero_add]
  | _ + 1, _, [] => rfl
  | k + 1, i, _ :: xs => by
      simpa only [List.drop_succ_cons, Nat.succ_add, List.getElem?_cons_succ] using
        getElem?_drop_eq k i xs

private theorem foldl_add_init (f : Nat → Nat) :
    ∀ (xs : List Nat) (init : Nat),
      xs.foldl (fun acc s => acc + f s) init =
        init + xs.foldl (fun acc s => acc + f s) 0
  | [], init => (Nat.add_zero init).symm
  | x :: xs, init => by
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init f xs (init + f x), foldl_add_init f xs (f x), Nat.add_assoc]

private theorem foldl_add_append (f : Nat → Nat) (xs ys : List Nat) (init : Nat) :
    (xs ++ ys).foldl (fun acc s => acc + f s) init =
      xs.foldl (fun acc s => acc + f s) init +
        ys.foldl (fun acc s => acc + f s) 0 := by
  rw [List.foldl_append, foldl_add_init]

private theorem foldl_add_zero_of_all_zero (f : Nat → Nat) :
    ∀ (xs : List Nat) (init : Nat), (∀ s ∈ xs, f s = 0) →
      xs.foldl (fun acc s => acc + f s) init = init
  | [], init, _ => rfl
  | x :: xs, init, h => by
      simp only [List.foldl_cons, h x List.mem_cons_self, Nat.add_zero]
      exact foldl_add_zero_of_all_zero f xs init fun y hy => h y (List.mem_cons_of_mem x hy)

private theorem foldl_add_congr (f g : Nat → Nat) :
    ∀ (xs : List Nat) (init : Nat), (∀ s ∈ xs, f s = g s) →
      xs.foldl (fun acc s => acc + f s) init =
        xs.foldl (fun acc s => acc + g s) init
  | [], _, _ => rfl
  | x :: xs, init, h => by
      simp only [List.foldl_cons, h x List.mem_cons_self]
      exact foldl_add_congr f g xs _ fun y hy => h y (List.mem_cons_of_mem x hy)

/-- Left-folded natural-number sum `∑_{a ∈ l} f a`. -/
def natSumList {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldl (fun acc a => acc + f a) 0

private theorem natSumList_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc a => acc + f a) init = init + natSumList l f := by
  induction l generalizing init with
  | nil => simp only [natSumList, List.foldl_nil, Nat.add_zero]
  | cons a l ih =>
      simp only [natSumList, List.foldl_cons, Nat.zero_add] at ih ⊢
      rw [ih (init + f a), ih (f a), Nat.add_assoc]

/-- The sum of `f` over the empty list is `0`. -/
@[simp] theorem natSumList_nil {α : Type} (f : α → Nat) : natSumList [] f = 0 := rfl

/-- Unfolding `natSumList` on a cons cell splits off the head term `f a`. -/
@[simp] theorem natSumList_cons {α : Type} (a : α) (l : List α) (f : α → Nat) :
    natSumList (a :: l) f = f a + natSumList l f := by
  simp only [natSumList, List.foldl_cons, Nat.zero_add]
  exact natSumList_shift l f (f a)

/-- `natSumList` distributes additively over list concatenation `l₁ ++ l₂`. -/
theorem natSumList_append {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    natSumList (l₁ ++ l₂) f = natSumList l₁ f + natSumList l₂ f := by
  induction l₁ with
  | nil => simp only [List.nil_append, natSumList_nil, Nat.zero_add]
  | cons a l₁ ih => simp only [List.cons_append, natSumList_cons, ih, Nat.add_assoc]

/-- Pointwise sum law: `natSumList l (f + g) = natSumList l f + natSumList l g`. -/
theorem natSumList_add {α : Type} (l : List α) (f g : α → Nat) :
    natSumList l (fun a => f a + g a) = natSumList l f + natSumList l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [natSumList_cons, ih]; omega

/-- Monotonicity of `natSumList`: if `f a ≤ g a` for all `a ∈ l`, then `natSumList l f ≤ natSumList l g`. -/
theorem natSumList_le {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ a ∈ l, f a ≤ g a) : natSumList l f ≤ natSumList l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
      simp only [natSumList_cons]
      exact Nat.add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

/-- Summing a constant `c` over list `l` yields `l.length * c`. -/
theorem natSumList_const {α : Type} (l : List α) (c : Nat) :
    natSumList l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp only [natSumList_nil, List.length_nil, Nat.zero_mul]
  | cons a l ih => simp only [natSumList_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Left-distributivity of multiplication over `natSumList`. -/
theorem natSumList_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    c * natSumList l f = natSumList l (fun a => c * f a) := by
  induction l with
  | nil => simp only [natSumList_nil, Nat.mul_zero]
  | cons a l ih => simp only [natSumList_cons, Nat.mul_add, ih]

/-- Fusion law: summing `f` over `l.map g` equals summing `f ∘ g` over `l`. -/
theorem natSumList_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    natSumList (l.map g) f = natSumList l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, natSumList_cons, ih]

/-- A `Nat` sum over `l` vanishes iff every summand `f a` (`a ∈ l`) is `0`. -/
theorem natSumList_eq_zero_iff {α : Type} (l : List α) (f : α → Nat) :
    natSumList l f = 0 ↔ ∀ a ∈ l, f a = 0 := by
  induction l with
  | nil => exact ⟨(fun _ _ h => by cases h), fun _ => rfl⟩
  | cons a l ih =>
      simp only [natSumList_cons, Nat.add_eq_zero_iff, List.mem_cons]
      rw [ih]
      exact ⟨fun ⟨h1, h2⟩ x hx => hx.elim (fun he => he ▸ h1) (h2 x),
        fun h => ⟨h a (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩⟩

/-! ## Section 2 (Node `E9a`): Fast Integer Zeta Transform (`fastZetaNat`) & `SymPlusCircuit` -/

/-- Direct dense evaluation of an integer multilinear polynomial `coeffs` on `n` variables at `mask`. -/
def evalNatPoly (n : Nat) (coeffs : List Nat) (mask : Nat) : Nat :=
  (List.range (2 ^ n)).foldl
    (fun acc s => acc + if monomialMask n s mask then coeffs[s]?.getD 0 else 0)
    0

/-- Fast Integer Zeta / Subset-Sum Transform by recursive butterfly on `n`. -/
def fastZetaNat : Nat → List Nat → List Nat
  | 0, coeffs => [coeffs[0]?.getD 0]
  | n + 1, coeffs =>
      let half := 2 ^ n
      let zLo := fastZetaNat n (coeffs.take half)
      let zHi := fastZetaNat n (coeffs.drop half)
      zLo ++ List.zipWith (· + ·) zLo zHi

/-- Exact number of integer additions executed by `fastZetaNat n`. -/
def fastZetaNatAddCount : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * fastZetaNatAddCount n + 2 ^ n

/-- The butterfly zeta transform `fastZetaNat n coeffs` always returns a table of length `2 ^ n`. -/
theorem fastZetaNat_length : ∀ (n : Nat) (coeffs : List Nat),
    (fastZetaNat n coeffs).length = 2 ^ n
  | 0, _ => rfl
  | n + 1, coeffs => by
      have hlo := fastZetaNat_length n (coeffs.take (2 ^ n))
      have hhi := fastZetaNat_length n (coeffs.drop (2 ^ n))
      simp only [fastZetaNat, List.length_append, List.length_zipWith, hlo, hhi, Nat.min_self,
        Nat.pow_succ]
      omega

/-- Exact arithmetic-operation count of the `n`-variable fast zeta transform: `n * 2 ^ (n - 1)` additions. -/
theorem fastZetaNat_addCount : ∀ n : Nat, fastZetaNatAddCount n = n * 2 ^ (n - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      have ih := fastZetaNat_addCount (n + 1)
      rw [fastZetaNatAddCount, ih, Nat.add_sub_cancel, show n + 2 - 1 = n + 1 from Nat.add_sub_cancel (n + 1) 1]
      rw [Nat.mul_left_comm, Nat.mul_comm 2 (2 ^ n), ← Nat.pow_succ, ← Nat.succ_mul]

/-- For every `n`, the fast zeta transform uses strictly fewer additions than the naive `4 ^ n` evaluation. -/
theorem fastZetaNat_addCount_lt_naive (n : Nat) :
    fastZetaNatAddCount n < 2 ^ n * 2 ^ n := by
  rw [fastZetaNat_addCount]
  cases n with
  | zero => exact Nat.zero_lt_one
  | succ k =>
      have hlt : k + 1 < 2 ^ (k + 1) := lt_two_pow_self (k + 1)
      have hpow : 2 ^ k ≤ 2 ^ (k + 1) := two_pow_le_nat (Nat.le_succ k)
      have hpos : 0 < 2 ^ k := Nat.one_le_two_pow
      calc
        (k + 1) * 2 ^ k < 2 ^ (k + 1) * 2 ^ k := Nat.mul_lt_mul_of_pos_right hlt hpos
        _ ≤ 2 ^ (k + 1) * 2 ^ (k + 1) := Nat.mul_le_mul_left _ hpow

private theorem evalNatPoly_succ_lt (n : Nat) (coeffs : List Nat) {mask : Nat}
    (hm : mask < 2 ^ n) :
    evalNatPoly (n + 1) coeffs mask = evalNatPoly n (coeffs.take (2 ^ n)) mask := by
  unfold evalNatPoly
  rw [Nat.pow_succ, Nat.mul_two, List.range_add, foldl_add_append]
  have hsecond : ((List.range (2 ^ n)).map (2 ^ n + ·)).foldl
      (fun acc s => acc + if monomialMask (n + 1) s mask then coeffs[s]?.getD 0 else 0) 0 = 0 := by
    apply foldl_add_zero_of_all_zero
    intro s hs; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
    simp only [monomialMask, decide_eq_true (Nat.le_add_right (2 ^ n) r), Bool.not_true,
      decide_eq_false (Nat.not_le.mpr hm), Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [hsecond, Nat.add_zero]
  apply foldl_add_congr; intro s hs
  have hs_lt : s < 2 ^ n := List.mem_range.mp hs
  rw [getElem?_take_of_lt (2 ^ n) s coeffs hs_lt]
  simp only [monomialMask, decide_eq_false (Nat.not_le.mpr hs_lt), Bool.not_false,
    Bool.true_or, Bool.true_and, Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt hm]

private theorem evalNatPoly_succ_ge (n : Nat) (coeffs : List Nat) {r : Nat}
    (hr : r < 2 ^ n) :
    evalNatPoly (n + 1) coeffs (2 ^ n + r) =
      evalNatPoly n (coeffs.take (2 ^ n)) r + evalNatPoly n (coeffs.drop (2 ^ n)) r := by
  unfold evalNatPoly
  rw [Nat.pow_succ, Nat.mul_two, List.range_add, foldl_add_append]
  congr 1
  · apply foldl_add_congr; intro s hs
    have hs_lt : s < 2 ^ n := List.mem_range.mp hs
    rw [getElem?_take_of_lt (2 ^ n) s coeffs hs_lt]
    simp only [monomialMask, decide_eq_false (Nat.not_le.mpr hs_lt), Bool.not_false,
      decide_eq_true (Nat.le_add_right (2 ^ n) r), Bool.true_or, Bool.true_and,
      Nat.mod_eq_of_lt hs_lt, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
  · rw [List.foldl_map]; apply foldl_add_congr; intro s hs
    have hs_lt : s < 2 ^ n := List.mem_range.mp hs
    rw [getElem?_drop_eq (2 ^ n) s coeffs]
    simp only [monomialMask, decide_eq_true (Nat.le_add_right (2 ^ n) s), Bool.not_true,
      decide_eq_true (Nat.le_add_right (2 ^ n) r), Bool.false_or, Bool.true_and,
      Nat.add_mod_left, Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt hr]

/-- **Node `E9a` Fast Integer Zeta Spec (`fastZetaNat_spec`, `Classical.choice`-free):**
For every `n`, coefficient list `coeffs`, and input point `mask < 2 ^ n`,
`(fastZetaNat n coeffs)[mask]? = some (evalNatPoly n coeffs mask)`. -/
theorem fastZetaNat_spec : ∀ (n : Nat) (coeffs : List Nat) (mask : Nat),
    mask < 2 ^ n → getElem? (fastZetaNat n coeffs) mask = some (evalNatPoly n coeffs mask)
  | 0, coeffs, mask, hm => by
      have hm0 : mask = 0 := by omega
      subst hm0
      simp only [fastZetaNat, List.getElem?_cons_zero, evalNatPoly, Nat.pow_zero, List.range_one,
        List.foldl_cons, List.foldl_nil, monomialMask, ↓reduceIte, Nat.zero_add]
  | n + 1, coeffs, mask, hm => by
      let zLo := fastZetaNat n (coeffs.take (2 ^ n))
      let zHi := fastZetaNat n (coeffs.drop (2 ^ n))
      have hlo_len : zLo.length = 2 ^ n := fastZetaNat_length n _
      have hhi_len : zHi.length = 2 ^ n := fastZetaNat_length n _
      if hlt : mask < 2 ^ n then
        have ih := fastZetaNat_spec n (coeffs.take (2 ^ n)) mask hlt
        change getElem? (zLo ++ List.zipWith (· + ·) zLo zHi) mask = _
        rw [List.getElem?_append_left (by rw [hlo_len]; exact hlt)]
        exact ih.trans (congrArg some (evalNatPoly_succ_lt n coeffs hlt).symm)
      else
        let r := mask - 2 ^ n
        have hr : r < 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two] at hm; omega
        have ihLo := fastZetaNat_spec n (coeffs.take (2 ^ n)) r hr
        have ihHi := fastZetaNat_spec n (coeffs.drop (2 ^ n)) r hr
        change getElem? (zLo ++ List.zipWith (· + ·) zLo zHi) mask = _
        rw [List.getElem?_append_right (by rw [hlo_len]; omega), hlo_len]
        let zZip := List.zipWith (· + ·) zLo zHi
        have hzip_lt : r < zZip.length := by
          simp only [zZip, List.length_zipWith, hlo_len, hhi_len, Nat.min_self]; exact hr
        change zZip[r]? = _
        rw [List.getElem?_eq_getElem hzip_lt]
        simp only [zZip, List.getElem_zipWith]
        rw [List.getElem?_eq_getElem (by rw [hlo_len]; exact hr)] at ihLo
        rw [List.getElem?_eq_getElem (by rw [hhi_len]; exact hr)] at ihHi
        rw [Option.some.inj ihLo, Option.some.inj ihHi, show mask = 2 ^ n + r by omega,
          evalNatPoly_succ_ge n coeffs hr]

/-- Convenience wrapper expressing `evalNatPoly n coeffs mask` via `getD 0` on `fastZetaNat n coeffs` for `mask < 2 ^ n`. -/
theorem evalNatPoly_eq_fastZetaNat_getD (n : Nat) (coeffs : List Nat) {mask : Nat}
    (hm : mask < 2 ^ n) :
    evalNatPoly n coeffs mask = (getElem? (fastZetaNat n coeffs) mask).getD 0 := by
  rw [fastZetaNat_spec n coeffs mask hm]; rfl

/-! ### `SymPlusCircuit` (`SYM⁺`), $\{0, 1\}$-Product Form, & Coefficient-Table Accumulation -/

/-- A single weighted multilinear monomial term `(weight, mask)`. -/
structure SymTerm where
  weight : Nat
  mask : Nat
  deriving DecidableEq, Repr

/-- `SYM⁺` circuit on `n` Boolean variables: a symmetric gate `symGate : Nat → Bool` applied
to a nonnegative integer sum of `M` multilinear degree-`≤ deg` monomials with weights `≤ weightBound`. -/
structure SymPlusCircuit (n : Nat) where
  symGate : Nat → Bool
  terms : List SymTerm
  deg : Nat
  weightBound : Nat
  terms_wf : ∀ t ∈ terms, t.mask < 2 ^ n ∧ popcount n t.mask ≤ deg ∧ t.weight ≤ weightBound

/-- Sparse multilinear `Nat` polynomial evaluation `∑_j w_j · ∏_{i ∈ S_j} x_i` at bitmask `mask`. -/
def evalTermSumMask (n : Nat) (terms : List SymTerm) (mask : Nat) : Nat :=
  terms.foldl (fun acc t => acc + if monomialMask n t.mask mask then t.weight else 0) 0

private theorem evalTermSumMask_init (n : Nat) (terms : List SymTerm) (mask init : Nat) :
    terms.foldl (fun acc t => acc + if monomialMask n t.mask mask then t.weight else 0) init =
      init + evalTermSumMask n terms mask := by
  induction terms generalizing init with
  | nil => simp only [evalTermSumMask, List.foldl_nil, Nat.add_zero]
  | cons t ts ih =>
      simp only [evalTermSumMask, List.foldl_cons, Nat.zero_add] at ih ⊢
      rw [ih (init + if monomialMask n t.mask mask then t.weight else 0),
        ih (if monomialMask n t.mask mask then t.weight else 0), Nat.add_assoc]

/-- Evaluating an empty monomial list returns `0`. -/
@[simp] theorem evalTermSumMask_nil (n mask : Nat) : evalTermSumMask n [] mask = 0 := rfl

/-- Evaluating `t :: ts` adds `t.weight` iff `monomialMask n t.mask mask` is active. -/
@[simp] theorem evalTermSumMask_cons (n : Nat) (t : SymTerm) (ts : List SymTerm) (mask : Nat) :
    evalTermSumMask n (t :: ts) mask =
      (if monomialMask n t.mask mask then t.weight else 0) + evalTermSumMask n ts mask := by
  simp only [evalTermSumMask, List.foldl_cons, Nat.zero_add]
  exact evalTermSumMask_init n ts mask _

/-- `evalTermSumMask` distributes additively over concatenated monomial lists. -/
@[simp] theorem evalTermSumMask_append (n : Nat) (t₁ t₂ : List SymTerm) (mask : Nat) :
    evalTermSumMask n (t₁ ++ t₂) mask = evalTermSumMask n t₁ mask + evalTermSumMask n t₂ mask := by
  induction t₁ with
  | nil => simp only [List.nil_append, evalTermSumMask_nil, Nat.zero_add]
  | cons t ts ih => simp only [List.cons_append, evalTermSumMask_cons, ih, Nat.add_assoc]

/-- Evaluates the underlying nonnegative integer multilinear polynomial of `SymPlusCircuit` `C` at bitmask `mask`. -/
def SymPlusCircuit.evalPolyMask {n : Nat} (C : SymPlusCircuit n) (mask : Nat) : Nat :=
  evalTermSumMask n C.terms mask

/-- Evaluates `SymPlusCircuit` `C` on bitmask `mask` by applying `C.symGate` to `C.evalPolyMask mask`. -/
def SymPlusCircuit.evalMask {n : Nat} (C : SymPlusCircuit n) (mask : Nat) : Bool :=
  C.symGate (C.evalPolyMask mask)

/-- Evaluates `SymPlusCircuit` `C` on binary word `x` via `wordToMask x`. -/
def SymPlusCircuit.evalWord {n : Nat} (C : SymPlusCircuit n) (x : Word) : Bool :=
  C.evalMask (wordToMask x)

/-- Explicit $\{0, 1\}$-product evaluation `∏_{i < n, s_i = 1} x_i` on words. -/
def prodWordMask : Word → Word → Nat
  | [], _ => 1
  | _, [] => 1
  | sBit :: ss, xBit :: xs =>
      (if sBit then (if xBit then 1 else 0) else 1) * prodWordMask ss xs

private theorem prodWordMask_eq_monomialMask :
    ∀ (n s : Nat) (x : Word), x.length = n →
      prodWordMask (maskToWord n s) x = if monomialMask n s (wordToMask x) then 1 else 0
  | 0, _, x, hx => by
      obtain rfl : x = [] := List.eq_nil_of_length_eq_zero hx
      rfl
  | n + 1, s, x, hx => by
      cases x with
      | nil => simp only [List.length_nil, Nat.zero_ne_add_one] at hx
      | cons b xs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hx
          have ih := prodWordMask_eq_monomialMask n (s % 2 ^ n) xs hx
          have hlt_xs : wordToMask xs < 2 ^ n := hx ▸ wordToMask_lt xs
          have hwt : wordToMask (b :: xs) = (if b then 2 ^ n else 0) + wordToMask xs := by
            rw [wordToMask_cons, hx]
          rw [maskToWord, prodWordMask, ih, monomialMask, hwt]
          cases b with
          | false =>
              have hnot : ¬(2 ^ n ≤ wordToMask xs) := Nat.not_le.mpr hlt_xs
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
                decide_eq_false hnot, Nat.mod_eq_of_lt hlt_xs]
              cases decide (2 ^ n ≤ s) <;>
                cases monomialMask n (s % 2 ^ n) (wordToMask xs) <;> rfl
          | true =>
              have hge : 2 ^ n ≤ 2 ^ n + wordToMask xs := Nat.le_add_right _ _
              simp only [↓reduceIte, decide_eq_true hge, Bool.or_true, Bool.true_and,
                Nat.add_mod_left, Nat.mod_eq_of_lt hlt_xs]
              cases decide (2 ^ n ≤ s) <;>
                cases monomialMask n (s % 2 ^ n) (wordToMask xs) <;> rfl

/-- Bridges bitmask evaluation `evalTermSumMask` to word-level `{0,1}` monomial products `prodWordMask`. -/
theorem evalTermSumMask_wordToMask (n : Nat) (terms : List SymTerm) (x : Word) (hx : x.length = n) :
    evalTermSumMask n terms (wordToMask x) =
      natSumList terms (fun t => t.weight * prodWordMask (maskToWord n t.mask) x) := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
      simp only [evalTermSumMask_cons, natSumList_cons, ih,
        prodWordMask_eq_monomialMask n t.mask x hx]
      cases monomialMask n t.mask (wordToMask x) <;>
        simp only [↓reduceIte, Bool.false_eq_true, Nat.mul_one, Nat.mul_zero]

/-- Accumulate weight `w` into entry `idx` of a coefficient table `tbl`. -/
def addCoeffAt : Nat → Nat → List Nat → List Nat
  | _, _, [] => []
  | 0, w, a :: as => (a + w) :: as
  | idx + 1, w, a :: as => a :: addCoeffAt idx w as

/-- Updating entry `idx` via `addCoeffAt` preserves the table length. -/
theorem addCoeffAt_length : ∀ (idx w : Nat) (tbl : List Nat),
    (addCoeffAt idx w tbl).length = tbl.length
  | _, _, [] => by simp only [addCoeffAt, List.length_nil]
  | 0, _, _ :: _ => rfl
  | idx + 1, w, _ :: tbl => by simp only [addCoeffAt, List.length_cons, addCoeffAt_length idx w tbl]

/-- Entrywise specification of `addCoeffAt idx w tbl`: increments entry `idx` by `w` and leaves all other entries unchanged. -/
theorem addCoeffAt_getElem? : ∀ (idx w j : Nat) (tbl : List Nat),
    getElem? (addCoeffAt idx w tbl) j = if j = idx then tbl[j]?.map (· + w) else tbl[j]?
  | _, _, _, [] => by simp only [addCoeffAt, List.getElem?_nil, Option.map_none, ite_self]
  | 0, w, 0, a :: as => rfl
  | 0, w, j + 1, a :: as => by
      simp only [addCoeffAt, List.getElem?_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
  | idx + 1, w, 0, a :: as => by
      simp only [addCoeffAt, List.getElem?_cons_zero, Nat.zero_ne_add_one, ↓reduceIte]
  | idx + 1, w, j + 1, a :: as => by
      simp only [addCoeffAt, List.getElem?_cons_succ, addCoeffAt_getElem? idx w j as]
      if hj : j = idx then
        simp only [hj, ↓reduceIte]
      else
        have hs : j + 1 ≠ idx + 1 := by omega
        simp only [hj, hs, ↓reduceIte]

private theorem evalNatPoly_eq_natSumList (n : Nat) (coeffs : List Nat) (mask : Nat) :
    evalNatPoly n coeffs mask =
      natSumList (List.range (2 ^ n)) (fun s => if monomialMask n s mask then coeffs[s]?.getD 0 else 0) :=
  rfl

private theorem natSumList_congr {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ s ∈ xs, g s = f s) : natSumList xs g = natSumList xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [natSumList_cons, h x List.mem_cons_self,
        ih fun s hs => h s (List.mem_cons_of_mem x hs)]

private theorem natSumList_point_add (xs : List Nat) (hnd : xs.Nodup) (idx delta : Nat)
    (hmem : idx ∈ xs) (f g : Nat → Nat)
    (hagree : ∀ s ∈ xs, g s = if s = idx then f s + delta else f s) :
    natSumList xs g = natSumList xs f + delta := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hgx := hagree x List.mem_cons_self
      simp only [natSumList_cons]
      if hx : x = idx then
        subst hx
        simp only [↓reduceIte] at hgx
        have hrest : natSumList xs g = natSumList xs f := by
          apply natSumList_congr
          intro s hs
          have hne : s ≠ x := fun h => hx_not (h ▸ hs)
          simpa only [hne, ↓reduceIte] using hagree s (List.mem_cons_of_mem x hs)
        rw [hgx, hrest]
        omega
      else
        have hmem' : idx ∈ xs := by
          rcases List.mem_cons.mp hmem with rfl | ht
          · exact absurd rfl hx
          · exact ht
        simp only [hx, ↓reduceIte] at hgx
        rw [hgx, ih hxs_nd hmem' fun s hs => hagree s (List.mem_cons_of_mem x hs)]
        omega

private theorem nodup_range_cf : ∀ n : Nat, (List.range n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
      rw [List.range_succ, List.nodup_append]
      refine ⟨nodup_range_cf n, List.nodup_singleton n, ?_⟩
      intro x hx y hy heq
      rw [heq, List.mem_singleton.mp hy] at hx
      exact Nat.lt_irrefl n (List.mem_range.mp hx)

private theorem evalNatPoly_addCoeffAt (m idx w : Nat) (tbl : List Nat) (hidx : idx < 2 ^ m)
    (htbl : tbl.length = 2 ^ m) (mask : Nat) :
    evalNatPoly m (addCoeffAt idx w tbl) mask =
      evalNatPoly m tbl mask + if monomialMask m idx mask then w else 0 := by
  rw [evalNatPoly_eq_natSumList, evalNatPoly_eq_natSumList]
  exact natSumList_point_add (List.range (2 ^ m)) (nodup_range_cf (2 ^ m)) idx
    (if monomialMask m idx mask then w else 0) (List.mem_range.mpr hidx)
    (fun s => if monomialMask m s mask then (getElem? tbl s).getD 0 else 0)
    (fun s => if monomialMask m s mask then (getElem? (addCoeffAt idx w tbl) s).getD 0 else 0)
    (fun s _ => by
      rw [addCoeffAt_getElem?]
      if hs : s = idx then
        subst hs
        have hget : getElem? tbl s = some (tbl[s]'(by omega)) := List.getElem?_eq_getElem (by omega)
        simp only [↓reduceIte, hget, Option.map_some, Option.getD_some]
        cases monomialMask m s mask <;> simp only [Bool.false_eq_true, ↓reduceIte]
      else
        simp only [hs, ↓reduceIte])

private theorem evalNatPoly_replicate_zero (m mask : Nat) :
    evalNatPoly m (List.replicate (2 ^ m) 0) mask = 0 := by
  unfold evalNatPoly
  apply foldl_add_zero_of_all_zero
  intro s hs
  have hs_lt : s < 2 ^ m := List.mem_range.mp hs
  simp only [List.getElem?_replicate, hs_lt, ↓reduceIte, Option.getD_some, ite_self]

/-- Accumulate sparse `SymTerm`s into a `2 ^ m`-entry dense coefficient table. -/
def addTermsToTable (m : Nat) (terms : List SymTerm) (init : List Nat) : List Nat :=
  terms.foldl (fun tbl t => if t.mask < 2 ^ m then addCoeffAt t.mask t.weight tbl else tbl) init

/-- Accumulates a sparse list of `SymTerm`s into a dense length-`2 ^ m` coefficient table initialized to zeros. -/
def buildNatCoeffTable (m : Nat) (terms : List SymTerm) : List Nat :=
  addTermsToTable m terms (List.replicate (2 ^ m) 0)

/-- Accumulating terms via `addTermsToTable` preserves the coefficient table length. -/
theorem addTermsToTable_length (m : Nat) (terms : List SymTerm) (init : List Nat) :
    (addTermsToTable m terms init).length = init.length := by
  unfold addTermsToTable
  induction terms generalizing init with
  | nil => rfl
  | cons t ts ih =>
      simp only [List.foldl_cons]
      rw [ih]
      if hlt : t.mask < 2 ^ m then
        simp only [hlt, ↓reduceIte, addCoeffAt_length]
      else
        simp only [hlt, ↓reduceIte]

/-- `buildNatCoeffTable m terms` always has length `2 ^ m`. -/
theorem buildNatCoeffTable_length (m : Nat) (terms : List SymTerm) :
    (buildNatCoeffTable m terms).length = 2 ^ m := by
  rw [buildNatCoeffTable, addTermsToTable_length, List.length_replicate]

/-- Evaluating `addTermsToTable m terms init` at `mask` equals `evalNatPoly m init mask + evalTermSumMask m terms mask`. -/
theorem evalNatPoly_addTermsToTable (m : Nat) (terms : List SymTerm) (init : List Nat)
    (hinit : init.length = 2 ^ m) (hwf : ∀ t ∈ terms, t.mask < 2 ^ m) (mask : Nat) :
    evalNatPoly m (addTermsToTable m terms init) mask =
      evalNatPoly m init mask + evalTermSumMask m terms mask := by
  unfold addTermsToTable
  induction terms generalizing init with
  | nil => simp only [List.foldl_nil, evalTermSumMask_nil, Nat.add_zero]
  | cons t ts ih =>
      have ht_lt : t.mask < 2 ^ m := hwf t List.mem_cons_self
      have hts_wf : ∀ u ∈ ts, u.mask < 2 ^ m := fun u hu => hwf u (List.mem_cons_of_mem t hu)
      simp only [List.foldl_cons, ht_lt, ↓reduceIte, evalTermSumMask_cons]
      rw [ih (addCoeffAt t.mask t.weight init) (by rw [addCoeffAt_length, hinit]) hts_wf,
        evalNatPoly_addCoeffAt m t.mask t.weight init ht_lt hinit mask]
      omega

/-- Evaluating the dense coefficient table `buildNatCoeffTable m terms` agrees with sparse `evalTermSumMask m terms` at every mask. -/
theorem evalNatPoly_buildNatCoeffTable (m : Nat) (terms : List SymTerm)
    (hwf : ∀ t ∈ terms, t.mask < 2 ^ m) (mask : Nat) :
    evalNatPoly m (buildNatCoeffTable m terms) mask = evalTermSumMask m terms mask := by
  unfold buildNatCoeffTable
  rw [evalNatPoly_addTermsToTable m terms _ List.length_replicate hwf mask,
    evalNatPoly_replicate_zero, Nat.zero_add]

/-- Evaluating `C.symGate` over `fastZetaNat n (buildNatCoeffTable n C.terms)` computes the full `2 ^ n`-entry truth table of `C`. -/
theorem symPlus_single_eval_all_spec {n : Nat} (C : SymPlusCircuit n) (mask : Nat)
    (hm : mask < 2 ^ n) :
    getElem? ((fastZetaNat n (buildNatCoeffTable n C.terms)).map C.symGate) mask =
      some (C.evalMask mask) := by
  rw [List.getElem?_map, fastZetaNat_spec n _ mask hm,
    evalNatPoly_buildNatCoeffTable n C.terms (fun t ht => (C.terms_wf t ht).1) mask]
  rfl

/-! ### Prefix-Suffix Bitmask Decomposition & `symPlus_batch_eval_spec` -/

/-- Concatenation law for bitmask encoding: `wordToMask (α ++ β) = wordToMask α * 2 ^ β.length + wordToMask β`. -/
theorem wordToMask_append (α β : Word) :
    wordToMask (α ++ β) = wordToMask α * 2 ^ β.length + wordToMask β := by
  induction α with
  | nil => simp only [List.nil_append, wordToMask, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
  | cons b α ih =>
      simp only [List.cons_append, wordToMask_cons, List.length_append, ih, Nat.pow_add, Nat.add_mul]
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_mul] <;> omega

/-- Splitting a `(k + m)`-bit mask `mα * 2 ^ m + mβ` into a word yields `maskToWord k mα ++ maskToWord m mβ`. -/
theorem maskToWord_split (k m mα mβ : Nat) (hmα : mα < 2 ^ k) (hmβ : mβ < 2 ^ m) :
    maskToWord (k + m) (mα * 2 ^ m + mβ) = maskToWord k mα ++ maskToWord m mβ := by
  apply List.ext_getElem
  · simp only [maskToWord_length, List.length_append]
  · intro i hi1 _
    have hlt_tot : mα * 2 ^ m + mβ < 2 ^ (k + m) := by
      have h1 : mα + 1 ≤ 2 ^ k := hmα
      have h2 : (mα + 1) * 2 ^ m ≤ 2 ^ k * 2 ^ m := Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at h2
      omega
    have heq := congrArg (fun w => w[i]?) (maskToWord_wordToMask (maskToWord k mα ++ maskToWord m mβ))
    rw [List.length_append, maskToWord_length, maskToWord_length, wordToMask_append,
      maskToWord_length, wordToMask_maskToWord k mα hmα, wordToMask_maskToWord m mβ hmβ] at heq
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem (by
      rw [maskToWord_length] at hi1
      simp only [List.length_append, maskToWord_length]; exact hi1)] at heq
    exact Option.some.inj heq

private theorem div_mod_two_pow_add (s k m : Nat) :
    (2 ^ (k + m) ≤ s ↔ 2 ^ k ≤ s / 2 ^ m) ∧
    (s % 2 ^ (k + m)) / 2 ^ m = (s / 2 ^ m) % 2 ^ k ∧
    (s % 2 ^ (k + m)) % 2 ^ m = s % 2 ^ m := by
  have hpos_m : 0 < 2 ^ m := Nat.one_le_two_pow
  have hpos_k : 0 < 2 ^ k := Nat.one_le_two_pow
  have hP : 2 ^ (k + m) = 2 ^ k * 2 ^ m := Nat.pow_add 2 k m
  have hdiv : s = (s / 2 ^ m) * 2 ^ m + s % 2 ^ m := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod s (2 ^ m)).symm
  have hrem : s % 2 ^ m < 2 ^ m := Nat.mod_lt s hpos_m
  have hdiv2 : s / 2 ^ m = ((s / 2 ^ m) / 2 ^ k) * 2 ^ k + (s / 2 ^ m) % 2 ^ k := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod (s / 2 ^ m) (2 ^ k)).symm
  have hremk : (s / 2 ^ m) % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos_k
  have hltP : (s / 2 ^ m) % 2 ^ k * 2 ^ m + s % 2 ^ m < 2 ^ (k + m) := by
    have h2 : ((s / 2 ^ m) % 2 ^ k + 1) * 2 ^ m ≤ 2 ^ k * 2 ^ m := Nat.mul_le_mul_right _ hremk
    rw [Nat.add_mul, Nat.one_mul, ← hP] at h2
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrem _) h2
  have hsplit : s = ((s / 2 ^ m) / 2 ^ k) * 2 ^ (k + m) +
      ((s / 2 ^ m) % 2 ^ k * 2 ^ m + s % 2 ^ m) := by
    rw [hP]
    conv_lhs => rw [hdiv, hdiv2, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hmodP : s % 2 ^ (k + m) = (s / 2 ^ m) % 2 ^ k * 2 ^ m + s % 2 ^ m := by
    conv_lhs => rw [hsplit]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hltP]
  have hcmp : 2 ^ (k + m) ≤ s ↔ 2 ^ k ≤ s / 2 ^ m := by
    rw [hP, Nat.le_div_iff_mul_le hpos_m]
  refine ⟨hcmp, ?_, ?_⟩
  · rw [hmodP, Nat.add_comm, Nat.add_mul_div_right _ _ hpos_m, Nat.div_eq_of_lt hrem, Nat.zero_add]
  · rw [hmodP, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]

/-- Product factorization of `monomialMask` across a `k`-bit prefix and `m`-bit suffix. -/
theorem monomialMask_split :
    ∀ (k m s mα mβ : Nat), s < 2 ^ (k + m) → mα < 2 ^ k → mβ < 2 ^ m →
      monomialMask (k + m) s (mα * 2 ^ m + mβ) =
        (monomialMask k (s / 2 ^ m) mα && monomialMask m (s % 2 ^ m) mβ)
  | 0, m, s, mα, mβ, hs, hmα, _ => by
      have hmα0 : mα = 0 := by omega
      have hs_m : s < 2 ^ m := Nat.zero_add m ▸ hs
      subst hmα0
      simp only [Nat.zero_add, Nat.zero_mul, monomialMask, Bool.true_and, Nat.mod_eq_of_lt hs_m]
  | k + 1, m, s, mα, mβ, _, _, hmβ => by
      obtain ⟨hs_cmp, hsd, hsm⟩ := div_mod_two_pow_add s k m
      have hm_comb := div_mod_two_pow_add (mα * 2 ^ m + mβ) k m
      have hm_div : (mα * 2 ^ m + mβ) / 2 ^ m = mα := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ Nat.one_le_two_pow,
          Nat.div_eq_of_lt hmβ, Nat.zero_add]
      have hm_mod : (mα * 2 ^ m + mβ) % 2 ^ m = mβ := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmβ]
      have hm_cmp : 2 ^ (k + m) ≤ mα * 2 ^ m + mβ ↔ 2 ^ k ≤ mα := by rw [hm_comb.1, hm_div]
      have hm_rem : (mα * 2 ^ m + mβ) % 2 ^ (k + m) = (mα % 2 ^ k) * 2 ^ m + mβ := by
        have hdm := Nat.div_add_mod ((mα * 2 ^ m + mβ) % 2 ^ (k + m)) (2 ^ m)
        rw [Nat.mul_comm (2 ^ m), hm_comb.2.1, hm_comb.2.2, hm_div, hm_mod] at hdm
        exact hdm.symm
      have hs_rem_lt : s % 2 ^ (k + m) < 2 ^ (k + m) := Nat.mod_lt s Nat.one_le_two_pow
      have ih := monomialMask_split k m (s % 2 ^ (k + m)) (mα % 2 ^ k) mβ
        hs_rem_lt (Nat.mod_lt mα Nat.one_le_two_pow) hmβ
      rw [hsd, hsm] at ih
      simp only [Nat.succ_add, monomialMask, hm_rem, ih]
      simp only [decide_eq_decide.mpr hs_cmp, decide_eq_decide.mpr hm_cmp, Bool.and_assoc]

/-- Additivity of `popcount` across the upper `k` bits and lower `m` bits of a `(k + m)`-bit mask. -/
theorem popcount_split :
    ∀ (k m s : Nat), s < 2 ^ (k + m) →
      popcount (k + m) s = popcount k (s / 2 ^ m) + popcount m (s % 2 ^ m)
  | 0, m, s, hs => by
      have hs_m : s < 2 ^ m := Nat.zero_add m ▸ hs
      simp only [Nat.zero_add, popcount, Nat.mod_eq_of_lt hs_m]
  | k + 1, m, s, _ => by
      obtain ⟨hs_cmp, hsd, hsm⟩ := div_mod_two_pow_add s k m
      have hs_rem_lt : s % 2 ^ (k + m) < 2 ^ (k + m) := Nat.mod_lt s Nat.one_le_two_pow
      have ih := popcount_split k m (s % 2 ^ (k + m)) hs_rem_lt
      rw [hsd, hsm] at ih
      simp only [Nat.succ_add, popcount, ih]
      if hle : 2 ^ (k + m) ≤ s then
        have hle2 : 2 ^ k ≤ s / 2 ^ m := hs_cmp.mp hle
        simp only [hle, hle2, ↓reduceIte]; exact (Nat.add_assoc 1 _ _).symm
      else
        have hnot2 : ¬(2 ^ k ≤ s / 2 ^ m) := fun h => hle (hs_cmp.mpr h)
        simp only [hle, hnot2, ↓reduceIte]; rw [Nat.zero_add, Nat.zero_add]

private theorem popcount_zero : ∀ k : Nat, popcount k 0 = 0
  | 0 => rfl
  | k + 1 => by
      simp only [popcount, Nat.not_le.mpr (Nat.one_le_two_pow : 0 < 2 ^ k), ↓reduceIte,
        Nat.zero_add, Nat.zero_mod, popcount_zero k]

private theorem popcount_lt_pow {n r : Nat} (hr : r < 2 ^ n) : popcount (n + 1) r = popcount n r := by
  simp only [popcount, Nat.not_le.mpr hr, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt hr]

private theorem popcount_add_pow {n r : Nat} (hr : r < 2 ^ n) :
    popcount (n + 1) (2 ^ n + r) = 1 + popcount n r := by
  simp only [popcount, Nat.le_add_right, ↓reduceIte, Nat.add_mod_left, Nat.mod_eq_of_lt hr]

/-- Substitute a `k`-bit prefix mask `mα` into `n`-variable monomial terms (`k ≤ n`). -/
def restrictTermsPrefix (n k mα : Nat) (terms : List SymTerm) : List SymTerm :=
  terms.filterMap fun t =>
    if monomialMask k (t.mask / 2 ^ (n - k)) mα then
      some ⟨t.weight, t.mask % 2 ^ (n - k)⟩
    else
      none

/-- Prefix restriction `restrictTermsPrefix` never increases the number of monomial terms. -/
theorem restrictTermsPrefix_length_le (n k mα : Nat) (terms : List SymTerm) :
    (restrictTermsPrefix n k mα terms).length ≤ terms.length := by
  unfold restrictTermsPrefix
  induction terms with
  | nil => exact Nat.le_refl 0
  | cons t ts ih =>
      simp only [List.filterMap_cons]
      cases hkeep : monomialMask k (t.mask / 2 ^ (n - k)) mα with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Nat.le_trans ih (Nat.le_succ _)
      | true =>
          simp only [↓reduceIte, List.length_cons]
          exact Nat.succ_le_succ ih

/-- Prefix restriction preserves mask bounds (`< 2 ^ (n - k)`), degree bound `d`, and weight bound `W`. -/
theorem restrictTermsPrefix_wf {n k mα d W : Nat} (hk : k ≤ n) (terms : List SymTerm)
    (hwf : ∀ t ∈ terms, t.mask < 2 ^ n ∧ popcount n t.mask ≤ d ∧ t.weight ≤ W) :
    ∀ t' ∈ restrictTermsPrefix n k mα terms,
      t'.mask < 2 ^ (n - k) ∧ popcount (n - k) t'.mask ≤ d ∧ t'.weight ≤ W := by
  intro t' ht'
  unfold restrictTermsPrefix at ht'
  obtain ⟨t, ht_mem, ht_eq⟩ := List.mem_filterMap.mp ht'
  obtain ⟨ht_lt, ht_deg, ht_w⟩ := hwf t ht_mem
  cases hkeep : monomialMask k (t.mask / 2 ^ (n - k)) mα with
  | true =>
      simp only [hkeep, ↓reduceIte] at ht_eq
      obtain rfl := Option.some.inj ht_eq
      have hlt_km : t.mask < 2 ^ (k + (n - k)) := by
        rwa [show k + (n - k) = n from by omega]
      have hpop := popcount_split k (n - k) t.mask hlt_km
      rw [show k + (n - k) = n from by omega] at hpop
      exact ⟨Nat.mod_lt _ Nat.one_le_two_pow,
        by change popcount (n - k) (t.mask % 2 ^ (n - k)) ≤ d; omega, ht_w⟩
  | false =>
      simp only [hkeep, Bool.false_eq_true, ↓reduceIte] at ht_eq
      cases ht_eq

/-- Evaluating prefix-restricted terms on suffix mask `mβ` equals evaluating the original terms on `mα * 2 ^ (n - k) + mβ`. -/
theorem evalTermSumMask_restrictTermsPrefix {n k mα mβ : Nat} (hk : k ≤ n)
    (hmα : mα < 2 ^ k) (hmβ : mβ < 2 ^ (n - k)) (terms : List SymTerm)
    (hwf : ∀ t ∈ terms, t.mask < 2 ^ n) :
    evalTermSumMask (n - k) (restrictTermsPrefix n k mα terms) mβ =
      evalTermSumMask n terms (mα * 2 ^ (n - k) + mβ) := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
      have ht_lt : t.mask < 2 ^ (k + (n - k)) := by
        rw [show k + (n - k) = n from by omega]
        exact hwf t List.mem_cons_self
      have hts_wf : ∀ u ∈ ts, u.mask < 2 ^ n := fun u hu => hwf u (List.mem_cons_of_mem t hu)
      have hsp : monomialMask n t.mask (mα * 2 ^ (n - k) + mβ) =
          (monomialMask k (t.mask / 2 ^ (n - k)) mα &&
           monomialMask (n - k) (t.mask % 2 ^ (n - k)) mβ) := by
        have := monomialMask_split k (n - k) t.mask mα mβ ht_lt hmα hmβ
        rwa [show k + (n - k) = n from by omega] at this
      unfold restrictTermsPrefix
      simp only [List.filterMap_cons]
      cases hkeep : monomialMask k (t.mask / 2 ^ (n - k)) mα with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalTermSumMask_cons, hsp, hkeep, Bool.false_and,
            Nat.zero_add]
          exact ih hts_wf
      | true =>
          simp only [↓reduceIte, evalTermSumMask_cons, hsp, hkeep, Bool.true_and]
          change _ + evalTermSumMask (n - k) (restrictTermsPrefix n k mα ts) mβ = _
          rw [ih hts_wf]

/-- Restrict a `SymPlusCircuit n` to its `(n - k)`-variable suffix circuit at prefix `mα`. -/
def SymPlusCircuit.restrictPrefix {n : Nat} (C : SymPlusCircuit n) (k mα : Nat) (hk : k ≤ n) :
    SymPlusCircuit (n - k) where
  symGate := C.symGate
  terms := restrictTermsPrefix n k mα C.terms
  deg := C.deg
  weightBound := C.weightBound
  terms_wf := restrictTermsPrefix_wf hk C.terms C.terms_wf

/-- Running `fastZetaNat (n - k)` on `C.restrictPrefix k mα hk` evaluates `C` on all `2 ^ (n - k)` suffix extensions of prefix `mα`. -/
theorem symPlus_single_prefix_batch_eval_spec {n : Nat} (C : SymPlusCircuit n) (k mα : Nat)
    (hk : k ≤ n) (hmα : mα < 2 ^ k) (mβ : Nat) (hmβ : mβ < 2 ^ (n - k)) :
    getElem? ((fastZetaNat (n - k) (buildNatCoeffTable (n - k)
        (C.restrictPrefix k mα hk).terms)).map C.symGate) mβ =
      some (C.evalMask (mα * 2 ^ (n - k) + mβ)) := by
  have hspec := symPlus_single_eval_all_spec (C.restrictPrefix k mα hk) mβ hmβ
  have hev : (C.restrictPrefix k mα hk).evalMask mβ = C.evalMask (mα * 2 ^ (n - k) + mβ) := by
    simp only [SymPlusCircuit.evalMask, SymPlusCircuit.evalPolyMask, SymPlusCircuit.restrictPrefix]
    rw [evalTermSumMask_restrictTermsPrefix hk hmα hmβ C.terms (fun t ht => (C.terms_wf t ht).1)]
  rwa [hev] at hspec

/-- Pre-sum the `2 ^ k` prefix-substituted degree-`d` monomials into one `2 ^ (n - k)`-entry
coefficient table. -/
def batchPrefixCoeffTable (n k : Nat) (terms : List SymTerm) : List Nat :=
  (List.range (2 ^ k)).foldl
    (fun tbl mα => addTermsToTable (n - k) (restrictTermsPrefix n k mα terms) tbl)
    (List.replicate (2 ^ (n - k)) 0)

/-- Exact number of scalar additions used to build `batchPrefixCoeffTable` and run `fastZetaNat (n - k)`. -/
def batchPrefixAddCount (n k : Nat) (terms : List SymTerm) : Nat :=
  natSumList (List.range (2 ^ k)) (fun mα => (restrictTermsPrefix n k mα terms).length) +
    fastZetaNatAddCount (n - k)

/-- Upper bound `batchPrefixAddCount n k terms ≤ 2 ^ k * terms.length + (n - k) * 2 ^ (n - k - 1)` on the batched evaluation cost. -/
theorem batchPrefixAddCount_le (n k : Nat) (terms : List SymTerm) :
    batchPrefixAddCount n k terms ≤ 2 ^ k * terms.length + (n - k) * 2 ^ (n - k - 1) := by
  unfold batchPrefixAddCount
  rw [fastZetaNat_addCount]
  have hle : natSumList (List.range (2 ^ k)) (fun mα => (restrictTermsPrefix n k mα terms).length) ≤
      2 ^ k * terms.length := by
    calc
      natSumList (List.range (2 ^ k)) (fun mα => (restrictTermsPrefix n k mα terms).length)
          ≤ natSumList (List.range (2 ^ k)) (fun _ => terms.length) :=
            natSumList_le fun mα _ => restrictTermsPrefix_length_le n k mα terms
      _ = 2 ^ k * terms.length := by rw [natSumList_const, List.length_range]
  omega

private theorem batchPrefixCoeffTable_length_aux (m : Nat) (n k : Nat) (terms : List SymTerm)
    (ps : List Nat) (init : List Nat) (hinit : init.length = 2 ^ m) :
    (ps.foldl (fun tbl mα => addTermsToTable m (restrictTermsPrefix n k mα terms) tbl) init).length = 2 ^ m := by
  induction ps generalizing init with
  | nil => exact hinit
  | cons p ps ih =>
      simp only [List.foldl_cons]
      exact ih _ (by rw [addTermsToTable_length, hinit])

/-- The pre-summed suffix coefficient table `batchPrefixCoeffTable n k terms` has exact length `2 ^ (n - k)`. -/
theorem batchPrefixCoeffTable_length (n k : Nat) (terms : List SymTerm) :
    (batchPrefixCoeffTable n k terms).length = 2 ^ (n - k) :=
  batchPrefixCoeffTable_length_aux (n - k) n k terms (List.range (2 ^ k)) _ List.length_replicate

private theorem evalNatPoly_batchPrefix_aux (n k : Nat) (hk : k ≤ n) (terms : List SymTerm)
    (hwf : ∀ t ∈ terms, t.mask < 2 ^ n) (ps : List Nat) (hps : ∀ p ∈ ps, p < 2 ^ k)
    (init : List Nat) (hinit : init.length = 2 ^ (n - k)) (mβ : Nat) (hmβ : mβ < 2 ^ (n - k)) :
    evalNatPoly (n - k)
      (ps.foldl (fun tbl mα => addTermsToTable (n - k) (restrictTermsPrefix n k mα terms) tbl) init) mβ =
      evalNatPoly (n - k) init mβ +
        natSumList ps (fun mα => evalTermSumMask n terms (mα * 2 ^ (n - k) + mβ)) := by
  induction ps generalizing init with
  | nil => simp only [List.foldl_nil, natSumList_nil, Nat.add_zero]
  | cons mα ps ih =>
      have hmα : mα < 2 ^ k := hps mα List.mem_cons_self
      have hps' : ∀ p ∈ ps, p < 2 ^ k := fun p hp => hps p (List.mem_cons_of_mem mα hp)
      have hwf_rest : ∀ t' ∈ restrictTermsPrefix n k mα terms, t'.mask < 2 ^ (n - k) := by
        intro t' ht'
        unfold restrictTermsPrefix at ht'
        obtain ⟨t, _, hteq⟩ := List.mem_filterMap.mp ht'
        cases hkeep : monomialMask k (t.mask / 2 ^ (n - k)) mα with
        | true =>
            simp only [hkeep, ↓reduceIte] at hteq
            obtain rfl := Option.some.inj hteq
            exact Nat.mod_lt _ Nat.one_le_two_pow
        | false =>
            simp only [hkeep, Bool.false_eq_true, ↓reduceIte] at hteq
            cases hteq
      simp only [List.foldl_cons, natSumList_cons]
      rw [ih hps' _ (by rw [addTermsToTable_length, hinit]),
        evalNatPoly_addTermsToTable (n - k) (restrictTermsPrefix n k mα terms) init hinit hwf_rest mβ,
        evalTermSumMask_restrictTermsPrefix hk hmα hmβ terms hwf]
      omega

/-- **Node `E9a` Pre-Summed Batch Spec (`symPlus_batch_eval_spec`, `Classical.choice`-free):**
Pre-summing the `2 ^ k` prefix-substituted degree-`d` monomials of `C` into ONE `2 ^ (n - k)`-entry
coefficient table `batchPrefixCoeffTable n k C.terms` and running a SINGLE `fastZetaNat (n - k)` pass:
1. Produces a table of length `2 ^ (n - k)` whose `mβ`-th entry equals `∑_{mα < 2^k} C.evalPolyMask (mα * 2^(n-k) + mβ)`;
2. Uses at most `2 ^ k * C.terms.length + (n - k) * 2 ^ (n - k - 1)` additions;
3. Whenever `C.evalPolyMask` evaluates `f : Nat → Bool` modulo `M_mod > 2 ^ k`, directly decides
   `∃ mα < 2 ^ k, f (mα * 2 ^ (n - k) + mβ) = true` across all `2 ^ (n - k)` suffix assignments
   simultaneously! -/
theorem symPlus_batch_eval_spec {n : Nat} (C : SymPlusCircuit n) (k : Nat) (hk : k ≤ n) :
    let z := fastZetaNat (n - k) (batchPrefixCoeffTable n k C.terms)
    z.length = 2 ^ (n - k) ∧
    batchPrefixAddCount n k C.terms ≤ 2 ^ k * C.terms.length + (n - k) * 2 ^ (n - k - 1) ∧
    (∀ mβ < 2 ^ (n - k),
      z[mβ]? = some (natSumList (List.range (2 ^ k)) (fun mα => C.evalPolyMask (mα * 2 ^ (n - k) + mβ)))) ∧
    (∀ (M_mod : Nat) (f : Nat → Bool), 2 ^ k < M_mod →
      (∀ x < 2 ^ n, C.evalPolyMask x % M_mod = if f x then 1 else 0) →
      ∀ mβ < 2 ^ (n - k),
        decide (z[mβ]?.getD 0 % M_mod ≠ 0) = true ↔
          ∃ mα < 2 ^ k, f (mα * 2 ^ (n - k) + mβ) = true) := by
  dsimp only
  let z := fastZetaNat (n - k) (batchPrefixCoeffTable n k C.terms)
  have hlen : z.length = 2 ^ (n - k) := fastZetaNat_length (n - k) _
  have hadd := batchPrefixAddCount_le n k C.terms
  have hval : ∀ mβ < 2 ^ (n - k),
      z[mβ]? = some (natSumList (List.range (2 ^ k)) (fun mα => C.evalPolyMask (mα * 2 ^ (n - k) + mβ))) := by
    intro mβ hmβ
    rw [fastZetaNat_spec (n - k) _ mβ hmβ]
    unfold batchPrefixCoeffTable
    rw [evalNatPoly_batchPrefix_aux n k hk C.terms (fun t ht => (C.terms_wf t ht).1)
      (List.range (2 ^ k)) (fun p hp => List.mem_range.mp hp) _ List.length_replicate mβ hmβ,
      evalNatPoly_replicate_zero, Nat.zero_add]
    rfl
  refine ⟨hlen, hadd, hval, ?_⟩
  intro M_mod f hM_gt hrep mβ hmβ
  rw [hval mβ hmβ, Option.getD_some]
  have hlt_tot : ∀ mα < 2 ^ k, mα * 2 ^ (n - k) + mβ < 2 ^ n := by
    intro mα hmα
    have h2 : (mα + 1) * 2 ^ (n - k) ≤ 2 ^ k * 2 ^ (n - k) := Nat.mul_le_mul_right _ hmα
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_sub_of_le hk] at h2
    clear * - h2 hmβ; omega
  have hsum_mod :
      natSumList (List.range (2 ^ k)) (fun mα => C.evalPolyMask (mα * 2 ^ (n - k) + mβ)) % M_mod =
        natSumList (List.range (2 ^ k)) (fun mα => if f (mα * 2 ^ (n - k) + mβ) then 1 else 0) % M_mod := by
    have hmod_gen : ∀ (ps : List Nat), (∀ p ∈ ps, p < 2 ^ k) →
        natSumList ps (fun mα => C.evalPolyMask (mα * 2 ^ (n - k) + mβ)) % M_mod =
          natSumList ps (fun mα => if f (mα * 2 ^ (n - k) + mβ) then 1 else 0) % M_mod := by
      intro ps hps
      induction ps with
      | nil => rfl
      | cons p ps ih =>
          have hp := hps p List.mem_cons_self
          have ih' := ih (fun q hq => hps q (List.mem_cons_of_mem p hq))
          simp only [natSumList_cons]
          have h1M : 1 < M_mod := Nat.lt_of_le_of_lt Nat.one_le_two_pow hM_gt
          have h1lt : (if f (p * 2 ^ (n - k) + mβ) = true then 1 else 0) < M_mod := by
            cases f _ <;> [exact Nat.zero_lt_of_lt h1M; exact h1M]
          rw [Nat.add_mod, ih', hrep _ (hlt_tot p hp)]
          conv_rhs => rw [Nat.add_mod, Nat.mod_eq_of_lt h1lt]
    exact hmod_gen (List.range (2 ^ k)) (fun p hp => List.mem_range.mp hp)
  have hsum_le :
      natSumList (List.range (2 ^ k)) (fun mα => if f (mα * 2 ^ (n - k) + mβ) then 1 else 0) ≤ 2 ^ k := by
    calc
      natSumList (List.range (2 ^ k)) (fun mα => if f (mα * 2 ^ (n - k) + mβ) then 1 else 0)
          ≤ natSumList (List.range (2 ^ k)) (fun _ => 1) :=
            natSumList_le fun mα _ => by cases f (mα * 2 ^ (n - k) + mβ) <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_le, Nat.le_refl]
      _ = 2 ^ k := by rw [natSumList_const, List.length_range, Nat.mul_one]
  rw [hsum_mod, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hsum_le hM_gt), decide_eq_true_eq]
  constructor
  · intro hne
    cases hany : (List.range (2 ^ k)).any (fun mα => f (mα * 2 ^ (n - k) + mβ)) with
    | true =>
        obtain ⟨mα, hmα_mem, hf⟩ := List.any_eq_true.mp hany
        exact ⟨mα, List.mem_range.mp hmα_mem, hf⟩
    | false =>
        have hall0 : ∀ mα ∈ List.range (2 ^ k), (if f (mα * 2 ^ (n - k) + mβ) then 1 else 0) = 0 := by
          intro mα hmα_mem
          have hfalse : f (mα * 2 ^ (n - k) + mβ) = false := by
            cases hf : f (mα * 2 ^ (n - k) + mβ) with
            | false => rfl
            | true =>
                have ht : (List.range (2 ^ k)).any (fun mα => f (mα * 2 ^ (n - k) + mβ)) = true :=
                  List.any_eq_true.mpr ⟨mα, hmα_mem, hf⟩
                rw [ht] at hany; cases hany
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        exact False.elim (hne ((natSumList_eq_zero_iff (List.range (2 ^ k)) _).mpr hall0))
  · rintro ⟨mα, hmα, hf⟩ hz
    have hall0 := (natSumList_eq_zero_iff (List.range (2 ^ k)) _).mp hz mα (List.mem_range.mpr hmα)
    rw [hf] at hall0
    cases hall0

/-! ## Section 3 (Node `E9b`): Toda / Beigel–Tarui Modulus Amplification, `ACC0Circuit m`, & Williams Bridge -/

/-! ### Toda (`1991`) / Beigel–Tarui (`1994`) Modulus-Amplifying Polynomials -/

/-- Toda's single-step modulus-amplifying cubic polynomial `P₁(y) = y² (3 - 2y) = 3y² - 2y³`. -/
def todaStepInt (y : Int) : Int :=
  y * y * (3 - 2 * y)

/-- `t`-fold iterated Toda modulus-amplifying polynomial of degree `3 ^ t` amplifying `m ↦ m ^ (2 ^ t)`. -/
def modAmpInt : Nat → Int → Int
  | 0, y => y
  | t + 1, y => todaStepInt (modAmpInt t y)

/-- Explicit modulus-amplifying polynomial `modAmpPoly k` amplifying `m` to `m ^ k` (`k ≤ 2 ^ k`). -/
def modAmpPoly (k : Nat) (y : Int) : Int :=
  modAmpInt k y

private theorem todaStepInt_sub_one (z : Int) :
    todaStepInt z - 1 = (z - 1) * (z - 1) * (-2 * z - 1) := by
  unfold todaStepInt
  have h1 : z * z * (3 - 2 * z) = 3 * (z * z) - 2 * (z * (z * z)) := by
    rw [Int.mul_sub, Int.mul_comm (z * z) 3, Int.mul_left_comm (z * z) 2 z, Int.mul_comm (z * z) z]
  have h2 : (z - 1) * (z - 1) = z * z - 2 * z + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
  have hneg : ∀ a : Int, a * (-2 * z) = -(2 * (a * z)) := fun a => by
    rw [Int.mul_left_comm, Int.neg_mul]
  have h2zz : 2 * (z * z * z) = 2 * (z * (z * z)) := by rw [Int.mul_assoc z z z]
  have h2_2z : 2 * (2 * z * z) = 4 * (z * z) := by
    rw [Int.mul_assoc 2 z z, ← Int.mul_assoc 2 2 (z * z), show (2 : Int) * 2 = 4 from rfl]
  have h3 : (z * z - 2 * z + 1) * (-2 * z - 1) =
      (-2 * (z * (z * z)) + 4 * (z * z) - 2 * z) - (z * z - 2 * z + 1) := by
    rw [Int.mul_sub, Int.add_mul, Int.sub_mul, hneg, hneg, Int.one_mul, Int.mul_one,
      h2zz, h2_2z, Int.neg_mul]
    omega
  rw [h1, h2, h3]
  omega

private theorem int_sq_mul_assoc (a b c : Int) :
    a * b * (a * b) * c = a * a * (b * b * c) := by
  rw [Int.mul_assoc a b, Int.mul_left_comm b a b, ← Int.mul_assoc a a, Int.mul_assoc]

/-- Toda / Beigel–Tarui zero-amplification: `m ∣ y` implies `m ^ (2 ^ t) ∣ modAmpInt t y`. -/
theorem modAmpInt_zero_mod : ∀ (t m : Nat) (y : Int),
    (m : Int) ∣ y → (m : Int) ^ (2 ^ t) ∣ modAmpInt t y
  | 0, m, _, hy => by rw [Nat.pow_zero, Int.pow_one]; exact hy
  | t + 1, m, y, hy => by
      obtain ⟨q, hq⟩ := modAmpInt_zero_mod t m y hy
      refine ⟨q * q * (3 - 2 * modAmpInt t y), ?_⟩
      simp only [modAmpInt, todaStepInt]
      rw [hq, Nat.pow_succ, Nat.mul_two, Int.pow_add]
      exact int_sq_mul_assoc _ _ _

/-- Toda / Beigel–Tarui one-amplification: `m ∣ (y - 1)` implies `m ^ (2 ^ t) ∣ (modAmpInt t y - 1)`. -/
theorem modAmpInt_one_mod : ∀ (t m : Nat) (y : Int),
    (m : Int) ∣ (y - 1) → (m : Int) ^ (2 ^ t) ∣ (modAmpInt t y - 1)
  | 0, m, _, hy => by rw [Nat.pow_zero, Int.pow_one]; exact hy
  | t + 1, m, y, hy => by
      obtain ⟨q, hq⟩ := modAmpInt_one_mod t m y hy
      refine ⟨q * q * (-2 * modAmpInt t y - 1), ?_⟩
      simp only [modAmpInt, todaStepInt_sub_one, hq, Nat.pow_succ, Nat.mul_two, Int.pow_add]
      exact int_sq_mul_assoc _ _ _

private theorem int_pow_dvd_of_le (a : Int) {j k : Nat} (h : j ≤ k) : a ^ j ∣ a ^ k := by
  have hk : k = j + (k - j) := by omega
  rw [hk, Int.pow_add]
  exact ⟨a ^ (k - j), rfl⟩

/-- **Beigel–Tarui (`1994`) / Toda (`1991`) Modulus-Amplifying Identity (`modAmpPoly_spec`, `Classical.choice`-free):**
For every `m, k : Nat` and `y : Int`:
- `m ∣ y → m ^ k ∣ modAmpPoly k y` (`y ≡ 0 (mod m) → modAmpPoly k y ≡ 0 (mod m^k)`), and
- `m ∣ (y - 1) → m ^ k ∣ (modAmpPoly k y - 1)` (`y ≡ 1 (mod m) → modAmpPoly k y ≡ 1 (mod m^k)`). -/
theorem modAmpPoly_spec (k m : Nat) (y : Int) :
    ((m : Int) ∣ y → (m : Int) ^ k ∣ modAmpPoly k y) ∧
    ((m : Int) ∣ (y - 1) → (m : Int) ^ k ∣ (modAmpPoly k y - 1)) := by
  have hle : k ≤ 2 ^ k := Nat.le_of_lt (lt_two_pow_self k)
  exact ⟨fun hy => Int.dvd_trans (int_pow_dvd_of_le _ hle) (modAmpInt_zero_mod k m y hy),
    fun hy => Int.dvd_trans (int_pow_dvd_of_le _ hle) (modAmpInt_one_mod k m y hy)⟩

/-- Univariate `Nat`-coefficient polynomial evaluation (Horner's rule). -/
def evalUnivarNat : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, x => c + x * evalUnivarNat cs x

/-- Coefficientwise addition of univariate `Nat` polynomials represented as little-endian lists. -/
def univarNatAdd : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: univarNatAdd xs ys

/-- Scales every coefficient of a univariate `Nat` polynomial by `c`. -/
def univarNatScale (c : Nat) (xs : List Nat) : List Nat :=
  xs.map (c * ·)

/-- Cauchy convolution (multiplication) of univariate `Nat` polynomials. -/
def univarNatMul : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, bs => univarNatAdd (univarNatScale a bs) (0 :: univarNatMul as bs)

/-- Reduces every coefficient of a univariate `Nat` polynomial modulo `M`. -/
def univarNatMod (M : Nat) (xs : List Nat) : List Nat :=
  xs.map (· % M)

/-- Evaluation homomorphism for univariate polynomial addition `univarNatAdd`. -/
theorem evalUnivarNat_univarNatAdd (xs ys : List Nat) (x : Nat) :
    evalUnivarNat (univarNatAdd xs ys) x = evalUnivarNat xs x + evalUnivarNat ys x := by
  induction xs generalizing ys with
  | nil => simp only [univarNatAdd, evalUnivarNat, Nat.zero_add]
  | cons a as ih =>
      cases ys with
      | nil => simp only [univarNatAdd, evalUnivarNat, Nat.add_zero]
      | cons b bs =>
          simp only [univarNatAdd, evalUnivarNat, ih bs, Nat.mul_add]
          omega

/-- Evaluation homomorphism for scalar multiplication `univarNatScale`. -/
theorem evalUnivarNat_univarNatScale (c : Nat) (xs : List Nat) (x : Nat) :
    evalUnivarNat (univarNatScale c xs) x = c * evalUnivarNat xs x := by
  induction xs with
  | nil => simp only [univarNatScale, List.map_nil, evalUnivarNat, Nat.mul_zero]
  | cons a as ih =>
      change c * a + x * evalUnivarNat (univarNatScale c as) x = _
      rw [ih, evalUnivarNat, Nat.mul_add, Nat.mul_left_comm c x]

/-- Evaluation homomorphism for univariate polynomial multiplication `univarNatMul`. -/
theorem evalUnivarNat_univarNatMul (xs ys : List Nat) (x : Nat) :
    evalUnivarNat (univarNatMul xs ys) x = evalUnivarNat xs x * evalUnivarNat ys x := by
  induction xs with
  | nil => simp only [univarNatMul, evalUnivarNat, Nat.zero_mul]
  | cons a as ih =>
      simp only [univarNatMul, evalUnivarNat_univarNatAdd, evalUnivarNat_univarNatScale,
        evalUnivarNat, ih, Nat.add_mul, Nat.zero_add]
      rw [Nat.mul_assoc x]

/-- Reducing polynomial coefficients modulo `M` preserves evaluation modulo `M`. -/
theorem evalUnivarNat_univarNatMod (M : Nat) (xs : List Nat) (x : Nat) :
    evalUnivarNat (univarNatMod M xs) x % M = evalUnivarNat xs x % M := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      change (a % M + x * evalUnivarNat (univarNatMod M as) x) % M = (a + x * evalUnivarNat as x) % M
      rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod x, ih, ← Nat.mul_mod x, ← Nat.add_mod]

private theorem univarNatAdd_length_le : ∀ (xs ys : List Nat),
    (univarNatAdd xs ys).length ≤ max xs.length ys.length
  | [], ys => by simp only [univarNatAdd, List.length_nil, Nat.zero_max, Nat.le_refl]
  | xs, [] => by
      cases xs <;> simp only [univarNatAdd, List.length_nil, Nat.max_zero, Nat.le_refl]
  | _ :: xs, _ :: ys => by
      simp only [univarNatAdd, List.length_cons]
      have ih := univarNatAdd_length_le xs ys; omega

private theorem univarNatMul_length_le : ∀ (xs ys : List Nat) (d e : Nat),
    xs.length ≤ d + 1 → ys.length ≤ e + 1 → (univarNatMul xs ys).length ≤ d + e + 1
  | [], _, _, _, _, _ => Nat.zero_le _
  | a :: as, bs, d, e, hxs, hys => by
      cases as with
      | nil =>
          simp only [univarNatMul]
          have hadd := univarNatAdd_length_le (univarNatScale a bs) [0]
          have hs : (univarNatScale a bs).length = bs.length := by simp only [univarNatScale, List.length_map]
          simp only [List.length_singleton, hs] at hadd
          omega
      | cons a' as' =>
          cases d with
          | zero => exact absurd (Nat.le_of_succ_le_succ hxs) (Nat.not_succ_le_zero _)
          | succ d' =>
              have ih := univarNatMul_length_le (a' :: as') bs d' e (Nat.le_of_succ_le_succ hxs) hys
              have hm : univarNatMul (a :: a' :: as') bs =
                  univarNatAdd (univarNatScale a bs) (0 :: univarNatMul (a' :: as') bs) := rfl
              rw [hm]
              have hadd := univarNatAdd_length_le (univarNatScale a bs) (0 :: univarNatMul (a' :: as') bs)
              have hs : (univarNatScale a bs).length = bs.length := by simp only [univarNatScale, List.length_map]
              simp only [List.length_cons, hs] at hadd
              omega

/-- Explicit nonnegative-coefficient Toda polynomial modulo `M` (`coeffs < M`, degree `≤ 3 ^ t`). -/
def modAmpUnivar (M : Nat) : Nat → List Nat
  | 0 => [0, 1 % M]
  | t + 1 =>
      let q := modAmpUnivar M t
      let q2 := univarNatMul q q
      let q3 := univarNatMul q2 q
      univarNatMod M (univarNatAdd (univarNatScale (3 % M) q2)
        (univarNatScale ((M - 2 % M) % M) q3))

/-- Every coefficient of the univariate modulus-amplifying polynomial `modAmpUnivar M t` is strictly less than `M`. -/
theorem modAmpUnivar_coeffs_lt {M : Nat} (hM : 0 < M) (t : Nat) :
    ∀ c ∈ modAmpUnivar M t, c < M := by
  intro c hc
  cases t with
  | zero =>
      simp only [modAmpUnivar, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hM
      · exact Nat.mod_lt _ hM
  | succ t =>
      simp only [modAmpUnivar, univarNatMod, List.mem_map] at hc
      obtain ⟨_, _, rfl⟩ := hc
      exact Nat.mod_lt _ hM

/-- Degree/length bound: `modAmpUnivar M t` has at most `3 ^ t + 1` coefficients (degree `≤ 3 ^ t`). -/
theorem modAmpUnivar_length_le (M : Nat) : ∀ t : Nat, (modAmpUnivar M t).length ≤ 3 ^ t + 1
  | 0 => by simp only [modAmpUnivar, List.length_cons, List.length_nil, Nat.pow_zero]; exact Nat.le_refl 2
  | t + 1 => by
      have ih := modAmpUnivar_length_le M t
      let q := modAmpUnivar M t
      let q2 := univarNatMul q q
      let q3 := univarNatMul q2 q
      have hq2 : q2.length ≤ 2 * 3 ^ t + 1 :=
        (univarNatMul_length_le q q (3 ^ t) (3 ^ t) ih ih).trans (by rw [Nat.two_mul])
      have hq3 : q3.length ≤ 3 * 3 ^ t + 1 :=
        (univarNatMul_length_le q2 q (2 * 3 ^ t) (3 ^ t) hq2 ih).trans (by rw [← Nat.succ_mul 2])
      have hadd := univarNatAdd_length_le (univarNatScale (3 % M) q2)
        (univarNatScale ((M - 2 % M) % M) q3)
      simp only [univarNatScale, List.length_map] at hadd
      simp only [modAmpUnivar, univarNatMod, List.length_map]
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ t) 3]
      exact Nat.le_trans hadd (Nat.max_le.mpr
        ⟨Nat.le_trans hq2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ 2)) 1), hq3⟩)

/-- Nonnegative `Nat` modulus-amplifying polynomial `modAmpNat m k y` modulo `m ^ k`. -/
def modAmpNat (m k y : Nat) : Nat :=
  evalUnivarNat (modAmpUnivar (m ^ k) k) y

private theorem int_dvd_mod_sub_self (a : Int) (M : Nat) : (M : Int) ∣ (a % (M : Int) - a) := by
  refine ⟨-(a / (M : Int)), ?_⟩
  rw [Int.emod_def, Int.mul_neg]
  omega

private theorem int_dvd_of_nat_mod_eq {a : Nat} {b : Int} {M : Nat}
    (h : (M : Int) ∣ ((a : Int) - b)) : (M : Int) ∣ (((a % M : Nat) : Int) - b) := by
  have hm : ((a % M : Nat) : Int) = (a : Int) % (M : Int) := by
    rw [Int.natCast_emod]
  rw [hm]
  have h1 := int_dvd_mod_sub_self (a : Int) M
  have h2 := Int.dvd_add h1 h
  rwa [show ((a : Int) % (M : Int) - (a : Int)) + ((a : Int) - b) = (a : Int) % (M : Int) - b from by clear * -; omega] at h2

private theorem dvd_pow_sub_pow {M : Int} {a b : Int} (hab : M ∣ a - b) :
    ∀ k : Nat, M ∣ a ^ k - b ^ k
  | 0 => by simp only [Int.pow_zero, Int.sub_self, Int.dvd_zero]
  | k + 1 => by
      have hident : a ^ (k + 1) - b ^ (k + 1) = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by
        rw [Int.pow_succ, Int.pow_succ, Int.sub_mul, Int.mul_sub, Int.mul_comm (a ^ k) a,
          Int.mul_comm (b ^ k) b]
        clear * -; omega
      rw [hident]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_left hab) (Int.dvd_mul_of_dvd_right (dvd_pow_sub_pow hab k))

/-- Modulo `M`, evaluating the `Nat` polynomial `modAmpUnivar M t` agrees with the integer Toda polynomial `modAmpInt t y`. -/
theorem evalUnivarNat_modAmpUnivar_congr {M : Nat} (hM : 0 < M) (t y : Nat) :
    (M : Int) ∣ ((evalUnivarNat (modAmpUnivar M t) y : Int) - modAmpInt t (y : Int)) := by
  induction t with
  | zero =>
      simp only [modAmpUnivar, evalUnivarNat, Nat.mul_zero, Nat.add_zero, Nat.zero_add, modAmpInt]
      have h1 : (((y * (1 % M) : Nat) : Int) - (y : Int)) = (y : Int) * (((1 % M : Nat) : Int) - 1) := by
        rw [Int.natCast_mul, Int.mul_sub, Int.mul_one]
      rw [h1]
      exact Int.dvd_mul_of_dvd_right (int_dvd_of_nat_mod_eq (by rw [Int.natCast_one, Int.sub_self]; exact Int.dvd_zero _))
  | succ t ih =>
      let q := modAmpUnivar M t
      let qv := evalUnivarNat q y
      let iv := modAmpInt t (y : Int)
      let rhs := (3 % M) * (qv * qv) + ((M - 2 % M) % M) * (qv * qv * qv)
      have hstep_mod : (evalUnivarNat (modAmpUnivar M (t + 1)) y) % M = rhs % M := by
        simp only [modAmpUnivar, evalUnivarNat_univarNatMod, evalUnivarNat_univarNatAdd,
          evalUnivarNat_univarNatScale, evalUnivarNat_univarNatMul]; rfl
      have hdvd_mod : (M : Int) ∣ ((evalUnivarNat (modAmpUnivar M (t + 1)) y : Int) - (rhs : Int)) := by
        have hm1 : (evalUnivarNat (modAmpUnivar M (t + 1)) y : Int) % (M : Int) = (rhs : Int) % (M : Int) := by
          rw [← Int.natCast_emod, ← Int.natCast_emod, hstep_mod]
        have ha := int_dvd_mod_sub_self (evalUnivarNat (modAmpUnivar M (t + 1)) y : Int) M
        have hb := int_dvd_mod_sub_self (rhs : Int) M
        rw [hm1] at ha
        have hsub := Int.dvd_sub hb ha
        rwa [show ((rhs : Int) % (M : Int) - (rhs : Int)) -
            ((rhs : Int) % (M : Int) - (evalUnivarNat (modAmpUnivar M (t + 1)) y : Int)) =
            (evalUnivarNat (modAmpUnivar M (t + 1)) y : Int) - (rhs : Int) from by clear * -; omega] at hsub
      have hdvd_3 : (M : Int) ∣ (((3 % M : Nat) : Int) - 3) :=
        int_dvd_of_nat_mod_eq (a := 3) (b := 3)
          (by rw [show ((3 : Nat) : Int) = 3 from rfl, Int.sub_self]; exact Int.dvd_zero _)
      have hdvd_2 : (M : Int) ∣ ((((M - 2 % M) % M : Nat) : Int) + 2) := by
        have hd0 : (M : Int) ∣ (((M - 2 % M : Nat) : Int) - (-2 : Int)) := by
          rw [Int.ofNat_sub (Nat.le_of_lt (Nat.mod_lt 2 hM)),
            show ((2 % M : Nat) : Int) = (2 : Int) % (M : Int) from by rw [Int.natCast_emod]; rfl]
          have hsub := Int.dvd_sub (Int.dvd_refl (M : Int)) (int_dvd_mod_sub_self 2 M)
          rwa [show (M : Int) - ((2 : Int) % (M : Int) - 2) = (M : Int) - (2 : Int) % (M : Int) - (-2 : Int) from by clear * -; omega] at hsub
        simpa only [Int.sub_neg] using int_dvd_of_nat_mod_eq (a := M - 2 % M) (b := -2) hd0
      have hdvd_toda_q : (M : Int) ∣ ((rhs : Int) - todaStepInt (qv : Int)) := by
        have heq : (rhs : Int) - todaStepInt (qv : Int) =
            (((3 % M : Nat) : Int) - 3) * ((qv : Int) * (qv : Int)) +
            ((((M - 2 % M) % M : Nat) : Int) + 2) * ((qv : Int) * (qv : Int) * (qv : Int)) := by
          simp only [rhs, todaStepInt, Int.natCast_add, Int.natCast_mul]
          rw [Int.mul_sub, Int.mul_comm ((qv : Int) * (qv : Int)) 3,
            Int.mul_left_comm ((qv : Int) * (qv : Int)) 2 (qv : Int),
            Int.sub_mul, Int.add_mul]
          clear * -; omega
        rw [heq]
        exact Int.dvd_add (Int.dvd_mul_of_dvd_left hdvd_3) (Int.dvd_mul_of_dvd_left hdvd_2)
      have hdvd_step : (M : Int) ∣ (todaStepInt (qv : Int) - todaStepInt iv) := by
        have hts : ∀ z : Int, todaStepInt z = 3 * z ^ 2 - 2 * z ^ 3 := fun z => by
          unfold todaStepInt
          have hp2 : z ^ 2 = z * z := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
          have hp3 : z ^ 3 = z * z * z := by rw [Int.pow_succ, hp2]
          rw [hp2, hp3, Int.mul_sub, Int.mul_comm (z * z) 3, Int.mul_left_comm (z * z) 2 z]
        rw [hts (qv : Int), hts iv,
          show 3 * (qv : Int) ^ 2 - 2 * (qv : Int) ^ 3 - (3 * iv ^ 2 - 2 * iv ^ 3) =
            3 * ((qv : Int) ^ 2 - iv ^ 2) - 2 * ((qv : Int) ^ 3 - iv ^ 3) by
              rw [Int.mul_sub, Int.mul_sub]; clear * -; omega]
        exact Int.dvd_sub (Int.dvd_mul_of_dvd_right (dvd_pow_sub_pow ih 2))
          (Int.dvd_mul_of_dvd_right (dvd_pow_sub_pow ih 3))
      have htot := Int.dvd_add hdvd_mod (Int.dvd_add hdvd_toda_q hdvd_step)
      simpa only [modAmpInt] using by
        rwa [show ((evalUnivarNat (modAmpUnivar M (t + 1)) y : Int) - (rhs : Int)) +
            (((rhs : Int) - todaStepInt (qv : Int)) + (todaStepInt (qv : Int) - todaStepInt iv)) =
            (evalUnivarNat (modAmpUnivar M (t + 1)) y : Int) - todaStepInt iv from by clear * -; omega] at htot

private theorem int_dvd_sub_one_of_mod_eq_one {m y : Nat} (hm : 0 < m) (h : y % m = 1 % m) :
    (m : Int) ∣ ((y : Int) - 1) := by
  cases m with
  | zero => omega
  | succ m' =>
      cases m' with
      | zero => exact Int.one_dvd _
      | succ m'' =>
          have h1 : 1 % (m'' + 2) = 1 := Nat.mod_eq_of_lt (by omega)
          rw [show m'' + 1 + 1 = m'' + 2 from rfl] at h ⊢
          rw [h1] at h
          refine ⟨(y / (m'' + 2) : Nat), ?_⟩
          have hdiv := Nat.div_add_mod y (m'' + 2)
          rw [h] at hdiv
          have hdiv_int : (((m'' + 2) * (y / (m'' + 2)) + 1 : Nat) : Int) = (y : Int) :=
            congrArg Int.ofNat hdiv
          rw [Int.natCast_add, Int.natCast_mul] at hdiv_int
          exact Int.sub_eq_iff_eq_add.mpr hdiv_int.symm

private theorem nat_mod_eq_of_int_dvd_sub {M a b : Nat}
    (hd : (M : Int) ∣ ((a : Int) - (b : Int))) : a % M = b % M := by
  obtain ⟨q, hq⟩ := hd
  have ha : (a : Int) = (b : Int) + (M : Int) * q := by omega
  have hmod : (a : Int) % (M : Int) = (b : Int) % (M : Int) := by
    rw [ha, Int.add_mul_emod_self_left]
  rw [← Int.natCast_emod, ← Int.natCast_emod] at hmod
  exact Int.ofNat.inj hmod

/-- Modulus-amplification specification for `modAmpUnivar`: lifts congruence mod `m` (to `0` or `1`) up to congruence mod `m ^ k` whenever `k ≤ 2 ^ t`. -/
theorem modAmpUnivar_spec {m k t y : Nat} (hm : 0 < m) (hk : k ≤ 2 ^ t) :
    (y % m = 0 → evalUnivarNat (modAmpUnivar (m ^ k) t) y % m ^ k = 0) ∧
    (y % m = 1 % m → evalUnivarNat (modAmpUnivar (m ^ k) t) y % m ^ k = 1 % m ^ k) := by
  have hMk : 0 < m ^ k := Nat.pow_pos hm
  have hcongr := evalUnivarNat_modAmpUnivar_congr hMk t y
  constructor
  · intro hy0
    have hy_dvd : (m : Int) ∣ (y : Int) := by
      refine ⟨(y / m : Nat), ?_⟩
      have hdiv := Nat.div_add_mod y m
      rw [hy0, Nat.add_zero] at hdiv
      clear * - hdiv; omega
    have hamp : (m : Int) ^ 2 ^ t ∣ modAmpInt t (y : Int) := modAmpInt_zero_mod t m (y : Int) hy_dvd
    have hpow : (m : Int) ^ k ∣ modAmpInt t (y : Int) :=
      Int.dvd_trans (int_pow_dvd_of_le (m : Int) hk) hamp
    have hpow' : ((m ^ k : Nat) : Int) ∣ modAmpInt t (y : Int) := by
      rwa [Int.natCast_pow]
    have hd_ev : ((m ^ k : Nat) : Int) ∣ ((evalUnivarNat (modAmpUnivar (m ^ k) t) y : Int) - (0 : Nat)) := by
      rw [show ((0 : Nat) : Int) = 0 from rfl, Int.sub_zero]
      have hsum := Int.dvd_add hcongr hpow'
      rwa [show ((evalUnivarNat (modAmpUnivar (m ^ k) t) y : Int) - modAmpInt t (y : Int)) +
          modAmpInt t (y : Int) = (evalUnivarNat (modAmpUnivar (m ^ k) t) y : Int) from by clear * -; omega] at hsum
    exact (nat_mod_eq_of_int_dvd_sub hd_ev).trans (Nat.zero_mod _)
  · intro hy1
    have hy_dvd : (m : Int) ∣ ((y : Int) - 1) := int_dvd_sub_one_of_mod_eq_one hm hy1
    have hamp : (m : Int) ^ 2 ^ t ∣ (modAmpInt t (y : Int) - 1) :=
      modAmpInt_one_mod t m (y : Int) hy_dvd
    have hpow : (m : Int) ^ k ∣ (modAmpInt t (y : Int) - 1) :=
      Int.dvd_trans (int_pow_dvd_of_le (m : Int) hk) hamp
    have hpow' : ((m ^ k : Nat) : Int) ∣ (modAmpInt t (y : Int) - ((1 : Nat) : Int)) := by
      rwa [Int.natCast_pow]
    have hd_ev : ((m ^ k : Nat) : Int) ∣ ((evalUnivarNat (modAmpUnivar (m ^ k) t) y : Int) - ((1 : Nat) : Int)) := by
      have hsum := Int.dvd_add hcongr hpow'
      rwa [show ((evalUnivarNat (modAmpUnivar (m ^ k) t) y : Int) - modAmpInt t (y : Int)) +
          (modAmpInt t (y : Int) - ((1 : Nat) : Int)) =
          (evalUnivarNat (modAmpUnivar (m ^ k) t) y : Int) - ((1 : Nat) : Int) from by clear * -; omega] at hsum
    exact nat_mod_eq_of_int_dvd_sub hd_ev

/-- Modulus-amplification specification for the closed-form `Nat` wrapper `modAmpNat m k`. -/
theorem modAmpNat_spec {m k y : Nat} (hm : 0 < m) :
    (y % m = 0 → modAmpNat m k y % m ^ k = 0) ∧
    (y % m = 1 % m → modAmpNat m k y % m ^ k = 1 % m ^ k) :=
  modAmpUnivar_spec hm (Nat.le_of_lt (lt_two_pow_self k))

/-! ### `ACC0Circuit m` Formalization & Shattering `E8c`'s Degree-`n` Wall at `SYM⁺` Degree `1` -/

/-- Gates of an `ACC^0[m]` circuit: constants, inputs, `NOT`, unbounded fan-in `AND`/`OR`/`MOD_m`. -/
inductive ACC0GateOp where
  | const (b : Bool)
  | input (idx : Nat)
  | neg (src : Nat)
  | andGate (srcs : List Nat)
  | orGate (srcs : List Nat)
  | modGate (srcs : List Nat)
  deriving DecidableEq, Repr

/-- Constant-depth unbounded fan-in `ACC^0[m]` circuit over `{AND, OR, NOT, MOD_m}`. -/
structure ACC0Circuit (m : Nat) where
  varCount : Nat
  gates : List ACC0GateOp
  output : Nat
  deriving DecidableEq, Repr

/-- Evaluates a single `ACC0GateOp` (`const`, `input`, `neg`, `andGate`, `orGate`, or `modGate` modulo `m`) using input `x` and prior gate values `prev`. -/
def ACC0GateOp.eval (m : Nat) (x : Word) (prev : List Bool) : ACC0GateOp → Bool
  | .const b => b
  | .input idx => OracleCircuit.lookup x idx
  | .neg s => !(OracleCircuit.lookup prev s)
  | .andGate srcs => srcs.all (OracleCircuit.lookup prev)
  | .orGate srcs => srcs.any (OracleCircuit.lookup prev)
  | .modGate srcs => decide ((srcs.filter (OracleCircuit.lookup prev)).length % m ≠ 0)

/-- Sequentially evaluates the gate list `gs` of an `ACC0Circuit m` on input `x`, accumulating all gate outputs. -/
def acc0EvalGates (m : Nat) (x : Word) (gs : List ACC0GateOp) (prev : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.eval m x acc]) prev

/-- Evaluates `ACC0Circuit m` `C` on input word `x` by reading wire `C.output`. -/
def ACC0Circuit.eval {m : Nat} (C : ACC0Circuit m) (x : Word) : Bool :=
  OracleCircuit.lookup (acc0EvalGates m x C.gates []) C.output

/-- Checks that all input indices (`< vc`) and predecessor gate references (`< prev`) of an `ACC0GateOp` are in bounds. -/
def ACC0GateOp.valid (vc prev : Nat) : ACC0GateOp → Bool
  | .const _ => true
  | .input idx => decide (idx < vc)
  | .neg s => decide (s < prev)
  | .andGate srcs | .orGate srcs | .modGate srcs => srcs.all (fun s => decide (s < prev))

/-- Well-formedness predicate for `ACC0Circuit m`: output wire is in range and every gate references only valid inputs and earlier gates. -/
def ACC0Circuit.WellFormed {m : Nat} (C : ACC0Circuit m) : Prop :=
  C.output < C.gates.length ∧
  ∀ i : Fin C.gates.length, (C.gates[i.val]).valid C.varCount i.val = true

/-- Computes the gate depth of a single `ACC0GateOp` given the list `ds` of predecessor depths. -/
def acc0GateDepth (ds : List Nat) : ACC0GateOp → Nat
  | .const _ | .input _ => 0
  | .neg s => ds.getD s 0
  | .andGate srcs | .orGate srcs | .modGate srcs =>
      1 + srcs.foldl (fun acc s => max acc (ds.getD s 0)) 0

/-- Computes the list of depths for all gates in `gs` in topological order. -/
def acc0Depths (gs : List ACC0GateOp) : List Nat :=
  gs.foldl (fun ds g => ds ++ [acc0GateDepth ds g]) []

/-- Maximum depth across all gates of `ACC0Circuit m` `C`. -/
def ACC0Circuit.depth {m : Nat} (C : ACC0Circuit m) : Nat :=
  (acc0Depths C.gates).foldl max 0

/-- Embeds an `AC0GateOp` into `ACC0GateOp` without introducing modular gates. -/
def ac0GateToACC0 : AC0GateOp → ACC0GateOp
  | .const b => .const b
  | .input idx => .input idx
  | .neg s => .neg s
  | .andGate srcs => .andGate srcs
  | .orGate srcs => .orGate srcs
  | .mod3 srcs => .modGate srcs

/-- Embeds an `AC0Circuit` into `ACC0Circuit 3` preserving structure and gate count. -/
def ac0ToACC0 (C : AC0Circuit) : ACC0Circuit 3 :=
  { varCount := C.varCount, gates := C.gates.map ac0GateToACC0, output := C.output }

private theorem ac0EvalGates_to_acc0 (x : Word) :
    ∀ (gs : List AC0GateOp) (prev : List Bool),
      acc0EvalGates 3 x (gs.map ac0GateToACC0) prev = ac0EvalGates x gs prev
  | [], _ => rfl
  | g :: gs, prev => by
      have hg : (ac0GateToACC0 g).eval 3 x prev = g.eval x prev := by
        cases g <;> rfl
      simp only [acc0EvalGates, ac0EvalGates, List.map_cons, List.foldl_cons, hg]
      exact ac0EvalGates_to_acc0 x gs (prev ++ [g.eval x prev])

private theorem ac0Depths_to_acc0 :
    ∀ (gs : List AC0GateOp) (ds : List Nat),
      (gs.map ac0GateToACC0).foldl (fun d g => d ++ [acc0GateDepth d g]) ds =
        gs.foldl (fun d g => d ++ [ac0GateDepth d g]) ds
  | [], _ => rfl
  | g :: gs, ds => by
      have hg : acc0GateDepth ds (ac0GateToACC0 g) = ac0GateDepth ds g := by
        cases g <;> rfl
      simp only [List.map_cons, List.foldl_cons, hg]
      exact ac0Depths_to_acc0 gs (ds ++ [ac0GateDepth ds g])

/-- Embedding correctness for `ac0ToACC0`: preserves semantics on every input, well-formedness, and exact depth. -/
theorem ac0ToACC0_spec (C : AC0Circuit) :
    (∀ x, (ac0ToACC0 C).eval x = C.eval x) ∧
    (C.WellFormed → (ac0ToACC0 C).WellFormed) ∧
    (ac0ToACC0 C).depth = C.depth := by
  refine ⟨fun x => ?_, fun ⟨hout, hwf⟩ => ?_, ?_⟩
  · unfold ACC0Circuit.eval AC0Circuit.eval ac0ToACC0
    rw [ac0EvalGates_to_acc0]
  · refine ⟨by simp only [ac0ToACC0, List.length_map]; exact hout, fun i => ?_⟩
    have hi : i.val < C.gates.length :=
      List.length_map ac0GateToACC0 ▸ (i.isLt : i.val < (C.gates.map ac0GateToACC0).length)
    have hvi := hwf ⟨i.val, hi⟩
    simp only [ac0ToACC0, List.getElem_map]
    cases hgate : C.gates[i.val] <;>
      simp only [hgate, ac0GateToACC0, AC0GateOp.valid, ACC0GateOp.valid] at hvi ⊢ <;> exact hvi
  · unfold ACC0Circuit.depth AC0Circuit.depth acc0Depths ac0Depths ac0ToACC0
    rw [ac0Depths_to_acc0]

/-- `MOD_m` Boolean function on `n`-bit mask (`popcount % m ≠ 0`). -/
def modM (m n mask : Nat) : Bool :=
  decide (popcount n mask % m ≠ 0)

/-- Bitmask selecting MSB-first variable `i < n` (`2 ^ (n - 1 - i)`). -/
def varMask (n i : Nat) : Nat :=
  2 ^ (n - 1 - i)

private theorem varMask_lt {n i : Nat} (hi : i < n) : varMask n i < 2 ^ n :=
  two_pow_lt_nat (by show n - 1 - i < n; omega)

private theorem monomialMask_zero : ∀ (n mask : Nat), monomialMask n 0 mask = true
  | 0, _ => rfl
  | n + 1, mask => by
      have hge : ¬(2 ^ n ≤ 0) := by have := @Nat.one_le_two_pow n; omega
      simp only [monomialMask, decide_eq_false hge, Bool.not_false, Bool.true_or, Bool.true_and,
        Nat.zero_mod, monomialMask_zero n]

private theorem monomialMask_lt_pow {n s mask : Nat} (hs : s < 2 ^ n) :
    monomialMask (n + 1) s mask = monomialMask n s (mask % 2 ^ n) := by
  have hnot : ¬(2 ^ n ≤ s) := Nat.not_le.mpr hs
  simp only [monomialMask, decide_eq_false hnot, Bool.not_false, Bool.true_or, Bool.true_and,
    Nat.mod_eq_of_lt hs]

/-- Reading bit `i < n` of `maskToWord n mask` equals the degree-1 monomial evaluation `monomialMask n (varMask n i) mask`. -/
theorem lookup_maskToWord : ∀ (n i mask : Nat), i < n →
    OracleCircuit.lookup (maskToWord n mask) i = monomialMask n (varMask n i) mask
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, 0, mask, _ => by
      have hsub : 2 ^ n % 2 ^ n = 0 := Nat.mod_self _
      simp only [varMask, Nat.add_sub_cancel, Nat.sub_zero, maskToWord, OracleCircuit.lookup,
        List.getElem?_cons_zero, Option.getD_some, monomialMask,
        decide_eq_true (Nat.le_refl (2 ^ n)), Bool.not_true,
        Bool.false_or, hsub, monomialMask_zero, Bool.and_true]
  | n + 1, i + 1, mask, hi => by
      have hi' : i < n := Nat.lt_of_succ_lt_succ hi
      have hvar : varMask (n + 1) (i + 1) = varMask n i := by
        unfold varMask; congr 1; omega
      rw [hvar, monomialMask_lt_pow (varMask_lt hi')]
      simp only [maskToWord, OracleCircuit.lookup, List.getElem?_cons_succ]
      exact lookup_maskToWord n i (mask % 2 ^ n) hi'

private theorem popcount_varMask : ∀ (n i : Nat), i < n → popcount n (varMask n i) = 1
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, 0, _ => by
      simp only [varMask, Nat.add_sub_cancel, Nat.sub_zero, popcount, Nat.le_refl, ↓reduceIte,
        Nat.mod_self, popcount_zero]
  | n + 1, i + 1, hi => by
      have hi' : i < n := Nat.lt_of_succ_lt_succ hi
      have hvar : varMask (n + 1) (i + 1) = varMask n i := by
        unfold varMask; congr 1; omega
      rw [hvar, popcount_lt_pow (varMask_lt hi')]
      exact popcount_varMask n i hi'

/-- Degree-1 linear sum `x₀ + x₁ + ⋯ + x_{n-1}` as `n` unit-weight `SymTerm`s. -/
def linearUnitTerms (n : Nat) : List SymTerm :=
  (List.range n).map (fun i => ⟨1, varMask n i⟩)

/-- `linearUnitTerms n` contains exactly `n` degree-1 unit-weight monomials. -/
theorem linearUnitTerms_length (n : Nat) : (linearUnitTerms n).length = n := by
  simp only [linearUnitTerms, List.length_map, List.length_range]

private theorem linearUnitTerms_succ (n : Nat) :
    linearUnitTerms (n + 1) = ⟨1, 2 ^ n⟩ :: linearUnitTerms n := by
  simp only [linearUnitTerms, List.range_succ_eq_map, List.map_cons, List.map_map,
    Function.comp_def, varMask, Nat.add_sub_cancel, Nat.sub_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  congr 1; congr 1; omega

/-- Every term in `linearUnitTerms n` has mask `< 2 ^ n`, degree `≤ 1`, and weight `≤ 1`. -/
theorem linearUnitTerms_wf (n : Nat) :
    ∀ t ∈ linearUnitTerms n, t.mask < 2 ^ n ∧ popcount n t.mask ≤ 1 ∧ t.weight ≤ 1 := by
  intro t ht
  simp only [linearUnitTerms, List.mem_map, List.mem_range] at ht
  obtain ⟨i, hi, rfl⟩ := ht
  exact ⟨varMask_lt hi, by rw [popcount_varMask n i hi], Nat.le_refl 1⟩

/-- Evaluating `linearUnitTerms n` at `mask` yields the Hamming weight `popcount n mask`. -/
theorem evalTermSumMask_linearUnitTerms : ∀ (n mask : Nat),
    evalTermSumMask n (linearUnitTerms n) mask = popcount n mask
  | 0, _ => rfl
  | n + 1, mask => by
      rw [linearUnitTerms_succ, evalTermSumMask_cons]
      have hhead : monomialMask (n + 1) (2 ^ n) mask = decide (2 ^ n ≤ mask) := by
        simp only [monomialMask, decide_eq_true (Nat.le_refl (2 ^ n)), Bool.not_true,
          Bool.false_or, Nat.mod_self, monomialMask_zero, Bool.and_true]
      have htail : evalTermSumMask (n + 1) (linearUnitTerms n) mask =
          evalTermSumMask n (linearUnitTerms n) (mask % 2 ^ n) := by
        have hcongr : ∀ ts : List SymTerm, (∀ t ∈ ts, t.mask < 2 ^ n) →
            evalTermSumMask (n + 1) ts mask = evalTermSumMask n ts (mask % 2 ^ n) := by
          intro ts hts
          induction ts with
          | nil => rfl
          | cons t ts ih =>
              simp only [evalTermSumMask_cons,
                monomialMask_lt_pow (hts t (List.mem_cons_self ..)),
                ih (fun u hu => hts u (List.mem_cons_of_mem _ hu))]
        exact hcongr (linearUnitTerms n) (fun t ht => (linearUnitTerms_wf n t ht).1)
      rw [hhead, htail, evalTermSumMask_linearUnitTerms n (mask % 2 ^ n), popcount]
      if h : 2 ^ n ≤ mask then
        simp only [h, decide_true, ↓reduceIte]
      else
        simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

private theorem popcount_eq_n_iff : ∀ (n mask : Nat), mask < 2 ^ n →
    (popcount n mask = n ↔ mask = 2 ^ n - 1)
  | 0, mask, hm => by
      have hm0 : mask = 0 := Nat.lt_one_iff.mp (Nat.pow_zero 2 ▸ hm)
      subst hm0; simp only [popcount, Nat.pow_zero, Nat.sub_self]
  | n + 1, mask, hm => by
      have hpow : 0 < 2 ^ n := Nat.one_le_two_pow
      have hge_sub : 2 ^ n ≤ 2 ^ (n + 1) - 1 := by
        rw [Nat.pow_succ, Nat.mul_two]
        exact Nat.le_sub_one_of_lt (Nat.lt_add_of_pos_right hpow)
      if hlt : mask < 2 ^ n then
        have hnot : ¬(2 ^ n ≤ mask) := Nat.not_le.mpr hlt
        have hp := popcount_le n (mask % 2 ^ n)
        simp only [popcount, hnot, ↓reduceIte, Nat.zero_add]
        constructor
        · intro h
          rw [h] at hp
          exact absurd hp (Nat.not_le_of_gt (Nat.lt_succ_self n))
        · intro h
          rw [h] at hlt
          exact absurd hge_sub (Nat.not_le_of_gt hlt)
      else
        have hge : 2 ^ n ≤ mask := Nat.le_of_not_lt hlt
        obtain ⟨hr, hmod⟩ := split_two_pow_succ hm hge
        have ih := popcount_eq_n_iff n (mask - 2 ^ n) hr
        simp only [popcount, hge, ↓reduceIte, hmod]
        have hsub_pow : 2 ^ (n + 1) - 1 - 2 ^ n = 2 ^ n - 1 := by
          rw [Nat.pow_succ, Nat.mul_two, Nat.sub_right_comm, Nat.add_sub_cancel]
        have hadd_pow : 2 ^ n + (2 ^ n - 1) = 2 ^ (n + 1) - 1 := by
          rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_sub_assoc hpow]
        constructor
        · intro h
          rw [Nat.add_comm 1] at h
          have h1 : popcount n (mask - 2 ^ n) = n := Nat.add_right_cancel h
          have h2 := ih.mp h1
          rw [← Nat.add_sub_of_le hge, h2, hadd_pow]
        · intro h
          have h2 : mask - 2 ^ n = 2 ^ n - 1 := by rw [h, hsub_pow]
          rw [Nat.add_comm 1, ih.mpr h2]

private theorem popcount_ne_zero_iff : ∀ (n mask : Nat), mask < 2 ^ n →
    (popcount n mask ≠ 0 ↔ mask ≠ 0)
  | 0, mask, hm => by
      have hm0 : mask = 0 := by omega
      subst hm0; simp only [popcount]
  | n + 1, mask, hm => by
      if hlt : mask < 2 ^ n then
        rw [popcount_lt_pow hlt]
        exact popcount_ne_zero_iff n mask hlt
      else
        have hge : 2 ^ n ≤ mask := Nat.le_of_not_lt hlt
        have hpos : 0 < 2 ^ n := Nat.one_le_two_pow
        simp only [popcount, hge, ↓reduceIte]
        constructor <;> intro _ <;> omega

/-- Exact degree-1 `SYM⁺` circuit for `AND_n` (contrasting with `F_2` degree `n` in `E8c`). -/
def andAllSymPlus (n : Nat) : SymPlusCircuit n where
  symGate s := decide (s = n)
  terms := linearUnitTerms n
  deg := 1
  weightBound := 1
  terms_wf := linearUnitTerms_wf n

/-- Exact degree-1 `SYM⁺` circuit for `OR_n` (contrasting with `F_2` degree `n` in `E8c`). -/
def orAllSymPlus (n : Nat) : SymPlusCircuit n where
  symGate s := decide (s ≠ 0)
  terms := linearUnitTerms n
  deg := 1
  weightBound := 1
  terms_wf := linearUnitTerms_wf n

/-- Exact degree-1 `SYM⁺` circuit for `MOD_m` on `n` bits. -/
def modMSymPlus (m n : Nat) : SymPlusCircuit n where
  symGate s := decide (s % m ≠ 0)
  terms := linearUnitTerms n
  deg := 1
  weightBound := 1
  terms_wf := linearUnitTerms_wf n

/-- **Shattering `E8c`'s Degree-`n` Wall (`andAll_in_symPlus_deg1`):**
Exact $\mathbb{F}_2$ polynomials require degree `n` for `andAll n` (`E8c`: `andAll_unique_degree_n`),
yet `andAllSymPlus n` computes `andAll n` identically in `SYM⁺` at **degree `1`**, `n` monomials, weight `1`. -/
theorem andAll_in_symPlus_deg1 (n : Nat) :
    (andAllSymPlus n).deg = 1 ∧ (andAllSymPlus n).terms.length = n ∧
    (andAllSymPlus n).weightBound = 1 ∧
    (∀ mask < 2 ^ n, (andAllSymPlus n).evalMask mask = andAll n mask) ∧
    (∀ p : F2Poly n, (∀ mask < 2 ^ n, p.eval mask = andAll n mask) →
      1 ≤ n → ¬HasDegreeAtMost n (n - 1) p.coeffs) := by
  refine ⟨rfl, linearUnitTerms_length n, rfl, ?_, ?_⟩
  · intro mask hm
    simp only [SymPlusCircuit.evalMask, SymPlusCircuit.evalPolyMask, andAllSymPlus,
      evalTermSumMask_linearUnitTerms, andAll]
    if h : mask = 2 ^ n - 1 then
      have hp : popcount n mask = n := (popcount_eq_n_iff n mask hm).mpr h
      rw [decide_eq_true hp, decide_eq_true h]
    else
      have hp : popcount n mask ≠ n := fun hpe => h ((popcount_eq_n_iff n mask hm).mp hpe)
      rw [decide_eq_false hp, decide_eq_false h]
  · intro p hp hn
    exact (andAll_unique_degree_n n p hp).2.2.2 hn

/-- **Shattering `E8c`'s Degree-`n` Wall (`orAll_in_symPlus_deg1`):**
Exact $\mathbb{F}_2$ polynomials require degree `n` for `orAll n` (`E8c`: `orAll_unique_degree_n`),
yet `orAllSymPlus n` computes `orAll n` identically in `SYM⁺` at **degree `1`**, `n` monomials, weight `1`. -/
theorem orAll_in_symPlus_deg1 (n : Nat) :
    (orAllSymPlus n).deg = 1 ∧ (orAllSymPlus n).terms.length = n ∧
    (orAllSymPlus n).weightBound = 1 ∧
    (∀ mask < 2 ^ n, (orAllSymPlus n).evalMask mask = orAll n mask) ∧
    (∀ p : F2Poly n, (∀ mask < 2 ^ n, p.eval mask = orAll n mask) →
      1 ≤ n → ¬HasDegreeAtMost n (n - 1) p.coeffs) := by
  refine ⟨rfl, linearUnitTerms_length n, rfl, ?_, ?_⟩
  · intro mask hm
    simp only [SymPlusCircuit.evalMask, SymPlusCircuit.evalPolyMask, orAllSymPlus,
      evalTermSumMask_linearUnitTerms, orAll]
    if h : mask = 0 then
      have hp : popcount n mask = 0 := by
        cases hc : popcount n mask with
        | zero => rfl
        | succ _ => exact False.elim ((popcount_ne_zero_iff n mask hm).mp (by rw [hc]; exact Nat.succ_ne_zero _) h)
      rw [decide_eq_false (by clear * - hp; omega), decide_eq_false (fun hne => hne h)]
    else
      have hp : popcount n mask ≠ 0 := (popcount_ne_zero_iff n mask hm).mpr h
      rw [decide_eq_true hp, decide_eq_true h]
  · intro p hp hn
    exact ((orAll_unique_degree_n n p hp).2 hn).2

/-- Exact degree-1 `SYM⁺` realization of `MOD_m` (`modM_in_symPlus_deg1`). -/
theorem modM_in_symPlus_deg1 (m n : Nat) :
    (modMSymPlus m n).deg = 1 ∧ (modMSymPlus m n).terms.length = n ∧
    (modMSymPlus m n).weightBound = 1 ∧
    ∀ mask < 2 ^ n, (modMSymPlus m n).evalMask mask = modM m n mask :=
  ⟨rfl, linearUnitTerms_length n, rfl, fun mask _ => by
    simp only [SymPlusCircuit.evalMask, SymPlusCircuit.evalPolyMask, modMSymPlus,
      evalTermSumMask_linearUnitTerms, modM]⟩

/-! ### Choice-Free Multilinear `Nat` Polynomial Algebra & `MOD_m`/`AND`/`OR` `SYM⁺` Compilation -/

/-- Recursive `n`-bit mask union matching `monomialMask` and `popcount` directly (no `Nat.lor` needed). -/
def maskUnion : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b =>
      (if 2 ^ n ≤ a || 2 ^ n ≤ b then 2 ^ n else 0) + maskUnion n (a % 2 ^ n) (b % 2 ^ n)

/-- The bitwise union `maskUnion n a b` of two `n`-bit masks is strictly less than `2 ^ n`. -/
theorem maskUnion_lt : ∀ (n a b : Nat), maskUnion n a b < 2 ^ n
  | 0, _, _ => Nat.zero_lt_one
  | n + 1, a, b => by
      have ih := maskUnion_lt n (a % 2 ^ n) (b % 2 ^ n)
      rw [maskUnion, Nat.pow_succ, Nat.mul_two]
      if ha : 2 ^ n ≤ a then
        simp only [decide_eq_true ha, Bool.true_or, ↓reduceIte]; omega
      else if hb : 2 ^ n ≤ b then
        simp only [decide_eq_true hb, Bool.or_true, ↓reduceIte]; omega
      else
        simp only [decide_eq_false ha, decide_eq_false hb, Bool.or_self, Bool.false_eq_true,
          ↓reduceIte]; omega

/-- Subadditivity of `popcount` under `maskUnion`: the degree of a monomial product is at most the sum of the factor degrees. -/
theorem popcount_maskUnion_le : ∀ (n a b : Nat),
    popcount n (maskUnion n a b) ≤ popcount n a + popcount n b
  | 0, _, _ => Nat.le_refl 0
  | n + 1, a, b => by
      have ih := popcount_maskUnion_le n (a % 2 ^ n) (b % 2 ^ n)
      have hult := maskUnion_lt n (a % 2 ^ n) (b % 2 ^ n)
      rw [maskUnion]
      if ha : 2 ^ n ≤ a then
        simp only [decide_eq_true ha, Bool.true_or, ↓reduceIte, popcount_add_pow hult]
        simp only [popcount, ha, ↓reduceIte]
        if hb : 2 ^ n ≤ b then
          simp only [hb, ↓reduceIte]; omega
        else
          simp only [hb, ↓reduceIte, Nat.zero_add]; omega
      else if hb : 2 ^ n ≤ b then
        simp only [decide_eq_false ha, decide_eq_true hb, Bool.false_or, ↓reduceIte, popcount_add_pow hult]
        simp only [popcount, ha, hb, ↓reduceIte, Nat.zero_add]
        omega
      else
        simp only [decide_eq_false ha, decide_eq_false hb, Bool.or_self, Bool.false_eq_true,
          ↓reduceIte, Nat.zero_add, popcount_lt_pow hult]
        simp only [popcount, ha, hb, ↓reduceIte, Nat.zero_add]
        omega

/-- On `{0, 1}^n` (`x_i^2 = x_i`), the monomial indexed by `maskUnion n a b` is the conjunction of the monomials indexed by `a` and `b`. -/
theorem monomialMask_maskUnion : ∀ (n a b mask : Nat),
    monomialMask n (maskUnion n a b) mask = (monomialMask n a mask && monomialMask n b mask)
  | 0, _, _, _ => rfl
  | n + 1, a, b, mask => by
      have ih := monomialMask_maskUnion n (a % 2 ^ n) (b % 2 ^ n) (mask % 2 ^ n)
      have hult := maskUnion_lt n (a % 2 ^ n) (b % 2 ^ n)
      rw [maskUnion]
      if hab : 2 ^ n ≤ a || 2 ^ n ≤ b then
        have hge : 2 ^ n ≤ (if (2 ^ n ≤ a || 2 ^ n ≤ b) = true then 2 ^ n else 0) +
            maskUnion n (a % 2 ^ n) (b % 2 ^ n) := by
          simp only [hab, ↓reduceIte]; exact Nat.le_add_right _ _
        have hmod : ((if (2 ^ n ≤ a || 2 ^ n ≤ b) = true then 2 ^ n else 0) +
            maskUnion n (a % 2 ^ n) (b % 2 ^ n)) % 2 ^ n = maskUnion n (a % 2 ^ n) (b % 2 ^ n) := by
          simp only [hab, ↓reduceIte, Nat.add_mod_left, Nat.mod_eq_of_lt hult]
        rw [monomialMask, decide_eq_true hge, hmod, ih]
        if hm : 2 ^ n ≤ mask then
          simp only [monomialMask, decide_eq_true hm, Bool.or_true, Bool.true_and, Bool.not_true]
        else
          simp only [monomialMask, decide_eq_false hm, Bool.or_false, Bool.not_true, Bool.false_and]
          rcases Bool.or_eq_true _ _ |>.mp hab with ha | hb
          · simp only [ha, Bool.not_true, Bool.false_and]
          · simp only [hb, Bool.not_true, Bool.false_and, Bool.and_false]
      else
        have hab' : (2 ^ n ≤ a || 2 ^ n ≤ b) = false := Bool.eq_false_iff.mpr hab
        simp only [hab', Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hnot_u : ¬(2 ^ n ≤ maskUnion n (a % 2 ^ n) (b % 2 ^ n)) := Nat.not_le.mpr hult
        have ha : decide (2 ^ n ≤ a) = false := by
          cases h : decide (2 ^ n ≤ a); rfl; simp only [h, Bool.true_or] at hab'; cases hab'
        have hb : decide (2 ^ n ≤ b) = false := by
          cases h : decide (2 ^ n ≤ b); rfl; simp only [h, Bool.or_true] at hab'; cases hab'
        rw [monomialMask, decide_eq_false hnot_u, Nat.mod_eq_of_lt hult, ih,
          monomialMask, ha, monomialMask, hb]
        simp only [Bool.not_false, Bool.true_or, Bool.true_and]

/-- Sparse `SymTerm` list representing the constant polynomial `c`. -/
def polyConstTerms (c : Nat) : List SymTerm :=
  if c = 0 then [] else [⟨c, 0⟩]

/-- Scales every term weight in `ts` by `c` (returning `[]` when `c = 0`). -/
def polyScaleTerms (c : Nat) (ts : List SymTerm) : List SymTerm :=
  if c = 0 then [] else ts.map (fun t => ⟨c * t.weight, t.mask⟩)

/-- Reduces every term weight in `ts` modulo `M`. -/
def polyModTerms (M : Nat) (ts : List SymTerm) : List SymTerm :=
  ts.map (fun t => ⟨t.weight % M, t.mask⟩)

/-- Sparse polynomial addition via list concatenation of monomial terms. -/
def polyAddTerms (t₁ t₂ : List SymTerm) : List SymTerm :=
  t₁ ++ t₂

/-- Sparse multilinear polynomial multiplication on `{0, 1}^n` using `maskUnion n` for monomial products. -/
def polyMulTerms (n : Nat) (t₁ t₂ : List SymTerm) : List SymTerm :=
  t₁.flatMap (fun a => t₂.map (fun b => ⟨a.weight * b.weight, maskUnion n a.mask b.mask⟩))

/-- Composes a univariate polynomial `coeffs` with a multilinear polynomial `ts` modulo `M` via Horner's rule. -/
def polyEvalUnivar (n M : Nat) (coeffs : List Nat) (ts : List SymTerm) : List SymTerm :=
  coeffs.foldr (fun c acc =>
    polyModTerms M (polyAddTerms (polyConstTerms c) (polyMulTerms n ts acc))) []

/-- Evaluating `polyConstTerms c` returns `c` on every mask. -/
@[simp] theorem evalTermSumMask_polyConstTerms (n c mask : Nat) :
    evalTermSumMask n (polyConstTerms c) mask = c := by
  unfold polyConstTerms
  if hc : c = 0 then
    subst hc; rfl
  else
    simp only [hc, ↓reduceIte, evalTermSumMask_cons, evalTermSumMask_nil, monomialMask_zero,
      Nat.add_zero]

/-- Evaluating `polyScaleTerms c ts` scales the value of `ts` by `c`. -/
theorem evalTermSumMask_polyScaleTerms (n c : Nat) (ts : List SymTerm) (mask : Nat) :
    evalTermSumMask n (polyScaleTerms c ts) mask = c * evalTermSumMask n ts mask := by
  unfold polyScaleTerms
  if hc : c = 0 then
    subst hc; simp only [↓reduceIte, evalTermSumMask_nil, Nat.zero_mul]
  else
    simp only [hc, ↓reduceIte]
    induction ts with
    | nil => simp only [List.map_nil, evalTermSumMask_nil, Nat.mul_zero]
    | cons t ts ih =>
        simp only [List.map_cons, evalTermSumMask_cons, ih, Nat.mul_add]
        cases monomialMask n t.mask mask
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
        · simp only [↓reduceIte]

/-- Reducing term weights modulo `M` via `polyModTerms` preserves evaluation modulo `M`. -/
theorem evalTermSumMask_polyModTerms (n M : Nat) (ts : List SymTerm) (mask : Nat) :
    evalTermSumMask n (polyModTerms M ts) mask % M = evalTermSumMask n ts mask % M := by
  unfold polyModTerms
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      simp only [List.map_cons, evalTermSumMask_cons]
      cases monomialMask n t.mask mask with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
      | true =>
          simp only [↓reduceIte]
          rw [Nat.add_mod, Nat.mod_mod, ih, ← Nat.add_mod]

private theorem evalTermSumMask_mulSingle (n : Nat) (a : SymTerm) (t₂ : List SymTerm) (mask : Nat) :
    evalTermSumMask n (t₂.map (fun b => ⟨a.weight * b.weight, maskUnion n a.mask b.mask⟩)) mask =
      (if monomialMask n a.mask mask then a.weight else 0) * evalTermSumMask n t₂ mask := by
  induction t₂ with
  | nil => simp only [List.map_nil, evalTermSumMask_nil, Nat.mul_zero]
  | cons b bs ih =>
      simp only [List.map_cons, evalTermSumMask_cons, ih, monomialMask_maskUnion]
      cases monomialMask n a.mask mask <;> cases monomialMask n b.mask mask <;>
        simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, Nat.zero_mul, Nat.zero_add, Nat.mul_add]

/-- Evaluation homomorphism for multilinear polynomial multiplication `polyMulTerms`. -/
theorem evalTermSumMask_polyMulTerms (n : Nat) (t₁ t₂ : List SymTerm) (mask : Nat) :
    evalTermSumMask n (polyMulTerms n t₁ t₂) mask =
      evalTermSumMask n t₁ mask * evalTermSumMask n t₂ mask := by
  unfold polyMulTerms
  induction t₁ with
  | nil => simp only [List.flatMap_nil, evalTermSumMask_nil, Nat.zero_mul]
  | cons a as ih =>
      rw [List.flatMap_cons, evalTermSumMask_append, evalTermSumMask_mulSingle, ih,
        evalTermSumMask_cons, Nat.add_mul]

/-- Evaluation homomorphism for modular Horner composition `polyEvalUnivar`. -/
theorem evalTermSumMask_polyEvalUnivar (n M : Nat) (coeffs : List Nat) (ts : List SymTerm)
    (mask : Nat) :
    evalTermSumMask n (polyEvalUnivar n M coeffs ts) mask % M =
      evalUnivarNat coeffs (evalTermSumMask n ts mask) % M := by
  induction coeffs with
  | nil => rfl
  | cons c cs ih =>
      rw [polyEvalUnivar, List.foldr_cons]
      rw [evalTermSumMask_polyModTerms, polyAddTerms, evalTermSumMask_append,
        evalTermSumMask_polyConstTerms, evalTermSumMask_polyMulTerms]
      change (c + evalTermSumMask n ts mask * evalTermSumMask n (polyEvalUnivar n M cs ts) mask) % M =
        (c + evalTermSumMask n ts mask * evalUnivarNat cs (evalTermSumMask n ts mask)) % M
      rw [Nat.add_mod, Nat.mul_mod (evalTermSumMask n ts mask), ih,
        ← Nat.mul_mod (evalTermSumMask n ts mask), ← Nat.add_mod]

private theorem polyConstTerms_wf (n c : Nat) :
    ∀ t ∈ polyConstTerms c, t.mask < 2 ^ n ∧ popcount n t.mask ≤ 0 ∧ t.weight ≤ c := by
  intro t ht
  unfold polyConstTerms at ht
  if hc : c = 0 then
    simp only [hc, ↓reduceIte, List.not_mem_nil] at ht
  else
    simp only [hc, ↓reduceIte, List.mem_singleton] at ht
    subst ht
    exact ⟨Nat.one_le_two_pow, by rw [popcount_zero], Nat.le_refl c⟩

private theorem polyEvalUnivar_wf (n M : Nat) (hM : 0 < M) (ts : List SymTerm) (d : Nat)
    (hts : ∀ t ∈ ts, t.mask < 2 ^ n ∧ popcount n t.mask ≤ d) :
    ∀ coeffs : List Nat,
      (∀ u ∈ polyEvalUnivar n M coeffs ts,
        u.mask < 2 ^ n ∧ popcount n u.mask ≤ (coeffs.length - 1) * d ∧ u.weight ≤ M) ∧
      (polyEvalUnivar n M coeffs ts).length ≤ (ts.length + 1) ^ (coeffs.length - 1)
  | [] => by
      refine ⟨(fun _ hu => by cases hu), ?_⟩
      simp only [polyEvalUnivar, List.foldr_nil, List.length_nil, Nat.zero_le]
  | c :: cs => by
      obtain ⟨ih_wf, ih_len⟩ := polyEvalUnivar_wf n M hM ts d hts cs
      simp only [polyEvalUnivar, List.foldr_cons]
      change (∀ u ∈ polyModTerms M (polyAddTerms (polyConstTerms c) (polyMulTerms n ts (polyEvalUnivar n M cs ts))), _) ∧
        (polyModTerms M (polyAddTerms (polyConstTerms c) (polyMulTerms n ts (polyEvalUnivar n M cs ts)))).length ≤
          (ts.length + 1) ^ ((c :: cs).length - 1)
      have hmul_wf : ∀ u ∈ polyMulTerms n ts (polyEvalUnivar n M cs ts),
          u.mask < 2 ^ n ∧ popcount n u.mask ≤ ((c :: cs).length - 1) * d := by
        intro u hu
        simp only [polyMulTerms, List.mem_flatMap, List.mem_map] at hu
        obtain ⟨a, ha, b, hb, rfl⟩ := hu
        obtain ⟨_, ha_deg⟩ := hts a ha
        obtain ⟨_, hb_deg, _⟩ := ih_wf b hb
        refine ⟨maskUnion_lt n a.mask b.mask, Nat.le_trans (popcount_maskUnion_le n a.mask b.mask) ?_⟩
        cases cs with
        | nil => cases hb
        | cons _ _ =>
            simp only [List.length_cons, Nat.add_sub_cancel] at hb_deg ⊢
            rw [Nat.succ_mul]
            exact Nat.le_trans (Nat.add_le_add ha_deg hb_deg) (Nat.le_of_eq (Nat.add_comm _ _))
      have hmul_len : (polyMulTerms n ts (polyEvalUnivar n M cs ts)).length ≤
          ts.length * (polyEvalUnivar n M cs ts).length := by
        unfold polyMulTerms
        have hlen : ∀ (xs : List SymTerm) (ys : List SymTerm),
            (xs.flatMap (fun a => ys.map (fun b => (⟨a.weight * b.weight, maskUnion n a.mask b.mask⟩ : SymTerm)))).length =
              xs.length * ys.length := fun xs ys => by
          induction xs with
          | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
          | cons _ xs ihx =>
              simp only [List.flatMap_cons, List.length_append, List.length_map, ihx,
                List.length_cons, Nat.succ_mul, Nat.add_comm]
        rw [hlen]
      constructor
      · intro u hu
        simp only [polyModTerms, List.mem_map] at hu
        obtain ⟨v, hv, rfl⟩ := hu
        have hw : v.weight % M ≤ M := Nat.le_of_lt (Nat.mod_lt _ hM)
        simp only [polyAddTerms, List.mem_append] at hv
        rcases hv with hvc | hvm
        · obtain ⟨hm, hd, _⟩ := polyConstTerms_wf n c v hvc
          exact ⟨hm, Nat.le_trans hd (Nat.zero_le _), hw⟩
        · obtain ⟨hm, hd⟩ := hmul_wf v hvm
          exact ⟨hm, hd, hw⟩
      · simp only [polyModTerms, List.length_map, polyAddTerms, List.length_append]
        have hc_len : (polyConstTerms c).length ≤ 1 := by
          unfold polyConstTerms
          if h : c = 0 then simp only [h, ↓reduceIte, List.length_nil, Nat.zero_le]
          else simp only [h, ↓reduceIte, List.length_singleton, Nat.le_refl]
        cases cs with
        | nil =>
            have h0 : polyEvalUnivar n M [] ts = [] := rfl
            have hmul0 : polyMulTerms n ts [] = [] :=
              List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
            rw [h0, hmul0, List.length_nil, Nat.add_zero]
            simp only [List.length_cons, List.length_nil, Nat.sub_self, Nat.pow_zero]
            exact hc_len
        | cons c' cs' =>
            simp only [List.length_cons, Nat.add_sub_cancel] at ih_len ⊢
            rw [Nat.pow_succ, Nat.mul_comm _ (ts.length + 1), Nat.succ_mul, Nat.add_comm (ts.length * _)]
            exact Nat.add_le_add (Nat.le_trans hc_len (Nat.pow_pos (Nat.succ_pos _)))
              (Nat.le_trans hmul_len (Nat.mul_le_mul_left _ ih_len))

/-- `ts` represents Boolean function `f` on `n`-bit masks modulo `M` (`0` for `false`, `1 % M` for `true`). -/
def RepresentsMod (n M : Nat) (ts : List SymTerm) (f : Nat → Bool) : Prop :=
  ∀ mask < 2 ^ n, evalTermSumMask n ts mask % M = if f mask then 1 % M else 0

/-- Composing a mod-`m` polynomial representation with `modAmpUnivar (m ^ k) t` amplifies it to a mod-`m ^ k` representation of the same Boolean function. -/
theorem representsMod_amplify {n m k t : Nat} (hm : 0 < m) (hk : k ≤ 2 ^ t)
    {ts : List SymTerm} {f : Nat → Bool} (hrep : RepresentsMod n m ts f) :
    RepresentsMod n (m ^ k) (polyEvalUnivar n (m ^ k) (modAmpUnivar (m ^ k) t) ts) f := by
  intro mask hlt
  rw [evalTermSumMask_polyEvalUnivar]
  have hspec := modAmpUnivar_spec (t := t) (y := evalTermSumMask n ts mask) hm hk
  cases hf : f mask with
  | false =>
      have h0 : evalTermSumMask n ts mask % m = 0 := by simpa only [hf, Bool.false_eq_true, ↓reduceIte] using hrep mask hlt
      simpa only [Bool.false_eq_true, ↓reduceIte] using hspec.1 h0
  | true =>
      have h1 : evalTermSumMask n ts mask % m = 1 % m := by simpa only [hf, ↓reduceIte] using hrep mask hlt
      simpa only [↓reduceIte] using hspec.2 h1

/-- Closure of `RepresentsMod n M` under Boolean negation via `1 - P (mod M)`. -/
theorem representsMod_not {n M : Nat} (hM : 0 < M) {ts : List SymTerm} {f : Nat → Bool}
    (hrep : RepresentsMod n M ts f) :
    RepresentsMod n M (polyModTerms M (polyAddTerms (polyConstTerms 1) (polyScaleTerms (M - 1 % M) ts)))
      (fun mask => !(f mask)) := by
  intro mask hlt
  rw [evalTermSumMask_polyModTerms, polyAddTerms, evalTermSumMask_append,
    evalTermSumMask_polyConstTerms, evalTermSumMask_polyScaleTerms]
  have hm := hrep mask hlt
  cases hf : f mask with
  | false =>
      have h0 : evalTermSumMask n ts mask % M = 0 := by simpa only [hf, Bool.false_eq_true, ↓reduceIte] using hm
      simp only [hf, Bool.not_false, ↓reduceIte]
      rw [Nat.add_mod, Nat.mul_mod (M - 1 % M), h0, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  | true =>
      have h1 : evalTermSumMask n ts mask % M = 1 % M := by simpa only [hf, ↓reduceIte] using hm
      simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_mod, Nat.mul_mod (M - 1 % M), h1, ← Nat.mul_mod (M - 1 % M) 1, Nat.mul_one, ← Nat.add_mod]
      cases M with
      | zero => omega
      | succ m' =>
          cases m' with
          | zero => rw [Nat.mod_one]
          | succ m'' =>
              have h1m : 1 % (m'' + 2) = 1 := Nat.mod_eq_of_lt (by omega)
              rw [h1m, show 1 + (m'' + 2 - 1) = m'' + 2 by omega, Nat.mod_self]

/-- Closure of `RepresentsMod n M` under binary conjunction via multilinear product `P₁ · P₂ (mod M)`. -/
theorem representsMod_and {n M : Nat} {t₁ t₂ : List SymTerm} {f₁ f₂ : Nat → Bool}
    (h₁ : RepresentsMod n M t₁ f₁) (h₂ : RepresentsMod n M t₂ f₂) :
    RepresentsMod n M (polyModTerms M (polyMulTerms n t₁ t₂)) (fun mask => f₁ mask && f₂ mask) := by
  intro mask hlt
  rw [evalTermSumMask_polyModTerms, evalTermSumMask_polyMulTerms, Nat.mul_mod, h₁ mask hlt, h₂ mask hlt]
  cases hf1 : f₁ mask <;> cases hf2 : f₂ mask
  · simp only [hf1, hf2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_mod]
  · simp only [hf1, hf2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_mod]
  · simp only [hf1, hf2, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_mod]
  · simp only [hf1, hf2, Bool.true_and, ↓reduceIte, ← Nat.mul_mod, Nat.mul_one]

/-- Closure of `RepresentsMod n M` under binary disjunction via `P₁ + P₂ - P₁ · P₂ (mod M)`. -/
theorem representsMod_or {n M : Nat} (hM : 0 < M) {t₁ t₂ : List SymTerm} {f₁ f₂ : Nat → Bool}
    (h₁ : RepresentsMod n M t₁ f₁) (h₂ : RepresentsMod n M t₂ f₂) :
    RepresentsMod n M
      (polyModTerms M (polyAddTerms (polyAddTerms t₁ t₂) (polyScaleTerms (M - 1 % M) (polyMulTerms n t₁ t₂))))
      (fun mask => f₁ mask || f₂ mask) := by
  intro mask hlt
  rw [evalTermSumMask_polyModTerms, polyAddTerms, polyAddTerms, evalTermSumMask_append,
    evalTermSumMask_append, evalTermSumMask_polyScaleTerms, evalTermSumMask_polyMulTerms]
  have hm1 := h₁ mask hlt
  have hm2 := h₂ mask hlt
  rw [Nat.add_mod, Nat.add_mod (evalTermSumMask n t₁ mask), hm1, hm2,
    Nat.mul_mod (M - 1 % M), Nat.mul_mod (evalTermSumMask n t₁ mask), hm1, hm2]
  cases hf1 : f₁ mask <;> cases hf2 : f₂ mask
  · simp only [hf1, hf2, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
      Nat.mul_zero, Nat.zero_mod]
  · simp only [hf1, hf2, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
      Nat.zero_mod, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.mod_mod]
  · simp only [hf1, hf2, Bool.true_or, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero,
      Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  · simp only [hf1, hf2, Bool.true_or, ↓reduceIte]
    cases M with
    | zero => omega
    | succ m' =>
        cases m' with
        | zero => rfl
        | succ m'' =>
            have h1m : 1 % (m'' + 2) = 1 := Nat.mod_eq_of_lt (by omega)
            rw [show m'' + 1 + 1 = m'' + 2 from rfl, h1m, Nat.mul_one, h1m,
              Nat.mul_one, Nat.mod_mod, ← Nat.add_mod,
              show 1 + 1 + (m'' + 2 - 1) = (m'' + 2) + 1 by omega, Nat.add_mod_left, h1m]

/-- Choice-free primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

private theorem isPrimeNat_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hg := Nat.gcd_dvd_right p a
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp_eq
  · exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left h1 hd)
  · exact Or.inl (hp_eq ▸ hg)

private theorem succ_mul_choose_succ (n k : Nat) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  if hkn : k ≤ n then
    rw [Nat.choose_succ_succ, Nat.mul_add, choose_mul_succ, ← Nat.add_mul,
      show (k + 1) + (n - k) = n + 1 by omega]
  else
    have h1 : n + 1 < k + 1 := by omega
    have h2 : n < k := by omega
    rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2, Nat.mul_zero, Nat.mul_zero]

private theorem isPrimeNat_dvd_choose {p k : Nat} (hp : IsPrimeNat p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ Nat.choose p k := by
  cases k with
  | zero => omega
  | succ k' =>
      cases p with
      | zero => exact absurd hp.1 (Nat.not_succ_le_zero 1)
      | succ p' =>
          have hmul := succ_mul_choose_succ p' k'
          have hd : p' + 1 ∣ (k' + 1) * Nat.choose (p' + 1) (k' + 1) :=
            ⟨Nat.choose p' k', hmul⟩
          rcases isPrimeNat_dvd_mul hp hd with hk_dvd | hch
          · have hk_le : p' + 1 ≤ k' + 1 := Nat.le_of_dvd hk0 hk_dvd
            omega
          · exact hch

private theorem natSumList_range_succ (n : Nat) (f : Nat → Nat) :
    natSumList (List.range (n + 1)) f = natSumList (List.range n) f + f n := by
  rw [List.range_succ, natSumList_append, natSumList_cons, natSumList_nil, Nat.add_zero]

private theorem natSumList_range_succ' (n : Nat) (f : Nat → Nat) :
    natSumList (List.range (n + 1)) f = f 0 + natSumList (List.range n) (fun k => f (k + 1)) := by
  rw [List.range_succ_eq_map, natSumList_cons, natSumList_map]

private theorem natSumList_congr_mem {α : Type} (l : List α) {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : natSumList l f = natSumList l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [natSumList_cons, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem natSumList_dvd {α : Type} (p : Nat) (l : List α) (f : α → Nat)
    (h : ∀ x ∈ l, p ∣ f x) : p ∣ natSumList l f := by
  induction l with
  | nil => exact Nat.dvd_zero p
  | cons a l ih =>
      simp only [natSumList_cons]
      exact Nat.dvd_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private def binSum (a n : Nat) : Nat :=
  natSumList (List.range (n + 1)) (fun k => Nat.choose n k * a ^ k)

private theorem binSum_eq_add_one_pow (a : Nat) : ∀ n : Nat, binSum a n = (a + 1) ^ n
  | 0 => rfl
  | n + 1 => by
      have hmid :
          natSumList (List.range (n + 1)) (fun k => Nat.choose (n + 1) (k + 1) * a ^ (k + 1)) =
            natSumList (List.range (n + 1)) (fun k => a * (Nat.choose n k * a ^ k)) +
            natSumList (List.range (n + 1)) (fun k => Nat.choose n (k + 1) * a ^ (k + 1)) := by
        rw [← natSumList_add]
        apply natSumList_congr_mem
        intro k _
        have hch : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
          Nat.choose_succ_succ n k
        rw [hch, Nat.add_mul]
        have hpow : a ^ (k + 1) = a * a ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (Nat.choose n k) a, Nat.mul_assoc]
      have htail :
          1 + natSumList (List.range (n + 1)) (fun k => Nat.choose n (k + 1) * a ^ (k + 1)) =
            binSum a n := by
        have h := natSumList_range_succ' (n + 1) (fun k => Nat.choose n k * a ^ k)
        rw [Nat.choose_zero_right, Nat.pow_zero, Nat.mul_one, natSumList_range_succ (n + 1),
          Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.zero_mul, Nat.add_zero] at h
        exact h.symm
      rw [binSum, natSumList_range_succ', Nat.choose_zero_right, Nat.pow_zero, Nat.mul_one,
        hmid, ← natSumList_mul_left, ← binSum,
        show 1 + (a * binSum a n + natSumList (List.range (n + 1)) (fun k => Nat.choose n (k + 1) * a ^ (k + 1))) =
          a * binSum a n + (1 + natSumList (List.range (n + 1)) (fun k => Nat.choose n (k + 1) * a ^ (k + 1))) by omega,
        htail, binSum_eq_add_one_pow a n,
        show a * (a + 1) ^ n + (a + 1) ^ n = (a + 1) * (a + 1) ^ n by rw [Nat.add_mul, Nat.one_mul],
        Nat.pow_succ, Nat.mul_comm]

private theorem nat_choose_lt_zero : ∀ n k : Nat, n < k → Nat.choose n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
      rw [Nat.choose_succ_succ, nat_choose_lt_zero n k (by omega),
        nat_choose_lt_zero n (k + 1) (by omega)]

private theorem nat_choose_self : ∀ n : Nat, Nat.choose n n = 1
  | 0 => rfl
  | n + 1 => by
      rw [Nat.choose_succ_succ, nat_choose_self n, nat_choose_lt_zero n (n + 1) (Nat.lt_succ_self n)]

private theorem pow_add_one_mod_prime {p : Nat} (hp : IsPrimeNat p) (a : Nat) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  cases p with
  | zero => exact absurd hp.1 (Nat.not_succ_le_zero 1)
  | succ p' =>
      cases p' with
      | zero => exact absurd hp.1 (Nat.not_succ_le_self 1)
      | succ p'' =>
          have hbin : (a + 1) ^ (p'' + 2) = a ^ (p'' + 2) + 1 +
              natSumList (List.range (p'' + 1)) (fun k => Nat.choose (p'' + 2) (k + 1) * a ^ (k + 1)) := by
            rw [← binSum_eq_add_one_pow a (p'' + 2), binSum, natSumList_range_succ,
              natSumList_range_succ', Nat.choose_zero_right, Nat.pow_zero, Nat.mul_one,
              nat_choose_self, Nat.one_mul]
            omega
          have hdvd : p'' + 2 ∣
              natSumList (List.range (p'' + 1)) (fun k => Nat.choose (p'' + 2) (k + 1) * a ^ (k + 1)) := by
            apply natSumList_dvd
            intro k hk
            rw [List.mem_range] at hk
            exact dvd_mul_of_dvd_left (isPrimeNat_dvd_choose hp (Nat.succ_pos k) (by omega)) _
          obtain ⟨q, hq⟩ := hdvd
          rw [hbin, hq, Nat.add_mul_mod_self_left]

private theorem pow_prime_mod_self {p : Nat} (hp : IsPrimeNat p) : ∀ a : Nat, a ^ p % p = a % p
  | 0 => by
      cases p with
      | zero => exact absurd hp.1 (Nat.not_succ_le_zero 1)
      | succ p' => simp only [Nat.zero_pow (Nat.succ_pos p'), Nat.zero_mod]
  | a + 1 => by
      rw [pow_add_one_mod_prime hp a, Nat.add_mod, pow_prime_mod_self hp a, ← Nat.add_mod]

private theorem nat_dvd_sub_of_mod_eq {x y p : Nat} (hp : 0 < p) (hxy : y ≤ x)
    (hmod : x % p = y % p) : p ∣ (x - y) := by
  have hr_lt : (x - y) % p < p := Nat.mod_lt _ hp
  have hs_lt : y % p < p := Nat.mod_lt _ hp
  have hc : ((x - y) % p + y % p) % p = y % p := by
    rw [← Nat.add_mod, Nat.sub_add_cancel hxy, hmod]
  have hr0 : (x - y) % p = 0 := by
    if hsum : (x - y) % p + y % p < p then
      rw [Nat.mod_eq_of_lt hsum] at hc; omega
    else
      have hm2 : ((x - y) % p + y % p) % p = (x - y) % p + y % p - p := by
        have hlt2 : (x - y) % p + y % p - p < p := by omega
        conv_lhs => rw [show (x - y) % p + y % p = p + ((x - y) % p + y % p - p) by omega]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
      rw [hm2] at hc; omega
  exact Nat.dvd_of_mod_eq_zero hr0

/-- Choice-free Fermat's Little Theorem in `Nat`: for prime `p`, `a ^ (p - 1) % p` is `0` when `p ∣ a` and `1` otherwise. -/
theorem fermat_little_nat {p : Nat} (hp : IsPrimeNat p) (a : Nat) :
    (a % p = 0 → a ^ (p - 1) % p = 0) ∧ (a % p ≠ 0 → a ^ (p - 1) % p = 1) := by
  have hp2 : 2 ≤ p := hp.1
  have hpos : 0 < p - 1 := by omega
  constructor
  · intro h0
    exact Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero h0)
      (dvd_pow_self a (Nat.ne_of_gt hpos)))
  · intro hne
    have ha_pos : 0 < a := by
      cases a with
      | zero => exact absurd (Nat.zero_mod p) hne
      | succ _ => exact Nat.succ_pos _
    have hpow_pos : 1 ≤ a ^ (p - 1) := Nat.pow_pos ha_pos
    have hp_eq : a * a ^ (p - 1) = a ^ p := by
      conv_rhs => rw [show p = (p - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hge : a ≤ a * a ^ (p - 1) := Nat.le_mul_of_pos_right a hpow_pos
    have hd_sub : p ∣ (a * a ^ (p - 1) - a) :=
      nat_dvd_sub_of_mod_eq (by omega) hge (by rw [hp_eq, pow_prime_mod_self hp a])
    have hmul_sub : a * (a ^ (p - 1) - 1) = a * a ^ (p - 1) - a := by
      rw [Nat.mul_sub, Nat.mul_one]
    rw [← hmul_sub] at hd_sub
    rcases isPrimeNat_dvd_mul hp hd_sub with hpa | hp1
    · exact absurd (Nat.mod_eq_zero_of_dvd hpa) hne
    · obtain ⟨q, hq⟩ := hp1
      have hap : a ^ (p - 1) = p * q + 1 := by omega
      rw [hap, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)

/-- Repeated multilinear polynomial power `ts ^ e (mod M)` with degree `≤ e · deg(ts)`. -/
def polyPowTerms (n M : Nat) (ts : List SymTerm) : Nat → List SymTerm
  | 0 => polyConstTerms (1 % M)
  | e + 1 => polyModTerms M (polyMulTerms n ts (polyPowTerms n M ts e))

/-- Evaluating `polyPowTerms n M ts e` agrees with `(evalTermSumMask n ts mask) ^ e` modulo `M`. -/
theorem evalTermSumMask_polyPowTerms (n M : Nat) (ts : List SymTerm) (e mask : Nat) :
    evalTermSumMask n (polyPowTerms n M ts e) mask % M =
      (evalTermSumMask n ts mask) ^ e % M := by
  induction e with
  | zero => simp only [polyPowTerms, evalTermSumMask_polyConstTerms, Nat.pow_zero, Nat.mod_mod]
  | succ e ih =>
      simp only [polyPowTerms, evalTermSumMask_polyModTerms, evalTermSumMask_polyMulTerms]
      rw [Nat.pow_succ, Nat.mul_comm (evalTermSumMask n ts mask ^ e),
        Nat.mul_mod (evalTermSumMask n ts mask), ih,
        ← Nat.mul_mod (evalTermSumMask n ts mask), Nat.mul_comm (evalTermSumMask n ts mask)]

private theorem polyPowTerms_wf (n M : Nat) (hM : 0 < M) (ts : List SymTerm) (d : Nat)
    (hts : ∀ t ∈ ts, t.mask < 2 ^ n ∧ popcount n t.mask ≤ d) :
    ∀ e : Nat, ∀ u ∈ polyPowTerms n M ts e,
      u.mask < 2 ^ n ∧ popcount n u.mask ≤ e * d ∧ u.weight ≤ M
  | 0, u, hu => by
      obtain ⟨hm, hd, hw⟩ := polyConstTerms_wf n (1 % M) u hu
      exact ⟨hm, Nat.le_trans hd (Nat.zero_le _),
        Nat.le_trans hw (Nat.le_of_lt (Nat.mod_lt _ hM))⟩
  | e + 1, u, hu => by
      simp only [polyPowTerms, polyModTerms, List.mem_map] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      simp only [polyMulTerms, List.mem_flatMap, List.mem_map] at hv
      obtain ⟨a, ha, b, hb, rfl⟩ := hv
      obtain ⟨_, ha_d⟩ := hts a ha
      obtain ⟨_, hb_d, _⟩ := polyPowTerms_wf n M hM ts d hts e b hb
      refine ⟨maskUnion_lt n a.mask b.mask,
        Nat.le_trans (popcount_maskUnion_le n a.mask b.mask) ?_,
        Nat.le_of_lt (Nat.mod_lt _ hM)⟩
      rw [Nat.succ_mul]; omega

private theorem evalTermSumMask_flatten_mod (n M : Nat) :
    ∀ (pairs : List (List SymTerm × (Nat → Bool))) (mask : Nat),
      (∀ p ∈ pairs, RepresentsMod n M p.1 p.2) →
      ∀ (_hmask : mask < 2 ^ n),
        evalTermSumMask n ((pairs.map Prod.fst).flatten) mask % M =
          (natSumList pairs (fun p => if p.2 mask then 1 else 0)) % M
  | [], _, _, _ => rfl
  | (ts, f) :: ps, mask, hrep, hmask => by
      have ih := evalTermSumMask_flatten_mod n M ps mask
        (fun p hp => hrep p (List.mem_cons_of_mem _ hp)) hmask
      have hfst := hrep (ts, f) (List.mem_cons_self ..) mask hmask
      simp only [List.map_cons, List.flatten_cons, evalTermSumMask_append, natSumList_cons]
      dsimp only at hfst ⊢
      rw [Nat.add_mod, hfst, ih]
      if hf : f mask = true then
        simp only [hf, ↓reduceIte]
        rw [Nat.mod_add_mod, Nat.add_mod_mod]
      else
        have hff : f mask = false := Bool.eq_false_iff.mpr hf
        simp only [hff, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mod_mod]

/-- For prime `p`, `(∑ inputs) ^ (p - 1)` represents `MOD_p` (`decide (sum % p ≠ 0)`) modulo `p`. -/
theorem representsMod_modP {n p : Nat} (hp : IsPrimeNat p)
    (pairs : List (List SymTerm × (Nat → Bool)))
    (hrep : ∀ pr ∈ pairs, RepresentsMod n p pr.1 pr.2) :
    RepresentsMod n p (polyPowTerms n p ((pairs.map Prod.fst).flatten) (p - 1))
      (fun mask => decide ((natSumList pairs (fun pr => if pr.2 mask then 1 else 0)) % p ≠ 0)) := by
  intro mask hlt
  rw [evalTermSumMask_polyPowTerms]
  have hsum := evalTermSumMask_flatten_mod n p pairs mask hrep hlt
  have hpow_mod : (evalTermSumMask n ((pairs.map Prod.fst).flatten) mask) ^ (p - 1) % p =
      (natSumList pairs (fun pr => if pr.2 mask then 1 else 0)) ^ (p - 1) % p := by
    have hpow_congr : ∀ e a b : Nat, a % p = b % p → a ^ e % p = b ^ e % p := by
      intro e a b hab
      induction e with
      | zero => rfl
      | succ e ihe => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, hab, ihe, ← Nat.mul_mod]
    exact hpow_congr (p - 1) _ _ hsum
  rw [hpow_mod]
  have hflt := fermat_little_nat hp (natSumList pairs (fun pr => if pr.2 mask then 1 else 0))
  have hp2 : 2 ≤ p := hp.1
  if hs : (natSumList pairs (fun pr => if pr.2 mask then 1 else 0)) % p = 0 then
    simp only [hs, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact hflt.1 hs
  else
    simp only [hs, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    rw [hflt.2 hs, Nat.mod_eq_of_lt (by omega)]

/-- Unified Beigel–Tarui `SYM⁺` compilation for any symmetric gate `g` over modulus-`m` subcircuits. -/
def compileSymOverMod (n m k t d : Nat) (hm : 0 < m) (g : Nat → Bool)
    (pairs : List (List SymTerm × (Nat → Bool)))
    (hwf : ∀ pr ∈ pairs, ∀ u ∈ pr.1, u.mask < 2 ^ n ∧ popcount n u.mask ≤ d) : SymPlusCircuit n where
  symGate s := g (s % m ^ k)
  terms := pairs.flatMap (fun pr => polyEvalUnivar n (m ^ k) (modAmpUnivar (m ^ k) t) pr.1)
  deg := 3 ^ t * d
  weightBound := m ^ k
  terms_wf := by
    intro u hu
    simp only [List.mem_flatMap] at hu
    obtain ⟨pr, hpr, hu'⟩ := hu
    have hMk : 0 < m ^ k := Nat.pow_pos hm
    obtain ⟨hm_u, hdeg_u, hw_u⟩ :=
      (polyEvalUnivar_wf n (m ^ k) hMk pr.1 d (hwf pr hpr) (modAmpUnivar (m ^ k) t)).1 u hu'
    have hlen_amp : (modAmpUnivar (m ^ k) t).length - 1 ≤ 3 ^ t :=
      Nat.sub_le_of_le_add (modAmpUnivar_length_le (m ^ k) t)
    exact ⟨hm_u, Nat.le_trans hdeg_u (Nat.mul_le_mul_right d hlen_amp), hw_u⟩

private theorem evalTermSumMask_compileSymOverMod (n m k t d : Nat) (hm : 0 < m)
    (g : Nat → Bool) (pairs : List (List SymTerm × (Nat → Bool)))
    (hwf : ∀ pr ∈ pairs, ∀ u ∈ pr.1, u.mask < 2 ^ n ∧ popcount n u.mask ≤ d)
    (hk : k ≤ 2 ^ t) (hrep : ∀ pr ∈ pairs, RepresentsMod n m pr.1 pr.2)
    {mask : Nat} (hlt : mask < 2 ^ n) :
    evalTermSumMask n (compileSymOverMod n m k t d hm g pairs hwf).terms mask % m ^ k =
      (natSumList pairs (fun pr => if pr.2 mask then 1 else 0)) % m ^ k := by
  have hind : ∀ (ps : List (List SymTerm × (Nat → Bool))),
      (∀ pr ∈ ps, RepresentsMod n m pr.1 pr.2) →
      evalTermSumMask n (ps.flatMap (fun pr => polyEvalUnivar n (m ^ k) (modAmpUnivar (m ^ k) t) pr.1)) mask % m ^ k =
        (natSumList ps (fun pr => if pr.2 mask then 1 else 0)) % m ^ k := by
    intro ps hps
    induction ps with
    | nil => rfl
    | cons pr ps ih =>
        have hamp := representsMod_amplify hm hk (hps pr (List.mem_cons_self ..)) mask hlt
        simp only [List.flatMap_cons, evalTermSumMask_append, natSumList_cons]
        rw [Nat.add_mod, hamp, ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
        cases hpm : pr.2 mask with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mod_mod]
        | true =>
            simp only [↓reduceIte]
            rw [Nat.mod_add_mod, Nat.add_mod_mod]
  exact hind pairs hrep

/-- Any symmetric function `g` of fewer than `m ^ k` mod-`m` degree-`≤ d` polynomial-represented subfunctions compiles into a single `SymPlusCircuit n` via modulus amplification. -/
theorem symOfRepresentsMod_in_symPlus {n m k t d : Nat} (hm : 0 < m) (hk : k ≤ 2 ^ t)
    (g : Nat → Bool) (pairs : List (List SymTerm × (Nat → Bool)))
    (hwf : ∀ pr ∈ pairs, ∀ u ∈ pr.1, u.mask < 2 ^ n ∧ popcount n u.mask ≤ d)
    (hrep : ∀ pr ∈ pairs, RepresentsMod n m pr.1 pr.2)
    (hr : pairs.length < m ^ k) :
    (compileSymOverMod n m k t d hm g pairs hwf).deg = 3 ^ t * d ∧
    ∀ mask < 2 ^ n, (compileSymOverMod n m k t d hm g pairs hwf).evalMask mask =
      g (natSumList pairs (fun pr => if pr.2 mask then 1 else 0)) := by
  refine ⟨rfl, fun mask hlt => ?_⟩
  have hsum_le : natSumList pairs (fun pr => if pr.2 mask then 1 else 0) ≤ pairs.length := by
    have hgen : ∀ ps : List (List SymTerm × (Nat → Bool)),
        natSumList ps (fun pr => if pr.2 mask then 1 else 0) ≤ ps.length := fun ps => by
      induction ps with
      | nil => exact Nat.le_refl 0
      | cons pr ps ih =>
          simp only [natSumList_cons, List.length_cons]
          cases pr.2 mask <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    exact hgen pairs
  have hlt_pow : natSumList pairs (fun pr => if pr.2 mask then 1 else 0) < m ^ k :=
    Nat.lt_of_le_of_lt hsum_le hr
  simp only [SymPlusCircuit.evalMask, SymPlusCircuit.evalPolyMask]
  change g (evalTermSumMask n (compileSymOverMod n m k t d hm g pairs hwf).terms mask % m ^ k) = _
  rw [evalTermSumMask_compileSymOverMod n m k t d hm g pairs hwf hk hrep hlt,
    Nat.mod_eq_of_lt hlt_pow]

private theorem evalTermSumMask_mod2_subset (n : Nat) (idxs : List Nat) (hidxs : ∀ i ∈ idxs, i < n)
    (mask : Nat) :
    evalTermSumMask n (idxs.map (fun i => ⟨1, varMask n i⟩)) mask =
      natSumList idxs (fun i => if OracleCircuit.lookup (maskToWord n mask) i then 1 else 0) := by
  induction idxs with
  | nil => rfl
  | cons i is ih =>
      have hi : i < n := hidxs i (List.mem_cons_self ..)
      simp only [List.map_cons, evalTermSumMask_cons, natSumList_cons,
        lookup_maskToWord n i mask hi, ih (fun j hj => hidxs j (List.mem_cons_of_mem _ hj))]

/-- The parity of any subset of variables `idxs` is represented modulo `2` by a degree-1 sum of unit-weight variable monomials. -/
theorem representsMod_mod2Subset (n : Nat) (idxs : List Nat) (hidxs : ∀ i ∈ idxs, i < n) :
    RepresentsMod n 2 (idxs.map (fun i => ⟨1, varMask n i⟩))
      (fun mask => decide ((natSumList idxs (fun i => if OracleCircuit.lookup (maskToWord n mask) i then 1 else 0)) % 2 ≠ 0)) := by
  intro mask _
  rw [evalTermSumMask_mod2_subset n idxs hidxs mask]
  have hmod2 :
      (natSumList idxs (fun i => if OracleCircuit.lookup (maskToWord n mask) i then 1 else 0)) % 2 = 0 ∨
      (natSumList idxs (fun i => if OracleCircuit.lookup (maskToWord n mask) i then 1 else 0)) % 2 = 1 := by
    omega
  rcases hmod2 with h0 | h1
  · simp only [h0]; rfl
  · simp only [h1]; rfl

/-- Every symmetric function `g` of fewer than `2 ^ k` parity gates compiles into a `SymPlusCircuit n` of degree `3 ^ t` and weight bound `2 ^ k`. -/
theorem symOfMod2_in_symPlus {n k t : Nat} (hk : k ≤ 2 ^ t) (g : Nat → Bool)
    (subsets : List (List Nat)) (hsub : ∀ idxs ∈ subsets, ∀ i ∈ idxs, i < n)
    (hr : subsets.length < 2 ^ k) :
    ∃ C : SymPlusCircuit n, C.deg = 3 ^ t ∧ C.weightBound = 2 ^ k ∧
      ∀ mask < 2 ^ n, C.evalMask mask =
        g (natSumList subsets (fun idxs =>
          if decide ((natSumList idxs (fun i => if OracleCircuit.lookup (maskToWord n mask) i then 1 else 0)) % 2 ≠ 0)
          then 1 else 0)) := by
  let fn := fun mask (idxs : List Nat) =>
    decide ((natSumList idxs (fun i => if OracleCircuit.lookup (maskToWord n mask) i then 1 else 0)) % 2 ≠ 0)
  let pairs := subsets.map (fun idxs =>
    (idxs.map (fun i => (⟨1, varMask n i⟩ : SymTerm)), fun mask => fn mask idxs))
  have hwf : ∀ pr ∈ pairs, ∀ u ∈ pr.1, u.mask < 2 ^ n ∧ popcount n u.mask ≤ 1 := by
    intro pr hpr u hu
    simp only [pairs, List.mem_map] at hpr
    obtain ⟨idxs, hidxs, rfl⟩ := hpr
    simp only [List.mem_map] at hu
    obtain ⟨i, hi, rfl⟩ := hu
    have hin : i < n := hsub idxs hidxs i hi
    exact ⟨varMask_lt hin, by rw [popcount_varMask n i hin]⟩
  have hrep : ∀ pr ∈ pairs, RepresentsMod n 2 pr.1 pr.2 := by
    intro pr hpr
    simp only [pairs, List.mem_map] at hpr
    obtain ⟨idxs, hidxs, rfl⟩ := hpr
    exact representsMod_mod2Subset n idxs (hsub idxs hidxs)
  refine ⟨compileSymOverMod n 2 k t 1 Nat.zero_lt_two g pairs hwf,
    by simp only [compileSymOverMod, Nat.mul_one], rfl, fun mask hlt => ?_⟩
  have hs := (symOfRepresentsMod_in_symPlus Nat.zero_lt_two hk g pairs hwf hrep
    (by simp only [pairs, List.length_map]; exact hr)).2 mask hlt
  rw [hs]
  congr 1
  have hmap : ∀ ss : List (List Nat),
      natSumList (ss.map (fun idxs => (idxs.map (fun i => (⟨1, varMask n i⟩ : SymTerm)), fun m => fn m idxs)))
        (fun pr => if pr.2 mask then 1 else 0) =
      natSumList ss (fun idxs => if fn mask idxs then 1 else 0) := by
    intro ss
    induction ss with
    | nil => rfl
    | cons idxs ss ih => simp only [List.map_cons, natSumList_cons, ih]
  exact hmap subsets

/-- Exact low-degree `SYM⁺` compilation of `AND ∘ MOD_2` (`k ≤ 2^t`, `subsets.length < 2^k`). -/
theorem andOfMod2_in_symPlus {n k t : Nat} (hk : k ≤ 2 ^ t)
    (subsets : List (List Nat)) (hsub : ∀ idxs ∈ subsets, ∀ i ∈ idxs, i < n)
    (hr : subsets.length < 2 ^ k) :
    ∃ C : SymPlusCircuit n, C.deg = 3 ^ t ∧ C.weightBound = 2 ^ k ∧
      ∀ mask < 2 ^ n, C.evalMask mask =
        subsets.all (fun idxs => decide ((natSumList idxs (fun i => if OracleCircuit.lookup (maskToWord n mask) i then 1 else 0)) % 2 ≠ 0)) := by
  obtain ⟨C, hdeg, hwb, hev⟩ := symOfMod2_in_symPlus hk (fun s => decide (s = subsets.length)) subsets hsub hr
  refine ⟨C, hdeg, hwb, fun mask hlt => ?_⟩
  rw [hev mask hlt]
  have hlen : ∀ (ss : List (List Nat)) (p : List Nat → Bool),
      decide (natSumList ss (fun x => if p x then 1 else 0) = ss.length) = ss.all p := fun ss p => by
    have hle_sum : ∀ zs : List (List Nat), natSumList zs (fun y => if p y then 1 else 0) ≤ zs.length := by
      intro zs
      induction zs with
      | nil => exact Nat.le_refl 0
      | cons z zs ihz =>
          simp only [natSumList_cons, List.length_cons]
          cases pz : p z <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> clear * - ihz <;> omega
    induction ss with
    | nil => rfl
    | cons x xs ih =>
        have hle := hle_sum xs
        simp only [natSumList_cons, List.length_cons, List.all_cons]
        cases px : p x with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Bool.false_and]
            exact decide_eq_false (by clear * - hle; omega)
        | true =>
            simp only [↓reduceIte, Bool.true_and, ← ih]
            if h : natSumList xs (fun y => if p y then 1 else 0) = xs.length then
              rw [decide_eq_true (by clear * - h; omega), decide_eq_true h]
            else
              rw [decide_eq_false (by clear * - h; omega), decide_eq_false h]
  exact hlen subsets _

/-- Exact low-degree `SYM⁺` compilation of `OR ∘ MOD_2` (`k ≤ 2^t`, `subsets.length < 2^k`). -/
theorem orOfMod2_in_symPlus {n k t : Nat} (hk : k ≤ 2 ^ t)
    (subsets : List (List Nat)) (hsub : ∀ idxs ∈ subsets, ∀ i ∈ idxs, i < n)
    (hr : subsets.length < 2 ^ k) :
    ∃ C : SymPlusCircuit n, C.deg = 3 ^ t ∧ C.weightBound = 2 ^ k ∧
      ∀ mask < 2 ^ n, C.evalMask mask =
        subsets.any (fun idxs => decide ((natSumList idxs (fun i => if OracleCircuit.lookup (maskToWord n mask) i then 1 else 0)) % 2 ≠ 0)) := by
  obtain ⟨C, hdeg, hwb, hev⟩ := symOfMod2_in_symPlus hk (fun s => decide (s ≠ 0)) subsets hsub hr
  refine ⟨C, hdeg, hwb, fun mask hlt => ?_⟩
  rw [hev mask hlt]
  have hany : ∀ (ss : List (List Nat)) (p : List Nat → Bool),
      decide (natSumList ss (fun x => if p x then 1 else 0) ≠ 0) = ss.any p := fun ss p => by
    induction ss with
    | nil => rfl
    | cons x xs ih =>
        simp only [natSumList_cons, List.any_cons]
        cases px : p x with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Bool.false_or, ih]
        | true =>
            simp only [↓reduceIte, Bool.true_or]
            exact decide_eq_true (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 _)))
  exact hany subsets _

/-- Exact low-degree `SYM⁺` compilation of `SYM ∘ MOD_p ∘ AND_d` (`p` prime, `r < p^k`, `k ≤ 2^t`). -/
theorem symOfModP_in_symPlus {n p k t d : Nat} (hp : IsPrimeNat p) (hk : k ≤ 2 ^ t)
    (g : Nat → Bool)
    (modGates : List (List (List SymTerm × (Nat → Bool))))
    (hwf : ∀ ps ∈ modGates, ∀ pr ∈ ps, ∀ u ∈ pr.1, u.mask < 2 ^ n ∧ popcount n u.mask ≤ d)
    (hrep : ∀ ps ∈ modGates, ∀ pr ∈ ps, RepresentsMod n p pr.1 pr.2)
    (hr : modGates.length < p ^ k) :
    ∃ C : SymPlusCircuit n, C.deg = 3 ^ t * ((p - 1) * d) ∧ C.weightBound = p ^ k ∧
      ∀ mask < 2 ^ n, C.evalMask mask =
        g (natSumList modGates (fun ps =>
          if decide ((natSumList ps (fun pr => if pr.2 mask then 1 else 0)) % p ≠ 0) then 1 else 0)) := by
  let compiled := modGates.map (fun ps =>
    (polyPowTerms n p ((ps.map Prod.fst).flatten) (p - 1),
     fun mask => decide ((natSumList ps (fun pr => if pr.2 mask then 1 else 0)) % p ≠ 0)))
  have hwf' : ∀ pr ∈ compiled, ∀ u ∈ pr.1, u.mask < 2 ^ n ∧ popcount n u.mask ≤ (p - 1) * d := by
    intro pr hpr u hu
    simp only [compiled, List.mem_map] at hpr
    obtain ⟨ps, hps, rfl⟩ := hpr
    have hflat : ∀ v ∈ (ps.map Prod.fst).flatten, v.mask < 2 ^ n ∧ popcount n v.mask ≤ d := by
      intro v hv
      simp only [List.mem_flatten, List.mem_map] at hv
      obtain ⟨ts, ⟨q, hq, rfl⟩, hv'⟩ := hv
      exact hwf ps hps q hq v hv'
    have hw := polyPowTerms_wf n p (by have := hp.1; omega) ((ps.map Prod.fst).flatten) d hflat (p - 1) u hu
    exact ⟨hw.1, hw.2.1⟩
  have hrep' : ∀ pr ∈ compiled, RepresentsMod n p pr.1 pr.2 := by
    intro pr hpr
    simp only [compiled, List.mem_map] at hpr
    obtain ⟨ps, hps, rfl⟩ := hpr
    exact representsMod_modP hp ps (hrep ps hps)
  refine ⟨compileSymOverMod n p k t ((p - 1) * d) (by have := hp.1; omega) g compiled hwf',
    rfl, rfl, fun mask hlt => ?_⟩
  have hs := (symOfRepresentsMod_in_symPlus (by have := hp.1; omega) hk g compiled hwf' hrep'
    (by simp only [compiled, List.length_map]; exact hr)).2 mask hlt
  rw [hs]
  congr 1
  have hsum_map : ∀ gs : List (List (List SymTerm × (Nat → Bool))),
      natSumList (gs.map (fun ps =>
        (polyPowTerms n p ((ps.map Prod.fst).flatten) (p - 1),
         fun m => decide ((natSumList ps (fun pr => if pr.2 m then 1 else 0)) % p ≠ 0))))
        (fun pr => if pr.2 mask then 1 else 0) =
      natSumList gs (fun ps =>
        if decide ((natSumList ps (fun pr => if pr.2 mask then 1 else 0)) % p ≠ 0) then 1 else 0) := by
    intro gs
    induction gs with
    | nil => rfl
    | cons ps gs ih => simp only [List.map_cons, natSumList_cons, ih]
  exact hsum_map modGates

/-- Exact embedding of any degree-`d` `F2Poly n` into `SymPlusCircuit n` at degree `≤ d` and weight `1`. -/
def f2PolySymPlus (n d : Nat) (p : F2Poly n) (hdeg : HasDegreeAtMost n d p.coeffs) : SymPlusCircuit n where
  symGate s := decide (s % 2 ≠ 0)
  terms := ((List.range (2 ^ n)).filter (fun s => p.coeffs[s]?.getD false)).map (fun s => ⟨1, s⟩)
  deg := d
  weightBound := 1
  terms_wf := by
    intro t ht
    simp only [List.mem_map, List.mem_filter, List.mem_range] at ht
    obtain ⟨s, ⟨hs_lt, hs_true⟩, rfl⟩ := ht
    exact ⟨hs_lt, hdeg s hs_lt hs_true, Nat.le_refl 1⟩

private theorem xor_decide_one_add (init : Bool) (k : Nat) :
    xor (xor init true) (decide (k % 2 ≠ 0)) = xor init (decide ((1 + k) % 2 ≠ 0)) := by
  rw [Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> rw [hk] <;> cases init <;> rfl

/-- Embeds any degree-`≤ d` `F2Poly n` directly into a unit-weight degree-`d` `SymPlusCircuit n` computing the same Boolean function. -/
theorem f2Poly_to_symPlus (n d : Nat) (p : F2Poly n) (hdeg : HasDegreeAtMost n d p.coeffs) :
    (f2PolySymPlus n d p hdeg).deg = d ∧
    (f2PolySymPlus n d p hdeg).weightBound = 1 ∧
    ∀ mask, (f2PolySymPlus n d p hdeg).evalMask mask = p.eval mask := by
  refine ⟨rfl, rfl, fun mask => ?_⟩
  have hgen : ∀ (l : List Nat) (init : Bool),
      l.foldl (fun acc s => xor acc (p.coeffs[s]?.getD false && monomialMask n s mask)) init =
        xor init (decide (evalTermSumMask n
          ((l.filter (fun s => p.coeffs[s]?.getD false)).map (fun s => ⟨1, s⟩)) mask % 2 ≠ 0)) := by
    intro l init
    induction l generalizing init with
    | nil => simp only [List.foldl_nil, List.filter_nil, List.map_nil, evalTermSumMask_nil,
        Nat.zero_mod, ne_eq, not_true_eq_false, decide_false, Bool.xor_false]
    | cons s ss ih =>
        simp only [List.foldl_cons, List.filter_cons]
        rw [ih]
        cases hc : p.coeffs[s]?.getD false <;> cases hm : monomialMask n s mask <;>
          simp only [Bool.true_and, Bool.false_and, Bool.xor_false, ↓reduceIte,
            List.map_cons, evalTermSumMask_cons, hm, Bool.false_eq_true, Nat.zero_add]
        exact xor_decide_one_add init _
  have h0 := hgen (List.range (2 ^ n)) false
  simp only [Bool.false_xor] at h0
  exact h0.symm

/-! ### Williams (`2011`/`2014`) `SYM⁺` Batch-SAT Speedup & `NEXP` Lower-Bound Bridge -/

/-- A circuit family admits fast `SYM⁺` batch SAT evaluation if every defect circuit `D` of size
`≤ D_bound n` compiles in `T_compile n` steps to a `SymPlusCircuit n` of `≤ M_bound n`
monomials representing `evalPure D` modulo `modBase n D > 2 ^ (splitK n)`. -/
structure AdmitsSymPlusBatchSAT (D_bound splitK M_bound T_compile : Nat → Nat) where
  splitK_le : ∀ n, splitK n ≤ n
  modBase : Nat → OracleCircuit.Circuit → Nat
  compileSymPlus : (n : Nat) → OracleCircuit.Circuit → SymPlusCircuit n
  modBase_gt : ∀ (n : Nat) (D : OracleCircuit.Circuit),
    D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    2 ^ splitK n < modBase n D
  terms_length_le : ∀ (n : Nat) (D : OracleCircuit.Circuit),
    D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    (compileSymPlus n D).terms.length ≤ M_bound n
  represents_eval : ∀ (n : Nat) (D : OracleCircuit.Circuit),
    D.WellFormed → D.varCount = n → (OracleCircuit.encode D).length ≤ D_bound n →
    ∀ x < 2 ^ n,
      (compileSymPlus n D).evalPolyMask x % modBase n D =
        if evalPure D (maskToWord n x) then 1 else 0

/-- Total `SYM⁺` batch-SAT evaluation time: compilation + `2^k · M` prefix accumulation +
`(n - k) · 2^(n - k - 1)` `fastZetaNat` butterfly additions + `2^(n - k)` top-gate checks. -/
def symPlusSatTime (splitK M_bound T_compile : Nat → Nat) (n : Nat) : Nat :=
  T_compile n + 2 ^ splitK n * M_bound n + (n - splitK n + 1) * 2 ^ (n - splitK n)

/-- Explicit operation-count cost model (`T_c + batchPrefixAddCount + 2 ^ (n - k)`) for compiling and batch-evaluating `SymPlusCircuit` `C` at split `k`. -/
def symPlusBatchEvalTime (n k : Nat) (C : SymPlusCircuit n) (T_c : Nat) : Nat :=
  T_c + batchPrefixAddCount n k C.terms + 2 ^ (n - k)

/-- Upper-bounds `symPlusBatchEvalTime` under `AdmitsSymPlusBatchSAT` by `T_compile n + 2 ^ k * M_bound n + (n - k + 2) * 2 ^ (n - k)`. -/
theorem symPlusBatchEvalTime_le {D_bound splitK M_bound T_compile : Nat → Nat}
    (hBatch : AdmitsSymPlusBatchSAT D_bound splitK M_bound T_compile)
    (n : Nat) (D : OracleCircuit.Circuit)
    (hWf : D.WellFormed) (hVar : D.varCount = n) (hLen : (OracleCircuit.encode D).length ≤ D_bound n) :
    symPlusBatchEvalTime n (splitK n) (hBatch.compileSymPlus n D) (T_compile n) ≤
      symPlusSatTime splitK M_bound T_compile n := by
  unfold symPlusBatchEvalTime symPlusSatTime
  have hadd := batchPrefixAddCount_le n (splitK n) (hBatch.compileSymPlus n D).terms
  have hm := hBatch.terms_length_le n D hWf hVar hLen
  have hmul : 2 ^ splitK n * (hBatch.compileSymPlus n D).terms.length ≤ 2 ^ splitK n * M_bound n :=
    Nat.mul_le_mul_left _ hm
  have hpow : 2 ^ (n - splitK n - 1) ≤ 2 ^ (n - splitK n) := two_pow_le_nat (Nat.sub_le _ 1)
  have hzeta : (n - splitK n) * 2 ^ (n - splitK n - 1) ≤ (n - splitK n) * 2 ^ (n - splitK n) :=
    Nat.mul_le_mul_left _ hpow
  rw [Nat.succ_mul]
  omega

/-- Concrete `Classical.choice`-free reduction from `AdmitsSymPlusBatchSAT` to `FasterThanBruteForceSAT`
via `fastZetaNat` (`symPlus_batch_eval_spec`). -/
def symPlusBatch_to_fasterThanBruteForceSAT {D_bound splitK M_bound T_compile : Nat → Nat}
    (hBatch : AdmitsSymPlusBatchSAT D_bound splitK M_bound T_compile) :
    FasterThanBruteForceSAT D_bound (symPlusSatTime splitK M_bound T_compile) where
  certLen _ := 0
  certLen_le _ := Nat.zero_le _
  verifyUNSAT n _ D :=
    let k := splitK n
    let C := hBatch.compileSymPlus n D
    let M_mod := hBatch.modBase n D
    let z := fastZetaNat (n - k) (batchPrefixCoeffTable n k C.terms)
    !(List.range (2 ^ (n - k))).any (fun mβ => decide (z[mβ]?.getD 0 % M_mod ≠ 0))
  unsat_iff n D hWf hVar hLen := by
    let k := splitK n
    have hk : k ≤ n := hBatch.splitK_le n
    let C := hBatch.compileSymPlus n D
    let M_mod := hBatch.modBase n D
    have hM_gt : 2 ^ k < M_mod := hBatch.modBase_gt n D hWf hVar hLen
    have hrep := hBatch.represents_eval n D hWf hVar hLen
    have hspec := (symPlus_batch_eval_spec C k hk).2.2.2 M_mod (fun x => evalPure D (maskToWord n x)) hM_gt hrep
    let z := fastZetaNat (n - k) (batchPrefixCoeffTable n k C.terms)
    have hsat_iff : IsCircuitSatisfiable n D ↔
        (List.range (2 ^ (n - k))).any (fun mβ => decide (z[mβ]?.getD 0 % M_mod ≠ 0)) = true := by
      rw [isCircuitSatisfiable_iff_exists]
      constructor
      · rintro ⟨w, hw_len, hw_eval⟩
        let x := wordToMask w
        have hx_lt : x < 2 ^ n := hw_len ▸ wordToMask_lt w
        let mα := x / 2 ^ (n - k)
        let mβ := x % 2 ^ (n - k)
        have hpos_m : 0 < 2 ^ (n - k) := Nat.one_le_two_pow
        have hmβ : mβ < 2 ^ (n - k) := Nat.mod_lt x hpos_m
        have hmα : mα < 2 ^ k := by
          have hpow : 2 ^ n = 2 ^ (n - k) * 2 ^ k := by
            rw [← Nat.pow_add, show (n - k) + k = n from by omega]
          rw [hpow] at hx_lt
          if hle : 2 ^ k ≤ mα then
            have hmul : 2 ^ (n - k) * 2 ^ k ≤ 2 ^ (n - k) * mα :=
              Nat.mul_le_mul_left _ hle
            have hdm := Nat.div_add_mod x (2 ^ (n - k))
            dsimp only [mα] at hmul
            omega
          else
            exact Nat.lt_of_not_le hle
        have hcomb : mα * 2 ^ (n - k) + mβ = x := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod x (2 ^ (n - k))
        have hw_mask : maskToWord n (mα * 2 ^ (n - k) + mβ) = w := by
          rw [hcomb, ← hw_len]; exact maskToWord_wordToMask w
        have hdec : decide (z[mβ]?.getD 0 % M_mod ≠ 0) = true :=
          (hspec mβ hmβ).mpr ⟨mα, hmα, by rw [hw_mask]; exact hw_eval⟩
        exact List.any_eq_true.mpr ⟨mβ, List.mem_range.mpr hmβ, hdec⟩
      · intro hany
        obtain ⟨mβ, hmβ_mem, hdec⟩ := List.any_eq_true.mp hany
        have hmβ : mβ < 2 ^ (n - k) := List.mem_range.mp hmβ_mem
        obtain ⟨mα, hmα, hev⟩ := (hspec mβ hmβ).mp hdec
        refine ⟨maskToWord n (mα * 2 ^ (n - k) + mβ), maskToWord_length n _, hev⟩
    constructor
    · intro hunsat
      refine ⟨[], Nat.le_refl 0, ?_⟩
      change (!((List.range (2 ^ (n - k))).any (fun mβ => decide (z[mβ]?.getD 0 % M_mod ≠ 0)))) = true
      cases hany : (List.range (2 ^ (n - k))).any (fun mβ => decide (z[mβ]?.getD 0 % M_mod ≠ 0)) with
      | false => rfl
      | true => exact absurd (hsat_iff.mpr hany) hunsat
    · rintro ⟨_, _, hver⟩ hsat
      have hany := hsat_iff.mp hsat
      change (!((List.range (2 ^ (n - k))).any (fun mβ => decide (z[mβ]?.getD 0 % M_mod ≠ 0)))) = true at hver
      rw [hany] at hver
      cases hver

/-- **Williams `SYM⁺` Speedup (`symPlus_sat_beats_brute_force`, `Classical.choice`-free):**
When `M(n) ≤ 2 ^ (n / 4)`, `T_compile(n) ≤ 2 ^ (n / 2)`, and `splitK(n) = n / 4` (with
`4 * (n + 1)^3 < 2 ^ (n / 4)`), Williams's `SYM⁺` batch `CircuitSAT` algorithm runs strictly in
`< 2 ^ n / (n + 1)^2` time (beats brute-force `2^n` by superpolynomial factor `(n + 1)^2`),
and keeps `(S n + symPlusSatTime ... + D_bound n + n + 1) * (n + 1)^2 < 2 ^ n` whenever
`S n + D_bound n + n + 1 ≤ 2 ^ (n / 2)`. -/
theorem symPlus_sat_beats_brute_force {S D_bound M_bound T_compile : Nat → Nat}
    (n : Nat) (_hn4 : 4 ≤ n) (hM : M_bound n ≤ 2 ^ (n / 4))
    (hT : T_compile n ≤ 2 ^ (n / 2)) (hSD : S n + D_bound n + n + 1 ≤ 2 ^ (n / 2))
    (hpow : 4 * (n + 1) * (n + 1) * (n + 1) < 2 ^ (n / 4)) :
    let splitK := fun m => m / 4
    symPlusSatTime splitK M_bound T_compile n * (n + 1) * (n + 1) < 2 ^ n ∧
    (S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) * (n + 1) * (n + 1) < 2 ^ n := by
  dsimp only
  let k := n / 4
  let st := symPlusSatTime (fun m => m / 4) M_bound T_compile n
  have hk_le : k ≤ n := Nat.div_le_self n 4
  have hpow_half : 2 ^ (n / 2) ≤ 2 ^ (n - k) := two_pow_le_nat (by clear * -; omega)
  have hkM : 2 ^ k * M_bound n ≤ 2 ^ (n - k) :=
    Nat.le_trans (Nat.mul_le_mul_left _ hM)
      (Nat.le_trans (by rw [← Nat.pow_add]; exact two_pow_le_nat (by clear * -; omega)) hpow_half)
  have hT' : T_compile n ≤ 2 ^ (n - k) := Nat.le_trans hT hpow_half
  have hSD' : S n + D_bound n + n + 1 ≤ 2 ^ (n - k) := Nat.le_trans hSD hpow_half
  have hzeta : (n - k + 1) * 2 ^ (n - k) ≤ (n + 1) * 2 ^ (n - k) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.sub_le n k) 1)
  have hsat_le : st ≤ (n + 3) * 2 ^ (n - k) := by
    have hsum := Nat.add_le_add (Nat.add_le_add hT' hkM) hzeta
    rwa [← Nat.two_mul (2 ^ (n - k)), ← Nat.add_mul, Nat.add_comm 2 (n + 1), Nat.add_assoc n 1 2] at hsum
  have htot_le : S n + st + D_bound n + n + 1 ≤ 4 * (n + 1) * 2 ^ (n - k) := by
    have hsum : S n + st + D_bound n + n + 1 ≤ (n + 4) * 2 ^ (n - k) := by
      have hh : S n + st + D_bound n + n + 1 ≤ 2 ^ (n - k) + (n + 3) * 2 ^ (n - k) := by
        clear * - hSD' hsat_le; omega
      rwa [Nat.add_comm (2 ^ (n - k)), ← Nat.succ_mul] at hh
    exact Nat.le_trans hsum (Nat.mul_le_mul_right _ (by clear * -; omega))
  have hpow_n : 2 ^ k * 2 ^ (n - k) = 2 ^ n := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hk_le]
  have hbig : 4 * (n + 1) * 2 ^ (n - k) * (n + 1) * (n + 1) < 2 ^ n := by
    rw [Nat.mul_right_comm (4 * (n + 1)) _ (n + 1), Nat.mul_right_comm _ (2 ^ (n - k)) (n + 1), ← hpow_n]
    exact Nat.mul_lt_mul_of_pos_right hpow Nat.one_le_two_pow
  have hle_big := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul_right (n + 1) htot_le)
  have hle_sat := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul_right (n + 1)
    (show st ≤ S n + st + D_bound n + n + 1 by clear * -; omega))
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_trans hle_sat hle_big) hbig, Nat.lt_of_le_of_lt hle_big hbig⟩

/-- General arithmetic criterion for `symPlusSatTime` beating brute force inside Williams's bridge. -/
theorem symPlus_general_beats_brute_force {S D_bound splitK M_bound T_compile : Nat → Nat}
    (n : Nat) (hk : splitK n ≤ n)
    (h1 : (n + 1) * (n + 1) * (n + 1) * 2 < 2 ^ splitK n)
    (h2 : S n + T_compile n + 2 ^ splitK n * M_bound n + D_bound n + n + 1 ≤ 2 ^ (n - splitK n)) :
    (S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) * (n + 1) * (n + 1) < 2 ^ n := by
  have htot : S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1 ≤
      (n - splitK n + 2) * 2 ^ (n - splitK n) := by
    unfold symPlusSatTime
    rw [show n - splitK n + 2 = (n - splitK n + 1) + 1 from rfl,
      Nat.add_mul (n - splitK n + 1) 1, Nat.one_mul]
    clear * - h2; omega
  have hfac : (n - splitK n + 2) * (n + 1) * (n + 1) < 2 ^ splitK n := by
    have hle1 : n - splitK n + 2 ≤ 2 * (n + 1) := by clear * -; omega
    have hle2 : (n - splitK n + 2) * (n + 1) * (n + 1) ≤ (n + 1) * (n + 1) * (n + 1) * 2 := by
      calc (n - splitK n + 2) * (n + 1) * (n + 1)
          ≤ (2 * (n + 1)) * (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle1)
        _ = (n + 1) * (n + 1) * (n + 1) * 2 := by
            rw [Nat.mul_assoc 2, Nat.mul_comm 2, Nat.mul_assoc _ 2, Nat.mul_comm 2, ← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt hle2 h1
  have hmul := Nat.mul_lt_mul_of_pos_right hfac (Nat.one_le_two_pow : 0 < 2 ^ (n - splitK n))
  rw [← Nat.pow_add, Nat.add_sub_of_le hk] at hmul
  have hmul' : ((n - splitK n + 2) * 2 ^ (n - splitK n)) * (n + 1) * (n + 1) < 2 ^ n := by
    rw [Nat.mul_assoc ((n - splitK n + 2) * 2 ^ (n - splitK n)), Nat.mul_assoc (n - splitK n + 2),
      Nat.mul_comm (2 ^ (n - splitK n)), ← Nat.mul_assoc (n - splitK n + 2),
      ← Nat.mul_assoc (n - splitK n + 2) (n + 1) (n + 1)]
    exact hmul
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ htot)) hmul'

/-- **Williams (`2011`/`2014`) `SYM⁺` → `NEXP` Lower-Bound Bridge (`williams_symPlus_implies_nexp_lower_bound`):**
If a `WilliamsComplexitySystem` has easy witnesses (`S`), succinct defect circuits (`D_bound`),
and `SYM⁺` batch compilation (`AdmitsSymPlusBatchSAT D_bound splitK M_bound T_compile`) beating
brute-force `2^n` (e.g., via `symPlus_sat_beats_brute_force` when `M(n) ≤ 2 ^ (n / 4)`), we derive
`False`, separating `NEXP` from that circuit class (`100%` `Classical.choice`-free!). -/
theorem williams_symPlus_implies_nexp_lower_bound (sys : WilliamsComplexitySystem)
    {S D_bound splitK M_bound T_compile : Nat → Nat}
    (hEasyAll : ∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)
    (hDefectAll : ∀ V : SuccinctTableVerifier, DefectCircuitSpec V D_bound)
    (hBatch : AdmitsSymPlusBatchSAT D_bound splitK M_bound T_compile)
    (hFaster : ∃ n₀ : Nat, ∀ n ≥ n₀,
      (S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) *
        (n + 1) * (n + 1) < 2 ^ n) : False :=
  williams_nexp_ntime_hierarchy_bridge sys hEasyAll hDefectAll
    (symPlusBatch_to_fasterThanBruteForceSAT hBatch) hFaster

/-! ## Section 4 (Node `E9c` = BARRIER): Exact Monomial-Count Threshold (`M = 2^n` vs `2^{n/2}`) for `TC^0` / `P/poly` -/

/-! ### 4.1 Monomial Capacity (`∑ C(n, i)`), Exponential Weights, & Bounded-Weight Counting Lower Bound -/

private theorem maskToWord_count_true : ∀ (n s : Nat), (maskToWord n s).count true = popcount n s
  | 0, _ => rfl
  | n + 1, s => by
      unfold maskToWord popcount
      if h : 2 ^ n ≤ s then
        rw [decide_eq_true h, List.count_cons, maskToWord_count_true n (s % 2 ^ n)]
        simp only [eq_true h, show (true == true) = true from rfl, ↓reduceIte, Nat.add_comm 1]
      else
        rw [decide_eq_false h, List.count_cons, maskToWord_count_true n (s % 2 ^ n)]
        simp only [eq_false h, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero, Nat.zero_add]

/-- Any deduplicated set of degree-`≤ d` multilinear masks on `n` bits has size `≤ sumChoose n d`
(and `≤ 2 ^ n`), reaching `2 ^ n` when `d = n`. -/
theorem symPlus_monomial_capacity {n d : Nat} (ms : List Nat) (hnd : ms.Nodup)
    (hms : ∀ s ∈ ms, s < 2 ^ n ∧ popcount n s ≤ d) :
    ms.length ≤ sumChoose n d ∧ ms.length ≤ 2 ^ n := by
  have hle : ms.length ≤ (monomialsUpTo n d).length := by
    apply list_length_le_of_inj_mem (maskToWord n) hnd
    · intro s hs
      rw [mem_monomialsUpTo_iff]
      exact ⟨maskToWord_length n s, by rw [maskToWord_count_true]; exact (hms s hs).2⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := wordToMask_maskToWord n s₁ (hms s₁ hs₁).1
      have h2 := wordToMask_maskToWord n s₂ (hms s₂ hs₂).1
      rw [← h1, ← h2, heq]
  rw [monomialsUpTo_length] at hle
  have hpow : ms.length ≤ (wordsOfLen n).length := by
    apply list_length_le_of_inj_mem (maskToWord n) hnd
    · intro s _
      exact (mem_wordsOfLen_iff n (maskToWord n s)).mpr (maskToWord_length n s)
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := wordToMask_maskToWord n s₁ (hms s₁ hs₁).1
      have h2 := wordToMask_maskToWord n s₂ (hms s₂ hs₂).1
      rw [← h1, ← h2, heq]
  rw [wordsOfLen_length] at hpow
  exact ⟨hle, hpow⟩

/-- Exponential-weight `deg = 1`, `M = n` `SymPlusCircuit n` encoding `mask` directly. -/
def expWeightTerms (n : Nat) : List SymTerm :=
  (List.range n).map (fun i => ⟨varMask n i, varMask n i⟩)

private theorem expWeightTerms_succ (n : Nat) :
    expWeightTerms (n + 1) = ⟨2 ^ n, 2 ^ n⟩ :: expWeightTerms n := by
  simp only [expWeightTerms, List.range_succ_eq_map, List.map_cons, List.map_map,
    Function.comp_def, varMask, Nat.add_sub_cancel, Nat.sub_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  congr 1 <;> congr 1 <;> omega

private theorem expWeightTerms_wf (n : Nat) :
    ∀ t ∈ expWeightTerms n, t.mask < 2 ^ n ∧ popcount n t.mask ≤ 1 ∧ t.weight ≤ 2 ^ (n - 1) := by
  intro t ht
  simp only [expWeightTerms, List.mem_map, List.mem_range] at ht
  obtain ⟨i, hi, rfl⟩ := ht
  refine ⟨varMask_lt hi, by rw [popcount_varMask n i hi], ?_⟩
  exact two_pow_le_nat (by omega)

private theorem evalTermSumMask_expWeightTerms : ∀ (n mask : Nat), mask < 2 ^ n →
    evalTermSumMask n (expWeightTerms n) mask = mask
  | 0, mask, hm => by
      have hm0 : mask = 0 := by omega
      subst hm0; rfl
  | n + 1, mask, hm => by
      rw [expWeightTerms_succ, evalTermSumMask_cons]
      have hhead : monomialMask (n + 1) (2 ^ n) mask = decide (2 ^ n ≤ mask) := by
        simp only [monomialMask, decide_eq_true (Nat.le_refl (2 ^ n)), Bool.not_true,
          Bool.false_or, Nat.mod_self, monomialMask_zero, Bool.and_true]
      have htail : evalTermSumMask (n + 1) (expWeightTerms n) mask =
          evalTermSumMask n (expWeightTerms n) (mask % 2 ^ n) := by
        have hcongr : ∀ ts : List SymTerm, (∀ t ∈ ts, t.mask < 2 ^ n) →
            evalTermSumMask (n + 1) ts mask = evalTermSumMask n ts (mask % 2 ^ n) := by
          intro ts hts
          induction ts with
          | nil => rfl
          | cons t ts ih =>
              simp only [evalTermSumMask_cons, monomialMask_lt_pow (hts t (List.mem_cons_self ..)),
                ih (fun u hu => hts u (List.mem_cons_of_mem _ hu))]
        exact hcongr (expWeightTerms n) (fun t ht => (expWeightTerms_wf n t ht).1)
      have hrem_lt : mask % 2 ^ n < 2 ^ n := Nat.mod_lt mask Nat.one_le_two_pow
      rw [hhead, htail, evalTermSumMask_expWeightTerms n (mask % 2 ^ n) hrem_lt]
      if h : 2 ^ n ≤ mask then
        obtain ⟨hr, hmod⟩ := split_two_pow_succ hm h
        simp only [h, decide_true, ↓reduceIte, hmod]
        omega
      else
        have hlt : mask < 2 ^ n := Nat.lt_of_not_le h
        simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
          Nat.mod_eq_of_lt hlt]

/-- Exponential-weight degree-1 `SymPlusCircuit n` that computes an arbitrary Boolean function `f` by binary-weighting the `n` input bits (`weightBound = 2 ^ (n - 1)`). -/
def expWeightSymPlus (n : Nat) (f : Nat → Bool) : SymPlusCircuit n where
  symGate := f
  terms := expWeightTerms n
  deg := 1
  weightBound := 2 ^ (n - 1)
  terms_wf := expWeightTerms_wf n

/-- With exponential weights (`2 ^ (n - 1)`), degree-`1` `M = n` `SYM⁺` already computes **every**
Boolean function `f : Nat → Bool` (`P/poly`-universal), showing why `fastZetaNat` / lower bounds
require bounded weights/moduli. -/
theorem arbitrary_fn_in_symPlus_exp_weights (n : Nat) (f : Nat → Bool) :
    (expWeightSymPlus n f).deg = 1 ∧ (expWeightSymPlus n f).terms.length = n ∧
    (expWeightSymPlus n f).weightBound = 2 ^ (n - 1) ∧
    ∀ mask < 2 ^ n, (expWeightSymPlus n f).evalMask mask = f mask := by
  refine ⟨rfl, ?_, rfl, fun mask hm => ?_⟩
  · simp only [expWeightSymPlus, expWeightTerms, List.length_map, List.length_range]
  · simp only [SymPlusCircuit.evalMask, SymPlusCircuit.evalPolyMask, expWeightSymPlus,
      evalTermSumMask_expWeightTerms n mask hm]

private def encodeSymTerms (n M b : Nat) : Nat → List SymTerm → Word
  | 0, _ => []
  | k + 1, [] => List.replicate (n + b) false ++ encodeSymTerms n M b k []
  | k + 1, t :: ts => maskToWord n t.mask ++ maskToWord b t.weight ++ encodeSymTerms n M b k ts

private theorem encodeSymTerms_length (n M b : Nat) :
    ∀ k ts, (encodeSymTerms n M b k ts).length = k * (n + b)
  | 0, _ => by simp only [encodeSymTerms, List.length_nil, Nat.zero_mul]
  | k + 1, [] => by
      simp only [encodeSymTerms, List.length_append, List.length_replicate,
        encodeSymTerms_length n M b k [], Nat.succ_mul, Nat.add_comm]
  | k + 1, t :: ts => by
      simp only [encodeSymTerms, List.length_append, maskToWord_length,
        encodeSymTerms_length n M b k ts, Nat.succ_mul, Nat.add_assoc, Nat.add_comm]

private def decodeSymTerms (n b : Nat) : Nat → Word → List SymTerm
  | 0, _ => []
  | k + 1, w =>
      let s := wordToMask (w.take n)
      let wt := wordToMask ((w.drop n).take b)
      ⟨wt, s⟩ :: decodeSymTerms n b k (w.drop (n + b))

private theorem take_append_exact {α : Type} : ∀ (l₁ l₂ : List α) (k : Nat),
    l₁.length = k → (l₁ ++ l₂).take k = l₁
  | [], l₂, 0, _ => rfl
  | a :: l₁, l₂, k + 1, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, List.take_succ_cons, take_append_exact l₁ l₂ k h]
  | [], _, _ + 1, h => by cases h
  | _ :: _, _, 0, h => by cases h

private theorem drop_append_exact {α : Type} : ∀ (l₁ l₂ : List α) (k : Nat),
    l₁.length = k → (l₁ ++ l₂).drop k = l₂
  | [], l₂, 0, _ => rfl
  | _ :: l₁, l₂, k + 1, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, List.drop_succ_cons, drop_append_exact l₁ l₂ k h]
  | [], _, _ + 1, h => by cases h
  | _ :: _, _, 0, h => by cases h

private theorem evalTermSumMask_decode_encode (n M W b : Nat) (hWb : W < 2 ^ b) :
    ∀ k (ts : List SymTerm) (tail : Word),
      ts.length ≤ k →
      (∀ t ∈ ts, t.mask < 2 ^ n ∧ t.weight ≤ W) →
      ∀ mask < 2 ^ n,
        evalTermSumMask n (decodeSymTerms n b k (encodeSymTerms n M b k ts ++ tail)) mask =
          evalTermSumMask n ts mask
  | 0, ts, _, hlen, _, _, _ => by
      have h0 : ts = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst h0; rfl
  | k + 1, [], tail, _, _, mask, hm => by
      simp only [encodeSymTerms, List.append_assoc, decodeSymTerms]
      have hz_len : (List.replicate (n + b) false).length = n + b := List.length_replicate
      have htk_n : ((List.replicate (n + b) false ++ (encodeSymTerms n M b k [] ++ tail)).take n) =
          List.replicate n false := by
        rw [List.replicate_add, List.append_assoc]
        exact take_append_exact _ _ n List.length_replicate
      have hwt_b : (((List.replicate (n + b) false ++ (encodeSymTerms n M b k [] ++ tail)).drop n).take b) =
          List.replicate b false := by
        rw [List.replicate_add, List.append_assoc,
          drop_append_exact _ _ n List.length_replicate]
        exact take_append_exact _ _ b List.length_replicate
      have hwt_zero : ∀ m, wordToMask (List.replicate m false) = 0 := fun m => by
        induction m with | zero => rfl | succ m ihm => simp only [List.replicate_succ, wordToMask_cons, ihm, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hih := evalTermSumMask_decode_encode n M W b hWb k [] tail (Nat.zero_le _)
        (fun _ h => by cases h) mask hm
      rw [evalTermSumMask_cons, drop_append_exact _ _ (n + b) hz_len, hih, hwt_b, hwt_zero]
      simp only [evalTermSumMask_nil, ite_self, Nat.add_zero]
  | k + 1, t :: ts, tail, hlen, hwf, mask, hm => by
      have ht_wf := hwf t (List.mem_cons_self ..)
      have hts_wf : ∀ u ∈ ts, u.mask < 2 ^ n ∧ u.weight ≤ W :=
        fun u hu => hwf u (List.mem_cons_of_mem _ hu)
      have hlen' : ts.length ≤ k := by simp only [List.length_cons] at hlen; omega
      have hih := evalTermSumMask_decode_encode n M W b hWb k ts tail hlen' hts_wf mask hm
      simp only [encodeSymTerms, List.append_assoc, decodeSymTerms, evalTermSumMask_cons]
      have htk_n : ((maskToWord n t.mask ++ (maskToWord b t.weight ++ (encodeSymTerms n M b k ts ++ tail))).take n) =
          maskToWord n t.mask :=
        take_append_exact _ _ n (maskToWord_length n _)
      have hwt_b : (((maskToWord n t.mask ++ (maskToWord b t.weight ++ (encodeSymTerms n M b k ts ++ tail))).drop n).take b) =
          maskToWord b t.weight := by
        rw [drop_append_exact _ _ n (maskToWord_length n _)]
        exact take_append_exact _ _ b (maskToWord_length b _)
      have hdrop : ((maskToWord n t.mask ++ maskToWord b t.weight) ++ (encodeSymTerms n M b k ts ++ tail)).drop (n + b) =
          encodeSymTerms n M b k ts ++ tail := by
        apply drop_append_exact
        simp only [List.length_append, maskToWord_length]
      rw [htk_n, hwt_b, wordToMask_maskToWord n t.mask ht_wf.1,
        wordToMask_maskToWord b t.weight (Nat.lt_of_le_of_lt ht_wf.2 hWb),
        ← List.append_assoc (maskToWord n t.mask), hdrop, hih]

/-- Fixed-width binary encoding of a `SymPlusCircuit n` with at most `M` terms, weight bound `W`, and `b`-bit weights, followed by the truth table of `symGate`. -/
def encodeSymPlus (n M W b : Nat) (C : SymPlusCircuit n) : Word :=
  encodeSymTerms n M b M C.terms ++ (List.range (M * W + 1)).map C.symGate

/-- Evaluates an encoded `SymPlusCircuit` bitstring `code` at input bitmask `mask`. -/
def decodeSymPlusEval (n M _W b : Nat) (code : Word) (mask : Nat) : Bool :=
  let ts := decodeSymTerms n b M code
  let tbl := code.drop (M * (n + b))
  tbl.getD (evalTermSumMask n ts mask) false

private theorem evalTermSumMask_le_mul {n : Nat} : ∀ (ts : List SymTerm) (W mask : Nat),
    (∀ t ∈ ts, t.weight ≤ W) → evalTermSumMask n ts mask ≤ ts.length * W
  | [], _, _, _ => by simp only [evalTermSumMask_nil, List.length_nil, Nat.zero_mul, Nat.le_refl]
  | t :: ts, W, mask, h => by
      have ht := h t (List.mem_cons_self ..)
      have ih := evalTermSumMask_le_mul (n := n) ts W mask (fun u hu => h u (List.mem_cons_of_mem _ hu))
      rw [evalTermSumMask_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      cases monomialMask n t.mask mask <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private def eraseFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: l => if b = a then l else b :: eraseFirst a l

private theorem length_eraseFirst_of_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ (l : List α), a ∈ l → (eraseFirst a l).length + 1 = l.length
  | [], h => False.elim ((List.mem_nil_iff a).mp h)
  | b :: l, h => by
      unfold eraseFirst
      if hba : b = a then
        simp only [hba, ↓reduceIte, List.length_cons]
      else
        have hal : a ∈ l := by
          cases List.mem_cons.mp h with
          | inl heq => exact absurd heq.symm hba
          | inr hin => exact hin
        simp only [hba, ↓reduceIte, List.length_cons]
        rw [length_eraseFirst_of_mem a l hal]

private theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] {a x : α} (hne : x ≠ a) :
    ∀ (l : List α), x ∈ l → x ∈ eraseFirst a l
  | [], h => False.elim ((List.mem_nil_iff x).mp h)
  | b :: l, h => by
      unfold eraseFirst
      if hba : b = a then
        simp only [hba, ↓reduceIte]
        cases List.mem_cons.mp h with
        | inl heq => exact absurd (heq.trans hba) hne
        | inr hin => exact hin
      else
        simp only [hba, ↓reduceIte]
        cases List.mem_cons.mp h with
        | inl heq => rw [heq]; exact List.mem_cons_self ..
        | inr hin => exact List.mem_cons_of_mem _ (mem_eraseFirst_of_ne hne l hin)

private theorem list_exists_not_mem_of_length_lt {α : Type} [DecidableEq α] :
    ∀ (A B : List α), A.Nodup → B.length < A.length → ∃ a ∈ A, a ∉ B
  | [], _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | a :: A, B, hnd, hlt => by
      if ha : a ∈ B then
        have hndA : A.Nodup := (List.nodup_cons.mp hnd).2
        have hnot : a ∉ A := (List.nodup_cons.mp hnd).1
        let B' := eraseFirst a B
        have hlenB : B'.length + 1 = B.length := length_eraseFirst_of_mem a B ha
        have hlt' : B'.length < A.length := by simp only [List.length_cons] at hlt; omega
        obtain ⟨x, hxA, hxB'⟩ := list_exists_not_mem_of_length_lt A B' hndA hlt'
        have hxB : x ∉ B := by
          intro hx
          have hne : x ≠ a := fun h => hnot (h ▸ hxA)
          exact hxB' (mem_eraseFirst_of_ne hne B hx)
        exact ⟨x, List.mem_cons_of_mem _ hxA, hxB⟩
      else
        exact ⟨a, List.mem_cons_self .., ha⟩

/-- **Bounded-Weight `SYM⁺` Shannon Counting Lower Bound (`symPlus_boundedWeight_counting_lower_bound`, `Classical.choice`-free):**
Whenever `M * (n + b) + (M * W + 1) < 2 ^ n` and `W < 2 ^ b`, there exists an explicit
truth table `T ∈ allTruthTables n` not computed by **any** `SymPlusCircuit n` with
`terms.length ≤ M` and `weightBound ≤ W`. -/
theorem symPlus_boundedWeight_counting_lower_bound (n M W b : Nat) (hWb : W < 2 ^ b)
    (hlt : M * (n + b) + (M * W + 1) < 2 ^ n) :
    ∃ T ∈ wordsOfLen (2 ^ n),
      ¬∃ C : SymPlusCircuit n, C.terms.length ≤ M ∧ C.weightBound ≤ W ∧
        (List.range (2 ^ n)).map C.evalMask = T := by
  let L := M * (n + b) + (M * W + 1)
  let realizable := (wordsOfLen L).map (fun code => (List.range (2 ^ n)).map (decodeSymPlusEval n M W b code))
  have hlen_real : realizable.length = 2 ^ L := by
    simp only [realizable, List.length_map, wordsOfLen_length]
  have hlt_pow : realizable.length < (wordsOfLen (2 ^ n)).length := by
    rw [hlen_real, wordsOfLen_length]
    exact two_pow_lt_nat hlt
  obtain ⟨T, hT_mem, hT_not⟩ := list_exists_not_mem_of_length_lt (wordsOfLen (2 ^ n)) realizable
    (wordsOfLen_nodup (2 ^ n)) hlt_pow
  refine ⟨T, hT_mem, ?_⟩
  rintro ⟨C, hM, hW, hC_tbl⟩
  let code := encodeSymPlus n M W b C
  have hcode_len : code.length = L := by
    simp only [code, encodeSymPlus, List.length_append, encodeSymTerms_length, List.length_map,
      List.length_range, L]
  have hcode_mem : code ∈ wordsOfLen L := (mem_wordsOfLen_iff L code).mpr hcode_len
  have hdecode_eq : (List.range (2 ^ n)).map (decodeSymPlusEval n M W b code) = T := by
    rw [← hC_tbl]
    apply List.map_congr_left
    intro mask hm_mem
    have hm : mask < 2 ^ n := List.mem_range.mp hm_mem
    have hts_wf : ∀ t ∈ C.terms, t.mask < 2 ^ n ∧ t.weight ≤ W := fun t ht =>
      ⟨(C.terms_wf t ht).1, Nat.le_trans (C.terms_wf t ht).2.2 hW⟩
    have heval := evalTermSumMask_decode_encode n M W b hWb M C.terms
      ((List.range (M * W + 1)).map C.symGate) hM hts_wf mask hm
    have htbl : code.drop (M * (n + b)) = (List.range (M * W + 1)).map C.symGate :=
      drop_append_exact _ _ (M * (n + b)) (encodeSymTerms_length n M b M C.terms)
    have hle_MW : evalTermSumMask n C.terms mask ≤ M * W :=
      Nat.le_trans (evalTermSumMask_le_mul C.terms W mask (fun t ht => (hts_wf t ht).2))
        (Nat.mul_le_mul_right W hM)
    simp only [decodeSymPlusEval, code, encodeSymPlus] at *
    rw [heval, htbl]
    have hlt_tbl : evalTermSumMask n C.terms mask < ((List.range (M * W + 1)).map C.symGate).length := by
      simp only [List.length_map, List.length_range]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_tbl, Option.getD_some,
      List.getElem_map, List.getElem_range]
    rfl
  have hT_in : T ∈ realizable := by
    rw [← hdecode_eq]
    exact List.mem_map.mpr ⟨code, hcode_mem, rfl⟩
  exact hT_not hT_in

/-! ### 4.2 Explicit Depth-2 Threshold (`MAJ ∘ MAJ`) Parity Circuit & Pure-`Int` Minsky–Papert (`1969`) Degree-`n` Barrier -/

/-- Literal (positive variable, negated variable, or Boolean constant) feeding a majority gate in a depth-2 `MAJ ∘ MAJ` circuit. -/
inductive MajLit where
  | posVar (i : Nat)
  | negVar (i : Nat)
  | const (b : Bool)
  deriving DecidableEq, Repr

/-- Evaluates a majority-gate literal (`posVar`, `negVar`, or `const`) on input word `x`. -/
def MajLit.eval (x : Word) : MajLit → Bool
  | .posVar i => OracleCircuit.lookup x i
  | .negVar i => !(OracleCircuit.lookup x i)
  | .const b => b

/-- Evaluates an unweighted strict-majority gate (`wires.length < 2 * trueCount`). -/
def evalMajWires (wires : List Bool) : Bool :=
  decide (wires.length < 2 * (wires.filter (· == true)).length)

/-- Depth-2 majority-of-majorities (`MAJ ∘ MAJ`) circuit with optional negations on level-1 gates and constant top-level padding wires. -/
structure MajMajCircuit (n : Nat) where
  level1 : List (Bool × List MajLit)
  topPad : List Bool

/-- Evaluates depth-2 `MajMajCircuit` `C` on input word `x`. -/
def MajMajCircuit.eval {n : Nat} (C : MajMajCircuit n) (x : Word) : Bool :=
  evalMajWires
    ((C.level1.map (fun g =>
      if g.1 then !(evalMajWires (g.2.map (MajLit.eval x)))
      else evalMajWires (g.2.map (MajLit.eval x)))) ++ C.topPad)

private def atLeastWires (n k : Nat) : List MajLit :=
  (List.range n).map MajLit.posVar ++
  List.replicate (n + 1 - k) (MajLit.const true) ++
  List.replicate k (MajLit.const false)

/-- Explicit `O(n)`-gate depth-2 unweighted `MAJ ∘ MAJ` (`TC^0`) circuit computing `PARITY` on `n` bits. -/
def majMajParity (n : Nat) : MajMajCircuit n where
  level1 := (List.range ((n + 1) / 2)).flatMap (fun j =>
    [(false, atLeastWires n (2 * j + 1)), (true, atLeastWires n (2 * j + 2))])
  topPad := []

private theorem filter_true_count {α : Type} (l : List α) (f : α → Bool) :
    ((l.map f).filter (· == true)).length = natSumList l (fun a => if f a then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, List.filter_cons, natSumList_cons]
      cases fa : f a with
      | false =>
          rw [show (false == true) = false from rfl]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
      | true =>
          rw [show (true == true) = true from rfl]
          simp only [↓reduceIte, List.length_cons, ih]; omega

private theorem filter_true_append (a b : List Bool) :
    ((a ++ b).filter (· == true)).length =
      (a.filter (· == true)).length + (b.filter (· == true)).length := by
  rw [List.filter_append, List.length_append]

private theorem filter_replicate_true_len (k : Nat) :
    ((List.replicate k true).filter (· == true)).length = k := by
  induction k with
  | zero => rfl
  | succ m ihm =>
      have hbt : (true == true) = true := rfl
      rw [List.replicate_succ, List.filter_cons, hbt]
      simp only [↓reduceIte, List.length_cons, ihm]

private theorem filter_replicate_false_len (k : Nat) :
    ((List.replicate k false).filter (· == true)).length = 0 := by
  induction k with
  | zero => rfl
  | succ m ihm =>
      have hbf : (false == true) = false := rfl
      rw [List.replicate_succ, List.filter_cons, hbf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ihm

private theorem atLeastWires_eval (n k : Nat) (hk : k ≤ n + 1) (x : Word) (hx : x.length = n) :
    evalMajWires ((atLeastWires n k).map (MajLit.eval x)) =
      decide (k ≤ natSumList (List.range n) (fun i => if OracleCircuit.lookup x i then 1 else 0)) := by
  unfold evalMajWires atLeastWires
  let ws := ((List.range n).map MajLit.posVar ++ List.replicate (n + 1 - k) (MajLit.const true) ++
      List.replicate k (MajLit.const false)).map (MajLit.eval x)
  have hlen : ws.length = 2 * n + 1 := by
    simp only [ws, List.length_map, List.length_append, List.length_range, List.length_replicate]; omega
  have hcnt : (ws.filter (· == true)).length =
      natSumList (List.range n) (fun i => if OracleCircuit.lookup x i then 1 else 0) + (n + 1 - k) := by
    simp only [ws, List.map_append, List.map_replicate, MajLit.eval, filter_true_append, List.map_map,
      Function.comp_def]
    rw [filter_true_count (List.range n) (fun i => OracleCircuit.lookup x i),
      filter_replicate_true_len (n + 1 - k), filter_replicate_false_len k, Nat.add_zero]
  change decide (ws.length < 2 * (ws.filter (· == true)).length) = _
  rw [hlen, hcnt]
  if h : k ≤ natSumList (List.range n) (fun i => if OracleCircuit.lookup x i then 1 else 0) then
    rw [decide_eq_true (by omega), decide_eq_true h]
  else
    rw [decide_eq_false (by omega), decide_eq_false h]

private theorem word_lookup_sum_eq_popcount : ∀ (n : Nat) (x : Word), x.length = n →
    natSumList (List.range n) (fun i => if OracleCircuit.lookup x i then 1 else 0) =
      popcount n (wordToMask x)
  | 0, x, hx => by
      obtain rfl : x = [] := List.eq_nil_of_length_eq_zero hx
      rfl
  | n + 1, x, hx => by
      cases x with
      | nil => simp only [List.length_nil, Nat.zero_ne_add_one] at hx
      | cons b xs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hx
          have ih := word_lookup_sum_eq_popcount n xs hx
          rw [natSumList_range_succ']
          have htail : natSumList (List.range n) (fun k => if OracleCircuit.lookup (b :: xs) (k + 1) then 1 else 0) =
              natSumList (List.range n) (fun k => if OracleCircuit.lookup xs k then 1 else 0) := by
            apply natSumList_congr_mem; intro k _; rfl
          rw [htail, ih, wordToMask_cons, hx]
          have hlt_xs : wordToMask xs < 2 ^ n := hx ▸ wordToMask_lt xs
          cases b with
          | false =>
              simp only [OracleCircuit.lookup, List.getElem?_cons_zero, Option.getD_some,
                Bool.false_eq_true, ↓reduceIte, Nat.zero_add, popcount_lt_pow hlt_xs]
          | true =>
              simp only [OracleCircuit.lookup, List.getElem?_cons_zero, Option.getD_some,
                ↓reduceIte, popcount_add_pow hlt_xs]

private theorem parityWord_eq_popcount_mod2 : ∀ (n : Nat) (x : Word), x.length = n →
    parityWord x = decide (popcount n (wordToMask x) % 2 ≠ 0)
  | 0, x, hx => by
      obtain rfl : x = [] := List.eq_nil_of_length_eq_zero hx
      rfl
  | n + 1, x, hx => by
      cases x with
      | nil => simp only [List.length_nil, Nat.zero_ne_add_one] at hx
      | cons b xs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hx
          have ih := parityWord_eq_popcount_mod2 n xs hx
          have hfold : parityWord (b :: xs) = xor b (parityWord xs) := by
            unfold parityWord; simp only [List.foldl_cons, Bool.false_xor]
            have hinit : ∀ (ys : Word) (init : Bool), ys.foldl xor init = xor init (ys.foldl xor false) := fun ys init => by
              induction ys generalizing init with
              | nil => simp only [List.foldl_nil, Bool.xor_false]
              | cons y ys ihy =>
                  simp only [List.foldl_cons, Bool.false_xor]
                  rw [ihy (xor init y), ihy y, Bool.xor_assoc]
            exact hinit xs b
          rw [hfold, ih, wordToMask_cons, hx]
          have hlt_xs : wordToMask xs < 2 ^ n := hx ▸ wordToMask_lt xs
          have hmod2 : popcount n (wordToMask xs) % 2 = 0 ∨ popcount n (wordToMask xs) % 2 = 1 := by
            clear * -; omega
          cases b with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, popcount_lt_pow hlt_xs,
                Bool.false_xor]
          | true =>
              simp only [↓reduceIte, popcount_add_pow hlt_xs, Bool.true_xor]
              rcases hmod2 with h0 | h1
              · have h1' : (1 + popcount n (wordToMask xs)) % 2 = 1 := by clear * - h0; omega
                simp only [h0, h1']; rfl
              · have h0' : (1 + popcount n (wordToMask xs)) % 2 = 0 := by clear * - h1; omega
                simp only [h1, h0']; rfl

private theorem maj_pair_delta (w m : Nat) :
    (if w < 2 * m ∧ w % 2 ≠ 0 then 1 else 0) +
      ((if decide (2 * m + 1 ≤ w) then 1 else 0) + (if !decide (2 * m + 2 ≤ w) then 1 else 0)) =
      1 + (if w < 2 * (m + 1) ∧ w % 2 ≠ 0 then 1 else 0) := by
  if h1 : 2 * m + 1 ≤ w then
    if h2 : 2 * m + 2 ≤ w then
      have hn1 : ¬(w < 2 * m) := Nat.not_lt.mpr (Nat.le_trans (Nat.le_succ _) h1)
      have hn2 : ¬(w < 2 * (m + 1)) := Nat.not_lt.mpr h2
      simp only [h1, h2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hn1, hn2, false_and]
    else
      have hw : w = 2 * m + 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le h2)) h1
      have hn1 : ¬(w < 2 * m) := Nat.not_lt.mpr (Nat.le_of_lt h1)
      have hlt2 : w < 2 * (m + 1) := Nat.lt_of_not_le h2
      have hmod : w % 2 ≠ 0 := by rw [hw, Nat.mul_add_mod]; exact Nat.one_ne_zero
      simp only [h1, h2, decide_true, decide_false, Bool.not_false, ↓reduceIte,
        hn1, false_and, hlt2, true_and, eq_true hmod]
  else
    have hn2 : ¬(2 * m + 2 ≤ w) := fun h => h1 (Nat.le_trans (Nat.le_succ _) h)
    have hlt2 : w < 2 * (m + 1) := Nat.lt_succ_of_lt (Nat.lt_of_not_le h1)
    simp only [h1, hn2, decide_false, Bool.false_eq_true, Bool.not_false, ↓reduceIte, hlt2, true_and]
    if hw : w < 2 * m then
      simp only [hw, true_and]; exact Nat.add_comm _ 1
    else
      have heq : w = 2 * m := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le h1)) (Nat.le_of_not_lt hw)
      have hmod : ¬(w % 2 ≠ 0) := fun h => h (heq ▸ Nat.mul_mod_right 2 m)
      simp only [hw, hmod, false_and, ↓reduceIte]

/-- `majMajParity n` computes `parityWord` on all `n`-bit inputs using `≤ n + 1` unweighted `MAJ` gates. -/
theorem majMajParity_eval (n : Nat) :
    (majMajParity n).level1.length ≤ n + 1 ∧
    ∀ x : Word, x.length = n → (majMajParity n).eval x = parityWord x := by
  have hflat_len : ∀ m : Nat,
      ((List.range m).flatMap (fun j => [(false, atLeastWires n (2 * j + 1)), (true, atLeastWires n (2 * j + 2))])).length =
        2 * m := fun m => by
    induction m with
    | zero => rfl
    | succ m ihm =>
        simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.length_append, List.length_cons, List.length_nil, ihm]; omega
  refine ⟨by simp only [majMajParity, hflat_len]; exact Nat.mul_div_le (n + 1) 2, ?_⟩
  intro x hx
  rw [parityWord_eq_popcount_mod2 n x hx]
  let w := popcount n (wordToMask x)
  have hw_le : w ≤ n := popcount_le n _
  have hw_sum : natSumList (List.range n) (fun i => if OracleCircuit.lookup x i then 1 else 0) = w :=
    word_lookup_sum_eq_popcount n x hx
  unfold MajMajCircuit.eval majMajParity
  rw [evalMajWires]
  simp only [List.append_nil, List.length_map]
  have hflat_true : ∀ m : Nat, 2 * m ≤ n + 1 →
      ((((List.range m).flatMap (fun j => [(false, atLeastWires n (2 * j + 1)), (true, atLeastWires n (2 * j + 2))])).map
        (fun g => if g.1 then !(evalMajWires (g.2.map (MajLit.eval x))) else evalMajWires (g.2.map (MajLit.eval x)))).filter (· == true)).length =
        m + if w < 2 * m ∧ w % 2 ≠ 0 then 1 else 0 := by
    intro m hm
    induction m with
    | zero => simp only [List.range_zero, List.flatMap_nil, List.map_nil, List.filter_nil, List.length_nil,
        Nat.mul_zero, Nat.not_lt_zero, false_and, ↓reduceIte]
    | succ m ihm =>
        have he1 := atLeastWires_eval n (2 * m + 1) (by clear * - hm; omega) x hx
        have he2 := atLeastWires_eval n (2 * m + 2) (by clear * - hm; omega) x hx
        rw [hw_sum] at he1 he2
        simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.map_append, List.map_cons, List.map_nil, filter_true_append,
          ihm (by clear * - hm; omega), he1, he2, Bool.false_eq_true, ↓reduceIte]
        have hf_pair : ∀ b1 b2 : Bool,
            (([b1, b2]).filter (· == true)).length = (if b1 then 1 else 0) + (if b2 then 1 else 0) :=
          fun b1 b2 => by cases b1 <;> cases b2 <;> rfl
        rw [hf_pair, Nat.add_assoc, maj_pair_delta, ← Nat.add_assoc, Nat.add_comm m 1]
  have hm_le : 2 * ((n + 1) / 2) ≤ n + 1 := Nat.mul_div_le (n + 1) 2
  rw [hflat_len ((n + 1) / 2), hflat_true ((n + 1) / 2) hm_le]
  if hodd : w % 2 ≠ 0 then
    have hw_lt : w < 2 * ((n + 1) / 2) := by clear * - hw_le hodd; omega
    simp only [hw_lt, hodd, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    rw [decide_eq_true (by clear * - hm_le hw_lt; omega), decide_eq_true hodd]
  else
    simp only [hodd, and_false, ↓reduceIte, Nat.add_zero]
    rw [decide_eq_false (Nat.lt_irrefl _), decide_eq_false hodd]

/-! ### 4.3 Pure-`Int` Minsky–Papert Symmetrization (`parity_ptf_requires_degree_n`) & `E9c = BARRIER` -/

/-- Signed integer-weighted multilinear monomial (`weight : Int`, `mask : Nat`) used in polynomial threshold functions. -/
structure IntSymTerm where
  weight : Int
  mask : Nat
  deriving DecidableEq, Repr

/-- Integer polynomial threshold function (`PTF`) on `n` Boolean inputs: a threshold `θ : Int` applied to a degree-`≤ deg` signed multilinear polynomial. -/
structure IntPTF (n : Nat) where
  threshold : Int
  terms : List IntSymTerm
  deg : Nat
  terms_wf : ∀ t ∈ terms, t.mask < 2 ^ n ∧ popcount n t.mask ≤ deg

/-- Evaluates a list of signed integer multilinear monomials `IntSymTerm` at bitmask `mask`. -/
def evalIntTermSumMask (n : Nat) (terms : List IntSymTerm) (mask : Nat) : Int :=
  terms.foldl (fun acc t => acc + if monomialMask n t.mask mask then t.weight else 0) 0

/-- Evaluates `IntPTF` `P` at bitmask `mask` (`true` iff the signed polynomial sum is `≥ P.threshold`). -/
def IntPTF.evalMask {n : Nat} (P : IntPTF n) (mask : Nat) : Bool :=
  decide (P.threshold ≤ evalIntTermSumMask n P.terms mask)

/-- Converts a `SymPlusCircuit n` whose symmetric top gate is a threshold `s ↦ (θ ≤ s)` into an equivalent `IntPTF n` of the same degree. -/
def symPlusThreshold_to_intPTF {n : Nat} (C : SymPlusCircuit n) (θ : Int)
    (_hgate : C.symGate = fun (s : Nat) => decide (θ ≤ (s : Int))) : IntPTF n where
  threshold := θ
  terms := C.terms.map (fun t => ⟨(t.weight : Int), t.mask⟩)
  deg := C.deg
  terms_wf := by
    intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    exact ⟨(C.terms_wf u hu).1, (C.terms_wf u hu).2.1⟩

private def subsetHitCount (n s w : Nat) : Nat :=
  (List.range (2 ^ n)).countP (fun m => decide (popcount n m = w) && monomialMask n s m)

private theorem countP_append_list {α : Type} (l₁ l₂ : List α) (p : α → Bool) :
    (l₁ ++ l₂).countP p = l₁.countP p + l₂.countP p :=
  List.countP_append

private theorem list_countP_eq_zero_of {α : Type} (p : α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, p a = false) → l.countP p = 0
  | [], _ => rfl
  | a :: l, h => by
      have ha : p a = false := h a (List.mem_cons_self ..)
      simp only [List.countP_cons, ha, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact list_countP_eq_zero_of p l (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem subsetHitCount_eq_choose : ∀ (n s w : Nat), s < 2 ^ n →
    subsetHitCount n s w = if popcount n s ≤ w then Nat.choose (n - popcount n s) (w - popcount n s) else 0
  | 0, s, w, hs => by
      have hs0 : s = 0 := by omega
      subst hs0
      unfold subsetHitCount
      cases w with
      | zero => rfl
      | succ w' => rw [popcount_zero]; simp only [Nat.zero_le, ↓reduceIte]; rfl
  | n + 1, s, w, hs => by
      unfold subsetHitCount
      rw [Nat.pow_succ, Nat.mul_two, List.range_add, countP_append_list]
      have hsec : ((List.range (2 ^ n)).map (2 ^ n + ·)).countP
          (fun m => decide (popcount (n + 1) m = w) && monomialMask (n + 1) s m) =
          match w with
          | 0 => 0
          | w' + 1 => (List.range (2 ^ n)).countP
              (fun r => decide (popcount n r = w') && monomialMask n (s % 2 ^ n) r) := by
        rw [List.countP_map]
        cases w with
        | zero =>
            exact list_countP_eq_zero_of _ _ (fun r _ => by
              have hge : 2 ^ n ≤ 2 ^ n + r := Nat.le_add_right _ _
              have hf : decide (1 + popcount n ((2 ^ n + r) % 2 ^ n) = 0) = false :=
                decide_eq_false (by omega)
              simp only [Function.comp_apply, popcount, hge, ↓reduceIte, hf, Bool.false_and])
        | succ w' =>
            apply List.countP_congr
            intro r hr
            have hr_lt : r < 2 ^ n := List.mem_range.mp hr
            have hge : 2 ^ n ≤ 2 ^ n + r := Nat.le_add_right _ _
            have hmod : (2 ^ n + r) % 2 ^ n = r := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr_lt]
            simp only [Function.comp_def, popcount, hge, ↓reduceIte, hmod]
            rw [monomialMask, decide_eq_true hge]
            simp only [Bool.or_true, Bool.true_and, Nat.add_comm 1, Nat.add_right_cancel_iff, hmod]
      if hs_bit : 2 ^ n ≤ s then
        have hfst0 : (List.range (2 ^ n)).countP
            (fun m => decide (popcount (n + 1) m = w) && monomialMask (n + 1) s m) = 0 := by
          apply list_countP_eq_zero_of
          intro m hm
          have hm_lt : m < 2 ^ n := List.mem_range.mp hm
          have hnot_m : ¬(2 ^ n ≤ m) := Nat.not_le.mpr hm_lt
          simp only [monomialMask, decide_eq_true hs_bit, Bool.not_true, decide_eq_false hnot_m,
            Bool.or_self, Bool.false_and, Bool.and_false]
        rw [hfst0, Nat.zero_add, hsec]
        obtain ⟨hs_r, hs_mod⟩ := split_two_pow_succ hs hs_bit
        have ih := subsetHitCount_eq_choose n (s % 2 ^ n)
        simp only [subsetHitCount] at ih
        simp only [popcount, hs_bit, ↓reduceIte]
        cases w with
        | zero =>
            have hne0 : ¬(1 + popcount n (s % 2 ^ n) ≤ 0) := by omega
            simp only [hne0, ↓reduceIte]
        | succ w' =>
            dsimp only
            rw [ih w' (hs_mod ▸ hs_r)]
            if hkw : popcount n (s % 2 ^ n) ≤ w' then
              simp only [hkw, Nat.add_comm 1, Nat.succ_le_succ_iff, ↓reduceIte, Nat.succ_sub_succ]
            else
              simp only [hkw, Nat.add_comm 1, Nat.succ_le_succ_iff, ↓reduceIte]
      else
        have hs_lt : s < 2 ^ n := Nat.lt_of_not_le hs_bit
        have hfst : (List.range (2 ^ n)).countP
            (fun m => decide (popcount (n + 1) m = w) && monomialMask (n + 1) s m) =
            (List.range (2 ^ n)).countP (fun m => decide (popcount n m = w) && monomialMask n s m) := by
          apply List.countP_congr
          intro m hm
          have hm_lt : m < 2 ^ n := List.mem_range.mp hm
          simp only [popcount, ↓reduceIte, Nat.not_le.mpr hm_lt, Nat.zero_add,
            Nat.mod_eq_of_lt hm_lt, monomialMask_lt_pow hs_lt]
        rw [hfst, hsec, Nat.mod_eq_of_lt hs_lt]
        have ih_w := subsetHitCount_eq_choose n s w hs_lt
        simp only [subsetHitCount] at ih_w
        simp only [popcount, hs_bit, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt hs_lt]
        rw [ih_w]
        cases w with
        | zero =>
            rw [Nat.add_zero]
            if hk0 : popcount n s ≤ 0 then
              have h0 : popcount n s = 0 := Nat.eq_zero_of_le_zero hk0
              simp only [h0, Nat.le_refl, ↓reduceIte, Nat.sub_zero, Nat.choose_zero_right]
            else
              simp only [hk0, ↓reduceIte]
        | succ w' =>
            have ih_w' := subsetHitCount_eq_choose n s w' hs_lt
            simp only [subsetHitCount] at ih_w'
            dsimp only
            rw [ih_w']
            have hk_le : popcount n s ≤ n := popcount_le n s
            if hkw' : popcount n s ≤ w' then
              have hkw : popcount n s ≤ w' + 1 := Nat.le_succ_of_le hkw'
              simp only [hkw, hkw', ↓reduceIte]
              rw [Nat.sub_add_comm hkw', Nat.sub_add_comm hk_le, Nat.choose_succ_succ, Nat.add_comm]
            else if hkeq : popcount n s = w' + 1 then
              simp only [hkeq, Nat.le_refl, ↓reduceIte, Nat.not_le.mpr (Nat.lt_succ_self _),
                Nat.add_zero, Nat.sub_self, Nat.choose_zero_right]
            else
              have hno : ¬(popcount n s ≤ w' + 1) := by clear * - hkw' hkeq; omega
              simp only [hkw', hno, ↓reduceIte]

private def fallingFactNat : Nat → Nat → Nat
  | _, 0 => 1
  | x, k + 1 => x * fallingFactNat (x - 1) k

private theorem fallingFactNat_pos : ∀ (n d : Nat), d ≤ n → 0 < fallingFactNat n d
  | _, 0, _ => Nat.zero_lt_one
  | n + 1, d + 1, h => Nat.mul_pos (Nat.succ_pos _) (fallingFactNat_pos n d (Nat.le_of_succ_le_succ h))
  | 0, _ + 1, h => by cases h

private theorem fallingFactNat_zero_of_lt : ∀ (w k : Nat), w < k → fallingFactNat w k = 0
  | 0, k + 1, _ => by simp only [fallingFactNat, Nat.zero_mul]
  | w + 1, k + 1, h => by
      simp only [fallingFactNat, Nat.add_sub_cancel, fallingFactNat_zero_of_lt w k (Nat.lt_of_succ_lt_succ h), Nat.mul_zero]
  | _, 0, h => absurd h (Nat.not_lt_zero _)

private theorem fallingFactNat_mul_choose : ∀ (k n w : Nat), k ≤ n → w ≤ n →
    fallingFactNat n k * (if k ≤ w then Nat.choose (n - k) (w - k) else 0) =
      Nat.choose n w * fallingFactNat w k
  | 0, n, w, _, _ => by simp only [fallingFactNat, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.one_mul, Nat.mul_one]
  | k + 1, n, w, hkn, hwn => by
      if hkw : k + 1 ≤ w then
        cases n with
        | zero => exact absurd hkn (Nat.not_le_of_gt (Nat.succ_pos _))
        | succ n' =>
            cases w with
            | zero => exact absurd hkw (Nat.not_le_of_gt (Nat.succ_pos _))
            | succ w' =>
                have ih := fallingFactNat_mul_choose k n' w' (Nat.le_of_succ_le_succ hkn) (Nat.le_of_succ_le_succ hwn)
                simp only [hkw, ↓reduceIte, fallingFactNat, Nat.add_sub_cancel]
                rw [Nat.succ_sub_succ, Nat.succ_sub_succ, Nat.mul_assoc,
                  show fallingFactNat n' k * Nat.choose (n' - k) (w' - k) =
                    fallingFactNat n' k * (if k ≤ w' then Nat.choose (n' - k) (w' - k) else 0) from by
                      have hkw' : k ≤ w' := Nat.le_of_succ_le_succ hkw
                      simp only [hkw', ↓reduceIte],
                  ih, ← Nat.mul_assoc, ← succ_mul_choose_succ n' w',
                  Nat.mul_comm (w' + 1), Nat.mul_assoc]
      else
        have hlt : w < k + 1 := Nat.lt_of_not_le hkw
        simp only [hkw, ↓reduceIte, Nat.mul_zero, fallingFactNat_zero_of_lt w (k + 1) hlt]

private theorem fallingFactNat_split : ∀ (k n d : Nat), k ≤ d → d ≤ n →
    fallingFactNat n k * fallingFactNat (n - k) (d - k) = fallingFactNat n d
  | 0, n, d, _, _ => by simp only [fallingFactNat, Nat.sub_zero, Nat.one_mul]
  | k + 1, n, d, hkd, hdn => by
      cases n with
      | zero => omega
      | succ n' =>
          cases d with
          | zero => omega
          | succ d' =>
              have ih := fallingFactNat_split k n' d' (by omega) (by omega)
              simp only [fallingFactNat, Nat.add_sub_cancel]
              rw [show n' + 1 - (k + 1) = n' - k from by omega,
                show d' + 1 - (k + 1) = d' - k from by omega, Nat.mul_assoc, ih]

private def evalUnivarInt : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalUnivarInt cs x

private def univarIntAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: univarIntAdd xs ys

private def univarIntScale (c : Int) (xs : List Int) : List Int :=
  xs.map (c * ·)

private def univarIntMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, bs => univarIntAdd (univarIntScale a bs) (0 :: univarIntMul as bs)

private theorem evalUnivarInt_add : ∀ xs ys x,
    evalUnivarInt (univarIntAdd xs ys) x = evalUnivarInt xs x + evalUnivarInt ys x
  | [], ys, _ => by simp only [univarIntAdd, evalUnivarInt, Int.zero_add]
  | _ :: _, [], _ => by simp only [univarIntAdd, evalUnivarInt, Int.add_zero]
  | a :: xs, b :: ys, x => by
      simp only [univarIntAdd, evalUnivarInt, evalUnivarInt_add xs ys x, Int.mul_add]
      rw [Int.add_assoc a b, Int.add_left_comm b, ← Int.add_assoc a]

private theorem evalUnivarInt_scale : ∀ c xs x,
    evalUnivarInt (univarIntScale c xs) x = c * evalUnivarInt xs x
  | _, [], _ => by simp only [univarIntScale, List.map_nil, evalUnivarInt, Int.mul_zero]
  | c, a :: as, x => by
      change c * a + x * evalUnivarInt (univarIntScale c as) x = c * (a + x * evalUnivarInt as x)
      rw [evalUnivarInt_scale c as x, Int.mul_add, Int.mul_left_comm c x]

private theorem evalUnivarInt_mul : ∀ xs ys x,
    evalUnivarInt (univarIntMul xs ys) x = evalUnivarInt xs x * evalUnivarInt ys x
  | [], _, _ => by simp only [univarIntMul, evalUnivarInt, Int.zero_mul]
  | a :: as, bs, x => by
      simp only [univarIntMul, evalUnivarInt_add, evalUnivarInt_scale, evalUnivarInt,
        evalUnivarInt_mul as bs x, Int.zero_add, Int.add_mul, Int.mul_assoc]

private theorem univarIntAdd_len : ∀ xs ys, (univarIntAdd xs ys).length ≤ max xs.length ys.length
  | [], ys => Nat.le_max_right _ _
  | _ :: _, [] => Nat.le_max_left _ _
  | _ :: xs, _ :: ys => by
      simp only [univarIntAdd, List.length_cons]
      have ih := univarIntAdd_len xs ys; omega

private theorem univarIntMul_len : ∀ xs ys d e,
    xs.length ≤ d + 1 → ys.length ≤ e + 1 → (univarIntMul xs ys).length ≤ d + e + 1
  | [], _, _, _, _, _ => Nat.zero_le _
  | a :: as, bs, d, e, hxs, hys => by
      cases as with
      | nil =>
          simp only [univarIntMul]
          have ha := univarIntAdd_len (univarIntScale a bs) [0]
          have hs : (univarIntScale a bs).length = bs.length := by simp only [univarIntScale, List.length_map]
          simp only [List.length_singleton, hs] at ha; omega
      | cons a' as' =>
          cases d with
          | zero => exact absurd (Nat.le_of_succ_le_succ hxs) (Nat.not_succ_le_zero _)
          | succ d' =>
              have ih := univarIntMul_len (a' :: as') bs d' e (Nat.le_of_succ_le_succ hxs) hys
              have hm : univarIntMul (a :: a' :: as') bs =
                  univarIntAdd (univarIntScale a bs) (0 :: univarIntMul (a' :: as') bs) := rfl
              rw [hm]
              have ha := univarIntAdd_len (univarIntScale a bs) (0 :: univarIntMul (a' :: as') bs)
              have hs : (univarIntScale a bs).length = bs.length := by simp only [univarIntScale, List.length_map]
              simp only [List.length_cons, hs] at ha; omega

private def fallingFactPoly : Nat → List Int
  | 0 => [1]
  | k + 1 => univarIntMul (fallingFactPoly k) [-(k : Int), 1]

private theorem fallingFactPoly_len : ∀ k, (fallingFactPoly k).length ≤ k + 1
  | 0 => Nat.le_refl 1
  | k + 1 => by
      have ih := fallingFactPoly_len k
      exact univarIntMul_len (fallingFactPoly k) [-(k : Int), 1] k 1 ih (show ([-(k : Int), 1] : List Int).length ≤ 1 + 1 from Nat.le_refl 2)

private theorem fallingFactNat_step : ∀ x y : Nat, y ≤ x →
    fallingFactNat x (y + 1) = fallingFactNat x y * (x - y)
  | x, 0, _ => by simp only [fallingFactNat, Nat.sub_zero, Nat.one_mul, Nat.mul_one]
  | 0, y' + 1, hy => absurd hy (Nat.not_succ_le_zero _)
  | x' + 1, y' + 1, hy => by
      change (x' + 1) * fallingFactNat x' (y' + 1) =
        (x' + 1) * fallingFactNat x' y' * (x' + 1 - (y' + 1))
      rw [fallingFactNat_step x' y' (Nat.le_of_succ_le_succ hy), Nat.succ_sub_succ_eq_sub, Nat.mul_assoc]

private theorem fallingFactPoly_eval : ∀ (k w : Nat),
    evalUnivarInt (fallingFactPoly k) (w : Int) = (fallingFactNat w k : Int)
  | 0, _ => rfl
  | k + 1, w => by
      simp only [fallingFactPoly, evalUnivarInt_mul, fallingFactPoly_eval k w]
      have hlin : evalUnivarInt [-(k : Int), 1] (w : Int) = (w : Int) - (k : Int) := by
        simp only [evalUnivarInt, Int.mul_zero, Int.add_zero, Int.mul_one]
        rw [Int.add_comm, Int.sub_eq_add_neg]
      rw [hlin]
      if hkw : k ≤ w then
        rw [fallingFactNat_step w k hkw, Int.natCast_mul, Int.ofNat_sub hkw]
      else
        have hlt : w < k := Nat.lt_of_not_le hkw
        rw [fallingFactNat_zero_of_lt w k hlt, fallingFactNat_zero_of_lt w (k + 1) (Nat.lt_succ_of_lt hlt),
          Int.natCast_zero, Int.zero_mul]

private def monomInt : Nat → List Int
  | 0 => [1]
  | k + 1 => 0 :: monomInt k

private theorem monomInt_len : ∀ k, (monomInt k).length = k + 1
  | 0 => rfl
  | k + 1 => by simp only [monomInt, List.length_cons, monomInt_len k]

private theorem monomInt_eval : ∀ k x, evalUnivarInt (monomInt k) x = x ^ k
  | 0, _ => by simp only [monomInt, evalUnivarInt, Int.mul_zero, Int.add_zero, Int.pow_zero]
  | k + 1, x => by
      simp only [monomInt, evalUnivarInt, monomInt_eval k x, Int.zero_add, Int.pow_succ, Int.mul_comm]

private def diffMonomInt : Nat → List Int
  | 0 => []
  | 1 => [1]
  | k + 2 => univarIntAdd (univarIntMul [1, 1] (diffMonomInt (k + 1))) (monomInt (k + 1))

private theorem diffMonomInt_len : ∀ k, (diffMonomInt k).length ≤ k
  | 0 => Nat.le_refl 0
  | 1 => Nat.le_refl 1
  | k + 2 => by
      have ih := diffMonomInt_len (k + 1)
      simp only [diffMonomInt]
      refine Nat.le_trans (univarIntAdd_len _ _) (Nat.max_le.mpr ⟨?_, by rw [monomInt_len]⟩)
      exact (univarIntMul_len [1, 1] (diffMonomInt (k + 1)) 1 k (Nat.le_refl _) ih).trans (by rw [Nat.add_comm 1 k])

private theorem diffMonomInt_eval : ∀ k x, evalUnivarInt (diffMonomInt k) x = (x + 1) ^ k - x ^ k
  | 0, _ => by simp only [diffMonomInt, evalUnivarInt, Int.pow_zero, Int.sub_self]
  | 1, x => by
      simp only [diffMonomInt, evalUnivarInt, Int.mul_zero, Int.add_zero, Int.pow_one, Int.add_comm x 1, Int.add_sub_cancel]
  | k + 2, x => by
      simp only [diffMonomInt, evalUnivarInt_add, evalUnivarInt_mul,
        diffMonomInt_eval (k + 1) x, monomInt_eval]
      have hlin : evalUnivarInt [1, 1] x = x + 1 := by
        simp only [evalUnivarInt, Int.mul_zero, Int.add_zero, Int.mul_one]; omega
      have hxp : (x + 1) ^ (k + 1) * (x + 1) = (x + 1) ^ (k + 2) :=
        (Int.pow_succ (x + 1) (k + 1)).symm
      have hx2 : x * x ^ (k + 1) = x ^ (k + 2) := by
        rw [Int.mul_comm, ← Int.pow_succ x (k + 1)]
      rw [hlin, Int.mul_sub, Int.add_mul x 1 (x ^ (k + 1)), Int.one_mul,
        Int.mul_comm (x + 1) ((x + 1) ^ (k + 1)), hxp, hx2]
      omega

private def univarIntDiffAux : Nat → List Int → List Int
  | _, [] => []
  | k, c :: cs => univarIntAdd (univarIntScale c (diffMonomInt k)) (univarIntDiffAux (k + 1) cs)

private theorem univarIntDiffAux_len : ∀ (cs : List Int) (k d : Nat),
    cs ≠ [] → k + cs.length ≤ d + 1 → (univarIntDiffAux k cs).length ≤ d
  | [], _, _, hne, _ => absurd rfl hne
  | [c], k, d, _, hle => by
      have hadd_nil : ∀ xs : List Int, univarIntAdd xs [] = xs := fun xs => by cases xs <;> rfl
      simp only [univarIntDiffAux, hadd_nil, List.length_cons, List.length_nil] at hle ⊢
      have hs : (univarIntScale c (diffMonomInt k)).length = (diffMonomInt k).length := by
        simp only [univarIntScale, List.length_map]
      rw [hs]
      exact Nat.le_trans (diffMonomInt_len k) (by clear * - hle; omega)
  | c :: c' :: cs, k, d, _, hle => by
      have ih := univarIntDiffAux_len (c' :: cs) (k + 1) d (List.cons_ne_nil _ _)
        (by simp only [List.length_cons] at hle ⊢; clear * - hle; omega)
      simp only [univarIntDiffAux]
      refine Nat.le_trans (univarIntAdd_len _ _) (Nat.max_le.mpr ⟨?_, ih⟩)
      have hs : (univarIntScale c (diffMonomInt k)).length = (diffMonomInt k).length := by
        simp only [univarIntScale, List.length_map]
      rw [hs]
      simp only [List.length_cons] at hle
      exact Nat.le_trans (diffMonomInt_len k) (by clear * - hle; omega)

private theorem univarIntDiffAux_eval : ∀ (cs : List Int) (k : Nat) (x : Int),
    evalUnivarInt (univarIntDiffAux k cs) x =
      (x + 1) ^ k * evalUnivarInt cs (x + 1) - x ^ k * evalUnivarInt cs x
  | [], _, _ => by simp only [univarIntDiffAux, evalUnivarInt, Int.mul_zero, Int.sub_self]
  | c :: cs, k, x => by
      simp only [univarIntDiffAux, evalUnivarInt_add, evalUnivarInt_scale, diffMonomInt_eval,
        univarIntDiffAux_eval cs (k + 1) x, evalUnivarInt]
      rw [Int.mul_sub c, Int.mul_add ((x + 1) ^ k) c, Int.mul_add (x ^ k) c,
        Int.mul_comm c ((x + 1) ^ k), Int.mul_comm c (x ^ k),
        ← Int.mul_assoc ((x + 1) ^ k) (x + 1), ← Int.pow_succ (x + 1) k,
        ← Int.mul_assoc (x ^ k) x, ← Int.pow_succ x k,
        show k.succ = k + 1 from rfl]
      omega

private def univarIntDiff (cs : List Int) : List Int :=
  univarIntDiffAux 0 cs

private theorem univarIntDiff_len (cs : List Int) (d : Nat) (hle : cs.length ≤ d + 1) :
    (univarIntDiff cs).length ≤ d := by
  cases cs with
  | nil => exact Nat.zero_le d
  | cons c cs =>
      exact univarIntDiffAux_len (c :: cs) 0 d (List.cons_ne_nil _ _) (by rw [Nat.zero_add]; exact hle)

private theorem univarIntDiff_eval (cs : List Int) (x : Int) :
    evalUnivarInt (univarIntDiff cs) x = evalUnivarInt cs (x + 1) - evalUnivarInt cs x := by
  simp only [univarIntDiff, univarIntDiffAux_eval, Int.pow_zero, Int.one_mul]

private def AlternatesOn (u : List Int) (m : Nat) : Prop :=
  ∀ w : Nat, w ≤ m → (w % 2 = 0 → evalUnivarInt u (w : Int) < 0) ∧
    (w % 2 = 1 → 0 < evalUnivarInt u (w : Int))

private theorem no_alternating_deg_lt : ∀ (d : Nat) (u : List Int),
    u.length ≤ d + 1 → AlternatesOn u (d + 1) → False
  | 0, u, hlen, halt => by
      have h0 := (halt 0 (Nat.zero_le 1)).1 rfl
      have h1 := (halt 1 (Nat.le_refl 1)).2 rfl
      cases u with
      | nil => simp only [evalUnivarInt] at h0; omega
      | cons c cs =>
          cases cs with
          | nil => simp only [evalUnivarInt, Int.mul_zero, Int.add_zero] at h0 h1; omega
          | cons _ _ => simp only [List.length_cons] at hlen; omega
  | d + 1, u, hlen, halt => by
      let u' := univarIntScale (-1) (univarIntDiff u)
      have hlen' : u'.length ≤ d + 1 := by
        simp only [u', univarIntScale, List.length_map]
        exact univarIntDiff_len u (d + 1) hlen
      have halt' : AlternatesOn u' (d + 1) := by
        intro w hw
        have hw1 : w ≤ d + 2 := Nat.le_succ_of_le hw
        have hws : w + 1 ≤ d + 2 := Nat.succ_le_succ hw
        have hev : evalUnivarInt u' (w : Int) = evalUnivarInt u (w : Int) - evalUnivarInt u ((w + 1 : Nat) : Int) := by
          simp only [u', evalUnivarInt_scale, univarIntDiff_eval, Int.natCast_add, Int.natCast_one]
          clear * -; omega
        constructor
        · intro he
          have ha := (halt w hw1).1 he
          have hb := (halt (w + 1) hws).2 (by clear * - he; omega)
          clear * - hev ha hb; omega
        · intro ho
          have ha := (halt w hw1).2 ho
          have hb := (halt (w + 1) hws).1 (by clear * - ho; omega)
          clear * - hev ha hb; omega
      exact no_alternating_deg_lt d u' hlen' halt'

private def intSumList {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldl (fun acc a => acc + f a) 0

private theorem intSumList_shift {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc a => acc + f a) init = init + intSumList l f := by
  induction l generalizing init with
  | nil => simp only [intSumList, List.foldl_nil, Int.add_zero]
  | cons a l ih =>
      simp only [intSumList, List.foldl_cons, Int.zero_add] at ih ⊢
      rw [ih (init + f a), ih (f a), Int.add_assoc]

@[simp] private theorem intSumList_nil {α : Type} (f : α → Int) : intSumList [] f = 0 := rfl

@[simp] private theorem intSumList_cons {α : Type} (a : α) (l : List α) (f : α → Int) :
    intSumList (a :: l) f = f a + intSumList l f := by
  simp only [intSumList, List.foldl_cons, Int.zero_add]; exact intSumList_shift l f (f a)

private theorem intSumList_add {α : Type} (l : List α) (f g : α → Int) :
    intSumList l (fun a => f a + g a) = intSumList l f + intSumList l g := by
  induction l with | nil => rfl | cons a l ih => simp only [intSumList_cons, ih]; omega

private theorem intSumList_le {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ a ∈ l, f a ≤ g a) : intSumList l f ≤ intSumList l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a l ih =>
      simp only [intSumList_cons]
      exact Int.add_le_add (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem intSumList_const_if (l : List Nat) (p : Nat → Bool) (c : Int) :
    intSumList l (fun m => if p m then c else 0) = (l.countP p : Int) * c := by
  induction l with
  | nil => simp only [intSumList_nil, List.countP_nil, Int.natCast_zero, Int.zero_mul]
  | cons a l ih =>
      simp only [intSumList_cons, List.countP_cons, ih]
      cases hp : p a <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero,
        Nat.add_zero, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_comm]

private theorem evalIntTermSumMask_cons (n : Nat) (t : IntSymTerm) (ts : List IntSymTerm) (mask : Nat) :
    evalIntTermSumMask n (t :: ts) mask =
      (if monomialMask n t.mask mask then t.weight else 0) + evalIntTermSumMask n ts mask := by
  have hsh : ∀ (us : List IntSymTerm) (init : Int),
      us.foldl (fun acc u => acc + if monomialMask n u.mask mask then u.weight else 0) init =
        init + evalIntTermSumMask n us mask := by
    intro us init
    induction us generalizing init with
    | nil => simp only [evalIntTermSumMask, List.foldl_nil, Int.add_zero]
    | cons u us ih =>
        unfold evalIntTermSumMask at ih ⊢
        rw [List.foldl_cons]
        rw [ih (init + if monomialMask n u.mask mask then u.weight else 0),
          List.foldl_cons, Int.zero_add,
          ih (if monomialMask n u.mask mask then u.weight else 0), Int.add_assoc]
  unfold evalIntTermSumMask
  rw [List.foldl_cons, Int.zero_add]
  exact hsh ts _

private def symPolyInt (n d : Nat) : List IntSymTerm → List Int
  | [] => []
  | t :: ts =>
      univarIntAdd
        (univarIntScale (t.weight * (fallingFactNat (n - popcount n t.mask) (d - popcount n t.mask) : Int))
          (fallingFactPoly (popcount n t.mask)))
        (symPolyInt n d ts)

private theorem symPolyInt_len (n d : Nat) : ∀ ts : List IntSymTerm,
    (∀ t ∈ ts, t.mask < 2 ^ n ∧ popcount n t.mask ≤ d) → (symPolyInt n d ts).length ≤ d + 1
  | [], _ => Nat.zero_le _
  | t :: ts, hts => by
      have ht := hts t (List.mem_cons_self ..)
      have ih := symPolyInt_len n d ts (fun u hu => hts u (List.mem_cons_of_mem _ hu))
      simp only [symPolyInt]
      refine Nat.le_trans (univarIntAdd_len _ _) (Nat.max_le.mpr ⟨?_, ih⟩)
      simp only [univarIntScale, List.length_map]
      exact Nat.le_trans (fallingFactPoly_len _) (by omega)

private theorem symPolyInt_spec (n d w : Nat) (hdn : d ≤ n) (hwn : w ≤ n) :
    ∀ ts : List IntSymTerm,
      (∀ t ∈ ts, t.mask < 2 ^ n ∧ popcount n t.mask ≤ d) →
      (fallingFactNat n d : Int) *
        intSumList (List.range (2 ^ n)) (fun m => if decide (popcount n m = w) then evalIntTermSumMask n ts m else 0) =
        (Nat.choose n w : Int) * evalUnivarInt (symPolyInt n d ts) (w : Int)
  | [], _ => by
      have hz : intSumList (List.range (2 ^ n)) (fun m => if decide (popcount n m = w) then (0 : Int) else 0) = 0 := by
        have hind : ∀ l : List Nat, intSumList l (fun m => if decide (popcount n m = w) then (0 : Int) else 0) = 0 := fun l => by
          induction l with | nil => rfl | cons _ l ih => rw [intSumList_cons, ih, ite_self, Int.add_zero]
        exact hind (List.range (2 ^ n))
      simp only [evalIntTermSumMask, List.foldl_nil, hz, symPolyInt, evalUnivarInt, Int.mul_zero]
  | t :: ts, hts => by
      have ht := hts t (List.mem_cons_self ..)
      have ih := symPolyInt_spec n d w hdn hwn ts (fun u hu => hts u (List.mem_cons_of_mem _ hu))
      have hsplit_sum :
          intSumList (List.range (2 ^ n)) (fun m => if decide (popcount n m = w) then evalIntTermSumMask n (t :: ts) m else 0) =
            intSumList (List.range (2 ^ n)) (fun m => if decide (popcount n m = w) && monomialMask n t.mask m then t.weight else 0) +
            intSumList (List.range (2 ^ n)) (fun m => if decide (popcount n m = w) then evalIntTermSumMask n ts m else 0) := by
        rw [← intSumList_add]
        have hcongr : ∀ l : List Nat, intSumList l (fun m => if decide (popcount n m = w) then evalIntTermSumMask n (t :: ts) m else 0) =
            intSumList l (fun m => (if decide (popcount n m = w) && monomialMask n t.mask m then t.weight else 0) +
              (if decide (popcount n m = w) then evalIntTermSumMask n ts m else 0)) := fun l => by
          induction l with
          | nil => rfl
          | cons m l ihl =>
              rw [intSumList_cons, intSumList_cons, ihl, evalIntTermSumMask_cons]
              cases hd : decide (popcount n m = w) <;> cases hm : monomialMask n t.mask m <;>
                simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                  Int.zero_add, Int.add_zero]
        exact hcongr (List.range (2 ^ n))
      rw [hsplit_sum, Int.mul_add, ih, symPolyInt, evalUnivarInt_add, evalUnivarInt_scale,
        fallingFactPoly_eval, Int.mul_add]
      congr 1
      rw [intSumList_const_if]
      change (fallingFactNat n d : Int) * ((subsetHitCount n t.mask w : Int) * t.weight) = _
      rw [subsetHitCount_eq_choose n t.mask w ht.1]
      have hff : fallingFactNat n d * (if popcount n t.mask ≤ w then Nat.choose (n - popcount n t.mask) (w - popcount n t.mask) else 0) =
          Nat.choose n w * (fallingFactNat w (popcount n t.mask) * fallingFactNat (n - popcount n t.mask) (d - popcount n t.mask)) := by
        rw [← fallingFactNat_split (popcount n t.mask) n d ht.2 hdn,
          Nat.mul_assoc, Nat.mul_comm (fallingFactNat (n - popcount n t.mask) (d - popcount n t.mask)),
          ← Nat.mul_assoc, fallingFactNat_mul_choose (popcount n t.mask) n w (Nat.le_trans ht.2 hdn) hwn,
          Nat.mul_assoc]
      have hff_int : (fallingFactNat n d : Int) *
          ((if popcount n t.mask ≤ w then Nat.choose (n - popcount n t.mask) (w - popcount n t.mask) else 0 : Nat) : Int) =
          (Nat.choose n w : Int) * ((fallingFactNat w (popcount n t.mask) : Int) *
            (fallingFactNat (n - popcount n t.mask) (d - popcount n t.mask) : Int)) := by
        rw [← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul, hff]
      rw [← Int.mul_assoc, hff_int, Int.mul_assoc (Nat.choose n w : Int), Int.mul_comm _ t.weight,
        Int.mul_assoc, Int.mul_comm (fallingFactNat w (popcount n t.mask) : Int), ← Int.mul_assoc t.weight]

/-- **Pure-`Int` Minsky–Papert (`1969`) Degree-`n` Lower Bound (`parity_ptf_requires_degree_n`, `Classical.choice`-free):**
Any integer-polynomial threshold (`IntPTF` / `THR ∘ AND_d`) computing `majMajParity n` (`PARITY`)
on `{0, 1}^n` MUST have degree **`n ≤ P.deg`** (and therefore cannot have sublinear degree). -/
theorem parity_ptf_requires_degree_n (n : Nat) (P : IntPTF n)
    (hcomp : ∀ x : Word, x.length = n → P.evalMask (wordToMask x) = (majMajParity n).eval x) :
    n ≤ P.deg := by
  if hdn : n ≤ P.deg then
    exact hdn
  else
    exfalso
    have hlt : P.deg < n := Nat.lt_of_not_le hdn
    have hdn_le : P.deg ≤ n := Nat.le_of_lt hlt
    have hCd_pos : (0 : Int) < (fallingFactNat n P.deg : Int) :=
      Int.natCast_pos.mpr (fallingFactNat_pos n P.deg hdn_le)
    let C_d : Int := (fallingFactNat n P.deg : Int)
    let S := symPolyInt n P.deg P.terms
    let T := univarIntAdd (univarIntScale 2 (univarIntAdd S [-(C_d * P.threshold)])) [1]
    have hT_len : T.length ≤ P.deg + 1 := by
      simp only [T]
      refine Nat.le_trans (univarIntAdd_len _ _) (Nat.max_le.mpr ⟨?_, Nat.le_add_left 1 P.deg⟩)
      simp only [univarIntScale, List.length_map]
      refine Nat.le_trans (univarIntAdd_len _ _) (Nat.max_le.mpr ⟨symPolyInt_len n P.deg P.terms P.terms_wf, Nat.le_add_left 1 P.deg⟩)
    have hparity_mask : ∀ mask < 2 ^ n, P.evalMask mask = decide (popcount n mask % 2 ≠ 0) := by
      intro mask hm
      let w := maskToWord n mask
      have hw := maskToWord_length n mask
      have h1 := hcomp w hw
      rw [wordToMask_maskToWord n mask hm] at h1
      rw [h1, (majMajParity_eval n).2 w hw, parityWord_eq_popcount_mod2 n w hw,
        wordToMask_maskToWord n mask hm]
    have hT_alt : AlternatesOn T (P.deg + 1) := by
      intro w hw
      have hwn : w ≤ n := Nat.le_trans hw hlt
      have hch_pos : (0 : Int) < (Nat.choose n w : Int) := Int.natCast_pos.mpr (Nat.choose_pos hwn)
      have hsym := symPolyInt_spec n P.deg w hdn_le hwn P.terms P.terms_wf
      have hcount0 : (List.range (2 ^ n)).countP (fun m => decide (popcount n m = w)) = Nat.choose n w := by
        have hz := subsetHitCount_eq_choose n 0 w Nat.one_le_two_pow
        rw [popcount_zero n, Nat.sub_zero, Nat.sub_zero] at hz
        simp only [Nat.zero_le, ↓reduceIte] at hz
        have heq_cnt : (List.range (2 ^ n)).countP (fun m => decide (popcount n m = w)) = subsetHitCount n 0 w := by
          apply List.countP_congr; intro m _; rw [monomialMask_zero, Bool.and_true]
        exact heq_cnt.trans hz
      have hT_eval : evalUnivarInt T (w : Int) = 2 * (evalUnivarInt S (w : Int) - C_d * P.threshold) + 1 := by
        simp only [T, evalUnivarInt_add, evalUnivarInt_scale, evalUnivarInt, Int.mul_zero, Int.add_zero,
          ← Int.sub_eq_add_neg]
      constructor
      · intro heven
        have hsum_ub : intSumList (List.range (2 ^ n))
            (fun m => if decide (popcount n m = w) then evalIntTermSumMask n P.terms m else 0) ≤
            (Nat.choose n w : Int) * (P.threshold - 1) := by
          rw [← hcount0, ← intSumList_const_if (List.range (2 ^ n)) (fun m => decide (popcount n m = w)) (P.threshold - 1)]
          apply intSumList_le
          intro m hm
          have hm_lt : m < 2 ^ n := List.mem_range.mp hm
          if hmw : popcount n m = w then
            simp only [hmw, decide_true, ↓reduceIte]
            have hpe := hparity_mask m hm_lt
            have hfalse : P.evalMask m = false := by
              rw [hpe, hmw]; exact decide_eq_false (by clear * - heven; omega)
            simp only [IntPTF.evalMask, decide_eq_false_iff_not] at hfalse
            clear * - hfalse; omega
          else
            simp only [hmw, decide_false, Bool.false_eq_true, ↓reduceIte, Int.le_refl]
        have hmul_ub : C_d * intSumList (List.range (2 ^ n))
            (fun m => if decide (popcount n m = w) then evalIntTermSumMask n P.terms m else 0) ≤
            C_d * ((Nat.choose n w : Int) * (P.threshold - 1)) :=
          Int.mul_le_mul_of_nonneg_left hsum_ub (Int.le_of_lt hCd_pos)
        rw [hsym] at hmul_ub
        have hlt_mul : (Nat.choose n w : Int) * evalUnivarInt S (w : Int) <
            (Nat.choose n w : Int) * (C_d * P.threshold) := by
          rw [Int.mul_left_comm C_d, Int.mul_sub C_d, Int.mul_one] at hmul_ub
          have h2 : (Nat.choose n w : Int) * (C_d * P.threshold - C_d) <
              (Nat.choose n w : Int) * (C_d * P.threshold) := by
            rw [Int.mul_sub]
            have hcp : 0 < (Nat.choose n w : Int) * C_d := Int.mul_pos hch_pos hCd_pos
            clear * - hcp; omega
          exact Int.lt_of_le_of_lt hmul_ub h2
        have hS_lt : evalUnivarInt S (w : Int) < C_d * P.threshold := by
          if hs : C_d * P.threshold ≤ evalUnivarInt S (w : Int) then
            have hge := Int.mul_le_mul_of_nonneg_left hs (Int.le_of_lt hch_pos)
            exact absurd hlt_mul (Int.not_lt.mpr hge)
          else
            exact Int.lt_of_not_ge hs
        rw [hT_eval]; clear * - hS_lt; omega
      · intro hodd
        have hsum_lb : (Nat.choose n w : Int) * P.threshold ≤
            intSumList (List.range (2 ^ n))
              (fun m => if decide (popcount n m = w) then evalIntTermSumMask n P.terms m else 0) := by
          rw [← hcount0, ← intSumList_const_if (List.range (2 ^ n)) (fun m => decide (popcount n m = w)) P.threshold]
          apply intSumList_le
          intro m hm
          have hm_lt : m < 2 ^ n := List.mem_range.mp hm
          if hmw : popcount n m = w then
            simp only [hmw, decide_true, ↓reduceIte]
            have hpe := hparity_mask m hm_lt
            have htrue : P.evalMask m = true := by
              rw [hpe, hmw]; exact decide_eq_true (hodd ▸ Nat.one_ne_zero)
            exact decide_eq_true_eq.mp htrue
          else
            simp only [hmw, decide_false, Bool.false_eq_true, ↓reduceIte, Int.le_refl]
        have hmul_lb : C_d * ((Nat.choose n w : Int) * P.threshold) ≤
            C_d * intSumList (List.range (2 ^ n))
              (fun m => if decide (popcount n m = w) then evalIntTermSumMask n P.terms m else 0) :=
          Int.mul_le_mul_of_nonneg_left hsum_lb (Int.le_of_lt hCd_pos)
        rw [hsym, Int.mul_left_comm C_d] at hmul_lb
        have hS_ge : C_d * P.threshold ≤ evalUnivarInt S (w : Int) := by
          if hs : evalUnivarInt S (w : Int) < C_d * P.threshold then
            have hlt_m := Int.mul_lt_mul_of_pos_left hs hch_pos
            exact absurd hlt_m (Int.not_lt.mpr hmul_lb)
          else
            exact Int.not_lt.mp hs
        rw [hT_eval]; clear * - hS_ge; omega
    exact no_alternating_deg_lt P.deg T hT_len hT_alt

/-- **Node `E9c` = BARRIER (`symPlus_degree_monomial_barrier`, `Classical.choice`-free):**
Synthesizes all four faces of the `E9` → `E10` monomial-count frontier:
1. **Capacity of degree-`d` monomials:** any `Nodup` degree-`≤ d` mask list has size `≤ sumChoose n d ≤ 2 ^ n` (reaching `sumChoose n n = 2 ^ n`).
2. **`TC^0` (`MAJ ∘ MAJ`) PTF degree-`n` wall:** `majMajParity n` uses `≤ n + 1` unweighted `MAJ` gates yet any `IntPTF` (`THR ∘ AND_d`) computing it requires degree `d ≥ n`.
3. **Bounded-weight `SYM⁺` Shannon lower bound:** if `M * (n + b) + (M * W + 1) < 2 ^ n` with `W < 2 ^ b`, `SYM⁺` fails to capture all `n`-bit Boolean functions (`wordsOfLen (2 ^ n)`), whereas exponential weights (`W = 2 ^ (n - 1)`) already compute every function at `deg = 1, M = n`.
4. **Williams Bridge Chokepoint (`2^k · M ≥ 2^n` blocks `NEXP` lower bound):** whenever `2 ^ n ≤ 2 ^ splitK n * M_bound n` (e.g. `M_bound n = 2 ^ n`, or `M_bound n ≥ 2 ^ (n / 2)` at `splitK n ≥ n / 2`), `symPlusSatTime splitK M_bound T_compile n ≥ 2 ^ n` and the superpolynomial speedup premise `hFaster` of `williams_symPlus_implies_nexp_lower_bound` is **false**! -/
theorem symPlus_degree_monomial_barrier (n : Nat) :
    (∀ (d : Nat) (ms : List Nat), ms.Nodup → (∀ s ∈ ms, s < 2 ^ n ∧ popcount n s ≤ d) →
      ms.length ≤ sumChoose n d ∧ ms.length ≤ 2 ^ n) ∧
    (sumChoose n n = 2 ^ n) ∧
    ((majMajParity n).level1.length ≤ n + 1 ∧
      (∀ x : Word, x.length = n → (majMajParity n).eval x = parityWord x) ∧
      (∀ P : IntPTF n, (∀ x : Word, x.length = n → P.evalMask (wordToMask x) = (majMajParity n).eval x) →
        n ≤ P.deg)) ∧
    (∀ (M W b : Nat), W < 2 ^ b → M * (n + b) + (M * W + 1) < 2 ^ n →
      ∃ T ∈ wordsOfLen (2 ^ n),
        ¬∃ C : SymPlusCircuit n, C.terms.length ≤ M ∧ C.weightBound ≤ W ∧
          (List.range (2 ^ n)).map C.evalMask = T) ∧
    (∀ f : Nat → Bool, (expWeightSymPlus n f).deg = 1 ∧ (expWeightSymPlus n f).terms.length = n ∧
      (expWeightSymPlus n f).weightBound = 2 ^ (n - 1) ∧
      ∀ mask < 2 ^ n, (expWeightSymPlus n f).evalMask mask = f mask) ∧
    (∀ (S D_bound splitK M_bound T_compile : Nat → Nat),
      2 ^ n ≤ 2 ^ splitK n * M_bound n →
      2 ^ n ≤ symPlusSatTime splitK M_bound T_compile n ∧
      ¬((S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) *
          (n + 1) * (n + 1) < 2 ^ n)) := by
  refine ⟨fun _ ms hnd hms => symPlus_monomial_capacity ms hnd hms, sumChoose_self n,
    ⟨(majMajParity_eval n).1, (majMajParity_eval n).2, fun P hP => parity_ptf_requires_degree_n n P hP⟩,
    fun M W b hWb hlt => symPlus_boundedWeight_counting_lower_bound n M W b hWb hlt,
    fun f => arbitrary_fn_in_symPlus_exp_weights n f,
    fun S D_bound splitK M_bound T_compile hcross => ?_⟩
  have hsat : 2 ^ n ≤ symPlusSatTime splitK M_bound T_compile n :=
    Nat.le_trans hcross (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have hmul_ge : symPlusSatTime splitK M_bound T_compile n ≤
      (S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) * (n + 1) * (n + 1) := by
    have h0 : symPlusSatTime splitK M_bound T_compile n ≤
        S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1 := by clear * -; omega
    exact Nat.le_trans h0 (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)))
  exact ⟨hsat, Nat.not_lt_of_ge (Nat.le_trans hsat hmul_ge)⟩

/-- Concrete instantiation of the `E9c` threshold: `M_bound n ≥ 2 ^ (n / 2)` at `splitK n ≥ n / 2`
(for even `n`, or `splitK n ≥ (n + 1) / 2`) forces `2 ^ n ≤ 2 ^ splitK n * M_bound n`, blocking
`williams_symPlus_implies_nexp_lower_bound`. -/
theorem symPlus_half_monomial_threshold_blocks_williams
    {S D_bound splitK M_bound T_compile : Nat → Nat} (n : Nat)
    (hk : n ≤ splitK n + (n / 2)) (hM : 2 ^ (n / 2) ≤ M_bound n) :
    2 ^ n ≤ symPlusSatTime splitK M_bound T_compile n ∧
    ¬((S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) *
        (n + 1) * (n + 1) < 2 ^ n) := by
  have hcross : 2 ^ n ≤ 2 ^ splitK n * M_bound n := by
    calc
      2 ^ n ≤ 2 ^ (splitK n + n / 2) := two_pow_le_nat hk
      _ = 2 ^ splitK n * 2 ^ (n / 2) := Nat.pow_add 2 (splitK n) (n / 2)
      _ ≤ 2 ^ splitK n * M_bound n := Nat.mul_le_mul_left _ hM
  exact (symPlus_degree_monomial_barrier n).2.2.2.2.2 S D_bound splitK M_bound T_compile hcross

end PNP.WilliamsACC0Bridge
