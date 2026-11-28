import PNP.NearMaxCircuitAndLinearBounds
import PNP.AvoidAndIntuitionisticBounds
import PNP.NaturalProofsBarrier
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Nisan–Wigderson Hardness-vs-Randomness Paradigm, `prBPP` Derandomization, and `AVOID` Bridges

This module formalizes the bidirectional Nisan–Wigderson (`1994`) hardness-vs-randomness
framework and its connection to promise-`BPP` derandomization, Range Avoidance (`AVOID`),
Korten's truth-table generators, and the natural-proofs barrier, using explicit finite
counting (zero measure theory) over `B2Circuit` and `OracleCircuit.Circuit`.

## Main Results

1. **Combinatorial `(ℓ, a)`-Designs (`IsNWDesign`):**
   - **Algebraic finite-field construction (`polyNWDesign`, `polyNWDesign_isNWDesign`):**
     For any prime `q` and `ℓ ≤ q`, evaluating all `m = q ^ (a + 1)` polynomials of degree
     `≤ a` over `ZMod q` on `{0, ..., ℓ - 1}` yields an explicit `(ℓ, a)`-design in universe
     `d = q ^ 2`. The overlap bound `|S_i ∩ S_j| ≤ a` is proved via choice-free Euclid's
     lemma, Ruffini linear factorization, and root counting over `ZMod q`.
   - **Greedy finite-counting existence (`greedy_nwDesign_exists`):**
     For any `m d ℓ a` satisfying
     `(m - 1) * (Nat.choose ℓ (a + 1) * Nat.choose (d - (a + 1)) (ℓ - (a + 1))) < Nat.choose d ℓ`,
     deterministic greedy selection over `sublistsOfLen ℓ (List.finRange d)` constructs an
     explicit `(ℓ, a)`-design of size `m`.

2. **Nisan–Wigderson Generator `NW_{S, f}`, Yao Hybrid, and Circuit Reconstruction:**
   - **Exact finite-counting Yao hybrid (`distinguisher_to_nextBit_predictor`):**
     Any Boolean distinguisher `D` separating `G(U_d)` from `U_m` with advantage `ε` yields
     an index `i : Fin m`, polarity `flip : Bool`, and fixed suffix `r₀ : Fin m → Bool` whose
     next-bit predictor predicts bit `i` from bits `0 .. i - 1` with advantage `≥ ε / m`.
   - **Advice-restriction circuit reconstruction (`nw_reconstruction_circuit`,
     `nw_distinguisher_yields_small_circuit`, `nw_average_case_hardness_implies_prg`):**
     Fixing all seed bits outside `S i` restricts every earlier bit `f(z|_{S j})` (`j < i`)
     to at most `|S j ∩ S i| ≤ a` active coordinates of `x = z|_{S i}`, each synthesized as a
     `B2Circuit` multiplexer tree of at most `3 * 2 ^ a` gates. Composing these inputs with
     `D` adds zero extra gates beyond `D.size`, yielding a `B2Circuit` of size
     `≤ D.size + 3 * m * 2 ^ a` computing `f` on at least `1/2 + ε / m` of `{0,1}^ℓ`.

3. **Promise-`BPP` Derandomization and Korten `AVOID` Bridge:**
   - **Deterministic `prBPP` simulation (`prg_derandomizes_circuit_bpp`,
     `nw_hardness_derandomizes_circuit_bpp`):**
     Averaging over all `2 ^ d` seeds of any PRG fooling size-`s` `B2Circuit`s with error
     `< 1/6` deterministically simulates every size-`s` promise-`BPP` circuit.
   - **Range Avoidance (`nw_prg_to_polyExpPRG`, `nw_prg_solves_b2_avoid`):**
     When `nwGen S f` fools a size-`s` `B2Circuit` accepting a `≥ 1/2`-dense subset of strings
     avoiding `b2TruthTableGen n G` with error `< 1/2`, it constructs a
     `NearMaxCircuitAndLinearBounds.PolyExpPRG n G` and extracts a hard truth table outside
     `HasB2Size _ n G`.

4. **Converse Direction: CAPP and Hitting-Set Derandomization to Hard Truth Tables:**
   - **Method of conditional expectations (`condExpSearchB2`, `condExpSearchOracle`):**
     Deterministic bit-by-bit prefix fixing turns any CAPP estimator with additive error
     `< 1 / (4 * N)` (for either `B2Circuit` or pure `OracleCircuit.Circuit`) into a concrete
     satisfying assignment for any circuit of acceptance density `≥ 1/2`.
   - **Derandomization-to-hardness (`capp_derandomizer_yields_hard_truth_table`,
     `derandomization_implies_circuit_lower_bound_or_nexp`):**
     Any CAPP or hitting-set derandomizer either witnesses a circuit lower bound for the
     range-avoidance verifier itself or explicitly solves `AVOID` and outputs a hard truth
     table outside `HasB2Size` / `HasCircuitOfBitSize`, completing the bidirectional equivalence
     and connecting to `NaturalProofsBarrier`.

**Scope boundary.** All circuit-reconstruction, derandomization, and conditional-expectation
bounds in this module are proved over finite Boolean circuits (`B2Circuit` and pure
`OracleCircuit.Circuit`) with explicit counting parameters. Uniform time-complexity lifts
(`E` vs. `P/poly`) are stated conditionally via explicit hardness or derandomizer hypotheses;
this module does not assert unconditional superlinear circuit lower bounds in `P` or `NP`.
-/

namespace PNP.HardnessVsRandomnessNW

open PNP.NearMaxCircuitAndLinearBounds
open PNP.AvoidAndIntuitionisticBounds
open PNP.NaturalProofsBarrier

/-- Canonical binary word type (`List Bool`), aliased from `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Explicit Combinatorial `(ℓ, a)`-Designs (`IsNWDesign`) -/

section NWDesigns

/-- A family `S : Fin m → Finset (Fin d)` is an `(ℓ, a)`-Nisan–Wigderson combinatorial design
if every set `S i` has exact cardinality `ℓ` and every pair of distinct sets intersects in at
most `a` elements. -/
def IsNWDesign (m d ℓ a : Nat) (S : Fin m → Finset (Fin d)) : Prop :=
  (∀ i : Fin m, (S i).card = ℓ) ∧
  (∀ i j : Fin m, i ≠ j → (S i ∩ S j).card ≤ a)

/-- Choice-free `Finset` constructor from a duplicate-free `List`. -/
def finsetOfNodupList {α : Type} (l : List α) (h : l.Nodup) : Finset α :=
  ⟨Multiset.ofList l, h⟩

/-- Membership in `finsetOfNodupList l h` coincides with list membership in `l`. -/
@[simp] theorem mem_finsetOfNodupList {α : Type} {l : List α} {h : l.Nodup} {x : α} :
    x ∈ finsetOfNodupList l h ↔ x ∈ l :=
  Iff.rfl

/-- Cardinality of `finsetOfNodupList l h` equals `l.length`. -/
@[simp] theorem card_finsetOfNodupList {α : Type} {l : List α} {h : l.Nodup} :
    (finsetOfNodupList l h).card = l.length :=
  rfl

private theorem list_filter_ne_length_lt {α : Type} [DecidableEq α]
    {ys : List α} {x : α} (hx : x ∈ ys) :
    (ys.filter (fun y => decide (y ≠ x))).length < ys.length := by
  induction ys with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.filter_cons, List.length_cons]
      by_cases hyx : y = x
      · subst hyx
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      · simp only [ne_eq, hyx, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd rfl hyx
        · exact Nat.succ_lt_succ (ih hx')

/-- Choice-free pigeonhole/subset cardinality bound on lists: if `xs` is duplicate-free and
every element of `xs` appears in `ys`, then `xs.length ≤ ys.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    {xs ys : List α} (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hx_mem : x ∈ ys := hsub x List.mem_cons_self
      have hlen_sub := ih hxs_nd (ys := ys.filter (fun y => decide (y ≠ x))) fun a ha => by
        have hne : a ≠ x := fun h => hx_not (h ▸ ha)
        exact List.mem_filter.mpr ⟨hsub a (List.mem_cons_of_mem x ha), decide_eq_true hne⟩
      have hlt := list_filter_ne_length_lt hx_mem
      rw [List.length_cons]
      omega

/-- Choice-free injective-map cardinality bound on lists: if `xs` is duplicate-free and `f`
maps `xs` injectively into `ys`, then `xs.length ≤ ys.length`. -/
theorem nodup_length_le_of_inj_maps {α β : Type} [DecidableEq β]
    {xs : List α} {ys : List β} (f : α → β) (hnd : xs.Nodup)
    (hmaps : ∀ a ∈ xs, f a ∈ ys)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    xs.length ≤ ys.length := by
  have hnd_map : (xs.map f).Nodup := by
    induction xs with
    | nil => exact List.nodup_nil
    | cons a as ih =>
        obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih has_nd
          (fun x hx => hmaps x (List.mem_cons_of_mem a hx))
          (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
        intro hmem
        obtain ⟨b, hb_mem, hfb⟩ := List.mem_map.mp hmem
        have hba := hinj b (List.mem_cons_of_mem a hb_mem) a List.mem_cons_self hfb
        exact ha_not (hba ▸ hb_mem)
  have hsub : ∀ y ∈ xs.map f, y ∈ ys := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    exact hmaps a ha
  simpa only [List.length_map] using nodup_length_le_of_subset hnd_map hsub

/-- Exact choice-free list representation of a `Finset (Fin d)`: `(List.finRange d).filter (· ∈ A)`
is duplicate-free, contains the exact elements of `A`, and has length `A.card`. -/
def finsetElems {d : Nat} (A : Finset (Fin d)) : List (Fin d) :=
  (List.finRange d).filter (fun x => decide (x ∈ A))

/-- `finsetElems A` is always duplicate-free. -/
theorem finsetElems_nodup {d : Nat} (A : Finset (Fin d)) : (finsetElems A).Nodup :=
  (List.nodup_finRange d).filter _

/-- Membership in `finsetElems A` coincides with membership in `A`. -/
@[simp] theorem mem_finsetElems {d : Nat} {A : Finset (Fin d)} {x : Fin d} :
    x ∈ finsetElems A ↔ x ∈ A := by
  simp only [finsetElems, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

/-- `finsetElems A` has exact length `A.card`. -/
theorem finsetElems_length {d : Nat} (A : Finset (Fin d)) : (finsetElems A).length = A.card := by
  have heq : finsetOfNodupList (finsetElems A) (finsetElems_nodup A) = A := by
    ext x; simp only [mem_finsetOfNodupList, mem_finsetElems]
  conv_rhs => rw [← heq]
  rfl

/-! ### Subsection 1A: Algebraic Finite-Field Design (`polyNWDesign`) over `ZMod q` -/

private theorem prime_not_dvd_mul_of_lt {q b : Nat} (hq : Nat.Prime q) (hb : ¬ q ∣ b) :
    ∀ m : Nat, 0 < m → m < q → ¬ q ∣ m * b := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro hm_pos hm_lt hmul
      let r := q % m
      have hr_lt : r < m := Nat.mod_lt q hm_pos
      have hdiv_mod : m * (q / m) + r = q := Nat.div_add_mod q m
      by_cases hr0 : r = 0
      · have hmdvd : m ∣ q := Nat.dvd_of_mod_eq_zero hr0
        rcases hq.eq_one_or_self_of_dvd m hmdvd with rfl | rfl
        · rw [Nat.one_mul] at hmul; exact hb hmul
        · omega
      · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
        obtain ⟨t, ht⟩ := hmul
        have hrb_eq : r * b + m * b * (q / m) = q * b := by
          have h1 := congrArg (· * b) hdiv_mod; rw [Nat.add_mul] at h1
          have h2 : m * (q / m) * b = m * b * (q / m) := by
            rw [Nat.mul_assoc, Nat.mul_comm (q / m) b, ← Nat.mul_assoc]
          omega
        have hqt : q * (t * (q / m)) = m * b * (q / m) := by rw [← Nat.mul_assoc, ← ht]
        have hrb_dvd : q ∣ r * b := by
          have hq_le : t * (q / m) ≤ b := Nat.le_of_mul_le_mul_left (by omega) hq.pos
          exact ⟨b - t * (q / m), by rw [Nat.mul_sub_left_distrib]; omega⟩
        exact ih r hr_lt hr_pos (Nat.lt_trans hr_lt hm_lt) hrb_dvd

/-- Choice-free Euclid's lemma for prime numbers (`[propext, Quot.sound]`):
if `q` is prime and `q ∣ a * b`, then `q ∣ a` or `q ∣ b`. -/
theorem prime_dvd_mul_choice_free {q a b : Nat} (hq : Nat.Prime q) (h : q ∣ a * b) :
    q ∣ a ∨ q ∣ b := by
  by_cases ha : q ∣ a
  · exact Or.inl ha
  · by_cases hb : q ∣ b
    · exact Or.inr hb
    · exfalso
      let r := a % q
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 => ha (Nat.dvd_of_mod_eq_zero h0)
      obtain ⟨t, ht⟩ := h
      have hrb : q ∣ r * b := by
        have h1 : q * ((a / q) * b) + r * b = q * t := by
          have := congrArg (· * b) (Nat.div_add_mod a q)
          rw [Nat.add_mul, Nat.mul_assoc] at this; dsimp only [r]; omega
        have hle : (a / q) * b ≤ t := Nat.le_of_mul_le_mul_left (by omega) hq.pos
        exact ⟨t - (a / q) * b, by rw [Nat.mul_sub_left_distrib]; omega⟩
      exact prime_not_dvd_mul_of_lt hq hb r hr_pos (Nat.mod_lt a hq.pos) hrb

/-- For a prime `q`, `ZMod q` has no zero divisors (`[propext, Quot.sound]`):
if `x * y = 0` in `ZMod q`, then `x = 0` or `y = 0`. -/
theorem zmod_mul_eq_zero_of_prime {q : Nat} (hq : Nat.Prime q) {x y : ZMod q}
    (hxy : x * y = 0) : x = 0 ∨ y = 0 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hval : (x * y).val = 0 := by rw [hxy]; exact ZMod.val_zero
  rw [ZMod.val_mul] at hval
  rcases prime_dvd_mul_choice_free hq (Nat.dvd_of_mod_eq_zero hval) with hx | hy
  · exact Or.inl ((ZMod.val_eq_zero x).mp (Nat.eq_zero_of_dvd_of_lt hx (ZMod.val_lt x)))
  · exact Or.inr ((ZMod.val_eq_zero y).mp (Nat.eq_zero_of_dvd_of_lt hy (ZMod.val_lt y)))

/-- Horner evaluation of a polynomial given by its coefficient list `[c₀, c₁, ..., c_a]`
over `ZMod q`, computing `c₀ + x * (c₁ + x * (...))`. -/
def evalZModPoly {q : Nat} : List (ZMod q) → ZMod q → ZMod q
  | [], _ => 0
  | c :: cs, x => c + x * evalZModPoly cs x

/-- Pointwise addition of two coefficient lists of `ZMod q`. -/
def polyAdd {q : Nat} : List (ZMod q) → List (ZMod q) → List (ZMod q)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

/-- Pointwise subtraction of two coefficient lists of `ZMod q`. -/
def polySub {q : Nat} : List (ZMod q) → List (ZMod q) → List (ZMod q)
  | [], ys => ys.map (- ·)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: polySub xs ys

/-- Scalar multiplication of a polynomial coefficient list over `ZMod q`. -/
def polyScale {q : Nat} (s : ZMod q) (p : List (ZMod q)) : List (ZMod q) :=
  p.map (s * ·)

/-- A coefficient list represents a nonzero polynomial if at least one entry is nonzero. -/
def PolyNonzero {q : Nat} (p : List (ZMod q)) : Prop :=
  ∃ c ∈ p, c ≠ 0

private def hasNonzeroCoeffBool {q : Nat} (p : List (ZMod q)) : Bool :=
  p.any (fun c => decide (c ≠ 0))

private theorem hasNonzeroCoeffBool_eq_true_iff {q : Nat} (p : List (ZMod q)) :
    hasNonzeroCoeffBool p = true ↔ PolyNonzero p := by
  simp only [hasNonzeroCoeffBool, List.any_eq_true, decide_eq_true_eq, PolyNonzero]

/-- Evaluating `polyAdd p₁ p₂` at `x` equals the sum of evaluations. -/
theorem evalZModPoly_add {q : Nat} (p₁ p₂ : List (ZMod q)) (x : ZMod q) :
    evalZModPoly (polyAdd p₁ p₂) x = evalZModPoly p₁ x + evalZModPoly p₂ x := by
  induction p₁ generalizing p₂ with
  | nil => simp [polyAdd, evalZModPoly]
  | cons a as ih =>
      cases p₂ with
      | nil => simp [polyAdd, evalZModPoly]
      | cons b bs => simp only [polyAdd, evalZModPoly, ih bs]; ring

/-- Evaluating `polySub p₁ p₂` at `x` equals the difference of evaluations. -/
theorem evalZModPoly_sub {q : Nat} (p₁ p₂ : List (ZMod q)) (x : ZMod q) :
    evalZModPoly (polySub p₁ p₂) x = evalZModPoly p₁ x - evalZModPoly p₂ x := by
  induction p₁ generalizing p₂ with
  | nil =>
      induction p₂ with
      | nil => simp [polySub, evalZModPoly]
      | cons b bs ih2 => simp only [polySub, List.map_cons, evalZModPoly] at ih2 ⊢; rw [ih2]; ring
  | cons a as ih =>
      cases p₂ with
      | nil => simp [polySub, evalZModPoly]
      | cons b bs => simp only [polySub, evalZModPoly, ih bs]; ring

/-- Evaluating `polyScale s p` at `x` scales the evaluation by `s`. -/
theorem evalZModPoly_scale {q : Nat} (s : ZMod q) (p : List (ZMod q)) (x : ZMod q) :
    evalZModPoly (polyScale s p) x = s * evalZModPoly p x := by
  induction p with
  | nil => simp [polyScale, evalZModPoly]
  | cons a as ih => simp only [polyScale, List.map_cons, evalZModPoly] at ih ⊢; rw [ih]; ring

/-- Length of `polySub` on equal-length coefficient lists equals the common length. -/
theorem polySub_length {q : Nat} {p₁ p₂ : List (ZMod q)} (h : p₁.length = p₂.length) :
    (polySub p₁ p₂).length = p₁.length := by
  induction p₁ generalizing p₂ with
  | nil => cases p₂ with | nil => rfl | cons _ _ => cases h
  | cons a as ih =>
      cases p₂ with
      | nil => cases h
      | cons b bs => exact congrArg Nat.succ (ih (Nat.succ.inj h))

/-- Distinct equal-length coefficient lists have a nonzero difference `polySub p₁ p₂`. -/
theorem polySub_nonzero_of_ne {q : Nat} {p₁ p₂ : List (ZMod q)}
    (hlen : p₁.length = p₂.length) (hne : p₁ ≠ p₂) :
    PolyNonzero (polySub p₁ p₂) := by
  induction p₁ generalizing p₂ with
  | nil => cases p₂ with | nil => exact absurd rfl hne | cons _ _ => cases hlen
  | cons a as ih =>
      cases p₂ with
      | nil => cases hlen
      | cons b bs =>
          by_cases hab : a = b
          · subst hab
            obtain ⟨c, hc_mem, hc_ne⟩ := ih (Nat.succ.inj hlen) (fun h => hne (by rw [h]))
            exact ⟨c, List.mem_cons_of_mem _ hc_mem, hc_ne⟩
          · exact ⟨a - b, List.mem_cons_self, fun h0 => hab (sub_eq_zero.mp h0)⟩

/-- Ruffini linear quotient `factorAtRoot r p` satisfying
`evalZModPoly p x - evalZModPoly p r = (x - r) * evalZModPoly (factorAtRoot r p) x`. -/
def factorAtRoot {q : Nat} (r : ZMod q) : List (ZMod q) → List (ZMod q)
  | [] => []
  | [_] => []
  | _ :: t => polyAdd t (polyScale r (factorAtRoot r t))

private theorem polyAdd_length {q : Nat} (p₁ p₂ : List (ZMod q)) :
    (polyAdd p₁ p₂).length = max p₁.length p₂.length := by
  induction p₁ generalizing p₂ with
  | nil => simp [polyAdd]
  | cons a as ih =>
      cases p₂ with
      | nil => simp [polyAdd]
      | cons b bs => simp only [polyAdd, List.length_cons, ih bs]; omega

/-- For any nonempty coefficient list `p`, `factorAtRoot r p` has length `p.length - 1`. -/
theorem factorAtRoot_length {q : Nat} (r : ZMod q) :
    ∀ p : List (ZMod q), (factorAtRoot r p).length = p.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: c :: cs => by
      simp only [factorAtRoot, polyAdd_length, polyScale, List.length_map,
        factorAtRoot_length r (c :: cs), List.length_cons]
      omega

/-- Exact Ruffini division identity: `evalZModPoly p x - evalZModPoly p r =
(x - r) * evalZModPoly (factorAtRoot r p) x` for all `p`, `r`, and `x`. -/
theorem evalZModPoly_sub_eq_mul_factorAtRoot {q : Nat} (r : ZMod q) (p : List (ZMod q))
    (x : ZMod q) :
    evalZModPoly p x - evalZModPoly p r = (x - r) * evalZModPoly (factorAtRoot r p) x := by
  induction p with
  | nil => simp [factorAtRoot, evalZModPoly]
  | cons a t ih =>
      cases t with
      | nil => simp [factorAtRoot, evalZModPoly]
      | cons b bs =>
          simp only [factorAtRoot, evalZModPoly_add, evalZModPoly_scale]
          simp only [evalZModPoly] at ih ⊢
          calc (a + x * (b + x * evalZModPoly bs x)) - (a + r * (b + r * evalZModPoly bs r))
              = (x - r) * (b + x * evalZModPoly bs x) +
                  r * ((b + x * evalZModPoly bs x) - (b + r * evalZModPoly bs r)) := by ring
            _ = (x - r) * (b + x * evalZModPoly bs x) +
                  r * ((x - r) * evalZModPoly (factorAtRoot r (b :: bs)) x) := by rw [ih]
            _ = (x - r) * (b + x * evalZModPoly bs x +
                  r * evalZModPoly (factorAtRoot r (b :: bs)) x) := by ring

private theorem polyAdd_getD_eq {q : Nat} (p₁ p₂ : List (ZMod q)) (i : Nat) :
    (polyAdd p₁ p₂).getD i 0 = p₁.getD i 0 + p₂.getD i 0 := by
  induction p₁ generalizing p₂ i with
  | nil => simp [polyAdd]
  | cons a as ih =>
      cases p₂ with
      | nil => simp [polyAdd]
      | cons b bs =>
          cases i with
          | zero => rfl
          | succ j =>
              simp only [polyAdd, List.getD_cons_succ]
              exact ih bs j

private theorem polyScale_getD {q : Nat} (s : ZMod q) (p : List (ZMod q)) (i : Nat) :
    (polyScale s p).getD i 0 = s * p.getD i 0 := by
  simp only [polyScale, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases p[i]? with
  | none => simp
  | some v => rfl

private theorem factorAtRoot_getD_eq_zero_of_tail_zero {q : Nat} (r : ZMod q) :
    ∀ (p : List (ZMod q)) (k : Nat),
      (∀ m > k, p.getD m 0 = 0) → (factorAtRoot r p).getD k 0 = 0
  | [], _, _ => by simp [factorAtRoot]
  | [_], _, _ => by simp [factorAtRoot]
  | _ :: b :: bs, k, hk => by
      have hk' : ∀ m > k, (b :: bs).getD m 0 = 0 := fun m hm => by
        have := hk (m + 1) (by omega)
        simpa only [List.getD_cons_succ] using this
      have hk_self : (b :: bs).getD k 0 = 0 := by
        have := hk (k + 1) (Nat.lt_succ_self k)
        simpa only [List.getD_cons_succ] using this
      have hrec := factorAtRoot_getD_eq_zero_of_tail_zero r (b :: bs) k hk'
      simp only [factorAtRoot, polyAdd_getD_eq, polyScale_getD, hk_self, hrec, mul_zero, add_zero]

private theorem exists_top_nonzero_idx {q : Nat} :
    ∀ (p : List (ZMod q)), PolyNonzero p →
      ∃ j < p.length, p.getD j 0 ≠ 0 ∧ ∀ m > j, p.getD m 0 = 0
  | [], ⟨_, hc, _⟩ => by cases hc
  | a :: as, hnz => by
      cases htail : hasNonzeroCoeffBool as with
      | true =>
          have htail' : PolyNonzero as := (hasNonzeroCoeffBool_eq_true_iff as).mp htail
          obtain ⟨j, hj_lt, hj_ne, hj_top⟩ := exists_top_nonzero_idx as htail'
          refine ⟨j + 1, Nat.succ_lt_succ hj_lt, by simpa only [List.getD_cons_succ] using hj_ne,
            fun m hm => ?_⟩
          cases m with
          | zero => omega
          | succ m' => simpa only [List.getD_cons_succ] using hj_top m' (by omega)
      | false =>
          have htail_not : ¬ PolyNonzero as := fun h => by
            have := (hasNonzeroCoeffBool_eq_true_iff as).mpr h
            rw [htail] at this
            cases this
          have has0 : ∀ m, as.getD m 0 = 0 := fun m => by
            by_cases hm : m < as.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
              by_cases h0 : as[m] = 0
              · exact h0
              · exact absurd ⟨as[m], List.getElem_mem hm, h0⟩ htail_not
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hm),
                Option.getD_none]
          have ha_ne : a ≠ 0 := by
            obtain ⟨c, hc_mem, hc_ne⟩ := hnz
            rcases List.mem_cons.mp hc_mem with rfl | hc_as
            · exact hc_ne
            · exact absurd ⟨c, hc_as, hc_ne⟩ htail_not
          refine ⟨0, Nat.zero_lt_succ _, ha_ne, fun m hm => ?_⟩
          cases m with
          | zero => omega
          | succ m' => simpa only [List.getD_cons_succ] using has0 m'

private theorem evalZModPoly_eq_zero_of_all_zero {q : Nat} :
    ∀ (p : List (ZMod q)) (x : ZMod q), (∀ c ∈ p, c = 0) → evalZModPoly p x = 0
  | [], _, _ => rfl
  | c :: cs, x, h => by
      simp only [evalZModPoly, h c List.mem_cons_self,
        evalZModPoly_eq_zero_of_all_zero cs x (fun d hd => h d (List.mem_cons_of_mem _ hd)),
        mul_zero, add_zero]

/-- If `p` is a nonzero polynomial vanishing at `r`, then its linear quotient
`factorAtRoot r p` is also nonzero (`[propext, Quot.sound]`). -/
theorem factorAtRoot_nonzero_of_root {q : Nat} (r : ZMod q) {p : List (ZMod q)}
    (hnz : PolyNonzero p) (hroot : evalZModPoly p r = 0) :
    PolyNonzero (factorAtRoot r p) := by
  cases p with
  | nil => obtain ⟨_, hc, _⟩ := hnz; cases hc
  | cons a t =>
      cases t with
      | nil =>
          obtain ⟨c, hc_mem, hc_ne⟩ := hnz
          simp only [List.mem_singleton] at hc_mem; subst hc_mem
          simp only [evalZModPoly, mul_zero, add_zero] at hroot; exact absurd hroot hc_ne
      | cons b bs =>
          cases htail : hasNonzeroCoeffBool (b :: bs) with
          | true =>
              obtain ⟨j, hj_lt, hj_ne, hj_top⟩ :=
                exists_top_nonzero_idx (b :: bs) ((hasNonzeroCoeffBool_eq_true_iff _).mp htail)
              have hfac0 := factorAtRoot_getD_eq_zero_of_tail_zero r (b :: bs) j hj_top
              let qList := factorAtRoot r (a :: b :: bs)
              have hj_q : j < qList.length := by
                dsimp only [qList]; rw [factorAtRoot_length]; simp only [List.length_cons] at hj_lt ⊢; omega
              refine ⟨qList[j], List.getElem_mem hj_q, ?_⟩
              rw [show qList[j] = qList.getD j 0 by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_q, Option.getD_some]]
              dsimp only [qList, factorAtRoot]
              rw [polyAdd_getD_eq, polyScale_getD, hfac0, mul_zero, add_zero]; exact hj_ne
          | false =>
              have htnz : ¬ PolyNonzero (b :: bs) := fun h => by
                have := (hasNonzeroCoeffBool_eq_true_iff (b :: bs)).mpr h; rw [htail] at this; cases this
              have hall0 : ∀ c ∈ (b :: bs), c = 0 := fun c hc =>
                if hc0 : c = 0 then hc0 else absurd ⟨c, hc, hc0⟩ htnz
              have ha_ne : a ≠ 0 := by
                obtain ⟨c, hc_mem, hc_ne⟩ := hnz
                rcases List.mem_cons.mp hc_mem with rfl | hc_t
                · exact hc_ne
                · exact absurd (hall0 c hc_t) hc_ne
              change a + r * evalZModPoly (b :: bs) r = 0 at hroot
              rw [evalZModPoly_eq_zero_of_all_zero (b :: bs) r hall0, mul_zero, add_zero] at hroot
              exact absurd hroot ha_ne

/-- Choice-free list of roots of `p` in `Fin q` (embedded into `ZMod q`). -/
def zmodPolyRootsList (q : Nat) (p : List (ZMod q)) : List (Fin q) :=
  (List.finRange q).filter (fun x => decide (evalZModPoly p (x.val : ZMod q) = 0))

/-- **Polynomial Root Counting over `ZMod q` (`Nat.Prime q`):**
A nonzero polynomial over `ZMod q` represented by `a + 1` coefficients (degree `≤ a`) has
at most `a` roots in `Fin q`. -/
theorem zmodPoly_card_roots_le {q : Nat} (hq : Nat.Prime q) :
    ∀ (a : Nat) (p : List (ZMod q)),
      p.length = a + 1 → PolyNonzero p → (zmodPolyRootsList q p).length ≤ a := by
  have : NeZero q := ⟨hq.ne_zero⟩
  intro a
  induction a with
  | zero =>
      intro p hlen hnz
      cases p with
      | nil => cases hlen
      | cons c cs =>
          cases cs with
          | cons _ _ => cases hlen
          | nil =>
              have hc : c ≠ 0 := by
                obtain ⟨d, hd, hdne⟩ := hnz; simp only [List.mem_singleton] at hd; rwa [← hd]
              have hempty : zmodPolyRootsList q [c] = [] :=
                List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
                  simp only [zmodPolyRootsList, List.mem_filter, List.mem_finRange, true_and,
                    decide_eq_true_eq, evalZModPoly, mul_zero, add_zero] at hx
                  exact hc hx
              rw [hempty]; exact Nat.zero_le _
  | succ k ih =>
      intro p hlen hnz
      cases hroots : zmodPolyRootsList q p with
      | nil => exact Nat.zero_le _
      | cons r rs =>
          have hmem_root : ∀ x ∈ zmodPolyRootsList q p, evalZModPoly p (x.val : ZMod q) = 0 :=
            fun x hx => by
              simp only [zmodPolyRootsList, List.mem_filter, List.mem_finRange, true_and,
                decide_eq_true_eq] at hx
              exact hx
          have hr_root := hmem_root r (by rw [hroots]; exact List.mem_cons_self)
          let rZ : ZMod q := (r.val : ZMod q)
          let qPoly := factorAtRoot rZ p
          have hq_len : qPoly.length = k + 1 := by
            dsimp only [qPoly]; rw [factorAtRoot_length, hlen]; omega
          have hsub : ∀ x ∈ zmodPolyRootsList q p, x ∈ r :: zmodPolyRootsList q qPoly := by
            intro x hx
            by_cases hxr : x = r
            · rw [hxr]; exact List.mem_cons_self
            · refine List.mem_cons_of_mem r (List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true ?_⟩)
              have hfac := evalZModPoly_sub_eq_mul_factorAtRoot rZ p (x.val : ZMod q)
              rw [hmem_root x hx, hr_root, sub_self] at hfac
              rcases zmod_mul_eq_zero_of_prime hq hfac.symm with hsub0 | hq0
              · have hval := congrArg ZMod.val (sub_eq_zero.mp hsub0)
                rw [ZMod.val_natCast, ZMod.val_natCast,
                  Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt r.isLt] at hval
                exact absurd (Fin.ext hval) hxr
              · exact hq0
          have hle : (zmodPolyRootsList q p).length ≤ (r :: zmodPolyRootsList q qPoly).length :=
            nodup_length_le_of_subset ((List.nodup_finRange q).filter _) hsub
          rw [hroots] at hle; simp only [List.length_cons] at hle ⊢
          have ih_q := ih qPoly hq_len (factorAtRoot_nonzero_of_root rZ hnz hr_root)
          omega

/-- Two distinct polynomials of degree `≤ a` over prime field `ZMod q` agree on at most `a`
points of `Fin q`. -/
theorem zmodPoly_card_agree_le {q a : Nat} (hq : Nat.Prime q) {p₁ p₂ : List (ZMod q)}
    (h1 : p₁.length = a + 1) (h2 : p₂.length = a + 1) (hne : p₁ ≠ p₂) :
    ((List.finRange q).filter (fun x =>
      decide (evalZModPoly p₁ (x.val : ZMod q) = evalZModPoly p₂ (x.val : ZMod q)))).length ≤ a := by
  have hsub_len : (polySub p₁ p₂).length = a + 1 := by
    rw [polySub_length (h1.trans h2.symm), h1]
  have hsub_nz : PolyNonzero (polySub p₁ p₂) :=
    polySub_nonzero_of_ne (h1.trans h2.symm) hne
  have heq : (List.finRange q).filter (fun x =>
      decide (evalZModPoly p₁ (x.val : ZMod q) = evalZModPoly p₂ (x.val : ZMod q))) =
      zmodPolyRootsList q (polySub p₁ p₂) := by
    dsimp only [zmodPolyRootsList]
    congr 1
    funext x
    rw [evalZModPoly_sub]
    by_cases h : evalZModPoly p₁ (x.val : ZMod q) = evalZModPoly p₂ (x.val : ZMod q)
    · rw [decide_eq_true h, decide_eq_true (sub_eq_zero.mpr h)]
    · rw [decide_eq_false h, decide_eq_false (fun hs => h (sub_eq_zero.mp hs))]
  rw [heq]
  exact zmodPoly_card_roots_le hq a (polySub p₁ p₂) hsub_len hsub_nz

/-- Base-`q` decoding of a natural number `k` into `len` coefficients in `ZMod q`. -/
def polyCoeffsOfNat (q : Nat) : Nat → Nat → List (ZMod q)
  | 0, _ => []
  | len + 1, k => (k % q : Nat) :: polyCoeffsOfNat q len (k / q)

/-- `polyCoeffsOfNat q len k` always produces a coefficient list of length `len`. -/
theorem polyCoeffsOfNat_length (q len k : Nat) : (polyCoeffsOfNat q len k).length = len := by
  induction len generalizing k with
  | zero => rfl
  | succ n ih => simp only [polyCoeffsOfNat, List.length_cons, ih]

/-- Base-`q` coefficient decoding is injective on `{0, ..., q^len - 1}` (`[propext, Quot.sound]`). -/
theorem polyCoeffsOfNat_injective {q len : Nat} (hq : 1 ≤ q) {k₁ k₂ : Nat}
    (h1 : k₁ < q ^ len) (h2 : k₂ < q ^ len)
    (heq : polyCoeffsOfNat q len k₁ = polyCoeffsOfNat q len k₂) : k₁ = k₂ := by
  have : NeZero q := ⟨by omega⟩
  induction len generalizing k₁ k₂ with
  | zero =>
      simp only [Nat.pow_zero] at h1 h2
      omega
  | succ n ih =>
      simp only [polyCoeffsOfNat, List.cons.injEq] at heq
      have hmod1 : k₁ % q < q := Nat.mod_lt k₁ (by omega)
      have hmod2 : k₂ % q < q := Nat.mod_lt k₂ (by omega)
      have hmod_eq : k₁ % q = k₂ % q := by
        have hval := congrArg ZMod.val heq.1
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hmod1, Nat.mod_eq_of_lt hmod2] at hval
        exact hval
      have hdiv1 : k₁ / q < q ^ n := by
        rw [Nat.pow_succ, Nat.mul_comm] at h1
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact h1)
      have hdiv2 : k₂ / q < q ^ n := by
        rw [Nat.pow_succ, Nat.mul_comm] at h2
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact h2)
      have hdiv_eq : k₁ / q = k₂ / q := ih hdiv1 hdiv2 heq.2
      have h1_rec : q * (k₁ / q) + k₁ % q = k₁ := Nat.div_add_mod k₁ q
      have h2_rec : q * (k₂ / q) + k₂ % q = k₂ := Nat.div_add_mod k₂ q
      rw [← h1_rec, ← h2_rec, hdiv_eq, hmod_eq]

/-- Encode a grid coordinate `(x, y) ∈ Fin q × Fin q` into `Fin (q ^ 2)` via `x * q + y`. -/
def pairToFinSq {q : Nat} (x y : Fin q) : Fin (q ^ 2) :=
  ⟨x.val * q + y.val, by
    rw [Nat.pow_two]
    have hx : x.val + 1 ≤ q := x.isLt
    have hy : y.val < q := y.isLt
    calc x.val * q + y.val < x.val * q + q := Nat.add_lt_add_left hy _
      _ = (x.val + 1) * q := by rw [Nat.succ_mul]
      _ ≤ q * q := Nat.mul_le_mul_right q hx⟩

/-- Recover the first coordinate `x` from `pairToFinSq x y` via Euclidean division by `q`. -/
theorem pairToFinSq_div {q : Nat} (x y : Fin q) : (pairToFinSq x y).val / q = x.val := by
  dsimp only [pairToFinSq]
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt
  rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt y.isLt, Nat.add_zero]

/-- Recover the second coordinate `y` from `pairToFinSq x y` via remainder modulo `q`. -/
theorem pairToFinSq_mod {q : Nat} (x y : Fin q) : (pairToFinSq x y).val % q = y.val := by
  dsimp only [pairToFinSq]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]

private def polyGraphPoint (q ℓ a : Nat) (hq : ℓ ≤ q) (hqPos : 0 < q)
    (idx : Fin (q ^ (a + 1))) (x : Fin ℓ) : Fin (q ^ 2) :=
  have : NeZero q := ⟨Nat.ne_of_gt hqPos⟩
  let p := polyCoeffsOfNat q (a + 1) idx.val
  let xFin : Fin q := ⟨x.val, Nat.lt_of_lt_of_le x.isLt hq⟩
  let yVal : ZMod q := evalZModPoly p (x.val : ZMod q)
  pairToFinSq xFin ⟨yVal.val, ZMod.val_lt yVal⟩

private theorem polyGraphList_nodup (q ℓ a : Nat) (hq : ℓ ≤ q) (hqPos : 0 < q)
    (idx : Fin (q ^ (a + 1))) :
    ((List.finRange ℓ).map (polyGraphPoint q ℓ a hq hqPos idx)).Nodup := by
  have hinj : Function.Injective (polyGraphPoint q ℓ a hq hqPos idx) := by
    intro x₁ x₂ hEq
    have hdiv := congrArg (fun u : Fin (q ^ 2) => u.val / q) hEq
    dsimp only [polyGraphPoint] at hdiv
    rw [pairToFinSq_div, pairToFinSq_div] at hdiv
    exact Fin.ext hdiv
  exact (List.nodup_finRange ℓ).map hinj

/-- **Nisan–Wigderson Algebraic Finite-Field Design (`polyNWDesign`):**
For prime `q` and `ℓ ≤ q`, indexes the `m = q ^ (a + 1)` polynomials `p` of degree `≤ a`
over `ZMod q` and maps each `p` to its graph `{(x, p(x)) : x < ℓ} ⊆ Fin (q ^ 2)`. -/
def polyNWDesign (q ℓ a : Nat) (hq : ℓ ≤ q) (hqPos : 0 < q) :
    Fin (q ^ (a + 1)) → Finset (Fin (q ^ 2)) := fun idx =>
  finsetOfNodupList
    ((List.finRange ℓ).map (polyGraphPoint q ℓ a hq hqPos idx))
    (polyGraphList_nodup q ℓ a hq hqPos idx)

/-- **Nisan–Wigderson (`1994`) Algebraic Design Theorem (`polyNWDesign_isNWDesign`):**
For any prime `q` and `ℓ ≤ q`, `polyNWDesign q ℓ a` is a computable `(ℓ, a)`-design of
`m = q ^ (a + 1)` subsets of `Fin (q ^ 2)`. -/
theorem polyNWDesign_isNWDesign {q ℓ a : Nat} (hprime : Nat.Prime q) (hq : ℓ ≤ q) :
    IsNWDesign (q ^ (a + 1)) (q ^ 2) ℓ a (polyNWDesign q ℓ a hq hprime.pos) := by
  have : NeZero q := ⟨hprime.ne_zero⟩
  constructor
  · intro idx
    dsimp only [polyNWDesign]
    rw [card_finsetOfNodupList, List.length_map, List.length_finRange]
  · intro i j hij
    have hp_ne : polyCoeffsOfNat q (a + 1) i.val ≠ polyCoeffsOfNat q (a + 1) j.val := fun h =>
      hij (Fin.ext (polyCoeffsOfNat_injective hprime.one_le i.isLt j.isLt h))
    let p₁ := polyCoeffsOfNat q (a + 1) i.val
    let p₂ := polyCoeffsOfNat q (a + 1) j.val
    let agreeList : List (Fin q) :=
      (List.finRange q).filter (fun x =>
        decide (evalZModPoly p₁ (x.val : ZMod q) = evalZModPoly p₂ (x.val : ZMod q)))
    have hcard_agree : agreeList.length ≤ a :=
      zmodPoly_card_agree_le hprime (polyCoeffsOfNat_length q (a + 1) i.val)
        (polyCoeffsOfNat_length q (a + 1) j.val) hp_ne
    let interSet := polyNWDesign q ℓ a hq hprime.pos i ∩ polyNWDesign q ℓ a hq hprime.pos j
    let proj : Fin (q ^ 2) → Fin q := fun u =>
      ⟨u.val / q, (Nat.div_lt_iff_lt_mul hprime.pos).mpr (by simpa only [Nat.pow_two] using u.isLt)⟩
    have hmaps : ∀ u ∈ finsetElems interSet, proj u ∈ agreeList := by
      intro u hu
      obtain ⟨hui, huj⟩ := Finset.mem_inter.mp (mem_finsetElems.mp hu)
      simp only [polyNWDesign, mem_finsetOfNodupList, List.mem_map, List.mem_finRange,
        true_and] at hui huj
      obtain ⟨x₁, hx₁⟩ := hui; obtain ⟨x₂, hx₂⟩ := huj
      have hdiv1 : u.val / q = x₁.val := by rw [← hx₁]; exact pairToFinSq_div _ _
      have hdiv2 : u.val / q = x₂.val := by rw [← hx₂]; exact pairToFinSq_div _ _
      have hx_eq : x₁ = x₂ := Fin.ext (hdiv1.symm.trans hdiv2); subst hx_eq
      have hmod1 : u.val % q = (evalZModPoly p₁ (x₁.val : ZMod q)).val := by
        rw [← hx₁]; exact pairToFinSq_mod _ _
      have hmod2 : u.val % q = (evalZModPoly p₂ (x₁.val : ZMod q)).val := by
        rw [← hx₂]; exact pairToFinSq_mod _ _
      refine List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ?_⟩
      change evalZModPoly p₁ ((u.val / q : Nat) : ZMod q) =
        evalZModPoly p₂ ((u.val / q : Nat) : ZMod q)
      rw [hdiv1]; exact ZMod.val_injective q (hmod1.symm.trans hmod2)
    have hinj : ∀ u₁ ∈ finsetElems interSet, ∀ u₂ ∈ finsetElems interSet,
        proj u₁ = proj u₂ → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ hpu
      have hu₁i := (Finset.mem_inter.mp (mem_finsetElems.mp hu₁)).1
      have hu₂i := (Finset.mem_inter.mp (mem_finsetElems.mp hu₂)).1
      simp only [polyNWDesign, mem_finsetOfNodupList, List.mem_map, List.mem_finRange,
        true_and] at hu₁i hu₂i
      obtain ⟨x₁, hx₁⟩ := hu₁i; obtain ⟨x₂, hx₂⟩ := hu₂i
      have hd1 : u₁.val / q = x₁.val := by rw [← hx₁]; exact pairToFinSq_div _ _
      have hd2 : u₂.val / q = x₂.val := by rw [← hx₂]; exact pairToFinSq_div _ _
      have hx_eq : x₁ = x₂ := Fin.ext (hd1.symm.trans ((congrArg Fin.val hpu).trans hd2))
      subst hx_eq; rw [← hx₁, ← hx₂]
    calc interSet.card
        = (finsetElems interSet).length := (finsetElems_length interSet).symm
      _ ≤ agreeList.length :=
          nodup_length_le_of_inj_maps proj (finsetElems_nodup interSet) hmaps hinj
      _ ≤ a := hcard_agree

/-! ### Subsection 1B: Greedy Counting Existence (`greedy_nwDesign_exists`) -/

/-- Exhaustive choice-free list of all `k`-element sublists of a list `xs`. -/
def sublistsOfLen {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
      (sublistsOfLen k xs).map (x :: ·) ++ sublistsOfLen (k + 1) xs

/-- Exact length of `sublistsOfLen k xs` is `Nat.choose xs.length k` (`[propext, Quot.sound]`). -/
theorem sublistsOfLen_length {α : Type} :
    ∀ (k : Nat) (xs : List α), (sublistsOfLen k xs).length = Nat.choose xs.length k
  | 0, xs => by simp [sublistsOfLen]
  | k + 1, [] => by simp [sublistsOfLen]
  | k + 1, x :: xs => by
      simp only [sublistsOfLen, List.length_append, List.length_map, List.length_cons,
        sublistsOfLen_length k xs, sublistsOfLen_length (k + 1) xs, Nat.choose_succ_succ]

private theorem mem_sublistsOfLen_iff {α : Type} :
    ∀ (k : Nat) (xs : List α) (ys : List α),
      ys ∈ sublistsOfLen k xs ↔ ys.Sublist xs ∧ ys.length = k
  | 0, xs, ys => by
      simp only [sublistsOfLen, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨List.nil_sublist xs, rfl⟩
      · rintro ⟨_, hlen⟩; exact List.eq_nil_of_length_eq_zero hlen
  | k + 1, [], ys => by
      simp only [sublistsOfLen, List.not_mem_nil, false_iff, not_and]
      intro hsub hlen
      have := List.eq_nil_of_sublist_nil hsub
      subst this
      cases hlen
  | k + 1, x :: xs, ys => by
      simp only [sublistsOfLen, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨zs, hzs, rfl⟩ | hmem)
        · obtain ⟨hsub, hlen⟩ := (mem_sublistsOfLen_iff k xs zs).mp hzs
          exact ⟨List.Sublist.cons_cons x hsub, by simp [hlen]⟩
        · obtain ⟨hsub, hlen⟩ := (mem_sublistsOfLen_iff (k + 1) xs ys).mp hmem
          exact ⟨List.Sublist.cons x hsub, hlen⟩
      · rintro ⟨hsub, hlen⟩
        cases hsub with
        | cons _ hsub' =>
            right
            exact (mem_sublistsOfLen_iff (k + 1) xs ys).mpr ⟨hsub', hlen⟩
        | cons_cons _ hsub' =>
            left
            exact ⟨_, (mem_sublistsOfLen_iff k xs _).mpr ⟨hsub', Nat.succ.inj hlen⟩, rfl⟩

private theorem sublistsOfLen_nodup {α : Type} :
    ∀ (k : Nat) (xs : List α), xs.Nodup → (sublistsOfLen k xs).Nodup
  | 0, _, _ => by simp [sublistsOfLen]
  | _ + 1, [], _ => by simp [sublistsOfLen]
  | k + 1, x :: xs, hnd => by
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [sublistsOfLen]
      refine List.nodup_append.mpr ⟨?_, sublistsOfLen_nodup (k + 1) xs hxs_nd, ?_⟩
      · exact (sublistsOfLen_nodup k xs hxs_nd).map (fun _ _ h => (List.cons.inj h).2)
      · intro l₁ hl₁ l₂ hl₂ heq
        subst heq
        obtain ⟨zs, _, rfl⟩ := List.mem_map.mp hl₁
        obtain ⟨hsub, _⟩ := (mem_sublistsOfLen_iff (k + 1) xs (x :: zs)).mp hl₂
        exact hx_not (hsub.subset List.mem_cons_self)

private theorem sublist_eq_of_nodup_same_mem {α : Type} :
    ∀ {xs l₁ l₂ : List α}, xs.Nodup → l₁.Sublist xs → l₂.Sublist xs →
      (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂
  | [], _, _, _, h1, h2, _ => by
      rw [List.eq_nil_of_sublist_nil h1, List.eq_nil_of_sublist_nil h2]
  | x :: xs, l₁, l₂, hnd, h1, h2, hiff => by
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      cases h1 with
      | cons _ h1' =>
          cases h2 with
          | cons _ h2' => exact sublist_eq_of_nodup_same_mem hxs_nd h1' h2' hiff
          | cons_cons _ h2' =>
              have hx1 : x ∈ l₁ := (hiff x).mpr List.mem_cons_self
              exact absurd (h1'.subset hx1) hx_not
      | cons_cons _ h1' =>
          cases h2 with
          | cons _ h2' =>
              have hx2 : x ∈ l₂ := (hiff x).mp List.mem_cons_self
              exact absurd (h2'.subset hx2) hx_not
          | cons_cons _ h2' =>
              congr 1
              apply sublist_eq_of_nodup_same_mem hxs_nd h1' h2'
              intro a
              constructor
              · intro ha
                have hne : a ≠ x := fun h => hx_not (h ▸ h1'.subset ha)
                rcases List.mem_cons.mp ((hiff a).mp (List.mem_cons_of_mem x ha)) with rfl | hb
                · exact absurd rfl hne
                · exact hb
              · intro ha
                have hne : a ≠ x := fun h => hx_not (h ▸ h2'.subset ha)
                rcases List.mem_cons.mp ((hiff a).mpr (List.mem_cons_of_mem x ha)) with rfl | hb
                · exact absurd rfl hne
                · exact hb

/-- Convert a canonical sublist of `List.finRange d` into a `Finset (Fin d)` without
`Classical.choice`. -/
def finsetOfSublistFinRange {d : Nat} (l : List (Fin d)) (h : l.Sublist (List.finRange d)) :
    Finset (Fin d) :=
  finsetOfNodupList l ((List.nodup_finRange d).sublist h)

/-- Choice-free duplicate-free list enumerating every `ℓ`-element subset of `Fin d`. -/
def allCardSubsets (d ℓ : Nat) : List (Finset (Fin d)) :=
  (sublistsOfLen ℓ (List.finRange d)).attach.map fun ⟨l, hl⟩ =>
    finsetOfSublistFinRange l ((mem_sublistsOfLen_iff ℓ (List.finRange d) l).mp hl).1

/-- `allCardSubsets d ℓ` has exact length `Nat.choose d ℓ` (`[propext, Quot.sound]`). -/
theorem allCardSubsets_length (d ℓ : Nat) : (allCardSubsets d ℓ).length = Nat.choose d ℓ := by
  dsimp only [allCardSubsets]
  rw [List.length_map, List.length_attach, sublistsOfLen_length, List.length_finRange]

/-- `allCardSubsets d ℓ` is duplicate-free. -/
theorem allCardSubsets_nodup (d ℓ : Nat) : (allCardSubsets d ℓ).Nodup := by
  dsimp only [allCardSubsets]
  have hnd_att : (sublistsOfLen ℓ (List.finRange d)).attach.Nodup :=
    List.nodup_attach.mpr (sublistsOfLen_nodup ℓ (List.finRange d) (List.nodup_finRange d))
  refine hnd_att.map ?_
  rintro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ heq
  apply Subtype.ext
  have h1 := ((mem_sublistsOfLen_iff ℓ (List.finRange d) l₁).mp hl₁).1
  have h2 := ((mem_sublistsOfLen_iff ℓ (List.finRange d) l₂).mp hl₂).1
  apply sublist_eq_of_nodup_same_mem (List.nodup_finRange d) h1 h2
  intro a
  have hmem := congrArg (fun S : Finset (Fin d) => a ∈ S) heq
  simpa only [finsetOfSublistFinRange, mem_finsetOfNodupList, eq_iff_iff] using hmem

/-- Every `T : Finset (Fin d)` of size `ℓ` appears in `allCardSubsets d ℓ` (and conversely). -/
theorem mem_allCardSubsets_iff {d ℓ : Nat} {T : Finset (Fin d)} :
    T ∈ allCardSubsets d ℓ ↔ T.card = ℓ := by
  constructor
  · intro hT
    dsimp only [allCardSubsets] at hT
    obtain ⟨⟨l, hl⟩, _, rfl⟩ := List.mem_map.mp hT
    have hlen := ((mem_sublistsOfLen_iff ℓ (List.finRange d) l).mp hl).2
    simpa only [finsetOfSublistFinRange, card_finsetOfNodupList] using hlen
  · intro hT
    dsimp only [allCardSubsets]
    let l := finsetElems T
    have hl_sub : l.Sublist (List.finRange d) := List.filter_sublist
    have hl_len : l.length = ℓ := (finsetElems_length T).trans hT
    have hl_mem : l ∈ sublistsOfLen ℓ (List.finRange d) :=
      (mem_sublistsOfLen_iff ℓ (List.finRange d) l).mpr ⟨hl_sub, hl_len⟩
    refine List.mem_map.mpr ⟨⟨l, hl_mem⟩, List.mem_attach _ _, ?_⟩
    ext x
    simp only [finsetOfSublistFinRange, mem_finsetOfNodupList, l, mem_finsetElems]

/-- Choice-free list of `ℓ`-element subsets of `Fin d` intersecting `A` in at least `a + 1`
elements (ruled out by `A` during greedy design construction). -/
def badSetsList (d ℓ a : Nat) (A : Finset (Fin d)) : List (Finset (Fin d)) :=
  (allCardSubsets d ℓ).filter (fun T => decide (a + 1 ≤ (T ∩ A).card))

private theorem list_filter_not_length {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p x <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false,
        ↓reduceIte, List.length_cons] <;> omega

private theorem filter_sublist_length_compl {d k : Nat} {A' : List (Fin d)}
    (hsub : A'.Sublist (List.finRange d)) (hlen : A'.length = k) :
    ((List.finRange d).filter (fun x => decide (x ∉ A'))).length = d - k := by
  have hsum := list_filter_not_length (List.finRange d) (fun x => decide (x ∈ A'))
  have hmem_eq : ((List.finRange d).filter (fun x => decide (x ∈ A'))) = A' := by
    apply sublist_eq_of_nodup_same_mem (List.nodup_finRange d) List.filter_sublist hsub
    intro a
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  have hnot_eq : (List.finRange d).filter (fun x => decide (x ∉ A')) =
      (List.finRange d).filter (fun x => !decide (x ∈ A')) := by
    congr 1; funext x; by_cases h : x ∈ A' <;> simp [h]
  rw [hnot_eq]
  rw [hmem_eq, hlen, List.length_finRange] at hsum
  omega

private theorem filter_sublist_of_imp {α : Type} :
    ∀ (xs : List α) (p q : α → Bool),
      (∀ x ∈ xs, p x = true → q x = true) → (xs.filter p).Sublist (xs.filter q)
  | [], _, _, _ => List.Sublist.slnil
  | x :: xs, p, q, hpq => by
      have ih := filter_sublist_of_imp xs p q (fun y hy => hpq y (List.mem_cons_of_mem x hy))
      simp only [List.filter_cons]
      cases hpx : p x with
      | false =>
          cases q x with
          | false => exact ih
          | true => exact List.Sublist.cons x ih
      | true =>
          rw [hpq x List.mem_cons_self hpx]
          exact List.Sublist.cons_cons x ih

/-- **Single-Set Overlap Counting Bound:**
For any `A : Finset (Fin d)` of size `ℓ`, the number of `ℓ`-element subsets of `Fin d`
sharing at least `a + 1` elements with `A` is at most
`Nat.choose ℓ (a + 1) * Nat.choose (d - (a + 1)) (ℓ - (a + 1))`. -/
theorem length_badSetsList_le {d ℓ a : Nat} {A : Finset (Fin d)} (hA : A.card = ℓ) :
    (badSetsList d ℓ a A).length ≤
      Nat.choose ℓ (a + 1) * Nat.choose (d - (a + 1)) (ℓ - (a + 1)) := by
  by_cases ha : a + 1 ≤ ℓ
  · let cover : List (Finset (Fin d)) :=
      (sublistsOfLen (a + 1) (finsetElems A)).attach.flatMap fun ⟨A', hA'⟩ =>
        let rest := (List.finRange d).filter (fun x => decide (x ∉ A'))
        (sublistsOfLen (ℓ - (a + 1)) rest).attach.map fun ⟨B', hB'⟩ =>
          let hsubA : A'.Sublist (List.finRange d) :=
            ((mem_sublistsOfLen_iff (a + 1) (finsetElems A) A').mp hA').1.trans List.filter_sublist
          let hsubB : B'.Sublist (List.finRange d) :=
            ((mem_sublistsOfLen_iff (ℓ - (a + 1)) rest B').mp hB').1.trans List.filter_sublist
          finsetOfSublistFinRange A' hsubA ∪ finsetOfSublistFinRange B' hsubB
    have hnd_bad : (badSetsList d ℓ a A).Nodup := (allCardSubsets_nodup d ℓ).filter _
    have hsub_cover : ∀ T ∈ badSetsList d ℓ a A, T ∈ cover := by
      intro T hT
      obtain ⟨hT_all, hT_inter⟩ := List.mem_filter.mp hT
      have hT_card : T.card = ℓ := mem_allCardSubsets_iff.mp hT_all
      have hge : a + 1 ≤ (T ∩ A).card := decide_eq_true_eq.mp hT_inter
      let A' := (finsetElems (T ∩ A)).take (a + 1)
      have hA'_sub_TA : A'.Sublist (finsetElems (T ∩ A)) := List.take_sublist _ _
      have hA'_len : A'.length = a + 1 := by
        dsimp only [A']
        rw [List.length_take, finsetElems_length]
        exact Nat.min_eq_left hge
      have hA'_sub_A : A'.Sublist (finsetElems A) :=
        hA'_sub_TA.trans (filter_sublist_of_imp (List.finRange d) _ _ fun x _ hx =>
          decide_eq_true (Finset.mem_inter.mp (decide_eq_true_eq.mp hx)).2)
      have hA'_mem : A' ∈ sublistsOfLen (a + 1) (finsetElems A) :=
        (mem_sublistsOfLen_iff (a + 1) (finsetElems A) A').mpr ⟨hA'_sub_A, hA'_len⟩
      let rest := (List.finRange d).filter (fun x => decide (x ∉ A'))
      let B' := rest.filter (fun x => decide (x ∈ T))
      have hB'_sub_rest : B'.Sublist rest := List.filter_sublist
      have hA'_sub_T : ∀ x ∈ A', x ∈ T := fun x hx =>
        (Finset.mem_inter.mp (mem_finsetElems.mp (hA'_sub_TA.subset hx))).1
      have hB'_eq : B' = (finsetElems T).filter (fun x => decide (x ∉ A')) := by
        apply sublist_eq_of_nodup_same_mem (List.nodup_finRange d)
          (hB'_sub_rest.trans List.filter_sublist)
          (List.filter_sublist.trans List.filter_sublist)
        intro x
        simp only [B', rest, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, and_comm]
      have hB'_len : B'.length = ℓ - (a + 1) := by
        have hsum := list_filter_not_length (finsetElems T) (fun x => decide (x ∈ A'))
        have hflt_eq : (finsetElems T).filter (fun x => decide (x ∈ A')) = A' := by
          have hA'_sub_Tlist : A'.Sublist (finsetElems T) :=
            hA'_sub_TA.trans (filter_sublist_of_imp (List.finRange d) _ _ fun x _ hx =>
              decide_eq_true (Finset.mem_inter.mp (decide_eq_true_eq.mp hx)).1)
          apply sublist_eq_of_nodup_same_mem (finsetElems_nodup T) List.filter_sublist hA'_sub_Tlist
          intro x
          simp only [List.mem_filter, mem_finsetElems, decide_eq_true_eq, and_iff_right_iff_imp]
          exact hA'_sub_T x
        have hnot_eq : (finsetElems T).filter (fun x => decide (x ∉ A')) =
            (finsetElems T).filter (fun x => !decide (x ∈ A')) := by
          congr 1; funext x; by_cases h : x ∈ A' <;> simp [h]
        rw [hB'_eq, hnot_eq]
        rw [hflt_eq, hA'_len, finsetElems_length, hT_card] at hsum
        omega
      have hB'_mem : B' ∈ sublistsOfLen (ℓ - (a + 1)) rest :=
        (mem_sublistsOfLen_iff (ℓ - (a + 1)) rest B').mpr ⟨hB'_sub_rest, hB'_len⟩
      refine List.mem_flatMap.mpr ⟨⟨A', hA'_mem⟩, List.mem_attach _ _, ?_⟩
      refine List.mem_map.mpr ⟨⟨B', hB'_mem⟩, List.mem_attach _ _, ?_⟩
      ext x
      simp only [Finset.mem_union, finsetOfSublistFinRange, mem_finsetOfNodupList,
        B', rest, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      constructor
      · rintro (hxA | ⟨_, hxT⟩)
        · exact hA'_sub_T x hxA
        · exact hxT
      · intro hxT
        by_cases hxA : x ∈ A'
        · exact Or.inl hxA
        · exact Or.inr ⟨hxA, hxT⟩
    have hcover_len : cover.length =
        Nat.choose ℓ (a + 1) * Nat.choose (d - (a + 1)) (ℓ - (a + 1)) := by
      dsimp only [cover]
      rw [List.length_flatMap]
      have hconst : ∀ p ∈ (sublistsOfLen (a + 1) (finsetElems A)).attach,
          (((sublistsOfLen (ℓ - (a + 1))
              ((List.finRange d).filter (fun x => decide (x ∉ p.val)))).attach.map
            fun ⟨B', hB'⟩ =>
              finsetOfSublistFinRange p.val
                (((mem_sublistsOfLen_iff (a + 1) (finsetElems A) p.val).mp p.property).1.trans
                  List.filter_sublist) ∪
              finsetOfSublistFinRange B'
                (((mem_sublistsOfLen_iff (ℓ - (a + 1)) _ B').mp hB').1.trans
                  List.filter_sublist)).length) =
            Nat.choose (d - (a + 1)) (ℓ - (a + 1)) := by
        rintro ⟨A', hA'⟩ _
        rw [List.length_map, List.length_attach, sublistsOfLen_length]
        obtain ⟨hsubA', hlenA'⟩ := (mem_sublistsOfLen_iff (a + 1) (finsetElems A) A').mp hA'
        rw [filter_sublist_length_compl (hsubA'.trans List.filter_sublist) hlenA']
      rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, smul_eq_mul,
        List.length_attach, sublistsOfLen_length, finsetElems_length, hA]
    exact hcover_len ▸ nodup_length_le_of_subset hnd_bad hsub_cover
  · have hempty : badSetsList d ℓ a A = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun T hT => by
        obtain ⟨hT_all, hT_ge⟩ := List.mem_filter.mp hT
        have := mem_allCardSubsets_iff.mp hT_all
        have := decide_eq_true_eq.mp hT_ge
        have := Finset.card_le_card (s := T ∩ A) (t := T) Finset.inter_subset_left
        omega
    rw [hempty]; exact Nat.zero_le _

/-- Choice-free greedy extension step: appends the first `ℓ`-element subset of `Fin d` whose
intersection with every previously chosen set has size `≤ a`. -/
def greedyExtend (d ℓ a : Nat) (acc : List (Finset (Fin d))) : List (Finset (Fin d)) :=
  match (allCardSubsets d ℓ).find? (fun T => acc.all (fun S => decide ((T ∩ S).card ≤ a))) with
  | some T => acc ++ [T]
  | none => acc

/-- Iterate `greedyExtend` `m` times from the empty list. -/
def greedyDesignList (m d ℓ a : Nat) : List (Finset (Fin d)) :=
  match m with
  | 0 => []
  | k + 1 => greedyExtend d ℓ a (greedyDesignList k d ℓ a)

private theorem flatMap_badSets_length_le (d ℓ a : Nat) (acc : List (Finset (Fin d)))
    (hcard : ∀ S ∈ acc, S.card = ℓ) :
    (acc.flatMap (badSetsList d ℓ a)).length ≤
      acc.length * (Nat.choose ℓ (a + 1) * Nat.choose (d - (a + 1)) (ℓ - (a + 1))) := by
  induction acc with
  | nil => simp
  | cons S rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hS := length_badSetsList_le (d := d) (ℓ := ℓ) (a := a) (hcard S List.mem_cons_self)
      have hrest := ih (fun U hU => hcard U (List.mem_cons_of_mem S hU))
      omega

private theorem greedyExtend_preserves {d ℓ a : Nat} {acc : List (Finset (Fin d))}
    (hcard : ∀ S ∈ acc, S.card = ℓ)
    (hpair : ∀ i j : Fin acc.length, i ≠ j → (acc[i.val] ∩ acc[j.val]).card ≤ a)
    (hbound : acc.length * (Nat.choose ℓ (a + 1) * Nat.choose (d - (a + 1)) (ℓ - (a + 1))) <
      Nat.choose d ℓ) :
    let ext := greedyExtend d ℓ a acc
    ext.length = acc.length + 1 ∧
    (∀ S ∈ ext, S.card = ℓ) ∧
    (∀ i j : Fin ext.length, i ≠ j → (ext[i.val] ∩ ext[j.val]).card ≤ a) := by
  let badAll := acc.flatMap (badSetsList d ℓ a)
  have hbad_lt : badAll.length < (allCardSubsets d ℓ).length := by
    rw [allCardSubsets_length]
    exact Nat.lt_of_le_of_lt (flatMap_badSets_length_le d ℓ a acc hcard) hbound
  obtain ⟨T₀, hT₀_mem, hT₀_not_bad⟩ :=
    ConstructiveKarpLipton.exists_not_mem_of_nodup_length_lt (allCardSubsets_nodup d ℓ) hbad_lt
  have hT₀_good : acc.all (fun S => decide ((T₀ ∩ S).card ≤ a)) = true :=
    List.all_eq_true.mpr fun S hS => decide_eq_true <| by
      by_cases hle : (T₀ ∩ S).card ≤ a
      · exact hle
      · exact absurd (List.mem_flatMap.mpr
          ⟨S, hS, List.mem_filter.mpr ⟨hT₀_mem, decide_eq_true (by omega)⟩⟩) hT₀_not_bad
  have hex_find : ∃ T, (allCardSubsets d ℓ).find?
      (fun U => acc.all (fun S => decide ((U ∩ S).card ≤ a))) = some T := by
    cases hfind : (allCardSubsets d ℓ).find?
        (fun U => acc.all (fun S => decide ((U ∩ S).card ≤ a))) with
    | none => exact absurd hT₀_good (List.find?_eq_none.mp hfind T₀ hT₀_mem)
    | some T => exact ⟨T, rfl⟩
  obtain ⟨T, hfind⟩ := hex_find
  have hext_eq : greedyExtend d ℓ a acc = acc ++ [T] := by dsimp only [greedyExtend]; rw [hfind]
  have hT_card : T.card = ℓ := mem_allCardSubsets_iff.mp (List.mem_of_find?_eq_some hfind)
  have hall := List.all_eq_true.mp
    (List.find?_some (p := fun U => acc.all (fun S => decide ((U ∩ S).card ≤ a))) hfind)
  have hlen_ext : (acc ++ [T]).length = acc.length + 1 := by simp
  dsimp only
  suffices hgoal : ∀ L : List (Finset (Fin d)), L = acc ++ [T] →
      L.length = acc.length + 1 ∧ (∀ S ∈ L, S.card = ℓ) ∧
      (∀ i j : Fin L.length, i ≠ j → (L[i.val] ∩ L[j.val]).card ≤ a) from
    hgoal (greedyExtend d ℓ a acc) hext_eq
  rintro _ rfl
  refine ⟨hlen_ext, ?_, ?_⟩
  · intro S hS
    rcases List.mem_append.mp hS with hS_acc | hS_T
    · exact hcard S hS_acc
    · simp only [List.mem_singleton] at hS_T; exact hS_T ▸ hT_card
  · intro i j hij
    by_cases hi : i.val < acc.length <;> by_cases hj : j.val < acc.length
    · rw [List.getElem_append_left hi, List.getElem_append_left hj]
      exact hpair ⟨i.val, hi⟩ ⟨j.val, hj⟩
        (fun h => hij (Fin.ext (congrArg (Fin.val : Fin acc.length → Nat) h)))
    · have hj_eq : j.val = acc.length := by have := j.isLt; omega
      rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_eq hj_eq.symm)]
      simp only [hj_eq, Nat.sub_self, List.getElem_cons_zero]
      rw [Finset.inter_comm]
      exact decide_eq_true_eq.mp (hall acc[i.val] (List.getElem_mem hi))
    · have hi_eq : i.val = acc.length := by have := i.isLt; omega
      rw [List.getElem_append_right (Nat.le_of_eq hi_eq.symm), List.getElem_append_left hj]
      simp only [hi_eq, Nat.sub_self, List.getElem_cons_zero]
      exact decide_eq_true_eq.mp (hall acc[j.val] (List.getElem_mem hj))
    · have hi_eq : i.val = acc.length := by have := i.isLt; omega
      have hj_eq : j.val = acc.length := by have := j.isLt; omega
      exact absurd (Fin.ext (hi_eq.trans hj_eq.symm)) hij

private theorem greedyDesignList_spec (m d ℓ a : Nat)
    (hbound : ∀ k < m,
      k * (Nat.choose ℓ (a + 1) * Nat.choose (d - (a + 1)) (ℓ - (a + 1))) < Nat.choose d ℓ) :
    let L := greedyDesignList m d ℓ a
    L.length = m ∧
    (∀ S ∈ L, S.card = ℓ) ∧
    (∀ i j : Fin L.length, i ≠ j → (L[i.val] ∩ L[j.val]).card ≤ a) := by
  induction m with
  | zero =>
      refine ⟨rfl, (fun _ h => by cases h), (fun i => absurd i.isLt (Nat.not_lt_zero _))⟩
  | succ k ih =>
      obtain ⟨hlen, hcard, hpair⟩ := ih (fun r hr => hbound r (Nat.lt_succ_of_lt hr))
      have hk_bound : (greedyDesignList k d ℓ a).length *
          (Nat.choose ℓ (a + 1) * Nat.choose (d - (a + 1)) (ℓ - (a + 1))) < Nat.choose d ℓ := by
        rw [hlen]
        exact hbound k (Nat.lt_succ_self k)
      obtain ⟨h1, h2, h3⟩ := greedyExtend_preserves hcard hpair hk_bound
      exact ⟨by rw [greedyDesignList, h1, hlen], h2, h3⟩

/-- **Greedy Combinatorial Design Existence (`greedy_nwDesign_exists`):**
Whenever `(m - 1) * (Nat.choose ℓ (a + 1) * Nat.choose (d - (a + 1)) (ℓ - (a + 1))) < Nat.choose d ℓ`,
deterministic greedy selection constructs an explicit `(ℓ, a)`-design of `m` subsets of `Fin d`. -/
theorem greedy_nwDesign_exists {m d ℓ a : Nat}
    (hbound : (m - 1) * (Nat.choose ℓ (a + 1) * Nat.choose (d - (a + 1)) (ℓ - (a + 1))) <
      Nat.choose d ℓ) :
    ∃ S : Fin m → Finset (Fin d), IsNWDesign m d ℓ a S := by
  have hk : ∀ k < m,
      k * (Nat.choose ℓ (a + 1) * Nat.choose (d - (a + 1)) (ℓ - (a + 1))) < Nat.choose d ℓ :=
    fun k hkm => Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : k ≤ m - 1)) hbound
  obtain ⟨hlen, hcard, hpair⟩ := greedyDesignList_spec m d ℓ a hk
  let L := greedyDesignList m d ℓ a
  exact ⟨fun i => L[i.val]'(hlen.symm ▸ i.isLt),
    fun i => hcard _ (List.getElem_mem (hlen.symm ▸ i.isLt)),
    fun i j hij => hpair ⟨i.val, hlen.symm ▸ i.isLt⟩ ⟨j.val, hlen.symm ▸ j.isLt⟩
      (fun h => hij (Fin.ext (congrArg (Fin.val : Fin L.length → Nat) h)))⟩

/-- Convenience form of `greedy_nwDesign_exists` using the slightly stronger hypothesis
`m * (Nat.choose ℓ (a + 1) * Nat.choose (d - (a + 1)) (ℓ - (a + 1))) < Nat.choose d ℓ`. -/
theorem greedy_nwDesign_exists_of_mul_lt {m d ℓ a : Nat}
    (hbound : m * (Nat.choose ℓ (a + 1) * Nat.choose (d - (a + 1)) (ℓ - (a + 1))) <
      Nat.choose d ℓ) :
    ∃ S : Fin m → Finset (Fin d), IsNWDesign m d ℓ a S :=
  greedy_nwDesign_exists (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le m 1)) hbound)

end NWDesigns

/-! ## Section 2: Nisan–Wigderson Generator `NW_{S, f}`, Yao Hybrid, and Circuit Reconstruction -/

section NWGeneratorAndReconstruction

/-! ### Subsection 2A: Choice-Free Enumeration of `{0,1}^n`, `nwGen`, and Finite Counting -/

/-- Prepend a Boolean bit `b` onto a bit vector `v : Fin n → Bool`. -/
def consFinVec {n : Nat} (b : Bool) (v : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i =>
    match i with
    | ⟨0, _⟩ => b
    | ⟨k + 1, hk⟩ => v ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Drop coordinate `0` from a bit vector `v : Fin (n + 1) → Bool`. -/
def tailFinVec {n : Nat} (v : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun k => v ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

/-- Reconstructing `v : Fin (n + 1) → Bool` from its head bit and tail is the identity. -/
theorem consFinVec_head_tail {n : Nat} (v : Fin (n + 1) → Bool) :
    consFinVec (v ⟨0, Nat.zero_lt_succ n⟩) (tailFinVec v) = v := by
  funext i
  rcases i with ⟨_ | k, hk⟩ <;> rfl

/-- Exhaustive choice-free enumeration of all `2 ^ n` Boolean vectors `Fin n → Bool`. -/
def allFinVecs : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => absurd i.isLt (Nat.not_lt_zero _)]
  | n + 1 => (allFinVecs n).map (consFinVec false) ++ (allFinVecs n).map (consFinVec true)

/-- `allFinVecs n` has exact length `2 ^ n`. -/
theorem allFinVecs_length (n : Nat) : (allFinVecs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [allFinVecs, List.length_append, List.length_map, ih, Nat.pow_succ, Nat.mul_two]

/-- `allFinVecs n` contains no duplicate vectors. -/
theorem allFinVecs_nodup (n : Nat) : (allFinVecs n).Nodup := by
  induction n with
  | zero => exact List.nodup_singleton _
  | succ k ih =>
      dsimp only [allFinVecs]
      have hinj : ∀ b : Bool, Function.Injective (consFinVec (n := k) b) := fun b _ _ h =>
        funext fun i => congrFun h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      refine List.nodup_append.mpr ⟨ih.map (hinj false), ih.map (hinj true), ?_⟩
      intro u₁ hu₁ u₂ hu₂ heq
      obtain ⟨v₁, _, rfl⟩ := List.mem_map.mp hu₁; obtain ⟨v₂, _, rfl⟩ := List.mem_map.mp hu₂
      cases congrFun heq ⟨0, Nat.zero_lt_succ k⟩

/-- Every vector `v : Fin n → Bool` belongs to `allFinVecs n`. -/
theorem mem_allFinVecs : ∀ (n : Nat) (v : Fin n → Bool), v ∈ allFinVecs n
  | 0, v => by
      simp only [allFinVecs, List.mem_singleton]
      exact funext fun i => absurd i.isLt (Nat.not_lt_zero _)
  | n + 1, v => by
      dsimp only [allFinVecs]; rw [← consFinVec_head_tail v]
      cases v ⟨0, Nat.zero_lt_succ n⟩ with
      | false => exact List.mem_append_left _ (List.mem_map.mpr ⟨tailFinVec v, mem_allFinVecs n _, rfl⟩)
      | true => exact List.mem_append_right _ (List.mem_map.mpr ⟨tailFinVec v, mem_allFinVecs n _, rfl⟩)

/-- Convert a vector `v : Fin n → Bool` into a `Word` (`List Bool`) of exact length `n`. -/
def finVecToWord {n : Nat} (v : Fin n → Bool) : Word := (List.finRange n).map v

/-- Convert a `Word` into a vector `Fin n → Bool` via `OracleCircuit.lookup`. -/
def wordToFinVec (n : Nat) (w : Word) : Fin n → Bool := fun i => OracleCircuit.lookup w i.val

/-- `finVecToWord v` always has length `n`. -/
@[simp] theorem finVecToWord_length {n : Nat} (v : Fin n → Bool) : (finVecToWord v).length = n := by
  simp only [finVecToWord, List.length_map, List.length_finRange]

/-- Reading index `i` of `finVecToWord v` recovers `v i`. -/
@[simp] theorem lookup_finVecToWord {n : Nat} (v : Fin n → Bool) (i : Fin n) :
    OracleCircuit.lookup (finVecToWord v) i.val = v i := by
  have hi : i.val < (finVecToWord v).length := by rw [finVecToWord_length]; exact i.isLt
  rw [lookup_eq_getElem hi]
  simp only [finVecToWord, List.getElem_map, List.getElem_finRange]; congr 1

/-- Round-trip `wordToFinVec n (finVecToWord v) = v`. -/
@[simp] theorem wordToFinVec_finVecToWord {n : Nat} (v : Fin n → Bool) :
    wordToFinVec n (finVecToWord v) = v := funext (lookup_finVecToWord v)

/-- Round-trip `finVecToWord (wordToFinVec n w) = w` for any word `w` of length `n`. -/
theorem finVecToWord_wordToFinVec {n : Nat} {w : Word} (hw : w.length = n) :
    finVecToWord (wordToFinVec n w) = w := by
  refine List.ext_getElem (by rw [finVecToWord_length, hw]) fun i _ hi2 => ?_
  simp only [finVecToWord, wordToFinVec, List.getElem_map, List.getElem_finRange]
  exact lookup_eq_getElem hi2

/-- Evaluate a `B2Circuit` on a bit vector `v : Fin n → Bool`. -/
def evalB2Fin {n : Nat} (C : B2Circuit) (v : Fin n → Bool) : Bool := C.eval (finVecToWord v)

/-- Choice-free involution invariance for finite list filtering: if `σ` is an involution on a
duplicate-free exhaustive list `xs`, then filtering `xs` by `p ∘ σ` has the same length as
filtering `xs` by `p`. -/
theorem filter_length_involution {α : Type} [DecidableEq α] {xs : List α}
    (hnd : xs.Nodup) (hmem : ∀ x : α, x ∈ xs) (σ : α → α) (hσ : ∀ x, σ (σ x) = x)
    (p : α → Bool) :
    (xs.filter (fun x => p (σ x))).length = (xs.filter p).length := by
  have hle : ∀ (q : α → Bool), (xs.filter (fun x => q (σ x))).length ≤ (xs.filter q).length :=
    fun q => nodup_length_le_of_inj_maps σ (hnd.filter _)
      (fun x hx => List.mem_filter.mpr ⟨hmem (σ x), (List.mem_filter.mp hx).2⟩)
      (fun x _ y _ hxy => by have := congrArg σ hxy; rwa [hσ x, hσ y] at this)
  have h2 := hle (fun x => p (σ x))
  rw [show (fun x => p (σ (σ x))) = p from funext fun x => by rw [hσ x]] at h2
  exact Nat.le_antisymm (hle p) h2

/-- Choice-free finite averaging (`Nat`): every nonempty list contains an element achieving
at least the mean value of `g`. -/
theorem exists_mem_nat_mul_ge_sum {α : Type} :
    ∀ (xs : List α), xs ≠ [] → ∀ (g : α → Nat),
      ∃ x ∈ xs, (xs.map g).sum ≤ xs.length * g x
  | [], hne, _ => absurd rfl hne
  | [x], _, g => ⟨x, List.mem_singleton_self x, by simp⟩
  | x :: y :: ys, _, g => by
      obtain ⟨m, hm_mem, hm_le⟩ := exists_mem_nat_mul_ge_sum (y :: ys) (List.cons_ne_nil _ _) g
      by_cases hgx : g m ≤ g x
      · refine ⟨x, List.mem_cons_self, ?_⟩
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at hm_le ⊢
        have hmul : ys.length * g m ≤ ys.length * g x := Nat.mul_le_mul_left _ hgx
        omega
      · refine ⟨m, List.mem_cons_of_mem x hm_mem, ?_⟩
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at hm_le ⊢
        omega

/-- Choice-free finite averaging (`Int`): every nonempty list contains an element achieving
at least the mean integer value of `g`. -/
theorem exists_mem_int_mul_ge_sum {α : Type} :
    ∀ (xs : List α), xs ≠ [] → ∀ (g : α → Int),
      ∃ x ∈ xs, (xs.map g).sum ≤ (xs.length : Int) * g x
  | [], hne, _ => absurd rfl hne
  | [x], _, g => ⟨x, List.mem_singleton_self x, by simp⟩
  | x :: y :: ys, _, g => by
      obtain ⟨m, hm_mem, hm_le⟩ := exists_mem_int_mul_ge_sum (y :: ys) (List.cons_ne_nil _ _) g
      by_cases hgx : g m ≤ g x
      · refine ⟨x, List.mem_cons_self, ?_⟩
        simp only [List.map_cons, List.sum_cons, List.length_cons] at hm_le ⊢
        have hmul : ((ys.length + 1 : Nat) : Int) * g m ≤ ((ys.length + 1 : Nat) : Int) * g x :=
          Int.mul_le_mul_of_nonneg_left hgx (Int.natCast_nonneg _)
        have heq : (((ys.length + 1 : Nat) + 1 : Nat) : Int) * g x =
            g x + ((ys.length + 1 : Nat) : Int) * g x := by push_cast; ring
        rw [heq]; omega
      · refine ⟨m, List.mem_cons_of_mem x hm_mem, ?_⟩
        simp only [List.map_cons, List.sum_cons, List.length_cons] at hm_le ⊢
        have heq : (((ys.length + 1 : Nat) + 1 : Nat) : Int) * g m =
            g m + ((ys.length + 1 : Nat) : Int) * g m := by push_cast; ring
        rw [heq]; omega

/-- Find the index of an element `x` in a list `l` (choice-free). -/
def indexInList {α : Type} [DecidableEq α] : List α → α → Option Nat
  | [], _ => none
  | y :: ys, x => if y = x then some 0 else (indexInList ys x).map (· + 1)

private theorem indexInList_getElem {α : Type} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ (i : Nat) (hi : i < l.length),
      indexInList l l[i] = some i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | y :: ys, hnd, 0, _ => by simp [indexInList]
  | y :: ys, hnd, i + 1, hi => by
      obtain ⟨hy_not, hys_nd⟩ := List.nodup_cons.mp hnd
      have hi' : i < ys.length := Nat.lt_of_succ_lt_succ hi
      have hne : y ≠ ys[i] := fun h => hy_not (h ▸ List.getElem_mem hi')
      simp only [List.getElem_cons_succ, indexInList, hne, ↓reduceIte,
        indexInList_getElem ys hys_nd i hi', Option.map_some]

private theorem indexInList_eq_some_iff {α : Type} [DecidableEq α] :
    ∀ (l : List α) (x : α) (i : Nat),
      indexInList l x = some i → ∃ hi : i < l.length, l[i] = x
  | [], _, _, h => by cases h
  | y :: ys, x, i, h => by
      dsimp only [indexInList] at h
      by_cases hyx : y = x
      · simp only [hyx, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨Nat.zero_lt_succ _, hyx⟩
      · simp only [hyx, ↓reduceIte] at h
        cases hsub : indexInList ys x with
        | none => rw [hsub] at h; cases h
        | some j =>
            rw [hsub] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨hj, hget⟩ := indexInList_eq_some_iff ys x j hsub
            exact ⟨Nat.succ_lt_succ hj, hget⟩

private theorem indexInList_eq_none_of_not_mem {α : Type} [DecidableEq α] :
    ∀ (l : List α) (x : α), x ∉ l → indexInList l x = none
  | [], _, _ => rfl
  | y :: ys, x, hnot => by
      have hne : y ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
      have htail : x ∉ ys := fun h => hnot (List.mem_cons_of_mem y h)
      simp only [indexInList, hne, ↓reduceIte, indexInList_eq_none_of_not_mem ys x htail,
        Option.map_none]

/-- Restrict a `d`-bit seed `z : Fin d → Bool` to the `ℓ` coordinates selected by `A : Finset (Fin d)`
in ascending `Fin d` order. -/
def restrictBit {d ℓ : Nat} (A : Finset (Fin d)) (z : Fin d → Bool) : Fin ℓ → Bool :=
  let elems := finsetElems A
  fun k =>
    match elems[k.val]? with
    | some p => z p
    | none => false

/-- **The Nisan–Wigderson Pseudorandom Generator `NW_{S, f}`:**
Given a design `S : Fin m → Finset (Fin d)` and a Boolean function `f : (Fin ℓ → Bool) → Bool`,
maps a `d`-bit seed `z` to the `m`-bit output whose `i`-th bit is `f (z|_{S i})`. -/
def nwGen {m d ℓ : Nat} (S : Fin m → Finset (Fin d)) (f : (Fin ℓ → Bool) → Bool)
    (z : Fin d → Bool) : Fin m → Bool :=
  fun i => f (restrictBit (S i) z)

/-- Number of inputs `x ∈ {0,1}^n` accepted by predicate `D : (Fin n → Bool) → Bool`. -/
def acceptCount (n : Nat) (D : (Fin n → Bool) → Bool) : Nat :=
  ((allFinVecs n).filter D).length

/-- Number of seeds `z ∈ {0,1}^d` whose generator output `G z` is accepted by `D`. -/
def genAcceptCount (d m : Nat) (G : (Fin d → Bool) → (Fin m → Bool))
    (D : (Fin m → Bool) → Bool) : Nat :=
  ((allFinVecs d).filter (fun z => D (G z))).length

/-- Cross-multiplied distinguishing discrepancy
`|genAcceptCount d m G D * 2 ^ m - acceptCount m D * 2 ^ d|`. -/
def distinguishGap (d m : Nat) (G : (Fin d → Bool) → (Fin m → Bool))
    (D : (Fin m → Bool) → Bool) : Nat :=
  let g := genAcceptCount d m G D * 2 ^ m
  let u := acceptCount m D * 2 ^ d
  if u ≤ g then g - u else u - g

/-- `D` distinguishes `G(U_d)` from `U_m` with advantage at least `1 / invEps`, expressed
without rationals as `2 ^ d * 2 ^ m ≤ invEps * distinguishGap d m G D`. -/
def DistinguishesWithInvAdv (d m : Nat) (G : (Fin d → Bool) → (Fin m → Bool))
    (D : (Fin m → Bool) → Bool) (invEps : Nat) : Prop :=
  2 ^ d * 2 ^ m ≤ invEps * distinguishGap d m G D

/-- `G` fools every well-formed `m`-input `B2Circuit` of size `≤ s` to within strictly less
than `1 / invEps` advantage (`invEps * distinguishGap < 2 ^ d * 2 ^ m`). -/
def FoolsB2Circuits (d m : Nat) (G : (Fin d → Bool) → (Fin m → Bool))
    (s invEps : Nat) : Prop :=
  ∀ D : B2Circuit, D.WellFormed → D.varCount = m → D.size ≤ s →
    ¬ DistinguishesWithInvAdv d m G (evalB2Fin D) invEps

/-- Exact number of inputs `x ∈ {0,1}^ℓ` on which `g` agrees with `f`. -/
def agreeCount (ℓ : Nat) (g f : (Fin ℓ → Bool) → Bool) : Nat :=
  ((allFinVecs ℓ).filter (fun x => g x == f x)).length

/-- `f : (Fin ℓ → Bool) → Bool` is `(s, invBias)`-average-case hard for `B2Circuit`s if no
well-formed `ℓ`-input `B2Circuit` of size `≤ s` agrees with `f` on at least
`1/2 + 1 / invBias` of `{0,1}^ℓ` (equivalently `2 * invBias * agreeCount < (invBias + 2) * 2 ^ ℓ`). -/
def IsAvgCaseHardB2 (ℓ s invBias : Nat) (f : (Fin ℓ → Bool) → Bool) : Prop :=
  ∀ C : B2Circuit, C.WellFormed → C.varCount = ℓ → C.size ≤ s →
    ¬ (invBias * 2 ^ ℓ + 2 * 2 ^ ℓ ≤ 2 * invBias * agreeCount ℓ (evalB2Fin C) f)

/-! ### Subsection 2B: Yao Hybrid and Next-Bit Prediction (`distinguisher_to_nextBit_predictor`) -/

/-- The `k`-th Yao hybrid vector combining the first `k` bits of `G z` with the remaining
bits `k .. m - 1` of uniform `r : Fin m → Bool`. -/
def hybridVec {d m : Nat} (G : (Fin d → Bool) → (Fin m → Bool)) (k : Nat)
    (z : Fin d → Bool) (r : Fin m → Bool) : Fin m → Bool :=
  fun j => if j.val < k then G z j else r j

/-- Flip bit `i` of a vector `r : Fin m → Bool`. -/
def flipBit {m : Nat} (r : Fin m → Bool) (i : Fin m) : Fin m → Bool :=
  fun j => if j = i then !(r j) else r j

private theorem flipBit_involutive {m : Nat} (i : Fin m) (r : Fin m → Bool) :
    flipBit (flipBit r i) i = r := by
  funext j
  dsimp only [flipBit]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Exact count of pairs `(z, r) ∈ {0,1}^d × {0,1}^m` accepted by `D` on `hybridVec G k z r`. -/
def hybridCount (d m : Nat) (G : (Fin d → Bool) → (Fin m → Bool))
    (D : (Fin m → Bool) → Bool) (k : Nat) : Nat :=
  ((allFinVecs d).map fun z =>
    ((allFinVecs m).filter (fun r => D (hybridVec G k z r))).length).sum

/-- Yao's next-bit predictor at index `i` with polarity `flip` and fixed suffix `r`:
feeds `(prefix_{< i}, r_{≥ i})` into `D` (negated if `flip = true`) and outputs `r i` on
acceptance or `!(r i)` on rejection. -/
def nextBitPred {m : Nat} (D : (Fin m → Bool) → Bool) (flip : Bool) (i : Fin m)
    (r : Fin m → Bool) (pref : Fin m → Bool) : Bool :=
  let u : Fin m → Bool := fun j => if j.val < i.val then pref j else r j
  let dVal := xor (D u) flip
  if dVal then r i else !(r i)

private theorem list_sum_const_nat {α : Type} (xs : List α) (c : Nat) :
    (xs.map (fun _ => c)).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
      omega

private theorem hybridCount_zero (d m : Nat) (G : (Fin d → Bool) → (Fin m → Bool))
    (D : (Fin m → Bool) → Bool) :
    hybridCount d m G D 0 = acceptCount m D * 2 ^ d := by
  unfold hybridCount acceptCount
  have hhyb : ∀ z, (fun r => D (hybridVec G 0 z r)) = D := fun z => by
    funext r
    have : hybridVec G 0 z r = r := by
      funext j; simp [hybridVec]
    rw [this]
  simp only [hhyb, list_sum_const_nat, allFinVecs_length, Nat.mul_comm]

private theorem list_sum_ite_const {α : Type} (xs : List α) (p : α → Bool) (c : Nat) :
    (xs.map fun x => if p x then c else 0).sum = (xs.filter p).length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases p x with
      | true => simp [Nat.add_mul, Nat.add_comm]
      | false => simp

private theorem hybridCount_full (d m : Nat) (G : (Fin d → Bool) → (Fin m → Bool))
    (D : (Fin m → Bool) → Bool) :
    hybridCount d m G D m = genAcceptCount d m G D * 2 ^ m := by
  unfold hybridCount genAcceptCount
  have hstep : ∀ z : Fin d → Bool,
      ((allFinVecs m).filter (fun r => D (hybridVec G m z r))).length =
        if D (G z) then 2 ^ m else 0 := by
    intro z
    have hhyb : ∀ r, hybridVec G m z r = G z := fun r => funext fun j => by simp [hybridVec, j.isLt]
    simp only [hhyb]
    cases D (G z) <;> simp [allFinVecs_length]
  simp only [hstep]
  exact list_sum_ite_const (allFinVecs d) (fun z => D (G z)) (2 ^ m)

private theorem list_sum_filter_bool {α : Type} (xs : List α) (p : α → Bool) :
    (xs.map fun x => if p x then (1 : Nat) else 0).sum = (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases p x <;> simp [Nat.add_comm]

private theorem list_sum_add_nat {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

private theorem hybridVec_succ_flipBit {d m : Nat} (G : (Fin d → Bool) → (Fin m → Bool))
    (i : Fin m) (z : Fin d → Bool) (r : Fin m → Bool) :
    hybridVec G (i.val + 1) z (flipBit r i) = hybridVec G (i.val + 1) z r := by
  funext j
  dsimp only [hybridVec, flipBit]
  by_cases hlt : j.val < i.val + 1
  · simp [hlt]
  · have hne : j ≠ i := fun h => hlt (by rw [h]; exact Nat.lt_succ_self _)
    simp [hlt, hne]

private theorem yao_pointwise_pair_identity {d m : Nat}
    (G : (Fin d → Bool) → (Fin m → Bool)) (D' : (Fin m → Bool) → Bool)
    (i : Fin m) (z : Fin d → Bool) (r : Fin m → Bool) :
    let u0 := hybridVec G i.val z r
    let u1 := hybridVec G i.val z (flipBit r i)
    let v0 := hybridVec G (i.val + 1) z r
    let v1 := hybridVec G (i.val + 1) z (flipBit r i)
    let p0 := ((if D' u0 then r i else !(r i)) == G z i)
    let p1 := ((if D' u1 then (flipBit r i) i else !((flipBit r i) i)) == G z i)
    ((if p0 then (1 : Nat) else 0) + (if p1 then 1 else 0)) +
      ((if D' u0 then 1 else 0) + (if D' u1 then 1 else 0)) =
      1 + ((if D' v0 then 1 else 0) + (if D' v1 then 1 else 0)) := by
  dsimp only
  rw [hybridVec_succ_flipBit G i z r, show flipBit r i i = !(r i) by simp [flipBit]]
  have hhyb_eq : ∀ r' : Fin m → Bool, r' i = G z i → (∀ j ≠ i, r' j = r j) →
      hybridVec G i.val z r' = hybridVec G (i.val + 1) z r := fun r' hi hne => by
    funext j; dsimp only [hybridVec]
    by_cases hlt : j.val < i.val
    · simp [hlt, Nat.lt_succ_of_lt hlt]
    · by_cases heq : j.val = i.val
      · have hj : j = i := Fin.ext heq; subst hj; simp [hi]
      · have hne' : j ≠ i := fun h => heq (congrArg Fin.val h)
        simp [hlt, show ¬ j.val < i.val + 1 by omega, hne j hne']
  by_cases hri : r i = G z i
  · rw [hhyb_eq r hri (fun _ _ => rfl), hri]
    cases D' (hybridVec G (i.val + 1) z r) <;>
      cases D' (hybridVec G i.val z (flipBit r i)) <;> cases G z i <;> rfl
  · have hri' : r i = !(G z i) := by cases hr : r i <;> cases hg : G z i <;> simp_all
    have hf_eq : flipBit r i i = G z i := by simp [flipBit, hri']
    rw [hhyb_eq (flipBit r i) hf_eq (fun j hne => by simp [flipBit, hne]), hri']
    cases D' (hybridVec G i.val z r) <;>
      cases D' (hybridVec G (i.val + 1) z r) <;> cases G z i <;> rfl

private theorem yao_step_exact_count {d m : Nat}
    (G : (Fin d → Bool) → (Fin m → Bool)) (D : (Fin m → Bool) → Bool) (flip : Bool)
    (i : Fin m) :
    let D' : (Fin m → Bool) → Bool := fun y => xor (D y) flip
    let predTotal :=
      ((allFinVecs d).map fun z =>
        ((allFinVecs m).filter (fun r => nextBitPred D flip i r (G z) == G z i)).length).sum
    2 * predTotal + 2 * hybridCount d m G D' i.val =
      2 ^ d * 2 ^ m + 2 * hybridCount d m G D' (i.val + 1) := by
  intro D' predTotal
  have hper_z : ∀ z : Fin d → Bool,
      2 * ((allFinVecs m).filter (fun r => nextBitPred D flip i r (G z) == G z i)).length +
        2 * ((allFinVecs m).filter (fun r => D' (hybridVec G i.val z r))).length =
        2 ^ m + 2 * ((allFinVecs m).filter (fun r => D' (hybridVec G (i.val + 1) z r))).length := by
    intro z
    have hinv : ∀ p : (Fin m → Bool) → Bool,
        ((allFinVecs m).filter (fun r => p (flipBit r i))).length =
        ((allFinVecs m).filter p).length :=
      filter_length_involution (allFinVecs_nodup m) (mem_allFinVecs m)
        (fun r => flipBit r i) (flipBit_involutive i)
    have hsum_eq :
        ((allFinVecs m).map fun r =>
          ((if nextBitPred D flip i r (G z) == G z i then (1 : Nat) else 0) +
           (if nextBitPred D flip i (flipBit r i) (G z) == G z i then 1 else 0)) +
          ((if D' (hybridVec G i.val z r) then 1 else 0) +
           (if D' (hybridVec G i.val z (flipBit r i)) then 1 else 0))).sum =
        ((allFinVecs m).map fun r =>
          1 + ((if D' (hybridVec G (i.val + 1) z r) then (1 : Nat) else 0) +
               (if D' (hybridVec G (i.val + 1) z (flipBit r i)) then 1 else 0))).sum := by
      congr 1; apply List.map_congr_left; intro r _; exact yao_pointwise_pair_identity G D' i z r
    rw [list_sum_add_nat, list_sum_add_nat, list_sum_add_nat,
      list_sum_filter_bool, list_sum_filter_bool, list_sum_filter_bool, list_sum_filter_bool,
      hinv (fun r => nextBitPred D flip i r (G z) == G z i),
      hinv (fun r => D' (hybridVec G i.val z r))] at hsum_eq
    rw [list_sum_add_nat, list_sum_const_nat, allFinVecs_length, Nat.mul_one,
      list_sum_add_nat, list_sum_filter_bool, list_sum_filter_bool,
      hinv (fun r => D' (hybridVec G (i.val + 1) z r))] at hsum_eq
    omega
  have hsum_z :
      ((allFinVecs d).map fun z =>
        2 * ((allFinVecs m).filter (fun r => nextBitPred D flip i r (G z) == G z i)).length +
        2 * ((allFinVecs m).filter (fun r => D' (hybridVec G i.val z r))).length).sum =
      ((allFinVecs d).map fun z =>
        2 ^ m +
        2 * ((allFinVecs m).filter (fun r => D' (hybridVec G (i.val + 1) z r))).length).sum := by
    congr 1; exact List.map_congr_left fun z _ => hper_z z
  have hmul2 : ∀ (xs : List (Fin d → Bool)) (g : (Fin d → Bool) → Nat),
      (xs.map fun z => 2 * g z).sum = 2 * (xs.map g).sum := fun xs g => by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  rw [list_sum_add_nat, hmul2, hmul2, list_sum_add_nat, list_sum_const_nat,
    allFinVecs_length, hmul2] at hsum_z
  exact hsum_z

private theorem swap_double_sum {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction ys with
      | nil => rfl
      | cons y ys ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ih
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [← list_sum_add_nat]

private theorem hybridCount_neg (d m : Nat) (G : (Fin d → Bool) → (Fin m → Bool))
    (D : (Fin m → Bool) → Bool) (k : Nat) :
    hybridCount d m G (fun y => !D y) k + hybridCount d m G D k = 2 ^ d * 2 ^ m := by
  unfold hybridCount
  rw [← list_sum_add_nat]
  have hper : ∀ z : Fin d → Bool,
      ((allFinVecs m).filter (fun r => !D (hybridVec G k z r))).length +
      ((allFinVecs m).filter (fun r => D (hybridVec G k z r))).length = 2 ^ m := by
    intro z
    have h := list_filter_not_length (allFinVecs m) (fun r => D (hybridVec G k z r))
    rw [allFinVecs_length] at h
    omega
  have hmap : ((allFinVecs d).map fun z =>
      ((allFinVecs m).filter (fun r => !D (hybridVec G k z r))).length +
      ((allFinVecs m).filter (fun r => D (hybridVec G k z r))).length) =
      (allFinVecs d).map (fun _ => 2 ^ m) := by
    apply List.map_congr_left
    intro z _
    exact hper z
  rw [hmap, list_sum_const_nat, allFinVecs_length]

private theorem telescope_finRange (m : Nat) (h : Nat → Int) :
    ((List.finRange m).map fun i => h (i.val + 1) - h i.val).sum = h m - h 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
      have hmap : ((List.finRange k).map Fin.castSucc).map (fun i => h (i.val + 1) - h i.val) =
          (List.finRange k).map (fun i => h (i.val + 1) - h i.val) := by
        rw [List.map_map]
        rfl
      rw [List.map_map] at hmap
      rw [List.map_map, hmap, ih]
      simp only [Fin.val_last]
      omega

private theorem allFinVecs_ne_nil (n : Nat) : allFinVecs n ≠ [] := by
  intro hnil
  have h := congrArg List.length hnil
  rw [allFinVecs_length, List.length_nil] at h
  have := Nat.one_le_two_pow (n := n)
  omega

/-- **Yao (`1982`) Hybrid / Distinguisher-to-Next-Bit-Predictor Theorem
(`distinguisher_to_nextBit_predictor`):**
If `D` distinguishes `G(U_d)` from `U_m` with discrepancy `distinguishGap d m G D` (`m ≥ 1`),
then there exist an index `i : Fin m`, polarity `flip : Bool`, and fixed suffix
`r₀ : Fin m → Bool` such that `nextBitPred D flip i r₀` predicts bit `i` of `G z` from
bits `0 .. i - 1` with advantage at least `(distinguishGap d m G D) / (m * 2 ^ d * 2 ^ m)`. -/
theorem distinguisher_to_nextBit_predictor {d m : Nat} (hm : 1 ≤ m)
    (G : (Fin d → Bool) → (Fin m → Bool)) (D : (Fin m → Bool) → Bool) :
    ∃ (i : Fin m) (flip : Bool) (r₀ : Fin m → Bool),
      m * 2 ^ d * 2 ^ m + 2 * distinguishGap d m G D ≤
        2 * m * 2 ^ m *
          ((allFinVecs d).filter (fun z => nextBitPred D flip i r₀ (G z) == G z i)).length := by
  have hHm := hybridCount_full d m G D
  have hH0 := hybridCount_zero d m G D
  have hfin_ne : List.finRange m ≠ [] := by
    intro h; have := congrArg List.length h; rw [List.length_finRange, List.length_nil] at this; omega
  have hex_step : ∃ (flip : Bool) (i : Fin m),
      (distinguishGap d m G D : Int) ≤
        (m : Int) * ((hybridCount d m G (fun y => xor (D y) flip) (i.val + 1) : Int) -
          (hybridCount d m G (fun y => xor (D y) flip) i.val : Int)) := by
    have havg : ∀ flip : Bool, ∃ i : Fin m,
        (hybridCount d m G (fun y => xor (D y) flip) m : Int) -
          (hybridCount d m G (fun y => xor (D y) flip) 0 : Int) ≤
        (m : Int) * ((hybridCount d m G (fun y => xor (D y) flip) (i.val + 1) : Int) -
          (hybridCount d m G (fun y => xor (D y) flip) i.val : Int)) := fun flip => by
      let hF : Nat → Int := fun k => (hybridCount d m G (fun y => xor (D y) flip) k : Int)
      obtain ⟨i, _, hi⟩ := exists_mem_int_mul_ge_sum (List.finRange m) hfin_ne
        (fun i => hF (i.val + 1) - hF i.val)
      rw [telescope_finRange m hF, List.length_finRange] at hi
      exact ⟨i, hi⟩
    by_cases hug : acceptCount m D * 2 ^ d ≤ genAcceptCount d m G D * 2 ^ m
    · obtain ⟨i, hi⟩ := havg false
      have hD : (fun y => xor (D y) false) = D := funext fun y => Bool.xor_false (D y)
      refine ⟨false, i, ?_⟩
      dsimp only [distinguishGap]; simp only [hug, ↓reduceIte]
      rw [hD] at hi ⊢; rw [hHm, hH0] at hi; omega
    · obtain ⟨i, hi⟩ := havg true
      have hD : (fun y => xor (D y) true) = fun y => !D y := funext fun y => Bool.xor_true (D y)
      have hnm := hybridCount_neg d m G D m; have hn0 := hybridCount_neg d m G D 0
      refine ⟨true, i, ?_⟩
      dsimp only [distinguishGap]; simp only [hug, ↓reduceIte]
      rw [hD] at hi ⊢; rw [hHm] at hnm; rw [hH0] at hn0; omega
  obtain ⟨flip, i, hstep⟩ := hex_step
  have hy := yao_step_exact_count G D flip i
  dsimp only at hy
  let predTotal :=
    ((allFinVecs d).map fun z =>
      ((allFinVecs m).filter (fun r => nextBitPred D flip i r (G z) == G z i)).length).sum
  have hpred_swap : predTotal =
      ((allFinVecs m).map fun r =>
        ((allFinVecs d).filter (fun z => nextBitPred D flip i r (G z) == G z i)).length).sum := by
    dsimp only [predTotal]
    simp only [← list_sum_filter_bool]
    exact swap_double_sum (allFinVecs d) (allFinVecs m)
      (fun z r => if nextBitPred D flip i r (G z) == G z i then 1 else 0)
  obtain ⟨r₀, _, hr₀⟩ := exists_mem_nat_mul_ge_sum (allFinVecs m) (allFinVecs_ne_nil m)
    (fun r => ((allFinVecs d).filter (fun z => nextBitPred D flip i r (G z) == G z i)).length)
  rw [← hpred_swap, allFinVecs_length] at hr₀
  refine ⟨i, flip, r₀, ?_⟩
  have hhy_int : (2 : Int) * (predTotal : Int) =
      (2 ^ d * 2 ^ m : Int) +
        2 * ((hybridCount d m G (fun y => xor (D y) flip) (i.val + 1) : Int) -
             (hybridCount d m G (fun y => xor (D y) flip) i.val : Int)) := by
    have : (2 * predTotal + 2 * hybridCount d m G (fun y => xor (D y) flip) i.val : Int) =
        (2 ^ d * 2 ^ m + 2 * hybridCount d m G (fun y => xor (D y) flip) (i.val + 1) : Int) := by
      exact_mod_cast hy
    omega
  have h2 : (predTotal : Int) ≤ (2 ^ m : Int) *
      (((allFinVecs d).filter (fun z => nextBitPred D flip i r₀ (G z) == G z i)).length : Int) := by
    exact_mod_cast hr₀
  have h2m : (2 * m : Int) * (predTotal : Int) ≤
      (2 * m : Int) * ((2 ^ m : Int) *
        (((allFinVecs d).filter (fun z => nextBitPred D flip i r₀ (G z) == G z i)).length : Int)) :=
    Int.mul_le_mul_of_nonneg_left h2 (by omega)
  have h1m : (m : Int) * ((2 : Int) * (predTotal : Int)) =
      ((m * 2 ^ d * 2 ^ m : Nat) : Int) +
        2 * ((m : Int) * ((hybridCount d m G (fun y => xor (D y) flip) (i.val + 1) : Int) -
                          (hybridCount d m G (fun y => xor (D y) flip) i.val : Int))) := by
    rw [hhy_int]; push_cast; ring
  have hlhs : ((m * 2 ^ d * 2 ^ m + 2 * distinguishGap d m G D : Nat) : Int) ≤
      (2 * m : Int) * (predTotal : Int) := by
    have hmul : (2 * m : Int) * (predTotal : Int) = (m : Int) * ((2 : Int) * (predTotal : Int)) := by
      ring
    rw [hmul, h1m, Nat.cast_add, Nat.cast_mul]; omega
  have hrhs : (2 * m : Int) * ((2 ^ m : Int) *
      (((allFinVecs d).filter (fun z => nextBitPred D flip i r₀ (G z) == G z i)).length : Int)) =
      ((2 * m * 2 ^ m *
        ((allFinVecs d).filter (fun z => nextBitPred D flip i r₀ (G z) == G z i)).length : Nat) : Int) := by
    push_cast; ring
  exact_mod_cast (Int.le_trans hlhs (hrhs ▸ h2m))

/-! ### Subsection 2C: `B2Circuit` Multiplexer Truth-Table Synthesis, Composition & NW Reconstruction -/

/-- Well-formedness predicate for a `B2Gate` list over `n` input wires. -/
def B2GatesWF (n : Nat) (gs : List B2Gate) : Prop :=
  ∀ (i : Nat) (hi : i < gs.length), gs[i].lhs < n + i ∧ gs[i].rhs < n + i

private theorem evalB2Gates_append (gs₁ gs₂ : List B2Gate) (vals : Word) :
    evalB2Gates (gs₁ ++ gs₂) vals = evalB2Gates gs₂ (evalB2Gates gs₁ vals) := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.cons_append, evalB2Gates]
      exact ih _

private theorem lookup_evalB2Gates_lt (gs : List B2Gate) (vals : Word) {k : Nat}
    (hk : k < vals.length) :
    OracleCircuit.lookup (evalB2Gates gs vals) k = OracleCircuit.lookup vals k := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalB2Gates]
      have hk' : k < (vals ++ [g.op.eval (OracleCircuit.lookup vals g.lhs)
          (OracleCircuit.lookup vals g.rhs)]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [ih _ hk', lookup_append_left_lt hk]

private theorem b2Out_eval_evalB2Gates_stable (gs : List B2Gate) (vals : Word) {o : B2Out}
    (ho : o.valid vals.length = true) :
    o.eval (evalB2Gates gs vals) = o.eval vals := by
  cases o with
  | const b => rfl
  | wire idx neg =>
      have hlt : idx < vals.length := decide_eq_true_eq.mp ho
      simp only [B2Out.eval, lookup_evalB2Gates_lt gs vals hlt]

private theorem b2Out_valid_mono {o : B2Out} {a b : Nat} (ho : o.valid a = true) (hab : a ≤ b) :
    o.valid b = true := by
  cases o with
  | const _ => rfl
  | wire idx _ =>
      have hlt : idx < a := decide_eq_true_eq.mp ho
      exact decide_eq_true (Nat.lt_of_lt_of_le hlt hab)

private theorem b2GatesWF_append_one {n : Nat} {gs : List B2Gate} {g : B2Gate}
    (hgs : B2GatesWF n gs) (hl : g.lhs < n + gs.length) (hr : g.rhs < n + gs.length) :
    B2GatesWF n (gs ++ [g]) := by
  intro i hi
  by_cases hilt : i < gs.length
  · rw [List.getElem_append_left hilt]
    exact hgs i hilt
  · have hieq : i = gs.length := by rw [List.length_append, List.length_singleton] at hi; omega
    subst hieq
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact ⟨hl, hr⟩

/-- Single `B2Gate` computing `(if flipSel then !sel else sel) && o` from selector wire `sel`
and arbitrary `B2Out` `o`. -/
def mkAndGate (sel : Nat) (flipSel : Bool) (o : B2Out) : B2Gate :=
  let base := if flipSel then B2Op.andOp.flipLeft else B2Op.andOp
  match o with
  | .const b => ⟨base.fixRight b, sel, sel⟩
  | .wire w neg => ⟨if neg then base.flipRight else base, sel, w⟩

private theorem mkAndGate_eval (vals : Word) (sel : Nat) (flipSel : Bool) (o : B2Out) :
    let g := mkAndGate sel flipSel o
    g.op.eval (OracleCircuit.lookup vals g.lhs) (OracleCircuit.lookup vals g.rhs) =
      ((if flipSel then !(OracleCircuit.lookup vals sel) else OracleCircuit.lookup vals sel) &&
        o.eval vals) := by
  cases flipSel <;> cases o with
  | const b =>
      dsimp only [mkAndGate, B2Out.eval]
      cases OracleCircuit.lookup vals sel <;> cases b <;> rfl
  | wire w neg =>
      dsimp only [mkAndGate, B2Out.eval]
      cases neg <;> cases OracleCircuit.lookup vals sel <;> cases OracleCircuit.lookup vals w <;> rfl

/-- Emit a 3-gate `B2` multiplexer `ITE(sel, oT, oF)` onto gate list `gs`. -/
def emitMuxB2 (n sel : Nat) (oT oF : B2Out) (gs : List B2Gate) : B2Out × List B2Gate :=
  let g1 := mkAndGate sel false oT
  let g2 := mkAndGate sel true oF
  let idx1 := n + gs.length
  let idx2 := idx1 + 1
  let g3 : B2Gate := ⟨B2Op.orOp, idx1, idx2⟩
  (.wire (idx2 + 1) false, gs ++ [g1, g2, g3])

private theorem emitMuxB2_spec {n sel : Nat} (hsel : sel < n) {oT oF : B2Out}
    {gs : List B2Gate} (hgs : B2GatesWF n gs)
    (hoT : oT.valid (n + gs.length) = true) (hoF : oF.valid (n + gs.length) = true) :
    let res := emitMuxB2 n sel oT oF gs
    res.2.length = gs.length + 3 ∧
    B2GatesWF n res.2 ∧
    res.1.valid (n + res.2.length) = true ∧
    (∃ ext, res.2 = gs ++ ext) ∧
    ∀ z : Word,
      res.1.eval (evalB2Gates res.2 (padInput n z)) =
        if OracleCircuit.lookup z sel then
          oT.eval (evalB2Gates gs (padInput n z))
        else
          oF.eval (evalB2Gates gs (padInput n z)) := by
  dsimp only [emitMuxB2]
  have hmk : ∀ (fl : Bool) (o : B2Out) (k : Nat), o.valid (n + k) = true →
      (mkAndGate sel fl o).lhs < n + k ∧ (mkAndGate sel fl o).rhs < n + k := fun fl o k ho => by
    cases o with
    | const _ => dsimp only [mkAndGate]; exact ⟨by omega, by omega⟩
    | wire w _ => dsimp only [mkAndGate]; exact ⟨by omega, decide_eq_true_eq.mp ho⟩
  have hg1 := hmk false oT gs.length hoT
  have hg2 := hmk true oF (gs.length + 1) (b2Out_valid_mono hoF (by omega))
  have hwf : B2GatesWF n (gs ++ [mkAndGate sel false oT, mkAndGate sel true oF,
      ⟨B2Op.orOp, n + gs.length, n + gs.length + 1⟩]) := by
    intro i hi
    by_cases hilt : i < gs.length
    · rw [List.getElem_append_left hilt]; exact hgs i hilt
    · rw [List.getElem_append_right (Nat.le_of_not_lt hilt)]
      have hidx : i - gs.length = 0 ∨ i - gs.length = 1 ∨ i - gs.length = 2 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hi; omega
      rcases hidx with h | h | h <;>
        simp only [h, List.getElem_cons_zero, List.getElem_cons_succ] <;>
        exact ⟨by omega, by omega⟩
  refine ⟨by simp, hwf, decide_eq_true (by simp; omega), ⟨_, rfl⟩, fun z => ?_⟩
  let vals := evalB2Gates gs (padInput n z)
  have hvals_len : vals.length = n + gs.length := by
    dsimp only [vals]; rw [evalB2Gates_length, padInput_length]
  have hsel_v : OracleCircuit.lookup vals sel = OracleCircuit.lookup z sel := by
    dsimp only [vals]
    rw [lookup_evalB2Gates_lt gs (padInput n z) (by rw [padInput_length]; exact hsel),
      lookup_padInput z hsel]
  let v1 := (mkAndGate sel false oT).op.eval
    (OracleCircuit.lookup vals (mkAndGate sel false oT).lhs)
    (OracleCircuit.lookup vals (mkAndGate sel false oT).rhs)
  have hv1 : v1 = (OracleCircuit.lookup z sel && oT.eval vals) := by
    dsimp only [v1]; rw [mkAndGate_eval, hsel_v]; rfl
  let vals1 := vals ++ [v1]
  have hvals1_len : vals1.length = n + gs.length + 1 := by simp [vals1, hvals_len]
  let v2 := (mkAndGate sel true oF).op.eval
    (OracleCircuit.lookup vals1 (mkAndGate sel true oF).lhs)
    (OracleCircuit.lookup vals1 (mkAndGate sel true oF).rhs)
  have hv2_eq : v2 = (!(OracleCircuit.lookup z sel) && oF.eval vals) := by
    dsimp only [v2]; rw [mkAndGate_eval]
    have hsel1 : OracleCircuit.lookup vals1 sel = OracleCircuit.lookup z sel := by
      dsimp only [vals1]; rw [lookup_append_left_lt (by omega), hsel_v]
    have hoF1 : oF.eval vals1 = oF.eval vals := by
      simpa only [vals1, evalB2Gates] using
        b2Out_eval_evalB2Gates_stable [mkAndGate sel false oT] vals (hvals_len.symm ▸ hoF)
    rw [hsel1, hoF1]; rfl
  rw [evalB2Gates_append]; dsimp only [evalB2Gates]
  change xor (OracleCircuit.lookup
    ((vals1 ++ [v2]) ++ [B2Op.orOp.eval (OracleCircuit.lookup (vals1 ++ [v2]) (n + gs.length))
      (OracleCircuit.lookup (vals1 ++ [v2]) (n + gs.length + 1))]) (n + gs.length + 1 + 1)) false =
    if OracleCircuit.lookup z sel then oT.eval vals else oF.eval vals
  rw [lookup_append_singleton_eq (by simp [hvals1_len]),
    lookup_append_left_lt (by omega : n + gs.length < vals1.length),
    lookup_append_singleton_eq hvals_len, lookup_append_singleton_eq hvals1_len,
    hv2_eq, hv1, Bool.xor_false]
  cases OracleCircuit.lookup z sel <;> cases oT.eval vals <;> cases oF.eval vals <;> rfl

/-- Synthesize a `B2` multiplexer tree computing `f : (Fin n → Bool) → Bool` over the active
variable list `vars` (fixing all coordinates outside `vars` to `cur`), adding at most
`3 * (2 ^ vars.length - 1)` gates. -/
def emitTruthTableOnVars (n : Nat) :
    List Nat → ((Fin n → Bool) → Bool) → (Fin n → Bool) → List B2Gate → B2Out × List B2Gate
  | [], f, cur, gs => (.const (f cur), gs)
  | v :: vs, f, cur, gs =>
      let curF : Fin n → Bool := fun k => if k.val = v then false else cur k
      let curT : Fin n → Bool := fun k => if k.val = v then true else cur k
      let rF := emitTruthTableOnVars n vs f curF gs
      let rT := emitTruthTableOnVars n vs f curT rF.2
      emitMuxB2 n v rT.1 rF.1 rT.2

private theorem emitTruthTableOnVars_spec (n : Nat) (vars : List Nat)
    (hvars : ∀ v ∈ vars, v < n) (f : (Fin n → Bool) → Bool) :
    ∀ (cur : Fin n → Bool) (gs : List B2Gate), B2GatesWF n gs →
      let res := emitTruthTableOnVars n vars f cur gs
      res.2.length ≤ gs.length + 3 * (2 ^ vars.length - 1) ∧
      B2GatesWF n res.2 ∧
      res.1.valid (n + res.2.length) = true ∧
      (∃ ext, res.2 = gs ++ ext) ∧
      ∀ x : Fin n → Bool,
        res.1.eval (evalB2Gates res.2 (padInput n (finVecToWord x))) =
          f (fun k => if k.val ∈ vars then x k else cur k) := by
  induction vars with
  | nil =>
      intro cur gs hgs
      refine ⟨by simp [emitTruthTableOnVars], hgs, rfl, ⟨[], by simp [emitTruthTableOnVars]⟩,
        fun x => by simp [emitTruthTableOnVars, B2Out.eval]⟩
  | cons v vs ih =>
      intro cur gs hgs
      have hv : v < n := hvars v List.mem_cons_self
      have hvs : ∀ u ∈ vs, u < n := fun u hu => hvars u (List.mem_cons_of_mem v hu)
      let curF : Fin n → Bool := fun k => if k.val = v then false else cur k
      let curT : Fin n → Bool := fun k => if k.val = v then true else cur k
      obtain ⟨hF_len, hF_wf, hF_val, ⟨extF, hF_ext⟩, hF_eval⟩ := ih hvs curF gs hgs
      let rF := emitTruthTableOnVars n vs f curF gs
      obtain ⟨hT_len, hT_wf, hT_val, ⟨extT, hT_ext⟩, hT_eval⟩ := ih hvs curT rF.2 hF_wf
      let rT := emitTruthTableOnVars n vs f curT rF.2
      have hF_val' : rF.1.valid (n + rT.2.length) = true :=
        b2Out_valid_mono hF_val (by dsimp only [rF, rT] at hT_ext ⊢; rw [hT_ext, List.length_append]; omega)
      obtain ⟨hM_len, hM_wf, hM_val, ⟨extM, hM_ext⟩, hM_eval⟩ :=
        emitMuxB2_spec hv hT_wf hT_val hF_val'
      refine ⟨?_, hM_wf, hM_val, ⟨extF ++ extT ++ extM, by
          dsimp only [emitTruthTableOnVars]
          rw [hM_ext, hT_ext, hF_ext]
          simp [List.append_assoc]⟩, fun x => ?_⟩
      · dsimp only [emitTruthTableOnVars]
        dsimp only [rF, rT, curF, curT] at hF_len hT_len hM_len ⊢
        have hpow : 1 ≤ 2 ^ vs.length := Nat.one_le_two_pow
        have h2 : 2 ^ (v :: vs).length = 2 ^ vs.length + 2 ^ vs.length := by
          rw [List.length_cons, Nat.pow_succ, Nat.mul_two]
        omega
      · dsimp only [emitTruthTableOnVars]
        rw [hM_eval (finVecToWord x)]
        have hlook : OracleCircuit.lookup (finVecToWord x) v = x ⟨v, hv⟩ :=
          lookup_finVecToWord x ⟨v, hv⟩
        rw [hlook]
        have hpatch : ∀ b : Bool, x ⟨v, hv⟩ = b →
            (fun k : Fin n => if k.val ∈ vs then x k else if k.val = v then b else cur k) =
            (fun k : Fin n => if k.val ∈ v :: vs then x k else cur k) := fun b hxb => by
          funext k
          by_cases hkvs : k.val ∈ vs
          · simp [hkvs]
          · by_cases hkv : k.val = v
            · have hk' : k = ⟨v, hv⟩ := Fin.ext hkv
              simp [hk', hxb]
            · simp [hkvs, hkv]
        cases hxv : x ⟨v, hv⟩ with
        | true =>
            simp only [↓reduceIte]; rw [hT_eval x]; exact congrArg f (hpatch true hxv)
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hT_ext, evalB2Gates_append, b2Out_eval_evalB2Gates_stable extT _
              (by rw [evalB2Gates_length, padInput_length]; exact hF_val), hF_eval x]
            exact congrArg f (hpatch false hxv)

/-- Translate a single `B2Gate` whose left and right inputs have been mapped to arbitrary
`B2Out` references `oL` and `oR`, using a valid dummy wire `dummy` for constant operands. -/
def translateB2Gate (dummy : Nat) (oL oR : B2Out) (op : B2Op) : B2Gate :=
  match oL, oR with
  | .const bL, .const bR => ⟨B2Op.constOp (op.eval bL bR), dummy, dummy⟩
  | .const bL, .wire wR nR =>
      let op1 := op.fixLeft bL
      ⟨if nR then op1.flipRight else op1, dummy, wR⟩
  | .wire wL nL, .const bR =>
      let op1 := op.fixRight bR
      ⟨if nL then op1.flipLeft else op1, wL, dummy⟩
  | .wire wL nL, .wire wR nR =>
      let op1 := if nL then op.flipLeft else op
      let op2 := if nR then op1.flipRight else op1
      ⟨op2, wL, wR⟩

private theorem translateB2Gate_eval (dummy : Nat) (vals : Word) (oL oR : B2Out) (op : B2Op) :
    let g := translateB2Gate dummy oL oR op
    g.op.eval (OracleCircuit.lookup vals g.lhs) (OracleCircuit.lookup vals g.rhs) =
      op.eval (oL.eval vals) (oR.eval vals) := by
  cases oL with
  | const bL =>
      cases oR with
      | const bR => simp [translateB2Gate, B2Out.eval]
      | wire wR nR =>
          cases nR <;> simp [translateB2Gate, B2Out.eval]
  | wire wL nL =>
      cases oR with
      | const bR =>
          cases nL <;> simp [translateB2Gate, B2Out.eval]
      | wire wR nR =>
          cases nL <;> cases nR <;> simp [translateB2Gate, B2Out.eval]

/-- Map a wire index `w` of an `m`-input circuit `D` into a composed circuit over `ℓ` input
variables with `L₀` pre-existing gates computing the `m` input wires `inOuts`. -/
def mapWireOut (ℓ L₀ m : Nat) (inOuts : Fin m → B2Out) (w : Nat) : B2Out :=
  if hw : w < m then inOuts ⟨w, hw⟩ else .wire (ℓ + L₀ + (w - m)) false

/-- Compose an `m`-input `B2Circuit` `D` on top of `m` precomputed `B2Out` wires `inOuts`
built over `ℓ` variables (`1 ≤ ℓ`) in gate list `gs₀`, with optional output negation `negOut`,
adding **exactly `D.size`** gates. -/
def composeB2Circuit (ℓ m : Nat) (gs₀ : List B2Gate) (inOuts : Fin m → B2Out)
    (D : B2Circuit) (negOut : Bool) : B2Circuit :=
  let L₀ := gs₀.length
  let dGates := D.gates.map fun g =>
    translateB2Gate 0 (mapWireOut ℓ L₀ m inOuts g.lhs) (mapWireOut ℓ L₀ m inOuts g.rhs) g.op
  let outWire :=
    match D.out with
    | .const b => .const (xor b negOut)
    | .wire idx neg => (mapWireOut ℓ L₀ m inOuts idx).applyNeg (xor neg negOut)
  ⟨ℓ, gs₀ ++ dGates, outWire⟩

private theorem b2Out_eval_applyNeg (vals : Word) (o : B2Out) (neg : Bool) :
    (o.applyNeg neg).eval vals = xor (o.eval vals) neg := by
  cases o with
  | const b => rfl
  | wire idx sgn => simp [B2Out.applyNeg, B2Out.eval]

private theorem b2Out_valid_applyNeg (bound : Nat) (o : B2Out) (neg : Bool) :
    (o.applyNeg neg).valid bound = o.valid bound := by
  cases o <;> rfl

/-- Exact soundness and gate-count theorem for `composeB2Circuit`: composing `D` onto `m`
precomputed `B2Out` wires yields a well-formed `ℓ`-input `B2Circuit` of exact size
`gs₀.length + D.size` computing `xor (D.eval (inOuts_vals)) negOut`. -/
theorem composeB2Circuit_spec {ℓ m : Nat} (hℓ : 1 ≤ ℓ) {gs₀ : List B2Gate}
    (hgs₀ : B2GatesWF ℓ gs₀) {inOuts : Fin m → B2Out}
    (hin : ∀ j : Fin m, (inOuts j).valid (ℓ + gs₀.length) = true)
    {D : B2Circuit} (hDwf : D.WellFormed) (hDvc : D.varCount = m) (negOut : Bool) :
    let C := composeB2Circuit ℓ m gs₀ inOuts D negOut
    C.WellFormed ∧ C.varCount = ℓ ∧ C.size = gs₀.length + D.size ∧
    ∀ z : Word,
      C.eval z = xor (D.eval (finVecToWord fun j : Fin m =>
        (inOuts j).eval (evalB2Gates gs₀ (padInput ℓ z)))) negOut := by
  intro C
  have hsz : C.size = gs₀.length + D.size := by
    simp [C, composeB2Circuit, B2Circuit.size]
  have hmap_valid : ∀ w k : Nat, w < m + k →
      (mapWireOut ℓ gs₀.length m inOuts w).valid (ℓ + gs₀.length + k) = true := by
    intro w k hw
    dsimp only [mapWireOut]
    split
    · next hwm => exact b2Out_valid_mono (hin ⟨w, hwm⟩) (by omega)
    · next hge => exact decide_eq_true (by omega)
  have hwf : C.WellFormed := by
    refine B2Circuit.wellFormed_of_forall ?_ ?_
    · dsimp only [C, composeB2Circuit]
      rw [List.length_append, List.length_map]
      cases hout : D.out with
      | const b => rfl
      | wire idx neg =>
          have hidx : idx < m + D.gates.length := by
            have := hDwf.1
            rw [hout, hDvc] at this
            exact decide_eq_true_eq.mp this
          rw [b2Out_valid_applyNeg]
          simpa only [Nat.add_assoc] using hmap_valid idx D.gates.length hidx
    · intro i hi
      dsimp only [C, composeB2Circuit] at hi ⊢
      by_cases hilt : i < gs₀.length
      · rw [List.getElem_append_left hilt]
        exact hgs₀ i hilt
      · have hidx : i - gs₀.length < D.gates.length := by
          rw [List.length_append, List.length_map] at hi; omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hilt), List.getElem_map]
        have hgD := hDwf.2 ⟨i - gs₀.length, hidx⟩
        rw [hDvc] at hgD
        have hL := hmap_valid D.gates[i - gs₀.length].lhs (i - gs₀.length) hgD.1
        have hR := hmap_valid D.gates[i - gs₀.length].rhs (i - gs₀.length) hgD.2
        have hbd : ℓ + gs₀.length + (i - gs₀.length) = ℓ + i := by omega
        rw [hbd] at hL hR
        cases h1 : mapWireOut ℓ gs₀.length m inOuts D.gates[i - gs₀.length].lhs <;>
          cases h2 : mapWireOut ℓ gs₀.length m inOuts D.gates[i - gs₀.length].rhs <;>
          rw [h1] at hL <;> rw [h2] at hR <;>
          dsimp only [translateB2Gate]
        · exact ⟨by omega, by omega⟩
        · exact ⟨by omega, decide_eq_true_eq.mp hR⟩
        · exact ⟨decide_eq_true_eq.mp hL, by omega⟩
        · exact ⟨decide_eq_true_eq.mp hL, decide_eq_true_eq.mp hR⟩
  refine ⟨hwf, rfl, hsz, fun z => ?_⟩
  let baseVals := evalB2Gates gs₀ (padInput ℓ z)
  have hbase_len : baseVals.length = ℓ + gs₀.length := by
    dsimp only [baseVals]; rw [evalB2Gates_length, padInput_length]
  let inVec : Fin m → Bool := fun j => (inOuts j).eval baseVals
  have hpadD : padInput D.varCount (finVecToWord inVec) = finVecToWord inVec := by
    rw [hDvc]
    exact padInput_eq_self (finVecToWord_length inVec)
  have hwire_of_sync : ∀ (accC accD : Word),
      m ≤ accD.length →
      (∀ k : Nat, k < ℓ + gs₀.length →
        OracleCircuit.lookup accC k = OracleCircuit.lookup baseVals k) →
      (∀ j : Fin m, OracleCircuit.lookup accD j.val = (inOuts j).eval baseVals) →
      (∀ t : Nat, t < accD.length - m →
        OracleCircuit.lookup accC (ℓ + gs₀.length + t) = OracleCircuit.lookup accD (m + t)) →
      ∀ w : Nat, w < accD.length →
        (mapWireOut ℓ gs₀.length m inOuts w).eval accC = OracleCircuit.lookup accD w := by
    intro accC accD _ hbase hin_acc hsync w hw
    by_cases hwm : w < m
    · rw [show mapWireOut ℓ gs₀.length m inOuts w = inOuts ⟨w, hwm⟩ by simp [mapWireOut, hwm],
        hin_acc ⟨w, hwm⟩]
      cases ho : inOuts ⟨w, hwm⟩ with
      | const _ => rfl
      | wire idx _ =>
          have hidx : idx < ℓ + gs₀.length := by
            have := hin ⟨w, hwm⟩; rw [ho] at this; exact decide_eq_true_eq.mp this
          simp only [B2Out.eval, hbase idx hidx]
    · rw [show mapWireOut ℓ gs₀.length m inOuts w =
          .wire (ℓ + gs₀.length + (w - m)) false by simp [mapWireOut, hwm]]
      simp only [B2Out.eval, Bool.xor_false]
      have hmt : m + (w - m) = w := by omega
      rw [hsync (w - m) (by omega), hmt]
  have hsim : ∀ (gs : List B2Gate) (accC accD : Word),
      (∀ (i : Nat) (hi : i < gs.length),
        gs[i].lhs < accD.length + i ∧ gs[i].rhs < accD.length + i) →
      accC.length = ℓ + gs₀.length + (accD.length - m) →
      m ≤ accD.length →
      (∀ k : Nat, k < ℓ + gs₀.length →
        OracleCircuit.lookup accC k = OracleCircuit.lookup baseVals k) →
      (∀ j : Fin m, OracleCircuit.lookup accD j.val = (inOuts j).eval baseVals) →
      (∀ t : Nat, t < accD.length - m →
        OracleCircuit.lookup accC (ℓ + gs₀.length + t) = OracleCircuit.lookup accD (m + t)) →
      let trGs := gs.map fun g =>
        translateB2Gate 0 (mapWireOut ℓ gs₀.length m inOuts g.lhs)
          (mapWireOut ℓ gs₀.length m inOuts g.rhs) g.op
      let resC := evalB2Gates trGs accC
      let resD := evalB2Gates gs accD
      resC.length = ℓ + gs₀.length + (resD.length - m) ∧
      (∀ k : Nat, k < ℓ + gs₀.length →
        OracleCircuit.lookup resC k = OracleCircuit.lookup baseVals k) ∧
      (∀ j : Fin m, OracleCircuit.lookup resD j.val = (inOuts j).eval baseVals) ∧
      (∀ t : Nat, t < resD.length - m →
        OracleCircuit.lookup resC (ℓ + gs₀.length + t) = OracleCircuit.lookup resD (m + t)) := by
    intro gs
    induction gs with
    | nil => intro accC accD _ hlen _ hbase hin_acc hsync; exact ⟨hlen, hbase, hin_acc, hsync⟩
    | cons g gs ih =>
        intro accC accD hgwf hlen hm hbase hin_acc hsync
        have hwe := hwire_of_sync accC accD hm hbase hin_acc hsync
        have hg0 := hgwf 0 (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero, Nat.add_zero] at hg0
        let trG := translateB2Gate 0 (mapWireOut ℓ gs₀.length m inOuts g.lhs)
          (mapWireOut ℓ gs₀.length m inOuts g.rhs) g.op
        let vC := trG.op.eval (OracleCircuit.lookup accC trG.lhs) (OracleCircuit.lookup accC trG.rhs)
        let vD := g.op.eval (OracleCircuit.lookup accD g.lhs) (OracleCircuit.lookup accD g.rhs)
        have hv_eq : vC = vD := by
          dsimp only [vC, vD, trG]; rw [translateB2Gate_eval, hwe g.lhs hg0.1, hwe g.rhs hg0.2]
        simpa only [List.map_cons, evalB2Gates] using ih (accC ++ [vC]) (accD ++ [vD])
          (fun i hi => by
            have h := hgwf (i + 1) (Nat.succ_lt_succ hi)
            simp only [List.getElem_cons_succ] at h
            simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)
          (fun k hk => by rw [lookup_append_left_lt (by omega), hbase k hk])
          (fun j => by rw [lookup_append_left_lt (Nat.lt_of_lt_of_le j.isLt hm), hin_acc j])
          (fun t ht => by
            simp only [List.length_append, List.length_singleton] at ht
            by_cases htlt : t < accD.length - m
            · rw [lookup_append_left_lt (by omega), lookup_append_left_lt (by omega), hsync t htlt]
            · have hteq : t = accD.length - m := by omega
              subst hteq
              rw [lookup_append_singleton_eq hlen,
                lookup_append_singleton_eq (by omega : accD.length = m + (accD.length - m)), hv_eq])
  obtain ⟨_, hres_base, hres_in, hres_sync⟩ :=
    hsim D.gates baseVals (finVecToWord inVec)
      (fun i hi => by rw [finVecToWord_length]; have h := hDwf.2 ⟨i, hi⟩; rwa [hDvc] at h)
      (by rw [hbase_len, finVecToWord_length, Nat.sub_self, Nat.add_zero])
      (by rw [finVecToWord_length])
      (fun _ _ => rfl) (fun j => lookup_finVecToWord inVec j)
      (fun t ht => by rw [finVecToWord_length, Nat.sub_self] at ht; omega)
  dsimp only [C, composeB2Circuit, B2Circuit.eval]
  rw [evalB2Gates_append, hpadD]
  cases hout : D.out with
  | const _ => rfl
  | wire idx neg =>
      rw [b2Out_eval_applyNeg]
      have hidx : idx < (evalB2Gates D.gates (finVecToWord inVec)).length := by
        rw [evalB2Gates_length, finVecToWord_length]
        have := hDwf.1; rw [hout, hDvc] at this; exact decide_eq_true_eq.mp this
      have hm_le : m ≤ (evalB2Gates D.gates (finVecToWord inVec)).length := by
        rw [evalB2Gates_length, finVecToWord_length]; omega
      rw [hwire_of_sync _ _ hm_le hres_base hres_in hres_sync idx hidx]
      dsimp only [B2Out.eval]
      rw [Bool.xor_assoc]

/-- Merge an `ℓ`-bit input `x` onto the coordinates of `A : Finset (Fin d)`, leaving all
coordinates outside `A` fixed to `z_out`. -/
def mergeSeed {d ℓ : Nat} (A : Finset (Fin d)) (z_out : Fin d → Bool)
    (x : Fin ℓ → Bool) : Fin d → Bool :=
  fun p =>
    match indexInList (finsetElems A) p with
    | some k => if hk : k < ℓ then x ⟨k, hk⟩ else z_out p
    | none => z_out p

/-- Reading back the `A`-coordinates of `mergeSeed A z_out x` recovers `x` exactly when
`A.card = ℓ`. -/
theorem restrictBit_mergeSeed {d ℓ : Nat} {A : Finset (Fin d)} (hA : A.card = ℓ)
    (z_out : Fin d → Bool) (x : Fin ℓ → Bool) :
    restrictBit A (mergeSeed A z_out x) = x := by
  funext k
  have hk_lt : k.val < (finsetElems A).length := by rw [finsetElems_length, hA]; exact k.isLt
  dsimp only [restrictBit]
  rw [List.getElem?_eq_getElem hk_lt]
  dsimp only [mergeSeed]
  rw [indexInList_getElem (finsetElems A) (finsetElems_nodup A) k.val hk_lt]
  simp [k.isLt]

/-- Swapping `x` back with `restrictBit A z_out` restores `z_out` identically. -/
theorem mergeSeed_restrictBit_inv {d ℓ : Nat} {A : Finset (Fin d)} (hA : A.card = ℓ)
    (z_out : Fin d → Bool) (x : Fin ℓ → Bool) :
    mergeSeed A (mergeSeed A z_out x) (restrictBit (ℓ := ℓ) A z_out) = z_out := by
  funext p
  dsimp only [mergeSeed]
  cases hidx : indexInList (finsetElems A) p with
  | none => simp
  | some k =>
      obtain ⟨hk_lt, hp_eq⟩ := indexInList_eq_some_iff (finsetElems A) p k hidx
      have hk : k < ℓ := by rw [finsetElems_length, hA] at hk_lt; exact hk_lt
      simp only [hk, ↓reduceDIte, restrictBit, List.getElem?_eq_getElem hk_lt, hp_eq]

/-- Active coordinate indices in `Fin ℓ` of `S i` that overlap with `S j`. -/
def overlapVarIndices {d ℓ : Nat} (A B : Finset (Fin d)) : List Nat :=
  let elemsA := finsetElems A
  ((List.finRange ℓ).filter (fun k =>
    match elemsA[k.val]? with
    | some p => decide (p ∈ B)
    | none => false)).map Fin.val

private theorem overlapVarIndices_lt {d ℓ : Nat} (A B : Finset (Fin d)) :
    ∀ v ∈ overlapVarIndices (ℓ := ℓ) A B, v < ℓ := by
  intro v hv
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
  exact k.isLt

private theorem overlapVarIndices_length_le {d ℓ : Nat} {A B : Finset (Fin d)} (hA : A.card = ℓ) :
    (overlapVarIndices (ℓ := ℓ) A B).length ≤ (B ∩ A).card := by
  dsimp only [overlapVarIndices]
  rw [List.length_map, ← finsetElems_length (B ∩ A)]
  let elemsA := finsetElems A
  let flt := (List.finRange ℓ).filter (fun k =>
    match elemsA[k.val]? with
    | some p => decide (p ∈ B)
    | none => false)
  have hnd : flt.Nodup := (List.nodup_finRange ℓ).filter _
  let f : Fin ℓ → Fin d := fun k =>
    elemsA[k.val]'(by dsimp only [elemsA]; rw [finsetElems_length, hA]; exact k.isLt)
  apply nodup_length_le_of_inj_maps f hnd
  · intro k hk
    have hk_p := (List.mem_filter.mp hk).2
    have hk_lt : k.val < elemsA.length := by dsimp only [elemsA]; rw [finsetElems_length, hA]; exact k.isLt
    rw [List.getElem?_eq_getElem hk_lt] at hk_p
    have hfB : f k ∈ B := decide_eq_true_eq.mp hk_p
    have hfA : f k ∈ A := mem_finsetElems.mp (List.getElem_mem hk_lt)
    exact mem_finsetElems.mpr (Finset.mem_inter.mpr ⟨hfB, hfA⟩)
  · intro k₁ _ k₂ _ heq
    have hndA : elemsA.Nodup := finsetElems_nodup A
    exact Fin.ext ((List.Nodup.getElem_inj_iff hndA).mp heq)

private theorem restrictBit_mergeSeed_local {d ℓ : Nat} {A B : Finset (Fin d)} (hA : A.card = ℓ)
    (z₀ : Fin d → Bool) {x₁ x₂ : Fin ℓ → Bool}
    (hagree : ∀ k : Fin ℓ, k.val ∈ overlapVarIndices (ℓ := ℓ) A B → x₁ k = x₂ k) :
    restrictBit (ℓ := ℓ) B (mergeSeed A z₀ x₁) = restrictBit (ℓ := ℓ) B (mergeSeed A z₀ x₂) := by
  funext q
  dsimp only [restrictBit]
  let elemsB := finsetElems B
  cases hB : elemsB[q.val]? with
  | none => rfl
  | some p =>
      have hpB : p ∈ B := by
        obtain ⟨hq_lt, hp_eq⟩ : ∃ hq_lt : q.val < elemsB.length, elemsB[q.val] = p := by
          by_cases hlt : q.val < elemsB.length
          · rw [List.getElem?_eq_getElem hlt] at hB
            exact ⟨hlt, Option.some.inj hB⟩
          · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hB
            cases hB
        exact mem_finsetElems.mp (hp_eq ▸ List.getElem_mem hq_lt)
      dsimp only [mergeSeed]
      let elemsA := finsetElems A
      cases hidx : indexInList elemsA p with
      | none => rfl
      | some k =>
          obtain ⟨hk_lt, hp_eqA⟩ := indexInList_eq_some_iff elemsA p k hidx
          have hk : k < ℓ := by
            dsimp only [elemsA] at hk_lt; rw [finsetElems_length, hA] at hk_lt; exact hk_lt
          simp only [hk, ↓reduceDIte]
          apply hagree ⟨k, hk⟩
          refine List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, rfl⟩
          change (match elemsA[k]? with | some p => decide (p ∈ B) | none => false) = true
          rw [List.getElem?_eq_getElem hk_lt, hp_eqA]
          exact decide_eq_true hpB

/-- Build all `m` precomputed input wires for the NW reconstruction circuit at index `i`:
wires `j < i` synthesize `x ↦ f (restrictBit (S j) (mergeSeed (S i) z₀ x))` over the
`≤ a` overlapping variables `overlapVarIndices (S i) (S j)`; wires `j ≥ i` are constant `r₀ j`. -/
def buildNWInputs {m d ℓ : Nat} (S : Fin m → Finset (Fin d)) (f : (Fin ℓ → Bool) → Bool)
    (i : Fin m) (r₀ : Fin m → Bool) (z₀ : Fin d → Bool) :
    (k : Nat) → List B2Gate → (List B2Out × List B2Gate)
  | 0, gs => ([], gs)
  | k + 1, gs =>
      let prev := buildNWInputs S f i r₀ z₀ k gs
      if hk : k < m then
        if k < i.val then
          let vars := overlapVarIndices (ℓ := ℓ) (S i) (S ⟨k, hk⟩)
          let gFun : (Fin ℓ → Bool) → Bool := fun x => f (restrictBit (S ⟨k, hk⟩) (mergeSeed (S i) z₀ x))
          let r := emitTruthTableOnVars ℓ vars gFun (fun _ => false) prev.2
          (prev.1 ++ [r.1], r.2)
        else
          (prev.1 ++ [.const (r₀ ⟨k, hk⟩)], prev.2)
      else
        (prev.1 ++ [.const false], prev.2)

private theorem getD_append_left {α : Type} {xs ys : List α} {i : Nat} {d : α} (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_singleton_eq {α : Type} {xs : List α} {x d : α} {k : Nat}
    (hk : xs.length = k) : (xs ++ [x]).getD k d = x := by
  subst hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem buildNWInputs_spec {m d ℓ a : Nat} {S : Fin m → Finset (Fin d)}
    (hDes : IsNWDesign m d ℓ a S) (f : (Fin ℓ → Bool) → Bool)
    (i : Fin m) (r₀ : Fin m → Bool) (z₀ : Fin d → Bool) :
    ∀ k : Nat, k ≤ m →
      let res := buildNWInputs S f i r₀ z₀ k []
      res.1.length = k ∧
      res.2.length ≤ k * (3 * 2 ^ a) ∧
      B2GatesWF ℓ res.2 ∧
      (∀ o ∈ res.1, o.valid (ℓ + res.2.length) = true) ∧
      ∀ (j : Fin m), j.val < k → ∀ (x : Fin ℓ → Bool),
        (res.1.getD j.val (.const false)).eval (evalB2Gates res.2 (padInput ℓ (finVecToWord x))) =
          if j.val < i.val then nwGen S f (mergeSeed (S i) z₀ x) j else r₀ j := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨rfl, Nat.zero_le _, (fun _ hi => absurd hi (Nat.not_lt_zero _)),
        (fun _ h => by cases h), (fun _ hj => absurd hj (Nat.not_lt_zero _))⟩
  | succ k ih =>
      intro hkm
      obtain ⟨hp_len, hp_sz, hp_wf, hp_val, hp_eval⟩ := ih (Nat.le_of_succ_le hkm)
      let prev := buildNWInputs S f i r₀ z₀ k []
      have hk : k < m := Nat.lt_of_succ_le hkm
      dsimp only [buildNWInputs]
      simp only [hk, ↓reduceDIte]
      by_cases hki : k < i.val
      · simp only [hki, ↓reduceIte]
        let vars := overlapVarIndices (ℓ := ℓ) (S i) (S ⟨k, hk⟩)
        let gFun : (Fin ℓ → Bool) → Bool :=
          fun x => f (restrictBit (S ⟨k, hk⟩) (mergeSeed (S i) z₀ x))
        obtain ⟨hr_len, hr_wf, hr_val, ⟨extR, hr_ext⟩, hr_eval⟩ :=
          emitTruthTableOnVars_spec ℓ vars (overlapVarIndices_lt (S i) (S ⟨k, hk⟩)) gFun
            (fun _ => false) prev.2 hp_wf
        let r := emitTruthTableOnVars ℓ vars gFun (fun _ => false) prev.2
        have hne : (⟨k, hk⟩ : Fin m) ≠ i := fun h => by have hv : k = i.val := congrArg Fin.val h; omega
        have hvars_le : vars.length ≤ a :=
          Nat.le_trans (overlapVarIndices_length_le (hDes.1 i)) (hDes.2 ⟨k, hk⟩ i hne)
        have hpow_le : 2 ^ vars.length ≤ 2 ^ a := Nat.pow_le_pow_right Nat.zero_lt_two hvars_le
        refine ⟨by rw [List.length_append, List.length_singleton, hp_len], ?_, hr_wf, ?_, ?_⟩
        · have h3 : 3 * (2 ^ vars.length - 1) ≤ 3 * 2 ^ a := by omega
          dsimp only [r, prev, vars, gFun] at hr_len hp_sz h3 ⊢; rw [Nat.succ_mul]; omega
        · intro o ho
          rcases List.mem_append.mp ho with ho_p | ho_r
          · exact b2Out_valid_mono (hp_val o ho_p)
              (by dsimp only [prev, vars, gFun] at hr_ext ⊢; rw [hr_ext, List.length_append]; omega)
          · simp only [List.mem_singleton] at ho_r; exact ho_r ▸ hr_val
        · intro j hj x
          by_cases hjk : j.val < k
          · have hlt_p : j.val < prev.1.length := by dsimp only [prev]; omega
            have hmem_p : prev.1.getD j.val (B2Out.const false) ∈ prev.1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_p, Option.getD_some]
              exact List.getElem_mem hlt_p
            change ((prev.1 ++ [r.1]).getD j.val (B2Out.const false)).eval
              (evalB2Gates r.2 (padInput ℓ (finVecToWord x))) = _
            rw [getD_append_left hlt_p, hr_ext, evalB2Gates_append,
              b2Out_eval_evalB2Gates_stable extR _
                (by rw [evalB2Gates_length, padInput_length]; exact hp_val _ hmem_p)]
            exact hp_eval j hjk x
          · have hj_eq : j.val = k := by omega
            have hjeq : j = ⟨k, hk⟩ := Fin.ext hj_eq
            subst hjeq
            change ((prev.1 ++ [r.1]).getD k (B2Out.const false)).eval
              (evalB2Gates r.2 (padInput ℓ (finVecToWord x))) = _
            rw [getD_append_singleton_eq hp_len, hr_eval x]
            simp only [hki, ↓reduceIte]
            dsimp only [gFun, nwGen]; congr 1
            exact restrictBit_mergeSeed_local (hDes.1 i) z₀ (fun t ht => by
              have ht' : t.val ∈ vars := ht; simp [ht'])
      · simp only [hki, ↓reduceIte]
        refine ⟨by rw [List.length_append, List.length_singleton, hp_len],
          by rw [Nat.succ_mul]; omega, hp_wf, ?_, ?_⟩
        · intro o ho
          rcases List.mem_append.mp ho with ho_p | ho_r
          · exact hp_val o ho_p
          · simp only [List.mem_singleton] at ho_r; rw [ho_r]; rfl
        · intro j hj x
          by_cases hjk : j.val < k
          · have hlt_p : j.val < prev.1.length := by dsimp only [prev]; omega
            change ((prev.1 ++ [B2Out.const (r₀ ⟨k, hk⟩)]).getD j.val (B2Out.const false)).eval
              (evalB2Gates prev.2 (padInput ℓ (finVecToWord x))) = _
            rw [getD_append_left hlt_p]; exact hp_eval j hjk x
          · have hj_eq : j.val = k := by omega
            have hjeq : j = ⟨k, hk⟩ := Fin.ext hj_eq
            subst hjeq
            change ((prev.1 ++ [B2Out.const (r₀ ⟨k, hk⟩)]).getD k (B2Out.const false)).eval
              (evalB2Gates prev.2 (padInput ℓ (finVecToWord x))) = _
            rw [getD_append_singleton_eq hp_len]
            simp only [hki, ↓reduceIte]; rfl

/-- **Explicit Nisan–Wigderson Reconstruction Circuit (`nw_reconstruction_circuit`):**
Given a design `S`, function `f`, distinguisher `D`, polarity `flip`, index `i`, suffix `r₀`,
and fixed outside-`S i` seed bits `z₀`, constructs an explicit `ℓ`-input `B2Circuit` computing
`x ↦ nextBitPred (evalB2Fin D) flip i r₀ (nwGen S f (mergeSeed (S i) z₀ x))` with at most
`D.size + 3 * m * 2 ^ a` gates. -/
def nw_reconstruction_circuit {m d ℓ : Nat} (S : Fin m → Finset (Fin d))
    (f : (Fin ℓ → Bool) → Bool) (D : B2Circuit) (flip : Bool) (i : Fin m)
    (r₀ : Fin m → Bool) (z₀ : Fin d → Bool) : B2Circuit :=
  if _hℓ : 1 ≤ ℓ then
    let built := buildNWInputs S f i r₀ z₀ m []
    let inOuts : Fin m → B2Out := fun j => built.1.getD j.val (.const false)
    composeB2Circuit ℓ m built.2 inOuts D (xor flip (!(r₀ i)))
  else
    ⟨ℓ, [], .const (nextBitPred (evalB2Fin D) flip i r₀
      (nwGen S f (mergeSeed (S i) z₀ (fun _ : Fin ℓ => false))))⟩

/-- Exact soundness and size bound of `nw_reconstruction_circuit`:
it is well-formed, has `varCount = ℓ`, size `≤ D.size + 3 * m * 2 ^ a`, and agrees pointwise
with `x ↦ nextBitPred (evalB2Fin D) flip i r₀ (nwGen S f (mergeSeed (S i) z₀ x))`. -/
theorem nw_reconstruction_circuit_spec {m d ℓ a : Nat} {S : Fin m → Finset (Fin d)}
    (hDes : IsNWDesign m d ℓ a S) (f : (Fin ℓ → Bool) → Bool)
    {D : B2Circuit} (hDwf : D.WellFormed) (hDvc : D.varCount = m)
    (flip : Bool) (i : Fin m) (r₀ : Fin m → Bool) (z₀ : Fin d → Bool) :
    let C := nw_reconstruction_circuit S f D flip i r₀ z₀
    C.WellFormed ∧ C.varCount = ℓ ∧ C.size ≤ D.size + 3 * m * 2 ^ a ∧
    ∀ x : Fin ℓ → Bool,
      evalB2Fin C x = nextBitPred (evalB2Fin D) flip i r₀ (nwGen S f (mergeSeed (S i) z₀ x)) := by
  dsimp only [nw_reconstruction_circuit]
  by_cases hℓ : 1 ≤ ℓ
  · simp only [hℓ, ↓reduceDIte]
    obtain ⟨hblen, hbsz, hbwf, hbval, hbeval⟩ := buildNWInputs_spec hDes f i r₀ z₀ m (Nat.le_refl m)
    let built := buildNWInputs S f i r₀ z₀ m []
    let inOuts : Fin m → B2Out := fun j => built.1.getD j.val (.const false)
    have hblen' : built.1.length = m := hblen
    have hin_eq : ∀ j : Fin m, inOuts j = built.1[j.val]'(by omega) := fun j => by
      dsimp only [inOuts]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hin_val : ∀ j : Fin m, (inOuts j).valid (ℓ + built.2.length) = true := fun j => by
      rw [hin_eq j]
      exact hbval _ (List.getElem_mem (by omega))
    obtain ⟨hCwf, hCvc, hCsz, hCeval⟩ :=
      composeB2Circuit_spec hℓ hbwf hin_val hDwf hDvc (xor flip (!(r₀ i)))
    refine ⟨hCwf, hCvc, ?_, fun x => ?_⟩
    · have hm_mul : m * (3 * 2 ^ a) = 3 * m * 2 ^ a := by ring
      dsimp only [built, inOuts] at hCsz hbsz ⊢
      omega
    · dsimp only [evalB2Fin]
      rw [hCeval (finVecToWord x)]
      have hvec : (fun j : Fin m =>
          (inOuts j).eval (evalB2Gates built.2 (padInput ℓ (finVecToWord x)))) =
          (fun j : Fin m => if j.val < i.val then nwGen S f (mergeSeed (S i) z₀ x) j else r₀ j) := by
        funext j
        exact hbeval j j.isLt x
      rw [hvec]
      dsimp only [nextBitPred, evalB2Fin]
      have hbool : ∀ a b c : Bool, xor a (xor b (!c)) = if xor a b then c else !c := by decide
      exact hbool _ _ _
  · simp only [hℓ, ↓reduceDIte]
    have hℓ0 : ℓ = 0 := by omega
    subst hℓ0
    refine ⟨B2Circuit.wellFormed_of_forall rfl (fun _ hi => absurd hi (Nat.not_lt_zero _)),
      True.intro, Nat.zero_le _, fun x => ?_⟩
    have hx_eq : x = (fun _ : Fin 0 => false) := funext fun k => absurd k.isLt (Nat.not_lt_zero _)
    rw [hx_eq]
    rfl

private theorem swapSlice_count_eq {d ℓ : Nat} {A : Finset (Fin d)} (hA : A.card = ℓ)
    (Q : (Fin d → Bool) → Bool) :
    ((allFinVecs d).map fun z_out =>
      ((allFinVecs ℓ).filter (fun x => Q (mergeSeed A z_out x))).length).sum =
    2 ^ ℓ * ((allFinVecs d).filter Q).length := by
  let pairs : List ((Fin d → Bool) × (Fin ℓ → Bool)) :=
    (allFinVecs d).flatMap fun z => (allFinVecs ℓ).map fun x => (z, x)
  have hpairs_nodup : pairs.Nodup := by
    dsimp only [pairs]
    refine List.nodup_flatMap.mpr ⟨fun z _ =>
      (allFinVecs_nodup ℓ).map (fun x₁ x₂ h => (Prod.mk.inj h).2), ?_⟩
    refine (allFinVecs_nodup d).pairwise_of_forall_ne ?_
    intro z₁ _ z₂ _ hne p hp₁ hp₂
    obtain ⟨x₁, _, rfl⟩ := List.mem_map.mp hp₁
    obtain ⟨x₂, _, h2⟩ := List.mem_map.mp hp₂
    exact hne (Prod.mk.inj h2).1.symm
  have hpairs_mem : ∀ p : (Fin d → Bool) × (Fin ℓ → Bool), p ∈ pairs := by
    rintro ⟨z, x⟩
    exact List.mem_flatMap.mpr ⟨z, mem_allFinVecs d z, List.mem_map.mpr ⟨x, mem_allFinVecs ℓ x, rfl⟩⟩
  let σ : (Fin d → Bool) × (Fin ℓ → Bool) → (Fin d → Bool) × (Fin ℓ → Bool) :=
    fun p => (mergeSeed A p.1 p.2, restrictBit A p.1)
  have hσ_inv : ∀ p, σ (σ p) = p := by
    rintro ⟨z, x⟩
    dsimp only [σ]
    exact Prod.ext (mergeSeed_restrictBit_inv hA z x) (restrictBit_mergeSeed hA z x)
  have hflat_filter : ∀ (xs : List (Fin d → Bool)) (P : (Fin d → Bool) × (Fin ℓ → Bool) → Bool),
      ((xs.flatMap fun z => (allFinVecs ℓ).map fun x => (z, x)).filter P).length =
      (xs.map fun z => ((allFinVecs ℓ).filter (fun x => P (z, x))).length).sum := by
    intro xs P
    induction xs with
    | nil => simp
    | cons z zs ih =>
        simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
          List.sum_cons, ih]
        congr 1
        rw [List.filter_map, List.length_map]
        rfl
  have hinv := filter_length_involution hpairs_nodup hpairs_mem σ hσ_inv (fun p => Q p.1)
  have hlhs : (pairs.filter (fun p => Q (σ p).1)).length =
      ((allFinVecs d).map fun z_out =>
        ((allFinVecs ℓ).filter (fun x => Q (mergeSeed A z_out x))).length).sum := by
    exact hflat_filter (allFinVecs d) (fun p => Q (mergeSeed A p.1 p.2))
  have hrhs : (pairs.filter (fun p => Q p.1)).length =
      2 ^ ℓ * ((allFinVecs d).filter Q).length := by
    rw [hflat_filter (allFinVecs d) (fun p => Q p.1)]
    have hstep : ∀ z : Fin d → Bool,
        ((allFinVecs ℓ).filter (fun _ => Q z)).length = if Q z then 2 ^ ℓ else 0 := fun z => by
      cases Q z <;> simp [allFinVecs_length]
    simp only [hstep]
    rw [list_sum_ite_const, Nat.mul_comm]
  rw [← hlhs, hinv, hrhs]

/-- **Core Nisan–Wigderson Circuit Reconstruction Theorem
(`nw_distinguisher_yields_small_circuit`):**
If `S` is an `(ℓ, a)`-design (`1 ≤ m`) and a well-formed `m`-input `B2Circuit` `D` distinguishes
`nwGen S f (U_d)` from `U_m` with advantage at least `1 / invEps`, then there exists a well-formed
`ℓ`-input `B2Circuit` `C` of size at most `D.size + 3 * m * 2 ^ a` that computes `f` on at least
`1/2 + 1 / (invEps * m)` of `{0,1}^ℓ`. -/
theorem nw_distinguisher_yields_small_circuit {m d ℓ a invEps : Nat}
    (hm : 1 ≤ m) {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    (f : (Fin ℓ → Bool) → Bool) {D : B2Circuit} (hDwf : D.WellFormed) (hDvc : D.varCount = m)
    (hDist : DistinguishesWithInvAdv d m (nwGen S f) (evalB2Fin D) invEps) :
    ∃ C : B2Circuit,
      C.WellFormed ∧ C.varCount = ℓ ∧ C.size ≤ D.size + 3 * m * 2 ^ a ∧
      (invEps * m) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤ 2 * (invEps * m) * agreeCount ℓ (evalB2Fin C) f := by
  obtain ⟨i, flip, r₀, hpred⟩ := distinguisher_to_nextBit_predictor hm (nwGen S f) (evalB2Fin D)
  let Q : (Fin d → Bool) → Bool :=
    fun z => nextBitPred (evalB2Fin D) flip i r₀ (nwGen S f z) == nwGen S f z i
  obtain ⟨z₀, _, hz₀⟩ := exists_mem_nat_mul_ge_sum (allFinVecs d) (allFinVecs_ne_nil d)
    (fun z_out => ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z_out x))).length)
  rw [swapSlice_count_eq (hDes.1 i) Q, allFinVecs_length] at hz₀
  obtain ⟨hCwf, hCvc, hCsz, hCeval⟩ :=
    nw_reconstruction_circuit_spec hDes f hDwf hDvc flip i r₀ z₀
  let C := nw_reconstruction_circuit S f D flip i r₀ z₀
  refine ⟨C, hCwf, hCvc, hCsz, ?_⟩
  have hagree_eq : agreeCount ℓ (evalB2Fin C) f =
      ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z₀ x))).length := by
    dsimp only [agreeCount, Q]; congr 1; apply List.filter_congr; intro x _
    rw [hCeval x]; dsimp only [nwGen]; rw [restrictBit_mergeSeed (hDes.1 i) z₀ x]
  rw [hagree_eq]
  dsimp only [DistinguishesWithInvAdv] at hDist
  have hpow_pos : 0 < 2 ^ d * 2 ^ m := Nat.mul_pos (Nat.two_pow_pos d) (Nat.two_pow_pos m)
  have hstep1 : invEps * m * 2 ^ d * 2 ^ m + 2 * (2 ^ d * 2 ^ m) ≤
      2 * invEps * m * 2 ^ m * ((allFinVecs d).filter Q).length := by
    have h1 := Nat.mul_le_mul_left invEps hpred
    have h2 := Nat.mul_le_mul_left 2 hDist
    have ha : invEps * (m * 2 ^ d * 2 ^ m + 2 * distinguishGap d m (nwGen S f) (evalB2Fin D)) =
        invEps * m * 2 ^ d * 2 ^ m + 2 * (invEps * distinguishGap d m (nwGen S f) (evalB2Fin D)) := by
      ring
    have hb : invEps * (2 * m * 2 ^ m * ((allFinVecs d).filter Q).length) =
        2 * invEps * m * 2 ^ m * ((allFinVecs d).filter Q).length := by ring
    rw [ha, hb] at h1; omega
  have hstep2 : (2 ^ d * 2 ^ m) * ((invEps * m) * 2 ^ ℓ + 2 * 2 ^ ℓ) ≤
      (2 ^ d * 2 ^ m) *
        (2 * (invEps * m) * ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z₀ x))).length) := by
    have h1 := Nat.mul_le_mul_right (2 ^ ℓ) hstep1
    have h2 := Nat.mul_le_mul_left (2 * invEps * m * 2 ^ m) hz₀
    have hl : (invEps * m * 2 ^ d * 2 ^ m + 2 * (2 ^ d * 2 ^ m)) * 2 ^ ℓ =
        (2 ^ d * 2 ^ m) * ((invEps * m) * 2 ^ ℓ + 2 * 2 ^ ℓ) := by ring
    have hm1 : 2 * invEps * m * 2 ^ m * ((allFinVecs d).filter Q).length * 2 ^ ℓ =
        2 * invEps * m * 2 ^ m * (2 ^ ℓ * ((allFinVecs d).filter Q).length) := by ring
    have hr : 2 * invEps * m * 2 ^ m *
        (2 ^ d * ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z₀ x))).length) =
        (2 ^ d * 2 ^ m) * (2 * (invEps * m) *
          ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z₀ x))).length) := by ring
    rw [hl, hm1] at h1; rw [hr] at h2; exact Nat.le_trans h1 h2
  exact Nat.le_of_mul_le_mul_left hstep2 hpow_pos

/-- **Nisan–Wigderson (`1994`) Average-Case Hardness to PRG Theorem
(`nw_average_case_hardness_implies_prg`):**
If `S` is an `(ℓ, a)`-design (`1 ≤ m`) and `f : (Fin ℓ → Bool) → Bool` cannot be
`(1/2 + 1 / (invEps * m))`-approximated by any `B2Circuit` of size `≤ s + 3 * m * 2 ^ a`,
then `nwGen S f` fools every `m`-input `B2Circuit` of size `≤ s` with advantage `< 1 / invEps`. -/
theorem nw_average_case_hardness_implies_prg {m d ℓ a s invEps : Nat}
    (hm : 1 ≤ m) {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    {f : (Fin ℓ → Bool) → Bool}
    (hHard : IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (invEps * m) f) :
    FoolsB2Circuits d m (nwGen S f) s invEps := by
  intro D hDwf hDvc hDsz hDist
  obtain ⟨C, hCwf, hCvc, hCsz, hCagree⟩ :=
    nw_distinguisher_yields_small_circuit hm hDes f hDwf hDvc hDist
  exact hHard C hCwf hCvc (Nat.le_trans hCsz (Nat.add_le_add_right hDsz _)) hCagree

/-- End-to-end algebraic Nisan–Wigderson PRG instantiation over prime field `ZMod q`:
combining `polyNWDesign_isNWDesign` with `nw_average_case_hardness_implies_prg` stretches
`d = q ^ 2` bits to `m = q ^ (a + 1)` bits fooling all size-`s` `B2Circuit`s. -/
theorem polyNW_hardness_implies_prg {q ℓ a s invEps : Nat}
    (hprime : Nat.Prime q) (hq : ℓ ≤ q) {f : (Fin ℓ → Bool) → Bool}
    (hHard : IsAvgCaseHardB2 ℓ (s + 3 * q ^ (a + 1) * 2 ^ a) (invEps * q ^ (a + 1)) f) :
    FoolsB2Circuits (q ^ 2) (q ^ (a + 1)) (nwGen (polyNWDesign q ℓ a hq hprime.pos) f) s invEps :=
  nw_average_case_hardness_implies_prg
    (Nat.one_le_pow (a + 1) q hprime.pos)
    (polyNWDesign_isNWDesign hprime hq)
    hHard

end NWGeneratorAndReconstruction

/-! ## Section 3: Full Promise-`BPP` Derandomization and Korten `AVOID` Bridge -/

section DerandomizationAndAvoid

/-- Concatenate two bit vectors `x : Fin n → Bool` and `r : Fin m → Bool` into `Fin (n + m) → Bool`. -/
def appendFinVec {n m : Nat} (x : Fin n → Bool) (r : Fin m → Bool) : Fin (n + m) → Bool :=
  fun i => if hi : i.val < n then x ⟨i.val, hi⟩ else r ⟨i.val - n, by omega⟩

/-- Fix the first `n` inputs of an `(n + m)`-input `B2Circuit` `C` to `x : Fin n → Bool`,
producing an `m`-input `B2Circuit` of the exact same gate count (`≤ C.size`). -/
def fixPrefixB2Circuit (n m : Nat) (C : B2Circuit) (x : Fin n → Bool) : B2Circuit :=
  if _hm : 1 ≤ m then
    let inOuts : Fin (n + m) → B2Out := fun j =>
      if hj : j.val < n then .const (x ⟨j.val, hj⟩) else .wire (j.val - n) false
    composeB2Circuit m (n + m) [] inOuts C false
  else
    ⟨m, [], .const (evalB2Fin C (appendFinVec x (fun _ : Fin m => false)))⟩

/-- Soundness and gate-count preservation for `fixPrefixB2Circuit`: fixing the prefix `x`
preserves `WellFormed`, sets `varCount = m`, preserves `size ≤ C.size`, and evaluates to
`evalB2Fin C (appendFinVec x r)`. -/
theorem fixPrefixB2Circuit_spec {n m : Nat} {C : B2Circuit} (hCwf : C.WellFormed)
    (hCvc : C.varCount = n + m) (x : Fin n → Bool) :
    let Cx := fixPrefixB2Circuit n m C x
    Cx.WellFormed ∧ Cx.varCount = m ∧ Cx.size ≤ C.size ∧
    ∀ r : Fin m → Bool, evalB2Fin Cx r = evalB2Fin C (appendFinVec x r) := by
  dsimp only [fixPrefixB2Circuit]
  by_cases hm : 1 ≤ m
  · simp only [hm, ↓reduceDIte]
    let inOuts : Fin (n + m) → B2Out := fun j =>
      if hj : j.val < n then .const (x ⟨j.val, hj⟩) else .wire (j.val - n) false
    have hwf0 : B2GatesWF m [] := fun _ hi => absurd hi (Nat.not_lt_zero _)
    have hin : ∀ j : Fin (n + m), (inOuts j).valid (m + ([] : List B2Gate).length) = true := by
      intro j; dsimp only [inOuts]
      split
      · rfl
      · next hge => exact decide_eq_true (by simp; omega)
    obtain ⟨hwf, hvc, hsz, hev⟩ := composeB2Circuit_spec hm hwf0 hin hCwf hCvc false
    refine ⟨hwf, hvc, by simpa using Nat.le_of_eq hsz, fun r => ?_⟩
    dsimp only [evalB2Fin]
    rw [hev (finVecToWord r), Bool.xor_false]
    congr 1; congr 1; funext j
    dsimp only [inOuts, appendFinVec, evalB2Gates]
    split
    · rfl
    · next hge =>
        have hjm : j.val - n < m := by omega
        simp only [B2Out.eval, Bool.xor_false, lookup_padInput _ hjm]
        exact lookup_finVecToWord r ⟨j.val - n, hjm⟩
  · simp only [hm, ↓reduceDIte]
    have hm0 : m = 0 := by omega
    subst hm0
    refine ⟨B2Circuit.wellFormed_of_forall rfl (fun _ hi => absurd hi (Nat.not_lt_zero _)),
      True.intro, Nat.zero_le _, fun r => ?_⟩
    have hr : r = (fun _ : Fin 0 => false) := funext fun k => absurd k.isLt (Nat.not_lt_zero _)
    rw [hr]; rfl

/-- `C` is a randomized promise-`BPP` `B2Circuit` deciding `L` on promise `prom` using `m`
random bits if every YES instance accepts with probability `≥ 2/3` and every NO instance
accepts with probability `≤ 1/3`. -/
def IsPromiseBPPCircuit (n m : Nat) (C : B2Circuit) (prom : (Fin n → Bool) → Prop)
    (L : (Fin n → Bool) → Bool) : Prop :=
  C.WellFormed ∧ C.varCount = n + m ∧
  ∀ x : Fin n → Bool, prom x →
    (L x = true → 2 * 2 ^ m ≤ 3 * acceptCount m (fun r => evalB2Fin C (appendFinVec x r))) ∧
    (L x = false → 3 * acceptCount m (fun r => evalB2Fin C (appendFinVec x r)) ≤ 2 ^ m)

/-- Deterministic majority-vote derandomizer simulating a randomized circuit `C` by averaging
over all `2 ^ d` seeds of a PRG `G : (Fin d → Bool) → (Fin m → Bool)`. -/
def derandBPP (n d m : Nat) (G : (Fin d → Bool) → (Fin m → Bool)) (C : B2Circuit)
    (x : Fin n → Bool) : Bool :=
  decide (2 ^ d ≤ 2 * genAcceptCount d m G (fun r => evalB2Fin C (appendFinVec x r)))

/-- **PRG Derandomization of Promise-`BPP` Circuits (`prg_derandomizes_circuit_bpp`):**
Any PRG `G` fooling size-`s` `B2Circuit`s to within error `< 1/6` (`FoolsB2Circuits d m G s 6`)
deterministically simulates every size-`s` promise-`BPP` circuit `C` via `derandBPP`. -/
theorem prg_derandomizes_circuit_bpp {n d m s : Nat}
    {G : (Fin d → Bool) → (Fin m → Bool)} (hPRG : FoolsB2Circuits d m G s 6)
    {C : B2Circuit} (hCsz : C.size ≤ s) {prom : (Fin n → Bool) → Prop}
    {L : (Fin n → Bool) → Bool} (hBPP : IsPromiseBPPCircuit n m C prom L) :
    ∀ x : Fin n → Bool, prom x → derandBPP n d m G C x = L x := by
  intro x hx
  obtain ⟨hCwf, hCvc, hgap⟩ := hBPP
  obtain ⟨hCx_wf, hCx_vc, hCx_sz, hCx_ev⟩ := fixPrefixB2Circuit_spec hCwf hCvc x
  have hnot_dist : ¬ DistinguishesWithInvAdv d m G (evalB2Fin (fixPrefixB2Circuit n m C x)) 6 :=
    hPRG _ hCx_wf hCx_vc (Nat.le_trans hCx_sz hCsz)
  have hlt_gap : 6 * distinguishGap d m G (fun r => evalB2Fin C (appendFinVec x r)) <
      2 ^ d * 2 ^ m := by
    have hfun : evalB2Fin (fixPrefixB2Circuit n m C x) =
        fun r => evalB2Fin C (appendFinVec x r) := funext hCx_ev
    rw [hfun] at hnot_dist
    dsimp only [DistinguishesWithInvAdv] at hnot_dist; omega
  let u := acceptCount m (fun r => evalB2Fin C (appendFinVec x r))
  let g := genAcceptCount d m G (fun r => evalB2Fin C (appendFinVec x r))
  have hdiff : (u * 2 ^ d ≤ g * 2 ^ m → 6 * (g * 2 ^ m - u * 2 ^ d) < 2 ^ d * 2 ^ m) ∧
      (¬ u * 2 ^ d ≤ g * 2 ^ m → 6 * (u * 2 ^ d - g * 2 ^ m) < 2 ^ d * 2 ^ m) := by
    dsimp only [distinguishGap] at hlt_gap
    constructor <;> intro h <;> simpa [u, g, h] using hlt_gap
  dsimp only [derandBPP]
  cases hLx : L x with
  | true =>
      have hu : 2 * 2 ^ m ≤ 3 * u := (hgap x hx).1 hLx
      have h1 : 2 * (2 ^ d * 2 ^ m) ≤ 3 * (u * 2 ^ d) := by
        have := Nat.mul_le_mul_right (2 ^ d) hu
        have ha : 2 * 2 ^ m * 2 ^ d = 2 * (2 ^ d * 2 ^ m) := by ring
        have hb : 3 * u * 2 ^ d = 3 * (u * 2 ^ d) := by ring
        omega
      have hg : 2 ^ d * 2 ^ m < 2 * g * 2 ^ m := by
        have h2g : 2 * g * 2 ^ m = 2 * (g * 2 ^ m) := by ring
        by_cases hle : u * 2 ^ d ≤ g * 2 ^ m
        · omega
        · have h2 := hdiff.2 hle; omega
      exact decide_eq_true (Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right hg))
  | false =>
      have hu : 3 * u ≤ 2 ^ m := (hgap x hx).2 hLx
      have h1 : 3 * (u * 2 ^ d) ≤ 2 ^ d * 2 ^ m := by
        have := Nat.mul_le_mul_right (2 ^ d) hu
        have ha : 3 * u * 2 ^ d = 3 * (u * 2 ^ d) := by ring
        have hb : 2 ^ m * 2 ^ d = 2 ^ d * 2 ^ m := by ring
        omega
      have hg : 2 * g * 2 ^ m < 2 ^ d * 2 ^ m := by
        have h2g : 2 * g * 2 ^ m = 2 * (g * 2 ^ m) := by ring
        by_cases hle : u * 2 ^ d ≤ g * 2 ^ m
        · have h2 := hdiff.1 hle; omega
        · omega
      exact decide_eq_false (by have := Nat.lt_of_mul_lt_mul_right hg; omega)

/-- **End-to-End Nisan–Wigderson Hardness-to-Derandomization Theorem
(`nw_hardness_derandomizes_circuit_bpp`):**
Combining an `(ℓ, a)`-design `S` and an average-case hard function `f` yields a deterministic
simulation of every size-`s` promise-`BPP` circuit on `m` random bits. -/
theorem nw_hardness_derandomizes_circuit_bpp {n m d ℓ a s : Nat} (hm : 1 ≤ m)
    {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    {f : (Fin ℓ → Bool) → Bool}
    (hHard : IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (6 * m) f)
    {C : B2Circuit} (hCsz : C.size ≤ s) {prom : (Fin n → Bool) → Prop}
    {L : (Fin n → Bool) → Bool} (hBPP : IsPromiseBPPCircuit n m C prom L) :
    ∀ x : Fin n → Bool, prom x → derandBPP n d m (nwGen S f) C x = L x :=
  prg_derandomizes_circuit_bpp (nw_average_case_hardness_implies_prg hm hDes hHard) hCsz hBPP

/-- Choice-free equality between `acceptCount k (P ∘ finVecToWord)` and the count of words
accepted by `P` in `ConstructiveKarpLipton.wordsOfLen k`. -/
theorem acceptCount_eq_wordsOfLen_filter (k : Nat) (P : Word → Bool) :
    acceptCount k (fun v => P (finVecToWord v)) =
      ((ConstructiveKarpLipton.wordsOfLen k).filter P).length := by
  dsimp only [acceptCount]
  apply Nat.le_antisymm
  · apply nodup_length_le_of_inj_maps finVecToWord ((allFinVecs_nodup k).filter _)
    · intro v hv
      exact List.mem_filter.mpr
        ⟨(ConstructiveKarpLipton.mem_wordsOfLen_iff k _).mpr (finVecToWord_length v),
          (List.mem_filter.mp hv).2⟩
    · intro v₁ _ v₂ _ heq
      have := congrArg (wordToFinVec k) heq
      simpa only [wordToFinVec_finVecToWord] using this
  · apply nodup_length_le_of_inj_maps (wordToFinVec k)
      ((ConstructiveKarpLipton.wordsOfLen_nodup k).filter _)
    · intro w hw
      obtain ⟨hw_mem, hPw⟩ := List.mem_filter.mp hw
      have hwl : w.length = k := (ConstructiveKarpLipton.mem_wordsOfLen_iff k w).mp hw_mem
      exact List.mem_filter.mpr ⟨mem_allFinVecs k _, by rw [finVecToWord_wordToFinVec hwl]; exact hPw⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 : w₁.length = k :=
        (ConstructiveKarpLipton.mem_wordsOfLen_iff k w₁).mp (List.mem_filter.mp hw₁).1
      have h2 : w₂.length = k :=
        (ConstructiveKarpLipton.mem_wordsOfLen_iff k w₂).mp (List.mem_filter.mp hw₂).1
      have := congrArg finVecToWord heq
      rwa [finVecToWord_wordToFinVec h1, finVecToWord_wordToFinVec h2] at this

/-- Any generator `G` fooling a test `P` of density `≥ 1 / invDenom` to within error
`< 1 / invDenom` hits at least one accepted output `G z`. -/
theorem exists_hit_of_dense_and_fool {d m invDenom : Nat}
    {G : (Fin d → Bool) → (Fin m → Bool)} {P : (Fin m → Bool) → Bool}
    (hDense : 2 ^ m ≤ invDenom * acceptCount m P)
    (hFool : ¬ DistinguishesWithInvAdv d m G P invDenom) :
    ∃ z : Fin d → Bool, P (G z) = true := by
  have hlt : invDenom * distinguishGap d m G P < 2 ^ d * 2 ^ m := by
    dsimp only [DistinguishesWithInvAdv] at hFool; omega
  have hg_pos : 0 < genAcceptCount d m G P := Nat.pos_of_ne_zero fun hg0 => by
    have hu_pos : 0 < acceptCount m P := Nat.pos_of_ne_zero fun ha0 => by
      rw [ha0, Nat.mul_zero] at hDense; have := Nat.two_pow_pos m; omega
    dsimp only [distinguishGap] at hlt
    rw [hg0, Nat.zero_mul] at hlt
    have hnot : ¬ acceptCount m P * 2 ^ d ≤ 0 := by
      have := Nat.mul_pos hu_pos (Nat.two_pow_pos d); omega
    simp only [hnot, ↓reduceIte, Nat.sub_zero] at hlt
    have hmul := Nat.mul_le_mul_right (2 ^ d) hDense
    have ha : 2 ^ m * 2 ^ d = 2 ^ d * 2 ^ m := by ring
    have hb : invDenom * acceptCount m P * 2 ^ d = invDenom * (acceptCount m P * 2 ^ d) := by ring
    omega
  cases hcons : (allFinVecs d).filter (fun z => P (G z)) with
  | nil =>
      have hlen : ((allFinVecs d).filter (fun z => P (G z))).length = 0 := by rw [hcons]; rfl
      dsimp only [genAcceptCount] at hg_pos; omega
  | cons z _ =>
      have hmem : z ∈ (allFinVecs d).filter (fun z => P (G z)) := by
        rw [hcons]; exact List.mem_cons_self
      exact ⟨z, (List.mem_filter.mp hmem).2⟩

/-- Lift any generator `G : (Fin d → Bool) → (Fin (2 ^ n) → Bool)` fooling a size-`s`
`B2Circuit` range-avoidance test `D_avoid` (error `< 1/2`) into a
`NearMaxCircuitAndLinearBounds.PolyExpPRG n G_size`. -/
def nw_prg_to_polyExpPRG {n G_size d s : Nat}
    (G : (Fin d → Bool) → (Fin (2 ^ n) → Bool))
    (hPRG : FoolsB2Circuits d (2 ^ n) G s 2)
    (D_avoid : B2Circuit) (hDwf : D_avoid.WellFormed) (hDvc : D_avoid.varCount = 2 ^ n)
    (hDsz : D_avoid.size ≤ s)
    (hDsound : ∀ y : Word, y.length = 2 ^ n → D_avoid.eval y = true →
      ∀ seed : Word, seed.length = 2 ^ n - 1 → b2TruthTableGen n G_size seed ≠ y)
    (hDdense : 2 ^ (2 ^ n - 1) ≤
      ((ConstructiveKarpLipton.wordsOfLen (2 ^ n)).filter D_avoid.eval).length) :
    PolyExpPRG n G_size where
  seedLen := d
  prg := fun r => finVecToWord (G (wordToFinVec d r))
  prg_len := fun r _ => finVecToWord_length _
  fools_avoid := fun _ => by
    have h2N : 2 ^ (2 ^ n) = 2 * 2 ^ (2 ^ n - 1) := by
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      conv_lhs => rw [show 2 ^ n = (2 ^ n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hDense : 2 ^ (2 ^ n) ≤ 2 * acceptCount (2 ^ n) (evalB2Fin D_avoid) := by
      have hEq : acceptCount (2 ^ n) (evalB2Fin D_avoid) =
          ((ConstructiveKarpLipton.wordsOfLen (2 ^ n)).filter D_avoid.eval).length :=
        acceptCount_eq_wordsOfLen_filter (2 ^ n) D_avoid.eval
      rw [h2N, hEq]
      exact Nat.mul_le_mul_left 2 hDdense
    obtain ⟨z, hz⟩ := exists_hit_of_dense_and_fool hDense (hPRG D_avoid hDwf hDvc hDsz)
    refine ⟨finVecToWord z, finVecToWord_length z, ?_⟩
    rw [wordToFinVec_finVecToWord]
    exact hDsound (finVecToWord (G z)) (finVecToWord_length _) hz

/-- **Nisan–Wigderson PRG Solves Korten's `b2TruthTableGen` Range Avoidance (`nw_prg_solves_b2_avoid`):**
Given an `(ℓ, a)`-design `S` (`m = 2 ^ n`) and an average-case hard function `f`, if `D_avoid`
is a size-`s` `B2Circuit` accepting a `≥ 1/2`-dense subset of strings avoiding `b2TruthTableGen n G`,
then `nwGen S f` constructs a `PolyExpPRG n G` and yields an explicit `d`-bit seed whose output
escapes `HasB2Size _ n G`. -/
theorem nw_prg_solves_b2_avoid {n G_size d ℓ a s : Nat} (hn : 2 ≤ n)
    (hG : G_size ≤ 2 ^ n / (8 * n))
    {S : Fin (2 ^ n) → Finset (Fin d)} (hDes : IsNWDesign (2 ^ n) d ℓ a S)
    {f : (Fin ℓ → Bool) → Bool}
    (hHard : IsAvgCaseHardB2 ℓ (s + 3 * 2 ^ n * 2 ^ a) (2 * 2 ^ n) f)
    (D_avoid : B2Circuit) (hDwf : D_avoid.WellFormed) (hDvc : D_avoid.varCount = 2 ^ n)
    (hDsz : D_avoid.size ≤ s)
    (hDsound : ∀ y : Word, y.length = 2 ^ n → D_avoid.eval y = true →
      ∀ seed : Word, seed.length = 2 ^ n - 1 → b2TruthTableGen n G_size seed ≠ y)
    (hDdense : 2 ^ (2 ^ n - 1) ≤
      ((ConstructiveKarpLipton.wordsOfLen (2 ^ n)).filter D_avoid.eval).length) :
    ∃ r : Word, r.length = d ∧
      ¬ HasB2Size (ConstructiveKarpLipton.evalTable n (finVecToWord (nwGen S f (wordToFinVec d r))))
        n G_size := by
  have hPRG := nw_average_case_hardness_implies_prg (Nat.one_le_two_pow (n := n)) hDes hHard
  exact prg_derandomizes_avoid_to_expPrMA hn hG
    (nw_prg_to_polyExpPRG (nwGen S f) hPRG D_avoid hDwf hDvc hDsz hDsound hDdense)

end DerandomizationAndAvoid

/-! ## Section 4: Converse Direction — CAPP / Hitting-Set Derandomization to Hard Truth Tables -/

section ConverseDerandomizationToLowerBounds

/-! ### Subsection 4A: Method of Conditional Expectations (`B2Circuit` & `OracleCircuit`) -/

/-- Exact splitting of `acceptCount (n + 1)` into its `false`- and `true`-first-bit branches. -/
theorem acceptCount_split_first (n : Nat) (P : (Fin (n + 1) → Bool) → Bool) :
    acceptCount (n + 1) P =
      acceptCount n (fun v => P (consFinVec false v)) +
      acceptCount n (fun v => P (consFinVec true v)) := by
  dsimp only [acceptCount, allFinVecs]
  rw [List.filter_append, List.length_append, List.filter_map, List.length_map,
    List.filter_map, List.length_map]
  rfl

private theorem finVecToWord_consFinVec {k : Nat} (b : Bool) (v : Fin k → Bool) :
    finVecToWord (consFinVec b v) = b :: finVecToWord v := by
  refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
  cases j with
  | zero =>
      simp only [finVecToWord, List.getElem_map, List.getElem_finRange, List.getElem_cons_zero]
      rfl
  | succ j' => simp [finVecToWord, consFinVec]

/-- Restrict the first variable of an `(m + 1)`-input `B2Circuit` to constant `b : Bool`. -/
def restrictFirstVarB2 (m : Nat) (C : B2Circuit) (b : Bool) : B2Circuit :=
  if _hm : 1 ≤ m then
    let inOuts : Fin (m + 1) → B2Out := fun j =>
      match j with
      | ⟨0, _⟩ => .const b
      | ⟨k + 1, _⟩ => .wire k false
    composeB2Circuit m (m + 1) [] inOuts C false
  else
    ⟨m, [], .const (evalB2Fin C (consFinVec b (fun _ : Fin m => false)))⟩

private theorem restrictFirstVarB2_spec {m : Nat} {C : B2Circuit} (hCwf : C.WellFormed)
    (hCvc : C.varCount = m + 1) (b : Bool) :
    let Cb := restrictFirstVarB2 m C b
    Cb.WellFormed ∧ Cb.varCount = m ∧ Cb.size ≤ C.size ∧
    ∀ v : Fin m → Bool, evalB2Fin Cb v = evalB2Fin C (consFinVec b v) := by
  dsimp only [restrictFirstVarB2]
  by_cases hm : 1 ≤ m
  · simp only [hm, ↓reduceDIte]
    let inOuts : Fin (m + 1) → B2Out := fun j =>
      match j with
      | ⟨0, _⟩ => .const b
      | ⟨k + 1, _⟩ => .wire k false
    have hwf0 : B2GatesWF m [] := fun _ hi => absurd hi (Nat.not_lt_zero _)
    have hin : ∀ j : Fin (m + 1), (inOuts j).valid (m + ([] : List B2Gate).length) = true := by
      rintro ⟨_ | k, hk⟩
      · rfl
      · exact decide_eq_true (by simp; omega)
    obtain ⟨hwf, hvc, hsz, hev⟩ := composeB2Circuit_spec hm hwf0 hin hCwf hCvc false
    refine ⟨hwf, hvc, by simpa using Nat.le_of_eq hsz, fun v => ?_⟩
    dsimp only [evalB2Fin]
    rw [hev (finVecToWord v), Bool.xor_false]
    congr 1; congr 1
    funext ⟨j, hj⟩
    cases j with
    | zero => rfl
    | succ k =>
        have hk : k < m := Nat.lt_of_succ_lt_succ hj
        dsimp only [inOuts, consFinVec, evalB2Gates, B2Out.eval]
        rw [Bool.xor_false, lookup_padInput _ hk]
        exact lookup_finVecToWord v ⟨k, hk⟩
  · simp only [hm, ↓reduceDIte]
    have hm0 : m = 0 := by omega
    subst hm0
    refine ⟨B2Circuit.wellFormed_of_forall rfl (fun _ hi => absurd hi (Nat.not_lt_zero _)),
      True.intro, Nat.zero_le _, fun v => ?_⟩
    have hv : v = (fun _ : Fin 0 => false) := funext fun k => absurd k.isLt (Nat.not_lt_zero _)
    rw [hv]; rfl

/-- Deterministic CAPP estimator for `B2Circuit`s of size `≤ s`: estimates `Pr[C(y) = true]`
on a `0 .. scale` integer scale with strict additive error `< 1 / invErr`. -/
def IsCAPPEstimatorB2 (s scale invErr : Nat) (est : B2Circuit → Nat) : Prop :=
  1 ≤ scale ∧
  ∀ C : B2Circuit, C.WellFormed → C.size ≤ s →
    let N := C.varCount
    let gap :=
      let a := est C * 2 ^ N
      let b := acceptCount N (evalB2Fin C) * scale
      if b ≤ a then a - b else b - a
    invErr * gap < scale * 2 ^ N

/-- Deterministic bit-by-bit Method of Conditional Expectations search over a `B2Circuit`
using CAPP estimator `est`. -/
def condExpSearchB2 (est : B2Circuit → Nat) : Nat → B2Circuit → Word
  | 0, _ => []
  | k + 1, C =>
      let c0 := restrictFirstVarB2 k C false
      let c1 := restrictFirstVarB2 k C true
      if est c1 ≤ est c0 then
        false :: condExpSearchB2 est k c0
      else
        true :: condExpSearchB2 est k c1

/-- Exact length of `condExpSearchB2 est N C` is `N`. -/
theorem condExpSearchB2_length (est : B2Circuit → Nat) (N : Nat) (C : B2Circuit) :
    (condExpSearchB2 est N C).length = N := by
  induction N generalizing C with
  | zero => rfl
  | succ k ih => dsimp only [condExpSearchB2]; split <;> simp [ih]

private theorem abs_gap_to_int_bounds {a b invErr bound : Nat}
    (h : invErr * (if b ≤ a then a - b else b - a) < bound) :
    ((a : Int) - (b : Int)) * (invErr : Int) < (bound : Int) ∧
    ((b : Int) - (a : Int)) * (invErr : Int) < (bound : Int) := by
  have hb_pos : (0 : Int) < (bound : Int) := by
    have : 0 < bound := Nat.lt_of_le_of_lt (Nat.zero_le _) h
    exact_mod_cast this
  have hinv_nn : (0 : Int) ≤ (invErr : Int) := Int.natCast_nonneg invErr
  by_cases hle : b ≤ a
  · simp only [hle, ↓reduceIte] at h
    have hi : ((invErr * (a - b) : Nat) : Int) < (bound : Int) := by exact_mod_cast h
    have hsub : ((a - b : Nat) : Int) = (a : Int) - (b : Int) := by exact_mod_cast Int.ofNat_sub hle
    have hle_i : (b : Int) ≤ (a : Int) := by exact_mod_cast hle
    push_cast at hi; rw [hsub, Int.mul_comm] at hi
    have hnp : ((b : Int) - (a : Int)) * (invErr : Int) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hinv_nn
    exact ⟨hi, by omega⟩
  · simp only [hle, ↓reduceIte] at h
    have hle' : a ≤ b := by omega
    have hi : ((invErr * (b - a) : Nat) : Int) < (bound : Int) := by exact_mod_cast h
    have hsub : ((b - a : Nat) : Int) = (b : Int) - (a : Int) := by exact_mod_cast Int.ofNat_sub hle'
    have hle_i : (a : Int) ≤ (b : Int) := by exact_mod_cast hle'
    push_cast at hi; rw [hsub, Int.mul_comm] at hi
    have hnp : ((a : Int) - (b : Int)) * (invErr : Int) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hinv_nn
    exact ⟨by omega, hi⟩

private theorem condExp_step_bound {N scale invErr est0 est1 acc0 acc1 : Nat}
    (h0 : invErr * (if acc0 * scale ≤ est0 * 2 ^ N then est0 * 2 ^ N - acc0 * scale
        else acc0 * scale - est0 * 2 ^ N) < scale * 2 ^ N)
    (h1 : invErr * (if acc1 * scale ≤ est1 * 2 ^ N then est1 * 2 ^ N - acc1 * scale
        else acc1 * scale - est1 * 2 ^ N) < scale * 2 ^ N)
    (hge : est1 ≤ est0) :
    (acc0 + acc1) * invErr ≤ 2 * acc0 * invErr + 4 * 2 ^ N := by
  have hsc : 0 < scale := Nat.pos_of_ne_zero fun hs0 => by
    rw [hs0, Nat.zero_mul] at h0; exact Nat.not_lt_zero _ h0
  have ha0 := (abs_gap_to_int_bounds h0).1
  have ha1 := (abs_gap_to_int_bounds h1).2
  have hge_i : (est1 : Int) ≤ (est0 : Int) := by exact_mod_cast hge
  have hpow_nn : (0 : Int) ≤ (2 ^ N : Int) := Int.natCast_nonneg _
  have hinv_nn : (0 : Int) ≤ (invErr : Int) := Int.natCast_nonneg _
  have hsc_pos : (0 : Int) < (scale : Int) := by exact_mod_cast hsc
  push_cast at ha0 ha1
  have hnn : (0 : Int) ≤ ((est0 : Int) - (est1 : Int)) * (2 ^ N : Int) * (invErr : Int) :=
    mul_nonneg (mul_nonneg (by omega) hpow_nn) hinv_nn
  have hmain : (scale : Int) * (((acc1 : Int) - (acc0 : Int)) * (invErr : Int)) <
      (scale : Int) * (2 * (2 ^ N : Int)) := by
    have heq : (scale : Int) * (((acc1 : Int) - (acc0 : Int)) * (invErr : Int)) =
        (((est0 : Int) * (2 ^ N : Int) - (acc0 : Int) * (scale : Int)) * (invErr : Int)) +
        (((acc1 : Int) * (scale : Int) - (est1 : Int) * (2 ^ N : Int)) * (invErr : Int)) -
        ((est0 : Int) - (est1 : Int)) * (2 ^ N : Int) * (invErr : Int) := by ring
    have hr : (scale : Int) * (2 * (2 ^ N : Int)) =
        (scale : Int) * (2 ^ N : Int) + (scale : Int) * (2 ^ N : Int) := by ring
    omega
  have hdiff : ((acc1 : Int) - (acc0 : Int)) * (invErr : Int) < 2 * (2 ^ N : Int) :=
    Int.lt_of_mul_lt_mul_left hmain (Int.le_of_lt hsc_pos)
  have hgoal_i : (((acc0 + acc1) * invErr : Nat) : Int) ≤
      ((2 * acc0 * invErr + 4 * 2 ^ N : Nat) : Int) := by
    have hadd : (((acc0 + acc1) * invErr : Nat) : Int) =
        ((2 * acc0 * invErr : Nat) : Int) + ((acc1 : Int) - (acc0 : Int)) * (invErr : Int) := by
      push_cast; ring
    push_cast at hadd ⊢; omega
  exact_mod_cast hgoal_i

private theorem condExp_next_lt {k acc0 acc1 invErr : Nat}
    (hgt : 2 * (k + 1) * 2 ^ (k + 1) < (acc0 + acc1) * invErr)
    (hstep : (acc0 + acc1) * invErr ≤ 2 * acc0 * invErr + 4 * 2 ^ k) :
    2 * k * 2 ^ k < acc0 * invErr := by
  have h2 : 2 * (k + 1) * 2 ^ (k + 1) = 2 * (2 * k * 2 ^ k) + 4 * 2 ^ k := by rw [Nat.pow_succ]; ring
  have h3 : 2 * acc0 * invErr = 2 * (acc0 * invErr) := by ring
  omega

private theorem acceptCount_zero_true {P : Word → Bool} {invErr : Nat}
    (hgt : 2 * 0 * 2 ^ 0 < acceptCount 0 (fun v => P (finVecToWord v)) * invErr) :
    P [] = true := by
  have hpos : 0 < acceptCount 0 (fun v => P (finVecToWord v)) := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.zero_mul] at hgt; omega
  cases h : P [] with
  | true => rfl
  | false => simp [acceptCount, allFinVecs, finVecToWord, h] at hpos

/-- **Method of Conditional Expectations for `B2Circuit` (`condExpSearchB2_spec`):**
Given a deterministic CAPP estimator `est` for size-`s` `B2Circuit`s with error `< 1 / invErr`,
starting from any size-`s` `N`-input circuit `C` whose acceptance count satisfies
`2 * N * 2 ^ N < acceptCount N (evalB2Fin C) * invErr`, `condExpSearchB2 est N C` outputs a
concrete `N`-bit word `y` with `C.eval y = true`. -/
theorem condExpSearchB2_spec {s scale invErr : Nat} {est : B2Circuit → Nat}
    (hEst : IsCAPPEstimatorB2 s scale invErr est) :
    ∀ (N : Nat) (C : B2Circuit),
      C.WellFormed → C.varCount = N → C.size ≤ s →
      2 * N * 2 ^ N < acceptCount N (evalB2Fin C) * invErr →
      C.eval (condExpSearchB2 est N C) = true := by
  intro N
  induction N with
  | zero => intro C _ _ _ hgt; exact acceptCount_zero_true (P := C.eval) hgt
  | succ k ih =>
      intro C hwf hvc hsz hgt
      have hsplit := acceptCount_split_first k (evalB2Fin C)
      have hbr : ∀ b : Bool,
          let cb := restrictFirstVarB2 k C b
          cb.WellFormed ∧ cb.varCount = k ∧ cb.size ≤ s ∧
          acceptCount k (evalB2Fin cb) = acceptCount k (fun v => evalB2Fin C (consFinVec b v)) ∧
          C.eval (b :: condExpSearchB2 est k cb) = cb.eval (condExpSearchB2 est k cb) := by
        intro b
        obtain ⟨hbwf, hbvc, hbsz, hbev⟩ := restrictFirstVarB2_spec hwf hvc b
        refine ⟨hbwf, hbvc, Nat.le_trans hbsz hsz, ?_, ?_⟩
        · dsimp only [acceptCount]; congr 1; exact List.filter_congr fun v _ => hbev v
        · have hlen := condExpSearchB2_length est k (restrictFirstVarB2 k C b)
          have hev := hbev (wordToFinVec k (condExpSearchB2 est k (restrictFirstVarB2 k C b)))
          dsimp only [evalB2Fin] at hev
          rw [finVecToWord_wordToFinVec hlen, finVecToWord_consFinVec,
            finVecToWord_wordToFinVec hlen] at hev
          exact hev.symm
      obtain ⟨h0wf, h0vc, h0sz, hacc0, h0eval⟩ := hbr false
      obtain ⟨h1wf, h1vc, h1sz, hacc1, h1eval⟩ := hbr true
      let c0 := restrictFirstVarB2 k C false; let c1 := restrictFirstVarB2 k C true
      have he0 := hEst.2 c0 h0wf h0sz; rw [h0vc] at he0
      have he1 := hEst.2 c1 h1wf h1sz; rw [h1vc] at he1
      rw [hsplit, ← hacc0, ← hacc1] at hgt
      dsimp only [condExpSearchB2]
      by_cases hcmp : est c1 ≤ est c0
      · have hcmp' : est (restrictFirstVarB2 k C true) ≤ est (restrictFirstVarB2 k C false) := hcmp
        simp only [hcmp', ↓reduceIte]
        exact h0eval.trans (ih c0 h0wf h0vc h0sz (condExp_next_lt hgt (condExp_step_bound he0 he1 hcmp)))
      · have hcmp' : ¬ est (restrictFirstVarB2 k C true) ≤ est (restrictFirstVarB2 k C false) := hcmp
        simp only [hcmp', ↓reduceIte]
        rw [Nat.add_comm (acceptCount k (evalB2Fin c0))] at hgt
        exact h1eval.trans (ih c1 h1wf h1vc h1sz
          (condExp_next_lt hgt (condExp_step_bound he1 he0 (by omega))))

/-- Restrict variable `0` of an `OracleCircuit.Gate` to constant `b : Bool` and shift all
higher input indices down by `1`. -/
def restrictFirstGateOracle (b : Bool) : OracleCircuit.Gate → OracleCircuit.Gate
  | .input 0 => if b then .verum else .falsum
  | .input (k + 1) => .input k
  | g => g

/-- Restrict the first input variable of an `OracleCircuit.Circuit` to constant `b : Bool`,
preserving gate count, well-formedness, and non-increasing binary encoding length. -/
def restrictFirstVarOracle (C : OracleCircuit.Circuit) (b : Bool) : OracleCircuit.Circuit :=
  ⟨C.varCount - 1, C.gates.map (restrictFirstGateOracle b), C.output⟩

private theorem restrictFirstVarOracle_wellFormed {C : OracleCircuit.Circuit}
    (hC : C.WellFormed) (b : Bool) : (restrictFirstVarOracle C b).WellFormed := by
  refine ⟨by simpa [restrictFirstVarOracle] using hC.1, fun i => ?_⟩
  have hi : i.val < C.gates.length := by simpa [restrictFirstVarOracle] using i.isLt
  have hg := hC.2 ⟨i.val, hi⟩
  have hget : (restrictFirstVarOracle C b).gates[i.val] =
      restrictFirstGateOracle b C.gates[i.val] := by
    simp only [restrictFirstVarOracle, List.getElem_map]
  rw [hget]
  dsimp only [restrictFirstVarOracle]
  cases hgi : C.gates[i.val] with
  | falsum | verum | neg _ | conj _ _ | oracle _ => rw [hgi] at hg; exact hg
  | input idx =>
      rw [hgi] at hg
      cases idx with
      | zero => cases b <;> rfl
      | succ k =>
          have hk : k + 1 < C.varCount := decide_eq_true_eq.mp hg
          exact decide_eq_true (by omega)

private theorem restrictFirstVarOracle_encode_le (C : OracleCircuit.Circuit) (b : Bool) :
    (OracleCircuit.encode (restrictFirstVarOracle C b)).length ≤ (OracleCircuit.encode C).length := by
  dsimp only [OracleCircuit.encode, restrictFirstVarOracle]
  simp only [List.length_append, OracleCircuit.unary_length, List.length_map]
  have hgates : ∀ gs : List OracleCircuit.Gate,
      (OracleCircuit.encodeGates (gs.map (restrictFirstGateOracle b))).length ≤
        (OracleCircuit.encodeGates gs).length := by
    intro gs
    induction gs with
    | nil => exact Nat.le_refl 0
    | cons g gs ih =>
        dsimp only [OracleCircuit.encodeGates] at ih ⊢
        simp only [List.map_cons, List.flatMap_cons, List.length_append]
        have hg : (OracleCircuit.encodeGate (restrictFirstGateOracle b g)).length ≤
            (OracleCircuit.encodeGate g).length := by
          cases g with
          | falsum | verum | neg _ | conj _ _ | oracle _ => exact Nat.le_refl _
          | input idx =>
              cases idx with
              | zero => cases b <;> decide
              | succ k => simp [restrictFirstGateOracle, OracleCircuit.encodeGate]
        omega
  have := hgates C.gates; omega

private theorem restrictFirstVarOracle_eval (A : Word → Bool) (C : OracleCircuit.Circuit)
    (b : Bool) (z : Word) :
    OracleCircuit.evaluate A (restrictFirstVarOracle C b) z = OracleCircuit.evaluate A C (b :: z) := by
  dsimp only [OracleCircuit.evaluate, restrictFirstVarOracle]
  congr 1
  have hgs : ∀ (gs : List OracleCircuit.Gate) (vs : Word),
      OracleCircuit.evalGates A z (gs.map (restrictFirstGateOracle b)) vs =
        OracleCircuit.evalGates A (b :: z) gs vs := by
    intro gs
    induction gs with
    | nil => intro vs; rfl
    | cons g gs ih =>
        intro vs
        simp only [List.map_cons, OracleCircuit.evalGates]
        have hstep : (restrictFirstGateOracle b g).eval A z vs = g.eval A (b :: z) vs := by
          cases g with
          | falsum | verum | neg _ | conj _ _ | oracle _ => rfl
          | input idx => cases idx with | zero => cases b <;> rfl | succ _ => rfl
        rw [hstep]; exact ih _
  exact hgs C.gates []

/-- Deterministic CAPP estimator for `OracleCircuit.Circuit`s (relative to any oracle `A`)
of binary encoding length `≤ bitSize`, with additive error `< 1 / invErr`. -/
def IsCAPPEstimatorOracle (A : Word → Bool) (bitSize scale invErr : Nat)
    (est : OracleCircuit.Circuit → Nat) : Prop :=
  1 ≤ scale ∧
  ∀ C : OracleCircuit.Circuit, C.WellFormed → (OracleCircuit.encode C).length ≤ bitSize →
    let N := C.varCount
    let gap :=
      let a := est C * 2 ^ N
      let b := acceptCount N (fun v => OracleCircuit.evaluate A C (finVecToWord v)) * scale
      if b ≤ a then a - b else b - a
    invErr * gap < scale * 2 ^ N

/-- Deterministic bit-by-bit Method of Conditional Expectations search over an
`OracleCircuit.Circuit` using CAPP estimator `est`. -/
def condExpSearchOracle (est : OracleCircuit.Circuit → Nat) : Nat → OracleCircuit.Circuit → Word
  | 0, _ => []
  | k + 1, C =>
      let c0 := restrictFirstVarOracle C false
      let c1 := restrictFirstVarOracle C true
      if est c1 ≤ est c0 then
        false :: condExpSearchOracle est k c0
      else
        true :: condExpSearchOracle est k c1

/-- Exact length of `condExpSearchOracle est N C` is `N`. -/
theorem condExpSearchOracle_length (est : OracleCircuit.Circuit → Nat) (N : Nat)
    (C : OracleCircuit.Circuit) :
    (condExpSearchOracle est N C).length = N := by
  induction N generalizing C with
  | zero => rfl
  | succ k ih => dsimp only [condExpSearchOracle]; split <;> simp [ih]

/-- **Method of Conditional Expectations for `OracleCircuit.Circuit` (`condExpSearchOracle_spec`):**
Given a deterministic CAPP estimator `est` for `OracleCircuit.Circuit`s (relative to any oracle
`A`) of bit-size `≤ bitSize`, any `N`-input circuit `C` with
`2 * N * 2 ^ N < acceptCount N (eval C) * invErr` yields an explicit `N`-bit satisfying word
`y = condExpSearchOracle est N C`. -/
theorem condExpSearchOracle_spec {A : Word → Bool} {bitSize scale invErr : Nat}
    {est : OracleCircuit.Circuit → Nat}
    (hEst : IsCAPPEstimatorOracle A bitSize scale invErr est) :
    ∀ (N : Nat) (C : OracleCircuit.Circuit),
      C.WellFormed → C.varCount = N → (OracleCircuit.encode C).length ≤ bitSize →
      2 * N * 2 ^ N < acceptCount N (fun v => OracleCircuit.evaluate A C (finVecToWord v)) * invErr →
      OracleCircuit.evaluate A C (condExpSearchOracle est N C) = true := by
  intro N
  induction N with
  | zero => intro C _ _ _ hgt; exact acceptCount_zero_true (P := OracleCircuit.evaluate A C) hgt
  | succ k ih =>
      intro C hwf hvc hsz hgt
      have hsplit := acceptCount_split_first k (fun v => OracleCircuit.evaluate A C (finVecToWord v))
      let c0 := restrictFirstVarOracle C false; let c1 := restrictFirstVarOracle C true
      have h0wf := restrictFirstVarOracle_wellFormed hwf false
      have h1wf := restrictFirstVarOracle_wellFormed hwf true
      have h0vc : c0.varCount = k := by dsimp only [c0, restrictFirstVarOracle]; omega
      have h1vc : c1.varCount = k := by dsimp only [c1, restrictFirstVarOracle]; omega
      have h0sz := Nat.le_trans (restrictFirstVarOracle_encode_le C false) hsz
      have h1sz := Nat.le_trans (restrictFirstVarOracle_encode_le C true) hsz
      have hacc : ∀ b : Bool,
          acceptCount k (fun v => OracleCircuit.evaluate A (restrictFirstVarOracle C b) (finVecToWord v)) =
          acceptCount k (fun v => OracleCircuit.evaluate A C (finVecToWord (consFinVec b v))) := fun b => by
        dsimp only [acceptCount]; congr 1; apply List.filter_congr; intro v _
        rw [finVecToWord_consFinVec, restrictFirstVarOracle_eval]
      have he0 := hEst.2 c0 h0wf h0sz; rw [h0vc] at he0
      have he1 := hEst.2 c1 h1wf h1sz; rw [h1vc] at he1
      rw [hsplit, ← hacc false, ← hacc true] at hgt
      dsimp only [condExpSearchOracle]
      by_cases hcmp : est c1 ≤ est c0
      · have hcmp' : est (restrictFirstVarOracle C true) ≤ est (restrictFirstVarOracle C false) := hcmp
        simp only [hcmp', ↓reduceIte]; rw [← restrictFirstVarOracle_eval A C false]
        exact ih c0 h0wf h0vc h0sz (condExp_next_lt hgt (condExp_step_bound he0 he1 hcmp))
      · have hcmp' : ¬ est (restrictFirstVarOracle C true) ≤ est (restrictFirstVarOracle C false) := hcmp
        simp only [hcmp', ↓reduceIte]; rw [← restrictFirstVarOracle_eval A C true]
        rw [Nat.add_comm (acceptCount k
          (fun v => OracleCircuit.evaluate A c0 (finVecToWord v)))] at hgt
        exact ih c1 h1wf h1vc h1sz (condExp_next_lt hgt (condExp_step_bound he1 he0 (by omega)))

/-! ### Subsection 4B: CAPP & Hitting-Set Derandomizers Solve `AVOID` and Extract Hard Truth Tables -/

private theorem condExp_gt_of_half_dense {n acc invErr : Nat}
    (herr : 4 * 2 ^ n < invErr) (hacc : 2 ^ (2 ^ n - 1) ≤ acc) :
    2 * 2 ^ n * 2 ^ (2 ^ n) < acc * invErr := by
  have h2N : 2 ^ (2 ^ n) = 2 * 2 ^ (2 ^ n - 1) := by
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    conv_lhs => rw [show 2 ^ n = (2 ^ n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  rw [h2N]
  have hpow : 0 < 2 ^ (2 ^ n - 1) := Nat.two_pow_pos _
  have h1 : 4 * 2 ^ n * 2 ^ (2 ^ n - 1) < invErr * 2 ^ (2 ^ n - 1) :=
    Nat.mul_lt_mul_of_pos_right herr hpow
  have h2 : invErr * 2 ^ (2 ^ n - 1) ≤ invErr * acc := Nat.mul_le_mul_left invErr hacc
  have ha : 2 * 2 ^ n * (2 * 2 ^ (2 ^ n - 1)) = 4 * 2 ^ n * 2 ^ (2 ^ n - 1) := by ring
  have hb : invErr * acc = acc * invErr := Nat.mul_comm _ _
  omega

/-- **CAPP Derandomizer Extracts Explicit Hard Truth Table (`capp_derandomizer_yields_hard_truth_table`):**
Any deterministic CAPP estimator `est` for `B2Circuit`s of size `≤ s` with additive error
`< 1 / invErr` (`4 * 2 ^ n < invErr`), applied to a size-`s` `B2Circuit` `D_avoid` accepting a
`≥ 1/2`-dense subset of strings avoiding `b2TruthTableGen n G`, deterministically solves
`SolvesAvoid` and extracts an explicit `2 ^ n`-bit truth table escaping `HasB2Size _ n G`. -/
theorem capp_derandomizer_yields_hard_truth_table {n G s scale invErr : Nat}
    (hn : 2 ≤ n) (hG : G ≤ 2 ^ n / (8 * n)) (herr : 4 * 2 ^ n < invErr)
    {est : B2Circuit → Nat} (hEst : IsCAPPEstimatorB2 s scale invErr est)
    (D_avoid : B2Circuit) (hDwf : D_avoid.WellFormed) (hDvc : D_avoid.varCount = 2 ^ n)
    (hDsz : D_avoid.size ≤ s)
    (hDsound : ∀ y : Word, y.length = 2 ^ n → D_avoid.eval y = true →
      ∀ seed : Word, seed.length = 2 ^ n - 1 → b2TruthTableGen n G seed ≠ y)
    (hDdense : 2 ^ (2 ^ n - 1) ≤
      ((ConstructiveKarpLipton.wordsOfLen (2 ^ n)).filter D_avoid.eval).length) :
    let y := condExpSearchB2 est (2 ^ n) D_avoid
    SolvesAvoid (fun _ => y) (b2TruthTableGen n G) (2 ^ n - 1) (2 ^ n) ∧
    ¬ HasB2Size (ConstructiveKarpLipton.evalTable n y) n G := by
  have hacc : 2 ^ (2 ^ n - 1) ≤ acceptCount (2 ^ n) (evalB2Fin D_avoid) := by
    rw [show evalB2Fin D_avoid = fun v => D_avoid.eval (finVecToWord v) from rfl,
      acceptCount_eq_wordsOfLen_filter]
    exact hDdense
  have hev := condExpSearchB2_spec hEst (2 ^ n) D_avoid hDwf hDvc hDsz
    (condExp_gt_of_half_dense herr hacc)
  have hlen := condExpSearchB2_length est (2 ^ n) D_avoid
  have havoid := hDsound _ hlen hev
  exact ⟨⟨hlen, havoid⟩, korten_avoid_to_near_max_b2 hn hG hlen havoid⟩

/-- **`OracleCircuit` CAPP Derandomizer Extracts Explicit Hard Truth Table
(`capp_derandomizer_yields_hard_truth_table_oracle`):**
Same conditional-expectation extraction for any `OracleCircuit.Circuit` (relative to any oracle
`A`, including pure circuits `A = fun _ => false`) against `oracleTruthTableGen n S`. -/
theorem capp_derandomizer_yields_hard_truth_table_oracle {n S bitSize scale invErr : Nat}
    {A : Word → Bool} (herr : 4 * 2 ^ n < invErr)
    {est : OracleCircuit.Circuit → Nat}
    (hEst : IsCAPPEstimatorOracle A bitSize scale invErr est)
    (D_avoid : OracleCircuit.Circuit) (hDwf : D_avoid.WellFormed)
    (hDvc : D_avoid.varCount = 2 ^ n) (hDsz : (OracleCircuit.encode D_avoid).length ≤ bitSize)
    (hDsound : ∀ y : Word, y.length = 2 ^ n → OracleCircuit.evaluate A D_avoid y = true →
      ∀ seed : Word, seed.length = S + 1 → oracleTruthTableGen n S seed ≠ y)
    (hDdense : 2 ^ (2 ^ n - 1) ≤
      ((ConstructiveKarpLipton.wordsOfLen (2 ^ n)).filter
        (OracleCircuit.evaluate A D_avoid)).length) :
    let y := condExpSearchOracle est (2 ^ n) D_avoid
    SolvesAvoid (fun _ => y) (oracleTruthTableGen n S) (S + 1) (2 ^ n) ∧
    ¬ ConstructiveKarpLipton.HasCircuitOfBitSize (ConstructiveKarpLipton.evalTable n y) n S := by
  have hacc : 2 ^ (2 ^ n - 1) ≤
      acceptCount (2 ^ n) (fun v => OracleCircuit.evaluate A D_avoid (finVecToWord v)) := by
    rw [acceptCount_eq_wordsOfLen_filter]; exact hDdense
  have hev := condExpSearchOracle_spec hEst (2 ^ n) D_avoid hDwf hDvc hDsz
    (condExp_gt_of_half_dense herr hacc)
  have hlen := condExpSearchOracle_length est (2 ^ n) D_avoid
  have havoid := hDsound _ hlen hev
  exact ⟨⟨hlen, havoid⟩, korten_avoid_to_near_max hlen havoid⟩

/-- **Impagliazzo–Kabanets–Wigderson Converse Dichotomy
(`derandomization_implies_circuit_lower_bound_or_nexp`):**
For any `n ≥ 2`, `G ≤ 2 ^ n / (8 * n)`, and any deterministic CAPP estimator `est` for size-`s`
`B2Circuit`s with error `< 1 / invErr` (`4 * 2 ^ n < invErr`), **either**:
1. The exact `b2TruthTableGen n G` range-avoidance predicate `isB2Avoid` itself requires
   `B2Circuit` size strictly greater than `s` (`¬ HasB2Size isB2Avoid (2 ^ n) s`), **or**
2. `condExpSearchB2 est` explicitly solves `AVOID(b2TruthTableGen n G)` and extracts a concrete
   `2 ^ n`-bit truth table escaping `HasB2Size _ n G`. -/
theorem derandomization_implies_circuit_lower_bound_or_nexp {n G s scale invErr : Nat}
    (hn : 2 ≤ n) (hG : G ≤ 2 ^ n / (8 * n)) (herr : 4 * 2 ^ n < invErr)
    {est : B2Circuit → Nat} (hEst : IsCAPPEstimatorB2 s scale invErr est) :
    let isB2Avoid : Word → Bool := fun y =>
      !((ConstructiveKarpLipton.wordsOfLen (2 ^ n - 1)).map (b2TruthTableGen n G)).contains y
    (¬ HasB2Size isB2Avoid (2 ^ n) s) ∨
    ∃ y : Word,
      SolvesAvoid (fun _ => y) (b2TruthTableGen n G) (2 ^ n - 1) (2 ^ n) ∧
      ¬ HasB2Size (ConstructiveKarpLipton.evalTable n y) n G := by
  intro isB2Avoid
  by_cases hsmall : HasB2Size isB2Avoid (2 ^ n) s
  · right
    obtain ⟨D, hDsz, hDwf, hDvc, hDev⟩ := hsmall
    have hdens := avoid_random_density_half (b2TruthTableGen_isGenerator n G (2 ^ n - 1))
      (by have := Nat.one_le_pow n 2 (by decide); omega)
    have hDdense : 2 ^ (2 ^ n - 1) ≤
        ((ConstructiveKarpLipton.wordsOfLen (2 ^ n)).filter D.eval).length := by
      have hflt : (ConstructiveKarpLipton.wordsOfLen (2 ^ n)).filter D.eval =
          (ConstructiveKarpLipton.wordsOfLen (2 ^ n)).filter isB2Avoid :=
        List.filter_congr fun y hy => hDev y ((ConstructiveKarpLipton.mem_wordsOfLen_iff _ y).mp hy)
      rw [hflt]; exact hdens
    have hDsound : ∀ y : Word, y.length = 2 ^ n → D.eval y = true →
        ∀ seed : Word, seed.length = 2 ^ n - 1 → b2TruthTableGen n G seed ≠ y := by
      intro y hyl hDy seed hsl heq
      rw [hDev y hyl] at hDy
      have hmem : y ∈ (ConstructiveKarpLipton.wordsOfLen (2 ^ n - 1)).map (b2TruthTableGen n G) :=
        List.mem_map.mpr ⟨seed, (ConstructiveKarpLipton.mem_wordsOfLen_iff _ seed).mpr hsl, heq⟩
      have hcont : ((ConstructiveKarpLipton.wordsOfLen (2 ^ n - 1)).map
          (b2TruthTableGen n G)).contains y = true := by
        rw [List.contains_eq_mem, decide_eq_true_eq]; exact hmem
      dsimp only [isB2Avoid] at hDy; rw [hcont] at hDy; cases hDy
    exact ⟨condExpSearchB2 est (2 ^ n) D,
      capp_derandomizer_yields_hard_truth_table hn hG herr hEst D hDwf hDvc hDsz hDsound hDdense⟩
  · exact Or.inl hsmall

/-- **Natural-Proofs Hitting Bridge (`hitting_natural_property_yields_hard_table`):**
If `P : TruthTableProperty` is useful against circuit bit-size `S` (`UsefulAgainstBitSize`)
and large with density `≥ 1 / invDenom n` (`LargeDensity`), then any PRG `G` fooling `P n` to
within error `< 1 / invDenom n` directly outputs a truth table outside
`HasCircuitOfBitSize _ n (S n)`. -/
theorem hitting_natural_property_yields_hard_table {S invDenom : Nat → Nat}
    {P : TruthTableProperty} (hUse : UsefulAgainstBitSize P S)
    (hLarge : LargeDensity P invDenom) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ (d : Nat) (G : (Fin d → Bool) → (Fin (2 ^ n) → Bool)),
      ¬ DistinguishesWithInvAdv d (2 ^ n) G (fun v => P n (finVecToWord v)) (invDenom n) →
      ∃ z : Fin d → Bool,
        ¬ ConstructiveKarpLipton.HasCircuitOfBitSize
            (ConstructiveKarpLipton.evalTable n (finVecToWord (G z))) n (S n) := by
  obtain ⟨n₀, hn₀⟩ := hUse
  refine ⟨n₀, fun n hn d G hFool => ?_⟩
  have hDense : 2 ^ (2 ^ n) ≤ invDenom n * acceptCount (2 ^ n) (fun v => P n (finVecToWord v)) := by
    rw [acceptCount_eq_wordsOfLen_filter]; exact hLarge n
  obtain ⟨z, hz_P⟩ := exists_hit_of_dense_and_fool hDense hFool
  refine ⟨z, ?_⟩
  rintro ⟨C, hClen, hCwf, hCvc, hCev⟩
  have htab : ConstructiveKarpLipton.circuitTable n C = finVecToWord (G z) := by
    dsimp only [ConstructiveKarpLipton.circuitTable]
    calc (ConstructiveKarpLipton.wordsOfLen n).map (ConstructiveKarpLipton.evalPure C)
        = (ConstructiveKarpLipton.wordsOfLen n).map
            (ConstructiveKarpLipton.evalTable n (finVecToWord (G z))) :=
          List.map_congr_left fun w hw =>
            hCev w ((ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw)
      _ = finVecToWord (G z) :=
          ConstructiveKarpLipton.map_evalTable_eq_of_length (finVecToWord_length _)
  have hfalse := hn₀ n hn C hCwf hCvc hClen
  rw [htab, hz_P] at hfalse; cases hfalse

/-- **Hitting-Set Derandomizer Extracts Hard Truth Table (`hittingSet_yields_hard_truth_table`):**
Any finite hitting set `H : List Word` of `2 ^ n`-bit words that contains at least one accepted
string for every size-`s` `B2Circuit` of acceptance density `≥ 1/2` immediately solves
`AVOID(b2TruthTableGen n G)` and extracts a hard truth table outside `HasB2Size _ n G`. -/
theorem hittingSet_yields_hard_truth_table {n G s : Nat} (hn : 2 ≤ n)
    (hG : G ≤ 2 ^ n / (8 * n)) (H : List Word)
    (hH_len : ∀ w ∈ H, w.length = 2 ^ n)
    (hHit : ∀ D : B2Circuit, D.WellFormed → D.varCount = 2 ^ n → D.size ≤ s →
      2 ^ (2 ^ n - 1) ≤ ((ConstructiveKarpLipton.wordsOfLen (2 ^ n)).filter D.eval).length →
      ∃ y ∈ H, D.eval y = true)
    (D_avoid : B2Circuit) (hDwf : D_avoid.WellFormed) (hDvc : D_avoid.varCount = 2 ^ n)
    (hDsz : D_avoid.size ≤ s)
    (hDsound : ∀ y : Word, y.length = 2 ^ n → D_avoid.eval y = true →
      ∀ seed : Word, seed.length = 2 ^ n - 1 → b2TruthTableGen n G seed ≠ y)
    (hDdense : 2 ^ (2 ^ n - 1) ≤
      ((ConstructiveKarpLipton.wordsOfLen (2 ^ n)).filter D_avoid.eval).length) :
    ∃ y ∈ H, SolvesAvoid (fun _ => y) (b2TruthTableGen n G) (2 ^ n - 1) (2 ^ n) ∧
      ¬ HasB2Size (ConstructiveKarpLipton.evalTable n y) n G := by
  obtain ⟨y, hy_mem, hy_ev⟩ := hHit D_avoid hDwf hDvc hDsz hDdense
  have hylen := hH_len y hy_mem
  have havoid := hDsound y hylen hy_ev
  exact ⟨y, hy_mem, ⟨hylen, havoid⟩, korten_avoid_to_near_max_b2 hn hG hylen havoid⟩

/-- **Bidirectional Hardness-vs-Randomness Synthesis (`hardness_vs_randomness_synthesis`):**
Packages the algebraic (`polyNWDesign`) and greedy (`greedy_nwDesign_exists`) design
constructions, the Nisan–Wigderson hardness-to-PRG-to-`prBPP` forward implication, and the
CAPP-derandomization-to-hard-truth-table converse dichotomy into a single summary theorem. -/
theorem hardness_vs_randomness_synthesis :
    (∀ {q ℓ a : Nat} (hprime : Nat.Prime q) (hq : ℓ ≤ q),
      IsNWDesign (q ^ (a + 1)) (q ^ 2) ℓ a (polyNWDesign q ℓ a hq hprime.pos)) ∧
    (∀ {m d ℓ a : Nat},
      (m - 1) * (Nat.choose ℓ (a + 1) * Nat.choose (d - (a + 1)) (ℓ - (a + 1))) < Nat.choose d ℓ →
      ∃ S : Fin m → Finset (Fin d), IsNWDesign m d ℓ a S) ∧
    (∀ {n m d ℓ a s : Nat}, 1 ≤ m → ∀ {S : Fin m → Finset (Fin d)}, IsNWDesign m d ℓ a S →
      ∀ {f : (Fin ℓ → Bool) → Bool},
        IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (6 * m) f →
        ∀ {C : B2Circuit}, C.size ≤ s → ∀ {prom : (Fin n → Bool) → Prop}
          {L : (Fin n → Bool) → Bool}, IsPromiseBPPCircuit n m C prom L →
        ∀ x : Fin n → Bool, prom x → derandBPP n d m (nwGen S f) C x = L x) ∧
    (∀ {n G s scale invErr : Nat}, 2 ≤ n → G ≤ 2 ^ n / (8 * n) → 4 * 2 ^ n < invErr →
      ∀ {est : B2Circuit → Nat}, IsCAPPEstimatorB2 s scale invErr est →
      let isB2Avoid : Word → Bool := fun y =>
        !((ConstructiveKarpLipton.wordsOfLen (2 ^ n - 1)).map (b2TruthTableGen n G)).contains y
      (¬ HasB2Size isB2Avoid (2 ^ n) s) ∨
      ∃ y : Word, SolvesAvoid (fun _ => y) (b2TruthTableGen n G) (2 ^ n - 1) (2 ^ n) ∧
        ¬ HasB2Size (ConstructiveKarpLipton.evalTable n y) n G) :=
  ⟨fun hprime hq => polyNWDesign_isNWDesign hprime hq,
   fun hb => greedy_nwDesign_exists hb,
   fun {_ _ _ _ _ _} hm {_} hDes {_} hHard {_} hCsz {_ _} hBPP =>
     nw_hardness_derandomizes_circuit_bpp hm hDes hHard hCsz hBPP,
   fun {_ _ _ _ _} hn hG herr {_} hEst =>
     derandomization_implies_circuit_lower_bound_or_nexp hn hG herr hEst⟩

end ConverseDerandomizationToLowerBounds

end PNP.HardnessVsRandomnessNW

