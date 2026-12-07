/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PudlakFinitisticConsistencyBounds

/-!
# Pudlák's Finitistic Second Incompleteness Theorem with Polynomial Overheads

Pudlák (*On the length of proofs of finitistic consistency statements in first order theories*,
Logic Colloquium '84, 1986) proved that a consistent theory `T` with efficient numerals and
diagonalization has no proofs of its finitistic consistency statements `Con_T(n)` ("there is no
`T`-proof of `⊥` of length `≤ n`") shorter than `n ^ ε` for some `ε > 0`. This module proves that
bound for every theory whose length-tracked derivability conditions carry **polynomial**
overheads. `PNP.PudlakFinitisticConsistencyBounds` proves the stronger linear bound `Ω(n)` under
*linear* overheads; the polynomial setting here is what weaker reasoning about syntax (for
example, Buss's `S¹₂`, where verifying a proof of length `k` costs `poly(k)`) supplies.

## Main definitions

* `PolyFinitisticBase`: a theory with length-bounded provability `ProvLe φ m`, propositional
  combinators of cost polynomial in formula size, binary-numeral provability sentences
  `prfSent φ k` of size `O(log k + |φ|)`, and Hilbert–Bernays–Löb derivability conditions whose
  internal proofs cost a polynomial in `log k` and whose output indices `mpIdx`, `contraIdx`,
  `provIdx` are inflationary and polynomially bounded.
* `PolyFinitisticSystem`: a base together with diagonal sentences `δ_k` of size `poly(log k)` and
  a `poly(log k)`-length proof of `δ_k ↔ ¬ Prf_T(⌈δ_k⌉, k)`.
* `SubstSyntax`: Gödel-numeral substitution data (one-variable formulas, instantiation by binary
  numerals, codes of linear bit length, and a provable substitution-evaluation principle).

## Main results

1. **Finitistic diagonal lemma (`SubstSyntax.diag_fixed_point`, `SubstSyntax.diag_size_le`):**
   the sentence `δ_k := θ_k(⌈θ_k⌉)`, where `θ_k(x)` says "the instance of formula `x` at its own
   code has no proof of length `≤ k`", is a fixed point of `¬ Prf_T(⌈·⌉, k)` with size and proof
   length `poly(log k)`; `SubstSyntax.toSystem` packages it into a `PolyFinitisticSystem`.
2. **Unprovability of the diagonal sentence (`diag_not_provLe`):** `δ_k` has no proof of length
   at most `k`.
3. **Core step (`core_step`):** a proof of `Con_T(n)` of length `m` yields a proof of `δ_k` of
   length `m + ovh (bitLen n)` whenever `thr k ≤ n`, where `ovh` and `thr` are polynomials.
4. **Pudlák's lower bound (`pudlak_con_lower_bound`):** there are `C`, `d`, `N₀` with
   `n ≤ C * (m + 1) ^ d` for every proof of `Con_T(n)` of length `m` and every `n ≥ N₀`; that
   is, `T ⊬_{< (n / C) ^ (1 / d)} Con_T(n)`.
5. **Corollaries:** proofs of `Con_T(n)` are superpolynomial in `log n` and in the size of
   `Con_T(n)` (`con_proofs_superpolylog`, `pudlak_con_superpolynomial_in_sentence_size`), any
   extension proving `Con_T(n)` in length `poly(log n)` has a superpolynomial speed-up
   (`godel_pudlak_speedup_poly`), and `T` does not prove `∀x Con_T(x)`
   (`poly_second_incompleteness`).
6. **Recovery of the linear setting (`ofFinitistic`, `finitistic_pudlak_poly_lower_bound`,
   `reflProof_pudlak_poly_lower_bound`):** every
   `PNP.PudlakFinitisticConsistencyBounds.FinitisticProofSystem` is a `PolyFinitisticSystem`, so
   the polynomial bound applies, in particular to the concrete reflection calculus
   `reflProofSystem`.

## Scope

The derivability conditions, the substitution-evaluation principle of `SubstSyntax`, and the
consistency of `T` are hypotheses (fields of the structures); they are not derived here from a
concrete arithmetic such as `S¹₂`. The concrete instance `reflProofSystem` comes from
`PNP.PudlakFinitisticConsistencyBounds`, where its derivability conditions are proved.
-/

namespace PNP.PudlakFinitisticSecondIncompleteness

open PNP.PV1BoundedArithmetic (PolyBound bitLen bitLen_mono bitLen_le_iff_lt_two_pow)
open PNP.PudlakFinitisticConsistencyBounds (FinitisticProofSystem reflProofSystem)
open PNP.WilkieParisExpIndependence (smash_poly_lt_id_eventually)

/-! ## Section 1: Polynomial domination -/

/-- `f` is pointwise dominated by a polynomial envelope. -/
def PolyDom (f : Nat → Nat) : Prop :=
  ∃ P : PolyBound, ∀ x : Nat, f x ≤ P.eval x

/-- Constant functions are polynomially dominated. -/
theorem polyDom_const (c : Nat) : PolyDom (fun _ => c) :=
  ⟨PolyBound.const c, fun x => by rw [PolyBound.eval_const]; exact Nat.le_succ c⟩

/-- The identity is polynomially dominated. -/
theorem polyDom_id : PolyDom (fun x => x) :=
  ⟨PolyBound.id, fun x => by rw [PolyBound.eval_id]; exact Nat.le_succ x⟩

/-- Polynomial domination passes to pointwise smaller functions. -/
theorem PolyDom.of_le {f g : Nat → Nat} (hg : PolyDom g) (h : ∀ x, f x ≤ g x) : PolyDom f := by
  obtain ⟨P, hP⟩ := hg
  exact ⟨P, fun x => Nat.le_trans (h x) (hP x)⟩

/-- Polynomial domination is closed under sums. -/
theorem PolyDom.add {f g : Nat → Nat} (hf : PolyDom f) (hg : PolyDom g) :
    PolyDom (fun x => f x + g x) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P.add Q, fun x => Nat.le_trans (Nat.add_le_add (hP x) (hQ x)) (PolyBound.le_eval_add P Q x)⟩

/-- Polynomial domination is closed under products. -/
theorem PolyDom.mul {f g : Nat → Nat} (hf : PolyDom f) (hg : PolyDom g) :
    PolyDom (fun x => f x * g x) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P.mul Q, fun x => by rw [PolyBound.eval_mul]; exact Nat.mul_le_mul (hP x) (hQ x)⟩

/-- Polynomial domination is closed under post-composition with a polynomial envelope. -/
theorem PolyDom.comp_eval (Q : PolyBound) {f : Nat → Nat} (hf : PolyDom f) :
    PolyDom (fun x => Q.eval (f x)) := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨Q.comp P, fun x => Nat.le_trans (Q.eval_mono (hP x)) (PolyBound.le_eval_comp Q P x)⟩

private theorem nat_lt_two_pow : ∀ t : Nat, t < 2 ^ t
  | 0 => Nat.zero_lt_one
  | t + 1 => by
      have ih := nat_lt_two_pow t
      rw [Nat.pow_succ]
      omega

/-- The binary length of a number is at most the number. -/
theorem bitLen_le_self (x : Nat) : bitLen x ≤ x :=
  bitLen_le_iff_lt_two_pow.mpr (nat_lt_two_pow x)

/-- A polynomial envelope at `bitLen n` is at most its coefficient times `(bitLen n + 2) ^ deg`. -/
theorem eval_bitLen_le (p : PolyBound) (n : Nat) :
    p.eval (bitLen n) ≤ p.coeff * (bitLen n + 2) ^ p.deg :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)

/-! ## Section 2: Polynomial-overhead finitistic proof systems -/

/-- A consistent theory with length-bounded provability, binary-numeral provability sentences,
and Hilbert–Bernays–Löb derivability conditions with polynomial overheads. -/
structure PolyFinitisticBase where
  -- Formulas of the theory.
  Form : Type
  -- Symbol length of a formula.
  formLen : Form → Nat
  -- Falsum.
  bot : Form
  -- Negation.
  neg : Form → Form
  -- Implication.
  impl : Form → Form → Form
  -- Conjunction.
  conj : Form → Form → Form
  -- Internalized bounded provability `Prf_T(⌈φ⌉, k)` with `k` written in binary.
  prfSent : Form → Nat → Form
  -- Universal consistency `∀x, Con_T(x)`.
  allCon : Form
  -- `ProvLe φ m`: `φ` has a proof of length at most `m`.
  ProvLe : Form → Nat → Prop
  -- Monotonicity in the length budget.
  provLe_mono : ∀ {φ : Form} {m₁ m₂ : Nat}, m₁ ≤ m₂ → ProvLe φ m₁ → ProvLe φ m₂
  -- Consistency.
  consistent : ∀ m : Nat, ¬ ProvLe bot m
  -- Modus ponens.
  mp_le : ∀ {φ ψ : Form} {m₁ m₂ : Nat}, ProvLe (impl φ ψ) m₁ → ProvLe φ m₂ →
    ProvLe ψ (m₁ + m₂ + 1)
  -- Negation elimination.
  negElim_le : ∀ {φ : Form} {m₁ m₂ : Nat}, ProvLe (neg φ) m₁ → ProvLe φ m₂ →
    ProvLe bot (m₁ + m₂ + 1)
  -- Polynomial cost of the propositional combinators below, in the sizes of the formulas.
  Qp : PolyBound
  -- Left conjunction elimination.
  conjE1_le : ∀ {φ ψ : Form} {m : Nat}, ProvLe (conj φ ψ) m →
    ProvLe φ (m + Qp.eval (formLen φ + formLen ψ))
  -- Right conjunction elimination.
  conjE2_le : ∀ {φ ψ : Form} {m : Nat}, ProvLe (conj φ ψ) m →
    ProvLe ψ (m + Qp.eval (formLen φ + formLen ψ))
  -- Identity implication.
  idImp_le : ∀ φ : Form, ProvLe (impl φ φ) (Qp.eval (formLen φ))
  -- Weakening by an antecedent.
  constImp_le : ∀ {φ ψ : Form} {m : Nat}, ProvLe ψ m →
    ProvLe (impl φ ψ) (m + Qp.eval (formLen φ + formLen ψ))
  -- Transitivity of implication.
  syl_le : ∀ {φ ψ χ : Form} {m₁ m₂ : Nat}, ProvLe (impl φ ψ) m₁ → ProvLe (impl ψ χ) m₂ →
    ProvLe (impl φ χ) (m₁ + m₂ + Qp.eval (formLen φ + formLen ψ + formLen χ))
  -- Contraposition.
  contrapose_le : ∀ {φ ψ : Form} {m : Nat}, ProvLe (impl φ ψ) m →
    ProvLe (impl (neg ψ) (neg φ)) (m + Qp.eval (formLen φ + formLen ψ))
  -- Pairing of consequents under a common antecedent.
  pairImp_le : ∀ {φ ψ χ : Form} {m₁ m₂ : Nat}, ProvLe (impl φ ψ) m₁ → ProvLe (impl φ χ) m₂ →
    ProvLe (impl φ (conj ψ χ)) (m₁ + m₂ + Qp.eval (formLen φ + formLen ψ + formLen χ))
  -- Common linear multiplier for the sizes of compound formulas.
  cLen : Nat
  -- Size of a negation.
  neg_len : ∀ φ : Form, formLen (neg φ) ≤ cLen * (formLen φ + 1)
  -- Size of an implication.
  impl_len : ∀ φ ψ : Form, formLen (impl φ ψ) ≤ cLen * (formLen φ + formLen ψ + 1)
  -- Size of a conjunction.
  conj_len : ∀ φ ψ : Form, formLen (conj φ ψ) ≤ cLen * (formLen φ + formLen ψ + 1)
  -- Size of a provability sentence (efficient binary numerals).
  prfSent_len : ∀ (φ : Form) (k : Nat), formLen (prfSent φ k) ≤ cLen * (bitLen k + 1 + formLen φ)
  -- Polynomial cost of the internal derivability conditions.
  Qi : PolyBound
  -- Internal monotonicity of `Prf_T(⌈φ⌉, ·)`.
  prf_mono : ∀ (φ : Form) (k₁ k₂ : Nat), k₁ ≤ k₂ →
    ProvLe (impl (prfSent φ k₁) (prfSent φ k₂)) (Qi.eval (bitLen k₂ + formLen φ))
  -- Polynomial cost of external `Σ₁`-completeness.
  Qh : PolyBound
  -- External `Σ₁`-completeness: a proof of length `k` is provably a proof.
  hbl1 : ∀ {φ : Form} {k : Nat}, ProvLe φ k → ProvLe (prfSent φ k) (Qh.eval (k + formLen φ))
  -- Output index of internalized modus ponens.
  mpIdx : Nat → Nat
  -- Output index of internalized contradiction.
  contraIdx : Nat → Nat
  -- Output index of internalized provable provability.
  provIdx : Nat → Nat
  -- Polynomial envelope for the three index maps.
  Qidx : PolyBound
  -- `mpIdx` is inflationary.
  mpIdx_infl : ∀ x : Nat, x ≤ mpIdx x
  -- `contraIdx` is inflationary.
  contraIdx_infl : ∀ x : Nat, x ≤ contraIdx x
  -- `provIdx` is inflationary.
  provIdx_infl : ∀ x : Nat, x ≤ provIdx x
  -- `mpIdx` is polynomially bounded.
  mpIdx_le : ∀ x : Nat, mpIdx x ≤ Qidx.eval x
  -- `contraIdx` is polynomially bounded.
  contraIdx_le : ∀ x : Nat, contraIdx x ≤ Qidx.eval x
  -- `provIdx` is polynomially bounded.
  provIdx_le : ∀ x : Nat, provIdx x ≤ Qidx.eval x
  -- Internalized modus ponens.
  hbl2_mp : ∀ (φ ψ : Form) (k₁ k₂ : Nat),
    ProvLe (impl (conj (prfSent (impl φ ψ) k₁) (prfSent φ k₂)) (prfSent ψ (mpIdx (k₁ + k₂))))
      (Qi.eval (bitLen (k₁ + k₂) + formLen φ + formLen ψ))
  -- Internalized contradiction.
  hbl2_contra : ∀ (φ : Form) (k : Nat),
    ProvLe (impl (conj (prfSent φ k) (prfSent (neg φ) k)) (prfSent bot (contraIdx k)))
      (Qi.eval (bitLen k + formLen φ))
  -- Internalized provable provability.
  hbl3 : ∀ (φ : Form) (k : Nat),
    ProvLe (impl (prfSent φ k) (prfSent (prfSent φ k) (provIdx k))) (Qi.eval (bitLen k + formLen φ))
  -- Polynomial cost of instantiating `∀x, Con_T(x)` at a binary numeral.
  Qinst : PolyBound
  -- Instantiation of universal consistency.
  allCon_inst : ∀ m n : Nat, ProvLe allCon m →
    ProvLe (neg (prfSent bot n)) (m + Qinst.eval (bitLen n))

/-- A polynomial-overhead finitistic system: a base theory together with efficient diagonal
sentences `δ_k ↔ ¬ Prf_T(⌈δ_k⌉, k)`. -/
structure PolyFinitisticSystem extends PolyFinitisticBase where
  -- The diagonal sentences.
  diagSent : Nat → Form
  -- Polynomial envelope for the size and proof length of the diagonal sentences.
  Qd : PolyBound
  -- `δ_k` has size `poly(log k)`.
  diag_size : ∀ k : Nat, formLen (diagSent k) ≤ Qd.eval (bitLen k)
  -- `δ_k ↔ ¬ Prf_T(⌈δ_k⌉, k)` has a proof of length `poly(log k)`.
  diag_equiv : ∀ k : Nat,
    ProvLe (conj (impl (diagSent k) (neg (prfSent (diagSent k) k)))
      (impl (neg (prfSent (diagSent k) k)) (diagSent k))) (Qd.eval (bitLen k))

/-! ## Section 3: Size budgets -/

/-- One step of the size budget: a compound of formulas of size `≤ x` has size `≤ budStep c x`. -/
def budStep (c x : Nat) : Nat :=
  (c + 1) * (3 * x + 1)

/-- The size budget is inflationary. -/
theorem le_budStep (c x : Nat) : x ≤ budStep c x := by
  unfold budStep
  calc x ≤ 1 * (3 * x + 1) := by omega
    _ ≤ (c + 1) * (3 * x + 1) := Nat.mul_le_mul_right _ (by omega)

/-- The size budget is monotone. -/
theorem budStep_mono (c : Nat) {x y : Nat} (h : x ≤ y) : budStep c x ≤ budStep c y :=
  Nat.mul_le_mul_left _ (by omega)

/-- A linear size bound `c * a` with `a ≤ 3 * x + 1` fits under one budget step. -/
theorem le_budStep_of {c a x : Nat} (h : a ≤ 3 * x + 1) : c * a ≤ budStep c x :=
  Nat.mul_le_mul (Nat.le_succ c) h

/-- The `i`-fold iterate of `budStep c` starting from `x`. -/
def budIter (c x : Nat) : Nat → Nat
  | 0 => x
  | i + 1 => budStep c (budIter c x i)

namespace PolyFinitisticSystem

variable (S : PolyFinitisticSystem)

/-- The finitistic consistency sentence `Con_T(n) := ¬ Prf_T(⌈⊥⌉, n)`. -/
def conSent (n : Nat) : S.Form :=
  S.neg (S.prfSent S.bot n)

/-- The forward diagonal implication `δ_k → ¬ Prf_T(⌈δ_k⌉, k)`. -/
def fwdSent (k : Nat) : S.Form :=
  S.impl (S.diagSent k) (S.neg (S.prfSent (S.diagSent k) k))

/-- The backward diagonal implication `¬ Prf_T(⌈δ_k⌉, k) → δ_k`. -/
def bwdSent (k : Nat) : S.Form :=
  S.impl (S.neg (S.prfSent (S.diagSent k) k)) (S.diagSent k)

/-- The proof length of the extracted diagonal implications. -/
def dLen (k : Nat) : Nat :=
  S.Qd.eval (bitLen k) + S.Qp.eval (S.formLen (S.fwdSent k) + S.formLen (S.bwdSent k))

/-- The threshold `thr k`: the provability index of `⊥` produced from `Prf_T(⌈δ_k⌉, k)`. -/
def thr (k : Nat) : Nat :=
  S.contraIdx (S.mpIdx (S.dLen k + k) + S.provIdx k)

/-- A single envelope dominating every polynomial cost of the system. -/
def Qa : PolyBound :=
  S.Qp.max (S.Qi.max (S.Qh.max S.Qd))

/-- Base size budget at binary length `ℓ`. -/
def bud0 (ℓ : Nat) : Nat :=
  ℓ + 1 + S.formLen S.bot + S.Qd.eval ℓ

/-- Iterated size budget at binary length `ℓ`. -/
def bud (i ℓ : Nat) : Nat :=
  budIter S.cLen (S.bud0 ℓ) i

/-- Unfolding of the iterated budget. -/
theorem bud_succ (i ℓ : Nat) : S.bud (i + 1) ℓ = budStep S.cLen (S.bud i ℓ) := rfl

/-- The unit cost of one derivation step at binary length `ℓ`. -/
def unitCost (ℓ : Nat) : Nat :=
  S.Qa.eval (4 * S.bud 5 ℓ + 2 * S.Qa.eval (4 * S.bud 5 ℓ))

/-- The total overhead of deriving `δ_k` from `Con_T(n)`, as a function of `ℓ = bitLen n`. -/
def ovh (ℓ : Nat) : Nat :=
  19 * S.unitCost ℓ + 2

/-- The iterated budget is monotone in the number of steps. -/
theorem bud_mono_idx {i j : Nat} (h : i ≤ j) (ℓ : Nat) : S.bud i ℓ ≤ S.bud j ℓ := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (le_budStep _ _)

/-- The iterated budget is monotone in the binary length. -/
theorem bud_mono_len (i : Nat) {ℓ ℓ' : Nat} (h : ℓ ≤ ℓ') : S.bud i ℓ ≤ S.bud i ℓ' := by
  induction i with
  | zero =>
      show S.bud0 ℓ ≤ S.bud0 ℓ'
      have := S.Qd.eval_mono h
      unfold bud0
      omega
  | succ i ih => exact budStep_mono _ ih

/-- A linear size bound fits under the next budget level. -/
theorem le_bud_succ {a i ℓ : Nat} (h : a ≤ 3 * S.bud i ℓ + 1) : S.cLen * a ≤ S.bud (i + 1) ℓ :=
  le_budStep_of h

/-- The iterated budget is polynomially dominated. -/
theorem polyDom_bud (i : Nat) : PolyDom (S.bud i) := by
  induction i with
  | zero =>
      refine PolyDom.of_le ((polyDom_id.add (polyDom_const (1 + S.formLen S.bot))).add
        (polyDom_id.comp_eval S.Qd)) (fun ℓ => ?_)
      show S.bud0 ℓ ≤ ℓ + (1 + S.formLen S.bot) + S.Qd.eval ℓ
      unfold bud0
      omega
  | succ i ih =>
      exact PolyDom.of_le ((polyDom_const (S.cLen + 1)).mul
        (((polyDom_const 3).mul ih).add (polyDom_const 1))) (fun ℓ => Nat.le_refl _)

/-- Every component cost is dominated by `Qa`. -/
theorem le_Qa_p (y : Nat) : S.Qp.eval y ≤ S.Qa.eval y :=
  PolyBound.le_eval_max_left _ _ y

/-- `Qi` is dominated by `Qa`. -/
theorem le_Qa_i (y : Nat) : S.Qi.eval y ≤ S.Qa.eval y :=
  Nat.le_trans (PolyBound.le_eval_max_left _ _ y) (PolyBound.le_eval_max_right _ _ y)

/-- `Qh` is dominated by `Qa`. -/
theorem le_Qa_h (y : Nat) : S.Qh.eval y ≤ S.Qa.eval y :=
  Nat.le_trans (Nat.le_trans (PolyBound.le_eval_max_left _ _ y) (PolyBound.le_eval_max_right _ _ y))
    (PolyBound.le_eval_max_right _ _ y)

/-- `Qd` is dominated by `Qa`. -/
theorem le_Qa_d (y : Nat) : S.Qd.eval y ≤ S.Qa.eval y :=
  Nat.le_trans (Nat.le_trans (PolyBound.le_eval_max_right _ _ y) (PolyBound.le_eval_max_right _ _ y))
    (PolyBound.le_eval_max_right _ _ y)

/-- The overhead is polynomially dominated. -/
theorem polyDom_ovh : PolyDom S.ovh := by
  have hb : PolyDom (fun ℓ => 4 * S.bud 5 ℓ) := (polyDom_const 4).mul (S.polyDom_bud 5)
  have hT : PolyDom (fun ℓ => S.Qa.eval (4 * S.bud 5 ℓ)) := hb.comp_eval S.Qa
  have hU : PolyDom S.unitCost := (hb.add ((polyDom_const 2).mul hT)).comp_eval S.Qa
  exact ((polyDom_const 19).mul hU).add (polyDom_const 2)

/-- Sizes of the diagonal implications are within three budget steps. -/
theorem diag_lens_le (k ℓ : Nat) (hk : bitLen k ≤ ℓ) :
    S.formLen (S.fwdSent k) ≤ S.bud 3 ℓ ∧ S.formLen (S.bwdSent k) ≤ S.bud 3 ℓ := by
  have h0 : S.bud 0 ℓ = ℓ + 1 + S.formLen S.bot + S.Qd.eval ℓ := rfl
  have c01 : S.bud 0 ℓ ≤ S.bud 1 ℓ := S.bud_mono_idx (by omega) ℓ
  have c12 : S.bud 1 ℓ ≤ S.bud 2 ℓ := S.bud_mono_idx (by omega) ℓ
  have sδ : S.formLen (S.diagSent k) ≤ S.bud 0 ℓ := by
    have := S.diag_size k
    have := S.Qd.eval_mono hk
    omega
  have sP : S.formLen (S.prfSent (S.diagSent k) k) ≤ S.bud 1 ℓ :=
    Nat.le_trans (S.prfSent_len _ _) (S.le_bud_succ (i := 0) (by omega))
  have sNP : S.formLen (S.neg (S.prfSent (S.diagSent k) k)) ≤ S.bud 2 ℓ :=
    Nat.le_trans (S.neg_len _) (S.le_bud_succ (i := 1) (by omega))
  exact ⟨Nat.le_trans (S.impl_len _ _) (S.le_bud_succ (i := 2) (by omega)),
    Nat.le_trans (S.impl_len _ _) (S.le_bud_succ (i := 2) (by omega))⟩

/-- The threshold is polynomially dominated. -/
theorem polyDom_thr : PolyDom S.thr := by
  have hd : PolyDom (fun k => S.Qd.eval k + S.Qp.eval (2 * S.bud 3 k) + k) :=
    ((polyDom_id.comp_eval S.Qd).add (((polyDom_const 2).mul (S.polyDom_bud 3)).comp_eval S.Qp)).add
      polyDom_id
  have hg : PolyDom (fun k => S.Qidx.eval (S.Qidx.eval (S.Qd.eval k + S.Qp.eval (2 * S.bud 3 k) + k) +
      S.Qidx.eval k)) :=
    ((hd.comp_eval S.Qidx).add (polyDom_id.comp_eval S.Qidx)).comp_eval S.Qidx
  refine hg.of_le (fun k => ?_)
  have hbk := bitLen_le_self k
  obtain ⟨hf, hb⟩ := S.diag_lens_le k (bitLen k) (Nat.le_refl _)
  have hf' := S.bud_mono_len 3 hbk
  have hdl : S.dLen k + k ≤ S.Qd.eval k + S.Qp.eval (2 * S.bud 3 k) + k := by
    have h1 := S.Qd.eval_mono hbk
    have h2 : S.Qp.eval (S.formLen (S.fwdSent k) + S.formLen (S.bwdSent k)) ≤
        S.Qp.eval (2 * S.bud 3 k) := S.Qp.eval_mono (by omega)
    unfold dLen
    omega
  have hsum : S.mpIdx (S.dLen k + k) + S.provIdx k ≤
      S.Qidx.eval (S.Qd.eval k + S.Qp.eval (2 * S.bud 3 k) + k) + S.Qidx.eval k :=
    Nat.add_le_add (Nat.le_trans (S.mpIdx_le _) (S.Qidx.eval_mono hdl)) (S.provIdx_le k)
  exact Nat.le_trans (S.contraIdx_le _) (S.Qidx.eval_mono hsum)

/-! ## Section 4: The diagonal sentence is not provable in length `≤ k` -/

/-- **Unprovability of `δ_k` within length `k`:** a proof of `δ_k` of length `≤ k` would give,
via `Σ₁`-completeness, a proof of `Prf_T(⌈δ_k⌉, k)`, and via the diagonal equivalence a proof
of its negation, contradicting consistency. -/
theorem diag_not_provLe (k j : Nat) (hj : j ≤ k) : ¬ S.ProvLe (S.diagSent k) j := by
  intro h
  have hk := S.provLe_mono hj h
  have hP := S.hbl1 hk
  have hNP := S.mp_le (S.conjE1_le (S.diag_equiv k)) hk
  exact S.consistent _ (S.negElim_le hNP hP)

/-! ## Section 5: The core step `Con_T(n) ⊢ δ_k` -/

/-- **Core derivation:** for any sentence `δ` with the diagonal property at `k`, a proof of
`Con_T(n)` of length `m` yields a proof of `δ` of length `m + ovh (bitLen n)` as soon as the
provability index of `⊥` reached internally is at most `n`. -/
theorem core_derivation {δ : S.Form} {k e n m : Nat}
    (hsize : S.formLen δ ≤ S.Qd.eval (bitLen k))
    (hE : S.ProvLe (S.conj (S.impl δ (S.neg (S.prfSent δ k))) (S.impl (S.neg (S.prfSent δ k)) δ))
      (S.Qd.eval (bitLen k)))
    (he : e = S.Qd.eval (bitLen k) +
      S.Qp.eval (S.formLen (S.impl δ (S.neg (S.prfSent δ k))) +
        S.formLen (S.impl (S.neg (S.prfSent δ k)) δ)))
    (hthr : S.contraIdx (S.mpIdx (e + k) + S.provIdx k) ≤ n)
    (hCon : S.ProvLe (S.neg (S.prfSent S.bot n)) m) :
    S.ProvLe δ (m + S.ovh (bitLen n)) := by
  -- Instantiate every fact about formulas built from `δ` before abstracting them.
  have lP := S.prfSent_len δ k
  have lNP := S.neg_len (S.prfSent δ k)
  have lD₁ := S.impl_len δ (S.neg (S.prfSent δ k))
  have lD₂ := S.impl_len (S.neg (S.prfSent δ k)) δ
  have dFwd := S.conjE1_le hE
  have dBwd := S.conjE2_le hE
  rw [← he] at dFwd dBwd
  have mp2 := S.hbl2_mp δ (S.neg (S.prfSent δ k)) e k
  have h3 := S.hbl3 δ k
  have iK₁ := S.mpIdx_infl (e + k)
  have iK₂ := S.provIdx_infl k
  have hcontra := S.hbl2_contra (S.prfSent δ k) (S.mpIdx (e + k) + S.provIdx k)
  have iKb := S.contraIdx_infl (S.mpIdx (e + k) + S.provIdx k)
  generalize S.contraIdx (S.mpIdx (e + k) + S.provIdx k) = Kb at hthr hcontra iKb
  generalize S.mpIdx (e + k) = K₁ at mp2 iK₁ hcontra hthr iKb
  generalize S.provIdx k = K₂ at h3 iK₂ hcontra hthr iKb
  generalize S.impl δ (S.neg (S.prfSent δ k)) = D₁ at lD₁ dFwd mp2 he
  generalize hNPdef : S.neg (S.prfSent δ k) = NP at lNP lD₁ lD₂ mp2 hcontra dBwd he
  generalize S.prfSent δ k = P at lP lNP mp2 h3 hcontra hNPdef
  -- Binary lengths of all indices are bounded by `ℓ = bitLen n`.
  have bl : ∀ x, x ≤ n → bitLen x ≤ bitLen n := fun x hx => bitLen_mono hx
  have hbk := bl k (by omega)
  have hbe := bl e (by omega)
  have hbek := bl (e + k) (by omega)
  have hbK := bl (K₁ + K₂) (by omega)
  have hbK₁ := bl K₁ (by omega)
  have hbK₂ := bl K₂ (by omega)
  have hbKb := bl Kb hthr
  -- Formula sizes, stage by stage.
  have h0 : S.bud 0 (bitLen n) = bitLen n + 1 + S.formLen S.bot + S.Qd.eval (bitLen n) := rfl
  have c01 : S.bud 0 (bitLen n) ≤ S.bud 1 (bitLen n) :=
    S.bud_mono_idx (by omega) (bitLen n)
  have c12 : S.bud 1 (bitLen n) ≤ S.bud 2 (bitLen n) :=
    S.bud_mono_idx (by omega) (bitLen n)
  have c23 : S.bud 2 (bitLen n) ≤ S.bud 3 (bitLen n) :=
    S.bud_mono_idx (by omega) (bitLen n)
  have c34 : S.bud 3 (bitLen n) ≤ S.bud 4 (bitLen n) :=
    S.bud_mono_idx (by omega) (bitLen n)
  have c45 : S.bud 4 (bitLen n) ≤ S.bud 5 (bitLen n) :=
    S.bud_mono_idx (by omega) (bitLen n)
  have sδ : S.formLen δ ≤ S.bud 0 (bitLen n) := by
    have := S.Qd.eval_mono hbk
    omega
  have sP : S.formLen P ≤ S.bud 1 (bitLen n) :=
    Nat.le_trans lP (S.le_bud_succ (i := 0) (by omega))
  have sNP : S.formLen NP ≤ S.bud 2 (bitLen n) :=
    Nat.le_trans lNP (S.le_bud_succ (i := 1) (by omega))
  have sD₁ : S.formLen D₁ ≤ S.bud 3 (bitLen n) :=
    Nat.le_trans lD₁ (S.le_bud_succ (i := 2) (by omega))
  have sD₂ : S.formLen (S.impl NP δ) ≤ S.bud 3 (bitLen n) :=
    Nat.le_trans lD₂ (S.le_bud_succ (i := 2) (by omega))
  have sPD : S.formLen (S.prfSent D₁ e) ≤ S.bud 4 (bitLen n) :=
    Nat.le_trans (S.prfSent_len _ _) (S.le_bud_succ (i := 3) (by omega))
  have sC₁ : S.formLen (S.conj (S.prfSent D₁ e) P) ≤ S.bud 5 (bitLen n) :=
    Nat.le_trans (S.conj_len _ _) (S.le_bud_succ (i := 4) (by omega))
  have sPN₁ : S.formLen (S.prfSent NP K₁) ≤ S.bud 3 (bitLen n) :=
    Nat.le_trans (S.prfSent_len _ _) (S.le_bud_succ (i := 2) (by omega))
  have sPNK : S.formLen (S.prfSent NP (K₁ + K₂)) ≤ S.bud 3 (bitLen n) :=
    Nat.le_trans (S.prfSent_len _ _) (S.le_bud_succ (i := 2) (by omega))
  have sPP₂ : S.formLen (S.prfSent P K₂) ≤ S.bud 2 (bitLen n) :=
    Nat.le_trans (S.prfSent_len _ _) (S.le_bud_succ (i := 1) (by omega))
  have sPPK : S.formLen (S.prfSent P (K₁ + K₂)) ≤ S.bud 2 (bitLen n) :=
    Nat.le_trans (S.prfSent_len _ _) (S.le_bud_succ (i := 1) (by omega))
  have sC₂ : S.formLen (S.conj (S.prfSent P (K₁ + K₂)) (S.prfSent NP (K₁ + K₂))) ≤
      S.bud 4 (bitLen n) :=
    Nat.le_trans (S.conj_len _ _) (S.le_bud_succ (i := 3) (by omega))
  have sPB : S.formLen (S.prfSent S.bot Kb) ≤ S.bud 1 (bitLen n) :=
    Nat.le_trans (S.prfSent_len _ _) (S.le_bud_succ (i := 0) (by omega))
  have sPBn : S.formLen (S.prfSent S.bot n) ≤ S.bud 1 (bitLen n) :=
    Nat.le_trans (S.prfSent_len _ _) (S.le_bud_succ (i := 0) (by omega))
  -- Every polynomial cost is at most the unit cost `U`.
  have hU : S.unitCost (bitLen n) = S.Qa.eval (4 * S.bud 5 (bitLen n) +
      2 * S.Qa.eval (4 * S.bud 5 (bitLen n))) := rfl
  have qT : ∀ {Q : PolyBound}, (∀ y, Q.eval y ≤ S.Qa.eval y) → ∀ x, x ≤ 4 * S.bud 5 (bitLen n) →
      Q.eval x ≤ S.Qa.eval (4 * S.bud 5 (bitLen n)) :=
    fun hle x hx => Nat.le_trans (hle x) (S.Qa.eval_mono hx)
  have qU : ∀ {Q : PolyBound}, (∀ y, Q.eval y ≤ S.Qa.eval y) → ∀ x,
      x ≤ 4 * S.bud 5 (bitLen n) + 2 * S.Qa.eval (4 * S.bud 5 (bitLen n)) →
      Q.eval x ≤ S.unitCost (bitLen n) :=
    fun hle x hx => hU ▸ Nat.le_trans (hle x) (S.Qa.eval_mono hx)
  have hTU : S.Qa.eval (4 * S.bud 5 (bitLen n)) ≤ S.unitCost (bitLen n) :=
    hU ▸ S.Qa.eval_mono (by omega)
  have he_le : e ≤ 2 * S.Qa.eval (4 * S.bud 5 (bitLen n)) := by
    have q1 := qT S.le_Qa_d (bitLen k) (by omega)
    have q2 := qT S.le_Qa_p (S.formLen D₁ + S.formLen (S.impl NP δ)) (by omega)
    omega
  -- `P → Prf_T(⌈¬P⌉, K₁)` from the internalized forward diagonal implication.
  have pF := S.hbl1 dFwd
  have q₁ := qU S.le_Qa_h (e + S.formLen D₁) (by omega)
  have c1 := S.constImp_le (φ := P) pF
  have q₂ := qU S.le_Qa_p (S.formLen P + S.formLen (S.prfSent D₁ e)) (by omega)
  have idP := S.idImp_le P
  have q₃ := qU S.le_Qa_p (S.formLen P) (by omega)
  have pair1 := S.pairImp_le c1 idP
  have q₄ := qU S.le_Qa_p (S.formLen P + S.formLen (S.prfSent D₁ e) + S.formLen P) (by omega)
  have q₅ := qU S.le_Qa_i (bitLen (e + k) + S.formLen δ + S.formLen NP) (by omega)
  have toNP₁ := S.syl_le pair1 mp2
  have q₆ := qU S.le_Qa_p (S.formLen P + S.formLen (S.conj (S.prfSent D₁ e) P) +
    S.formLen (S.prfSent NP K₁)) (by omega)
  have toNP₁' : S.ProvLe (S.impl P (S.prfSent NP K₁)) (6 * S.unitCost (bitLen n)) :=
    S.provLe_mono (by omega) toNP₁
  -- Raise both provability indices to `K = K₁ + K₂`.
  have mono₁ := S.prf_mono NP K₁ (K₁ + K₂) (Nat.le_add_right _ _)
  have q₇ := qU S.le_Qa_i (bitLen (K₁ + K₂) + S.formLen NP) (by omega)
  have toNPK := S.syl_le toNP₁' mono₁
  have q₈ := qU S.le_Qa_p (S.formLen P + S.formLen (S.prfSent NP K₁) +
    S.formLen (S.prfSent NP (K₁ + K₂))) (by omega)
  have toNPK' : S.ProvLe (S.impl P (S.prfSent NP (K₁ + K₂))) (8 * S.unitCost (bitLen n)) :=
    S.provLe_mono (by omega) toNPK
  have q₉ := qU S.le_Qa_i (bitLen k + S.formLen δ) (by omega)
  have mono₂ := S.prf_mono P K₂ (K₁ + K₂) (Nat.le_add_left _ _)
  have q₁₀ := qU S.le_Qa_i (bitLen (K₁ + K₂) + S.formLen P) (by omega)
  have toPK := S.syl_le h3 mono₂
  have q₁₁ := qU S.le_Qa_p (S.formLen P + S.formLen (S.prfSent P K₂) +
    S.formLen (S.prfSent P (K₁ + K₂))) (by omega)
  have toPK' : S.ProvLe (S.impl P (S.prfSent P (K₁ + K₂))) (3 * S.unitCost (bitLen n)) :=
    S.provLe_mono (by omega) toPK
  -- `P → Prf_T(⌈⊥⌉, Kb)` by internalized contradiction.
  have pair2 := S.pairImp_le toPK' toNPK'
  have q₁₂ := qU S.le_Qa_p (S.formLen P + S.formLen (S.prfSent P (K₁ + K₂)) +
    S.formLen (S.prfSent NP (K₁ + K₂))) (by omega)
  have pair2' : S.ProvLe (S.impl P (S.conj (S.prfSent P (K₁ + K₂)) (S.prfSent NP (K₁ + K₂))))
      (12 * S.unitCost (bitLen n)) :=
    S.provLe_mono (by omega) pair2
  have toBot := S.syl_le pair2' hcontra
  have q₁₄ := qU S.le_Qa_p (S.formLen P +
    S.formLen (S.conj (S.prfSent P (K₁ + K₂)) (S.prfSent NP (K₁ + K₂))) +
    S.formLen (S.prfSent S.bot Kb)) (by omega)
  have toBot' : S.ProvLe (S.impl P (S.prfSent S.bot Kb)) (14 * S.unitCost (bitLen n)) :=
    S.provLe_mono (by omega) toBot
  -- Lower the index of `⊥` to `n`, contrapose, and discharge with `Con_T(n)`.
  have mono₃ := S.prf_mono S.bot Kb n hthr
  have q₁₅ := qU S.le_Qa_i (bitLen n + S.formLen S.bot) (by omega)
  have toBotN := S.syl_le toBot' mono₃
  have q₁₆ := qU S.le_Qa_p (S.formLen P + S.formLen (S.prfSent S.bot Kb) +
    S.formLen (S.prfSent S.bot n)) (by omega)
  have toBotN' : S.ProvLe (S.impl P (S.prfSent S.bot n)) (16 * S.unitCost (bitLen n)) :=
    S.provLe_mono (by omega) toBotN
  have cp := S.contrapose_le toBotN'
  have q₁₇ := qU S.le_Qa_p (S.formLen P + S.formLen (S.prfSent S.bot n)) (by omega)
  have nP := S.mp_le cp hCon
  rw [hNPdef] at nP
  have d := S.mp_le dBwd nP
  show S.ProvLe δ (m + (19 * S.unitCost (bitLen n) + 2))
  exact S.provLe_mono (by omega) d

/-- **Core step:** a proof of `Con_T(n)` of length `m` yields a proof of `δ_k` of length
`m + ovh (bitLen n)` whenever `thr k ≤ n`. -/
theorem core_step (k n m : Nat) (hthr : S.thr k ≤ n) (hCon : S.ProvLe (S.conSent n) m) :
    S.ProvLe (S.diagSent k) (m + S.ovh (bitLen n)) :=
  S.core_derivation (S.diag_size k) (S.diag_equiv k) rfl hthr hCon

/-- A proof of `Con_T(n)` of length `m` forces `k < m + ovh (bitLen n)` whenever `thr k ≤ n`. -/
theorem con_proof_forces (k n m : Nat) (hthr : S.thr k ≤ n) (hCon : S.ProvLe (S.conSent n) m) :
    k < m + S.ovh (bitLen n) := by
  refine Nat.lt_of_not_le fun h => ?_
  exact S.diag_not_provLe k _ h (S.core_step k n m hthr hCon)

/-- **Threshold form of Pudlák's bound:** every proof of `Con_T(n)` of length `m` satisfies
`n < thr (m + ovh (bitLen n))`. -/
theorem pudlak_threshold (n m : Nat) (hCon : S.ProvLe (S.conSent n) m) :
    n < S.thr (m + S.ovh (bitLen n)) := by
  refine Nat.lt_of_not_le fun h => ?_
  exact Nat.lt_irrefl _ (S.con_proof_forces _ n m h hCon)

/-! ## Section 6: Pudlák's `n ^ ε` lower bound and its corollaries -/

/-- **Pudlák's finitistic second incompleteness theorem (`n ^ ε` form):** there are constants
`C`, `d`, `N₀` such that every proof of `Con_T(n)` of length `m` with `n ≥ N₀` satisfies
`n ≤ C * (m + 1) ^ d`. -/
theorem pudlak_con_lower_bound :
    ∃ C d N₀ : Nat, ∀ n m : Nat, N₀ ≤ n → S.ProvLe (S.conSent n) m → n ≤ C * (m + 1) ^ d := by
  obtain ⟨Pt, hPt⟩ := S.polyDom_thr
  obtain ⟨Po, hPo⟩ := S.polyDom_ovh
  obtain ⟨N₀, hN₀⟩ := smash_poly_lt_id_eventually (Pt.coeff * (3 * Po.coeff) ^ Pt.deg)
    (Po.deg * Pt.deg)
  refine ⟨Pt.coeff * 2 ^ Pt.deg, Pt.deg, N₀, fun n m hn hCon => ?_⟩
  have h1 : n < Pt.eval (m + Po.eval (bitLen n)) :=
    Nat.lt_of_lt_of_le (S.pudlak_threshold n m hCon)
      (Nat.le_trans (hPt _) (Pt.eval_mono (Nat.add_le_add_left (hPo _) m)))
  have hp1 := Po.eval_pos (bitLen n)
  rcases Nat.lt_or_ge (Po.eval (bitLen n)) m with hm | hm
  · have hb : m + Po.eval (bitLen n) + 1 ≤ 2 * (m + 1) := by omega
    have h2 : Pt.eval (m + Po.eval (bitLen n)) ≤ Pt.coeff * 2 ^ Pt.deg * (m + 1) ^ Pt.deg := by
      unfold PolyBound.eval
      rw [Nat.mul_assoc, ← Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    omega
  · exfalso
    have hb : m + Po.eval (bitLen n) + 1 ≤ 3 * Po.coeff * (bitLen n + 2) ^ Po.deg := by
      have := eval_bitLen_le Po n
      rw [Nat.mul_assoc]
      omega
    have h2 : Pt.eval (m + Po.eval (bitLen n)) ≤
        Pt.coeff * (3 * Po.coeff) ^ Pt.deg * (bitLen n + 2) ^ (Po.deg * Pt.deg) := by
      unfold PolyBound.eval
      rw [Nat.mul_assoc, Nat.pow_mul, ← Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    have h3 := hN₀ n hn
    omega

/-- **Superpolylogarithmic proof lengths:** for every polynomial `p`, eventually every proof of
`Con_T(n)` is longer than `p (bitLen n)`. -/
theorem con_proofs_superpolylog (p : PolyBound) :
    ∃ N₀ : Nat, ∀ n m : Nat, N₀ ≤ n → S.ProvLe (S.conSent n) m → p.eval (bitLen n) < m := by
  obtain ⟨C, d, N₁, hLB⟩ := S.pudlak_con_lower_bound
  obtain ⟨N₂, hN₂⟩ := smash_poly_lt_id_eventually (C * (2 * p.coeff) ^ d) (p.deg * d)
  refine ⟨Nat.max N₁ N₂, fun n m hn hCon => Nat.lt_of_not_le fun hm => ?_⟩
  have h1 := hLB n m (Nat.le_trans (Nat.le_max_left _ _) hn) hCon
  have hb : m + 1 ≤ 2 * p.coeff * (bitLen n + 2) ^ p.deg := by
    have := eval_bitLen_le p n
    have := p.eval_pos (bitLen n)
    rw [Nat.mul_assoc]
    omega
  have h2 : C * (m + 1) ^ d ≤ C * (2 * p.coeff) ^ d * (bitLen n + 2) ^ (p.deg * d) := by
    rw [Nat.mul_assoc, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
  have h3 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  omega

/-- The consistency sentence `Con_T(n)` has size polynomial in `bitLen n`. -/
theorem conSent_len_le (n : Nat) :
    S.formLen (S.conSent n) ≤ (S.cLen * (S.cLen + 1) * (S.formLen S.bot + 2) + 1) * (bitLen n + 1) := by
  have h1 := S.neg_len (S.prfSent S.bot n)
  have h2 := S.prfSent_len S.bot n
  have h3 : bitLen n + 1 + S.formLen S.bot ≤ (S.formLen S.bot + 1) * (bitLen n + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    have : S.formLen S.bot ≤ S.formLen S.bot * (bitLen n + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have h4 : S.formLen (S.prfSent S.bot n) + 1 ≤
      ((S.cLen + 1) * (S.formLen S.bot + 2)) * (bitLen n + 1) := by
    have h5 : S.cLen * (bitLen n + 1 + S.formLen S.bot) ≤
        S.cLen * ((S.formLen S.bot + 1) * (bitLen n + 1)) := Nat.mul_le_mul_left _ h3
    have h6 : S.cLen * ((S.formLen S.bot + 1) * (bitLen n + 1)) + 1 ≤
        ((S.cLen + 1) * (S.formLen S.bot + 2)) * (bitLen n + 1) := by
      rw [← Nat.mul_assoc]
      have h7 : S.cLen * (S.formLen S.bot + 1) + 1 ≤ (S.cLen + 1) * (S.formLen S.bot + 2) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        omega
      have h8 := Nat.mul_le_mul_right (bitLen n + 1) h7
      rw [Nat.add_mul, Nat.one_mul] at h8
      omega
    omega
  have h9 : S.cLen * (S.formLen (S.prfSent S.bot n) + 1) ≤
      S.cLen * (((S.cLen + 1) * (S.formLen S.bot + 2)) * (bitLen n + 1)) :=
    Nat.mul_le_mul_left _ h4
  have h10 : S.cLen * (((S.cLen + 1) * (S.formLen S.bot + 2)) * (bitLen n + 1)) ≤
      (S.cLen * (S.cLen + 1) * (S.formLen S.bot + 2) + 1) * (bitLen n + 1) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  exact Nat.le_trans h1 (Nat.le_trans h9 h10)

/-- **Pudlák:** proofs of `Con_T(n)` are superpolynomial in the size of `Con_T(n)`. -/
theorem pudlak_con_superpolynomial_in_sentence_size (p : PolyBound) :
    ∃ N₀ : Nat, ∀ n m : Nat, N₀ ≤ n → S.ProvLe (S.conSent n) m →
      p.eval (S.formLen (S.conSent n)) < m := by
  let A := S.cLen * (S.cLen + 1) * (S.formLen S.bot + 2) + 1
  let q : PolyBound := ⟨A, 1, by omega⟩
  obtain ⟨N₀, hN₀⟩ := S.con_proofs_superpolylog (p.comp q)
  refine ⟨N₀, fun n m hn hCon => Nat.lt_of_le_of_lt ?_ (hN₀ n m hn hCon)⟩
  have hq : S.formLen (S.conSent n) ≤ q.eval (bitLen n) := by
    show _ ≤ A * (bitLen n + 1) ^ 1
    rw [Nat.pow_one]
    exact S.conSent_len_le n
  exact Nat.le_trans (p.eval_mono hq) (PolyBound.le_eval_comp p q _)

/-- **Gödel–Pudlák speed-up with polynomial overheads:** if an extension proves every `Con_T(n)`
in length `Qe (bitLen n)`, then for every polynomial `p` some `Con_T(n)` has a short proof in
the extension while every `T`-proof of it is longer than `p` applied to that short length. -/
theorem godel_pudlak_speedup_poly (ProvExt : S.Form → Nat → Prop) (Qe : PolyBound)
    (hExt : ∀ n : Nat, ProvExt (S.conSent n) (Qe.eval (bitLen n))) (p : PolyBound) :
    ∃ n : Nat, ProvExt (S.conSent n) (Qe.eval (bitLen n)) ∧
      ∀ m : Nat, S.ProvLe (S.conSent n) m → p.eval (Qe.eval (bitLen n)) < m := by
  obtain ⟨N₀, hN₀⟩ := S.con_proofs_superpolylog (p.comp Qe)
  exact ⟨N₀, hExt N₀, fun m hm =>
    Nat.lt_of_le_of_lt (PolyBound.le_eval_comp p Qe _) (hN₀ N₀ m (Nat.le_refl _) hm)⟩

/-- **Second incompleteness from the finitistic bound:** a polynomial-overhead finitistic system
does not prove its universal consistency statement `∀x, Con_T(x)` in any length. -/
theorem poly_second_incompleteness (L : Nat) : ¬ S.ProvLe S.allCon L := by
  intro h
  obtain ⟨C, d, N₀, hLB⟩ := S.pudlak_con_lower_bound
  let c := C * (L + S.Qinst.coeff + 1) ^ d
  obtain ⟨N₁, hN₁⟩ := smash_poly_lt_id_eventually c (S.Qinst.deg * d)
  let n := Nat.max N₀ N₁
  have hCon : S.ProvLe (S.conSent n) (L + S.Qinst.eval (bitLen n)) := S.allCon_inst L n h
  have h1 := hLB n _ (Nat.le_max_left _ _) hCon
  have hX : 1 ≤ (bitLen n + 2) ^ S.Qinst.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hb : L + S.Qinst.eval (bitLen n) + 1 ≤ (L + S.Qinst.coeff + 1) * (bitLen n + 2) ^ S.Qinst.deg := by
    have := eval_bitLen_le S.Qinst n
    have hL : L + 1 ≤ (L + 1) * (bitLen n + 2) ^ S.Qinst.deg :=
      Nat.le_mul_of_pos_right _ hX
    rw [Nat.add_mul, Nat.add_mul]
    rw [Nat.add_mul, Nat.one_mul] at hL
    omega
  have h2 : C * (L + S.Qinst.eval (bitLen n) + 1) ^ d ≤ c * (bitLen n + 2) ^ (S.Qinst.deg * d) := by
    show _ ≤ C * (L + S.Qinst.coeff + 1) ^ d * (bitLen n + 2) ^ (S.Qinst.deg * d)
    rw [Nat.mul_assoc, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
  have h3 := hN₁ n (Nat.le_max_right _ _)
  omega

end PolyFinitisticSystem

/-! ## Section 7: The constructive finitistic diagonal lemma -/

/-- Gödel-numeral substitution data over a base theory: one-variable formulas `ψ(x)`,
instantiation `inst ψ e` by the binary numeral of `e`, codes of linear bit length, the formulas
`prfSub k` expressing `x ↦ ¬ Prf_T(⌈sub(x, x)⌉, k)`, and the provable substitution-evaluation
principle identifying `prfSub k` at the code of `ψ` with `¬ Prf_T(⌈ψ(⌈ψ⌉)⌉, k)`. -/
structure SubstSyntax (B : PolyFinitisticBase) where
  -- One-variable formulas.
  Form1 : Type
  -- Size of a one-variable formula.
  formLen1 : Form1 → Nat
  -- Instantiation of the free variable by a binary numeral.
  inst : Form1 → Nat → B.Form
  -- Gödel code of a one-variable formula.
  code1 : Form1 → Nat
  -- Size multiplier for instantiation.
  cInst : Nat
  -- Instantiation adds the size of a binary numeral.
  inst_len : ∀ (ψ : Form1) (e : Nat), B.formLen (inst ψ e) ≤ cInst * (formLen1 ψ + bitLen e + 1)
  -- Bit-length multiplier for codes.
  cCode : Nat
  -- Codes have linear bit length.
  code_bitLen : ∀ ψ : Form1, bitLen (code1 ψ) ≤ cCode * (formLen1 ψ + 1)
  -- The formula `x ↦ ¬ Prf_T(⌈sub(x, x)⌉, k)`.
  prfSub : Nat → Form1
  -- Polynomial envelope for the substitution formulas and the evaluation proofs.
  Qsub : PolyBound
  -- `prfSub k` has size `poly(log k)`.
  prfSub_len : ∀ k : Nat, formLen1 (prfSub k) ≤ Qsub.eval (bitLen k)
  -- Provable evaluation of the substitution function at the code of `ψ`.
  sub_eval : ∀ (ψ : Form1) (k : Nat),
    B.ProvLe (B.conj (B.impl (inst (prfSub k) (code1 ψ)) (B.neg (B.prfSent (inst ψ (code1 ψ)) k)))
      (B.impl (B.neg (B.prfSent (inst ψ (code1 ψ)) k)) (inst (prfSub k) (code1 ψ))))
      (Qsub.eval (formLen1 ψ + bitLen k))

namespace SubstSyntax

variable {B : PolyFinitisticBase} (G : SubstSyntax B)

/-- The diagonal sentence `δ_k := θ_k(⌈θ_k⌉)` with `θ_k = prfSub k`. -/
def diag (k : Nat) : B.Form :=
  G.inst (G.prfSub k) (G.code1 (G.prfSub k))

/-- The envelope bounding the size and proof length of the diagonal sentences. -/
def diagQ : PolyBound :=
  ((PolyBound.const (2 * (G.cInst + 1) * (G.cCode + 1))).mul G.Qsub).max
    (G.Qsub.comp (G.Qsub.add PolyBound.id))

/-- **Size of the diagonal sentence:** `|δ_k| ≤ diagQ (bitLen k)`, i.e. `poly(log k)`. -/
theorem diag_size_le (k : Nat) : B.formLen (G.diag k) ≤ G.diagQ.eval (bitLen k) := by
  have hF := G.prfSub_len k
  have hc := G.code_bitLen (G.prfSub k)
  have hpos := G.Qsub.eval_pos (bitLen k)
  have h1 : G.formLen1 (G.prfSub k) + bitLen (G.code1 (G.prfSub k)) + 1 ≤
      (G.cCode + 1) * (G.formLen1 (G.prfSub k) + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 : G.formLen1 (G.prfSub k) + 1 ≤ 2 * G.Qsub.eval (bitLen k) := by omega
  have h3 : B.formLen (G.diag k) ≤ (G.cInst + 1) * ((G.cCode + 1) * (2 * G.Qsub.eval (bitLen k))) :=
    Nat.le_trans (G.inst_len _ _)
      (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_trans h1 (Nat.mul_le_mul_left _ h2)))
  have h4 : (G.cInst + 1) * ((G.cCode + 1) * (2 * G.Qsub.eval (bitLen k))) ≤
      ((PolyBound.const (2 * (G.cInst + 1) * (G.cCode + 1))).mul G.Qsub).eval (bitLen k) := by
    rw [PolyBound.eval_mul, PolyBound.eval_const]
    have heq : (G.cInst + 1) * ((G.cCode + 1) * (2 * G.Qsub.eval (bitLen k))) =
        2 * (G.cInst + 1) * (G.cCode + 1) * G.Qsub.eval (bitLen k) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [heq]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  exact Nat.le_trans h3 (Nat.le_trans h4 (PolyBound.le_eval_max_left _ _ _))

/-- **Finitistic diagonal lemma:** `δ_k ↔ ¬ Prf_T(⌈δ_k⌉, k)` has a proof of length
`diagQ (bitLen k)`, obtained by evaluating the substitution function at the code of `θ_k`. -/
theorem diag_fixed_point (k : Nat) :
    B.ProvLe (B.conj (B.impl (G.diag k) (B.neg (B.prfSent (G.diag k) k)))
      (B.impl (B.neg (B.prfSent (G.diag k) k)) (G.diag k))) (G.diagQ.eval (bitLen k)) := by
  refine B.provLe_mono ?_ (G.sub_eval (G.prfSub k) k)
  have h1 : G.formLen1 (G.prfSub k) + bitLen k ≤ (G.Qsub.add PolyBound.id).eval (bitLen k) := by
    have := PolyBound.le_eval_add G.Qsub PolyBound.id (bitLen k)
    rw [PolyBound.eval_id] at this
    have := G.prfSub_len k
    omega
  exact Nat.le_trans (G.Qsub.eval_mono h1)
    (Nat.le_trans (PolyBound.le_eval_comp _ _ _) (PolyBound.le_eval_max_right _ _ _))

/-- The polynomial-overhead finitistic system obtained from substitution data by the diagonal
lemma. -/
def toSystem : PolyFinitisticSystem where
  toPolyFinitisticBase := B
  diagSent := G.diag
  Qd := G.diagQ
  diag_size := G.diag_size_le
  diag_equiv := G.diag_fixed_point

include G in
/-- **Pudlák's lower bound for theories with Gödel-numeral substitution:** every consistent base
theory with substitution data satisfies the `n ^ ε` lower bound for `Con_T(n)`. -/
theorem pudlak_con_lower_bound_of_subst :
    ∃ C d N₀ : Nat, ∀ n m : Nat, N₀ ≤ n → B.ProvLe (B.neg (B.prfSent B.bot n)) m →
      n ≤ C * (m + 1) ^ d :=
  PolyFinitisticSystem.pudlak_con_lower_bound G.toSystem

end SubstSyntax

/-! ## Section 8: Recovering the linear-overhead framework -/

/-- The linear envelope `x ↦ (c + 1) * (x + 1)`. -/
def linPB (c : Nat) : PolyBound :=
  ⟨c + 1, 1, by omega⟩

/-- Evaluation of the linear envelope. -/
theorem linPB_eval (c x : Nat) : (linPB c).eval x = (c + 1) * (x + 1) := by
  simp only [linPB, PolyBound.eval, Nat.pow_one]

/-- A linear cost `a * y` with `a ≤ c` and `y ≤ x + 1` is below `linPB c` at `x`. -/
theorem mul_le_linPB {a c x y : Nat} (hc : a ≤ c) (hy : y ≤ x + 1) : a * y ≤ (linPB c).eval x := by
  rw [linPB_eval]
  exact Nat.mul_le_mul (Nat.le_succ_of_le hc) hy

/-- An affine cost `a * x + b` with `a + b ≤ c` is below `linPB c` at `x + f`. -/
theorem affine_le_linPB {a b c x f : Nat} (hc : a + b ≤ c) : a * x + b ≤ (linPB c).eval (x + f) := by
  rw [linPB_eval]
  have h1 : a * x ≤ a * (x + f + 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : b ≤ b * (x + f + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h3 : a * (x + f + 1) + b * (x + f + 1) ≤ (c + 1) * (x + f + 1) := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- An affine index map with positive slope is inflationary. -/
theorem le_affine {a b : Nat} (ha : 1 ≤ a) (x : Nat) : x ≤ a * x + b := by
  have : 1 * x ≤ a * x := Nat.mul_le_mul_right _ ha
  omega

/-- Every linear-overhead `FinitisticProofSystem` is a polynomial-overhead system. -/
def ofFinitistic (S : FinitisticProofSystem) : PolyFinitisticSystem where
  Form := S.Form
  formLen := S.formLen
  bot := S.bot
  neg := S.neg
  impl := S.impl
  conj := S.conj
  prfSent := S.prfSent
  allCon := S.allCon
  ProvLe := S.ProvLe
  provLe_mono := S.provLe_mono
  consistent := S.consistent
  mp_le := S.mp_le
  negElim_le := S.negElim_le
  Qp := linPB S.cProp
  conjE1_le := fun h => S.provLe_mono
    (Nat.add_le_add_left (mul_le_linPB (Nat.le_refl _) (Nat.le_refl _)) _) (S.conjE1_le h)
  conjE2_le := fun h => S.provLe_mono
    (Nat.add_le_add_left (mul_le_linPB (Nat.le_refl _) (Nat.le_refl _)) _) (S.conjE2_le h)
  idImp_le := fun φ => S.provLe_mono (mul_le_linPB (Nat.le_refl _) (Nat.le_refl _)) (S.idImp_le φ)
  constImp_le := fun h => S.provLe_mono
    (Nat.add_le_add_left (mul_le_linPB (Nat.le_refl _) (Nat.le_refl _)) _) (S.constImp_le h)
  syl_le := fun h₁ h₂ => S.provLe_mono
    (Nat.add_le_add_left (mul_le_linPB (Nat.le_refl _) (Nat.le_refl _)) _) (S.syl_le h₁ h₂)
  contrapose_le := fun h => S.provLe_mono
    (Nat.add_le_add_left (mul_le_linPB (Nat.le_refl _) (Nat.le_refl _)) _) (S.contrapose_le h)
  pairImp_le := fun h₁ h₂ => S.provLe_mono
    (Nat.add_le_add_left (mul_le_linPB (Nat.le_refl _) (Nat.le_refl _)) _) (S.pairImp_le h₁ h₂)
  cLen := S.cNegLen + S.cImplLen + S.cConjLen + S.cPrfLen
  neg_len := fun φ => Nat.le_trans (S.neg_len φ) (Nat.mul_le_mul_right _ (by omega))
  impl_len := fun φ ψ => Nat.le_trans (S.impl_len φ ψ) (Nat.mul_le_mul_right _ (by omega))
  conj_len := fun φ ψ => Nat.le_trans (S.conj_len φ ψ) (Nat.mul_le_mul_right _ (by omega))
  prfSent_len := fun φ k => Nat.le_trans (S.prfSent_len φ k) (Nat.mul_le_mul_right _ (by omega))
  Qi := linPB (S.cMono + S.cMPProof + S.cContraProof + S.cIntProof)
  prf_mono := fun φ k₁ k₂ h => S.provLe_mono (mul_le_linPB (by omega) (by omega)) (S.prf_mono φ k₁ k₂ h)
  Qh := linPB (S.cProvMul + S.cProvAdd)
  hbl1 := fun h => S.provLe_mono (affine_le_linPB (Nat.le_refl _)) (S.hbl1_ext h)
  mpIdx := fun x => S.cMPMul * x + S.cMPAdd
  contraIdx := fun x => S.cContraMul * x + S.cContraAdd
  provIdx := fun x => S.cProvMul * x + S.cProvAdd
  Qidx := linPB (S.cMPMul + S.cMPAdd + S.cContraMul + S.cContraAdd + S.cProvMul + S.cProvAdd)
  mpIdx_infl := le_affine S.cMPMul_pos
  contraIdx_infl := le_affine S.cContraMul_pos
  provIdx_infl := le_affine S.cProvMul_pos
  mpIdx_le := fun x => by
    have := affine_le_linPB (a := S.cMPMul) (b := S.cMPAdd) (x := x) (f := 0)
      (c := S.cMPMul + S.cMPAdd + S.cContraMul + S.cContraAdd + S.cProvMul + S.cProvAdd) (by omega)
    simpa only [Nat.add_zero] using this
  contraIdx_le := fun x => by
    have := affine_le_linPB (a := S.cContraMul) (b := S.cContraAdd) (x := x) (f := 0)
      (c := S.cMPMul + S.cMPAdd + S.cContraMul + S.cContraAdd + S.cProvMul + S.cProvAdd) (by omega)
    simpa only [Nat.add_zero] using this
  provIdx_le := fun x => by
    have := affine_le_linPB (a := S.cProvMul) (b := S.cProvAdd) (x := x) (f := 0)
      (c := S.cMPMul + S.cMPAdd + S.cContraMul + S.cContraAdd + S.cProvMul + S.cProvAdd) (by omega)
    simpa only [Nat.add_zero] using this
  hbl2_mp := fun φ ψ k₁ k₂ => S.provLe_mono (mul_le_linPB (by omega) (by omega)) (S.hbl2_mp φ ψ k₁ k₂)
  hbl2_contra := fun φ k => S.provLe_mono (mul_le_linPB (by omega) (by omega)) (S.hbl2_contra φ k)
  hbl3 := fun φ k => S.provLe_mono (mul_le_linPB (by omega) (by omega)) (S.hbl3_int φ k)
  Qinst := linPB S.cInst
  allCon_inst := fun m n h => S.provLe_mono
    (Nat.add_le_add_left (mul_le_linPB (Nat.le_refl _) (Nat.le_refl _)) _) (S.allCon_inst m n h)
  diagSent := S.diagSent
  Qd := linPB (S.dSize + S.dProof)
  diag_size := fun k => Nat.le_trans (S.diag_size k) (mul_le_linPB (by omega) (Nat.le_refl _))
  diag_equiv := fun k => S.provLe_mono (mul_le_linPB (by omega) (Nat.le_refl _)) (S.diag_equiv k)

/-- The polynomial `n ^ ε` bound, derived through the polynomial-overhead route, holds for every
linear-overhead `FinitisticProofSystem`. -/
theorem finitistic_pudlak_poly_lower_bound (S : FinitisticProofSystem) :
    ∃ C d N₀ : Nat, ∀ n m : Nat, N₀ ≤ n → S.ProvLe (S.conSent n) m → n ≤ C * (m + 1) ^ d :=
  (ofFinitistic S).pudlak_con_lower_bound

/-- The polynomial bound for the concrete binary-numeral reflection calculus `reflProofSystem`. -/
theorem reflProof_pudlak_poly_lower_bound :
    ∃ C d N₀ : Nat, ∀ n m : Nat, N₀ ≤ n →
      reflProofSystem.ProvLe (reflProofSystem.conSent n) m → n ≤ C * (m + 1) ^ d :=
  finitistic_pudlak_poly_lower_bound reflProofSystem

/-- Second incompleteness for every linear-overhead system, via the polynomial route. -/
theorem finitistic_poly_second_incompleteness (S : FinitisticProofSystem) (L : Nat) :
    ¬ S.ProvLe S.allCon L :=
  (ofFinitistic S).poly_second_incompleteness L

end PNP.PudlakFinitisticSecondIncompleteness
