/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PichBoundedArithCircuitLBCore

/-!
# Unconditional Results Toward `V⁰` Unprovability (Pich 2015)

Ján Pich (*APAL* 166(1):29–45, 2015) shows that the weakest theories of bounded arithmetic cannot
prove circuit lower bounds at all, with no hardness assumption. The underlying reason is that their
witnessing students are too weak to break a Nisan–Wigderson generator. This module proves the
combinatorial side of that picture outright, for **parity** inside the NW generator. It also records
the formalized `V⁰` unprovability theorems that rest on the existing witnessing machinery.

1. **Parity versus small formulas (Section 1).** A formula that does not read every input bit agrees
   with `parityFn` on exactly half of all inputs (`agreeMass_parity_of_not_mem`). Hence every
   formula of size below `m` has advantage exactly `0` (`agreeMass_parity_small`), and parity is
   `FormulaHard` at every size below `m` and every positive advantage (`parity_formulaHard`).
2. **Parity-based NW generators fool small formulas (Section 2).** For every `(n, m, a)` design with
   `n ≥ 1`, a formula `D` with `reconSize a (size D) < m` has advantage exactly `0` against
   `NW_{parity, σ}` (`parity_nw_adv_eq_zero`). For the cubic polynomial design over `ZMod p`, this
   gives a generator from `p ^ 2` seed bits to `p ^ 3` output bits. It fools every formula of size
   `s` once `28 * (s + 1) + 1 < p` (`parity_zmod_cubic_nw_adv_eq_zero`), and suitable primes exist
   for every `s` (`exists_stretching_parity_nw`).
3. **`V⁰` unprovability (Section 3).**
   - `v0_cannot_prove_witnessed_lb_len0` instantiates the formalized unconditional theorem
     `v0_cannot_prove_witnessed_lb_unconditional` with the length term `|X|`. So `V⁰` cannot
     prove the witnessed (trace-carrying) circuit lower bound for any target formula. The proof
     goes through the linear-size parity circuit `parityDAG` and `parity_not_inAC0NoXor`.
   - `v0_cannot_prove_circuitLB_of_parity_translation` concerns the plain `∀ C ∃ x ∀ w` lower
     bound. It is conditional only on the explicit translation interface
     `ParityNWStudentTranslation`, and needs no hardness assumption. The interface says that a
     `V⁰` KPT student for the lower bound yields a formula of size `≤ S` with nonzero advantage
     against the parity NW generator. Section 2 rules out such formulas whenever
     `reconSize a S < m`.

Scope: the translation from `AC⁰` KPT students to NW distinguishers is the step Pich carries out
for his specific encoding of truth-table lower bounds. Here it is a named hypothesis, not a proved
theorem. The parity results concern De Morgan formulas, not Håstad's average-case `AC⁰` bounds.
Formulas of size below `m` are exactly those that cannot read every one of the `m` input bits.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PichV0UnconditionalUnprovability

open Finset
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.Depth3TC0AndPRFFrontier hiding Word
open PNP.ConstructiveKarpLipton hiding Word
open PNP.NaturalProofsBarrier hiding Word
open PNP.AC0ParityLowerBound hiding Word
open PNP.PichVTC0AndVNC1Unprovability
open PNP.PichBoundedArithCircuitLBCore

/-! ## Section 1: Parity has no small-formula approximation -/

variable {m : Nat}

/-- Parity of `m` bits, computed as the `ZMod 2` sum of the bits. -/
def parityFn (x : Fin m → Bool) : Bool :=
  decide ((∑ k, if x k then (1 : ZMod 2) else 0) = 1)

/-- Flipping a single input bit flips parity: the `ZMod 2` sum of the bits changes by exactly `1`. -/
theorem parityFn_flip (x : Fin m → Bool) (k : Fin m) :
    parityFn (Function.update x k (!x k)) = !parityFn x := by
  unfold parityFn
  have hrest : ∑ j ∈ univ.erase k, (if Function.update x k (!x k) j then (1 : ZMod 2) else 0) =
      ∑ j ∈ univ.erase k, (if x j then (1 : ZMod 2) else 0) :=
    Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have h1 : ∑ j, (if Function.update x k (!x k) j then (1 : ZMod 2) else 0) =
      (∑ j, if x j then (1 : ZMod 2) else 0) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ (fun j => if x j then (1 : ZMod 2) else 0) (Finset.mem_univ k),
      hrest, Function.update_self]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    cases x k
    · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      ring
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      linear_combination -h2
  rw [h1]
  generalize (∑ j, if x j then (1 : ZMod 2) else 0) = t
  revert t
  decide

/-- **Parity is perfectly unpredictable from a missing variable.** If variable `k` does not occur in
`F`, then `F` agrees with parity on exactly half of all inputs. Flipping bit `k` leaves `F`
unchanged and flips parity, so it swaps agreements and disagreements. -/
theorem agreeMass_parity_of_not_mem (F : BFormula m) (k : Fin m) (hk : k ∉ F.vars) :
    2 * agreeMass F parityFn = 2 ^ m := by
  have hF : ∀ x, F.eval (flipAt k x) = F.eval x := fun x =>
    F.eval_congr_vars _ _ (fun j hj => flipAt_apply_ne k j (fun h => hk (h ▸ hj)) x)
  have hp : ∀ x, parityFn (flipAt k x) = !parityFn x := fun x => parityFn_flip x k
  have hpt : ∀ x, ind (F.eval (flipAt k x) == parityFn (flipAt k x)) =
      1 - ind (F.eval x == parityFn x) := fun x => by
    rw [hF, hp]; cases F.eval x <;> cases parityFn x <;> simp [ind]
  have hsum : agreeMass F parityFn = ∑ x : Fin m → Bool, (1 - ind (F.eval x == parityFn x)) := by
    unfold agreeMass
    rw [← Equiv.sum_comp (flipAt k) (fun x => ind (F.eval x == parityFn x))]
    exact Finset.sum_congr rfl (fun x _ => hpt x)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    card_strings] at hsum
  unfold agreeMass at hsum ⊢
  linarith

/-- A formula of size below `m` misses at least one of the `m` variables. -/
theorem exists_not_mem_vars (F : BFormula m) (h : F.size < m) : ∃ k, k ∉ F.vars := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  have hsub : (Finset.univ : Finset (Fin m)) ⊆ F.vars := fun k _ => hcon k
  have := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at this
  have := F.card_vars_le
  omega

/-- Every formula of size below `m` agrees with parity on exactly `2 ^ m / 2` inputs. -/
theorem agreeMass_parity_small (F : BFormula m) (h : F.size < m) :
    agreeMass F parityFn = 2 ^ m / 2 := by
  obtain ⟨k, hk⟩ := exists_not_mem_vars F h
  have := agreeMass_parity_of_not_mem F k hk
  linarith

/-- **Parity is average-case hard for formulas of size below `m`:** for every positive `ε`, no such
formula achieves agreement `1 / 2 + ε`. -/
theorem parity_formulaHard (S : Nat) (hS : S < m) (ε : ℝ) (hε : 0 < ε) :
    FormulaHard (parityFn (m := m)) S ε := by
  rintro ⟨F, hF, hagree⟩
  rw [agreeMass_parity_small F (lt_of_le_of_lt hF hS)] at hagree
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  nlinarith

/-! ## Section 2: The parity NW generator fools small formulas -/

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {n a : Nat}

/-- **The parity NW generator perfectly fools small formulas.** For every `(n, m, a)` design with `n ≥
1`, a formula distinguisher `D` with `reconSize a (size D) < m` has advantage exactly `0`. A
nonzero advantage would, by Nisan–Wigderson reconstruction, give a formula of size below `m` with
positive advantage for parity. -/
theorem parity_nw_adv_eq_zero (σ : NWDesign Λ n m a) (hn : 0 < n) (D : BFormula n)
    (hD : reconSize a D.size < m) : adv D.eval (nwGen parityFn σ) = 0 := by
  by_contra hne
  have hpos : 0 < |adv D.eval (nwGen parityFn σ)| := abs_pos.2 hne
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hHard := parity_formulaHard (m := m) (reconSize a D.size) hD
    (|adv D.eval (nwGen parityFn σ)| / n) (div_pos hpos hn')
  exact hHard (nw_breaks_give_approx parityFn σ D hn _ le_rfl)

/-- Instantiation of `parity_nw_adv_eq_zero` with the explicit polynomial design over a finite
integral domain. -/
theorem parity_polyDesign_adv_eq_zero (R : Type) [CommRing R] [IsDomain R] [Fintype R]
    [DecidableEq R] (d : Nat) (D : BFormula (Fintype.card (Fin d → R)))
    (hD : reconSize (d - 1) D.size < Fintype.card R) :
    adv D.eval (nwGen parityFn (polyDesign R d)) = 0 :=
  parity_nw_adv_eq_zero (polyDesign R d) Fintype.card_pos D hD

/-- The polynomial design over `R` uses `|R| ^ 2` seed bits. -/
theorem polyDesign_seed_card (R : Type) [Fintype R] : Fintype.card (R × R) = Fintype.card R ^ 2 := by
  rw [Fintype.card_prod, sq]

/-- **Explicit stretching generator.** For a prime `p` with `28 * (s + 1) + 1 < p`, the parity NW
generator on the cubic polynomial design over `ZMod p` maps `p ^ 2` seed bits to `p ^ 3` output
bits. Every formula of size at most `s` has advantage exactly `0` against it. -/
theorem parity_zmod_cubic_nw_adv_eq_zero (p : Nat) [Fact p.Prime] (s : Nat) (hp : 28 * (s + 1) + 1 < p)
    (D : BFormula (Fintype.card (Fin 3 → ZMod p))) (hD : D.size ≤ s) :
    adv D.eval (nwGen parityFn (polyDesign (ZMod p) 3)) = 0 := by
  apply parity_polyDesign_adv_eq_zero
  rw [ZMod.card]
  have := reconSize_mono 2 hD
  unfold reconSize at this ⊢
  norm_num at this ⊢
  omega

/-- Seed length `p ^ 2`, output length `p ^ 3`, and genuine stretch `p ^ 2 < p ^ 3` for the cubic
design over `ZMod p`. -/
theorem zmod_cubic_stretch (p : Nat) [Fact p.Prime] :
    Fintype.card (ZMod p × ZMod p) = p ^ 2 ∧ Fintype.card (Fin 3 → ZMod p) = p ^ 3 ∧
      p ^ 2 < p ^ 3 := by
  have hp := (Fact.out : p.Prime).one_lt
  refine ⟨by rw [polyDesign_seed_card, ZMod.card], by simp [ZMod.card], ?_⟩
  exact Nat.pow_lt_pow_right hp (by norm_num)

/-- For every size bound `s` there is a prime above `28 * (s + 1) + 1`. -/
theorem exists_prime_above (s : Nat) : ∃ p, p.Prime ∧ 28 * (s + 1) + 1 < p := by
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (28 * (s + 1) + 2)
  exact ⟨p, hp, by omega⟩

/-- **Unconditional pseudorandomness against formulas of any fixed size.** For every `s` there is a
prime `p` such that the parity NW generator stretches `p ^ 2` bits to `p ^ 3` bits and fools every
formula of size at most `s` with advantage exactly `0`. -/
theorem exists_stretching_parity_nw (s : Nat) :
    ∃ p : Nat, ∃ hp : p.Prime,
      letI : Fact p.Prime := ⟨hp⟩
      p ^ 2 < p ^ 3 ∧
      ∀ D : BFormula (Fintype.card (Fin 3 → ZMod p)), D.size ≤ s →
        adv D.eval (nwGen parityFn (polyDesign (ZMod p) 3)) = 0 := by
  obtain ⟨p, hp, hlt⟩ := exists_prime_above s
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p, hp, (zmod_cubic_stretch p).2.2,
    fun D hD => parity_zmod_cubic_nw_adv_eq_zero p s hlt D hD⟩

/-! ## Section 3: `V⁰` unprovability -/

/-- **Unconditional `V⁰` unprovability of witnessed circuit lower bounds.** For every target formula
`fBit`, `V⁰` has no proof of the witnessed lower bound with witness length `|X|`. This
instantiates `v0_cannot_prove_witnessed_lb_unconditional`; its length hypothesis holds because the
packed input already contains the circuit, the input, and the trace. -/
theorem v0_cannot_prove_witnessed_lb_len0 (fBit : SigmaB0Form) :
    IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) (witnessedCircuitLBMatrix fBit)]) := by
  apply v0_cannot_prove_witnessed_lb_unconditional
  intro n
  simp only [NumTerm.evalLen, singleLen, ite_true]
  omega

/-- The translation interface for `V⁰`: an `AC⁰` KPT student for the lower bound for `g` at size `s`
yields a formula of size at most `S` with nonzero advantage against `NW_{parity, σ}`. This names
the step of Pich's argument that depends on his encoding of truth-table lower bounds. -/
def ParityNWStudentTranslation (g : Word → Bool) (s : Nat → Nat) (σ : NWDesign Λ n m a)
    (S : Nat) : Prop :=
  V0AC0Witness g s → ∃ D : BFormula n, D.size ≤ S ∧ adv D.eval (nwGen parityFn σ) ≠ 0

/-- Under the parity translation interface with `reconSize a S < m`, `g` is `AC0RefutationResistant`
at size `s`. No hardness assumption is needed, because the parity NW generator fools every formula
the interface could produce. -/
theorem ac0RefutationResistant_of_parity_translation (g : Word → Bool) (s : Nat → Nat)
    (σ : NWDesign Λ n m a) (hn : 0 < n) (S : Nat) (hS : reconSize a S < m)
    (hT : ParityNWStudentTranslation g s σ S) : AC0RefutationResistant g s := by
  by_contra hres
  obtain ⟨D, hD, hadv⟩ := hT ((v0AC0Witness_iff g s).2 hres)
  exact hadv (parity_nw_adv_eq_zero σ hn D (lt_of_le_of_lt (reconSize_mono a hD) hS))

/-- **`V⁰` cannot prove the `∀ C ∃ x ∀ w` circuit lower bound for `g`,** given only the parity
translation interface. It combines `ac0RefutationResistant_of_parity_translation` with
`v0_cannot_prove_circuitLB_of_ac0_refutation_resistant`. -/
theorem v0_cannot_prove_circuitLB_of_parity_translation
    {cVar xVar wVar : Nat} (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm sTerm : NumTerm}
    (hc_n : nTerm.hasStrVar cVar = false) (hc_s : sTerm.hasStrVar cVar = false)
    (hx_n : nTerm.hasStrVar xVar = false) (hx_s : sTerm.hasStrVar xVar = false)
    (hw_n : nTerm.hasStrVar wVar = false) (hw_s : sTerm.hasStrVar wVar = false)
    (g : Word → Bool) (fBit : SigmaB0Form)
    (hfc : fBit.hasStrVar cVar = false) (hfw : fBit.hasStrVar wVar = false)
    (ρ : Nat → Nat → Nat) (s : Nat → Nat)
    (hPoly : ∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0)
    (hn_eval : ∀ n, nTerm.eval (ρ n) (fun _ => []) = n)
    (hs_eval : ∀ n, sTerm.eval (ρ n) (fun _ => []) = s n)
    (hs_pos : ∀ n, 1 ≤ s n)
    (hf_eval : ∀ n (x : Word), satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = g x)
    (σ : NWDesign Λ n m a) (hn : 0 < n) (S : Nat) (hS : reconSize a S < m)
    (hT : ParityNWStudentTranslation g s σ S) :
    IsEmpty (SecondOrderKPTProof .v0
      [(cVar, circuitEncLenTerm nTerm sTerm)]
      [circuitWellFormedForm cVar nTerm sTerm (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
      [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit]) :=
  v0_cannot_prove_circuitLB_of_ac0_refutation_resistant hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s
    g fBit hfc hfw ρ s hPoly hn_eval hs_eval hs_pos hf_eval
    (ac0RefutationResistant_of_parity_translation g s σ hn S hS hT)

end PNP.PichV0UnconditionalUnprovability
