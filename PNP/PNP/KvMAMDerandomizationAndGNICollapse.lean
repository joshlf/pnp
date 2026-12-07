/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KvMNWGeneratorForAMCore

/-!
# Derandomizing Arthur–Merlin Protocols with Generators Against `CSAT`-Oracle Circuits

This module proves the derandomization results of Klivans and van Melkebeek, *Graph
Nonisomorphism Has Subexponential Size Proofs Unless the Polynomial-Time Hierarchy Collapses*
(*SIAM J. Comput.* 31(5):1501–1526, 2002; *STOC 1999*). Everything is finite: one input length at
a time, with explicit counts.

1. **Protocols (`AMProtocol`, `MAProtocol`).** In an `AM` protocol on `n`-bit inputs, Arthur sends
   `M` random bits `r`, Merlin answers with `k` bits `y`, and the verifier computes `V x r y`. The
   protocol decides `L` (`AMProtocol.Decides`) if Arthur's acceptance probability
   `Pr_r[∃ y, V x r y]` is `≥ 2/3` on `L` and `≤ 1/3` off `L`. `MA` protocols reverse the order.

2. **Seed enumeration (`SeedNP`).** For a generator `G : {0,1}^d → {0,1}^M`, the derandomized
   predicate asks for a witness table `W : {0,1}^d → {0,1}^k` (`2^d · k` bits, `witness_table_card`)
   such that `V x (G z) (W z)` holds for at least half of the seeds `z`. Checking it takes `2^d`
   evaluations of `G` and `V`.

3. **Main theorem (`kvm_prg_derandomizes_am`).** If `G` `(1/6)`-fools the existential predicate
   `r ↦ ∃ y, V x r y` for every `x`, then `L x ↔ SeedNP P G x` holds exactly, with no error.
   `kvm_sat_oracle_prg_derandomizes_am` supplies the hypothesis from the existential-verifier
   circuit of `PNP.KvMOracleCircuitHardnessCore`. When the verifier is a `B`-oracle circuit `Vc`,
   that predicate is a one-query `CSAT B`-oracle circuit. So it suffices that `G` fools
   `CSAT B`-oracle circuits of size `2 (k + 1 + |encCircuit Vc| + n) + M + 1`.

4. **Hardness implies derandomization (`kvm_oracle_hardness_implies_am_in_seed_np`,
   `kvm_poly_design_am_derandomization`).** Combining with the relativized Nisan–Wigderson
   theorem: if `f` is average-case hard for `CSAT B`-oracle circuits, then every `AM` protocol
   whose verifier is a small `B`-oracle circuit is decided exactly by `SeedNP` over `nwGen S f`.
   With the polynomial design the seed length is `d = q²`. Hardness that allows `q² = O(log n)`
   gives polynomial-size witness tables (the high end, `AM = NP`). Hardness that allows
   `q² = n^ε` gives `2^{O(n^ε)}`-size proofs (the low end, `AM ⊆ NSUBEXP`). The parameter choice is
   left to the caller, and every hypothesis is explicit.

5. **Dichotomy (`kvm_am_seed_np_or_small_sat_circuit`).** For every truth table `f`, either every
   such protocol is decided by `SeedNP` over `nwGen S f`, or `f` has an explicit small
   `CSAT B`-oracle circuit approximating it.

6. **`MA`, `BPP`, and the hierarchy (`kvm_prg_derandomizes_ma`, `kvm_prg_derandomizes_bpp`,
   `kvm_relativized_bpp_and_sigma_k_derand`).** `MA` needs only fooling of the verifier itself,
   and `BPP` is the case `k = 0`. Iterating `CSAT` gives oracles `sigmaOracle j`. A generator
   fooling `sigmaOracle (j + 1)`-oracle circuits derandomizes protocols whose verifiers are
   `sigmaOracle j`-oracle circuits, which is the circuit form of `BP · Σ_{j+1}`.

**Scope.** Results are per input length; there are no uniform machines, so `NP` and `NSUBEXP`
appear as explicit witness-length bounds rather than as complexity classes. The hypothesis is
average-case hardness against `CSAT`-oracle circuits. Converting worst-case hardness of a
function in `E` to this form, and the collapse of the polynomial hierarchy when the hardness
fails, are not formalized here. Graph nonisomorphism enters only through its `AM` protocol,
which is not restated in this repository.
-/

namespace PNP.KvMAMDerandomizationAndGNICollapse

open PNP.HardnessVsRandomnessNW
open PNP.KvMOracleCircuitHardnessCore
open PNP.KvMNWGeneratorForAMCore

/-! ## Section 1: Counting Helpers -/

/-- Filtering by a stronger predicate keeps fewer elements. -/
theorem filter_length_mono {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ a, p a = true → q a = true) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      cases hp : p a <;> cases hq : q a
      · simp [hp, hq, ih]
      · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · exact absurd (h a hp) (by simp [hq])
      · simp [hp, hq, ih]

/-- The distinguishing gap bounds both one-sided differences. -/
theorem gap_bounds (d M : Nat) (G : (Fin d → Bool) → (Fin M → Bool)) (D : (Fin M → Bool) → Bool) :
    acceptCount M D * 2 ^ d ≤ genAcceptCount d M G D * 2 ^ M + distinguishGap d M G D ∧
      genAcceptCount d M G D * 2 ^ M ≤ acceptCount M D * 2 ^ d + distinguishGap d M G D := by
  unfold distinguishGap
  generalize acceptCount M D * 2 ^ d = u
  generalize genAcceptCount d M G D * 2 ^ M = g
  dsimp only
  split_ifs <;> omega

/-- Completeness arithmetic: acceptance `≥ 2/3` and gap `< 1/6` force more than half of the seeds
to be accepted. -/
theorem complete_arith {X Y acc gen gap : Nat} (hu : acc * X ≤ gen * Y + gap)
    (hgap : 6 * gap < X * Y) (hc : 2 * Y ≤ 3 * acc) : X < 2 * gen := by
  by_contra h
  push Not at h
  have h1 := Nat.mul_le_mul_right X hc
  have h3 := Nat.mul_le_mul_right Y h
  nlinarith

/-- Soundness arithmetic: acceptance `≤ 1/3` and gap `< 1/6` force fewer than half of the seeds to
be accepted. -/
theorem sound_arith {X Y acc gen gap : Nat} (hg : gen * Y ≤ acc * X + gap)
    (hgap : 6 * gap < X * Y) (hs : 3 * acc ≤ Y) : 2 * gen < X := by
  by_contra h
  push Not at h
  have h1 := Nat.mul_le_mul_right X hs
  have h3 := Nat.mul_le_mul_right Y h
  nlinarith

/-- A `(1/6)`-fooling generator turns acceptance `≥ 2/3` into acceptance on more than half the
seeds. -/
theorem fool_complete {d M : Nat} {G : (Fin d → Bool) → (Fin M → Bool)}
    {D : (Fin M → Bool) → Bool} (hfool : ¬ DistinguishesWithInvAdv d M G D 6)
    (hc : 2 * 2 ^ M ≤ 3 * acceptCount M D) : 2 ^ d < 2 * genAcceptCount d M G D := by
  have hgap : 6 * distinguishGap d M G D < 2 ^ d * 2 ^ M := by
    unfold DistinguishesWithInvAdv at hfool; omega
  exact complete_arith (gap_bounds d M G D).1 hgap hc

/-- A `(1/6)`-fooling generator turns acceptance `≤ 1/3` into acceptance on fewer than half the
seeds. -/
theorem fool_sound {d M : Nat} {G : (Fin d → Bool) → (Fin M → Bool)}
    {D : (Fin M → Bool) → Bool} (hfool : ¬ DistinguishesWithInvAdv d M G D 6)
    (hs : 3 * acceptCount M D ≤ 2 ^ M) : 2 * genAcceptCount d M G D < 2 ^ d := by
  have hgap : 6 * distinguishGap d M G D < 2 ^ d * 2 ^ M := by
    unfold DistinguishesWithInvAdv at hfool; omega
  exact sound_arith (gap_bounds d M G D).2 hgap hs

/-! ## Section 2: Arthur–Merlin Protocols and Seed Enumeration -/

/-- A finite Arthur–Merlin protocol on `n`-bit inputs: Arthur sends `M` random bits `r`, Merlin
answers with `k` bits `y`, and the verifier outputs `V x r y`. -/
structure AMProtocol (n M k : Nat) where
  -- The verifier.
  V : (Fin n → Bool) → (Fin M → Bool) → (Fin k → Bool) → Bool

/-- Arthur's coins `r` are accepted on `x` when Merlin has a reply that convinces the verifier. -/
def AMProtocol.accepts {n M k : Nat} (P : AMProtocol n M k) (x : Fin n → Bool)
    (r : Fin M → Bool) : Bool :=
  decide (∃ y : Fin k → Bool, P.V x r y = true)

/-- `P` decides `L` with completeness `2/3` and soundness `1/3` (over Arthur's coins). -/
def AMProtocol.Decides {n M k : Nat} (P : AMProtocol n M k) (L : (Fin n → Bool) → Prop) : Prop :=
  ∀ x, (L x → 2 * 2 ^ M ≤ 3 * acceptCount M (P.accepts x)) ∧
    (¬ L x → 3 * acceptCount M (P.accepts x) ≤ 2 ^ M)

/-- Number of seeds `z` on which the witness table `W` convinces the verifier on `G z`. -/
def seedWitnessCount {n M k d : Nat} (P : AMProtocol n M k) (G : (Fin d → Bool) → (Fin M → Bool))
    (x : Fin n → Bool) (W : (Fin d → Bool) → (Fin k → Bool)) : Nat :=
  ((allFinVecs d).filter (fun z => P.V x (G z) (W z))).length

/-- **The derandomized nondeterministic predicate.** Some witness table `W` convinces the verifier
on at least half of the seeds. -/
def SeedNP {n M k d : Nat} (P : AMProtocol n M k) (G : (Fin d → Bool) → (Fin M → Bool))
    (x : Fin n → Bool) : Prop :=
  ∃ W : (Fin d → Bool) → (Fin k → Bool), 2 ^ d ≤ 2 * seedWitnessCount P G x W

/-- A witness table is a string of `2^d · k` bits: there are `2^(2^d · k)` of them. -/
theorem witness_table_card (d k : Nat) :
    Fintype.card ((Fin d → Bool) → (Fin k → Bool)) = 2 ^ (2 ^ d * k) := by
  simp [Fintype.card_bool, ← pow_mul, Nat.mul_comm]

/-- No witness table convinces the verifier on more seeds than those where Arthur's coins are
accepted. -/
theorem seedWitnessCount_le {n M k d : Nat} (P : AMProtocol n M k)
    (G : (Fin d → Bool) → (Fin M → Bool)) (x : Fin n → Bool) (W : (Fin d → Bool) → (Fin k → Bool)) :
    seedWitnessCount P G x W ≤ genAcceptCount d M G (P.accepts x) := by
  unfold seedWitnessCount genAcceptCount
  apply filter_length_mono
  intro z hz
  simp only [AMProtocol.accepts, decide_eq_true_eq]
  exact ⟨W z, hz⟩

/-- Some witness table convinces the verifier on every seed where Arthur's coins are accepted. -/
theorem exists_best_witness {n M k d : Nat} (P : AMProtocol n M k)
    (G : (Fin d → Bool) → (Fin M → Bool)) (x : Fin n → Bool) :
    ∃ W : (Fin d → Bool) → (Fin k → Bool),
      genAcceptCount d M G (P.accepts x) ≤ seedWitnessCount P G x W := by
  classical
  refine ⟨fun z => if h : ∃ y, P.V x (G z) y = true then h.choose else fun _ => false, ?_⟩
  unfold seedWitnessCount genAcceptCount
  apply filter_length_mono
  intro z hz
  simp only [AMProtocol.accepts, decide_eq_true_eq] at hz
  simp only [hz, ↓reduceDIte]
  exact hz.choose_spec

/-- **Klivans–van Melkebeek derandomization of `AM`.** If `G` `(1/6)`-fools the existential
predicate `r ↦ ∃ y, V x r y` for every input `x`, then `SeedNP P G` decides `L` exactly. -/
theorem kvm_prg_derandomizes_am {n M k d : Nat} (P : AMProtocol n M k)
    {L : (Fin n → Bool) → Prop} (hP : P.Decides L) (G : (Fin d → Bool) → (Fin M → Bool))
    (hfool : ∀ x, ¬ DistinguishesWithInvAdv d M G (P.accepts x) 6) (x : Fin n → Bool) :
    L x ↔ SeedNP P G x := by
  constructor
  · intro hL
    have hgen := fool_complete (hfool x) ((hP x).1 hL)
    obtain ⟨W, hW⟩ := exists_best_witness P G x
    exact ⟨W, by omega⟩
  · rintro ⟨W, hW⟩
    by_contra hL
    have hgen := fool_sound (hfool x) ((hP x).2 hL)
    have := seedWitnessCount_le P G x W
    omega

/-! ## Section 3: The Existential Predicate as a `CSAT`-Oracle Circuit -/

/-- `Vc` computes the verifier of `P` relative to the oracle `B`, reading `x ++ r ++ y`. -/
def VerifierCircuit {n M k : Nat} (B : Oracle) (P : AMProtocol n M k) (Vc : OCircuit) : Prop :=
  ∀ x r y, P.V x r y = Vc.eval B (List.ofFn x ++ List.ofFn r ++ List.ofFn y)

/-- Size of the one-query `CSAT`-oracle circuit for the existential predicate on input `x`. -/
def amCircuitSize (n M k : Nat) (Vc : OCircuit) : Nat :=
  2 * (k + 1 + (encCircuit Vc).length + n) + M + 1

/-- Arthur's acceptance predicate on `x` is computed relative to `CSAT B` by the circuit
`existsC M Vc k x`, of size `amCircuitSize n M k Vc`. -/
theorem accepts_eq_existsC {n M k : Nat} (B : Oracle) (P : AMProtocol n M k) (Vc : OCircuit)
    (hV : VerifierCircuit B P Vc) (x : Fin n → Bool) :
    P.accepts x = (existsC M Vc k (List.ofFn x)).evalFin (CSAT B) ∧
      (existsC M Vc k (List.ofFn x)).size = amCircuitSize n M k Vc := by
  unfold VerifierCircuit at hV
  refine ⟨?_, ?_⟩
  · funext r
    have h := existential_verifier_is_sat_oracle_circuit B Vc k (List.ofFn x) (List.ofFn r)
    rw [List.length_ofFn] at h
    rw [OCircuit.evalFin, h, AMProtocol.accepts]
    simp only [hV]
  · rw [(existential_verifier_oracle_circuit_size M Vc k (List.ofFn x)).1, amCircuitSize,
      List.length_ofFn]

/-- **Derandomization from a generator against `CSAT B`-oracle circuits.** If the verifier of `P`
is the `B`-oracle circuit `Vc` and `G` `(1/6)`-fools every `CSAT B`-oracle circuit of size
`≥ amCircuitSize n M k Vc`, then `SeedNP P G` decides `L` exactly. -/
theorem kvm_sat_oracle_prg_derandomizes_am {n M k d : Nat} (B : Oracle) (P : AMProtocol n M k)
    {L : (Fin n → Bool) → Prop} (hP : P.Decides L) (Vc : OCircuit) (hV : VerifierCircuit B P Vc)
    (G : (Fin d → Bool) → (Fin M → Bool)) {s : Nat} (hs : amCircuitSize n M k Vc ≤ s)
    (hfool : FoolsOracleCircuits (CSAT B) d M G s 6) (x : Fin n → Bool) :
    L x ↔ SeedNP P G x := by
  refine kvm_prg_derandomizes_am P hP G (fun x' => ?_) x
  obtain ⟨heq, hsize⟩ := accepts_eq_existsC B P Vc hV x'
  rw [heq]
  exact hfool _ (by omega)

/-! ## Section 4: Hardness Implies Derandomization, and the Dichotomy -/

/-- **Hardness against `CSAT`-oracle circuits derandomizes `AM`.** Let `S` be an
`(ℓ, a)`-design of `M ≥ 1` sets. Suppose `f` is `(s + M (7 · 2^a + 1) + 2, 6M)`-average-case hard
for `CSAT B`-oracle circuits, where `s ≥ amCircuitSize n M k Vc`. Then `SeedNP` over `nwGen S f`
decides `L` exactly. -/
theorem kvm_oracle_hardness_implies_am_in_seed_np {n M k d ℓ a : Nat} (B : Oracle)
    (P : AMProtocol n M k) {L : (Fin n → Bool) → Prop} (hP : P.Decides L) (Vc : OCircuit)
    (hV : VerifierCircuit B P Vc) (hM : 1 ≤ M) {S : Fin M → Finset (Fin d)}
    (hDes : IsNWDesign M d ℓ a S) {f : (Fin ℓ → Bool) → Bool} {s : Nat}
    (hs : amCircuitSize n M k Vc ≤ s)
    (hHard : AvgHardForOracle (CSAT B) ℓ (s + M * (7 * 2 ^ a + 1) + 2) (6 * M) f)
    (x : Fin n → Bool) : L x ↔ SeedNP P (nwGen S f) x :=
  kvm_sat_oracle_prg_derandomizes_am B P hP Vc hV (nwGen S f) hs
    (relativized_nw_generator_fools_oracle_circuits (CSAT B) hM hDes hHard) x

/-- **Polynomial-design form (high end and low end).** For a prime `q ≥ ℓ`, protocols with
`M = q^(a+1)` coins are decided by `SeedNP` with seed length `d = q²` (witness tables of
`2^(q²) · k` bits), assuming `f` is hard for `CSAT B`-oracle circuits of size
`s + q^(a+1) (7 · 2^a + 1) + 2`. Taking `q² = O(log n)` gives polynomial-size proofs; taking
`q² = n^ε` gives `2^{O(n^ε)}`-size proofs. -/
theorem kvm_poly_design_am_derandomization {n k q ℓ a : Nat} (B : Oracle)
    (P : AMProtocol n (q ^ (a + 1)) k) {L : (Fin n → Bool) → Prop} (hP : P.Decides L)
    (Vc : OCircuit) (hV : VerifierCircuit B P Vc) (hprime : Nat.Prime q) (hq : ℓ ≤ q)
    {f : (Fin ℓ → Bool) → Bool} {s : Nat} (hs : amCircuitSize n (q ^ (a + 1)) k Vc ≤ s)
    (hHard : AvgHardForOracle (CSAT B) ℓ (s + q ^ (a + 1) * (7 * 2 ^ a + 1) + 2)
      (6 * q ^ (a + 1)) f)
    (x : Fin n → Bool) : L x ↔ SeedNP P (nwGen (polyNWDesign q ℓ a hq hprime.pos) f) x :=
  kvm_sat_oracle_prg_derandomizes_am B P hP Vc hV _ hs (kvm_nw_prg_security (CSAT B) hprime hq hHard) x

/-- **The high-end statement (`AM = NP` form).** Under the hypotheses of
`kvm_poly_design_am_derandomization`, `L` has a nondeterministic predicate with witnesses of
exactly `2^(q²) · k` bits, checked by evaluating the verifier on `2^(q²)` generator outputs. -/
theorem kvm_exp_oracle_hardness_implies_am_eq_np {n k q ℓ a : Nat} (B : Oracle)
    (P : AMProtocol n (q ^ (a + 1)) k) {L : (Fin n → Bool) → Prop} (hP : P.Decides L)
    (Vc : OCircuit) (hV : VerifierCircuit B P Vc) (hprime : Nat.Prime q) (hq : ℓ ≤ q)
    {f : (Fin ℓ → Bool) → Bool} {s : Nat} (hs : amCircuitSize n (q ^ (a + 1)) k Vc ≤ s)
    (hHard : AvgHardForOracle (CSAT B) ℓ (s + q ^ (a + 1) * (7 * 2 ^ a + 1) + 2)
      (6 * q ^ (a + 1)) f) :
    (∀ x, L x ↔ ∃ W : (Fin (q ^ 2) → Bool) → (Fin k → Bool),
        2 ^ (q ^ 2) ≤ 2 * seedWitnessCount P (nwGen (polyNWDesign q ℓ a hq hprime.pos) f) x W) ∧
      Fintype.card ((Fin (q ^ 2) → Bool) → (Fin k → Bool)) = 2 ^ (2 ^ (q ^ 2) * k) :=
  ⟨fun x => kvm_poly_design_am_derandomization B P hP Vc hV hprime hq hs hHard x,
    witness_table_card _ _⟩

/-- **Klivans–van Melkebeek dichotomy (finite form).** For every truth table `f` and design `S`,
either `SeedNP` over `nwGen S f` decides every `AM` language whose verifier is a `B`-oracle
circuit with `amCircuitSize ≤ s`, or some `CSAT B`-oracle circuit of size
`≤ s + M (7 · 2^a + 1) + 2` agrees with `f` on a `1/2 + 1/(6M)` fraction of `{0,1}^ℓ`. -/
theorem kvm_am_seed_np_or_small_sat_circuit {M d ℓ a : Nat} (B : Oracle) (hM : 1 ≤ M)
    {S : Fin M → Finset (Fin d)} (hDes : IsNWDesign M d ℓ a S) (f : (Fin ℓ → Bool) → Bool)
    (s : Nat) :
    (∀ (n k : Nat) (P : AMProtocol n M k) (L : (Fin n → Bool) → Prop) (Vc : OCircuit),
        P.Decides L → VerifierCircuit B P Vc → amCircuitSize n M k Vc ≤ s →
          ∀ x, L x ↔ SeedNP P (nwGen S f) x) ∨
      ∃ C : OCircuit, C.size ≤ s + M * (7 * 2 ^ a + 1) + 2 ∧
        (6 * M) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤ 2 * (6 * M) * agreeCount ℓ (C.evalFin (CSAT B)) f := by
  by_cases hHard : AvgHardForOracle (CSAT B) ℓ (s + M * (7 * 2 ^ a + 1) + 2) (6 * M) f
  · left
    intro n k P L Vc hP hV hs x
    exact kvm_oracle_hardness_implies_am_in_seed_np B P hP Vc hV hM hDes hs hHard x
  · right
    unfold AvgHardForOracle at hHard
    push Not at hHard
    exact hHard

/-! ## Section 5: `MA`, `BPP`, and the Relativized Hierarchy -/

/-- A finite Merlin–Arthur protocol: Merlin sends `k` bits `y` first, then Arthur sends `M` random
bits `r`, and the verifier outputs `V x y r`. -/
structure MAProtocol (n k M : Nat) where
  -- The verifier.
  V : (Fin n → Bool) → (Fin k → Bool) → (Fin M → Bool) → Bool

/-- `P` decides `L`: on `L` some proof is accepted with probability `≥ 2/3`, and off `L` every proof
is accepted with probability `≤ 1/3`. -/
def MAProtocol.Decides {n k M : Nat} (P : MAProtocol n k M) (L : (Fin n → Bool) → Prop) : Prop :=
  ∀ x, (L x → ∃ y, 2 * 2 ^ M ≤ 3 * acceptCount M (P.V x y)) ∧
    (¬ L x → ∀ y, 3 * acceptCount M (P.V x y) ≤ 2 ^ M)

/-- **Derandomization of `MA`.** If `G` `(1/6)`-fools each predicate `r ↦ V x y r`, then `L x`
holds iff some proof `y` is accepted on more than half of the generator outputs. -/
theorem kvm_prg_derandomizes_ma {n k M d : Nat} (P : MAProtocol n k M)
    {L : (Fin n → Bool) → Prop} (hP : P.Decides L) (G : (Fin d → Bool) → (Fin M → Bool))
    (hfool : ∀ x y, ¬ DistinguishesWithInvAdv d M G (P.V x y) 6) (x : Fin n → Bool) :
    L x ↔ ∃ y, 2 ^ d < 2 * genAcceptCount d M G (P.V x y) := by
  constructor
  · intro hL
    obtain ⟨y, hy⟩ := (hP x).1 hL
    exact ⟨y, fool_complete (hfool x y) hy⟩
  · rintro ⟨y, hy⟩
    by_contra hL
    have := fool_sound (hfool x y) ((hP x).2 hL y)
    omega

/-- Hardwire the word `pre` in front of an `m`-bit input of `V`. -/
def hardwireC (m : Nat) (pre : List Bool) (V : OCircuit) : OCircuit :=
  substC m (pre.map (constC m) ++ (List.range m).map inC) V

/-- `hardwireC m pre V` computes `r ↦ V (pre ++ r)` on `m`-bit inputs, for every oracle. -/
theorem hardwireC_eval (A : Oracle) {m : Nat} (pre : List Bool) (V : OCircuit) {r : List Bool}
    (hr : r.length = m) : (hardwireC m pre V).eval A r = V.eval A (pre ++ r) := by
  rw [hardwireC, substC_eval A hr, List.map_append, List.map_map, List.map_map]
  congr 1
  congr 1
  · conv_rhs => rw [← List.map_id pre]
    apply List.map_congr_left
    intro b _
    exact constC_eval A hr b
  · rw [← hr]
    simpa [Function.comp_def] using map_rd_range r

/-- Size of `hardwireC`: `2|pre| + m + size V`. -/
theorem hardwireC_size (m : Nat) (pre : List Bool) (V : OCircuit) :
    (hardwireC m pre V).size = 2 * pre.length + m + V.size := by
  rw [hardwireC, substC_size]
  have h1 : (OCircuit.size ∘ constC m) = fun _ => 1 := rfl
  have h2 : (OCircuit.size ∘ inC) = fun _ => 0 := rfl
  simp [List.map_append, List.map_map, h1, h2]
  omega

/-- **`MA` with circuit verifiers.** If the verifier of an `MA` protocol is the `A`-oracle circuit
`Vc` (reading `x ++ y ++ r`) and `G` fools `A`-oracle circuits of size
`≥ 2 (n + k) + M + size Vc`, then `L x` holds iff some proof is accepted on more than half of the
seeds. -/
theorem kvm_circuit_ma_derandomization {n k M d : Nat} (A : Oracle) (P : MAProtocol n k M)
    {L : (Fin n → Bool) → Prop} (hP : P.Decides L) (Vc : OCircuit)
    (hV : ∀ x y r, P.V x y r = Vc.eval A (List.ofFn x ++ List.ofFn y ++ List.ofFn r))
    (G : (Fin d → Bool) → (Fin M → Bool)) {s : Nat} (hs : 2 * (n + k) + M + Vc.size ≤ s)
    (hfool : FoolsOracleCircuits A d M G s 6) (x : Fin n → Bool) :
    L x ↔ ∃ y, 2 ^ d < 2 * genAcceptCount d M G (P.V x y) := by
  refine kvm_prg_derandomizes_ma P hP G (fun x' y => ?_) x
  have heq : P.V x' y = (hardwireC M (List.ofFn x' ++ List.ofFn y) Vc).evalFin A := by
    funext r
    rw [OCircuit.evalFin, hardwireC_eval A _ Vc List.length_ofFn, hV]
  rw [heq]
  apply hfool
  rw [hardwireC_size]
  simp only [List.length_append, List.length_ofFn]
  omega

/-- **Derandomization of `BPP` (the case `k = 0`).** For a bounded-error predicate
`V : {0,1}^n → {0,1}^M → Bool` (acceptance `≥ 2/3` on `L`, `≤ 1/3` off `L`), a generator that
`(1/6)`-fools each `V x` decides `L` by majority over the seeds. -/
theorem kvm_prg_derandomizes_bpp {n M d : Nat} (V : (Fin n → Bool) → (Fin M → Bool) → Bool)
    {L : (Fin n → Bool) → Prop}
    (hV : ∀ x, (L x → 2 * 2 ^ M ≤ 3 * acceptCount M (V x)) ∧
      (¬ L x → 3 * acceptCount M (V x) ≤ 2 ^ M))
    (G : (Fin d → Bool) → (Fin M → Bool)) (hfool : ∀ x, ¬ DistinguishesWithInvAdv d M G (V x) 6)
    (x : Fin n → Bool) : L x ↔ 2 ^ d < 2 * genAcceptCount d M G (V x) := by
  constructor
  · intro hL; exact fool_complete (hfool x) ((hV x).1 hL)
  · intro h
    by_contra hL
    have := fool_sound (hfool x) ((hV x).2 hL)
    omega

/-- The oracles of the relativized hierarchy: `sigmaOracle 0` is empty and
`sigmaOracle (j + 1) = CSAT (sigmaOracle j)`. -/
def sigmaOracle : Nat → Oracle
  | 0 => emptyOracle
  | j + 1 => CSAT (sigmaOracle j)

/-- **Relativized `BPP` and `BP · Σ` derandomization.** For every level `j`: if the verifier of an
`AM` protocol is a `sigmaOracle j`-oracle circuit `Vc` and `G` fools `sigmaOracle (j + 1)`-oracle
circuits of size `≥ amCircuitSize n M k Vc`, then `SeedNP` decides the protocol's language
exactly. Level `j = 0` is `AM` with ordinary verifier circuits. With `k = 0` the oracle query is
unnecessary and `kvm_prg_derandomizes_bpp` applies directly. -/
theorem kvm_relativized_bpp_and_sigma_k_derand (j : Nat) {n M k d : Nat} (P : AMProtocol n M k)
    {L : (Fin n → Bool) → Prop} (hP : P.Decides L) (Vc : OCircuit)
    (hV : VerifierCircuit (sigmaOracle j) P Vc) (G : (Fin d → Bool) → (Fin M → Bool)) {s : Nat}
    (hs : amCircuitSize n M k Vc ≤ s) (hfool : FoolsOracleCircuits (sigmaOracle (j + 1)) d M G s 6)
    (x : Fin n → Bool) : L x ↔ SeedNP P G x :=
  kvm_sat_oracle_prg_derandomizes_am (sigmaOracle j) P hP Vc hV G hs hfool x

end PNP.KvMAMDerandomizationAndGNICollapse
